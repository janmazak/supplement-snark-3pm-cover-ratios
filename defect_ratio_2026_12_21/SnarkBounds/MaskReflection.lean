module

public import SnarkBounds.Boundary
public import Cubic.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity

@[expose] public section


/-!
# Bitmask reflection for finite vertex sets

A quantifier over `Finset (Fin n)` is replaced by a quantifier over the natural
numbers `m < 2 ^ n`, where `m` encodes the set of its elements as its binary
digits. The kernel evaluates `Nat.testBit` with GMP-accelerated bit operations,
so finite checks over masks avoid the powerset enumeration of `Finset`.

The edge boundary of a set in a graph on `Fin n` is re-expressed as a count of
ordered pairs `(i, j)` with `i < j`, an adjacency table, and a split between
`i` and `j`; this is the form on which the checks are decided.
-/

namespace SnarkBounds
namespace MaskReflection

open Finset SimpleGraph

/-- The vertices `i < n` whose binary digit in `m` is set. -/
def maskFinset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => m.testBit i.val)

lemma mem_maskFinset {n m : ℕ} {i : Fin n} :
    i ∈ maskFinset n m ↔ m.testBit i.val = true := by
  simp [maskFinset]

/-- Every finite subset of `Fin n` is the mask set of some `m < 2 ^ n`. -/
lemma exists_maskFinset_eq {n : ℕ} (Y : Finset (Fin n)) :
    ∃ m, m < 2 ^ n ∧ maskFinset n m = Y := by
  classical
  induction Y using Finset.induction_on with
  | empty =>
    refine ⟨0, by positivity, ?_⟩
    ext i
    simp [mem_maskFinset]
  | insert i Y hi ih =>
    obtain ⟨m, hm, hY⟩ := ih
    refine ⟨m ||| 2 ^ i.val, Nat.or_lt_two_pow hm (Nat.pow_lt_pow_right (by norm_num) i.isLt), ?_⟩
    ext j
    have hmj : m.testBit j.val = true ↔ j ∈ Y := by
      rw [← hY, mem_maskFinset]
    have hi' : m.testBit i.val = false := by
      cases h : m.testBit i.val
      · rfl
      · exact absurd (hY ▸ mem_maskFinset.mpr h) hi
    simp only [mem_maskFinset, Nat.testBit_or, Nat.testBit_two_pow, Finset.mem_insert,
      Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact Or.inr (hmj.mp h)
      · exact Or.inl (Fin.ext h.symm)
    · rintro (h | h)
      · exact Or.inr (congrArg Fin.val h).symm
      · exact Or.inl (hmj.mpr h)

/-- Quantifying over all subsets of `Fin n` is quantifying over masks below `2 ^ n`. -/
theorem forall_finset_iff_mask {n : ℕ} (P : Finset (Fin n) → Prop) :
    (∀ Y : Finset (Fin n), P Y) ↔ ∀ m, m < 2 ^ n → P (maskFinset n m) := by
  constructor
  · intro h m _
    exact h _
  · intro h Y
    obtain ⟨m, hm, rfl⟩ := exists_maskFinset_eq Y
    exact h m hm

/-- A pair `{a, b}` is a crossing edge of `Y` exactly when it is an edge of `G`
with exactly one endpoint in `Y`. -/
lemma mem_boundary_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Y : Finset (Fin n)) (a b : Fin n) :
    s(a, b) ∈ SimpleGraph.edgeBoundary G Y ↔ G.Adj a b ∧ (a ∈ Y ↔ b ∉ Y) := by
  simp only [SimpleGraph.edgeBoundary, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨h, u, hu, w, hw, he⟩
    refine ⟨h, ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => hw, fun _ => hu⟩
    · exact ⟨fun h' => absurd h' hw, fun h' => absurd hu h'⟩
  · rintro ⟨h, hsplit⟩
    refine ⟨h, ?_⟩
    by_cases ha : a ∈ Y
    · exact ⟨a, ha, b, hsplit.mp ha, rfl⟩
    · have hb : b ∈ Y := by
        by_contra hb
        exact ha (hsplit.mpr hb)
      exact ⟨b, hb, a, ha, Sym2.eq_swap⟩

/-- The crossing ordered pairs `(i, j)` with `i < j`, for an adjacency table `tbl`:
each crossing edge of `Y` is counted once. -/
def cutPairs {n : ℕ} (tbl : Fin n → Fin n → Bool) (Y : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧ tbl p.1 p.2 = true ∧ (p.1 ∈ Y ↔ p.2 ∉ Y))

/-- The edge boundary as a count of crossing ordered pairs `(i, j)` with `i < j`. -/
lemma card_boundary_eq_pairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tbl : Fin n → Fin n → Bool) (htbl : ∀ i j, G.Adj i j ↔ tbl i j = true)
    (Y : Finset (Fin n)) :
    (SimpleGraph.edgeBoundary G Y).card = (cutPairs tbl Y).card := by
  unfold cutPairs
  have himg : SimpleGraph.edgeBoundary G Y =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 < p.2 ∧ tbl p.1 p.2 = true ∧ (p.1 ∈ Y ↔ p.2 ∉ Y))).image
          (fun p => s(p.1, p.2)) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_boundary_iff, Finset.mem_image]
      constructor
      · rintro ⟨hadj, hsp⟩
        rcases lt_trichotomy a b with hab | rfl | hab
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, (htbl a b).mp hadj, hsp⟩, rfl⟩
        · exact absurd hadj (G.irrefl)
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, (htbl b a).mp hadj.symm,
            by tauto⟩, Sym2.eq_swap⟩
      · rintro ⟨⟨x, y⟩, hp, hxy⟩
        rw [Finset.mem_filter] at hp
        obtain ⟨-, hlt, htb, hsp⟩ := hp
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(htbl x y).mpr htb, hsp⟩
        · exact ⟨((htbl x y).mpr htb).symm, by tauto⟩
  rw [himg, Finset.card_image_of_injOn]
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq hxy
  have hp1 : x < y := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.1
  have hq1 : x' < y' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.1
  have hxy' : s(x, y) = s(x', y') := hxy
  rcases Sym2.eq_iff.mp hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · exfalso
    subst h1 h2
    exact absurd (hp1.trans hq1) (lt_irrefl _)

/-- The incident edges of `u` correspond to its neighbours. -/
lemma card_incident_eq_neighbours {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tbl : Fin n → Fin n → Bool) (htbl : ∀ i j, G.Adj i j ↔ tbl i j = true) (u : Fin n) :
    (SimpleGraph.incident G u).card =
      ((Finset.univ : Finset (Fin n)).filter (fun v => tbl u v = true)).card := by
  have himg : SimpleGraph.incident G u =
      ((Finset.univ : Finset (Fin n)).filter (fun v => tbl u v = true)).image
        (fun v => s(u, v)) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.incident, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.mem_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, hu⟩
        rcases hu with hu | hu
        · exact ⟨b, (htbl u b).mp (hu ▸ hadj), by rw [hu]⟩
        · exact ⟨a, (htbl u a).mp (hu ▸ hadj.symm), by rw [hu, Sym2.eq_swap]⟩
      · rintro ⟨v, hv, hve⟩
        rcases Sym2.eq_iff.mp hve with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(htbl _ _).mpr hv, Or.inl rfl⟩
        · exact ⟨(htbl _ _).mpr hv |>.symm, Or.inr rfl⟩
  rw [himg, Finset.card_image_of_injOn]
  intro v _ w _ hvw
  have hvw' : s(u, v) = s(u, w) := hvw
  rcases Sym2.eq_iff.mp hvw' with ⟨-, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h2.trans h1

end MaskReflection
end SnarkBounds
