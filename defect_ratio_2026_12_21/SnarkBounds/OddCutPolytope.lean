module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Cubic.Basic
public import Cubic.Matching.External.Edmonds
public import SnarkBounds.Basic
public import SnarkBounds.CyclicConnectivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

/-!
# Odd cuts with a forest side and fractional perfect matchings at cyclic connectivity `c`

Paper: `defect_ratio/defect_ratio.tex`, Section 2.

* `SnarkBounds.sum_edgeBoundary_ge_one_of_acyclic` is Lemma `lem:forest-side`: for a nonnegative
  edge weighting with all vertex sums `1`, every odd `S` whose induced graph is a forest has
  `x(delta S) >= 1`. It holds for any finite simple graph.
* `SnarkBounds.isFractionalPerfectMatching_of_cyclicallyAtLeast` is Lemma `lem:cc-polytope`: for a
  cubic graph of cyclic connectivity at least `c`, every edge weighting with vertex sums `1` and all
  weights at least `1/c` is a fractional perfect matching. The paper assumes `c >= 3`; the proof
  below uses only `c >= 1` (the hypothesis `3 <= c` is kept for fidelity).

The weighting is `w : Sym2 V -> Q`, as in `Cubic.Matching.IsFractionalPerfectMatching`. Only edge
values enter the statements: `hzero` in the second lemma says that the weighting vanishes off `E(G)`.
-/

open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership of the edge `s(a, b)` in the boundary of `S`. -/
lemma mem_edgeBoundary_mk_iff (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (a b : V) :
    s(a, b) ∈ SimpleGraph.edgeBoundary G S ↔
      G.Adj a b ∧ ((a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S)) := by
  unfold SimpleGraph.edgeBoundary
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨hadj, u, hu, w, hw, he⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      subst h2
      exact ⟨hadj, Or.inl ⟨hu, hw⟩⟩
    · subst h1
      subst h2
      exact ⟨hadj, Or.inr ⟨hw, hu⟩⟩
  · rintro ⟨hadj, h | h⟩
    · exact ⟨hadj, a, h.1, b, h.2, rfl⟩
    · exact ⟨hadj, b, h.2, a, h.1, Sym2.eq_swap⟩

/-- Complementing the shore does not change the edge boundary. -/
lemma edgeBoundary_univ_sdiff (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    SimpleGraph.edgeBoundary G (univ \ X) = SimpleGraph.edgeBoundary G X := by
  ext e
  obtain ⟨a, b, rfl⟩ := sym2_exists e
  rw [mem_edgeBoundary_mk_iff, mem_edgeBoundary_mk_iff]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  tauto

/-- The signed contribution of the edge `s(a, b)`: the two endpoint values of `ε`. -/
lemma sum_ite_mem_pair {𝕜 : Type*} [CommRing 𝕜] (ε : V → ℤ) (a b : V) (hab : a ≠ b) :
    ∑ v, (if v ∈ s(a, b) then (ε v : 𝕜) else 0) = (ε a : 𝕜) + (ε b : 𝕜) := by
  rw [Fintype.sum_eq_add a b hab]
  · simp
  · rintro v ⟨hva, hvb⟩
    simp [Sym2.mem_iff, hva, hvb]

/-- Double counting: `sum_v g(v) x(delta v)` equals `sum_e x(e) (g(a) + g(b))` over the edges
`e = s(a,b)` of `G`, with `g = ε` cast to `Q`. -/
lemma sum_vertex_mul_incident {𝕜 : Type*} [CommRing 𝕜] (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → 𝕜)
    (ε : V → ℤ) :
    ∑ v, (ε v : 𝕜) * ∑ e ∈ SimpleGraph.incident G v, x e =
      ∑ e ∈ G.edgeFinset, x e * ∑ v, (if v ∈ e then (ε v : 𝕜) else 0) := by
  simp only [SimpleGraph.incident, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

/-- Signed-sum inequality (the core of the forest-side argument). Let `ε` take values `±1` on `S`,
vanish off `S`, and take opposite values at the ends of every edge of `G[S]`. Then
`sum_{v in S} ε(v) <= x(delta S)`. -/
lemma signed_sum_le_edgeBoundary {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → 𝕜)
    (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e)
    (hvert : ∀ v, ∑ e ∈ SimpleGraph.incident G v, x e = 1)
    (S : Finset V) (ε : V → ℤ)
    (hout : ∀ v, v ∉ S → ε v = 0)
    (hin : ∀ v ∈ S, ε v = 1 ∨ ε v = -1)
    (hproper : ∀ u w, G.Adj u w → u ∈ S → w ∈ S → ε u + ε w = 0) :
    ((∑ v ∈ S, ε v : ℤ) : 𝕜) ≤ ∑ e ∈ SimpleGraph.edgeBoundary G S, x e := by
  have hsum : ∑ v ∈ S, (ε v : 𝕜) = ∑ v, (ε v : 𝕜) * ∑ e ∈ SimpleGraph.incident G v, x e := by
    simp only [hvert, mul_one]
    apply Finset.sum_subset (Finset.subset_univ S)
    intro v _ hv
    simp [hout v hv]
  have hcast : ((∑ v ∈ S, ε v : ℤ) : 𝕜) = ∑ v ∈ S, (ε v : 𝕜) := by
    push_cast
    rfl
  rw [hcast, hsum, sum_vertex_mul_incident]
  have hBsub : SimpleGraph.edgeBoundary G S ⊆ G.edgeFinset := Finset.filter_subset _ _
  calc ∑ e ∈ G.edgeFinset, x e * ∑ v, (if v ∈ e then (ε v : 𝕜) else 0)
      ≤ ∑ e ∈ G.edgeFinset, (if e ∈ SimpleGraph.edgeBoundary G S then x e else 0) := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨a, b, rfl⟩ := sym2_exists e
        have hadj : G.Adj a b := by simpa using he
        have hxe : 0 ≤ x s(a, b) := hx _ he
        rw [sum_ite_mem_pair ε a b hadj.ne]
        by_cases hB : s(a, b) ∈ SimpleGraph.edgeBoundary G S
        · rw [ite_eq_left hB]
          rcases (mem_edgeBoundary_mk_iff G S a b).mp hB |>.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hb0 : (ε b : 𝕜) = 0 := by rw [hout b hb]; simp
            have hea : (ε a : 𝕜) ≤ 1 := by
              rcases hin a ha with h | h <;> simp [h]
            rw [hb0, add_zero]
            exact mul_le_of_le_one_right hxe hea
          · have ha0 : (ε a : 𝕜) = 0 := by rw [hout a ha]; simp
            have heb : (ε b : 𝕜) ≤ 1 := by
              rcases hin b hb with h | h <;> simp [h]
            rw [ha0, zero_add]
            exact mul_le_of_le_one_right hxe heb
        · rw [ite_eq_right hB]
          have hz : (ε a : 𝕜) + (ε b : 𝕜) = 0 := by
            by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
            · exact_mod_cast hproper a b hadj ha hb
            · exact absurd ((mem_edgeBoundary_mk_iff G S a b).mpr ⟨hadj, Or.inl ⟨ha, hb⟩⟩) hB
            · exact absurd ((mem_edgeBoundary_mk_iff G S a b).mpr ⟨hadj, Or.inr ⟨ha, hb⟩⟩) hB
            · simp [hout a ha, hout b hb]
          rw [hz, mul_zero]
    _ = ∑ e ∈ SimpleGraph.edgeBoundary G S, x e := by
        rw [← Finset.sum_filter (fun e => e ∈ SimpleGraph.edgeBoundary G S),
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBsub]

/-- **Lemma `lem:forest-side`** (odd cuts with a forest side). Let `x` be a nonnegative edge
weighting, with values in any linearly ordered field (for instance `ℝ` or `ℚ`), of a finite simple graph `G` whose vertex sums all equal `1`. If `S` has odd size and
`G[S]` is a forest, then `x(delta S) >= 1`. -/
theorem sum_edgeBoundary_ge_one_of_acyclic {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → 𝕜) (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e)
    (hvert : ∀ v, ∑ e ∈ SimpleGraph.incident G v, x e = 1)
    (S : Finset V) (hodd : Odd S.card) (hS : (G.induce (S : Set V)).IsAcyclic) :
    1 ≤ ∑ e ∈ SimpleGraph.edgeBoundary G S, x e := by
  -- A proper 2-colouring of the forest G[S] (Mathlib), extended by the value 0 outside S.
  let c := hS.coloringTwo
  let col : V → Fin 2 := fun v => if h : v ∈ S then c ⟨v, h⟩ else 0
  let ε : V → ℤ := fun v => if v ∈ S then (if col v = 0 then 1 else -1) else 0
  have hout : ∀ v, v ∉ S → ε v = 0 := fun v hv => ite_eq_right hv
  have hin : ∀ v ∈ S, ε v = 1 ∨ ε v = -1 := by
    intro v hv
    simp only [ε, ite_eq_left hv]
    split_ifs <;> simp
  have hproper : ∀ u w, G.Adj u w → u ∈ S → w ∈ S → ε u + ε w = 0 := by
    intro u w huw hu hw
    have hne : col u ≠ col w := by
      have := c.valid (show (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨w, hw⟩ from huw)
      simpa [col, hu, hw] using this
    have h2 : ∀ p q : Fin 2, p ≠ q →
        (if p = 0 then (1 : ℤ) else -1) + (if q = 0 then (1 : ℤ) else -1) = 0 := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp_all
    simp only [ε, ite_eq_left hu, ite_eq_left hw]
    exact h2 _ _ hne
  -- Colour classes: P (colour 0) and N (colour 1) partition S, and sum of eps over S is |P| - |N|.
  have hsplit : (S.filter (fun v => col v = 0)).card + (S.filter (fun v => ¬ col v = 0)).card
      = S.card := Finset.card_filter_add_card_filter_not _
  have hD : ∑ v ∈ S, ε v
      = ((S.filter (fun v => col v = 0)).card : ℤ) - (S.filter (fun v => ¬ col v = 0)).card := by
    have h1 : ∑ v ∈ S, ε v = ∑ v ∈ S, (if col v = 0 then (1 : ℤ) else -1) :=
      Finset.sum_congr rfl fun v hv => by simp only [ε, ite_eq_left hv]
    rw [h1, Finset.sum_ite]
    simp [Finset.sum_const]
    ring
  have hD0 : ∑ v ∈ S, ε v ≠ 0 := by
    rw [hD]
    obtain ⟨k, hk⟩ := hodd
    omega
  have hA := signed_sum_le_edgeBoundary G x hx hvert S ε hout hin hproper
  rcases lt_or_gt_of_ne hD0 with hneg | hpos
  · -- Sum of -eps over S is at least 1.
    have hA' : ((∑ v ∈ S, -ε v : ℤ) : 𝕜) ≤ ∑ e ∈ SimpleGraph.edgeBoundary G S, x e :=
      signed_sum_le_edgeBoundary G x hx hvert S (fun v => -ε v)
        (fun v hv => by simp [hout v hv])
        (fun v hv => by rcases hin v hv with h | h <;> simp [h])
        (fun u w huw hu hw => by have h := hproper u w huw hu hw; omega)
    have hint : (1 : ℤ) ≤ ∑ v ∈ S, -ε v := by
      rw [Finset.sum_neg_distrib]
      omega
    have hq : (1 : 𝕜) ≤ ((∑ v ∈ S, -ε v : ℤ) : 𝕜) := by exact_mod_cast hint
    linarith
  · have hint : (1 : ℤ) ≤ ∑ v ∈ S, ε v := by omega
    have hq : (1 : 𝕜) ≤ ((∑ v ∈ S, ε v : ℤ) : 𝕜) := by exact_mod_cast hint
    linarith

/-- The odd-cut part of Lemma `lem:cc-polytope`, for weightings with values in any linearly
ordered field (in particular `ℝ`). Let `c >= 3` and let `G` be a cubic graph of cyclic
connectivity at least `c`. If an edge weighting `w` has all vertex sums `1` and all edge weights
at least `1/c`, then every odd cut has weight at least `1`. -/
theorem odd_cut_ge_one_of_cyclicallyAtLeast {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : IsCubic G)
    (c : ℕ) (hc : 3 ≤ c) (hconn : CyclicallyAtLeast G c) (w : Sym2 V → 𝕜)
    (hvert : ∀ v, ∑ e ∈ SimpleGraph.incident G v, w e = 1)
    (hlow : ∀ e ∈ G.edgeFinset, 1 / (c : 𝕜) ≤ w e)
    (X : Finset V) (hX : Odd X.card) :
    1 ≤ ∑ e ∈ SimpleGraph.edgeBoundary G X, w e := by
  have hcpos : (0 : 𝕜) < c := by exact_mod_cast (by omega : 0 < c)
  have hnonneg : ∀ e ∈ G.edgeFinset, 0 ≤ w e := fun e he =>
    le_trans (by positivity) (hlow e he)
  by_cases hbig : c ≤ (SimpleGraph.edgeBoundary G X).card
  · -- A large odd cut: each of its edges has weight at least 1/c.
    have hsum : ∑ e ∈ SimpleGraph.edgeBoundary G X, (1 / (c : 𝕜))
        ≤ ∑ e ∈ SimpleGraph.edgeBoundary G X, w e :=
      Finset.sum_le_sum fun e he => hlow e (Finset.mem_filter.mp he).1
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hbig' : (c : 𝕜) ≤ ((SimpleGraph.edgeBoundary G X).card : 𝕜) := by exact_mod_cast hbig
    have hone : (1 : 𝕜) ≤ ((SimpleGraph.edgeBoundary G X).card : 𝕜) * (1 / (c : 𝕜)) := by
      rw [mul_one_div, le_div_iff₀ hcpos, one_mul]
      exact hbig'
    linarith
  · -- A small odd cut is not cycle-separating, so one side is a forest.
    have hnot : ¬ SimpleGraph.IsCyclicCut G X := fun h => hbig (hconn X h)
    have hXne : X.Nonempty := Finset.card_pos.mp hX.pos
    have hEven : Fintype.card V % 2 = 0 := Nat.even_iff.mp (even_card_of_cubic G hcubic)
    have hcompl_card : (univ \ X).card = Fintype.card V - X.card := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl]
    have hXle : X.card ≤ Fintype.card V := Finset.card_le_univ X
    have hXodd : X.card % 2 = 1 := Nat.odd_iff.mp hX
    have hcomplOdd : Odd (univ \ X).card := by
      rw [Nat.odd_iff]
      omega
    have hcomplne : (univ \ X).Nonempty := Finset.card_pos.mp hcomplOdd.pos
    have hshore : ¬ SimpleGraph.cyclicShore G X ∨ ¬ SimpleGraph.cyclicShore G (univ \ X) := by
      by_contra hboth
      rw [not_or, not_not, not_not] at hboth
      exact hnot ⟨hXne, hcomplne, hboth.1, hboth.2⟩
    rcases hshore with h | h
    · exact sum_edgeBoundary_ge_one_of_acyclic G w hnonneg hvert X hX (not_not.mp h)
    · have h1 := sum_edgeBoundary_ge_one_of_acyclic G w hnonneg hvert (univ \ X) hcomplOdd
        (not_not.mp h)
      rwa [edgeBoundary_univ_sdiff] at h1

/-- **Lemma `lem:cc-polytope`** (fractional perfect matchings at cyclic connectivity `c`), in the
rational form of `Cubic.Matching.IsFractionalPerfectMatching`. Let `c >= 3` and let `G` be a
cubic graph of cyclic connectivity at least `c`. Every edge weighting `w` (vanishing off `E(G)`)
with all vertex sums `1` and all edge weights at least `1/c` is a fractional perfect matching.
For real weightings, `odd_cut_ge_one_of_cyclicallyAtLeast` gives the odd-cut condition. -/
theorem isFractionalPerfectMatching_of_cyclicallyAtLeast (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcubic : IsCubic G) (c : ℕ) (hc : 3 ≤ c)
    (hconn : CyclicallyAtLeast G c)
    (w : Sym2 V → ℚ) (hzero : ∀ e ∉ G.edgeFinset, w e = 0)
    (hvert : ∀ v, ∑ e ∈ SimpleGraph.incident G v, w e = 1)
    (hlow : ∀ e ∈ G.edgeFinset, 1 / (c : ℚ) ≤ w e) :
    Cubic.Matching.IsFractionalPerfectMatching G w := by
  have hcpos : (0 : ℚ) < c := by exact_mod_cast (by omega : 0 < c)
  have hnonneg : ∀ e ∈ G.edgeFinset, 0 ≤ w e := fun e he =>
    le_trans (by positivity) (hlow e he)
  have hle : ∀ e ∈ G.edgeFinset, w e ≤ 1 := by
    intro e he
    obtain ⟨a, b, rfl⟩ := sym2_exists e
    have hmem : s(a, b) ∈ SimpleGraph.incident G a :=
      (SimpleGraph.mem_incident G a _).2 ⟨he, Sym2.mem_mk_left a b⟩
    calc w s(a, b) ≤ ∑ f ∈ SimpleGraph.incident G a, w f :=
          Finset.single_le_sum (f := w)
            (fun f hf => hnonneg f ((SimpleGraph.mem_incident G a f).1 hf).1) hmem
      _ = 1 := hvert a
  exact ⟨fun e he => ⟨hnonneg e he, hle e he⟩, hzero, hvert,
    fun X hX => odd_cut_ge_one_of_cyclicallyAtLeast G hcubic c hc hconn w hvert hlow X hX⟩

end SnarkBounds
