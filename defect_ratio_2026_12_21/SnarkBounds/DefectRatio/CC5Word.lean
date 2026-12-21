module

public import SnarkBounds.DefectRatio.CC5Potential
public import SnarkBounds.DefectRatio.CC5PoleC
public import SnarkBounds.GraphProperties
public import Cubic.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Circular + antipodal word graph `D(W)` over `{P, C}` (`sec:cc5`)

Defines the graph `D(W) = cc5WordGraph W` for an even-length circular word
`W : Fin (2 * n) -> CC5Letter` over `{P, C}` (`1 <= n`), joining:
1. internal links inside each block (`pGraph` for `P`, `cGraph` for `C`),
2. junction edges from `(i, right lane)` to `(i + 1, left lane)` (`lane : Fin 2`),
3. antipodal diagonal edges between `(i, diag)` and `(i + n, diag)`.

Proves cubicity (`IsCubic`), exact adjacency classification, and the vertex
count formula `|V(D(W))| = 27 * a + 5 * b`.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

/-- Alphabet `{P, C}` of 5-poles for the `[25/27, 1)` construction. -/
inductive CC5Letter
  | P
  | C
  deriving DecidableEq, Repr

instance : Fintype CC5Letter where
  elems := {.P, .C}
  complete x := by cases x <;> simp

instance (n : Nat) [NeZero n] : NeZero (2 * n) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne n)⟩

/-- Number of vertices in one block of type `L`. -/
def cc5PoleSize : CC5Letter → Nat
  | .P => 27
  | .C => 5

/-- Internal link graph of one block of type `L`. -/
def cc5PoleGraph : (L : CC5Letter) → SimpleGraph (Fin (cc5PoleSize L))
  | .P => pGraph
  | .C => cGraph

instance (L : CC5Letter) : DecidableRel (cc5PoleGraph L).Adj :=
  match L with
  | .P => inferInstanceAs (DecidableRel pGraph.Adj)
  | .C => inferInstanceAs (DecidableRel cGraph.Adj)

/-- Left connector end-vertices `(l1, l2)` of block `L`. -/
def cc5Left : (L : CC5Letter) → Fin 2 → Fin (cc5PoleSize L)
  | .P, 0 => (9 : Fin 27)
  | .P, 1 => (23 : Fin 27)
  | .C, 0 => (0 : Fin 5)
  | .C, 1 => (1 : Fin 5)

/-- Right connector end-vertices `(r1, r2)` of block `L`. -/
def cc5Right : (L : CC5Letter) → Fin 2 → Fin (cc5PoleSize L)
  | .P, 0 => (18 : Fin 27)
  | .P, 1 => (10 : Fin 27)
  | .C, 0 => (2 : Fin 5)
  | .C, 1 => (4 : Fin 5)

/-- Antipodal diagonal end-vertex `s` of block `L`. -/
def cc5Diag : (L : CC5Letter) → Fin (cc5PoleSize L)
  | .P => (16 : Fin 27)
  | .C => (3 : Fin 5)

/-- All `5` terminal indices (`0..4` for `l1, l2, r1, r2, s`) of block `L`. -/
def cc5TerminalVert (L : CC5Letter) : Fin 5 → Fin (cc5PoleSize L)
  | 0 => cc5Left L 0
  | 1 => cc5Left L 1
  | 2 => cc5Right L 0
  | 3 => cc5Right L 1
  | 4 => cc5Diag L

theorem cc5TerminalVert_injective (L : CC5Letter) :
    Function.Injective (cc5TerminalVert L) := by
  intro a b h
  cases L <;> fin_cases a <;> fin_cases b <;> first | rfl | cases h

private theorem pGraph_degree_terminal (u : Fin (cc5PoleSize .P)) :
    (cc5PoleGraph .P).degree u =
      if decide (u.val = 9 ∨ u.val = 23 ∨ u.val = 18 ∨ u.val = 10 ∨ u.val = 16) then 2 else 3 := by
  have h : (List.finRange 27).all (fun v : Fin (cc5PoleSize .P) =>
      decide ((cc5PoleGraph .P).degree v =
        if decide (v.val = 9 ∨ v.val = 23 ∨ v.val = 18 ∨ v.val = 10 ∨ v.val = 16) then 2 else 3)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h u (List.mem_finRange u))

private theorem cGraph_degree_terminal (u : Fin (cc5PoleSize .C)) :
    (cc5PoleGraph .C).degree u =
      if decide (u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 4 ∨ u.val = 3) then 2 else 3 := by
  have h : (List.finRange 5).all (fun v : Fin (cc5PoleSize .C) =>
      decide ((cc5PoleGraph .C).degree v =
        if decide (v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 4 ∨ v.val = 3) then 2 else 3)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp h u (List.mem_finRange u))

theorem cc5PoleGraph_degree_iff (L : CC5Letter) (v : Fin (cc5PoleSize L)) :
    (cc5PoleGraph L).degree v =
      if ∃ j : Fin 5, cc5TerminalVert L j = v then 2 else 3 := by
  classical
  have hexP : ∀ u : Fin 27,
      (∃ j : Fin 5, cc5TerminalVert .P j = u) ↔
        (u.val = 9 ∨ u.val = 23 ∨ u.val = 18 ∨ u.val = 10 ∨ u.val = 16) := by
    intro u
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [cc5TerminalVert, cc5Left, cc5Right, cc5Diag]
    · rintro (h | h | h | h | h)
      · exact ⟨0, Fin.ext h.symm⟩
      · exact ⟨1, Fin.ext h.symm⟩
      · exact ⟨2, Fin.ext h.symm⟩
      · exact ⟨3, Fin.ext h.symm⟩
      · exact ⟨4, Fin.ext h.symm⟩
  have hexC : ∀ u : Fin 5,
      (∃ j : Fin 5, cc5TerminalVert .C j = u) ↔
        (u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 4 ∨ u.val = 3) := by
    intro u
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [cc5TerminalVert, cc5Left, cc5Right, cc5Diag]
    · rintro (h | h | h | h | h)
      · exact ⟨0, Fin.ext h.symm⟩
      · exact ⟨1, Fin.ext h.symm⟩
      · exact ⟨2, Fin.ext h.symm⟩
      · exact ⟨3, Fin.ext h.symm⟩
      · exact ⟨4, Fin.ext h.symm⟩
  cases L
  · rw [pGraph_degree_terminal v]
    simp only [hexP v, decide_eq_true_eq]
  · rw [cGraph_degree_terminal v]
    simp only [hexC v, decide_eq_true_eq]

/-- Vertices of `D(W)`: dependent pairs `(i, v)` where `i : Fin (2 * n)` and
`v : Fin (cc5PoleSize (W i))`. -/
abbrev CC5WordVertex {n : Nat} (W : Fin (2 * n) → CC5Letter) :=
  (i : Fin (2 * n)) × Fin (cc5PoleSize (W i))

/-- Internal adjacency within the same block `i`. -/
def cc5InternalRel {n : Nat} (W : Fin (2 * n) → CC5Letter)
    (x y : CC5WordVertex W) : Prop :=
  ∃ h : x.1 = y.1, (cc5PoleGraph (W x.1)).Adj x.2 (h ▸ y.2)

/-- Circular junction relation between `(i, right lane)` and `(i + 1, left lane)`. -/
def cc5JunctionRel {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (x y : CC5WordVertex W) : Prop :=
  ∃ i : Fin (2 * n), ∃ lane : Fin 2,
    (x = ⟨i, cc5Right (W i) lane⟩ ∧ y = ⟨i + 1, cc5Left (W (i + 1)) lane⟩) ∨
    (y = ⟨i, cc5Right (W i) lane⟩ ∧ x = ⟨i + 1, cc5Left (W (i + 1)) lane⟩)

/-- Antipodal shift by `n` in `Fin (2 * n)` (for `n ≥ 1`, an involution without fixed points). -/
def cc5Opp {n : Nat} [NeZero n] (i : Fin (2 * n)) : Fin (2 * n) :=
  i + ⟨n, by have := NeZero.pos n; omega⟩

theorem cc5Opp_val {n : Nat} [NeZero n] (i : Fin (2 * n)) :
    (cc5Opp i).val = if i.val < n then i.val + n else i.val - n := by
  have hn : 0 < n := NeZero.pos n
  have hi := i.isLt
  dsimp [cc5Opp, Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val + n = (i.val - n) + 1 * (2 * n) by omega, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem cc5Opp_opp {n : Nat} [NeZero n] (i : Fin (2 * n)) :
    cc5Opp (cc5Opp i) = i := by
  have hn : 0 < n := NeZero.pos n
  have hi := i.isLt
  apply Fin.ext
  rw [cc5Opp_val, cc5Opp_val]
  split_ifs <;> omega

theorem cc5Opp_ne_self {n : Nat} [NeZero n] (i : Fin (2 * n)) :
    cc5Opp i ≠ i := by
  intro h
  have hn : 0 < n := NeZero.pos n
  have hv := congrArg Fin.val h
  rw [cc5Opp_val] at hv
  split_ifs at hv <;> omega

theorem cc5Succ_val {n : Nat} (hn : 2 ≤ n) (i : Fin (2 * n)) :
    (letI : NeZero n := ⟨by omega⟩; i + 1).val = if i.val + 1 < 2 * n then i.val + 1 else 0 := by
  have : NeZero n := ⟨by omega⟩
  have hmod1 : (1 : Nat) % (2 * n) = 1 := Nat.mod_eq_of_lt (by omega)
  change (i.val + (1 : Nat) % (2 * n)) % (2 * n) = _
  rw [hmod1]
  have hi := i.isLt
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = 2 * n := by omega
    rw [this, Nat.mod_self]

theorem cc5Succ_ne_self {n : Nat} [NeZero n] (i : Fin (2 * n)) :
    i + 1 ≠ i := by
  intro h
  have hn : 0 < n := NeZero.pos n
  have hv := congrArg Fin.val h
  have hmod1 : (1 : Nat) % (2 * n) = 1 := Nat.mod_eq_of_lt (by omega)
  change (i.val + (1 : Nat) % (2 * n)) % (2 * n) = i.val at hv
  rw [hmod1] at hv
  have hi := i.isLt
  by_cases hlt : i.val + 1 < 2 * n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : i.val + 1 = 2 * n := by omega
    rw [this, Nat.mod_self] at hv; omega

/-- Antipodal diagonal relation joining `(i, diag)` and `(cc5Opp i, diag)`. -/
def cc5DiagRel {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (x y : CC5WordVertex W) : Prop :=
  ∃ i : Fin (2 * n),
    x = ⟨i, cc5Diag (W i)⟩ ∧ y = ⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩

/-- Combined incidence relation of `D(W)`. -/
def cc5WordRel {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (x y : CC5WordVertex W) : Prop :=
  cc5InternalRel W x y ∨ cc5JunctionRel W x y ∨ cc5DiagRel W x y

instance cc5InternalRelDecidable {n : Nat} (W : Fin (2 * n) → CC5Letter) :
    DecidableRel (cc5InternalRel W) := fun x y => by
  by_cases h : x.1 = y.1
  · apply decidable_of_iff ((cc5PoleGraph (W x.1)).Adj x.2 (h ▸ y.2))
    constructor
    · exact fun hadj => ⟨h, hadj⟩
    · rintro ⟨h', hadj⟩
      have hh : h' = h := Subsingleton.elim _ _
      simpa [hh] using hadj
  · exact isFalse (fun hex => h hex.1)

instance cc5JunctionRelDecidable {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter) :
    DecidableRel (cc5JunctionRel W) := fun x y => by
  unfold cc5JunctionRel
  infer_instance

instance cc5DiagRelDecidable {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter) :
    DecidableRel (cc5DiagRel W) := fun x y => by
  unfold cc5DiagRel
  infer_instance

instance cc5WordRelDecidable {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter) :
    DecidableRel (cc5WordRel W) := fun x y => by
  unfold cc5WordRel
  infer_instance

/-- The graph `D(W)` for a circular word `W` over `{P, C}` of even length `2 * n`. -/
def cc5WordGraph {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter) :
    SimpleGraph (CC5WordVertex W) :=
  SimpleGraph.fromRel (cc5WordRel W)

instance cc5WordGraphDecidableAdj {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter) :
    DecidableRel (cc5WordGraph W).Adj := fun x y => by
  change Decidable (x ≠ y ∧ (cc5WordRel W x y ∨ cc5WordRel W y x))
  infer_instance

theorem cc5WordGraph_adj_iff {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter)
    (x y : CC5WordVertex W) :
    (cc5WordGraph W).Adj x y ↔ cc5InternalRel W x y ∨ cc5JunctionRel W x y ∨ cc5DiagRel W x y := by
  rw [cc5WordGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hxy | hyx⟩
    · exact hxy
    · rcases hyx with ⟨h1, hadj⟩ | hjunc | ⟨i, rfl, rfl⟩
      · left
        refine ⟨h1.symm, ?_⟩
        cases y; cases x; dsimp at h1 hadj; subst h1
        exact hadj.symm
      · right; left
        obtain ⟨i, lane, h | h⟩ := hjunc
        · exact ⟨i, lane, Or.inr ⟨h.1, h.2⟩⟩
        · exact ⟨i, lane, Or.inl ⟨h.1, h.2⟩⟩
      · right; right
        exact ⟨cc5Opp i, rfl, by rw [cc5Opp_opp]⟩
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst heq
    rcases h with ⟨h1, hadj⟩ | ⟨i, lane, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ | ⟨i, hx, hy⟩
    · exact (cc5PoleGraph (W x.1)).loopless.irrefl _ hadj
    · have := congrArg (fun z : CC5WordVertex W => z.1) (hx.symm.trans hy)
      exact cc5Succ_ne_self i this.symm
    · have := congrArg (fun z : CC5WordVertex W => z.1) (hx.symm.trans hy)
      exact cc5Succ_ne_self i this
    · have := congrArg (fun z : CC5WordVertex W => z.1) (hx.symm.trans hy)
      exact cc5Opp_ne_self i this.symm

/-- Number of `P` blocks in a word `W`. -/
def cc5CountP {m : Nat} (W : Fin m → CC5Letter) : Nat :=
  (univ.filter fun i : Fin m => W i = .P).card

/-- Number of `C` blocks in a word `W`. -/
def cc5CountC {m : Nat} (W : Fin m → CC5Letter) : Nat :=
  (univ.filter fun i : Fin m => W i = .C).card

theorem cc5CountP_add_countC {m : Nat} (W : Fin m → CC5Letter) :
    cc5CountP W + cc5CountC W = m := by
  unfold cc5CountP cc5CountC
  rw [← Finset.card_union_of_disjoint]
  · have huniv : univ.filter (fun i : Fin m => W i = .P) ∪ univ.filter (fun i : Fin m => W i = .C) = univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases hW : W i <;> simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    cases h2.2

theorem cc5WordVertex_card {n : Nat} (W : Fin (2 * n) → CC5Letter) :
    Fintype.card (CC5WordVertex W) = 27 * cc5CountP W + 5 * cc5CountC W := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsplit : ∑ i : Fin (2 * n), cc5PoleSize (W i) =
      (∑ i ∈ univ.filter (fun i => W i = .P), cc5PoleSize (W i)) +
        ∑ i ∈ univ.filter (fun i => W i = .C), cc5PoleSize (W i) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => W i = .P)]
    congr 1
    apply Finset.sum_congr
    · ext i; cases hW : W i <;> simp [hW]
    · intro _ _; rfl
  rw [hsplit]
  have hP : ∑ i ∈ univ.filter (fun i => W i = .P), cc5PoleSize (W i) = 27 * cc5CountP W := by
    trans ∑ _i ∈ univ.filter (fun i => W i = .P), 27
    · apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]; rfl
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  have hC : ∑ i ∈ univ.filter (fun i => W i = .C), cc5PoleSize (W i) = 5 * cc5CountC W := by
    trans ∑ _i ∈ univ.filter (fun i => W i = .C), 5
    · apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]; rfl
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  rw [hP, hC]

private theorem cc5BlockEmbedding_injective {n : Nat} (W : Fin (2 * n) → CC5Letter) (i : Fin (2 * n)) :
    Function.Injective (fun u : Fin (cc5PoleSize (W i)) => (⟨i, u⟩ : CC5WordVertex W)) := by
  intro a b h
  cases h
  rfl

theorem cc5WordGraph_cubic {n : Nat} [NeZero n] (W : Fin (2 * n) → CC5Letter) :
    IsCubic (cc5WordGraph W) := by
  intro x
  rcases x with ⟨i, u⟩
  let G := cc5WordGraph W
  let G0 := cc5PoleGraph (W i)
  have hdeg0 := cc5PoleGraph_degree_iff (W i) u
  let intN : Finset (CC5WordVertex W) :=
    (G0.neighborFinset u).map ⟨fun v => ⟨i, v⟩, cc5BlockEmbedding_injective W i⟩
  have hint_mem (y : CC5WordVertex W) : y ∈ intN ↔ cc5InternalRel W ⟨i, u⟩ y := by
    simp only [intN, Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨rfl, hv⟩
    · rintro ⟨h1, hadj⟩
      rcases y with ⟨j, v⟩
      dsimp at h1
      subst h1
      exact ⟨v, hadj, rfl⟩
  have hint_card : intN.card = G0.degree u := by
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
  let extN : Finset (CC5WordVertex W) :=
    if u = cc5Left (W i) 0 then {⟨i - 1, cc5Right (W (i - 1)) 0⟩}
    else if u = cc5Left (W i) 1 then {⟨i - 1, cc5Right (W (i - 1)) 1⟩}
    else if u = cc5Right (W i) 0 then {⟨i + 1, cc5Left (W (i + 1)) 0⟩}
    else if u = cc5Right (W i) 1 then {⟨i + 1, cc5Left (W (i + 1)) 1⟩}
    else if u = cc5Diag (W i) then {⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩}
    else ∅
  have hinj := cc5TerminalVert_injective (W i)
  have hne_idx : ∀ a b : Fin 5, a ≠ b →
      cc5TerminalVert (W i) a ≠ cc5TerminalVert (W i) b :=
    fun a b hab he => hab (hinj he)
  have hL01 : cc5Left (W i) 0 ≠ cc5Left (W i) 1 := hne_idx 0 1 (by decide)
  have hL0R0 : cc5Left (W i) 0 ≠ cc5Right (W i) 0 := hne_idx 0 2 (by decide)
  have hL0R1 : cc5Left (W i) 0 ≠ cc5Right (W i) 1 := hne_idx 0 3 (by decide)
  have hL0D : cc5Left (W i) 0 ≠ cc5Diag (W i) := hne_idx 0 4 (by decide)
  have hL1R0 : cc5Left (W i) 1 ≠ cc5Right (W i) 0 := hne_idx 1 2 (by decide)
  have hL1R1 : cc5Left (W i) 1 ≠ cc5Right (W i) 1 := hne_idx 1 3 (by decide)
  have hL1D : cc5Left (W i) 1 ≠ cc5Diag (W i) := hne_idx 1 4 (by decide)
  have hR0R1 : cc5Right (W i) 0 ≠ cc5Right (W i) 1 := hne_idx 2 3 (by decide)
  have hR0D : cc5Right (W i) 0 ≠ cc5Diag (W i) := hne_idx 2 4 (by decide)
  have hR1D : cc5Right (W i) 1 ≠ cc5Diag (W i) := hne_idx 3 4 (by decide)
  have hsigma : ∀ {k : Fin (2 * n)} {v : Fin (cc5PoleSize (W k))},
      (⟨i, u⟩ : CC5WordVertex W) = ⟨k, v⟩ → ∃ hk : i = k, u = hk ▸ v := by
    intro k v h; cases h; exact ⟨rfl, rfl⟩
  have hjunc_iff (y : CC5WordVertex W) :
      cc5JunctionRel W ⟨i, u⟩ y ↔
        (∃ l : Fin 2, u = cc5Right (W i) l ∧ y = ⟨i + 1, cc5Left (W (i + 1)) l⟩) ∨
        (∃ l : Fin 2, u = cc5Left (W i) l ∧ y = ⟨i - 1, cc5Right (W (i - 1)) l⟩) := by
    constructor
    · rintro ⟨k, l, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
      · left; obtain ⟨rfl, hu⟩ := hsigma hx; exact ⟨l, hu, hy⟩
      · right
        have hki : k = i - 1 := eq_sub_of_add_eq (congrArg Sigma.fst hx).symm
        subst hki
        rw [sub_add_cancel] at hx
        obtain ⟨_, hu⟩ := hsigma hx
        exact ⟨l, hu, hy⟩
    · rintro (⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩)
      · exact ⟨i, l, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨i - 1, l, Or.inr ⟨rfl, ?_⟩⟩
        rw [sub_add_cancel]
  have hdiag_iff (y : CC5WordVertex W) :
      cc5DiagRel W ⟨i, u⟩ y ↔ u = cc5Diag (W i) ∧ y = ⟨cc5Opp i, cc5Diag (W (cc5Opp i))⟩ := by
    constructor
    · rintro ⟨k, hx, hy⟩; obtain ⟨rfl, hu⟩ := hsigma hx; exact ⟨hu, hy⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨i, rfl, rfl⟩
  have hext_mem (y : CC5WordVertex W) :
      y ∈ extN ↔ cc5JunctionRel W ⟨i, u⟩ y ∨ cc5DiagRel W ⟨i, u⟩ y := by
    rw [hjunc_iff, hdiag_iff]
    by_cases h0 : u = cc5Left (W i) 0
    · simp only [extN, h0, ↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro rfl; left; right; exact ⟨0, rfl, rfl⟩
      · rintro ((⟨l, hu, _⟩ | ⟨l, hu, hy⟩) | ⟨hu, _⟩)
        · fin_cases l <;> [exact absurd hu hL0R0; exact absurd hu hL0R1]
        · fin_cases l
          · exact hy
          · exact absurd hu hL01
        · exact absurd hu hL0D
    · by_cases h1 : u = cc5Left (W i) 1
      · simp only [extN, h1, hL01.symm, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro rfl; left; right; exact ⟨1, rfl, rfl⟩
        · rintro ((⟨l, hu, _⟩ | ⟨l, hu, hy⟩) | ⟨hu, _⟩)
          · fin_cases l <;> [exact absurd hu hL1R0; exact absurd hu hL1R1]
          · fin_cases l
            · exact absurd hu hL01.symm
            · exact hy
          · exact absurd hu hL1D
      · by_cases h2 : u = cc5Right (W i) 0
        · simp only [extN, h2, hL0R0.symm, hL1R0.symm, ↓reduceIte, Finset.mem_singleton]
          constructor
          · rintro rfl; left; left; exact ⟨0, rfl, rfl⟩
          · rintro ((⟨l, hu, hy⟩ | ⟨l, hu, _⟩) | ⟨hu, _⟩)
            · fin_cases l
              · exact hy
              · exact absurd hu hR0R1
            · fin_cases l <;> [exact absurd hu hL0R0.symm; exact absurd hu hL1R0.symm]
            · exact absurd hu hR0D
        · by_cases h3 : u = cc5Right (W i) 1
          · simp only [extN, h3, hL0R1.symm, hL1R1.symm, hR0R1.symm,
              ↓reduceIte, Finset.mem_singleton]
            constructor
            · rintro rfl; left; left; exact ⟨1, rfl, rfl⟩
            · rintro ((⟨l, hu, hy⟩ | ⟨l, hu, _⟩) | ⟨hu, _⟩)
              · fin_cases l
                · exact absurd hu hR0R1.symm
                · exact hy
              · fin_cases l <;> [exact absurd hu hL0R1.symm; exact absurd hu hL1R1.symm]
              · exact absurd hu hR1D
          · by_cases h4 : u = cc5Diag (W i)
            · simp only [extN, h4, hL0D.symm, hL1D.symm, hR0D.symm, hR1D.symm,
                ↓reduceIte, Finset.mem_singleton]
              constructor
              · rintro rfl; right; exact ⟨trivial, rfl⟩
              · rintro ((⟨l, hu, _⟩ | ⟨l, hu, _⟩) | ⟨_, hy⟩)
                · fin_cases l <;> [exact absurd hu hR0D.symm; exact absurd hu hR1D.symm]
                · fin_cases l <;> [exact absurd hu hL0D.symm; exact absurd hu hL1D.symm]
                · exact hy
            · simp only [extN, h0, h1, h2, h3, h4, ↓reduceIte, Finset.notMem_empty, false_iff, not_or]
              refine ⟨⟨?_, ?_⟩, fun ⟨hu, _⟩ => hu⟩
              · rintro ⟨l, hu, _⟩; fin_cases l <;> [exact h2 hu; exact h3 hu]
              · rintro ⟨l, hu, _⟩; fin_cases l <;> [exact h0 hu; exact h1 hu]
  have hdisj : Disjoint intN extN := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [hint_mem] at hy1
    rw [hext_mem] at hy2
    have hyi : y.1 = i := hy1.1.symm
    rcases hy2 with ⟨k, l, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ | ⟨k, hx, hy⟩
    · have hk : i = k := congrArg (fun z : CC5WordVertex W => z.1) hx
      have hyk : y.1 = k + 1 := congrArg (fun z : CC5WordVertex W => z.1) hy
      exact cc5Succ_ne_self k (calc k + 1 = y.1 := hyk.symm
        _ = i := hyi
        _ = k := hk)
    · have hk : i = k + 1 := congrArg (fun z : CC5WordVertex W => z.1) hx
      have hyk : y.1 = k := congrArg (fun z : CC5WordVertex W => z.1) hy
      exact cc5Succ_ne_self k (calc k + 1 = i := hk.symm
        _ = y.1 := hyi.symm
        _ = k := hyk)
    · have hk : i = k := congrArg (fun z : CC5WordVertex W => z.1) hx
      have hyk : y.1 = cc5Opp k := congrArg (fun z : CC5WordVertex W => z.1) hy
      exact cc5Opp_ne_self k (calc cc5Opp k = y.1 := hyk.symm
        _ = i := hyi
        _ = k := hk)
  have hunion : G.neighborFinset ⟨i, u⟩ = intN ∪ extN := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, cc5WordGraph_adj_iff, Finset.mem_union, hint_mem, hext_mem]
  have hterm_ext : (∃ j : Fin 5, cc5TerminalVert (W i) j = u) → extN.card = 1 := by
    intro hex
    have hcases : u = cc5Left (W i) 0 ∨ u = cc5Left (W i) 1 ∨ u = cc5Right (W i) 0 ∨
        u = cc5Right (W i) 1 ∨ u = cc5Diag (W i) := by
      obtain ⟨j, rfl⟩ := hex
      fin_cases j <;> simp [cc5TerminalVert]
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · simp [extN, h0]
    · simp [extN, h1, hL01.symm]
    · simp [extN, h2, hL0R0.symm, hL1R0.symm]
    · simp [extN, h3, hL0R1.symm, hL1R1.symm, hR0R1.symm]
    · simp [extN, h4, hL0D.symm, hL1D.symm, hR0D.symm, hR1D.symm]
  have hnonterm_ext : ¬ (∃ j : Fin 5, cc5TerminalVert (W i) j = u) → extN.card = 0 := by
    intro hne
    have h0 : u ≠ cc5Left (W i) 0 := fun h => hne ⟨0, h.symm⟩
    have h1 : u ≠ cc5Left (W i) 1 := fun h => hne ⟨1, h.symm⟩
    have h2 : u ≠ cc5Right (W i) 0 := fun h => hne ⟨2, h.symm⟩
    have h3 : u ≠ cc5Right (W i) 1 := fun h => hne ⟨3, h.symm⟩
    have h4 : u ≠ cc5Diag (W i) := fun h => hne ⟨4, h.symm⟩
    simp [extN, h0, h1, h2, h3, h4]
  rw [SimpleGraph.incident_card_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    hunion, Finset.card_union_of_disjoint hdisj, hint_card, hdeg0]
  by_cases hex : ∃ j : Fin 5, cc5TerminalVert (W i) j = u
  · simp [hex, hterm_ext hex]
  · simp [hex, hnonterm_ext hex]

end SnarkBounds.DefectRatio
