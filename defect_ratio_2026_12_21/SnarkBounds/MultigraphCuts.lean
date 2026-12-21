module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Tauto
public import SnarkBounds.Basic
public import SnarkBounds.Boundary

@[expose] public section


namespace SnarkBounds

open Finset

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

-- Work Package 3D: Finite multigraph cuts and two full 9-cuts (prop:crossingninecuts).

/-! The multigraph is given by its endpoint function `ends : E → Sym2 V`: edge `e` joins the
unordered pair `ends e`, and loops are `s(v, v)`. The shared `Graph` supplies these pairs through
`IsLink` (see `TwoFullNineCutsShared` in `SharedStatements`); the cut lemmas use only `ends`. -/

/-- The cut edge set δ(X) for a vertex set X in a multigraph. -/
def multigraphCut (ends : E → Sym2 V) (X : Finset V) : Finset E :=
  Finset.univ.filter (fun e =>
    ∃ u v : V, ends e = s(u, v) ∧ ((u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X)))

/-- The inter-region edges E(X, Y) between two vertex sets X and Y. -/
def multigraphInterEdges (ends : E → Sym2 V) (X Y : Finset V) : Finset E :=
  Finset.univ.filter (fun e =>
    ∃ u v : V, ends e = s(u, v) ∧ ((u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y)))

omit [DecidableEq E] in
/-- Membership in a multigraph cut characterized through fixed endpoint witnesses:
    an edge lies in the cut of X iff exactly one of its two endpoints lies in X. -/
lemma mem_multigraphCut_iff (ends : E → Sym2 V) (X : Finset V) {e : E} {u v : V}
    (h : ends e = s(u, v)) :
    e ∈ multigraphCut ends X ↔ ((u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X)) := by
  simp only [multigraphCut, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u', v', he', hx⟩
    have heq : s(u', v') = s(u, v) := by rw [← h, ← he']
    rcases Sym2.eq_iff.mp heq with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · subst r1; subst r2; exact hx
    · subst r1; subst r2
      rcases hx with hx | hx
      · exact Or.inr hx
      · exact Or.inl hx
  · intro hx
    exact ⟨u, v, h, hx⟩

omit [DecidableEq E] in
/-- Membership in the inter-region edge set characterized through fixed endpoint
    witnesses. -/
lemma mem_multigraphInterEdges_iff (ends : E → Sym2 V) (X Y : Finset V)
    {e : E} {u v : V} (h : ends e = s(u, v)) :
    e ∈ multigraphInterEdges ends X Y ↔ ((u ∈ X ∧ v ∈ Y) ∨ (v ∈ X ∧ u ∈ Y)) := by
  simp only [multigraphInterEdges, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u', v', he', hx⟩
    have heq : s(u', v') = s(u, v) := by rw [← h, ← he']
    rcases Sym2.eq_iff.mp heq with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · subst r1; subst r2; exact hx
    · subst r1; subst r2
      rcases hx with hx | hx
      · exact Or.inr hx
      · exact Or.inl hx
  · intro hx
    exact ⟨u, v, h, hx⟩

/-- An `if` whose condition is replaced by an equivalent one. -/
lemma ite_cond_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) {α : Type*}
    (x y : α) : (if p then x else y) = (if q then x else y) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp)]

/-- Multigraph cut exact submodularity identity:
    |δ(A)| + |δ(B)| = |δ(A ∩ B)| + |δ(A ∪ B)| + 2 * |E(A \ B, B \ A)|. -/
theorem multigraph_cut_submodularity_exact (ends : E → Sym2 V) (A B : Finset V) :
    (multigraphCut ends A).card + (multigraphCut ends B).card =
      (multigraphCut ends (A ∩ B)).card + (multigraphCut ends (A ∪ B)).card +
        2 * (multigraphInterEdges ends (A \ B) (B \ A)).card := by
  classical
  -- Pointwise indicator identity: each single edge contributes the same amount
  -- to both sides, as a function of the membership of its endpoints in A and B.
  have key : ∀ e : E,
      (if e ∈ multigraphCut ends A then (1:ℕ) else 0) + (if e ∈ multigraphCut ends B then 1 else 0) =
        (if e ∈ multigraphCut ends (A ∩ B) then 1 else 0) +
          (if e ∈ multigraphCut ends (A ∪ B) then 1 else 0) +
          2 * (if e ∈ multigraphInterEdges ends (A \ B) (B \ A) then 1 else 0) := by
    intro e
    obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
    rw [ite_cond_iff (mem_multigraphCut_iff ends A huv) (1:ℕ) 0,
        ite_cond_iff (mem_multigraphCut_iff ends B huv) (1:ℕ) 0,
        ite_cond_iff (mem_multigraphCut_iff ends (A ∩ B) huv) (1:ℕ) 0,
        ite_cond_iff (mem_multigraphCut_iff ends (A ∪ B) huv) (1:ℕ) 0,
        ite_cond_iff (mem_multigraphInterEdges_iff ends (A \ B) (B \ A) huv) (1:ℕ) 0]
    by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A <;> by_cases h3 : u ∈ B <;>
      by_cases h4 : v ∈ B <;>
      simp [h1, h2, h3, h4, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  -- Convert each cardinality into a sum of indicators over all edges.
  have h_card_cut : ∀ X : Finset V,
      (multigraphCut ends X).card =
        ∑ e ∈ (Finset.univ : Finset E), (if e ∈ multigraphCut ends X then (1:ℕ) else 0) := by
    intro X
    calc (multigraphCut ends X).card
        = ((Finset.univ : Finset E).filter (fun e => e ∈ multigraphCut ends X)).card := by
          congr 1
          ext e
          simp only [multigraphCut, mem_filter, mem_univ, true_and]
      _ = ∑ e ∈ (Finset.univ : Finset E), (if e ∈ multigraphCut ends X then (1:ℕ) else 0) :=
          filter_card_eq_sum_ite (Finset.univ : Finset E) (fun e => e ∈ multigraphCut ends X)
  have h_card_inter : (multigraphInterEdges ends (A \ B) (B \ A)).card =
      ∑ e ∈ (Finset.univ : Finset E),
        (if e ∈ multigraphInterEdges ends (A \ B) (B \ A) then (1:ℕ) else 0) := by
    calc (multigraphInterEdges ends (A \ B) (B \ A)).card
        = ((Finset.univ : Finset E).filter
            (fun e => e ∈ multigraphInterEdges ends (A \ B) (B \ A))).card := by
          congr 1
          ext e
          simp only [multigraphInterEdges, mem_filter, mem_univ, true_and]
      _ = ∑ e ∈ (Finset.univ : Finset E),
            (if e ∈ multigraphInterEdges ends (A \ B) (B \ A) then (1:ℕ) else 0) :=
          filter_card_eq_sum_ite (Finset.univ : Finset E)
            (fun e => e ∈ multigraphInterEdges ends (A \ B) (B \ A))
  rw [h_card_cut A, h_card_cut B, h_card_cut (A ∩ B), h_card_cut (A ∪ B), h_card_inter]
  have h_summed : (∑ e ∈ (Finset.univ : Finset E), (if e ∈ multigraphCut ends A then (1:ℕ) else 0)) +
      (∑ e ∈ (Finset.univ : Finset E), (if e ∈ multigraphCut ends B then (1:ℕ) else 0)) =
      (∑ e ∈ (Finset.univ : Finset E), (if e ∈ multigraphCut ends (A ∩ B) then (1:ℕ) else 0)) +
      (∑ e ∈ (Finset.univ : Finset E), (if e ∈ multigraphCut ends (A ∪ B) then (1:ℕ) else 0)) +
      2 * (∑ e ∈ (Finset.univ : Finset E),
        (if e ∈ multigraphInterEdges ends (A \ B) (B \ A) then (1:ℕ) else 0)) := by
    have h := Finset.sum_congr rfl (fun (e : E) (_ : e ∈ Finset.univ) => key e)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h
  exact h_summed

omit [DecidableEq E] in
/-- Cut complement invariance: δ(V \ X) = δ(X). -/
lemma multigraphCut_compl (ends : E → Sym2 V) (X : Finset V) :
    multigraphCut ends (Finset.univ \ X) = multigraphCut ends X := by
  ext e
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  rw [mem_multigraphCut_iff ends _ huv, mem_multigraphCut_iff ends _ huv]
  simp only [mem_sdiff, mem_univ, true_and]
  tauto

omit [DecidableEq E] in
/-- The empty set has empty cut. -/
lemma multigraphCut_empty (ends : E → Sym2 V) : multigraphCut ends ∅ = ∅ := by
  ext e
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  rw [mem_multigraphCut_iff ends _ huv]
  simp only [notMem_empty, false_and, or_self, notMem_empty]

omit [DecidableEq E] in
/-- The universe has empty cut. -/
lemma multigraphCut_univ (ends : E → Sym2 V) : multigraphCut ends Finset.univ = ∅ := by
  ext e
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  rw [mem_multigraphCut_iff ends _ huv]
  simp only [mem_univ, not_true, and_false, or_self, notMem_empty]

/-- Intersection of two multigraph cuts decomposes into the two diagonal inter-region sets. -/
lemma multigraphCut_inter_eq_interEdges (ends : E → Sym2 V) (A B : Finset V) :
    multigraphCut ends A ∩ multigraphCut ends B =
      multigraphInterEdges ends (A \ B) (B \ A) ∪
        multigraphInterEdges ends (A ∩ B) (Finset.univ \ (A ∪ B)) := by
  ext e
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  rw [mem_inter, mem_union,
      mem_multigraphCut_iff ends A huv, mem_multigraphCut_iff ends B huv,
      mem_multigraphInterEdges_iff ends (A \ B) (B \ A) huv,
      mem_multigraphInterEdges_iff ends (A ∩ B) (Finset.univ \ (A ∪ B)) huv]
  simp only [mem_sdiff, mem_inter, mem_union, mem_univ, true_and]
  tauto

omit [DecidableEq E] in
/-- The two diagonal inter-region sets are disjoint. -/
lemma disjoint_multigraphInterEdges_diagonals (ends : E → Sym2 V) (A B : Finset V) :
    Disjoint (multigraphInterEdges ends (A \ B) (B \ A))
      (multigraphInterEdges ends (A ∩ B) (Finset.univ \ (A ∪ B))) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  rw [mem_multigraphInterEdges_iff ends (A \ B) (B \ A) huv] at he1
  rw [mem_multigraphInterEdges_iff ends (A ∩ B) (Finset.univ \ (A ∪ B)) huv] at he2
  simp only [mem_sdiff, mem_inter, mem_union, mem_univ, true_and] at he1 he2
  tauto

/-- Cardinality of cut intersection equals the sum of cardinalities of the two diagonal sets. -/
lemma multigraph_cut_inter_card (ends : E → Sym2 V) (A B : Finset V) :
    (multigraphCut ends A ∩ multigraphCut ends B).card =
      (multigraphInterEdges ends (A \ B) (B \ A)).card +
        (multigraphInterEdges ends (A ∩ B) (Finset.univ \ (A ∪ B))).card := by
  rw [multigraphCut_inter_eq_interEdges,
      card_union_of_disjoint (disjoint_multigraphInterEdges_diagonals ends A B)]

/-- Cardinality of cut union via inclusion-exclusion. -/
lemma multigraph_cut_union_card (ends : E → Sym2 V) (A B : Finset V) :
    (multigraphCut ends A ∪ multigraphCut ends B).card +
      (multigraphInterEdges ends (A \ B) (B \ A)).card +
      (multigraphInterEdges ends (A ∩ B) (Finset.univ \ (A ∪ B))).card =
        (multigraphCut ends A).card + (multigraphCut ends B).card := by
  have h := card_union_add_card_inter (multigraphCut ends A) (multigraphCut ends B)
  rw [multigraph_cut_inter_card] at h
  omega

/-- Hypothesis that every nontrivial cut in the multigraph has size at least 6. -/
def MultigraphNontrivialCutsGeSix (ends : E → Sym2 V) : Prop :=
  ∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty → (multigraphCut ends X).card ≥ 6

/-- Proposition 3D (prop:crossingninecuts, crossing 9-cuts diagonal bound):
    If A and B are crossing 9-cuts with region cuts at least 6, then diagonally
    opposite regions have at most 3 joining edges. -/
theorem crossing_nine_cuts_diagonal_bound (ends : E → Sym2 V) (A B : Finset V)
    (hA : (multigraphCut ends A).card = 9)
    (hB : (multigraphCut ends B).card = 9)
    (h_inter : (multigraphCut ends (A ∩ B)).card ≥ 6)
    (h_union : (multigraphCut ends (A ∪ B)).card ≥ 6) :
    (multigraphInterEdges ends (A \ B) (B \ A)).card ≤ 3 := by
  have h_submod := multigraph_cut_submodularity_exact ends A B
  rw [hA, hB] at h_submod
  omega

/-- Proposition 3D (prop:crossingninecuts, noncrossing 9-cuts union bound):
    If A ⊊ B are nested 9-cuts with middle cut at least 6, then their union has at least 12 edges. -/
theorem noncrossing_nine_cuts_union_bound (x y z : ℕ)
    (hA : x + y = 9)
    (hB : y + z = 9)
    (h_mid : x + z ≥ 6) :
    x + y + z ≥ 12 := by
  omega

omit [Fintype E] in
/-- Proposition 3D (prop:crossingninecuts, two full 9-cuts in J implies |J| >= 12):
    If an edge set J contains two distinct 9-cuts of ends (crossing or noncrossing),
    then |J| >= 12. -/
theorem two_full_nine_cuts_card_bound (J : Finset E)
    (cut1 cut2 : Finset E)
    (h_sub1 : cut1 ⊆ J) (h_sub2 : cut2 ⊆ J)
    (_h1 : cut1.card = 9) (_h2 : cut2.card = 9)
    (h_union_ge : (cut1 ∪ cut2).card ≥ 12) :
    J.card ≥ 12 := by
  have h_sub_union : cut1 ∪ cut2 ⊆ J := Finset.union_subset h_sub1 h_sub2
  have := Finset.card_le_card h_sub_union
  omega

/-! ### Reusable inter-region edge lemmas -/

omit [DecidableEq E] in
/-- The cut of X is the set of inter-region edges between X and its complement. -/
lemma multigraphCut_eq_interEdges_compl (ends : E → Sym2 V) (X : Finset V) :
    multigraphCut ends X = multigraphInterEdges ends X (Finset.univ \ X) := by
  ext e
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  rw [mem_multigraphCut_iff ends X huv, mem_multigraphInterEdges_iff ends X (univ \ X) huv]
  simp only [mem_sdiff, mem_univ, true_and]

omit [DecidableEq E] in
/-- Inter-region edges with an empty first side are empty. -/
lemma multigraphInterEdges_empty_left (ends : E → Sym2 V) (Y : Finset V) :
    multigraphInterEdges ends ∅ Y = ∅ := by
  ext e
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  rw [mem_multigraphInterEdges_iff ends ∅ Y huv]
  simp only [Finset.notMem_empty]
  tauto

omit [DecidableEq E] in
/-- Inter-region edges with an empty second side are empty. -/
lemma multigraphInterEdges_empty_right (ends : E → Sym2 V) (X : Finset V) :
    multigraphInterEdges ends X ∅ = ∅ := by
  ext e
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  rw [mem_multigraphInterEdges_iff ends X ∅ huv]
  simp only [Finset.notMem_empty]
  tauto

omit [DecidableEq E] in
/-- Inter-region edges are symmetric in the two sides. -/
lemma multigraphInterEdges_symm (ends : E → Sym2 V) (X Y : Finset V) :
    multigraphInterEdges ends X Y = multigraphInterEdges ends Y X := by
  ext e
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  rw [mem_multigraphInterEdges_iff ends X Y huv, mem_multigraphInterEdges_iff ends Y X huv]
  tauto

/-- Inter-region edges split over a union on the left side. -/
lemma multigraphInterEdges_union_left (ends : E → Sym2 V) (X Y Z : Finset V) :
    multigraphInterEdges ends (X ∪ Y) Z =
      multigraphInterEdges ends X Z ∪ multigraphInterEdges ends Y Z := by
  ext e
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  simp only [mem_multigraphInterEdges_iff ends (X ∪ Y) Z huv,
    mem_multigraphInterEdges_iff ends X Z huv, mem_multigraphInterEdges_iff ends Y Z huv,
    mem_union]
  tauto

/-- Inter-region edges split over a union on the right side. -/
lemma multigraphInterEdges_union_right (ends : E → Sym2 V) (X Y Z : Finset V) :
    multigraphInterEdges ends X (Y ∪ Z) =
      multigraphInterEdges ends X Y ∪ multigraphInterEdges ends X Z := by
  ext e
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  simp only [mem_multigraphInterEdges_iff ends X (Y ∪ Z) huv,
    mem_multigraphInterEdges_iff ends X Y huv, mem_multigraphInterEdges_iff ends X Z huv,
    mem_union]
  tauto

omit [DecidableEq E] in
/-- For pairwise disjoint vertex sets the corresponding two diagonal inter-region
    edge sets are disjoint. -/
lemma disjoint_multigraphInterEdges_right (ends : E → Sym2 V) (X Y Z : Finset V)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    Disjoint (multigraphInterEdges ends X Y) (multigraphInterEdges ends X Z) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  rw [mem_multigraphInterEdges_iff ends X Y huv] at he1
  rw [mem_multigraphInterEdges_iff ends X Z huv] at he2
  have h1 : ∀ w : V, w ∈ Z → w ∉ X := fun w hw hwx => Finset.disjoint_left.mp hXZ hwx hw
  have h2 : ∀ w : V, w ∈ Z → w ∉ Y := fun w hw hwy => Finset.disjoint_left.mp hYZ hwy hw
  tauto

omit [DecidableEq E] in
/-- For vertex sets X, Y, Z with X disjoint from both Y and Z, the inter-region
    edge sets E(X, Z) and E(Y, Z) are disjoint. -/
lemma disjoint_multigraphInterEdges_left (ends : E → Sym2 V) (X Y Z : Finset V)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) :
    Disjoint (multigraphInterEdges ends X Z) (multigraphInterEdges ends Y Z) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  rw [mem_multigraphInterEdges_iff ends X Z huv] at he1
  rw [mem_multigraphInterEdges_iff ends Y Z huv] at he2
  have h1 : ∀ w : V, w ∈ Y → w ∉ X := fun w hw hwx => Finset.disjoint_left.mp hXY hwx hw
  have h2 : ∀ w : V, w ∈ Z → w ∉ X := fun w hw hwx => Finset.disjoint_left.mp hXZ hwx hw
  have h1u := h1 u
  have h1v := h1 v
  have h2u := h2 u
  have h2v := h2 v
  tauto

omit [DecidableEq E] in
/-- For vertex sets X, Y, Z with X disjoint from both Y and Z, the inter-region
    edge sets E(X, Y) and E(Y, Z) are disjoint. -/
lemma disjoint_multigraphInterEdges_shift (ends : E → Sym2 V) (X Y Z : Finset V)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) :
    Disjoint (multigraphInterEdges ends X Y) (multigraphInterEdges ends Y Z) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  rw [mem_multigraphInterEdges_iff ends X Y huv] at he1
  rw [mem_multigraphInterEdges_iff ends Y Z huv] at he2
  have h1 : ∀ w : V, w ∈ Y → w ∉ X := fun w hw hwx => Finset.disjoint_left.mp hXY hwx hw
  have h2 : ∀ w : V, w ∈ Z → w ∉ X := fun w hw hwx => Finset.disjoint_left.mp hXZ hwx hw
  have h1u := h1 u
  have h1v := h1 v
  have h2u := h2 u
  have h2v := h2 v
  tauto

/-- If three pairwise disjoint sets cover the vertex set, the cut of the first
    decomposes into the two diagonal inter-region edge sets. -/
lemma multigraphCut_partition_three (ends : E → Sym2 V) (X Y Z : Finset V)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hcover : ∀ v : V, v ∈ X ∨ v ∈ Y ∨ v ∈ Z) :
    multigraphCut ends X =
      multigraphInterEdges ends X Y ∪ multigraphInterEdges ends X Z := by
  ext e
  obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
  simp only [mem_multigraphCut_iff ends X huv, mem_multigraphInterEdges_iff ends X Y huv,
    mem_multigraphInterEdges_iff ends X Z huv, mem_union]
  have hYX : ∀ w : V, w ∈ Y → w ∉ X := fun w hw hwx => Finset.disjoint_left.mp hXY hwx hw
  have hZX : ∀ w : V, w ∈ Z → w ∉ X := fun w hw hwx => Finset.disjoint_left.mp hXZ hwx hw
  have hcoverX : ∀ w : V, w ∉ X → w ∈ Y ∨ w ∈ Z := by
    intro w hw
    rcases hcover w with h | h | h
    · exact absurd h hw
    · exact Or.inl h
    · exact Or.inr h
  have hyv := hYX v
  have hyu := hYX u
  have hzv := hZX v
  have hzu := hZX u
  have hcv := hcoverX v
  have hcu := hcoverX u
  tauto

/-! ### Two full 9-cuts: full assembly (prop:crossingninecuts) -/

set_option maxHeartbeats 1000000 in
/-- Proposition 3D (prop:crossingninecuts), full assembly.  If J contains two
    distinct 9-edge cuts of ends, then J has at least twelve edges; if the two
    crossing shores split the vertex set into four nonempty regions, each of the
    two pairs of diagonally opposite regions has at most three joining edges.
    This replaces the auxiliary `two_full_nine_cuts_card_bound`, whose
    `h_union_ge` input is now derived rather than assumed. -/
theorem two_full_nine_cuts_proof (ends : E → Sym2 V) (J : Finset E)
    (A B : Finset V)
    (hmin : MultigraphNontrivialCutsGeSix ends)
    (hJ1 : multigraphCut ends A ⊆ J) (hJ2 : multigraphCut ends B ⊆ J)
    (hA9 : (multigraphCut ends A).card = 9) (hB9 : (multigraphCut ends B).card = 9)
    (hdist : multigraphCut ends A ≠ multigraphCut ends B) :
    12 ≤ J.card ∧
      ((A \ B).Nonempty ∧ (B \ A).Nonempty ∧ (A ∩ B).Nonempty ∧
          (Finset.univ \ (A ∪ B)).Nonempty →
        (multigraphInterEdges ends (A \ B) (B \ A)).card ≤ 3 ∧
          (multigraphInterEdges ends (A ∩ B) (Finset.univ \ (A ∪ B))).card ≤ 3) := by
  classical
  -- Both shores are nonempty proper subsets: a 9-edge cut is nontrivial.
  have hAne : A.Nonempty := by
    by_contra hc
    have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
    rw [hAe, multigraphCut_empty, Finset.card_empty] at hA9
    omega
  obtain ⟨a, haA⟩ := hAne
  -- Nested case: P is a proper subset of Q.  The three regions P, Q \ P and
  -- the complement of Q give the x, y, z equations of the TeX proof.
  have nested : ∀ P Q : Finset V, P ⊆ Q →
      multigraphCut ends P ⊆ J → multigraphCut ends Q ⊆ J →
      (multigraphCut ends P).card = 9 → (multigraphCut ends Q).card = 9 →
      multigraphCut ends P ≠ multigraphCut ends Q → 12 ≤ J.card := by
    intro P Q hsub hJP hJQ hP9 hQ9 hdistPQ
    classical
    have hPQne : P ≠ Q := by
      intro h
      exact hdistPQ (by rw [h])
    have hSne : (Q \ P).Nonempty := by
      by_contra hc
      have hQP : Q ⊆ P := by
        intro x hx
        by_contra hxP
        exact hc ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxP⟩⟩
      exact hPQne (Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card hQP))
    have hPne : P.Nonempty := by
      by_contra hc
      have hPe : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
      rw [hPe, multigraphCut_empty, Finset.card_empty] at hP9
      omega
    have hTne : (Finset.univ \ Q).Nonempty := by
      by_contra hc
      have hQc : Finset.univ \ Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
      have h1 := multigraphCut_compl ends Q
      rw [hQc, multigraphCut_empty] at h1
      rw [← h1, Finset.card_empty] at hQ9
      omega
    obtain ⟨p, hpP⟩ := hPne
    -- The three regions are pairwise disjoint and cover the vertex set.
    have hPS : Disjoint P (Q \ P) := by
      rw [Finset.disjoint_left]
      intro x hx hxs
      exact (Finset.mem_sdiff.mp hxs).2 hx
    have hPT : Disjoint P (Finset.univ \ Q) := by
      rw [Finset.disjoint_left]
      intro x hx hxt
      exact (Finset.mem_sdiff.mp hxt).2 (hsub hx)
    have hST : Disjoint (Q \ P) (Finset.univ \ Q) := by
      rw [Finset.disjoint_left]
      intro x hxs hxt
      exact (Finset.mem_sdiff.mp hxt).2 (Finset.mem_sdiff.mp hxs).1
    have hcover : ∀ v : V, v ∈ P ∨ v ∈ Q \ P ∨ v ∈ Finset.univ \ Q := by
      intro v
      by_cases hvP : v ∈ P
      · exact Or.inl hvP
      · by_cases hvQ : v ∈ Q
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hvQ, hvP⟩))
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvQ⟩))
    have hcover' : ∀ v : V, v ∈ Q \ P ∨ v ∈ P ∨ v ∈ Finset.univ \ Q := by
      intro v
      rcases hcover v with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    -- x = |E(P, Q \ P)|, y = |E(P, univ \ Q)|, z = |E(Q \ P, univ \ Q)|.
    have hcutP := multigraphCut_partition_three ends P (Q \ P) (Finset.univ \ Q)
      hPS hPT hcover
    have hQunion : Q = P ∪ Q \ P := by
      ext v
      simp only [mem_union, mem_sdiff]
      by_cases hvP : v ∈ P
      · simp [hvP, hsub hvP]
      · simp [hvP]
    have hcutQ : multigraphCut ends Q =
        multigraphInterEdges ends P (Finset.univ \ Q) ∪
          multigraphInterEdges ends (Q \ P) (Finset.univ \ Q) := by
      rw [multigraphCut_eq_interEdges_compl,
        congrArg (fun S => multigraphInterEdges ends S (Finset.univ \ Q)) hQunion,
        multigraphInterEdges_union_left]
    have hSP : Disjoint (Q \ P) P := by
      rw [Finset.disjoint_left]
      intro x hxs hx
      exact (Finset.mem_sdiff.mp hxs).2 hx
    have hcutS := multigraphCut_partition_three ends (Q \ P) P (Finset.univ \ Q)
      hSP hST hcover'
    have hPsplit : (multigraphInterEdges ends P (Q \ P)).card
        + (multigraphInterEdges ends P (Finset.univ \ Q)).card = 9 := by
      have hc := congrArg Finset.card hcutP
      rw [Finset.card_union_of_disjoint
        (disjoint_multigraphInterEdges_right ends P (Q \ P) (Finset.univ \ Q) hPT hST)] at hc
      omega
    have hQsplit : (multigraphInterEdges ends P (Finset.univ \ Q)).card
        + (multigraphInterEdges ends (Q \ P) (Finset.univ \ Q)).card = 9 := by
      have hc := congrArg Finset.card hcutQ
      rw [Finset.card_union_of_disjoint
        (disjoint_multigraphInterEdges_left ends P (Q \ P) (Finset.univ \ Q) hPS hPT)] at hc
      omega
    have hSsplit : (multigraphInterEdges ends P (Q \ P)).card
        + (multigraphInterEdges ends (Q \ P) (Finset.univ \ Q)).card ≥ 6 := by
      have hS6 : (multigraphCut ends (Q \ P)).card ≥ 6 :=
        hmin (Q \ P) hSne ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p,
          fun hmem => (Finset.mem_sdiff.mp hmem).2 hpP⟩⟩
      have hc := congrArg Finset.card hcutS
      rw [Finset.card_union_of_disjoint
        (disjoint_multigraphInterEdges_right ends (Q \ P) P (Finset.univ \ Q) hST hPT),
        multigraphInterEdges_symm] at hc
      omega
    have hyle : (multigraphInterEdges ends P (Finset.univ \ Q)).card ≤ 6 := by omega
    -- The intersection of the two cuts is exactly the middle inter-region set.
    have hinter : multigraphCut ends P ∩ multigraphCut ends Q =
        multigraphInterEdges ends P (Finset.univ \ Q) := by
      have hPdQ : P \ Q = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        exact (Finset.mem_sdiff.mp hv).2 (hsub (Finset.mem_sdiff.mp hv).1)
      have hPuQ : P ∪ Q = Q := by
        ext v
        simp only [mem_union]
        constructor
        · rintro (hv | hv)
          · exact hsub hv
          · exact hv
        · exact Or.inr
      have hPnQ : P ∩ Q = P := by
        ext v
        simp only [mem_inter]
        constructor
        · intro h; exact h.1
        · intro hv; exact ⟨hv, hsub hv⟩
      rw [multigraphCut_inter_eq_interEdges, hPdQ, multigraphInterEdges_empty_left,
        Finset.empty_union, hPnQ, hPuQ]
    have hcardUI := Finset.card_union_add_card_inter (multigraphCut ends P) (multigraphCut ends Q)
    rw [hinter] at hcardUI
    have hJsub : multigraphCut ends P ∪ multigraphCut ends Q ⊆ J := Finset.union_subset hJP hJQ
    have hJc := Finset.card_le_card hJsub
    omega
  -- Degenerate case exclusion: if A and B partition the vertex set, the two
  -- cuts coincide.
  have h_not_split : ¬(A ∩ B = ∅ ∧ Finset.univ \ (A ∪ B) = ∅) := by
    rintro ⟨hI, hUeq⟩
    refine hdist ?_
    ext e
    obtain ⟨u, v, huv⟩ := sym2_exists (ends e)
    rw [mem_multigraphCut_iff ends A huv, mem_multigraphCut_iff ends B huv]
    have hcover : ∀ w : V, w ∈ A ∪ B := by
      intro w
      by_cases hcw : w ∈ A ∪ B
      · exact hcw
      · have hw : w ∈ Finset.univ \ (A ∪ B) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hcw⟩
        rw [hUeq] at hw
        exact absurd hw (Finset.notMem_empty w)
    have hdisj : ∀ w : V, w ∈ A → w ∉ B := by
      intro w hw hwB
      have hw2 : w ∈ A ∩ B := Finset.mem_inter.mpr ⟨hw, hwB⟩
      rw [hI] at hw2
      exact Finset.notMem_empty w hw2
    have key : ∀ w : V, w ∈ A ↔ w ∉ B := by
      intro w
      constructor
      · intro hw; exact hdisj w hw
      · intro hw
        rcases Finset.mem_union.mp (hcover w) with h' | h'
        · exact h'
        · exact absurd h' hw
    have key2 : ∀ w : V, w ∉ A → w ∈ B := by
      intro w hw
      by_cases hwB : w ∈ B
      · exact hwB
      · exact absurd ((key w).mpr hwB) hw
    have ku := key u
    have kv := key v
    tauto
  -- Common bound: whenever exactly one of the two middle regions is empty,
  -- the diagonal pair is small and the union of the cuts still fills J.
  have bound_from_diag :
      (multigraphCut ends (A ∩ B)).card + (multigraphCut ends (A ∪ B)).card ≥ 6 →
      multigraphCut ends A ∩ multigraphCut ends B =
        multigraphInterEdges ends (A \ B) (B \ A) →
      12 ≤ J.card := by
    intro hsum hint
    have hsub := multigraph_cut_submodularity_exact ends A B
    have hcardUI := Finset.card_union_add_card_inter (multigraphCut ends A) (multigraphCut ends B)
    rw [hint] at hcardUI
    have hJsub : multigraphCut ends A ∪ multigraphCut ends B ⊆ J := Finset.union_subset hJ1 hJ2
    have hJc := Finset.card_le_card hJsub
    omega
  by_cases hcross : (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ (A ∩ B).Nonempty ∧
      (Finset.univ \ (A ∪ B)).Nonempty
  · -- Crossing case: all four regions are nonempty.
    obtain ⟨hAB, hBA, hI, hU⟩ := hcross
    obtain ⟨a', ha'⟩ := id hAB
    obtain ⟨ha'A, ha'B⟩ := Finset.mem_sdiff.mp ha'
    obtain ⟨b', hb'⟩ := id hBA
    obtain ⟨hb'B, hb'A⟩ := Finset.mem_sdiff.mp hb'
    have hI6 : (multigraphCut ends (A ∩ B)).card ≥ 6 :=
      hmin (A ∩ B) hI ⟨a', Finset.mem_sdiff.mpr ⟨Finset.mem_univ a',
        fun hc => ha'B (Finset.mem_inter.mp hc).2⟩⟩
    have hU6 : (multigraphCut ends (A ∪ B)).card ≥ 6 :=
      hmin (A ∪ B) ⟨a', Finset.mem_union_left _ ha'A⟩ hU
    have hAB6 : (multigraphCut ends (A \ B)).card ≥ 6 :=
      hmin (A \ B) hAB ⟨b', Finset.mem_sdiff.mpr ⟨Finset.mem_univ b',
        fun hc => hb'A (Finset.mem_sdiff.mp hc).1⟩⟩
    have hBA6 : (multigraphCut ends (B \ A)).card ≥ 6 :=
      hmin (B \ A) hBA ⟨a', Finset.mem_sdiff.mpr ⟨Finset.mem_univ a',
        fun hc => ha'B (Finset.mem_sdiff.mp hc).1⟩⟩
    have hd1 := crossing_nine_cuts_diagonal_bound ends A B hA9 hB9 hI6 hU6
    -- The second diagonal pair, via one shore and the complement shore.
    have hBcompl : (multigraphCut ends (Finset.univ \ B)).card = 9 := by
      rw [multigraphCut_compl]; exact hB9
    have hABsd : A ∩ (Finset.univ \ B) = A \ B := by
      ext v; simp only [mem_inter, mem_sdiff, mem_univ]; tauto
    have hAuvB : A ∪ (Finset.univ \ B) = Finset.univ \ (B \ A) := by
      ext v; simp only [mem_union, mem_sdiff, mem_univ]; tauto
    have hd2 := crossing_nine_cuts_diagonal_bound ends A (Finset.univ \ B)
      hA9 hBcompl (by rw [hABsd]; exact hAB6)
      (by rw [hAuvB, multigraphCut_compl]; exact hBA6)
    rw [show A \ (Finset.univ \ B) = A ∩ B from by
        ext v; simp only [mem_sdiff, mem_inter, mem_univ]; tauto,
      show (Finset.univ \ B) \ A = Finset.univ \ (A ∪ B) from by
        ext v; simp only [mem_sdiff, mem_union, mem_univ]; tauto] at hd2
    refine ⟨?_, fun _ => ⟨hd1, hd2⟩⟩
    -- Twelve edges of J from the union bound and the two diagonal bounds.
    have hu := multigraph_cut_union_card ends A B
    have hJsub : multigraphCut ends A ∪ multigraphCut ends B ⊆ J := Finset.union_subset hJ1 hJ2
    have hJc := Finset.card_le_card hJsub
    omega
  · rw [not_and_or, not_and_or, not_and_or] at hcross
    rcases hcross with hnAB | hnBA | hnI | hnU
    · -- A subset B.
      have hsub : A ⊆ B := by
        intro v hv
        by_cases hvB : v ∈ B
        · exact hvB
        · exact absurd (Finset.mem_sdiff.mpr ⟨hv, hvB⟩) (fun hmem => hnAB ⟨v, hmem⟩)
      refine ⟨nested A B hsub hJ1 hJ2 hA9 hB9 hdist, ?_⟩
      rintro ⟨h4, -, -, -⟩
      exact absurd h4 hnAB
    · -- B subset A.
      have hsub : B ⊆ A := by
        intro v hv
        by_cases hvA : v ∈ A
        · exact hvA
        · exact absurd (Finset.mem_sdiff.mpr ⟨hv, hvA⟩) (fun hmem => hnBA ⟨v, hmem⟩)
      refine ⟨nested B A hsub hJ2 hJ1 hB9 hA9 (Ne.symm hdist), ?_⟩
      rintro ⟨-, h4, -, -⟩
      exact absurd h4 hnBA
    · -- Disjoint shores: the middle region A ∩ B is empty, the outer
    --   complement is nonempty or the cuts coincide.
      have hI : A ∩ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnI
      have hUne : (Finset.univ \ (A ∪ B)).Nonempty := by
        by_cases hc : (Finset.univ \ (A ∪ B)).Nonempty
        · exact hc
        · exact absurd ⟨hI, Finset.not_nonempty_iff_eq_empty.mp hc⟩ h_not_split
      refine ⟨bound_from_diag ?_ ?_, ?_⟩
      · have hI0 : (multigraphCut ends (A ∩ B)).card = 0 := by
          rw [hI, multigraphCut_empty, Finset.card_empty]
        have hU6 : (multigraphCut ends (A ∪ B)).card ≥ 6 :=
          hmin (A ∪ B) ⟨a, Finset.mem_union_left _ haA⟩ hUne
        omega
      · rw [multigraphCut_inter_eq_interEdges, hI, multigraphInterEdges_empty_left,
          Finset.union_empty]
      · rintro ⟨-, -, h3, -⟩
        exact absurd h3 hnI
    · -- Covering shores: the outer complement is empty and the middle region
    --   is nonempty, or the cuts coincide.
      have hUeq : Finset.univ \ (A ∪ B) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnU
      have hIne : (A ∩ B).Nonempty := by
        by_cases hc : (A ∩ B).Nonempty
        · exact hc
        · exact absurd ⟨Finset.not_nonempty_iff_eq_empty.mp hc, hUeq⟩ h_not_split
      have hIcomp : (Finset.univ \ (A ∩ B)).Nonempty := by
        by_cases hc : (Finset.univ \ (A ∩ B)).Nonempty
        · exact hc
        · have hci : Finset.univ \ (A ∩ B) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
          have hcA : Finset.univ \ A = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv
            have hvAB : v ∈ Finset.univ \ (A ∩ B) := Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ v,
                fun hmemA => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp hmemA).1⟩
            rw [hci] at hvAB
            exact Finset.notMem_empty v hvAB
          have h1 := multigraphCut_compl ends A
          rw [hcA, multigraphCut_empty] at h1
          rw [← h1, Finset.card_empty] at hA9
          omega
      refine ⟨bound_from_diag ?_ ?_, ?_⟩
      · have hI6 : (multigraphCut ends (A ∩ B)).card ≥ 6 := hmin (A ∩ B) hIne hIcomp
        have hABU : A ∪ B = Finset.univ := by
          ext v
          simp only [mem_union, mem_univ]
          by_cases hv : v ∈ A ∨ v ∈ B
          · exact ⟨fun _ => trivial, fun _ => hv⟩
          · have hmem' : (Finset.univ \ (A ∪ B)).Nonempty :=
              ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hw => hv (Finset.mem_union.mp hw)⟩⟩
            exact absurd hmem' hnU
        have hU0 : (multigraphCut ends (A ∪ B)).card = 0 := by
          rw [hABU, multigraphCut_univ, Finset.card_empty]
        omega
      · rw [multigraphCut_inter_eq_interEdges, hUeq, multigraphInterEdges_empty_right,
          Finset.union_empty]
      · rintro ⟨-, -, -, h4⟩
        exact absurd h4 hnU

end SnarkBounds
