module
public import Cubic.CyclicParts.AtomDisjoint
public import Cubic.CyclicParts.SmallCount
public import Cubic.CyclicParts.Submodular

@[expose] public section

/-!
# Reduction for two meeting cyclic parts in finite simple cubic graphs

Let `A`, `B` be cyclic parts (sets satisfying `IsMinimumCyclicCut`) with `A ∩ B ≠ ∅`, and
`k = |δA|`. Then either `A ∩ B` or `A ∖ B` is itself a cyclic part, or one of `A`, `Aᶜ`, `B`, `Bᶜ`
has at most `2k - 4` vertices. The paper's clauses (ii) and (iii) follow from its Theorem 7 applied
to such a set; that step is not formalized here.

The proof uses the four pieces `A ∩ B`, `A ∖ B`, `V ∖ (A ∪ B)`, `B ∖ A`, edge-boundary
submodularity, minimality of `k`, and the forest count `|X| ≤ |δX| - 2` for nonempty acyclic `X`.
A piece with boundary at most `k` and cycles on both sides is a cyclic part, which is the first
alternative. The only size input is `card_union_le_two_mul_sub_four`.

`disjoint_of_isAtom_of_small` derives that distinct meeting atoms are impossible, given an explicit
hypothesis that cyclic parts of boundary `k` have more than `2k - 4` vertices. That hypothesis holds
for `k ≤ 5` when `k < g` (`not_card_le_two_mul_sub_four`).
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complementation reverses inclusion. -/
theorem compl_subset_compl_of_subset {X Y : Finset V} (hXY : X ⊆ Y) : univ \ Y ⊆ univ \ X := by
  intro x hx
  rw [mem_sdiff] at hx ⊢
  exact ⟨hx.1, fun h => hx.2 (hXY h)⟩

/-- A piece `X` whose complement contains a cycle and whose boundary is at most `|δA|`, for a
minimum cut `A`, is acyclic unless `X` is itself a minimum cut. -/
theorem isAcyclic_of_le_boundary_of_not_minimum (G : SimpleGraph V) [DecidableRel G.Adj]
    {A X : Finset V} (hA : IsMinimumCyclicCut G A) (hXc : cyclicShore G (univ \ X))
    (hle : (edgeBoundary G X).card ≤ (edgeBoundary G A).card)
    (hnot : ¬ IsMinimumCyclicCut G X) : (G.induce (X : Set V)).IsAcyclic := by
  by_contra hcyc
  exact hnot (isMinimumCyclicCut_of_le_boundary G hA hcyc hXc hle)

/-- Reduction for two meeting cyclic parts. Either `A ∩ B` or `A ∖ B` is a cyclic part, or some
`D ∈ {A, Aᶜ, B, Bᶜ}` has at most `2k - 4` vertices, where `k = |δA|`. -/
theorem reduction_or_small (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G)
    {A B : Finset V} (hA : IsMinimumCyclicCut G A) (hB : IsMinimumCyclicCut G B)
    (hint : (A ∩ B).Nonempty) :
    IsMinimumCyclicCut G (A ∩ B) ∨ IsMinimumCyclicCut G (A \ B) ∨
      ∃ D : Finset V, (D = A ∨ D = univ \ A ∨ D = B ∨ D = univ \ B) ∧
        D.card ≤ 2 * (edgeBoundary G A).card - 4 := by
  by_cases h0 : IsMinimumCyclicCut G (A ∩ B)
  · exact Or.inl h0
  by_cases h1 : IsMinimumCyclicCut G (A \ B)
  · exact Or.inr (Or.inl h1)
  right
  right
  -- |δB| = |δA|
  have hBk : (edgeBoundary G B).card = (edgeBoundary G A).card :=
    le_antisymm (hB.2 A hA.1) (hA.2 B hB.1)
  -- submodularity
  have hsub1 : (edgeBoundary G (A ∩ B)).card + (edgeBoundary G (univ \ (A ∪ B))).card ≤
      2 * (edgeBoundary G A).card := by
    have h := card_edgeBoundary_inter_add_card_edgeBoundary_union_le G A B
    rw [edgeBoundary_compl]
    omega
  have hsub2 : (edgeBoundary G (A \ B)).card + (edgeBoundary G (B \ A)).card ≤
      2 * (edgeBoundary G A).card := by
    have h := card_edgeBoundary_sdiff_add_card_edgeBoundary_sdiff_le G A B
    omega
  -- the four pieces are nonempty (otherwise one of the alternatives holds)
  have hG1 : (A \ B).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
    have : A ∩ B = A := inter_eq_left.mpr h
    exact h0 (by rw [this]; exact hA)
  have hG3 : (B \ A).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
    have : A ∩ B = B := inter_eq_right.mpr h
    exact h0 (by rw [this]; exact hB)
  have hG2 : (univ \ (A ∪ B)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
    have hsub : univ \ B ⊆ A := by
      intro x hx
      have hxAB : x ∈ A ∪ B := h (mem_univ x)
      rcases mem_union.mp hxAB with h' | h'
      · exact h'
      · exact absurd h' (mem_sdiff.mp hx).2
    have heq : A \ B = univ \ B := by
      ext x
      constructor
      · intro hx
        exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
      · intro hx
        exact mem_sdiff.mpr ⟨hsub hx, (mem_sdiff.mp hx).2⟩
    exact h1 (by rw [heq]; exact isMinimumCyclicCut_compl G hB)
  -- disjointness of the pieces
  have d01 : Disjoint (A ∩ B) (A \ B) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
  have d03 : Disjoint (A ∩ B) (B \ A) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).1
  have d12 : Disjoint (A \ B) (univ \ (A ∪ B)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (mem_sdiff.mp hx2).2 (mem_union_left B (mem_sdiff.mp hx1).1)
  have d23 : Disjoint (univ \ (A ∪ B)) (B \ A) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (mem_sdiff.mp hx1).2 (mem_union_right A (mem_sdiff.mp hx2).1)
  -- unions of the pieces
  have u01 : A ∩ B ∪ A \ B = A := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have u03 : A ∩ B ∪ B \ A = B := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have u12 : A \ B ∪ (univ \ (A ∪ B)) = univ \ B := by
    ext x; simp only [mem_union, mem_sdiff, mem_univ, true_and]; tauto
  have u23 : (univ \ (A ∪ B)) ∪ (B \ A) = univ \ A := by
    ext x; simp only [mem_union, mem_sdiff, mem_univ, true_and]; tauto
  -- cyclic complements of the minimum cuts
  have cA : cyclicShore G (univ \ A) := hA.1.2.2.2
  have cB : cyclicShore G (univ \ B) := hB.1.2.2.2
  have cAs : cyclicShore G A := hA.1.2.2.1
  -- the complement of `A ∪ B` contains `A`'s complement only, so use `A` for the strict case
  have cX : cyclicShore G (univ \ (univ \ (A ∪ B))) :=
    cyclicShore_mono_of_subset G
      (fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun h => (mem_sdiff.mp h).2 (mem_union_left B hx)⟩)
      cAs
  by_cases hb0 : (edgeBoundary G (A ∩ B)).card ≤ (edgeBoundary G A).card
  · -- `A ∩ B` has boundary at most k, so it is acyclic
    have hac0 : (G.induce ((A ∩ B : Finset V) : Set V)).IsAcyclic :=
      isAcyclic_of_le_boundary_of_not_minimum G hA
        (cyclicShore_mono_of_subset G (compl_subset_compl_of_subset inter_subset_left) cA) hb0 h0
    rcases le_or_gt (edgeBoundary G (A \ B)).card (edgeBoundary G A).card with hb1 | hb1
    · -- Case I: `A ∩ B`, `A ∖ B` both acyclic with boundary at most k; union is `A`
      have hac1 : (G.induce ((A \ B : Finset V) : Set V)).IsAcyclic :=
        isAcyclic_of_le_boundary_of_not_minimum G hA
          (cyclicShore_mono_of_subset G (compl_subset_compl_of_subset sdiff_subset) cA) hb1 h1
      have hU := card_union_le_two_mul_sub_four G hC d01 hint hG1 hac0 hac1 hb0 hb1
      rw [u01] at hU
      exact ⟨A, Or.inl rfl, hU⟩
    · -- Case II: `A ∖ B` has boundary above k, so `B ∖ A` has boundary below k; union is `B`
      have hb3 : (edgeBoundary G (B \ A)).card < (edgeBoundary G B).card := by
        omega
      have hac3 : (G.induce ((B \ A : Finset V) : Set V)).IsAcyclic :=
        isAcyclic_of_boundary_lt G hB
          (cyclicShore_mono_of_subset G (compl_subset_compl_of_subset sdiff_subset) cB) hb3
      have hU := card_union_le_two_mul_sub_four G hC d03 hint hG3 hac0 hac3 hb0
        (by omega)
      rw [u03] at hU
      exact ⟨B, Or.inr (Or.inr (Or.inl rfl)), hU⟩
  · -- Case III: `A ∩ B` has boundary above k, so `V ∖ (A ∪ B)` has boundary below k
    have hlt2 : (edgeBoundary G (univ \ (A ∪ B))).card < (edgeBoundary G A).card := by
      omega
    have hac2 : (G.induce ((univ \ (A ∪ B) : Finset V) : Set V)).IsAcyclic :=
      isAcyclic_of_boundary_lt G hA cX hlt2
    rcases le_or_gt (edgeBoundary G (A \ B)).card (edgeBoundary G A).card with hb1 | hb1
    · -- Case III.a: `A ∖ B` acyclic with boundary at most k; union is `V ∖ B`
      have hac1 : (G.induce ((A \ B : Finset V) : Set V)).IsAcyclic :=
        isAcyclic_of_le_boundary_of_not_minimum G hA
          (cyclicShore_mono_of_subset G (compl_subset_compl_of_subset sdiff_subset) cA) hb1 h1
      have hU := card_union_le_two_mul_sub_four G hC d12 hG1 hG2 hac1 hac2 hb1 hlt2.le
      rw [u12] at hU
      exact ⟨univ \ B, Or.inr (Or.inr (Or.inr rfl)), hU⟩
    · -- Case III.b: `A ∖ B` has boundary above k, so `B ∖ A` has boundary below k; union is `V ∖ A`
      have hb3 : (edgeBoundary G (B \ A)).card < (edgeBoundary G B).card := by
        omega
      have hac3 : (G.induce ((B \ A : Finset V) : Set V)).IsAcyclic :=
        isAcyclic_of_boundary_lt G hB
          (cyclicShore_mono_of_subset G (compl_subset_compl_of_subset sdiff_subset) cB) hb3
      have hU := card_union_le_two_mul_sub_four G hC d23 hG2 hG3 hac2 hac3 hlt2.le
        (by omega)
      rw [u23] at hU
      exact ⟨univ \ A, Or.inr (Or.inl rfl), hU⟩

/-- Two distinct atoms that meet are impossible, provided every cyclic part of boundary `k` has more
than `2k - 4` vertices. -/
theorem disjoint_of_isAtom_of_small (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G)
    {k : ℕ} {A B : Finset V} (hA : IsAtom G A) (hB : IsAtom G B)
    (hk : (edgeBoundary G A).card = k) (hAB : A ≠ B)
    (hsmall : ∀ D : Finset V, IsMinimumCyclicCut G D → (edgeBoundary G D).card = k →
      2 * k - 4 < D.card) :
    Disjoint A B := by
  by_contra hnd
  obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.mp hnd
  have hint : (A ∩ B).Nonempty := ⟨x, mem_inter.mpr ⟨hxA, hxB⟩⟩
  have hBk : (edgeBoundary G B).card = k := by
    have h1 := hA.1.2 B hB.1.1
    have h2 := hB.1.2 A hA.1.1
    omega
  rcases reduction_or_small G hC hA.1 hB.1 hint with h0 | h1 | ⟨D, hD, hcard⟩
  · have : A ∩ B = A := hA.2 (A ∩ B) h0 inter_subset_left
    exact inter_ne_of_sdiff_nonempty (sdiff_nonempty_of_isAtom hA hB hAB) this
  · have : A \ B = A := hA.2 (A \ B) h1 sdiff_subset
    exact sdiff_ne_of_inter_nonempty hint this
  · rw [hk] at hcard
    rcases hD with h | h | h | h
    · rw [h] at hcard
      have := hsmall A hA.1 hk
      omega
    · rw [h] at hcard
      have := hsmall (univ \ A) (isMinimumCyclicCut_compl G hA.1) (by rw [edgeBoundary_compl]; exact hk)
      omega
    · rw [h] at hcard
      have := hsmall B hB.1 hBk
      omega
    · rw [h] at hcard
      have := hsmall (univ \ B) (isMinimumCyclicCut_compl G hB.1)
        (by rw [edgeBoundary_compl]; exact hBk)
      omega

end SimpleGraph
