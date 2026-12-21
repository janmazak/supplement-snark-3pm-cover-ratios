module
public import Cubic.CyclicParts.Basic
public import Cubic.CyclicParts.SmallCount
public import Cubic.CyclicParts.Submodular
public import Cubic.CyclicShore

@[expose] public section

/-!
# Distinct atoms are disjoint for small cyclic connectivity

For a finite simple cubic graph with minimum cyclic cut size `k`, where `k ≤ 5` and `k < g` for
girth at least `g`, two distinct atoms are disjoint (`SimpleGraph.disjoint_of_isAtom`).

Proof sketch. Let `A ≠ B` be atoms meeting in `A ∩ B`, and put
`G₀ = A ∩ B`, `G₁ = A \ B`, `G₂ = V \ (A ∪ B)`, `G₃ = B \ A`. All four are nonempty. Submodularity
gives `|δG₀| + |δG₂| ≤ 2k` and `|δG₁| + |δG₃| ≤ 2k`. A piece with boundary at most `k` is acyclic:
if it contained a cycle while its complement does too, it would be a cyclic part, and it is either
strictly inside an atom (contradicting atomicity) or has boundary `< k` (contradicting minimality).
Two disjoint acyclic pieces whose union is a cyclic part contradict `card_union_le_two_mul_sub_four`
together with `not_card_le_two_mul_sub_four`. The case split on `|δG₀| ≤ k` and `|δG₁| ≤ k` (and
`|δG₃| ≤ k` or `|δG₂| < k`) covers every configuration.

The equality cases `|δG_j| = k` are handled by the acyclicity helpers, not omitted.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A cycle in a subset of `Y` is a cycle in `Y`: containing a cycle is monotone. -/
theorem cyclicShore_mono_of_subset (G : SimpleGraph V) {X Y : Finset V} (hXY : X ⊆ Y)
    (hX : cyclicShore G X) : cyclicShore G Y := by
  intro hY
  apply hX
  exact hY.embedding (G.induceHomOfLE (Finset.coe_subset.mpr hXY))

/-- Both shores of a set with cycles on both sides form a cyclic cut. -/
theorem isCyclicCut_of_cyclicShore (G : SimpleGraph V) {X : Finset V} (hX : cyclicShore G X)
    (hXc : cyclicShore G (univ \ X)) : IsCyclicCut G X :=
  ⟨cyclicShore_nonempty G X hX, cyclicShore_nonempty G _ hXc, hX, hXc⟩

/-- A set whose shores both contain cycles and whose boundary is at most that of a minimum cyclic
part is itself a minimum cyclic part. -/
theorem isMinimumCyclicCut_of_le_boundary (G : SimpleGraph V) [DecidableRel G.Adj] {A X : Finset V}
    (hA : IsMinimumCyclicCut G A) (hX : cyclicShore G X) (hXc : cyclicShore G (univ \ X))
    (hle : (edgeBoundary G X).card ≤ (edgeBoundary G A).card) : IsMinimumCyclicCut G X :=
  ⟨isCyclicCut_of_cyclicShore G hX hXc, fun Y hY => le_trans hle (hA.2 Y hY)⟩

/-- Helper for the equality case: a subset `X ⊊ A` of an atom `A` with boundary at most `|δA|`
and cyclic complement is acyclic. Otherwise `X` would be a cyclic part strictly inside `A`. -/
theorem isAcyclic_of_ssubset_atom (G : SimpleGraph V) [DecidableRel G.Adj] {A X : Finset V}
    (hA : IsAtom G A) (hXA : X ⊆ A) (hXne : X ≠ A) (hXc : cyclicShore G (univ \ X))
    (hle : (edgeBoundary G X).card ≤ (edgeBoundary G A).card) :
    (G.induce (X : Set V)).IsAcyclic := by
  by_contra hcyc
  have hmin := isMinimumCyclicCut_of_le_boundary G hA.1 hcyc hXc hle
  exact hXne (hA.2 X hmin hXA)

/-- Helper for the strict case: a set whose complement contains a cycle and whose boundary is
strictly smaller than that of a minimum cyclic part is acyclic. -/
theorem isAcyclic_of_boundary_lt (G : SimpleGraph V) [DecidableRel G.Adj] {A X : Finset V}
    (hA : IsMinimumCyclicCut G A) (hXc : cyclicShore G (univ \ X))
    (hlt : (edgeBoundary G X).card < (edgeBoundary G A).card) :
    (G.induce (X : Set V)).IsAcyclic := by
  by_contra hcyc
  have hcut := isCyclicCut_of_cyclicShore G hcyc hXc
  exact absurd (hA.2 X hcut) (not_le.mpr hlt)

/-- Two disjoint nonempty acyclic pieces with boundary at most `k` cannot have a cyclic union
`D` with `|δD| = k`, for `k ≤ 5` and `k < g`. -/
theorem false_of_acyclic_pieces_union_cut (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G)
    {g k : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) (hk5 : k ≤ 5) (hkg : k < g)
    {X Y D : Finset V} (hXY : Disjoint X Y) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hXa : (G.induce (X : Set V)).IsAcyclic) (hYa : (G.induce (Y : Set V)).IsAcyclic)
    (hXk : (edgeBoundary G X).card ≤ k) (hYk : (edgeBoundary G Y).card ≤ k)
    (hDU : X ∪ Y = D) (hD : IsMinimumCyclicCut G D) (hkD : (edgeBoundary G D).card = k) :
    False := by
  have h1 := card_union_le_two_mul_sub_four G hC hXY hXne hYne hXa hYa hXk hYk
  have h2 := not_card_le_two_mul_sub_four G hC hg hk5 hkg hD hkD
  rw [hDU] at h1
  omega

/-! ## Piece facts for two atoms -/

omit [Fintype V] in
/-- `A ∩ B` is a proper subset of `A` when `A ∖ B` is nonempty. -/
theorem inter_ne_of_sdiff_nonempty {X Y : Finset V} (h : (X \ Y).Nonempty) : X ∩ Y ≠ X := by
  intro heq
  obtain ⟨x, hx⟩ := h
  rw [mem_sdiff] at hx
  have hxXY : x ∈ X ∩ Y := by
    rw [heq]
    exact hx.1
  exact hx.2 (mem_inter.mp hxXY).2

omit [Fintype V] in
/-- `X ∖ Y` is a proper subset of `X` when `X ∩ Y` is nonempty. -/
theorem sdiff_ne_of_inter_nonempty {X Y : Finset V} (h : (X ∩ Y).Nonempty) : X \ Y ≠ X := by
  intro heq
  obtain ⟨x, hx⟩ := h
  have hxXY : x ∈ X \ Y := by
    rw [heq]
    exact (mem_inter.mp hx).1
  exact (mem_sdiff.mp hxXY).2 (mem_inter.mp hx).2

/-- For distinct atoms, `A ∖ B` is nonempty. -/
theorem sdiff_nonempty_of_isAtom {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hA : IsAtom G A) (hB : IsAtom G B) (hAB : A ≠ B) : (A \ B).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
  exact hAB (hB.2 A hA.1 h)

/-- For atoms meeting in a point, `V ∖ (A ∪ B)` is nonempty. -/
theorem compl_union_nonempty_of_isAtom {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V}
    (hA : IsAtom G A) (hB : IsAtom G B) (hint : (A ∩ B).Nonempty) :
    (univ \ (A ∪ B)).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
  have hsub : univ \ B ⊆ A := by
    intro x hx
    have hxAB : x ∈ A ∪ B := h (mem_univ x)
    rw [mem_sdiff] at hx
    rcases mem_union.mp hxAB with h' | h'
    · exact h'
    · exact absurd h' hx.2
  have heq : univ \ B = A := hA.2 (univ \ B) (isMinimumCyclicCut_compl G hB.1) hsub
  obtain ⟨x, hx⟩ := hint
  have hxc : x ∈ univ \ B := by
    rw [heq]
    exact (mem_inter.mp hx).1
  exact (mem_sdiff.mp hxc).2 (mem_inter.mp hx).2

/-- The piece `A ∩ B` is acyclic when its boundary is at most `k = |δA|`. -/
theorem isAcyclic_inter_of_isAtom (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hA : IsAtom G A) (hne : A ∩ B ≠ A)
    (hle : (edgeBoundary G (A ∩ B)).card ≤ (edgeBoundary G A).card) :
    (G.induce ((A ∩ B : Finset V) : Set V)).IsAcyclic :=
  isAcyclic_of_ssubset_atom G hA inter_subset_left hne
    (cyclicShore_mono_of_subset G
      (fun x hx => by
        rw [mem_sdiff] at hx ⊢
        exact ⟨hx.1, fun h => hx.2 (mem_inter.mp h).1⟩)
      hA.1.1.2.2.2) hle

/-- The piece `A ∖ B` is acyclic when its boundary is at most `k = |δA|`, where `B` is an atom. -/
theorem isAcyclic_sdiff_of_isAtom (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hA : IsAtom G A) (hB : IsAtom G B) (hne : A \ B ≠ A)
    (hle : (edgeBoundary G (A \ B)).card ≤ (edgeBoundary G A).card) :
    (G.induce ((A \ B : Finset V) : Set V)).IsAcyclic :=
  isAcyclic_of_ssubset_atom G hA sdiff_subset hne
    (cyclicShore_mono_of_subset G
      (fun x hx => by
        rw [mem_sdiff]
        exact ⟨mem_univ x, fun h => (mem_sdiff.mp h).2 hx⟩)
      hB.1.1.2.2.1) hle

/-- The piece `V ∖ (A ∪ B)` is acyclic when its boundary is strictly below `|δA|`. -/
theorem isAcyclic_compl_union_of_isAtom (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hA : IsAtom G A)
    (hlt : (edgeBoundary G (univ \ (A ∪ B))).card < (edgeBoundary G A).card) :
    (G.induce ((univ \ (A ∪ B) : Finset V) : Set V)).IsAcyclic :=
  isAcyclic_of_boundary_lt G hA.1
    (cyclicShore_mono_of_subset G
      (fun x hx => by
        rw [mem_sdiff, mem_sdiff]
        exact ⟨mem_univ x, fun h => h.2 (mem_union_left B hx)⟩)
      hA.1.1.2.2.1)
    hlt

/-- Two distinct atoms of a finite simple cubic graph are disjoint, when the minimum cyclic cut size
`k = |δA|` satisfies `k ≤ 5` and `k < g` for girth at least `g`. -/
theorem disjoint_of_isAtom (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G)
    {g k : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) (hk5 : k ≤ 5) (hkg : k < g)
    {A B : Finset V} (hA : IsAtom G A) (hB : IsAtom G B) (hk : (edgeBoundary G A).card = k)
    (hAB : A ≠ B) : Disjoint A B := by
  by_contra hnd
  obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.mp hnd
  have hint : (A ∩ B).Nonempty := ⟨x, mem_inter.mpr ⟨hxA, hxB⟩⟩
  have hkB : (edgeBoundary G B).card = k := by
    have h1 := hA.1.2 B hB.1.1
    have h2 := hB.1.2 A hA.1.1
    omega
  have hne1 : (A \ B).Nonempty := sdiff_nonempty_of_isAtom hA hB hAB
  have hne3 : (B \ A).Nonempty := sdiff_nonempty_of_isAtom hB hA hAB.symm
  have hne2 : (univ \ (A ∪ B)).Nonempty := compl_union_nonempty_of_isAtom hA hB hint
  have hsubA := card_edgeBoundary_inter_add_card_edgeBoundary_union_le G A B
  have hsubB := card_edgeBoundary_sdiff_add_card_edgeBoundary_sdiff_le G A B
  have hcompU : (edgeBoundary G (univ \ (A ∪ B))).card = (edgeBoundary G (A ∪ B)).card := by
    rw [edgeBoundary_compl]
  have hcompB : (edgeBoundary G (univ \ B)).card = k := by
    rw [edgeBoundary_compl]
    exact hkB
  have hcompA : (edgeBoundary G (univ \ A)).card = k := by
    rw [edgeBoundary_compl]
    exact hk
  have hne0 : A ∩ B ≠ A := inter_ne_of_sdiff_nonempty hne1
  have hne1' : A \ B ≠ A := sdiff_ne_of_inter_nonempty hint
  have hne3' : B \ A ≠ B :=
    sdiff_ne_of_inter_nonempty (X := B) (Y := A) (by rw [inter_comm]; exact hint)
  have hunion0 : (A ∩ B) ∪ (A \ B) = A := by
    ext y
    by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;> simp [hyA, hyB]
  have hunion0' : (A ∩ B) ∪ (B \ A) = B := by
    ext y
    by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;> simp [hyA, hyB]
  have hunion2 : (A \ B) ∪ (univ \ (A ∪ B)) = univ \ B := by
    ext y
    by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;> simp [hyA, hyB]
  have hunion3 : (univ \ (A ∪ B)) ∪ (B \ A) = univ \ A := by
    ext y
    by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;> simp [hyA, hyB]
  have hdisj0 : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hdisj0' : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  have hdisj2 : Disjoint (A \ B) (univ \ (A ∪ B)) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    exact (mem_sdiff.mp h2).2 (mem_union_left B (mem_sdiff.mp h1).1)
  have hdisj3 : Disjoint (univ \ (A ∪ B)) (B \ A) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    exact (mem_sdiff.mp h1).2 (mem_union_right A (mem_sdiff.mp h2).1)
  by_cases h0 : (edgeBoundary G (A ∩ B)).card ≤ k
  · have hac0 := isAcyclic_inter_of_isAtom G hA hne0 (by omega)
    by_cases h1 : (edgeBoundary G (A \ B)).card ≤ k
    · have hac1 := isAcyclic_sdiff_of_isAtom G hA hB hne1' (by omega)
      exact false_of_acyclic_pieces_union_cut G hC hg hk5 hkg hdisj0 hint hne1 hac0 hac1
        h0 h1 hunion0 hA.1 hk
    · by_cases h3 : (edgeBoundary G (B \ A)).card ≤ k
      · have hac3 := isAcyclic_sdiff_of_isAtom G hB hA hne3' (by omega)
        exact false_of_acyclic_pieces_union_cut G hC hg hk5 hkg hdisj0' hint hne3 hac0 hac3
          h0 h3 hunion0' hB.1 hkB
      · exfalso
        omega
  · have hac2 := isAcyclic_compl_union_of_isAtom G (B := B) hA (by omega)
    by_cases h1 : (edgeBoundary G (A \ B)).card ≤ k
    · have hac1 := isAcyclic_sdiff_of_isAtom G hA hB hne1' (by omega)
      exact false_of_acyclic_pieces_union_cut G hC hg hk5 hkg hdisj2 hne1 hne2 hac1 hac2
        h1 (by omega) hunion2 (isMinimumCyclicCut_compl G hB.1) hcompB
    · have hac3 := isAcyclic_sdiff_of_isAtom G hB hA hne3' (by omega)
      exact false_of_acyclic_pieces_union_cut G hC hg hk5 hkg hdisj3 hne2 hne3 hac2 hac3
        (by omega) (by omega) hunion3 (isMinimumCyclicCut_compl G hA.1) hcompA

end SimpleGraph
