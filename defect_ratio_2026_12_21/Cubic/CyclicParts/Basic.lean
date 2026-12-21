module
public import Cubic.MinimumCyclicCutSimple
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.Minimal

@[expose] public section

/-!
# Cyclic parts and atoms in finite simple graphs

A *cyclic part* of a finite simple graph `G` is a vertex set `P` with `IsMinimumCyclicCut G P`:
`P` and its complement both induce cycles, and `δP` has minimum size among cyclic cuts. In a
cubic graph that minimum size is the cyclic edge-connectivity. Cyclic parts are not given a
separate name; they are the sets satisfying `IsMinimumCyclicCut`.

An *atom* is a cyclic part that contains no strictly smaller cyclic part (`IsAtom`).

This file provides complement and automorphism invariance of cyclic parts and atoms, existence of
atoms, and independence of the boundary of an atom in a cubic graph.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An atom is a cyclic part `A` such that every cyclic part contained in `A` equals `A`. -/
def IsAtom (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  IsMinimumCyclicCut G A ∧ ∀ B, IsMinimumCyclicCut G B → B ⊆ A → B = A

/-! ## Complements -/

/-- The complement of a cyclic part is a cyclic part. -/
theorem isMinimumCyclicCut_compl (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V}
    (hX : IsMinimumCyclicCut G X) : IsMinimumCyclicCut G (univ \ X) := by
  refine ⟨isCyclicCut_compl G X hX.1, ?_⟩
  intro Y hY
  calc
    (edgeBoundary G (univ \ X)).card = (edgeBoundary G X).card := by
      rw [edgeBoundary_compl]
    _ ≤ (edgeBoundary G (univ \ Y)).card := hX.2 _ (isCyclicCut_compl G Y hY)
    _ = (edgeBoundary G Y).card := by rw [edgeBoundary_compl]

/-! ## Existence of atoms -/

/-- If some set is a cyclic cut, some cyclic part exists. -/
theorem exists_isMinimumCyclicCut_of_exists_cyclicCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcut : ∃ X, IsCyclicCut G X) : ∃ X, IsMinimumCyclicCut G X := by
  classical
  obtain ⟨X0, hX0⟩ := hcut
  let cuts : Finset (Finset V) := univ.powerset.filter (fun X => IsCyclicCut G X)
  have hmem : ∀ X, X ∈ cuts ↔ IsCyclicCut G X := by
    intro X
    simp [cuts]
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image cuts (fun X => (edgeBoundary G X).card)
    ⟨X0, (hmem X0).2 hX0⟩
  exact ⟨X, (hmem X).1 hX, fun Y hY => hmin Y ((hmem Y).2 hY)⟩

/-- If some set is a cyclic cut, some atom exists: a minimal cyclic part under inclusion. -/
theorem exists_isAtom (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcut : ∃ X, IsCyclicCut G X) : ∃ A, IsAtom G A := by
  obtain ⟨A, hA⟩ := exists_minimal_of_wellFoundedLT (IsMinimumCyclicCut G)
    (exists_isMinimumCyclicCut_of_exists_cyclicCut G hcut)
  exact ⟨A, hA.1, fun B hB hBA => le_antisymm hBA (hA.2 hB hBA)⟩

/-! ## Independence of atom boundaries -/

/-- In a finite simple cubic graph the boundary of an atom is an independent edge set. -/
theorem isAtom_independentEdges (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G)
    {A : Finset V} (hA : IsAtom G A) : IndependentEdges (edgeBoundary G A) :=
  minimum_cyclic_cut_independent G hC A hA.1

/-! ## Automorphisms -/

omit [Fintype V] in
/-- Membership in the image of a set under an automorphism, via the inverse automorphism. -/
theorem mem_image_aut_iff (G : SimpleGraph V) (φ : G ≃g G) (X : Finset V) (a : V) :
    a ∈ X.image φ ↔ φ.symm a ∈ X := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨φ.symm a, h, by simp⟩

omit [Fintype V] in
theorem image_symm_image (G : SimpleGraph V) (φ : G ≃g G) (B : Finset V) :
    (B.image φ.symm).image φ = B := by
  rw [Finset.image_image]
  simp

omit [Fintype V] in
theorem image_image_symm (G : SimpleGraph V) (φ : G ≃g G) (B : Finset V) :
    (B.image φ).image φ.symm = B := by
  rw [Finset.image_image]
  simp

/-- The complement of an image is the image of the complement. -/
theorem univ_sdiff_image (G : SimpleGraph V) (φ : G ≃g G) (X : Finset V) :
    univ \ X.image φ = (univ \ X).image φ := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_image_aut_iff]

omit [Fintype V] in
/-- An automorphism maps a cyclic shore to a cyclic shore. -/
theorem cyclicShore_image (G : SimpleGraph V) (φ : G ≃g G) {X : Finset V}
    (h : cyclicShore G X) : cyclicShore G (X.image φ) := by
  have hbij : Set.BijOn φ (X : Set V) ((X.image φ : Finset V) : Set V) := by
    refine ⟨fun x hx => ?_, φ.injective.injOn, fun y hy => ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem φ (Finset.mem_coe.mp hx))
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact ⟨x, Finset.mem_coe.mpr hx, rfl⟩
  intro hacyc
  exact h ((SimpleGraph.Iso.isAcyclic_iff (φ.induce hbij)).mpr hacyc)

/-- An automorphism maps a cyclic cut to a cyclic cut. -/
theorem isCyclicCut_image (G : SimpleGraph V) (φ : G ≃g G) {X : Finset V}
    (h : IsCyclicCut G X) : IsCyclicCut G (X.image φ) := by
  obtain ⟨hX, hXc, hcyc, hcycc⟩ := h
  refine ⟨hX.image φ, ?_, cyclicShore_image G φ hcyc, ?_⟩
  · rw [univ_sdiff_image G φ X]
    exact hXc.image φ
  · rw [univ_sdiff_image G φ X]
    exact cyclicShore_image G φ hcycc

/-- Membership of a boundary edge written with its endpoints. -/
theorem mem_edgeBoundary_mk (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (a b : V) :
    s(a, b) ∈ edgeBoundary G X ↔ G.Adj a b ∧ ((a ∈ X ∧ b ∉ X) ∨ (b ∈ X ∧ a ∉ X)) := by
  simp only [edgeBoundary, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨hadj, u, hu, w, hw, h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, Or.inl ⟨hu, hw⟩⟩
    · exact ⟨hadj, Or.inr ⟨hu, hw⟩⟩
  · rintro ⟨hadj, h⟩
    rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact ⟨hadj, a, ha, b, hb, rfl⟩
    · exact ⟨hadj, b, hb, a, ha, Sym2.eq_swap⟩

/-- An automorphism preserves the size of the edge boundary of a set. -/
theorem card_edgeBoundary_image (G : SimpleGraph V) [DecidableRel G.Adj] (φ : G ≃g G)
    (X : Finset V) : (edgeBoundary G (X.image φ)).card = (edgeBoundary G X).card := by
  symm
  refine Finset.card_nbij' (Sym2.map φ) (Sym2.map φ.symm) ?_ ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [Finset.mem_coe, mem_edgeBoundary_mk] at he
      rw [Finset.mem_coe, Sym2.map_mk, mem_edgeBoundary_mk]
      refine ⟨φ.map_adj_iff.mpr he.1, ?_⟩
      simpa only [mem_image_aut_iff, RelIso.symm_apply_apply] using he.2
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [Finset.mem_coe, mem_edgeBoundary_mk] at he
      rw [Finset.mem_coe, Sym2.map_mk, mem_edgeBoundary_mk]
      refine ⟨φ.symm.map_adj_iff.mpr he.1, ?_⟩
      simpa only [mem_image_aut_iff] using he.2
  · intro e _
    induction e using Sym2.ind with
    | h a b => simp [Sym2.map_mk]
  · intro e _
    induction e using Sym2.ind with
    | h a b => simp [Sym2.map_mk]

/-- An automorphism maps a cyclic part to a cyclic part. -/
theorem isMinimumCyclicCut_image (G : SimpleGraph V) [DecidableRel G.Adj] (φ : G ≃g G)
    {X : Finset V} (hX : IsMinimumCyclicCut G X) : IsMinimumCyclicCut G (X.image φ) := by
  refine ⟨isCyclicCut_image G φ hX.1, fun Y hY => ?_⟩
  have hY' : IsCyclicCut G (Y.image φ.symm) := isCyclicCut_image G φ.symm hY
  rw [card_edgeBoundary_image G φ X]
  calc
    (edgeBoundary G X).card ≤ (edgeBoundary G (Y.image φ.symm)).card := hX.2 _ hY'
    _ = (edgeBoundary G Y).card := card_edgeBoundary_image G φ.symm Y

/-- An automorphism maps an atom to an atom. -/
theorem isAtom_image (G : SimpleGraph V) [DecidableRel G.Adj] (φ : G ≃g G)
    {A : Finset V} (hA : IsAtom G A) : IsAtom G (A.image φ) := by
  refine ⟨isMinimumCyclicCut_image G φ hA.1, fun B hB hBA => ?_⟩
  have hBmin : IsMinimumCyclicCut G (B.image φ.symm) := isMinimumCyclicCut_image G φ.symm hB
  have hsub : B.image φ.symm ⊆ A := by
    calc
      B.image φ.symm ⊆ (A.image φ).image φ.symm := Finset.image_subset_image hBA
      _ = A := image_image_symm G φ A
  have heq := hA.2 _ hBmin hsub
  calc
    B = (B.image φ.symm).image φ := (image_symm_image G φ B).symm
    _ = A.image φ := by rw [heq]

end SimpleGraph
