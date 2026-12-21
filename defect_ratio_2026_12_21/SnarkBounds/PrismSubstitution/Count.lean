module

public import SnarkBounds.MatchingFamilies
public import SnarkBounds.PrismSubstitution.Model
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.PrismSubstitution

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {B : (i : I) → SimpleGraph (V i)} [∀ i, DecidableRel (B i).Adj]
  {d : (i : I) → V i} {G : SimpleGraph (PrismSubstitutionVertex V d)}
  [DecidableRel G.Adj]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] [∀ i, DecidableRel (B i).Adj] [DecidableRel G.Adj] in
private def edgeSubsetEquiv {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset (Sym2 W))
    (hS : S ⊆ H.edgeFinset) : {e : H.edgeSet // e.val ∈ S} ≃ S where
  toFun e := ⟨e.val.val, e.property⟩
  invFun e := ⟨⟨e.val, mem_edgeFinset.mp (hS e.property)⟩, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq I] in
/-- An edge subset is counted by summing its inverse images in the pieces. -/
private theorem edge_partition_card (D : PrismSubstitution B d G)
    (S : Finset (Sym2 (PrismSubstitutionVertex V d)))
    (T : (i : I) → Finset (Sym2 (V i)))
    (hS : S ⊆ G.edgeFinset) (hT : ∀ i, T i ⊆ (B i).edgeFinset)
    (hmem : ∀ i (e : (B i).edgeSet), D.copy i e ∈ S ↔ e.val ∈ T i) :
    S.card = ∑ i, (T i).card := by
  classical
  let fibers : (Σ i, {e : (B i).edgeSet // e.val ∈ T i}) ≃
      {f : Σ i, (B i).edgeSet // f.2.val ∈ T f.1} :=
    { toFun := fun ⟨i, e, he⟩ => ⟨⟨i, e⟩, he⟩
      invFun := fun ⟨⟨i, e⟩, he⟩ => ⟨i, e, he⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let copySubset := D.edgeCopy.subtypeEquiv
    (q := fun e : G.edgeSet => e.val ∈ S) (fun f => (hmem f.1 f.2).symm)
  let equiv : (Σ i, (T i : Type _)) ≃ S :=
    (Equiv.sigmaCongrRight (fun i => (edgeSubsetEquiv (B i) (T i) (hT i)).symm)).trans
      (fibers.trans (copySubset.trans (edgeSubsetEquiv G S hS)))
  simpa [Fintype.card_sigma] using (Fintype.card_congr equiv).symm

omit [DecidableEq I] in
/-- The edge count is the sum of the edge counts of the pieces before deletion. -/
theorem edgeCard_eq_sum (D : PrismSubstitution B d G) :
    G.edgeFinset.card = ∑ i, (B i).edgeFinset.card :=
  edge_partition_card D G.edgeFinset (fun i => (B i).edgeFinset)
    (Finset.Subset.refl _) (fun _ => Finset.Subset.refl _) (fun i e =>
      iff_of_true (mem_edgeFinset.mpr (D.edgeCopy ⟨i, e⟩).property) (mem_edgeFinset.mpr e.property))

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] [∀ i, DecidableRel (B i).Adj] [DecidableRel G.Adj] in
private theorem uncovered_card_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (M : MatchingFamily H 3) :
    (H.edgeFinset \ familyUnion H 3 M).card = H.edgeFinset.card - coveredBy H 3 M := by
  apply Finset.card_sdiff_of_subset
  intro e he
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he
  exact (M j).property.1 hj

/-- If the covered edges agree under the copies, the uncovered counts add. -/
theorem uncovered_eq_sum (D : PrismSubstitution B d G)
    (M : MatchingFamily G 3) (N : (i : I) → MatchingFamily (B i) 3)
    (hmem : ∀ i (e : (B i).edgeSet), (∃ j, D.copy i e ∈ (M j).val) ↔
      ∃ j, e.val ∈ (N i j).val) :
    G.edgeFinset.card - coveredBy G 3 M =
      ∑ i, ((B i).edgeFinset.card - coveredBy (B i) 3 (N i)) := by
  simp only [← uncovered_card_eq]
  apply edge_partition_card D _ _ Finset.sdiff_subset (fun _ => Finset.sdiff_subset)
  intro i e
  have hcopy : D.copy i e ∈ G.edgeFinset := mem_edgeFinset.mpr (D.edgeCopy ⟨i, e⟩).property
  have he : e.val ∈ (B i).edgeFinset := mem_edgeFinset.mpr e.property
  simp only [Finset.mem_sdiff, hcopy, he, true_and, familyUnion,
    Finset.mem_biUnion, Finset.mem_univ, hmem i e]

end SnarkBounds.PrismSubstitution
