module

public import SnarkBounds.DefectRatio.CC6Boundary
public import SnarkBounds.DefectRatio.CC6CutTemplates
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

private theorem cc6_fin3_xor_sum_eq_countP (f : Fin 3 → Bool) :
    (∑ j : Fin 3, if f j then 1 else 0) = (List.finRange 3).countP f := by
  have hdec : f = (fun j => decide (f j = true)) := by
    funext j
    cases f j <;> rfl
  rw [hdec]
  rw [← List.Nodup.card_eq_countP (P := fun j => f j = true) (List.nodup_finRange 3)]
  simp only [List.toFinset_finRange]
  simp [Finset.sum_boole]

private theorem cc6_closure1_seam_count {W : Fin 1 → CC6Letter}
    (S : Finset (CC6WordVertex W)) :
    (List.finRange 3).countP (cc6JunctionCutBit W S 0) =
      cc6ConnectorCrossing (cc6Right (W 0)) (cc6Left (W 0))
        (cc6BlockPart W 0 S) (cc6BlockPart W 0 S) := by
  have hfun : cc6JunctionCutBit W S 0 =
      (fun j => decide ((⟨0, cc6Right (W 0) j⟩ : CC6WordVertex W) ∈ S) !=
        decide ((⟨0, cc6Left (W 0) j⟩ : CC6WordVertex W) ∈ S)) := by
    funext j
    rfl
  rw [hfun, cc6ConnectorCrossing]
  congr 1
  funext j
  simp [cc6BlockPart_mem]

private theorem cc6_closure2_seam0_count {W : Fin 2 → CC6Letter}
    (S : Finset (CC6WordVertex W)) :
    (List.finRange 3).countP (cc6JunctionCutBit W S 0) =
      cc6ConnectorCrossing (cc6Right (W 0)) (cc6Left (W 1))
        (cc6BlockPart W 0 S) (cc6BlockPart W 1 S) := by
  have hfun : cc6JunctionCutBit W S 0 =
      (fun j => decide ((⟨0, cc6Right (W 0) j⟩ : CC6WordVertex W) ∈ S) !=
        decide ((⟨1, cc6Left (W 1) j⟩ : CC6WordVertex W) ∈ S)) := by
    funext j
    rfl
  rw [hfun, cc6ConnectorCrossing]
  congr 1
  funext j
  simp [cc6BlockPart_mem]

private theorem cc6_closure2_seam1_count {W : Fin 2 → CC6Letter}
    (S : Finset (CC6WordVertex W)) :
    (List.finRange 3).countP (cc6JunctionCutBit W S 1) =
      cc6ConnectorCrossing (cc6Right (W 1)) (cc6Left (W 0))
        (cc6BlockPart W 1 S) (cc6BlockPart W 0 S) := by
  have hfun : cc6JunctionCutBit W S 1 =
      (fun j => decide ((⟨1, cc6Right (W 1) j⟩ : CC6WordVertex W) ∈ S) !=
        decide ((⟨0, cc6Left (W 0) j⟩ : CC6WordVertex W) ∈ S)) := by
    funext j
    rfl
  rw [hfun, cc6ConnectorCrossing]
  congr 1
  funext j
  simp [cc6BlockPart_mem]

/-- Boundary transfer for the one-pole closure, expressed in the finite cut template. -/
theorem cc6_closure1_boundary_card {W : Fin 1 → CC6Letter}
    (S : Finset (CC6WordVertex W))
    (hboundary : ((cc6WordGraph W).edgeBoundary S).card =
      (∑ i : Fin 1, ((cc6PoleGraph (W i)).edgeBoundary (cc6BlockPart W i S)).card) +
        ∑ i : Fin 1, ∑ j : Fin 3, if cc6JunctionCutBit W S i j then 1 else 0) :
    ((cc6WordGraph W).edgeBoundary S).card =
      cc6TemplateBoundary (cc6OneCutLinks (W 0) true) (cc6OneCutOwners (W 0) true)
        (cc6BlockPart W 0 S) := by
  rw [hboundary, cc6_one_template_boundary]
  simp only [Fin.sum_univ_one]
  rw [cc6_fin3_xor_sum_eq_countP]
  simp only [ite_true]
  exact congrArg (fun n => ((cc6PoleGraph (W 0)).edgeBoundary (cc6BlockPart W 0 S)).card + n)
    (cc6_closure1_seam_count S)

/-- Boundary transfer for the two-pole closure, expressed in the finite cut template. -/
theorem cc6_closure2_boundary_card {W : Fin 2 → CC6Letter}
    (S : Finset (CC6WordVertex W))
    (hboundary : ((cc6WordGraph W).edgeBoundary S).card =
      (∑ i : Fin 2, ((cc6PoleGraph (W i)).edgeBoundary (cc6BlockPart W i S)).card) +
        ∑ i : Fin 2, ∑ j : Fin 3, if cc6JunctionCutBit W S i j then 1 else 0) :
    ((cc6WordGraph W).edgeBoundary S).card =
      cc6TemplateBoundary (cc6TwoCutLinks (W 0) (W 1) true)
        (cc6TwoCutOwners (W 0) (W 1) true)
        (cc6TwoCutShore (cc6BlockPart W 0 S) (cc6BlockPart W 1 S)) := by
  rw [hboundary, cc6_two_template_boundary]
  simp only [Fin.sum_univ_two]
  rw [cc6_fin3_xor_sum_eq_countP, cc6_fin3_xor_sum_eq_countP]
  rw [cc6_closure2_seam0_count S, cc6_closure2_seam1_count S]
  simp [Nat.add_assoc]

/-- The one-pole closure pullback preserves both shore and complement sizes. -/
theorem cc6_closure1_shore_card {W : Fin 1 → CC6Letter}
    (S : Finset (CC6WordVertex W)) :
    (cc6BlockPart W 0 S).card = S.card := by
  simpa using (cc6BlockPart_card_sum W S)

theorem cc6_closure1_complement_card {W : Fin 1 → CC6Letter}
    (S : Finset (CC6WordVertex W)) :
    (univ \ cc6BlockPart W 0 S).card = (univ \ S).card := by
  have hcard : Fintype.card (CC6WordVertex W) = cc6PoleSize (W 0) := by
    rw [Fintype.card_sigma]
    simp
  rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_sdiff_of_subset (subset_univ _),
    Finset.card_univ, Finset.card_univ, hcard, cc6_closure1_shore_card]
  simp

/-- The two-pole closure flattening preserves both shore and complement sizes. -/
theorem cc6_closure2_shore_card {W : Fin 2 → CC6Letter}
    (S : Finset (CC6WordVertex W)) :
    (cc6TwoCutShore (cc6BlockPart W 0 S) (cc6BlockPart W 1 S)).card = S.card := by
  rw [cc6TwoCutShore_card]
  have hsum : (cc6BlockPart W 0 S).card + (cc6BlockPart W 1 S).card = S.card := by
    simpa [Fin.sum_univ_two] using (cc6BlockPart_card_sum W S)
  exact hsum

theorem cc6_closure2_complement_card {W : Fin 2 → CC6Letter}
    (S : Finset (CC6WordVertex W)) :
    (univ \ cc6TwoCutShore (cc6BlockPart W 0 S) (cc6BlockPart W 1 S)).card =
      (univ \ S).card := by
  have hcard : Fintype.card (CC6WordVertex W) =
      cc6PoleSize (W 0) + cc6PoleSize (W 1) := by
    rw [Fintype.card_sigma]
    simp [Fin.sum_univ_two]
  rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_sdiff_of_subset (subset_univ _),
    Finset.card_univ, Finset.card_univ, hcard,
    cc6_closure2_shore_card]
  simp

end SnarkBounds.DefectRatio
