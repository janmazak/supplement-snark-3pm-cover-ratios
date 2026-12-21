module

public import SnarkBounds.PetersenThreePole.Tables

@[expose] public section


/-!
Blocks 16 to 23 of 32 masks each, for the capped Petersen graph three-edge-connected. Assembled in `SnarkBounds.PetersenThreePole.MaskChecks`.
-/

namespace SnarkBounds

open SimpleGraph

theorem cappedPetersen_three_edge_connected_block16 :
    ∀ m, m < 2 ^ 10 → 32 * 16 ≤ m → m < 32 * 16 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block17 :
    ∀ m, m < 2 ^ 10 → 32 * 17 ≤ m → m < 32 * 17 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block18 :
    ∀ m, m < 2 ^ 10 → 32 * 18 ≤ m → m < 32 * 18 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block19 :
    ∀ m, m < 2 ^ 10 → 32 * 19 ≤ m → m < 32 * 19 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block20 :
    ∀ m, m < 2 ^ 10 → 32 * 20 ≤ m → m < 32 * 20 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block21 :
    ∀ m, m < 2 ^ 10 → 32 * 21 ≤ m → m < 32 * 21 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block22 :
    ∀ m, m < 2 ^ 10 → 32 * 22 ≤ m → m < 32 * 22 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block23 :
    ∀ m, m < 2 ^ 10 → 32 * 23 ≤ m → m < 32 * 23 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

end SnarkBounds
