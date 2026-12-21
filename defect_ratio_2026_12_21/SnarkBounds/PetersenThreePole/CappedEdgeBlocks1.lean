module

public import SnarkBounds.PetersenThreePole.Tables

@[expose] public section


/-!
Blocks 8 to 15 of 32 masks each, for the capped Petersen graph three-edge-connected. Assembled in `SnarkBounds.PetersenThreePole.MaskChecks`.
-/

namespace SnarkBounds

open SimpleGraph

theorem cappedPetersen_three_edge_connected_block08 :
    ∀ m, m < 2 ^ 10 → 32 * 8 ≤ m → m < 32 * 8 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block09 :
    ∀ m, m < 2 ^ 10 → 32 * 9 ≤ m → m < 32 * 9 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block10 :
    ∀ m, m < 2 ^ 10 → 32 * 10 ≤ m → m < 32 * 10 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block11 :
    ∀ m, m < 2 ^ 10 → 32 * 11 ≤ m → m < 32 * 11 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block12 :
    ∀ m, m < 2 ^ 10 → 32 * 12 ≤ m → m < 32 * 12 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block13 :
    ∀ m, m < 2 ^ 10 → 32 * 13 ≤ m → m < 32 * 13 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block14 :
    ∀ m, m < 2 ^ 10 → 32 * 14 ≤ m → m < 32 * 14 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block15 :
    ∀ m, m < 2 ^ 10 → 32 * 15 ≤ m → m < 32 * 15 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

end SnarkBounds
