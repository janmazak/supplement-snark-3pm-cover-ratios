module

public import SnarkBounds.PetersenThreePole.Tables

@[expose] public section


/-!
Blocks 24 to 31 of 32 masks each, for the capped Petersen graph three-edge-connected. Assembled in `SnarkBounds.PetersenThreePole.MaskChecks`.
-/

namespace SnarkBounds

open SimpleGraph

theorem cappedPetersen_three_edge_connected_block24 :
    ∀ m, m < 2 ^ 10 → 32 * 24 ≤ m → m < 32 * 24 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block25 :
    ∀ m, m < 2 ^ 10 → 32 * 25 ≤ m → m < 32 * 25 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block26 :
    ∀ m, m < 2 ^ 10 → 32 * 26 ≤ m → m < 32 * 26 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block27 :
    ∀ m, m < 2 ^ 10 → 32 * 27 ≤ m → m < 32 * 27 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block28 :
    ∀ m, m < 2 ^ 10 → 32 * 28 ≤ m → m < 32 * 28 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block29 :
    ∀ m, m < 2 ^ 10 → 32 * 29 ≤ m → m < 32 * 29 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block30 :
    ∀ m, m < 2 ^ 10 → 32 * 30 ≤ m → m < 32 * 30 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block31 :
    ∀ m, m < 2 ^ 10 → 32 * 31 ≤ m → m < 32 * 31 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

end SnarkBounds
