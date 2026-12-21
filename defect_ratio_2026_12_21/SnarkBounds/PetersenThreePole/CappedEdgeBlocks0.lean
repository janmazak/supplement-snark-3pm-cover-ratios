module

public import SnarkBounds.PetersenThreePole.Tables

@[expose] public section


/-!
Blocks 0 to 7 of 32 masks each, for the capped Petersen graph three-edge-connected. Assembled in `SnarkBounds.PetersenThreePole.MaskChecks`.
-/

namespace SnarkBounds

open SimpleGraph

theorem cappedPetersen_three_edge_connected_block00 :
    ∀ m, m < 2 ^ 10 → 32 * 0 ≤ m → m < 32 * 0 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block01 :
    ∀ m, m < 2 ^ 10 → 32 * 1 ≤ m → m < 32 * 1 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block02 :
    ∀ m, m < 2 ^ 10 → 32 * 2 ≤ m → m < 32 * 2 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block03 :
    ∀ m, m < 2 ^ 10 → 32 * 3 ≤ m → m < 32 * 3 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block04 :
    ∀ m, m < 2 ^ 10 → 32 * 4 ≤ m → m < 32 * 4 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block05 :
    ∀ m, m < 2 ^ 10 → 32 * 5 ≤ m → m < 32 * 5 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block06 :
    ∀ m, m < 2 ^ 10 → 32 * 6 ≤ m → m < 32 * 6 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

theorem cappedPetersen_three_edge_connected_block07 :
    ∀ m, m < 2 ^ 10 → 32 * 7 ≤ m → m < 32 * 7 + 32 →
      (MaskReflection.maskFinset 10 m).Nonempty →
      (Finset.univ \ MaskReflection.maskFinset 10 m).Nonempty →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl (MaskReflection.maskFinset 10 m)).card := by
  decide +kernel

end SnarkBounds
