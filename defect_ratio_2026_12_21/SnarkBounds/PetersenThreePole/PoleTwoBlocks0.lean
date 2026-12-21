module

public import SnarkBounds.PetersenThreePole.Tables

@[expose] public section


/-!
Blocks 0 to 7 of 32 masks each, for at least two crossing internal edges when `0 < |Y| < 9`. Assembled in `SnarkBounds.PetersenThreePole.MaskChecks`.
-/

namespace SnarkBounds

open SimpleGraph

theorem petersenThreePole_partial_boundary_two_block00 :
    ∀ m, m < 2 ^ 9 → 32 * 0 ≤ m → m < 32 * 0 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      2 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_two_block01 :
    ∀ m, m < 2 ^ 9 → 32 * 1 ≤ m → m < 32 * 1 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      2 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_two_block02 :
    ∀ m, m < 2 ^ 9 → 32 * 2 ≤ m → m < 32 * 2 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      2 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_two_block03 :
    ∀ m, m < 2 ^ 9 → 32 * 3 ≤ m → m < 32 * 3 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      2 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_two_block04 :
    ∀ m, m < 2 ^ 9 → 32 * 4 ≤ m → m < 32 * 4 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      2 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_two_block05 :
    ∀ m, m < 2 ^ 9 → 32 * 5 ≤ m → m < 32 * 5 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      2 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_two_block06 :
    ∀ m, m < 2 ^ 9 → 32 * 6 ≤ m → m < 32 * 6 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      2 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_two_block07 :
    ∀ m, m < 2 ^ 9 → 32 * 7 ≤ m → m < 32 * 7 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      2 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card := by
  decide +kernel

end SnarkBounds
