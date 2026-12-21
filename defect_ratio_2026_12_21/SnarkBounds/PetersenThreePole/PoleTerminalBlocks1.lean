module

public import SnarkBounds.PetersenThreePole.Tables

@[expose] public section


/-!
Blocks 8 to 15 of 32 masks each, for crossing internal edges plus terminals on the shore at least three. Assembled in `SnarkBounds.PetersenThreePole.MaskChecks`.
-/

namespace SnarkBounds

open SimpleGraph

theorem petersenThreePole_partial_boundary_plus_terminals_three_block08 :
    ∀ m, m < 2 ^ 9 → 32 * 8 ≤ m → m < 32 * 8 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card +
        (MaskReflection.maskFinset 9 m ∩ petersenPoleTerminals).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_plus_terminals_three_block09 :
    ∀ m, m < 2 ^ 9 → 32 * 9 ≤ m → m < 32 * 9 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card +
        (MaskReflection.maskFinset 9 m ∩ petersenPoleTerminals).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_plus_terminals_three_block10 :
    ∀ m, m < 2 ^ 9 → 32 * 10 ≤ m → m < 32 * 10 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card +
        (MaskReflection.maskFinset 9 m ∩ petersenPoleTerminals).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_plus_terminals_three_block11 :
    ∀ m, m < 2 ^ 9 → 32 * 11 ≤ m → m < 32 * 11 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card +
        (MaskReflection.maskFinset 9 m ∩ petersenPoleTerminals).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_plus_terminals_three_block12 :
    ∀ m, m < 2 ^ 9 → 32 * 12 ≤ m → m < 32 * 12 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card +
        (MaskReflection.maskFinset 9 m ∩ petersenPoleTerminals).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_plus_terminals_three_block13 :
    ∀ m, m < 2 ^ 9 → 32 * 13 ≤ m → m < 32 * 13 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card +
        (MaskReflection.maskFinset 9 m ∩ petersenPoleTerminals).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_plus_terminals_three_block14 :
    ∀ m, m < 2 ^ 9 → 32 * 14 ≤ m → m < 32 * 14 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card +
        (MaskReflection.maskFinset 9 m ∩ petersenPoleTerminals).card := by
  decide +kernel

theorem petersenThreePole_partial_boundary_plus_terminals_three_block15 :
    ∀ m, m < 2 ^ 9 → 32 * 15 ≤ m → m < 32 * 15 + 32 →
      0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs petersenAdjTbl (MaskReflection.maskFinset 9 m)).card +
        (MaskReflection.maskFinset 9 m ∩ petersenPoleTerminals).card := by
  decide +kernel

end SnarkBounds
