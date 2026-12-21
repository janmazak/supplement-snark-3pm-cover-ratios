module

public import SnarkBounds.PetersenThreePole.Tables

@[expose] public section


/-!
Blocks 0 to 7 of 32 masks each, for the capped Petersen pole cut at least three. Assembled in `SnarkBounds.PetersenThreePole.MaskChecks`.
-/

namespace SnarkBounds

open SimpleGraph

theorem cappedPetersen_partial_pole_cut_block00 :
    ∀ m, m < 2 ^ 9 → 32 * 0 ≤ m → m < 32 * 0 + 32 →
      ∀ d : Bool, 0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl
        (cappedPoleShore (MaskReflection.maskFinset 9 m) d)).card := by
  decide +kernel

theorem cappedPetersen_partial_pole_cut_block01 :
    ∀ m, m < 2 ^ 9 → 32 * 1 ≤ m → m < 32 * 1 + 32 →
      ∀ d : Bool, 0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl
        (cappedPoleShore (MaskReflection.maskFinset 9 m) d)).card := by
  decide +kernel

theorem cappedPetersen_partial_pole_cut_block02 :
    ∀ m, m < 2 ^ 9 → 32 * 2 ≤ m → m < 32 * 2 + 32 →
      ∀ d : Bool, 0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl
        (cappedPoleShore (MaskReflection.maskFinset 9 m) d)).card := by
  decide +kernel

theorem cappedPetersen_partial_pole_cut_block03 :
    ∀ m, m < 2 ^ 9 → 32 * 3 ≤ m → m < 32 * 3 + 32 →
      ∀ d : Bool, 0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl
        (cappedPoleShore (MaskReflection.maskFinset 9 m) d)).card := by
  decide +kernel

theorem cappedPetersen_partial_pole_cut_block04 :
    ∀ m, m < 2 ^ 9 → 32 * 4 ≤ m → m < 32 * 4 + 32 →
      ∀ d : Bool, 0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl
        (cappedPoleShore (MaskReflection.maskFinset 9 m) d)).card := by
  decide +kernel

theorem cappedPetersen_partial_pole_cut_block05 :
    ∀ m, m < 2 ^ 9 → 32 * 5 ≤ m → m < 32 * 5 + 32 →
      ∀ d : Bool, 0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl
        (cappedPoleShore (MaskReflection.maskFinset 9 m) d)).card := by
  decide +kernel

theorem cappedPetersen_partial_pole_cut_block06 :
    ∀ m, m < 2 ^ 9 → 32 * 6 ≤ m → m < 32 * 6 + 32 →
      ∀ d : Bool, 0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl
        (cappedPoleShore (MaskReflection.maskFinset 9 m) d)).card := by
  decide +kernel

theorem cappedPetersen_partial_pole_cut_block07 :
    ∀ m, m < 2 ^ 9 → 32 * 7 ≤ m → m < 32 * 7 + 32 →
      ∀ d : Bool, 0 < (MaskReflection.maskFinset 9 m).card →
      (MaskReflection.maskFinset 9 m).card < 9 →
      3 ≤ (MaskReflection.cutPairs cappedAdjTbl
        (cappedPoleShore (MaskReflection.maskFinset 9 m) d)).card := by
  decide +kernel

end SnarkBounds
