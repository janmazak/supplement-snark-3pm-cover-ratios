module

public import SnarkBounds.DefectRatio.CC5CutTable

@[expose] public section

/-!
# Length-6 closed pair cut check (`lem:cc5cyclic`)

Isolated `decide +kernel` check for `checkClosedPairGrps` on length-6 `(2 + 1)`
circular words over `{P, C}`.
-/

namespace SnarkBounds.DefectRatio

theorem checkClosedPair3_ok :
    checkClosedPairGrps (toListG step2G2 8 0 1) (toListG pairedStepG 8 0 1) = true := by
  decide +kernel

end SnarkBounds.DefectRatio
