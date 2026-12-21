module

public import SnarkBounds.DefectRatio.CC5CutTable

@[expose] public section

/-!
# Length-6 closed triple-ring cut check (`lem:cc5cyclic`)

Isolated `decide +kernel` check for `checkTripleRing` on length-6 `(1 + 1 + 1)`
circular words over `{P, C}`.
-/

namespace SnarkBounds.DefectRatio

theorem checkTripleRing3_ok :
    checkTripleRing true (toListG pairedStepG 8 0 1) (toListG pairedStepG 8 0 1) = true := by
  decide +kernel

end SnarkBounds.DefectRatio
