import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2NP

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- The cut-row mirror of the `c2NP` template has 122954 rows. -/
theorem length_eq : (iCutRows (cc6PoleSize .N + cc6PoleSize .P) (cc6TwoCutLinks .N .P true) (cc6TwoCutOwners .N .P true) true).length = 122954 := by
  rw [length_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.c2NP
