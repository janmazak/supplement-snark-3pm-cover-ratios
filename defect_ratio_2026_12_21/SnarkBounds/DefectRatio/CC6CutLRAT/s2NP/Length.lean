import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2NP

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- The cut-row mirror of the `s2NP` template has 63470 rows. -/
theorem length_eq : (iCutRows (cc6PoleSize .N + cc6PoleSize .P) (cc6TwoCutLinks .N .P false) (cc6TwoCutOwners .N .P false) false).length = 63470 := by
  rw [length_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.s2NP
