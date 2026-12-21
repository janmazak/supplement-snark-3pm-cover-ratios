import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2PN

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- The cut-row mirror of the `c2PN` template has 122954 rows. -/
theorem length_eq : (iCutRows (cc6PoleSize .P + cc6PoleSize .N) (cc6TwoCutLinks .P .N true) (cc6TwoCutOwners .P .N true) true).length = 122954 := by
  rw [length_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.c2PN
