import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2NN

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- The cut-row mirror of the `c2NN` template has 53204 rows. -/
theorem length_eq : (iCutRows (cc6PoleSize .N + cc6PoleSize .N) (cc6TwoCutLinks .N .N true) (cc6TwoCutOwners .N .N true) true).length = 53204 := by
  rw [length_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.c2NN
