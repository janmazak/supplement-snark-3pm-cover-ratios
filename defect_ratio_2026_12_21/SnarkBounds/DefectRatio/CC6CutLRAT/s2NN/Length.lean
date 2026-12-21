import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2NN

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- The cut-row mirror of the `s2NN` template has 27920 rows. -/
theorem length_eq : (iCutRows (cc6PoleSize .N + cc6PoleSize .N) (cc6TwoCutLinks .N .N false) (cc6TwoCutOwners .N .N false) false).length = 27920 := by
  rw [length_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.s2NN
