import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Fam6

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2NN

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- Family 6 of the `s2NN` certificate data is the segment of the cut-row mirror
at offset 24576 of length 3344; the kernel checks this one segment only. -/
theorem slice_6 : Fam6.rows = ((iCutRows (cc6PoleSize .N + cc6PoleSize .N) (cc6TwoCutLinks .N .N false) (cc6TwoCutOwners .N .N false) false).drop 24576).take 3344 := by
  rw [drop_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.s2NN
