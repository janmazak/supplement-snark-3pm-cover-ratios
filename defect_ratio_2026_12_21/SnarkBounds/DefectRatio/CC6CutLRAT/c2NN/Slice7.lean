import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Fam7

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2NN

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- Family 7 of the `c2NN` certificate data is the segment of the cut-row mirror
at offset 28672 of length 4096; the kernel checks this one segment only. -/
theorem slice_7 : Fam7.rows = ((iCutRows (cc6PoleSize .N + cc6PoleSize .N) (cc6TwoCutLinks .N .N true) (cc6TwoCutOwners .N .N true) true).drop 28672).take 4096 := by
  rw [drop_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.c2NN
