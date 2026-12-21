import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Fam28

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2PN

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- Family 28 of the `c2PN` certificate data is the segment of the cut-row mirror
at offset 114688 of length 4096; the kernel checks this one segment only. -/
theorem slice_28 : Fam28.rows = ((iCutRows (cc6PoleSize .P + cc6PoleSize .N) (cc6TwoCutLinks .P .N true) (cc6TwoCutOwners .P .N true) true).drop 114688).take 4096 := by
  rw [drop_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.c2PN
