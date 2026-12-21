import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Fam12

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2PN

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- Family 12 of the `s2PN` certificate data is the segment of the cut-row mirror
at offset 49152 of length 4096; the kernel checks this one segment only. -/
theorem slice_12 : Fam12.rows = ((iCutRows (cc6PoleSize .P + cc6PoleSize .N) (cc6TwoCutLinks .P .N false) (cc6TwoCutOwners .P .N false) false).drop 49152).take 4096 := by
  rw [drop_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.s2PN
