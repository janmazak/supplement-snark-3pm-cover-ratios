import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Fam16

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2PP

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- Family 16 of the `s2PP` certificate data is the segment of the cut-row mirror
at offset 65536 of length 4096; the kernel checks this one segment only. -/
theorem slice_16 : Fam16.rows = ((iCutRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P false) (cc6TwoCutOwners .P .P false) false).drop 65536).take 4096 := by
  rw [drop_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.s2PP
