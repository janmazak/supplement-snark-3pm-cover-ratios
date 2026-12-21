import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Fam54

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2PP

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- Family 54 of the `c2PP` certificate data is the segment of the cut-row mirror
at offset 221184 of length 320; the kernel checks this one segment only. -/
theorem slice_54 : Fam54.rows = ((iCutRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P true) (cc6TwoCutOwners .P .P true) true).drop 221184).take 320 := by
  rw [drop_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.c2PP
