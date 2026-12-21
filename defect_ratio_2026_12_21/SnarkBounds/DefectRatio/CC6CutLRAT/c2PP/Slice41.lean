import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Fam41

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2PP

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- Family 41 of the `c2PP` certificate data is the segment of the cut-row mirror
at offset 167936 of length 4096; the kernel checks this one segment only. -/
theorem slice_41 : Fam41.rows = ((iCutRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P true) (cc6TwoCutOwners .P .P true) true).drop 167936).take 4096 := by
  rw [drop_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.c2PP
