import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Fam32

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2PP

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- Family 32 of the `c2PP` certificate data is the segment of the cut-row mirror
at offset 131072 of length 4096; the kernel checks this one segment only. -/
theorem slice_32 : Fam32.rows = ((iCutRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P true) (cc6TwoCutOwners .P .P true) true).drop 131072).take 4096 := by
  rw [drop_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.c2PP
