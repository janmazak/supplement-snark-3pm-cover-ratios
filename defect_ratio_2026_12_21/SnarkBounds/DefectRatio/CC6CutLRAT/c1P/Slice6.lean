import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Fam6

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c1P

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- Family 6 of the `c1P` certificate data is the segment of the cut-row mirror
at offset 24576 of length 4096; the kernel checks this one segment only. -/
theorem slice_6 : Fam6.rows = ((iCutRows (cc6PoleSize .P) (cc6OneCutLinks .P true) (cc6OneCutOwners .P true) true).drop 24576).take 4096 := by
  rw [drop_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.c1P
