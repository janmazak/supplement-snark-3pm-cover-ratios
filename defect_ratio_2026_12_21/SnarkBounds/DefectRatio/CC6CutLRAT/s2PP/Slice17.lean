import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Fam17

namespace SnarkBounds.DefectRatio.CC6CutLRAT.s2PP

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- Family 17 of the `s2PP` certificate data is the segment of the cut-row mirror
at offset 69632 of length 4096; the kernel checks this one segment only. -/
theorem slice_17 : Fam17.rows = ((iCutRows (cc6PoleSize .P + cc6PoleSize .P) (cc6TwoCutLinks .P .P false) (cc6TwoCutOwners .P .P false) false).drop 69632).take 4096 := by
  rw [drop_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.s2PP
