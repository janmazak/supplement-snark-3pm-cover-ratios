import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks
import SnarkBounds.DefectRatio.CC6CutLRAT.Segments
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Fam30

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c2NP

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- Family 30 of the `c2NP` certificate data is the segment of the cut-row mirror
at offset 122880 of length 74; the kernel checks this one segment only. -/
theorem slice_30 : Fam30.rows = ((iCutRows (cc6PoleSize .N + cc6PoleSize .P) (cc6TwoCutLinks .N .P true) (cc6TwoCutOwners .N .P true) true).drop 122880).take 74 := by
  rw [drop_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.c2NP
