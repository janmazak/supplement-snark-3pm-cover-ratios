import SnarkBounds.DefectRatio.CC6CutLRAT.IntRows
import SnarkBounds.DefectRatio.CC6CutLRAT.Blocks

namespace SnarkBounds.DefectRatio.CC6CutLRAT.c1P

open SnarkBounds.DefectRatio SnarkBounds.DefectRatio.CC6CutLRAT

/-- The cut-row mirror of the `c1P` template has 55065 rows. -/
theorem length_eq : (iCutRows (cc6PoleSize .P) (cc6OneCutLinks .P true) (cc6OneCutOwners .P true) true).length = 55065 := by
  rw [length_iCutRows]
  decide +kernel

end SnarkBounds.DefectRatio.CC6CutLRAT.c1P
