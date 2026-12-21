module

public import SnarkBounds.CC5Construction.ColGraphDefs

@[expose] public section


/-!
# triangle check on side `B`

Kernel check of one side of the colour graph (one side per module, to keep the peak memory
of each check module below the limit).
-/

namespace SnarkBounds

theorem cc5ColGraph_no_triangle_side_B : cc5ColGraph_no_triangle_side .B = true := by
  decide +kernel

end SnarkBounds
