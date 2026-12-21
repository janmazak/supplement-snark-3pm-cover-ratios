module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 40 to 47)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 40..47` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 40: the potential inequality for the matching `qEntry 40` against all pairs. -/
theorem qRow040 : rowOK 40 = true := by
  decide +kernel

/-- Row 41: the potential inequality for the matching `qEntry 41` against all pairs. -/
theorem qRow041 : rowOK 41 = true := by
  decide +kernel

/-- Row 42: the potential inequality for the matching `qEntry 42` against all pairs. -/
theorem qRow042 : rowOK 42 = true := by
  decide +kernel

/-- Row 43: the potential inequality for the matching `qEntry 43` against all pairs. -/
theorem qRow043 : rowOK 43 = true := by
  decide +kernel

/-- Row 44: the potential inequality for the matching `qEntry 44` against all pairs. -/
theorem qRow044 : rowOK 44 = true := by
  decide +kernel

/-- Row 45: the potential inequality for the matching `qEntry 45` against all pairs. -/
theorem qRow045 : rowOK 45 = true := by
  decide +kernel

/-- Row 46: the potential inequality for the matching `qEntry 46` against all pairs. -/
theorem qRow046 : rowOK 46 = true := by
  decide +kernel

/-- Row 47: the potential inequality for the matching `qEntry 47` against all pairs. -/
theorem qRow047 : rowOK 47 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
