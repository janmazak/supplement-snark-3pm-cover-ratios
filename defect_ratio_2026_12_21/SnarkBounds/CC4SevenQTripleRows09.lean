module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 72 to 79)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 72..79` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 72: the potential inequality for the matching `qEntry 72` against all pairs. -/
theorem qRow072 : rowOK 72 = true := by
  decide +kernel

/-- Row 73: the potential inequality for the matching `qEntry 73` against all pairs. -/
theorem qRow073 : rowOK 73 = true := by
  decide +kernel

/-- Row 74: the potential inequality for the matching `qEntry 74` against all pairs. -/
theorem qRow074 : rowOK 74 = true := by
  decide +kernel

/-- Row 75: the potential inequality for the matching `qEntry 75` against all pairs. -/
theorem qRow075 : rowOK 75 = true := by
  decide +kernel

/-- Row 76: the potential inequality for the matching `qEntry 76` against all pairs. -/
theorem qRow076 : rowOK 76 = true := by
  decide +kernel

/-- Row 77: the potential inequality for the matching `qEntry 77` against all pairs. -/
theorem qRow077 : rowOK 77 = true := by
  decide +kernel

/-- Row 78: the potential inequality for the matching `qEntry 78` against all pairs. -/
theorem qRow078 : rowOK 78 = true := by
  decide +kernel

/-- Row 79: the potential inequality for the matching `qEntry 79` against all pairs. -/
theorem qRow079 : rowOK 79 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
