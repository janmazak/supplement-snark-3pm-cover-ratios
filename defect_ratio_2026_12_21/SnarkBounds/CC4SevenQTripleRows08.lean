module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 64 to 71)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 64..71` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 64: the potential inequality for the matching `qEntry 64` against all pairs. -/
theorem qRow064 : rowOK 64 = true := by
  decide +kernel

/-- Row 65: the potential inequality for the matching `qEntry 65` against all pairs. -/
theorem qRow065 : rowOK 65 = true := by
  decide +kernel

/-- Row 66: the potential inequality for the matching `qEntry 66` against all pairs. -/
theorem qRow066 : rowOK 66 = true := by
  decide +kernel

/-- Row 67: the potential inequality for the matching `qEntry 67` against all pairs. -/
theorem qRow067 : rowOK 67 = true := by
  decide +kernel

/-- Row 68: the potential inequality for the matching `qEntry 68` against all pairs. -/
theorem qRow068 : rowOK 68 = true := by
  decide +kernel

/-- Row 69: the potential inequality for the matching `qEntry 69` against all pairs. -/
theorem qRow069 : rowOK 69 = true := by
  decide +kernel

/-- Row 70: the potential inequality for the matching `qEntry 70` against all pairs. -/
theorem qRow070 : rowOK 70 = true := by
  decide +kernel

/-- Row 71: the potential inequality for the matching `qEntry 71` against all pairs. -/
theorem qRow071 : rowOK 71 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
