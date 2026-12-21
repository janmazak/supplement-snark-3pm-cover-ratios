module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 120 to 127)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 120..127` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 120: the potential inequality for the matching `qEntry 120` against all pairs. -/
theorem qRow120 : rowOK 120 = true := by
  decide +kernel

/-- Row 121: the potential inequality for the matching `qEntry 121` against all pairs. -/
theorem qRow121 : rowOK 121 = true := by
  decide +kernel

/-- Row 122: the potential inequality for the matching `qEntry 122` against all pairs. -/
theorem qRow122 : rowOK 122 = true := by
  decide +kernel

/-- Row 123: the potential inequality for the matching `qEntry 123` against all pairs. -/
theorem qRow123 : rowOK 123 = true := by
  decide +kernel

/-- Row 124: the potential inequality for the matching `qEntry 124` against all pairs. -/
theorem qRow124 : rowOK 124 = true := by
  decide +kernel

/-- Row 125: the potential inequality for the matching `qEntry 125` against all pairs. -/
theorem qRow125 : rowOK 125 = true := by
  decide +kernel

/-- Row 126: the potential inequality for the matching `qEntry 126` against all pairs. -/
theorem qRow126 : rowOK 126 = true := by
  decide +kernel

/-- Row 127: the potential inequality for the matching `qEntry 127` against all pairs. -/
theorem qRow127 : rowOK 127 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
