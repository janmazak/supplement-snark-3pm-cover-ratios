module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 88 to 95)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 88..95` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 88: the potential inequality for the matching `qEntry 88` against all pairs. -/
theorem qRow088 : rowOK 88 = true := by
  decide +kernel

/-- Row 89: the potential inequality for the matching `qEntry 89` against all pairs. -/
theorem qRow089 : rowOK 89 = true := by
  decide +kernel

/-- Row 90: the potential inequality for the matching `qEntry 90` against all pairs. -/
theorem qRow090 : rowOK 90 = true := by
  decide +kernel

/-- Row 91: the potential inequality for the matching `qEntry 91` against all pairs. -/
theorem qRow091 : rowOK 91 = true := by
  decide +kernel

/-- Row 92: the potential inequality for the matching `qEntry 92` against all pairs. -/
theorem qRow092 : rowOK 92 = true := by
  decide +kernel

/-- Row 93: the potential inequality for the matching `qEntry 93` against all pairs. -/
theorem qRow093 : rowOK 93 = true := by
  decide +kernel

/-- Row 94: the potential inequality for the matching `qEntry 94` against all pairs. -/
theorem qRow094 : rowOK 94 = true := by
  decide +kernel

/-- Row 95: the potential inequality for the matching `qEntry 95` against all pairs. -/
theorem qRow095 : rowOK 95 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
