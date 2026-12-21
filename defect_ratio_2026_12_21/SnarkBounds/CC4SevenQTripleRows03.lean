module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 24 to 31)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 24..31` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 24: the potential inequality for the matching `qEntry 24` against all pairs. -/
theorem qRow024 : rowOK 24 = true := by
  decide +kernel

/-- Row 25: the potential inequality for the matching `qEntry 25` against all pairs. -/
theorem qRow025 : rowOK 25 = true := by
  decide +kernel

/-- Row 26: the potential inequality for the matching `qEntry 26` against all pairs. -/
theorem qRow026 : rowOK 26 = true := by
  decide +kernel

/-- Row 27: the potential inequality for the matching `qEntry 27` against all pairs. -/
theorem qRow027 : rowOK 27 = true := by
  decide +kernel

/-- Row 28: the potential inequality for the matching `qEntry 28` against all pairs. -/
theorem qRow028 : rowOK 28 = true := by
  decide +kernel

/-- Row 29: the potential inequality for the matching `qEntry 29` against all pairs. -/
theorem qRow029 : rowOK 29 = true := by
  decide +kernel

/-- Row 30: the potential inequality for the matching `qEntry 30` against all pairs. -/
theorem qRow030 : rowOK 30 = true := by
  decide +kernel

/-- Row 31: the potential inequality for the matching `qEntry 31` against all pairs. -/
theorem qRow031 : rowOK 31 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
