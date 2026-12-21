module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 56 to 63)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 56..63` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 56: the potential inequality for the matching `qEntry 56` against all pairs. -/
theorem qRow056 : rowOK 56 = true := by
  decide +kernel

/-- Row 57: the potential inequality for the matching `qEntry 57` against all pairs. -/
theorem qRow057 : rowOK 57 = true := by
  decide +kernel

/-- Row 58: the potential inequality for the matching `qEntry 58` against all pairs. -/
theorem qRow058 : rowOK 58 = true := by
  decide +kernel

/-- Row 59: the potential inequality for the matching `qEntry 59` against all pairs. -/
theorem qRow059 : rowOK 59 = true := by
  decide +kernel

/-- Row 60: the potential inequality for the matching `qEntry 60` against all pairs. -/
theorem qRow060 : rowOK 60 = true := by
  decide +kernel

/-- Row 61: the potential inequality for the matching `qEntry 61` against all pairs. -/
theorem qRow061 : rowOK 61 = true := by
  decide +kernel

/-- Row 62: the potential inequality for the matching `qEntry 62` against all pairs. -/
theorem qRow062 : rowOK 62 = true := by
  decide +kernel

/-- Row 63: the potential inequality for the matching `qEntry 63` against all pairs. -/
theorem qRow063 : rowOK 63 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
