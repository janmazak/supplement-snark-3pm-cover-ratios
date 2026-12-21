module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 48 to 55)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 48..55` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 48: the potential inequality for the matching `qEntry 48` against all pairs. -/
theorem qRow048 : rowOK 48 = true := by
  decide +kernel

/-- Row 49: the potential inequality for the matching `qEntry 49` against all pairs. -/
theorem qRow049 : rowOK 49 = true := by
  decide +kernel

/-- Row 50: the potential inequality for the matching `qEntry 50` against all pairs. -/
theorem qRow050 : rowOK 50 = true := by
  decide +kernel

/-- Row 51: the potential inequality for the matching `qEntry 51` against all pairs. -/
theorem qRow051 : rowOK 51 = true := by
  decide +kernel

/-- Row 52: the potential inequality for the matching `qEntry 52` against all pairs. -/
theorem qRow052 : rowOK 52 = true := by
  decide +kernel

/-- Row 53: the potential inequality for the matching `qEntry 53` against all pairs. -/
theorem qRow053 : rowOK 53 = true := by
  decide +kernel

/-- Row 54: the potential inequality for the matching `qEntry 54` against all pairs. -/
theorem qRow054 : rowOK 54 = true := by
  decide +kernel

/-- Row 55: the potential inequality for the matching `qEntry 55` against all pairs. -/
theorem qRow055 : rowOK 55 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
