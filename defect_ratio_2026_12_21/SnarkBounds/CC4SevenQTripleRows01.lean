module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 8 to 15)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 8..15` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 8: the potential inequality for the matching `qEntry 8` against all pairs. -/
theorem qRow008 : rowOK 8 = true := by
  decide +kernel

/-- Row 9: the potential inequality for the matching `qEntry 9` against all pairs. -/
theorem qRow009 : rowOK 9 = true := by
  decide +kernel

/-- Row 10: the potential inequality for the matching `qEntry 10` against all pairs. -/
theorem qRow010 : rowOK 10 = true := by
  decide +kernel

/-- Row 11: the potential inequality for the matching `qEntry 11` against all pairs. -/
theorem qRow011 : rowOK 11 = true := by
  decide +kernel

/-- Row 12: the potential inequality for the matching `qEntry 12` against all pairs. -/
theorem qRow012 : rowOK 12 = true := by
  decide +kernel

/-- Row 13: the potential inequality for the matching `qEntry 13` against all pairs. -/
theorem qRow013 : rowOK 13 = true := by
  decide +kernel

/-- Row 14: the potential inequality for the matching `qEntry 14` against all pairs. -/
theorem qRow014 : rowOK 14 = true := by
  decide +kernel

/-- Row 15: the potential inequality for the matching `qEntry 15` against all pairs. -/
theorem qRow015 : rowOK 15 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
