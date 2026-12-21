module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 0 to 7)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 0..7` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 0: the potential inequality for the matching `qEntry 0` against all pairs. -/
theorem qRow000 : rowOK 0 = true := by
  decide +kernel

/-- Row 1: the potential inequality for the matching `qEntry 1` against all pairs. -/
theorem qRow001 : rowOK 1 = true := by
  decide +kernel

/-- Row 2: the potential inequality for the matching `qEntry 2` against all pairs. -/
theorem qRow002 : rowOK 2 = true := by
  decide +kernel

/-- Row 3: the potential inequality for the matching `qEntry 3` against all pairs. -/
theorem qRow003 : rowOK 3 = true := by
  decide +kernel

/-- Row 4: the potential inequality for the matching `qEntry 4` against all pairs. -/
theorem qRow004 : rowOK 4 = true := by
  decide +kernel

/-- Row 5: the potential inequality for the matching `qEntry 5` against all pairs. -/
theorem qRow005 : rowOK 5 = true := by
  decide +kernel

/-- Row 6: the potential inequality for the matching `qEntry 6` against all pairs. -/
theorem qRow006 : rowOK 6 = true := by
  decide +kernel

/-- Row 7: the potential inequality for the matching `qEntry 7` against all pairs. -/
theorem qRow007 : rowOK 7 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
