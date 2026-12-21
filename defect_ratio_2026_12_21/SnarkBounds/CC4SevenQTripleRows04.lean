module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 32 to 39)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 32..39` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 32: the potential inequality for the matching `qEntry 32` against all pairs. -/
theorem qRow032 : rowOK 32 = true := by
  decide +kernel

/-- Row 33: the potential inequality for the matching `qEntry 33` against all pairs. -/
theorem qRow033 : rowOK 33 = true := by
  decide +kernel

/-- Row 34: the potential inequality for the matching `qEntry 34` against all pairs. -/
theorem qRow034 : rowOK 34 = true := by
  decide +kernel

/-- Row 35: the potential inequality for the matching `qEntry 35` against all pairs. -/
theorem qRow035 : rowOK 35 = true := by
  decide +kernel

/-- Row 36: the potential inequality for the matching `qEntry 36` against all pairs. -/
theorem qRow036 : rowOK 36 = true := by
  decide +kernel

/-- Row 37: the potential inequality for the matching `qEntry 37` against all pairs. -/
theorem qRow037 : rowOK 37 = true := by
  decide +kernel

/-- Row 38: the potential inequality for the matching `qEntry 38` against all pairs. -/
theorem qRow038 : rowOK 38 = true := by
  decide +kernel

/-- Row 39: the potential inequality for the matching `qEntry 39` against all pairs. -/
theorem qRow039 : rowOK 39 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
