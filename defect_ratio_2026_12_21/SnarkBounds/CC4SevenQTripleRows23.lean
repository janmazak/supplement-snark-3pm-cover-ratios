module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 184 to 191)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 184..191` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 184: the potential inequality for the matching `qEntry 184` against all pairs. -/
theorem qRow184 : rowOK 184 = true := by
  decide +kernel

/-- Row 185: the potential inequality for the matching `qEntry 185` against all pairs. -/
theorem qRow185 : rowOK 185 = true := by
  decide +kernel

/-- Row 186: the potential inequality for the matching `qEntry 186` against all pairs. -/
theorem qRow186 : rowOK 186 = true := by
  decide +kernel

/-- Row 187: the potential inequality for the matching `qEntry 187` against all pairs. -/
theorem qRow187 : rowOK 187 = true := by
  decide +kernel

/-- Row 188: the potential inequality for the matching `qEntry 188` against all pairs. -/
theorem qRow188 : rowOK 188 = true := by
  decide +kernel

/-- Row 189: the potential inequality for the matching `qEntry 189` against all pairs. -/
theorem qRow189 : rowOK 189 = true := by
  decide +kernel

/-- Row 190: the potential inequality for the matching `qEntry 190` against all pairs. -/
theorem qRow190 : rowOK 190 = true := by
  decide +kernel

/-- Row 191: the potential inequality for the matching `qEntry 191` against all pairs. -/
theorem qRow191 : rowOK 191 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
