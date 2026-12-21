module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 152 to 159)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 152..159` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 152: the potential inequality for the matching `qEntry 152` against all pairs. -/
theorem qRow152 : rowOK 152 = true := by
  decide +kernel

/-- Row 153: the potential inequality for the matching `qEntry 153` against all pairs. -/
theorem qRow153 : rowOK 153 = true := by
  decide +kernel

/-- Row 154: the potential inequality for the matching `qEntry 154` against all pairs. -/
theorem qRow154 : rowOK 154 = true := by
  decide +kernel

/-- Row 155: the potential inequality for the matching `qEntry 155` against all pairs. -/
theorem qRow155 : rowOK 155 = true := by
  decide +kernel

/-- Row 156: the potential inequality for the matching `qEntry 156` against all pairs. -/
theorem qRow156 : rowOK 156 = true := by
  decide +kernel

/-- Row 157: the potential inequality for the matching `qEntry 157` against all pairs. -/
theorem qRow157 : rowOK 157 = true := by
  decide +kernel

/-- Row 158: the potential inequality for the matching `qEntry 158` against all pairs. -/
theorem qRow158 : rowOK 158 = true := by
  decide +kernel

/-- Row 159: the potential inequality for the matching `qEntry 159` against all pairs. -/
theorem qRow159 : rowOK 159 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
