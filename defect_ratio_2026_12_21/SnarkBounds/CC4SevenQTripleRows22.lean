module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 176 to 183)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 176..183` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 176: the potential inequality for the matching `qEntry 176` against all pairs. -/
theorem qRow176 : rowOK 176 = true := by
  decide +kernel

/-- Row 177: the potential inequality for the matching `qEntry 177` against all pairs. -/
theorem qRow177 : rowOK 177 = true := by
  decide +kernel

/-- Row 178: the potential inequality for the matching `qEntry 178` against all pairs. -/
theorem qRow178 : rowOK 178 = true := by
  decide +kernel

/-- Row 179: the potential inequality for the matching `qEntry 179` against all pairs. -/
theorem qRow179 : rowOK 179 = true := by
  decide +kernel

/-- Row 180: the potential inequality for the matching `qEntry 180` against all pairs. -/
theorem qRow180 : rowOK 180 = true := by
  decide +kernel

/-- Row 181: the potential inequality for the matching `qEntry 181` against all pairs. -/
theorem qRow181 : rowOK 181 = true := by
  decide +kernel

/-- Row 182: the potential inequality for the matching `qEntry 182` against all pairs. -/
theorem qRow182 : rowOK 182 = true := by
  decide +kernel

/-- Row 183: the potential inequality for the matching `qEntry 183` against all pairs. -/
theorem qRow183 : rowOK 183 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
