module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 200 to 207)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 200..207` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 200: the potential inequality for the matching `qEntry 200` against all pairs. -/
theorem qRow200 : rowOK 200 = true := by
  decide +kernel

/-- Row 201: the potential inequality for the matching `qEntry 201` against all pairs. -/
theorem qRow201 : rowOK 201 = true := by
  decide +kernel

/-- Row 202: the potential inequality for the matching `qEntry 202` against all pairs. -/
theorem qRow202 : rowOK 202 = true := by
  decide +kernel

/-- Row 203: the potential inequality for the matching `qEntry 203` against all pairs. -/
theorem qRow203 : rowOK 203 = true := by
  decide +kernel

/-- Row 204: the potential inequality for the matching `qEntry 204` against all pairs. -/
theorem qRow204 : rowOK 204 = true := by
  decide +kernel

/-- Row 205: the potential inequality for the matching `qEntry 205` against all pairs. -/
theorem qRow205 : rowOK 205 = true := by
  decide +kernel

/-- Row 206: the potential inequality for the matching `qEntry 206` against all pairs. -/
theorem qRow206 : rowOK 206 = true := by
  decide +kernel

/-- Row 207: the potential inequality for the matching `qEntry 207` against all pairs. -/
theorem qRow207 : rowOK 207 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
