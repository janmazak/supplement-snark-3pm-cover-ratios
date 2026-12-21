module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 136 to 143)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 136..143` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 136: the potential inequality for the matching `qEntry 136` against all pairs. -/
theorem qRow136 : rowOK 136 = true := by
  decide +kernel

/-- Row 137: the potential inequality for the matching `qEntry 137` against all pairs. -/
theorem qRow137 : rowOK 137 = true := by
  decide +kernel

/-- Row 138: the potential inequality for the matching `qEntry 138` against all pairs. -/
theorem qRow138 : rowOK 138 = true := by
  decide +kernel

/-- Row 139: the potential inequality for the matching `qEntry 139` against all pairs. -/
theorem qRow139 : rowOK 139 = true := by
  decide +kernel

/-- Row 140: the potential inequality for the matching `qEntry 140` against all pairs. -/
theorem qRow140 : rowOK 140 = true := by
  decide +kernel

/-- Row 141: the potential inequality for the matching `qEntry 141` against all pairs. -/
theorem qRow141 : rowOK 141 = true := by
  decide +kernel

/-- Row 142: the potential inequality for the matching `qEntry 142` against all pairs. -/
theorem qRow142 : rowOK 142 = true := by
  decide +kernel

/-- Row 143: the potential inequality for the matching `qEntry 143` against all pairs. -/
theorem qRow143 : rowOK 143 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
