module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 112 to 119)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 112..119` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 112: the potential inequality for the matching `qEntry 112` against all pairs. -/
theorem qRow112 : rowOK 112 = true := by
  decide +kernel

/-- Row 113: the potential inequality for the matching `qEntry 113` against all pairs. -/
theorem qRow113 : rowOK 113 = true := by
  decide +kernel

/-- Row 114: the potential inequality for the matching `qEntry 114` against all pairs. -/
theorem qRow114 : rowOK 114 = true := by
  decide +kernel

/-- Row 115: the potential inequality for the matching `qEntry 115` against all pairs. -/
theorem qRow115 : rowOK 115 = true := by
  decide +kernel

/-- Row 116: the potential inequality for the matching `qEntry 116` against all pairs. -/
theorem qRow116 : rowOK 116 = true := by
  decide +kernel

/-- Row 117: the potential inequality for the matching `qEntry 117` against all pairs. -/
theorem qRow117 : rowOK 117 = true := by
  decide +kernel

/-- Row 118: the potential inequality for the matching `qEntry 118` against all pairs. -/
theorem qRow118 : rowOK 118 = true := by
  decide +kernel

/-- Row 119: the potential inequality for the matching `qEntry 119` against all pairs. -/
theorem qRow119 : rowOK 119 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
