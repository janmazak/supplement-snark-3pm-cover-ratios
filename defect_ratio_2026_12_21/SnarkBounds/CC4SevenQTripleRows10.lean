module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 80 to 87)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 80..87` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 80: the potential inequality for the matching `qEntry 80` against all pairs. -/
theorem qRow080 : rowOK 80 = true := by
  decide +kernel

/-- Row 81: the potential inequality for the matching `qEntry 81` against all pairs. -/
theorem qRow081 : rowOK 81 = true := by
  decide +kernel

/-- Row 82: the potential inequality for the matching `qEntry 82` against all pairs. -/
theorem qRow082 : rowOK 82 = true := by
  decide +kernel

/-- Row 83: the potential inequality for the matching `qEntry 83` against all pairs. -/
theorem qRow083 : rowOK 83 = true := by
  decide +kernel

/-- Row 84: the potential inequality for the matching `qEntry 84` against all pairs. -/
theorem qRow084 : rowOK 84 = true := by
  decide +kernel

/-- Row 85: the potential inequality for the matching `qEntry 85` against all pairs. -/
theorem qRow085 : rowOK 85 = true := by
  decide +kernel

/-- Row 86: the potential inequality for the matching `qEntry 86` against all pairs. -/
theorem qRow086 : rowOK 86 = true := by
  decide +kernel

/-- Row 87: the potential inequality for the matching `qEntry 87` against all pairs. -/
theorem qRow087 : rowOK 87 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
