module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 96 to 103)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 96..103` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 96: the potential inequality for the matching `qEntry 96` against all pairs. -/
theorem qRow096 : rowOK 96 = true := by
  decide +kernel

/-- Row 97: the potential inequality for the matching `qEntry 97` against all pairs. -/
theorem qRow097 : rowOK 97 = true := by
  decide +kernel

/-- Row 98: the potential inequality for the matching `qEntry 98` against all pairs. -/
theorem qRow098 : rowOK 98 = true := by
  decide +kernel

/-- Row 99: the potential inequality for the matching `qEntry 99` against all pairs. -/
theorem qRow099 : rowOK 99 = true := by
  decide +kernel

/-- Row 100: the potential inequality for the matching `qEntry 100` against all pairs. -/
theorem qRow100 : rowOK 100 = true := by
  decide +kernel

/-- Row 101: the potential inequality for the matching `qEntry 101` against all pairs. -/
theorem qRow101 : rowOK 101 = true := by
  decide +kernel

/-- Row 102: the potential inequality for the matching `qEntry 102` against all pairs. -/
theorem qRow102 : rowOK 102 = true := by
  decide +kernel

/-- Row 103: the potential inequality for the matching `qEntry 103` against all pairs. -/
theorem qRow103 : rowOK 103 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
