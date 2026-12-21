module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 128 to 135)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 128..135` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 128: the potential inequality for the matching `qEntry 128` against all pairs. -/
theorem qRow128 : rowOK 128 = true := by
  decide +kernel

/-- Row 129: the potential inequality for the matching `qEntry 129` against all pairs. -/
theorem qRow129 : rowOK 129 = true := by
  decide +kernel

/-- Row 130: the potential inequality for the matching `qEntry 130` against all pairs. -/
theorem qRow130 : rowOK 130 = true := by
  decide +kernel

/-- Row 131: the potential inequality for the matching `qEntry 131` against all pairs. -/
theorem qRow131 : rowOK 131 = true := by
  decide +kernel

/-- Row 132: the potential inequality for the matching `qEntry 132` against all pairs. -/
theorem qRow132 : rowOK 132 = true := by
  decide +kernel

/-- Row 133: the potential inequality for the matching `qEntry 133` against all pairs. -/
theorem qRow133 : rowOK 133 = true := by
  decide +kernel

/-- Row 134: the potential inequality for the matching `qEntry 134` against all pairs. -/
theorem qRow134 : rowOK 134 = true := by
  decide +kernel

/-- Row 135: the potential inequality for the matching `qEntry 135` against all pairs. -/
theorem qRow135 : rowOK 135 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
