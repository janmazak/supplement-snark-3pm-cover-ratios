module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 104 to 111)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 104..111` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 104: the potential inequality for the matching `qEntry 104` against all pairs. -/
theorem qRow104 : rowOK 104 = true := by
  decide +kernel

/-- Row 105: the potential inequality for the matching `qEntry 105` against all pairs. -/
theorem qRow105 : rowOK 105 = true := by
  decide +kernel

/-- Row 106: the potential inequality for the matching `qEntry 106` against all pairs. -/
theorem qRow106 : rowOK 106 = true := by
  decide +kernel

/-- Row 107: the potential inequality for the matching `qEntry 107` against all pairs. -/
theorem qRow107 : rowOK 107 = true := by
  decide +kernel

/-- Row 108: the potential inequality for the matching `qEntry 108` against all pairs. -/
theorem qRow108 : rowOK 108 = true := by
  decide +kernel

/-- Row 109: the potential inequality for the matching `qEntry 109` against all pairs. -/
theorem qRow109 : rowOK 109 = true := by
  decide +kernel

/-- Row 110: the potential inequality for the matching `qEntry 110` against all pairs. -/
theorem qRow110 : rowOK 110 = true := by
  decide +kernel

/-- Row 111: the potential inequality for the matching `qEntry 111` against all pairs. -/
theorem qRow111 : rowOK 111 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
