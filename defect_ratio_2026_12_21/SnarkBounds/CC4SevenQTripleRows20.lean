module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 160 to 167)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 160..167` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 160: the potential inequality for the matching `qEntry 160` against all pairs. -/
theorem qRow160 : rowOK 160 = true := by
  decide +kernel

/-- Row 161: the potential inequality for the matching `qEntry 161` against all pairs. -/
theorem qRow161 : rowOK 161 = true := by
  decide +kernel

/-- Row 162: the potential inequality for the matching `qEntry 162` against all pairs. -/
theorem qRow162 : rowOK 162 = true := by
  decide +kernel

/-- Row 163: the potential inequality for the matching `qEntry 163` against all pairs. -/
theorem qRow163 : rowOK 163 = true := by
  decide +kernel

/-- Row 164: the potential inequality for the matching `qEntry 164` against all pairs. -/
theorem qRow164 : rowOK 164 = true := by
  decide +kernel

/-- Row 165: the potential inequality for the matching `qEntry 165` against all pairs. -/
theorem qRow165 : rowOK 165 = true := by
  decide +kernel

/-- Row 166: the potential inequality for the matching `qEntry 166` against all pairs. -/
theorem qRow166 : rowOK 166 = true := by
  decide +kernel

/-- Row 167: the potential inequality for the matching `qEntry 167` against all pairs. -/
theorem qRow167 : rowOK 167 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
