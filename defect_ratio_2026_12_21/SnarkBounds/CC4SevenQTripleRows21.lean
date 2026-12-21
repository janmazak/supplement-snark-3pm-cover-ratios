module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 168 to 175)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 168..175` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 168: the potential inequality for the matching `qEntry 168` against all pairs. -/
theorem qRow168 : rowOK 168 = true := by
  decide +kernel

/-- Row 169: the potential inequality for the matching `qEntry 169` against all pairs. -/
theorem qRow169 : rowOK 169 = true := by
  decide +kernel

/-- Row 170: the potential inequality for the matching `qEntry 170` against all pairs. -/
theorem qRow170 : rowOK 170 = true := by
  decide +kernel

/-- Row 171: the potential inequality for the matching `qEntry 171` against all pairs. -/
theorem qRow171 : rowOK 171 = true := by
  decide +kernel

/-- Row 172: the potential inequality for the matching `qEntry 172` against all pairs. -/
theorem qRow172 : rowOK 172 = true := by
  decide +kernel

/-- Row 173: the potential inequality for the matching `qEntry 173` against all pairs. -/
theorem qRow173 : rowOK 173 = true := by
  decide +kernel

/-- Row 174: the potential inequality for the matching `qEntry 174` against all pairs. -/
theorem qRow174 : rowOK 174 = true := by
  decide +kernel

/-- Row 175: the potential inequality for the matching `qEntry 175` against all pairs. -/
theorem qRow175 : rowOK 175 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
