module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 16 to 23)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 16..23` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 16: the potential inequality for the matching `qEntry 16` against all pairs. -/
theorem qRow016 : rowOK 16 = true := by
  decide +kernel

/-- Row 17: the potential inequality for the matching `qEntry 17` against all pairs. -/
theorem qRow017 : rowOK 17 = true := by
  decide +kernel

/-- Row 18: the potential inequality for the matching `qEntry 18` against all pairs. -/
theorem qRow018 : rowOK 18 = true := by
  decide +kernel

/-- Row 19: the potential inequality for the matching `qEntry 19` against all pairs. -/
theorem qRow019 : rowOK 19 = true := by
  decide +kernel

/-- Row 20: the potential inequality for the matching `qEntry 20` against all pairs. -/
theorem qRow020 : rowOK 20 = true := by
  decide +kernel

/-- Row 21: the potential inequality for the matching `qEntry 21` against all pairs. -/
theorem qRow021 : rowOK 21 = true := by
  decide +kernel

/-- Row 22: the potential inequality for the matching `qEntry 22` against all pairs. -/
theorem qRow022 : rowOK 22 = true := by
  decide +kernel

/-- Row 23: the potential inequality for the matching `qEntry 23` against all pairs. -/
theorem qRow023 : rowOK 23 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
