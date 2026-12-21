module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 144 to 151)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 144..151` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 144: the potential inequality for the matching `qEntry 144` against all pairs. -/
theorem qRow144 : rowOK 144 = true := by
  decide +kernel

/-- Row 145: the potential inequality for the matching `qEntry 145` against all pairs. -/
theorem qRow145 : rowOK 145 = true := by
  decide +kernel

/-- Row 146: the potential inequality for the matching `qEntry 146` against all pairs. -/
theorem qRow146 : rowOK 146 = true := by
  decide +kernel

/-- Row 147: the potential inequality for the matching `qEntry 147` against all pairs. -/
theorem qRow147 : rowOK 147 = true := by
  decide +kernel

/-- Row 148: the potential inequality for the matching `qEntry 148` against all pairs. -/
theorem qRow148 : rowOK 148 = true := by
  decide +kernel

/-- Row 149: the potential inequality for the matching `qEntry 149` against all pairs. -/
theorem qRow149 : rowOK 149 = true := by
  decide +kernel

/-- Row 150: the potential inequality for the matching `qEntry 150` against all pairs. -/
theorem qRow150 : rowOK 150 = true := by
  decide +kernel

/-- Row 151: the potential inequality for the matching `qEntry 151` against all pairs. -/
theorem qRow151 : rowOK 151 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
