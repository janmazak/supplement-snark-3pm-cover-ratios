module

public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Row checks of the local triple potential for `Q` (rows 192 to 199)

Each theorem is one kernel check of `rowOK i`, the potential inequality for the
matching `qEntry 192..199` against all pairs of packed matchings.  Each row is
a separate declaration so that the kernel cache is released between rows.
-/

namespace SnarkBounds.CC4SevenQTriple

/-- Row 192: the potential inequality for the matching `qEntry 192` against all pairs. -/
theorem qRow192 : rowOK 192 = true := by
  decide +kernel

/-- Row 193: the potential inequality for the matching `qEntry 193` against all pairs. -/
theorem qRow193 : rowOK 193 = true := by
  decide +kernel

/-- Row 194: the potential inequality for the matching `qEntry 194` against all pairs. -/
theorem qRow194 : rowOK 194 = true := by
  decide +kernel

/-- Row 195: the potential inequality for the matching `qEntry 195` against all pairs. -/
theorem qRow195 : rowOK 195 = true := by
  decide +kernel

/-- Row 196: the potential inequality for the matching `qEntry 196` against all pairs. -/
theorem qRow196 : rowOK 196 = true := by
  decide +kernel

/-- Row 197: the potential inequality for the matching `qEntry 197` against all pairs. -/
theorem qRow197 : rowOK 197 = true := by
  decide +kernel

/-- Row 198: the potential inequality for the matching `qEntry 198` against all pairs. -/
theorem qRow198 : rowOK 198 = true := by
  decide +kernel

/-- Row 199: the potential inequality for the matching `qEntry 199` against all pairs. -/
theorem qRow199 : rowOK 199 = true := by
  decide +kernel

end SnarkBounds.CC4SevenQTriple
