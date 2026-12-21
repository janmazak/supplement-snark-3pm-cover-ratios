module

public import SnarkBounds.CC5RowSearch
public import SnarkBounds.CC5RowSearchTable

@[expose] public section


namespace SnarkBounds

/-- Kernel check: every word at the final search level is one of the 146 packed rows. -/
theorem searchO40_rows :
    (searchO 40).all (fun z => rangeAny (fun i => decide (rowNat i = z)) 0 146) = true := by
  rw [searchO_eq_40]
  decide +kernel

end SnarkBounds
