module

public import SnarkBounds.DefectRatio.CC5PotentialSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pChecked_43_3 : checkRowsP 43 3 = true := by decide +kernel
private theorem pChecked_46_3 : checkRowsP 46 3 = true := by decide +kernel
private theorem pChecked_49_4 : checkRowsP 49 4 = true := by decide +kernel

theorem pRows6 (i : Nat) (hi1 : 43 ≤ i) (hi2 : i < 53) : checkRowP i = true :=
  if h0 : i < 46 then checkRowsP_sound 43 3 i pChecked_43_3 (by omega) h0
  else if h1 : i < 49 then checkRowsP_sound 46 3 i pChecked_46_3 (by omega) h1
  else checkRowsP_sound 49 4 i pChecked_49_4 (by omega) (by omega)

end SnarkBounds.DefectRatio
