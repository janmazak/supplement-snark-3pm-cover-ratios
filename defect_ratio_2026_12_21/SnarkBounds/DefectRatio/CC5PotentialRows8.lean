module

public import SnarkBounds.DefectRatio.CC5PotentialSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pChecked_65_5 : checkRowsP 65 5 = true := by decide +kernel
private theorem pChecked_70_5 : checkRowsP 70 5 = true := by decide +kernel
private theorem pChecked_75_4 : checkRowsP 75 4 = true := by decide +kernel

theorem pRows8 (i : Nat) (hi1 : 65 ≤ i) (hi2 : i < 79) : checkRowP i = true :=
  if h0 : i < 70 then checkRowsP_sound 65 5 i pChecked_65_5 (by omega) h0
  else if h1 : i < 75 then checkRowsP_sound 70 5 i pChecked_70_5 (by omega) h1
  else checkRowsP_sound 75 4 i pChecked_75_4 (by omega) (by omega)

end SnarkBounds.DefectRatio
