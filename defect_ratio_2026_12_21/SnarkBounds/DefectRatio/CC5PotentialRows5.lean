module

public import SnarkBounds.DefectRatio.CC5PotentialSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pChecked_34_2 : checkRowsP 34 2 = true := by decide +kernel
private theorem pChecked_36_2 : checkRowsP 36 2 = true := by decide +kernel
private theorem pChecked_38_2 : checkRowsP 38 2 = true := by decide +kernel
private theorem pChecked_40_3 : checkRowsP 40 3 = true := by decide +kernel

theorem pRows5 (i : Nat) (hi1 : 34 ≤ i) (hi2 : i < 43) : checkRowP i = true :=
  if h0 : i < 36 then checkRowsP_sound 34 2 i pChecked_34_2 (by omega) h0
  else if h1 : i < 38 then checkRowsP_sound 36 2 i pChecked_36_2 (by omega) h1
  else if h2 : i < 40 then checkRowsP_sound 38 2 i pChecked_38_2 (by omega) h2
  else checkRowsP_sound 40 3 i pChecked_40_3 (by omega) (by omega)

end SnarkBounds.DefectRatio
