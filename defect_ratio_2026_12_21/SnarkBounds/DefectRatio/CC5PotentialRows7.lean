module

public import SnarkBounds.DefectRatio.CC5PotentialSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pChecked_53_4 : checkRowsP 53 4 = true := by decide +kernel
private theorem pChecked_57_4 : checkRowsP 57 4 = true := by decide +kernel
private theorem pChecked_61_4 : checkRowsP 61 4 = true := by decide +kernel

theorem pRows7 (i : Nat) (hi1 : 53 ≤ i) (hi2 : i < 65) : checkRowP i = true :=
  if h0 : i < 57 then checkRowsP_sound 53 4 i pChecked_53_4 (by omega) h0
  else if h1 : i < 61 then checkRowsP_sound 57 4 i pChecked_57_4 (by omega) h1
  else checkRowsP_sound 61 4 i pChecked_61_4 (by omega) (by omega)

end SnarkBounds.DefectRatio
