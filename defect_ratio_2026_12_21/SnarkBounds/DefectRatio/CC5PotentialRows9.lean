module

public import SnarkBounds.DefectRatio.CC5PotentialSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pChecked_79_6 : checkRowsP 79 6 = true := by decide +kernel
private theorem pChecked_85_6 : checkRowsP 85 6 = true := by decide +kernel
private theorem pChecked_91_6 : checkRowsP 91 6 = true := by decide +kernel

theorem pRows9 (i : Nat) (hi1 : 79 ≤ i) (hi2 : i < 97) : checkRowP i = true :=
  if h0 : i < 85 then checkRowsP_sound 79 6 i pChecked_79_6 (by omega) h0
  else if h1 : i < 91 then checkRowsP_sound 85 6 i pChecked_85_6 (by omega) h1
  else checkRowsP_sound 91 6 i pChecked_91_6 (by omega) (by omega)

end SnarkBounds.DefectRatio
