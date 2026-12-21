module

public import SnarkBounds.DefectRatio.CC5PotentialSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pChecked_97_8 : checkRowsP 97 8 = true := by decide +kernel
private theorem pChecked_105_8 : checkRowsP 105 8 = true := by decide +kernel
private theorem pChecked_113_9 : checkRowsP 113 9 = true := by decide +kernel

theorem pRows10 (i : Nat) (hi1 : 97 ≤ i) (hi2 : i < 122) : checkRowP i = true :=
  if h0 : i < 105 then checkRowsP_sound 97 8 i pChecked_97_8 (by omega) h0
  else if h1 : i < 113 then checkRowsP_sound 105 8 i pChecked_105_8 (by omega) h1
  else checkRowsP_sound 113 9 i pChecked_113_9 (by omega) (by omega)

end SnarkBounds.DefectRatio
