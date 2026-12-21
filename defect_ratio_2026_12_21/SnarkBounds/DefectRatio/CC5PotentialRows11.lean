module

public import SnarkBounds.DefectRatio.CC5PotentialSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pChecked_122_14 : checkRowsP 122 14 = true := by decide +kernel
private theorem pChecked_136_14 : checkRowsP 136 14 = true := by decide +kernel
private theorem pChecked_150_20 : checkRowsP 150 20 = true := by decide +kernel
private theorem pChecked_170_22 : checkRowsP 170 22 = true := by decide +kernel

theorem pRows11 (i : Nat) (hi1 : 122 ≤ i) (hi2 : i < 192) : checkRowP i = true :=
  if h0 : i < 136 then checkRowsP_sound 122 14 i pChecked_122_14 (by omega) h0
  else if h1 : i < 150 then checkRowsP_sound 136 14 i pChecked_136_14 (by omega) h1
  else if h2 : i < 170 then checkRowsP_sound 150 20 i pChecked_150_20 (by omega) h2
  else checkRowsP_sound 170 22 i pChecked_170_22 (by omega) (by omega)

end SnarkBounds.DefectRatio
