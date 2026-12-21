module

public import SnarkBounds.DefectRatio.CC5PotentialSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pChecked_6 : checkRowP 6 = true := by decide +kernel
private theorem pChecked_7 : checkRowP 7 = true := by decide +kernel
private theorem pChecked_8 : checkRowP 8 = true := by decide +kernel
private theorem pChecked_9 : checkRowP 9 = true := by decide +kernel
private theorem pChecked_10 : checkRowP 10 = true := by decide +kernel
private theorem pChecked_11 : checkRowP 11 = true := by decide +kernel

theorem pRows1 (i : Nat) (hi1 : 6 ≤ i) (hi2 : i < 12) : checkRowP i = true := by
  have : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pChecked_6
  · exact pChecked_7
  · exact pChecked_8
  · exact pChecked_9
  · exact pChecked_10
  · exact pChecked_11

end SnarkBounds.DefectRatio
