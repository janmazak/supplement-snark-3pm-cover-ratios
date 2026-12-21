module

public import SnarkBounds.DefectRatio.CC5PotentialSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pChecked_12 : checkRowP 12 = true := by decide +kernel
private theorem pChecked_13 : checkRowP 13 = true := by decide +kernel
private theorem pChecked_14 : checkRowP 14 = true := by decide +kernel
private theorem pChecked_15 : checkRowP 15 = true := by decide +kernel
private theorem pChecked_16 : checkRowP 16 = true := by decide +kernel
private theorem pChecked_17 : checkRowP 17 = true := by decide +kernel
private theorem pChecked_18 : checkRowP 18 = true := by decide +kernel

theorem pRows2 (i : Nat) (hi1 : 12 ≤ i) (hi2 : i < 19) : checkRowP i = true := by
  have : i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pChecked_12
  · exact pChecked_13
  · exact pChecked_14
  · exact pChecked_15
  · exact pChecked_16
  · exact pChecked_17
  · exact pChecked_18

end SnarkBounds.DefectRatio
