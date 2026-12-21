module

public import SnarkBounds.DefectRatio.CC5PotentialSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pChecked_19 : checkRowP 19 = true := by decide +kernel
private theorem pChecked_20 : checkRowP 20 = true := by decide +kernel
private theorem pChecked_21 : checkRowP 21 = true := by decide +kernel
private theorem pChecked_22 : checkRowP 22 = true := by decide +kernel
private theorem pChecked_23 : checkRowP 23 = true := by decide +kernel
private theorem pChecked_24 : checkRowP 24 = true := by decide +kernel
private theorem pChecked_25 : checkRowP 25 = true := by decide +kernel

theorem pRows3 (i : Nat) (hi1 : 19 ≤ i) (hi2 : i < 26) : checkRowP i = true := by
  have : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pChecked_19
  · exact pChecked_20
  · exact pChecked_21
  · exact pChecked_22
  · exact pChecked_23
  · exact pChecked_24
  · exact pChecked_25

end SnarkBounds.DefectRatio
