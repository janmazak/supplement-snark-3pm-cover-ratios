module

public import SnarkBounds.DefectRatio.CC5PotentialSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pChecked_26 : checkRowP 26 = true := by decide +kernel
private theorem pChecked_27 : checkRowP 27 = true := by decide +kernel
private theorem pChecked_28 : checkRowP 28 = true := by decide +kernel
private theorem pChecked_29 : checkRowP 29 = true := by decide +kernel
private theorem pChecked_30 : checkRowP 30 = true := by decide +kernel
private theorem pChecked_31 : checkRowP 31 = true := by decide +kernel
private theorem pChecked_32 : checkRowP 32 = true := by decide +kernel
private theorem pChecked_33 : checkRowP 33 = true := by decide +kernel

theorem pRows4 (i : Nat) (hi1 : 26 ≤ i) (hi2 : i < 34) : checkRowP i = true := by
  have : i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pChecked_26
  · exact pChecked_27
  · exact pChecked_28
  · exact pChecked_29
  · exact pChecked_30
  · exact pChecked_31
  · exact pChecked_32
  · exact pChecked_33

end SnarkBounds.DefectRatio
