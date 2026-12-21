module

public import SnarkBounds.DefectRatio.CC5PotentialSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pChecked_0 : checkRowP 0 = true := by decide +kernel
private theorem pChecked_1 : checkRowP 1 = true := by decide +kernel
private theorem pChecked_2 : checkRowP 2 = true := by decide +kernel
private theorem pChecked_3 : checkRowP 3 = true := by decide +kernel
private theorem pChecked_4 : checkRowP 4 = true := by decide +kernel
private theorem pChecked_5 : checkRowP 5 = true := by decide +kernel

theorem pRows0 (i : Nat) (_ : 0 ≤ i) (hi2 : i < 6) : checkRowP i = true := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pChecked_0
  · exact pChecked_1
  · exact pChecked_2
  · exact pChecked_3
  · exact pChecked_4
  · exact pChecked_5

end SnarkBounds.DefectRatio
