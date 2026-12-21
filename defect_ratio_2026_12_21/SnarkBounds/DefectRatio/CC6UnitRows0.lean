module

public import SnarkBounds.DefectRatio.CC6UnitSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem uRow_0 : checkRowU 0 = true := by decide +kernel
private theorem uRow_1 : checkRowU 1 = true := by decide +kernel
private theorem uRow_2 : checkRowU 2 = true := by decide +kernel
private theorem uRow_3 : checkRowU 3 = true := by decide +kernel
private theorem uRow_4 : checkRowU 4 = true := by decide +kernel
private theorem uRow_5 : checkRowU 5 = true := by decide +kernel
private theorem uRow_6 : checkRowU 6 = true := by decide +kernel
private theorem uRow_7 : checkRowU 7 = true := by decide +kernel
private theorem uRow_8 : checkRowU 8 = true := by decide +kernel
private theorem uRow_9 : checkRowU 9 = true := by decide +kernel
private theorem uRow_10 : checkRowU 10 = true := by decide +kernel
private theorem uRow_11 : checkRowU 11 = true := by decide +kernel
private theorem uRow_12 : checkRowU 12 = true := by decide +kernel
private theorem uRow_13 : checkRowU 13 = true := by decide +kernel
private theorem uRow_14 : checkRowU 14 = true := by decide +kernel

theorem uRows0 : ∀ i, 0 ≤ i → i < 15 → checkRowU i = true := by
  intro i _ hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact uRow_0
  · exact uRow_1
  · exact uRow_2
  · exact uRow_3
  · exact uRow_4
  · exact uRow_5
  · exact uRow_6
  · exact uRow_7
  · exact uRow_8
  · exact uRow_9
  · exact uRow_10
  · exact uRow_11
  · exact uRow_12
  · exact uRow_13
  · exact uRow_14

end SnarkBounds.DefectRatio
