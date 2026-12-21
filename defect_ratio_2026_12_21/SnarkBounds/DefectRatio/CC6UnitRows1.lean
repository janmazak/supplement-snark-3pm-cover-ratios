module

public import SnarkBounds.DefectRatio.CC6UnitSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem uRow_15 : checkRowU 15 = true := by decide +kernel
private theorem uRow_16 : checkRowU 16 = true := by decide +kernel
private theorem uRow_17 : checkRowU 17 = true := by decide +kernel
private theorem uRow_18 : checkRowU 18 = true := by decide +kernel
private theorem uRow_19 : checkRowU 19 = true := by decide +kernel
private theorem uRow_20 : checkRowU 20 = true := by decide +kernel
private theorem uRow_21 : checkRowU 21 = true := by decide +kernel
private theorem uRow_22 : checkRowU 22 = true := by decide +kernel
private theorem uRow_23 : checkRowU 23 = true := by decide +kernel
private theorem uRow_24 : checkRowU 24 = true := by decide +kernel
private theorem uRow_25 : checkRowU 25 = true := by decide +kernel
private theorem uRow_26 : checkRowU 26 = true := by decide +kernel
private theorem uRow_27 : checkRowU 27 = true := by decide +kernel
private theorem uRow_28 : checkRowU 28 = true := by decide +kernel
private theorem uRow_29 : checkRowU 29 = true := by decide +kernel
private theorem uRow_30 : checkRowU 30 = true := by decide +kernel
private theorem uRow_31 : checkRowU 31 = true := by decide +kernel

theorem uRows1 : ∀ i, 15 ≤ i → i < 32 → checkRowU i = true := by
  intro i hi1 hi2
  rcases (show i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨
      i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact uRow_15
  · exact uRow_16
  · exact uRow_17
  · exact uRow_18
  · exact uRow_19
  · exact uRow_20
  · exact uRow_21
  · exact uRow_22
  · exact uRow_23
  · exact uRow_24
  · exact uRow_25
  · exact uRow_26
  · exact uRow_27
  · exact uRow_28
  · exact uRow_29
  · exact uRow_30
  · exact uRow_31

end SnarkBounds.DefectRatio
