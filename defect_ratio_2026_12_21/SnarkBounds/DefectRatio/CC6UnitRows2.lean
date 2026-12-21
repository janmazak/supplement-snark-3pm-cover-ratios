module

public import SnarkBounds.DefectRatio.CC6UnitSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem uRow_32 : checkRowU 32 = true := by decide +kernel
private theorem uRow_33 : checkRowU 33 = true := by decide +kernel
private theorem uRow_34 : checkRowU 34 = true := by decide +kernel
private theorem uRow_35 : checkRowU 35 = true := by decide +kernel
private theorem uRow_36 : checkRowU 36 = true := by decide +kernel
private theorem uRow_37 : checkRowU 37 = true := by decide +kernel
private theorem uRow_38 : checkRowU 38 = true := by decide +kernel
private theorem uRow_39 : checkRowU 39 = true := by decide +kernel
private theorem uRow_40 : checkRowU 40 = true := by decide +kernel
private theorem uRow_41 : checkRowU 41 = true := by decide +kernel
private theorem uRow_42 : checkRowU 42 = true := by decide +kernel
private theorem uRow_43 : checkRowU 43 = true := by decide +kernel
private theorem uRow_44 : checkRowU 44 = true := by decide +kernel
private theorem uRow_45 : checkRowU 45 = true := by decide +kernel
private theorem uRow_46 : checkRowU 46 = true := by decide +kernel
private theorem uRow_47 : checkRowU 47 = true := by decide +kernel
private theorem uRow_48 : checkRowU 48 = true := by decide +kernel
private theorem uRow_49 : checkRowU 49 = true := by decide +kernel
private theorem uRow_50 : checkRowU 50 = true := by decide +kernel
private theorem uRow_51 : checkRowU 51 = true := by decide +kernel

theorem uRows2 : ∀ i, 32 ≤ i → i < 52 → checkRowU i = true := by
  intro i hi1 hi2
  rcases (show i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
      i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
      i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact uRow_32
  · exact uRow_33
  · exact uRow_34
  · exact uRow_35
  · exact uRow_36
  · exact uRow_37
  · exact uRow_38
  · exact uRow_39
  · exact uRow_40
  · exact uRow_41
  · exact uRow_42
  · exact uRow_43
  · exact uRow_44
  · exact uRow_45
  · exact uRow_46
  · exact uRow_47
  · exact uRow_48
  · exact uRow_49
  · exact uRow_50
  · exact uRow_51

end SnarkBounds.DefectRatio
