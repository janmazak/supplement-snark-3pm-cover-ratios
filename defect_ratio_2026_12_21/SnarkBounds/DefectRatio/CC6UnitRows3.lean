module

public import SnarkBounds.DefectRatio.CC6UnitSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem uRow_52 : checkRowU 52 = true := by decide +kernel
private theorem uRow_53 : checkRowU 53 = true := by decide +kernel
private theorem uRow_54 : checkRowU 54 = true := by decide +kernel
private theorem uRow_55 : checkRowU 55 = true := by decide +kernel
private theorem uRow_56 : checkRowU 56 = true := by decide +kernel
private theorem uRow_57 : checkRowU 57 = true := by decide +kernel
private theorem uRow_58 : checkRowU 58 = true := by decide +kernel
private theorem uRow_59 : checkRowU 59 = true := by decide +kernel
private theorem uRow_60 : checkRowU 60 = true := by decide +kernel
private theorem uRow_61 : checkRowU 61 = true := by decide +kernel
private theorem uRow_62 : checkRowU 62 = true := by decide +kernel
private theorem uRow_63 : checkRowU 63 = true := by decide +kernel
private theorem uRow_64 : checkRowU 64 = true := by decide +kernel
private theorem uRow_65 : checkRowU 65 = true := by decide +kernel
private theorem uRow_66 : checkRowU 66 = true := by decide +kernel
private theorem uRow_67 : checkRowU 67 = true := by decide +kernel
private theorem uRow_68 : checkRowU 68 = true := by decide +kernel
private theorem uRow_69 : checkRowU 69 = true := by decide +kernel
private theorem uRow_70 : checkRowU 70 = true := by decide +kernel
private theorem uRow_71 : checkRowU 71 = true := by decide +kernel
private theorem uRow_72 : checkRowU 72 = true := by decide +kernel
private theorem uRow_73 : checkRowU 73 = true := by decide +kernel
private theorem uRow_74 : checkRowU 74 = true := by decide +kernel
private theorem uRow_75 : checkRowU 75 = true := by decide +kernel

theorem uRows3 : ∀ i, 52 ≤ i → i < 76 → checkRowU i = true := by
  intro i hi1 hi2
  rcases (show i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨
      i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨
      i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact uRow_52
  · exact uRow_53
  · exact uRow_54
  · exact uRow_55
  · exact uRow_56
  · exact uRow_57
  · exact uRow_58
  · exact uRow_59
  · exact uRow_60
  · exact uRow_61
  · exact uRow_62
  · exact uRow_63
  · exact uRow_64
  · exact uRow_65
  · exact uRow_66
  · exact uRow_67
  · exact uRow_68
  · exact uRow_69
  · exact uRow_70
  · exact uRow_71
  · exact uRow_72
  · exact uRow_73
  · exact uRow_74
  · exact uRow_75

end SnarkBounds.DefectRatio
