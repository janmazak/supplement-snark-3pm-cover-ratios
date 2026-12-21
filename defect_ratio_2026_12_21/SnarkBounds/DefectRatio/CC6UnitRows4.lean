module

public import SnarkBounds.DefectRatio.CC6UnitSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem uRow_76 : checkRowU 76 = true := by decide +kernel
private theorem uRow_77 : checkRowU 77 = true := by decide +kernel
private theorem uRow_78 : checkRowU 78 = true := by decide +kernel
private theorem uRow_79 : checkRowU 79 = true := by decide +kernel
private theorem uRow_80 : checkRowU 80 = true := by decide +kernel
private theorem uRow_81 : checkRowU 81 = true := by decide +kernel
private theorem uRow_82 : checkRowU 82 = true := by decide +kernel
private theorem uRow_83 : checkRowU 83 = true := by decide +kernel
private theorem uRow_84 : checkRowU 84 = true := by decide +kernel
private theorem uRow_85 : checkRowU 85 = true := by decide +kernel
private theorem uRow_86 : checkRowU 86 = true := by decide +kernel
private theorem uRow_87 : checkRowU 87 = true := by decide +kernel
private theorem uRow_88 : checkRowU 88 = true := by decide +kernel
private theorem uRow_89 : checkRowU 89 = true := by decide +kernel
private theorem uRow_90 : checkRowU 90 = true := by decide +kernel
private theorem uRow_91 : checkRowU 91 = true := by decide +kernel
private theorem uRow_92 : checkRowU 92 = true := by decide +kernel
private theorem uRow_93 : checkRowU 93 = true := by decide +kernel
private theorem uRow_94 : checkRowU 94 = true := by decide +kernel
private theorem uRow_95 : checkRowU 95 = true := by decide +kernel
private theorem uRow_96 : checkRowU 96 = true := by decide +kernel
private theorem uRow_97 : checkRowU 97 = true := by decide +kernel
private theorem uRow_98 : checkRowU 98 = true := by decide +kernel
private theorem uRow_99 : checkRowU 99 = true := by decide +kernel
private theorem uRow_100 : checkRowU 100 = true := by decide +kernel
private theorem uRow_101 : checkRowU 101 = true := by decide +kernel
private theorem uRow_102 : checkRowU 102 = true := by decide +kernel
private theorem uRow_103 : checkRowU 103 = true := by decide +kernel
private theorem uRow_104 : checkRowU 104 = true := by decide +kernel
private theorem uRow_105 : checkRowU 105 = true := by decide +kernel
private theorem uRow_106 : checkRowU 106 = true := by decide +kernel
private theorem uRow_107 : checkRowU 107 = true := by decide +kernel

theorem uRows4 : ∀ i, 76 ≤ i → i < 108 → checkRowU i = true := by
  intro i hi1 hi2
  rcases (show i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨
      i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨
      i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨
      i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact uRow_76
  · exact uRow_77
  · exact uRow_78
  · exact uRow_79
  · exact uRow_80
  · exact uRow_81
  · exact uRow_82
  · exact uRow_83
  · exact uRow_84
  · exact uRow_85
  · exact uRow_86
  · exact uRow_87
  · exact uRow_88
  · exact uRow_89
  · exact uRow_90
  · exact uRow_91
  · exact uRow_92
  · exact uRow_93
  · exact uRow_94
  · exact uRow_95
  · exact uRow_96
  · exact uRow_97
  · exact uRow_98
  · exact uRow_99
  · exact uRow_100
  · exact uRow_101
  · exact uRow_102
  · exact uRow_103
  · exact uRow_104
  · exact uRow_105
  · exact uRow_106
  · exact uRow_107

end SnarkBounds.DefectRatio
