module

public import SnarkBounds.DefectRatio.CC6UnitSearch

@[expose] public section

namespace SnarkBounds.DefectRatio

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem uRows5_a : (List.range' 108 15).all checkRowU = true := by decide +kernel
private theorem uRows5_b : (List.range' 123 15).all checkRowU = true := by decide +kernel
private theorem uRows5_c : (List.range' 138 15).all checkRowU = true := by decide +kernel
private theorem uRows5_d : (List.range' 153 12).all checkRowU = true := by decide +kernel

theorem uRows5 : ∀ i, 108 ≤ i → i < 165 → checkRowU i = true := by
  intro i hi1 hi2
  by_cases ha : i < 123
  · exact List.all_eq_true.mp uRows5_a i (List.mem_range'.mpr ⟨i - 108, by omega, by omega⟩)
  · by_cases hb : i < 138
    · exact List.all_eq_true.mp uRows5_b i (List.mem_range'.mpr ⟨i - 123, by omega, by omega⟩)
    · by_cases hc : i < 153
      · exact List.all_eq_true.mp uRows5_c i (List.mem_range'.mpr ⟨i - 138, by omega, by omega⟩)
      · exact List.all_eq_true.mp uRows5_d i (List.mem_range'.mpr ⟨i - 153, by omega, by omega⟩)

end SnarkBounds.DefectRatio
