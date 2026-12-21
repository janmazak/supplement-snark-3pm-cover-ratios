module

public import SnarkBounds.CC4UniformGain
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace SnarkBounds

open Finset

/-- Move a bounded weighting in direction g to a face of the cube. Minimize
the distance to the nearer endpoint divided by the speed of that coordinate. -/
theorem cc4_cube_step {V : Type*}
    (E : Finset (Sym2 V)) (h g : Sym2 V → ℝ)
    (hb : ∀ e ∈ E, |h e| ≤ 1)
    (hne : ∃ e ∈ E, g e ≠ 0) :
    ∃ t : ℝ, (∀ e ∈ E, |h e + t * g e| ≤ 1) ∧
      ∃ e ∈ E, g e ≠ 0 ∧ |h e + t * g e| = 1 := by
  classical
  let M := E.filter fun e => g e ≠ 0
  have hM : M.Nonempty := by
    obtain ⟨e, he, hg⟩ := hne
    exact ⟨e, mem_filter.mpr ⟨he, hg⟩⟩
  let r : Sym2 V → ℝ := fun e => (1 - |h e|) / |g e|
  obtain ⟨e, heM, heMin⟩ := exists_min_image M r hM
  have heE := (mem_filter.mp heM).1
  have heG := (mem_filter.mp heM).2
  let y : ℝ := if h e < 0 then -1 else 1
  let t := (y - h e) / g e
  have ht : |t| = r e := by
    rw [show t = (y - h e) / g e by rfl, abs_div]
    have hhe := hb e heE
    have hu := abs_le.mp hhe
    dsimp [r, y]
    split_ifs with hneg
    · rw [abs_of_nonpos (show -1 - h e ≤ 0 by linarith), abs_of_neg hneg]
      ring
    · rw [abs_of_nonneg (show 0 ≤ 1 - h e by linarith), abs_of_nonneg (le_of_not_gt hneg)]
  have hsat : |h e + t * g e| = 1 := by
    dsimp [t]
    rw [div_mul_cancel₀ _ heG, add_sub_cancel]
    dsimp [y]
    split <;> simp
  refine ⟨t, ?_, e, heE, heG, hsat⟩
  intro x hx
  by_cases hxG : g x = 0
  · simpa [hxG] using hb x hx
  have hmin : r e ≤ r x := heMin x (mem_filter.mpr ⟨hx, hxG⟩)
  have hmove : r e * |g x| ≤ 1 - |h x| := (le_div_iff₀ (abs_pos.mpr hxG)).mp hmin
  apply (abs_add_le (h x) (t * g x)).trans
  rw [abs_mul, ht]
  linarith

end SnarkBounds
