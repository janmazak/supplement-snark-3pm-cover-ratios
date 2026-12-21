module

public import SnarkBounds.CC4UniformGain
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

@[expose] public section

namespace SnarkBounds

open Finset

/-- More edge variables than cut equations leaves a nonzero weighting that
vanishes outside the variable set and has zero sum on every listed cut. -/
theorem cc4_free_direction {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι]
    (A : ι → Finset (Sym2 V)) (U : Finset (Sym2 V))
    (hlt : Fintype.card ι < U.card) :
    ∃ g : Sym2 V → ℝ, (∀ e, e ∉ U → g e = 0) ∧
      (∃ e ∈ U, g e ≠ 0) ∧ ∀ i, ∑ e ∈ A i, g e = 0 := by
  classical
  let L : (↥U → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => ∑ e ∈ A i, if he : e ∈ U then x ⟨e, he⟩ else 0
      map_add' := by
        intro x y
        ext i
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e he
        split_ifs <;> ring
      map_smul' := by
        intro c x
        ext i
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        split_ifs <;> simp }
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hdim := LinearMap.finrank_range_of_inj hinj
    have hdom : Module.finrank ℝ (↥U → ℝ) = U.card := by
      simp
    have hcod : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := by
      simp
    have hrank : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (ι → ℝ) :=
      (LinearMap.range L).finrank_le
    have hle : U.card ≤ Fintype.card ι := by
      calc
        U.card = Module.finrank ℝ (↥U → ℝ) := hdom.symm
        _ = Module.finrank ℝ (LinearMap.range L) := hdim.symm
        _ ≤ Fintype.card ι := hrank.trans_eq hcod
    omega
  obtain ⟨x, hxker, hxne⟩ := (Submodule.ne_bot_iff (LinearMap.ker L)).mp hker
  let g : Sym2 V → ℝ := fun e => if he : e ∈ U then x ⟨e, he⟩ else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro e he
    simp [g, he]
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hxne
    exact ⟨e.val, e.property, by simpa [g] using he⟩
  · intro i
    have hrow := congrFun (LinearMap.mem_ker.mp hxker) i
    simpa [L, g] using hrow

end SnarkBounds
