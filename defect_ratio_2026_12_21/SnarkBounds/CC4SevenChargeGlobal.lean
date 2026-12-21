module

public import SnarkBounds.CC4SevenChargeBlock
public import SnarkBounds.CC4SevenEighths
public import SnarkBounds.IntervalDilution

@[expose] public section


/-!
# Global uncovered lower bound for the cc4 words

This module discharges the open obligation `CC4SevenOpenUncoveredLower` of
`CC4SevenEighths` (paper `thm:cc4-transfer`, `d_3(G(W)) >= 6a`).

The block bounds of `CC4SevenChargeBlock` (`block_bound`) give, for every position `i` of a
word `W`, the potential inequality
`delta_i <= cost_i + h(w i) - h(w (i+1))` with `delta_i = 6` for `Q` and `0` for `N`,
`cost_i` the number of uncovered charged edges of position `i`, `w i` the left boundary
state and `h = -hList`.  Summing around the circle (`defect_potential_certificate_bound`) and
using the charging partition (`uncovered_eq_sum`) gives `6 a <= uncovered3Card`.
-/

namespace SnarkBounds.CC4SevenCharge

open SimpleGraph Finset

theorem qCount_sum {n : Nat} (W : Fin n → CC4SevenLetter) :
    (∑ i : Fin n, ((if W i = .Q then 6 else 0 : Nat) : Int)) =
      ((6 * cc4SevenQCount W : Nat) : Int) := by
  have h1 : ∀ i : Fin n, ((if W i = .Q then 6 else 0 : Nat) : Int) =
      6 * (if W i = .Q then 1 else 0 : Int) := fun i => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum, Finset.sum_boole]
  unfold cc4SevenQCount
  push_cast
  ring

/-- The global uncovered lower bound `d_3(G(W)) >= 6a` for every circular word of length at
least two. -/
theorem cc4Seven_uncoveredLower_proved : CC4SevenOpenUncoveredLower := by
  intro n _ hn2 W M1 M2 M3
  unfold uncovered3Card uncovered3Edges
  rw [uncovered_eq_sum hn2 W (M1.val ∪ M2.val ∪ M3.val)]
  have key := SnarkBounds.defect_potential_certificate_bound
    (fun s : Nat => -((CC4SevenQTriple.hList.getD s 0 : Nat) : Int)) n
    (fun i => ((fourPoleChargedEdges cc4SevenPole W i \ (M1.val ∪ M2.val ∪ M3.val)).card : Int))
    (fun i => ((if W i = .Q then 6 else 0 : Nat) : Int))
    (fun j => leftSt W M1.val M2.val M3.val j) 1 (by norm_num)
    (fun i => by
      have hb := block_bound hn2 W i M1 M2 M3
      rw [← leftSt_finNext W M1.val M2.val M3.val i] at hb
      have hgoal : ((if W i = .Q then 6 else 0 : Nat) : Int) ≤
          1 * ((fourPoleChargedEdges cc4SevenPole W i \ (M1.val ∪ M2.val ∪ M3.val)).card : Int) +
            (-((CC4SevenQTriple.hList.getD (leftSt W M1.val M2.val M3.val i) 0 : Nat) : Int)) -
            (-((CC4SevenQTriple.hList.getD (leftSt W M1.val M2.val M3.val (finNext n i)) 0 : Nat) : Int)) := by
        linarith
      exact hgoal)
  rw [qCount_sum W, one_mul] at key
  push_cast at key
  exact_mod_cast key

end SnarkBounds.CC4SevenCharge
