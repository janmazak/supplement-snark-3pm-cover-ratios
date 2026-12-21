module

public import SnarkBounds.CC4SevenBitSearch

@[expose] public section


/-!
# Bit masks of vertex sets

`pow2Sum g n` is the mask on `n` bits whose bit `i` (for `i < n`) is `g i`.  It reads a
vertex set of `Q` (vertices `0, ..., 31`) as a bit word for the shore search.
-/

namespace SnarkBounds.CC4SevenMask

/-- The mask on `n` bits with bit `i` equal to `g i`, for `i < n`. -/
def pow2Sum (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => pow2Sum g n + (if g n then 2 ^ n else 0)

theorem pow2Sum_lt (g : Nat → Bool) (n : Nat) : pow2Sum g n < 2 ^ n := by
  induction n with
  | zero => simp [pow2Sum]
  | succ n ih =>
    have h2 : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    cases hg : g n
    · simp only [pow2Sum, hg, Bool.false_eq_true, ite_false, Nat.add_zero]
      omega
    · simp only [pow2Sum, hg, ite_true]
      omega

theorem pow2Sum_testBit (g : Nat → Bool) (n i : Nat) :
    (pow2Sum g n).testBit i = (decide (i < n) && g i) := by
  induction n with
  | zero => simp [pow2Sum]
  | succ n ih =>
    have hS := pow2Sum_lt g n
    cases hg : g n
    · simp only [pow2Sum, hg, Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [ih]
      by_cases hi : i = n
      · subst hi; simp [hg]
      · by_cases hin : i < n
        · simp [hin, show i < n + 1 by omega]
        · simp [hin, show ¬ i < n + 1 by omega]
    · simp only [pow2Sum, hg, ite_true]
      rw [Nat.add_comm]
      by_cases hi : i = n
      · subst hi
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hS]
        simp [hg]
      · by_cases hin : i < n
        · rw [Nat.testBit_two_pow_add_gt hin, ih]
          simp [hin, show i < n + 1 by omega]
        · have hlt : 2 ^ n + pow2Sum g n < 2 ^ i := by
            have h1 : (2 : Nat) ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
            omega
          rw [Nat.testBit_lt_two_pow hlt]
          simp [show ¬ i < n + 1 by omega]

end SnarkBounds.CC4SevenMask
