module

public import SnarkBounds.CC4SevenQTripleAll
public import SnarkBounds.CC5Popcount
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section


/-!
# Bit words of a predicate on positions

`bitWord p m` is the natural number whose bit `k` (for `k < m`) is `p k`.  The lemmas here
relate it to the counting functions used by the local tables: `testBit`, `popcountFuel`
(the `pc48` of the triple checks), the bound `bitWord p m < 2 ^ m`, and the count `countP`
over a duplicate-free list of positions as the cardinality of a filter over `range m`.
-/

namespace SnarkBounds.CC4SevenChargeWords

open Finset

/-- The word whose bits `0, ..., m-1` are `p k`. -/
def bitWord (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => bitWord p m ||| (if p m then 2 ^ m else 0)

theorem testBit_bitWord (p : Nat → Bool) (m j : Nat) :
    (bitWord p m).testBit j = (decide (j < m) && p j) := by
  induction m with
  | zero => simp [bitWord]
  | succ m ih =>
    unfold bitWord
    rw [Nat.testBit_or, ih]
    rcases Nat.lt_trichotomy j m with h | rfl | h
    · have h1 : j < m + 1 := by omega
      have h2 : j ≠ m := by omega
      by_cases hp : p m
      · simp [hp, h, h1, h2.symm]
      · simp [hp, h, h1]
    · by_cases hp : p j <;> simp [hp]
    · have h1 : ¬ j < m + 1 := by omega
      have h2 : j ≠ m := by omega
      have h3 : ¬ j < m := by omega
      by_cases hp : p m
      · simp [hp, h1, h3, h2.symm]
      · simp [hp, h1, h3]

theorem bitWord_lt (p : Nat → Bool) (m : Nat) : bitWord p m < 2 ^ m := by
  induction m with
  | zero => simp [bitWord]
  | succ m ih =>
    unfold bitWord
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · by_cases hp : p m
      · simp only [hp, ite_true]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      · simp only [hp]
        exact Nat.two_pow_pos _

/-- Population count of a word, as a sum of its first `k` bits. -/
theorem popcountFuel_eq_sum (k u : Nat) :
    SnarkBounds.popcountFuel k u = ∑ j ∈ range k, if u.testBit j then 1 else 0 := by
  induction k generalizing u with
  | zero => simp [SnarkBounds.popcountFuel]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have h0 : (if u.testBit 0 then 1 else 0) = u % 2 := by
      rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [Nat.testBit_zero, h]
    have h1 : SnarkBounds.popcountFuel (k + 1) u = u % 2 + SnarkBounds.popcountFuel k (u / 2) := rfl
    rw [h1, ih (u / 2), add_comm, h0]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.testBit_div_two]

/-- A `countP` over a duplicate-free list of positions below `m` is a filter over `range m`. -/
theorem countP_eq_card_filter (idx : List Nat) (m : Nat) (p : Nat → Bool) (hnd : idx.Nodup)
    (hlt : ∀ k ∈ idx, k < m) :
    idx.countP p = ((range m).filter (fun k => k ∈ idx ∧ p k = true)).card := by
  rw [List.countP_eq_length_filter]
  have hnd' : (idx.filter p).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hnd']
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_filter, mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hlt k h1, h1, h2⟩
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩

end SnarkBounds.CC4SevenChargeWords
