module

public import SnarkBounds.CC5Popcount
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Bit-mask helpers for DefectRatio finite certificates

Provides `natMask` and `popcountFuel_eq_sum`, reusing `SnarkBounds.popcountFuel`
from `SnarkBounds.CC5Popcount`.
-/

namespace SnarkBounds.DefectRatio

open Finset

/-- The natural number whose bit `k` (for `k < m`) is `p k`. -/
def natMask (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => natMask p m ||| (if p m then 2 ^ m else 0)

theorem testBit_natMask (p : Nat → Bool) (m j : Nat) :
    (natMask p m).testBit j = (decide (j < m) && p j) := by
  induction m with
  | zero => simp [natMask]
  | succ m ih =>
    unfold natMask
    rw [Nat.testBit_or, ih]
    rcases Nat.lt_trichotomy j m with h | rfl | h
    · have h1 : j < m + 1 := by omega
      have h2 : j ≠ m := by omega
      by_cases hp : p m <;> simp [hp, h, h1, h2.symm]
    · by_cases hp : p j <;> simp [hp]
    · have h1 : ¬ j < m + 1 := by omega
      have h2 : j ≠ m := by omega
      have h3 : ¬ j < m := by omega
      by_cases hp : p m <;> simp [hp, h1, h3, h2.symm]

theorem natMask_lt (p : Nat → Bool) (m : Nat) : natMask p m < 2 ^ m := by
  induction m with
  | zero => simp [natMask]
  | succ m ih =>
    unfold natMask
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · by_cases hp : p m
      · simp only [hp, ite_true]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      · simp only [hp]
        exact Nat.two_pow_pos _

/-- Population count of a word over `[0, k)` expressed as a Finset sum of bits. -/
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

/-- Extracting a single bit with `(x >>> i) &&& 1` equals `if x.testBit i then 1 else 0`. -/
theorem shiftRight_and_one_eq (x i : Nat) :
    (x >>> i) &&& 1 = if x.testBit i then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases j with
  | zero =>
    rw [Nat.testBit_and]
    have h1 : (1 : Nat).testBit 0 = true := rfl
    rw [Nat.testBit_shiftRight, Nat.add_zero, h1]
    cases hx : x.testBit i <;> rfl
  | succ k =>
    rw [Nat.testBit_and]
    have h1 : (1 : Nat).testBit (k + 1) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, Bool.and_false]
    cases hx : x.testBit i
    · simp [Nat.zero_testBit]
    · simpa only [↓reduceIte] using h1.symm

/-- Popcount of a byte via bit-parallel SWAR addition. -/
def pc8 (x : Nat) : Nat :=
  let a := (x &&& 0x55) + ((x >>> 1) &&& 0x55)
  let b := (a &&& 0x33) + ((a >>> 2) &&& 0x33)
  (b &&& 0x0f) + ((b >>> 4) &&& 0x0f)

theorem pc8_spec : ∀ x < 256, pc8 x = SnarkBounds.popcountFuel 8 x := by
  decide +kernel

theorem pc8_and (v : Nat) : pc8 (v &&& 255) = SnarkBounds.popcountFuel 8 v := by
  have hlt : v &&& 255 < 256 := Nat.lt_succ_of_le Nat.and_le_right
  rw [pc8_spec _ hlt]
  have e : v &&& 255 = v &&& (2 ^ 8 - 1) := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod, ← SnarkBounds.popcountFuel_eight_mod]

private theorem pc_split8 (k u : Nat) :
    SnarkBounds.popcountFuel (8 + k) u =
      SnarkBounds.popcountFuel 8 u + SnarkBounds.popcountFuel k (u >>> 8) := by
  rw [SnarkBounds.popcountFuel_add, Nat.shiftRight_eq_div_pow]

/-- Popcount of a `48`-bit word via six `8`-bit `pc8` evaluations. -/
def pc48B (u : Nat) : Nat :=
  pc8 (u &&& 255) + pc8 ((u >>> 8) &&& 255) + pc8 ((u >>> 16) &&& 255) +
    pc8 ((u >>> 24) &&& 255) + pc8 ((u >>> 32) &&& 255) + pc8 ((u >>> 40) &&& 255)

theorem pc48B_spec (u : Nat) : pc48B u = SnarkBounds.popcountFuel 48 u := by
  have hA := pc_split8
  have s2 : (u >>> 8) >>> 8 = u >>> 16 := (Nat.shiftRight_add u 8 8).symm
  have s3 : (u >>> 16) >>> 8 = u >>> 24 := (Nat.shiftRight_add u 16 8).symm
  have s4 : (u >>> 24) >>> 8 = u >>> 32 := (Nat.shiftRight_add u 24 8).symm
  have s5 : (u >>> 32) >>> 8 = u >>> 40 := (Nat.shiftRight_add u 32 8).symm
  have e1 : popcountFuel 48 u = popcountFuel 8 u + popcountFuel 40 (u >>> 8) := hA 40 u
  have e2 : popcountFuel 40 (u >>> 8) = popcountFuel 8 (u >>> 8) + popcountFuel 32 (u >>> 16) := by
    have h := hA 32 (u >>> 8); rw [s2] at h; exact h
  have e3 : popcountFuel 32 (u >>> 16) = popcountFuel 8 (u >>> 16) + popcountFuel 24 (u >>> 24) := by
    have h := hA 24 (u >>> 16); rw [s3] at h; exact h
  have e4 : popcountFuel 24 (u >>> 24) = popcountFuel 8 (u >>> 24) + popcountFuel 16 (u >>> 32) := by
    have h := hA 16 (u >>> 24); rw [s4] at h; exact h
  have e5 : popcountFuel 16 (u >>> 32) = popcountFuel 8 (u >>> 32) + popcountFuel 8 (u >>> 40) := by
    have h := hA 8 (u >>> 32); rw [s5] at h; exact h
  unfold pc48B
  rw [pc8_and, pc8_and, pc8_and, pc8_and, pc8_and, pc8_and, e1, e2, e3, e4, e5]
  omega

/-- Combined `popcount(bits < 38) + popcount(bits < 48)` for a `43`-bit mask. -/
def cov2Of (u : Nat) : Nat :=
  2 * (pc8 (u &&& 255) + pc8 ((u >>> 8) &&& 255) + pc8 ((u >>> 16) &&& 255) +
    pc8 ((u >>> 24) &&& 255)) +
    pc8 ((u >>> 32) &&& 63) + pc8 ((u >>> 32) &&& 255) + pc8 ((u >>> 40) &&& 255)

private theorem mask38_byte_lo (u k : Nat) (hk : k ≤ 24) :
    (((u &&& (2 ^ 38 - 1)) >>> k) &&& 255) = ((u >>> k) &&& 255) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hj : (255 : Nat).testBit j
  · have hj8 : j < 8 := by
      by_contra hge
      have hff : (255 : Nat).testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hff] at hj
    have hlt : k + j < 38 := by omega
    simp [hj, hlt]
  · simp [hj]

private theorem mask38_byte32 (u : Nat) :
    (((u &&& (2 ^ 38 - 1)) >>> 32) &&& 255) = ((u >>> 32) &&& 63) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hj6 : j < 6
  · have h63 : (63 : Nat).testBit j = true := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h255 : (255 : Nat).testBit j = true := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h38 : 32 + j < 38 := by omega
    simp [h63, h255, h38]
  · have h63 : (63 : Nat).testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 63 < 2 ^ 6)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h38 : ¬ (32 + j < 38) := by omega
    simp [h63, h38]

private theorem mask38_byte40 (u : Nat) :
    (((u &&& (2 ^ 38 - 1)) >>> 40) &&& 255) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
  have h38 : ¬ (40 + j < 38) := by omega
  simp [h38]

theorem cov2Of_eq (u : Nat) :
    cov2Of u = pc48B (u &&& (2 ^ 38 - 1)) + pc48B u := by
  unfold cov2Of pc48B
  have hb0 : (u &&& (2 ^ 38 - 1)) &&& 255 = u &&& 255 := by
    simpa using mask38_byte_lo u 0 (by omega)
  rw [hb0, mask38_byte_lo u 8 (by omega), mask38_byte_lo u 16 (by omega),
    mask38_byte_lo u 24 (by omega), mask38_byte32 u, mask38_byte40 u]
  have h0 : pc8 0 = 0 := by decide
  rw [h0]
  omega

theorem cov2Of_or_le (x y : Nat) :
    cov2Of (x ||| y) ≤ cov2Of x + cov2Of y := by
  rw [cov2Of_eq, cov2Of_eq, cov2Of_eq]
  simp only [pc48B_spec, popcountFuel_eq_sum]
  have hsub (a b : Nat) :
      (∑ j ∈ range 48, if (a ||| b).testBit j then 1 else 0) ≤
        (∑ j ∈ range 48, if a.testBit j then 1 else 0) +
          (∑ j ∈ range 48, if b.testBit j then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [Nat.testBit_or]
    cases a.testBit j <;> cases b.testBit j <;> simp
  have hand : ((x ||| y) &&& (2 ^ 38 - 1)) = (x &&& (2 ^ 38 - 1)) ||| (y &&& (2 ^ 38 - 1)) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases x.testBit j <;> cases y.testBit j <;> cases (2 ^ 38 - 1 : Nat).testBit j <;> rfl
  have h1 := hsub (x &&& (2 ^ 38 - 1)) (y &&& (2 ^ 38 - 1))
  rw [← hand] at h1
  have h2 := hsub x y
  omega

end SnarkBounds.DefectRatio
