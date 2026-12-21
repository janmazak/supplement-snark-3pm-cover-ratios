module

public import SnarkBounds.CC5MatchingBV

@[expose] public section


/-!
# Bit-atom characterisations of the CC5 one-hot constraints

Generic `Nat.testBit` lemmas used to replace the per-mask `bv_decide` steps of
`c5c_bv_uint_valid_eq`.  A constraint `bvOneHot (b &&& M)` with `M` the sum of
two or three single-bit masks is the exactly-one-of-the-atoms formula in the
atoms `(b &&& (1 <<< p)) != 0`; a zero test on a two-bit mask is the
both-atoms-false formula.
-/

namespace SnarkBounds.CC5BitAtoms

open SnarkBounds

theorem onehotN_pow_two (j : Nat) : onehotN (2 ^ j) = true := by
  have h0 : 2 ^ j &&& (2 ^ j - 1) = 0 := Nat.eq_of_testBit_eq (fun i => by
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases h : j = i
    · subst h; simp
    · simp [h])
  unfold onehotN
  simp [h0]

theorem onehotN_of_only_bit (n j : Nat) (h : ∀ i, n.testBit i = decide (j = i)) :
    onehotN n = true := by
  have hn : n = 2 ^ j := Nat.eq_of_testBit_eq (fun i => by rw [h i, Nat.testBit_two_pow])
  subst hn
  exact onehotN_pow_two j

theorem onehotN_of_two_bits (n c a : Nat) (hc : n.testBit c = true)
    (hhi : ∀ i, c < i → n.testBit i = false) (hac : a < c) (ha : n.testBit a = true) :
    onehotN n = false := by
  have hge : 2 ^ c ≤ n := by
    by_contra hcon
    have h1 : n.testBit c = false := Nat.testBit_lt_two_pow (by omega)
    rw [hc] at h1
    exact Bool.noConfusion h1
  have hlt : n < 2 ^ (c + 1) := Nat.lt_pow_two_of_testBit (n := c + 1) n
    (fun i hi => hhi i (by omega))
  have hpow : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ, Nat.mul_comm]
  obtain ⟨r, hr⟩ : ∃ r, n = 2 ^ c + r := ⟨n - 2 ^ c, by omega⟩
  have hrlt : r < 2 ^ c := by omega
  have hra : r.testBit a = true := by
    rw [hr, Nat.testBit_two_pow_add_gt hac] at ha
    exact ha
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at hra
    · exact h
  have hn1 : n - 1 = 2 ^ c + (r - 1) := by omega
  have hbit : (n &&& (n - 1)).testBit c = true := by
    rw [Nat.testBit_and, hc, hn1, Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow (x := r - 1) (i := c) (by omega)]
    rfl
  have hne : n &&& (n - 1) ≠ 0 := by
    intro h
    rw [h, Nat.zero_testBit] at hbit
    exact Bool.noConfusion hbit
  unfold onehotN
  have hz : (n &&& (n - 1) == 0) = false := beq_eq_false_iff_ne.mpr hne
  simp [hz]

theorem onehotN_zero : onehotN 0 = false := by
  simp [onehotN]

theorem onehotN_three_bits (B p q r : Nat) (hpq : p < q) (hqr : q < r) :
    onehotN (B &&& (2 ^ p ||| 2 ^ q ||| 2 ^ r)) =
      ((B.testBit p && !B.testBit q && !B.testBit r) ||
        (!B.testBit p && B.testBit q && !B.testBit r) ||
        (!B.testBit p && !B.testBit q && B.testBit r)) := by
  have hbit : ∀ i, (B &&& (2 ^ p ||| 2 ^ q ||| 2 ^ r)).testBit i =
      (B.testBit i && (decide (p = i) || decide (q = i) || decide (r = i))) := by
    intro i
    simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  have hhigh : ∀ i, r < i → (B &&& (2 ^ p ||| 2 ^ q ||| 2 ^ r)).testBit i = false := by
    intro i hi
    rw [hbit i]
    have h1 : p ≠ i := by omega
    have h2 : q ≠ i := by omega
    have h3 : r ≠ i := by omega
    simp [h1, h2, h3]
  generalize hn : B &&& (2 ^ p ||| 2 ^ q ||| 2 ^ r) = n at hbit hhigh ⊢
  have hpq' : p ≠ q := by omega
  have hqp' : q ≠ p := by omega
  have hqr' : q ≠ r := by omega
  have hrq' : r ≠ q := by omega
  have hpr' : p ≠ r := by omega
  have hrp' : r ≠ p := by omega
  cases hp : B.testBit p <;> cases hq : B.testBit q <;> cases hr : B.testBit r
  · -- FFF
    have h0 : n = 0 := Nat.eq_of_testBit_eq (fun i => by
      rw [hbit i, Nat.zero_testBit]
      by_cases h1 : p = i
      · subst h1; simp [hp]
      · by_cases h2 : q = i
        · subst h2; simp [hq]
        · by_cases h3 : r = i
          · subst h3; simp [hr]
          · simp [h1, h2, h3])
    subst h0
    simp [onehotN_zero]
  · -- FFT
    exact onehotN_of_only_bit n r (fun i => by
      rw [hbit i]
      by_cases h1 : p = i
      · subst h1; simp [hp, hrp', hqp']
      · by_cases h2 : q = i
        · subst h2; simp [hq, hrq']
        · by_cases h3 : r = i
          · subst h3; simp [hr]
          · simp [h1, h2, h3])
  · -- FTF
    exact onehotN_of_only_bit n q (fun i => by
      rw [hbit i]
      by_cases h1 : p = i
      · subst h1; simp [hp, hqp', hrp']
      · by_cases h2 : q = i
        · subst h2; simp [hq]
        · by_cases h3 : r = i
          · subst h3; simp [hr, hqr']
          · simp [h1, h2, h3])
  · -- FTT
    exact onehotN_of_two_bits n r q (by rw [hbit r]; simp [hr, hqr', hpr'])
      hhigh hqr (by rw [hbit q]; simp [hq, hpq'])
  · -- TFF
    exact onehotN_of_only_bit n p (fun i => by
      rw [hbit i]
      by_cases h1 : p = i
      · subst h1; simp [hp]
      · by_cases h2 : q = i
        · subst h2; simp [hq, hpq']
        · by_cases h3 : r = i
          · subst h3; simp [hr, hpr']
          · simp [h1, h2, h3])
  · -- TFT
    exact onehotN_of_two_bits n r p (by rw [hbit r]; simp [hr, hpr', hqr'])
      hhigh (Nat.lt_trans hpq hqr) (by rw [hbit p]; simp [hp, hqp'])
  · -- TTF
    exact onehotN_of_two_bits n q p (by rw [hbit q]; simp [hq, hpq'])
      (fun i hi => by
        rw [hbit i]
        by_cases h1 : r = i
        · subst h1; simp [hr]
        · simp [h1, show p ≠ i by omega, show q ≠ i by omega])
      hpq (by rw [hbit p]; simp [hp, hqp', hrp'])
  · -- TTT
    exact onehotN_of_two_bits n r p (by rw [hbit r]; simp [hr, hpr', hqr'])
      hhigh (Nat.lt_trans hpq hqr) (by rw [hbit p]; simp [hp, hqp'])


theorem onehotN_two_bits_pair (B p q : Nat) (hpq : p < q) :
    onehotN (B &&& (2 ^ p ||| 2 ^ q)) =
      ((B.testBit p && !B.testBit q) || (!B.testBit p && B.testBit q)) := by
  have hbit : ∀ i, (B &&& (2 ^ p ||| 2 ^ q)).testBit i =
      (B.testBit i && (decide (p = i) || decide (q = i))) := by
    intro i
    simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  have hpq' : p ≠ q := by omega
  have hqp' : q ≠ p := by omega
  generalize hn : B &&& (2 ^ p ||| 2 ^ q) = n at hbit ⊢
  cases hp : B.testBit p <;> cases hq : B.testBit q
  · have h0 : n = 0 := Nat.eq_of_testBit_eq (fun i => by
      rw [hbit i, Nat.zero_testBit]
      by_cases h1 : p = i
      · subst h1; simp [hp]
      · by_cases h2 : q = i
        · subst h2; simp [hq]
        · simp [h1, h2])
    subst h0
    simp [onehotN_zero]
  · exact onehotN_of_only_bit n q (fun i => by
      rw [hbit i]
      by_cases h1 : p = i
      · subst h1; simp [hp, hqp']
      · by_cases h2 : q = i
        · subst h2; simp [hq]
        · simp [h1, h2])
  · exact onehotN_of_only_bit n p (fun i => by
      rw [hbit i]
      by_cases h1 : p = i
      · subst h1; simp [hp]
      · by_cases h2 : q = i
        · subst h2; simp [hq, hpq']
        · simp [h1, h2])
  · exact onehotN_of_two_bits n q p (by rw [hbit q]; simp [hq])
      (fun i hi => by
        rw [hbit i]
        simp [show p ≠ i by omega, show q ≠ i by omega])
      hpq (by rw [hbit p]; simp [hp])

theorem and_pair_beq_zero (B p q : Nat) (hpq : p < q) :
    ((B &&& (2 ^ p ||| 2 ^ q)) == 0) = (!B.testBit p && !B.testBit q) := by
  have hbit : ∀ i, (B &&& (2 ^ p ||| 2 ^ q)).testBit i =
      (B.testBit i && (decide (p = i) || decide (q = i))) := by
    intro i
    simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  have hpq' : p ≠ q := by omega
  have hqp' : q ≠ p := by omega
  cases hp : B.testBit p <;> cases hq : B.testBit q
  · have h0 : (B &&& (2 ^ p ||| 2 ^ q)) = 0 := Nat.eq_of_testBit_eq (fun i => by
      rw [hbit i, Nat.zero_testBit]
      by_cases h1 : p = i
      · subst h1; simp [hp]
      · by_cases h2 : q = i
        · subst h2; simp [hq]
        · simp [h1, h2])
    simp [h0]
  · have h0 : (B &&& (2 ^ p ||| 2 ^ q)) ≠ 0 := fun h => by
      have := hbit q
      rw [h, Nat.zero_testBit, hq] at this
      simp at this
    simp [h0]
  · have h0 : (B &&& (2 ^ p ||| 2 ^ q)) ≠ 0 := fun h => by
      have := hbit p
      rw [h, Nat.zero_testBit, hp] at this
      simp at this
    simp [h0]
  · have h0 : (B &&& (2 ^ p ||| 2 ^ q)) ≠ 0 := fun h => by
      have := hbit p
      rw [h, Nat.zero_testBit, hp] at this
      simp at this
    simp [h0]

theorem shl_one_toNat (p : Nat) (hp : p < 35) : ((1 : BitVec 35) <<< p).toNat = 2 ^ p := by
  have h1 : (1 : BitVec 35).toNat = 1 := rfl
  rw [BitVec.toNat_shiftLeft, h1, Nat.one_shiftLeft,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hp)]

theorem atom_bit (b : BitVec 35) (p : Nat) (hp : p < 35) :
    ((b &&& ((1 : BitVec 35) <<< p)) != 0) = b.toNat.testBit p := by
  have h0 : (0 : BitVec 35).toNat = 0 := rfl
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_and,
    shl_one_toNat p hp, h0]
  simp [and_pow_eq_zero_iff]

theorem bvOneHot_three (b M : BitVec 35) (p q r : Nat) (hpq : p < q) (hqr : q < r)
    (hr : r < 35) (hM : M = ((1 : BitVec 35) <<< p) ||| ((1 : BitVec 35) <<< q) ||| ((1 : BitVec 35) <<< r)) :
    bvOneHot (b &&& M) =
      ((((b &&& ((1 : BitVec 35) <<< p)) != 0) && (!((b &&& ((1 : BitVec 35) <<< q)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< r)) != 0))) ||
        ((!((b &&& ((1 : BitVec 35) <<< p)) != 0)) && ((b &&& ((1 : BitVec 35) <<< q)) != 0) && (!((b &&& ((1 : BitVec 35) <<< r)) != 0))) ||
        ((!((b &&& ((1 : BitVec 35) <<< p)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< q)) != 0)) && ((b &&& ((1 : BitVec 35) <<< r)) != 0))) := by
  subst hM
  rw [bvOneHot_toNat, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_or, shl_one_toNat p (by omega),
    shl_one_toNat q (by omega), shl_one_toNat r hr, atom_bit b p (by omega), atom_bit b q (by omega),
    atom_bit b r hr]
  exact onehotN_three_bits b.toNat p q r hpq hqr

theorem bvOneHot_pair (b M : BitVec 35) (p q : Nat) (hpq : p < q) (hq : q < 35)
    (hM : M = ((1 : BitVec 35) <<< p) ||| ((1 : BitVec 35) <<< q)) :
    bvOneHot (b &&& M) =
      ((((b &&& ((1 : BitVec 35) <<< p)) != 0) && (!((b &&& ((1 : BitVec 35) <<< q)) != 0))) ||
        ((!((b &&& ((1 : BitVec 35) <<< p)) != 0)) && ((b &&& ((1 : BitVec 35) <<< q)) != 0))) := by
  subst hM
  rw [bvOneHot_toNat, BitVec.toNat_and, BitVec.toNat_or, shl_one_toNat p (by omega),
    shl_one_toNat q hq, atom_bit b p (by omega), atom_bit b q hq]
  exact onehotN_two_bits_pair b.toNat p q hpq

theorem zero_pair_bv (b M : BitVec 35) (p q : Nat) (hpq : p < q) (hq : q < 35)
    (hM : M = ((1 : BitVec 35) <<< p) ||| ((1 : BitVec 35) <<< q)) :
    ((b &&& M) == 0) = ((!((b &&& ((1 : BitVec 35) <<< p)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< q)) != 0))) := by
  subst hM
  rw [atom_bit b p (by omega), atom_bit b q hq]
  have key : ∀ x : BitVec 35, (x == 0) = (x.toNat == 0) := fun x => by
    simp [BitVec.toNat_eq]
  rw [key, BitVec.toNat_and, BitVec.toNat_or, shl_one_toNat p (by omega), shl_one_toNat q hq]
  exact and_pair_beq_zero b.toNat p q hpq

end SnarkBounds.CC5BitAtoms
