module

public import Std.Tactic.BVDecide
public import SnarkBounds.CC5RowSearchCheck

@[expose] public section


namespace SnarkBounds

/-!
# CC5 finite matching certificate

This leaf is an independently checked BitVec formulation of the 146-row
D-pole matching certificate.  The table literals are copied from
CC5TransferTables.lean.  The UInt correspondence is intentionally separate: the
finite certificate below is the computational core that correspondence lemmas may
reuse.
-/

def bvOneHot (x : BitVec 35) : Bool :=
  x != 0 && ((x &&& (x - 1)) == 0)

def bvValid0 (b : BitVec 35) (m : BitVec 5) : Bool :=
  (if (m &&& 1) == 0 then bvOneHot (b &&& 0x300) else (b &&& 0x300) == 0) &&
  bvOneHot (b &&& 0xd00) &&
  (if (m &&& 2) == 0 then bvOneHot (b &&& 0x3000) else (b &&& 0x3000) == 0) &&
  bvOneHot (b &&& 0xc400) &&
  bvOneHot (b &&& 0x814000) &&
  bvOneHot (b &&& 0x29000) &&
  bvOneHot (b &&& 0x42800) &&
  bvOneHot (b &&& 0xa0200) &&
  bvOneHot (b &&& 0x450000) &&
  bvOneHot (b &&& 0x80003) &&
  bvOneHot (b &&& 0x2c) &&
  bvOneHot (b &&& 0x400014) &&
  (if (m &&& 4) == 0 then bvOneHot (b &&& 0x60) else (b &&& 0x60) == 0) &&
  bvOneHot (b &&& 0x100009) &&
  bvOneHot (b &&& 0xc2) &&
  bvOneHot (b &&& 0x200090) &&
  bvOneHot (b &&& 0x3100000) &&
  bvOneHot (b &&& 0xd000000) &&
  bvOneHot (b &&& 0xb0000000) &&
  bvOneHot (b &&& 0x60200000) &&
  bvOneHot (b &&& 0x380000000) &&
  bvOneHot (b &&& 0x504000000) &&
  (if (m &&& 16) == 0 then bvOneHot (b &&& 0x18000000) else (b &&& 0x18000000) == 0) &&
  (if (m &&& 8) == 0 then bvOneHot (b &&& 0x202000000) else (b &&& 0x202000000) == 0) &&
  bvOneHot (b &&& 0x440800000)

def bvRows146 (b : BitVec 35) (m : BitVec 5) : Bool :=
  (b == 4857398405 && m == 31)
  || (b == 5008393349 && m == 7)
  || (b == 4591060037 && m == 11)
  || (b == 2259027013 && m == 19)
  || (b == 8937407494 && m == 7)
  || (b == 2226521094 && m == 31)
  || (b == 4857398298 && m == 31)
  || (b == 5008393242 && m == 7)
  || (b == 9203745842 && m == 19)
  || (b == 4975887410 && m == 11)
  || (b == 9204143236 && m == 21)
  || (b == 4976284804 && m == 13)
  || (b == 8937804868 && m == 1)
  || (b == 2226918468 && m == 25)
  || (b == 4857795672 && m == 25)
  || (b == 5008790616 && m == 1)
  || (b == 5654127749 && m == 13)
  || (b == 26323657861 && m == 21)
  || (b == 3322094725 && m == 21)
  || (b == 26057319493 && m == 1)
  || (b == 19346433093 && m == 25)
  || (b == 19497428037 && m == 1)
  || (b == 19464922118 && m == 13)
  || (b == 5654127642 && m == 13)
  || (b == 26323657754 && m == 21)
  || (b == 3322094618 && m == 21)
  || (b == 10000475186 && m == 1)
  || (b == 3289588786 && m == 25)
  || (b == 26442146866 && m == 1)
  || (b == 4861338785 && m == 25)
  || (b == 5012333729 && m == 1)
  || (b == 4595000330 && m == 13)
  || (b == 2262967306 && m == 21)
  || (b == 8941347874 && m == 1)
  || (b == 2230461474 && m == 25)
  || (b == 5658265761 && m == 11)
  || (b == 26327795873 && m == 19)
  || (b == 3326232737 && m == 19)
  || (b == 26061457418 && m == 7)
  || (b == 19350571018 && m == 31)
  || (b == 19501565962 && m == 7)
  || (b == 19469060130 && m == 11)
  || (b == 10000894084 && m == 7)
  || (b == 3290007684 && m == 31)
  || (b == 26442565764 && m == 7)
  || (b == 19465340996 && m == 11)
  || (b == 5654546520 && m == 11)
  || (b == 26324076632 && m == 19)
  || (b == 3322513496 && m == 19)
  || (b == 4861757576 && m == 31)
  || (b == 5012752520 && m == 7)
  || (b == 4595419208 && m == 11)
  || (b == 2263386184 && m == 19)
  || (b == 9208105120 && m == 19)
  || (b == 4980246688 && m == 11)
  || (b == 5658663048 && m == 13)
  || (b == 26328193160 && m == 21)
  || (b == 3326630024 && m == 21)
  || (b == 26061854792 && m == 1)
  || (b == 19350968392 && m == 25)
  || (b == 19501963336 && m == 1)
  || (b == 10005010592 && m == 1)
  || (b == 3294124192 && m == 25)
  || (b == 26446682272 && m == 1)
  || (b == 5654331781 && m == 14)
  || (b == 26323861893 && m == 22)
  || (b == 3322298757 && m == 22)
  || (b == 26057523525 && m == 2)
  || (b == 19346637125 && m == 26)
  || (b == 19497632069 && m == 2)
  || (b == 19465126150 && m == 14)
  || (b == 5654331674 && m == 14)
  || (b == 26323861786 && m == 22)
  || (b == 3322298650 && m == 22)
  || (b == 10000679218 && m == 2)
  || (b == 3289792818 && m == 26)
  || (b == 26442350898 && m == 2)
  || (b == 9204171140 && m == 22)
  || (b == 4976312708 && m == 14)
  || (b == 8937832772 && m == 2)
  || (b == 2226946372 && m == 26)
  || (b == 4857823576 && m == 26)
  || (b == 5008818520 && m == 2)
  || (b == 10001076612 && m == 4)
  || (b == 3290190212 && m == 28)
  || (b == 26442748292 && m == 4)
  || (b == 19465523524 && m == 8)
  || (b == 5654729048 && m == 8)
  || (b == 26324259160 && m == 16)
  || (b == 3322696024 && m == 16)
  || (b == 5658272161 && m == 8)
  || (b == 26327802273 && m == 16)
  || (b == 3326239137 && m == 16)
  || (b == 26061463818 && m == 4)
  || (b == 19350577418 && m == 28)
  || (b == 19501572362 && m == 4)
  || (b == 19469066530 && m == 8)
  || (b == 10000900484 && m == 4)
  || (b == 3290014084 && m == 28)
  || (b == 26442572164 && m == 4)
  || (b == 19465347396 && m == 8)
  || (b == 5654552920 && m == 8)
  || (b == 26324083032 && m == 16)
  || (b == 3322519896 && m == 16)
  || (b == 4861763976 && m == 28)
  || (b == 5012758920 && m == 4)
  || (b == 4595425608 && m == 8)
  || (b == 2263392584 && m == 16)
  || (b == 9208111520 && m == 16)
  || (b == 4980253088 && m == 8)
  || (b == 4857271941 && m == 28)
  || (b == 5008266885 && m == 4)
  || (b == 4590933573 && m == 8)
  || (b == 2258900549 && m == 16)
  || (b == 8937281030 && m == 4)
  || (b == 2226394630 && m == 28)
  || (b == 4857271834 && m == 28)
  || (b == 5008266778 && m == 4)
  || (b == 9203619378 && m == 16)
  || (b == 4975760946 && m == 8)
  || (b == 5654022789 && m == 14)
  || (b == 26323552901 && m == 22)
  || (b == 3321989765 && m == 22)
  || (b == 26057214533 && m == 2)
  || (b == 19346328133 && m == 26)
  || (b == 19497323077 && m == 2)
  || (b == 19464817158 && m == 14)
  || (b == 5654022682 && m == 14)
  || (b == 26323552794 && m == 22)
  || (b == 3321989658 && m == 22)
  || (b == 10000370226 && m == 2)
  || (b == 3289483826 && m == 26)
  || (b == 26442041906 && m == 2)
  || (b == 4861233825 && m == 26)
  || (b == 5012228769 && m == 2)
  || (b == 4594895370 && m == 14)
  || (b == 2262862346 && m == 22)
  || (b == 8941242914 && m == 2)
  || (b == 2230356514 && m == 26)
  || (b == 5658139297 && m == 8)
  || (b == 26327669409 && m == 16)
  || (b == 3326106273 && m == 16)
  || (b == 26061330954 && m == 4)
  || (b == 19350444554 && m == 28)
  || (b == 19501439498 && m == 4)
  || (b == 19468933666 && m == 8)


/-! ## Link from the `BitVec` certificate to the search constraints -/

theorem bvOneHot_toNat (x : BitVec 35) : bvOneHot x = onehotN x.toNat := by
  unfold bvOneHot onehotN
  by_cases h0 : x.toNat = 0
  · have hx : x = 0 := BitVec.eq_of_toNat_eq (by simp [h0])
    subst hx
    simp
  · have hne : x ≠ 0 := fun h => h0 (by simp [h])
    have hx1 : (x - 1).toNat = x.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le]
      · simp
      · rw [BitVec.le_def]
        show 1 ≤ x.toNat
        exact Nat.pos_of_ne_zero h0
    have hand : (x &&& (x - 1)).toNat = x.toNat &&& (x.toNat - 1) := by
      rw [BitVec.toNat_and, hx1]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, hne, h0, not_false_eq_true,
      true_and]
    constructor
    · intro h
      rw [← hand, h]
      rfl
    · intro h
      exact BitVec.eq_of_toNat_eq (by rw [hand, h]; rfl)

theorem tword_testBit_low (b m i : Nat) (hb : b < 2 ^ 35) (hi : i < 35) :
    (2 ^ 35 * m + b).testBit i = b.testBit i := by
  rw [Nat.testBit_two_pow_mul_add m hb i]
  simp [hi]

theorem tword_testBit_high (b m i : Nat) (hb : b < 2 ^ 35) :
    (2 ^ 35 * m + b).testBit (35 + i) = m.testBit i := by
  rw [Nat.testBit_two_pow_mul_add m hb (35 + i)]
  simp

theorem tword_and (b m M : Nat) (hb : b < 2 ^ 35) (hM : M < 2 ^ 35) :
    (2 ^ 35 * m + b) &&& M = b &&& M := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hi : i < 35
  · rw [tword_testBit_low b m i hb hi]
  · have hM' : M.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hM']

/-- Each exposure bit test on the word is the corresponding bit of `m`. -/
theorem tword_exposure (b m j : Nat) (hb : b < 2 ^ 35) :
    (2 ^ 35 * m + b) &&& 2 ^ (35 + j) = 0 ↔ m.testBit j = false := by
  constructor
  · intro h
    have h2 := congrArg (fun y => y.testBit (35 + j)) h
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, tword_testBit_high b m j hb] at h2
    simpa using h2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : 35 + j = i
    · subst hi
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, tword_testBit_high b m j hb, h]
      simp
    · rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      simp [hi]

/-- One constraint of the certificate, with the exposure test on bit `35 + j`. -/
theorem consN_cond (b m M : Nat) (j : Nat) (hb : b < 2 ^ 35) (hM : M < 2 ^ 35)
    (hc : (m.testBit j = false → onehotN (b &&& M) = true) ∧
      (m.testBit j = true → (b &&& M == 0) = true)) :
    consN (2 ^ 35 * m + b) (M, 2 ^ (35 + j)) = true := by
  unfold consN
  by_cases hmj : m.testBit j = true
  · have hne : ¬ ((2 ^ 35 * m + b) &&& 2 ^ (35 + j) = 0) := fun h =>
      (by rw [tword_exposure b m j hb] at h; simp [h] at hmj)
    rw [ite_eq_right hne, tword_and b m M hb hM]
    exact hc.2 hmj
  · have hm : m.testBit j = false := by simpa using hmj
    rw [ite_eq_left ((tword_exposure b m j hb).mpr hm), tword_and b m M hb hM]
    exact hc.1 hm

theorem consN_uncond (b m M : Nat) (hb : b < 2 ^ 35) (hM : M < 2 ^ 35)
    (hc : onehotN (b &&& M) = true) :
    consN (2 ^ 35 * m + b) (M, 0) = true := by
  unfold consN
  rw [Nat.and_zero, ite_eq_left rfl, tword_and b m M hb hM]
  exact hc

theorem and_pow_eq_zero_iff (x j : Nat) : x &&& 2 ^ j = 0 ↔ x.testBit j = false := by
  constructor
  · intro h
    have h2 := congrArg (fun y => y.testBit j) h
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Nat.zero_testBit] at h2
    simpa using h2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : j = i
    · subst hi
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, h, Nat.zero_testBit]
      simp
    · rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      simp [hi]

/-- The exposure test of `bvValid0` on `m` is the zero test of bit `j`. -/
theorem bv_expo_iff (m : BitVec 5) (j : Nat) (hj : j < 5) :
    ((m &&& BitVec.ofNat 5 (2 ^ j)) == 0) = true ↔ m.toNat.testBit j = false := by
  rw [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_ofNat]
  have h32 : 2 ^ j % 2 ^ 5 = 2 ^ j := Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hj)
  rw [h32]
  have h0 : (0 : BitVec 5).toNat = 0 := rfl
  rw [h0]
  exact and_pow_eq_zero_iff m.toNat j

/-- A conditional `bvValid0` constraint gives its search constraint. -/
theorem consN_cond_bv (b : BitVec 35) (m : BitVec 5) (M : BitVec 35) (j : Nat) (hj : j < 5)
    (hc : (if (m &&& BitVec.ofNat 5 (2 ^ j)) == 0 then bvOneHot (b &&& M)
      else (b &&& M) == 0) = true) :
    consN (2 ^ 35 * m.toNat + b.toNat) (M.toNat, 2 ^ (35 + j)) = true := by
  have hb : b.toNat < 2 ^ 35 := b.isLt
  have hM : M.toNat < 2 ^ 35 := M.isLt
  have hand : (b &&& M).toNat = b.toNat &&& M.toNat := BitVec.toNat_and b M
  by_cases hz : ((m &&& BitVec.ofNat 5 (2 ^ j)) == 0) = true
  · rw [ite_eq_left hz, bvOneHot_toNat] at hc
    have hm : m.toNat.testBit j = false := (bv_expo_iff m j hj).mp hz
    refine consN_cond b.toNat m.toNat M.toNat j hb hM ⟨fun _ => ?_, fun h => ?_⟩
    · rw [← hand]
      exact hc
    · simp [hm] at h
  · rw [ite_eq_right hz] at hc
    have hm : m.toNat.testBit j = true := by
      have : ¬ (m.toNat.testBit j = false) := fun h => hz ((bv_expo_iff m j hj).mpr h)
      simpa using this
    refine consN_cond b.toNat m.toNat M.toNat j hb hM ⟨fun h => ?_, fun _ => ?_⟩
    · simp [hm] at h
    · rw [← hand]
      simpa [BitVec.toNat_eq] using hc

/-- An unconditional `bvValid0` constraint gives its search constraint. -/
theorem consN_uncond_bv (b : BitVec 35) (m : BitVec 5) (M : BitVec 35)
    (hc : bvOneHot (b &&& M) = true) :
    consN (2 ^ 35 * m.toNat + b.toNat) (M.toNat, 0) = true := by
  apply consN_uncond b.toNat m.toNat M.toNat b.isLt M.isLt
  rw [← BitVec.toNat_and, ← bvOneHot_toNat]
  exact hc

/-- Every `bvValid0` constraint is a search constraint of the packed word. -/
theorem bvValid0_cons (b : BitVec 35) (m : BitVec 5) (h : bvValid0 b m = true) :
    ∀ c ∈ searchCons, consN (2 ^ 35 * m.toNat + b.toNat) c = true := by
  unfold bvValid0 at h
  simp only [Bool.and_eq_true] at h
  intro c hc
  simp only [searchCons, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact consN_cond_bv b m 768 0 (by decide) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  · exact consN_uncond_bv b m 3328 h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_cond_bv b m 12288 1 (by decide) h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 50176 h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 8470528 h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 167936 h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 272384 h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 655872 h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 4521984 h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 524291 h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 44 h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 4194324 h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_cond_bv b m 96 2 (by decide) h.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 1048585 h.1.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 194 h.1.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 2097296 h.1.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 51380224 h.1.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 218103808 h.1.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 2952790016 h.1.1.1.1.1.1.2
  · exact consN_uncond_bv b m 1612709888 h.1.1.1.1.1.2
  · exact consN_uncond_bv b m 15032385536 h.1.1.1.1.2
  · exact consN_uncond_bv b m 21541945344 h.1.1.1.2
  · exact consN_cond_bv b m 402653184 4 (by decide) h.1.1.2
  · exact consN_cond_bv b m 8623489024 3 (by decide) h.1.2
  · exact consN_uncond_bv b m 18261999616 h.2

/-- The row table is the set of valid words: the kernel check of the 146 rows
against the `BitVec` certificate. -/
theorem rowsBV_check :
    rangeAll (fun i => bvRows146 (BitVec.ofNat 35 (rowNat i % 2 ^ 35))
      (BitVec.ofNat 5 (rowNat i / 2 ^ 35))) 0 146 = true := by
  decide +kernel

theorem bv_rows146_complete : ∀ b : BitVec 35, ∀ m : BitVec 5,
    bvValid0 b m = true → bvRows146 b m = true := by
  intro b m h
  have hv := bvValid0_cons b m h
  have hb : b.toNat < 2 ^ 35 := b.isLt
  have hm : m.toNat < 2 ^ 5 := m.isLt
  have hlt : 2 ^ 35 * m.toNat + b.toNat < 2 ^ 40 := by
    have : 2 ^ 35 * m.toNat ≤ 2 ^ 35 * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hmem := mem_searchO_of_valid _ hlt hv
  have hall := List.all_eq_true.mp searchO40_rows _ hmem
  obtain ⟨i, _, hi, hz⟩ := rangeAny_exists _ 0 146 hall
  have hzeq : rowNat i = 2 ^ 35 * m.toNat + b.toNat := of_decide_eq_true hz
  have hrow := rangeAll_spec _ 0 146 rowsBV_check i (Nat.zero_le _) hi
  rw [hzeq] at hrow
  have e1 : (2 ^ 35 * m.toNat + b.toNat) % 2 ^ 35 = b.toNat := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have e2 : (2 ^ 35 * m.toNat + b.toNat) / 2 ^ 35 = m.toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hb, Nat.zero_add]
  rw [e1, e2, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq] at hrow
  exact hrow



end SnarkBounds
