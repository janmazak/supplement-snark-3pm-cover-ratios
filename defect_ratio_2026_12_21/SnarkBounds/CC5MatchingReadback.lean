module

public import SnarkBounds.CC5MatchingBV
public import SnarkBounds.CC5TransferTables

@[expose] public section


/-!
# Private CC5 BitVec/UInt readback base

This file is a private swarm base.  It supplies only representation setup and
small readback lemmas.  It does not prove the existing CC5 matching gap.
The two zero-high-bit hypotheses are retained in every exact UInt readback
statement: the BitVec certificate sees only the low bits.
-/

namespace SnarkBounds.CC5MatchingReadback

open SnarkBounds

def u64Low35 (x : UInt64) : BitVec 35 :=
  BitVec.setWidth 35 x.toBitVec

def u32Low5 (x : UInt32) : BitVec 5 :=
  BitVec.setWidth 5 x.toBitVec

theorem u64Low35_eq_ofNat (x : UInt64) :
    u64Low35 x = BitVec.ofNat 35 x.toNat := by
  rw [u64Low35, ← BitVec.ofNat_toNat]
  rfl

theorem u32Low5_eq_ofNat (x : UInt32) :
    u32Low5 x = BitVec.ofNat 5 x.toNat := by
  rw [u32Low5, ← BitVec.ofNat_toNat]
  rfl

theorem u64_toNat_lt_pow35 (x : UInt64) (hbits : x >>> 35 = 0) :
    x.toNat < 2 ^ 35 := by
  have hn := congrArg UInt64.toNat hbits
  rw [UInt64.toNat_shiftRight] at hn
  norm_num at hn
  rw [Nat.shiftRight_eq_div_pow] at hn
  exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hn

theorem u32_toNat_lt_pow5 (x : UInt32) (hmask : x >>> 5 = 0) :
    x.toNat < 2 ^ 5 := by
  have hn := congrArg UInt32.toNat hmask
  rw [UInt32.toNat_shiftRight] at hn
  norm_num at hn
  rw [Nat.shiftRight_eq_div_pow] at hn
  exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hn

theorem u64Low35_fromUInt (x : UInt64) (hbits : x >>> 35 = 0) :
    UInt64.ofNat (u64Low35 x).toNat = x := by
  rw [u64Low35_eq_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (u64_toNat_lt_pow35 x hbits)]
  exact UInt64.ofNat_toNat

theorem u32Low5_fromUInt (x : UInt32) (hmask : x >>> 5 = 0) :
    UInt32.ofNat (u32Low5 x).toNat = x := by
  rw [u32Low5_eq_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (u32_toNat_lt_pow5 x hmask)]
  exact UInt32.ofNat_toNat

/-- The existing UInt table viewed as a BitVec row, for readback tasks. -/
def certRowBV (i : Fin 146) : BitVec 35 × BitVec 5 :=
  (BitVec.ofNat 35 (certMatchingEdgeBits.getD i.val 0).toNat,
    BitVec.ofNat 5 (certMatchingMasks.getD i.val 0).toNat)

theorem c5b_edge_rows_zero_high :
    ∀ i : Fin 146,
      (certMatchingEdgeBits.getD i.val 0) >>> 35 = 0 := by
  decide +kernel

theorem c5b_mask_rows_zero_high :
    ∀ i : Fin 146,
      (certMatchingMasks.getD i.val 0) >>> 5 = 0 := by
  decide +kernel

theorem c5b_row_zero_mem :
    bvRows146 (4857398405 : BitVec 35) (31 : BitVec 5) = true := by
  simp only [bvRows146]
  bv_decide (timeout := 60)

theorem c5b_edge_component (i : Fin 146) :
    (certRowBV i).1 =
      BitVec.ofNat 35 (certMatchingEdgeBits.getD i.val 0).toNat := by
  rfl

theorem c5b_mask_component (i : Fin 146) :
    (certRowBV i).2 =
      BitVec.ofNat 5 (certMatchingMasks.getD i.val 0).toNat := by
  rfl

theorem c5b_row_pair_eq_of_components
    (bits : UInt64) (mask : UInt32) (i : Fin 146)
    (hedge : (certRowBV i).1 = u64Low35 bits)
    (hmask : (certRowBV i).2 = u32Low5 mask) :
    certRowBV i = (u64Low35 bits, u32Low5 mask) := by
  exact Prod.ext hedge hmask

theorem certRowBV_exactUInt
    (bits : UInt64) (mask : UInt32) (i : Fin 146)
    (hbits : bits >>> 35 = 0) (hmask : mask >>> 5 = 0)
    (hedge : (certRowBV i).1 = u64Low35 bits)
    (hmaskrow : (certRowBV i).2 = u32Low5 mask) :
    And (certMatchingEdgeBits.getD i.val 0 = bits)
      (certMatchingMasks.getD i.val 0 = mask) := by
  have hElt := u64_toNat_lt_pow35 _ (c5b_edge_rows_zero_high i)
  have hMlt := u32_toNat_lt_pow5 _ (c5b_mask_rows_zero_high i)
  rw [Array.getD_eq_getD_getElem?] at hElt hMlt
  have hEnat := congrArg BitVec.toNat hedge
  have hMnat := congrArg BitVec.toNat hmaskrow
  simp [certRowBV, BitVec.toNat_ofNat] at hEnat
  simp [certRowBV, BitVec.toNat_ofNat] at hMnat
  have hEuint := congrArg UInt64.ofNat hEnat
  have hMuint := congrArg UInt32.ofNat hMnat
  have hElt' : (certMatchingEdgeBits[i.val]?.getD 0).toNat < 34359738368 := by
    norm_num at hElt ⊢
    exact hElt
  have hMlt' : (certMatchingMasks[i.val]?.getD 0).toNat < 32 := by
    norm_num at hMlt ⊢
    exact hMlt
  rw [Nat.mod_eq_of_lt hElt'] at hEuint
  rw [Nat.mod_eq_of_lt hMlt'] at hMuint
  rw [← Array.getD_eq_getD_getElem?] at hEuint hMuint
  constructor
  · calc
      certMatchingEdgeBits.getD i.val 0 =
          UInt64.ofNat (certMatchingEdgeBits.getD i.val 0).toNat :=
        (UInt64.ofNat_toNat).symm
      _ = UInt64.ofNat (u64Low35 bits).toNat := hEuint
      _ = bits := u64Low35_fromUInt bits hbits
  · calc
      certMatchingMasks.getD i.val 0 =
          UInt32.ofNat (certMatchingMasks.getD i.val 0).toNat :=
        (UInt32.ofNat_toNat).symm
      _ = UInt32.ofNat (u32Low5 mask).toNat := hMuint
      _ = mask := u32Low5_fromUInt mask hmask




theorem c5b_rows_extract (b : BitVec 35) (m : BitVec 5)
    (h : bvRows146 b m = true) :
    exists i : Fin 146,
      And ((certRowBV i).1 = b) ((certRowBV i).2 = m) := by
  simp only [bvRows146, Bool.or_eq_true_iff, or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have hb : (b == (4857398405 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (31 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4857398405 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (31 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨0, by decide⟩).1 = (4857398405 : BitVec 35) ∧ (certRowBV ⟨0, by decide⟩).2 = (31 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨0, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5008393349 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (7 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5008393349 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (7 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨1, by decide⟩).1 = (5008393349 : BitVec 35) ∧ (certRowBV ⟨1, by decide⟩).2 = (7 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨1, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4591060037 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (11 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4591060037 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (11 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨2, by decide⟩).1 = (4591060037 : BitVec 35) ∧ (certRowBV ⟨2, by decide⟩).2 = (11 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨2, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (2259027013 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (19 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (2259027013 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (19 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨3, by decide⟩).1 = (2259027013 : BitVec 35) ∧ (certRowBV ⟨3, by decide⟩).2 = (19 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨3, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (8937407494 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (7 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (8937407494 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (7 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨4, by decide⟩).1 = (8937407494 : BitVec 35) ∧ (certRowBV ⟨4, by decide⟩).2 = (7 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨4, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (2226521094 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (31 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (2226521094 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (31 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨5, by decide⟩).1 = (2226521094 : BitVec 35) ∧ (certRowBV ⟨5, by decide⟩).2 = (31 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨5, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4857398298 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (31 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4857398298 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (31 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨6, by decide⟩).1 = (4857398298 : BitVec 35) ∧ (certRowBV ⟨6, by decide⟩).2 = (31 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨6, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5008393242 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (7 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5008393242 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (7 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨7, by decide⟩).1 = (5008393242 : BitVec 35) ∧ (certRowBV ⟨7, by decide⟩).2 = (7 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨7, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (9203745842 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (19 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (9203745842 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (19 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨8, by decide⟩).1 = (9203745842 : BitVec 35) ∧ (certRowBV ⟨8, by decide⟩).2 = (19 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨8, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4975887410 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (11 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4975887410 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (11 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨9, by decide⟩).1 = (4975887410 : BitVec 35) ∧ (certRowBV ⟨9, by decide⟩).2 = (11 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨9, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (9204143236 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (21 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (9204143236 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (21 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨10, by decide⟩).1 = (9204143236 : BitVec 35) ∧ (certRowBV ⟨10, by decide⟩).2 = (21 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨10, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4976284804 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (13 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4976284804 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (13 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨11, by decide⟩).1 = (4976284804 : BitVec 35) ∧ (certRowBV ⟨11, by decide⟩).2 = (13 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨11, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (8937804868 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (1 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (8937804868 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (1 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨12, by decide⟩).1 = (8937804868 : BitVec 35) ∧ (certRowBV ⟨12, by decide⟩).2 = (1 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨12, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (2226918468 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (25 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (2226918468 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (25 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨13, by decide⟩).1 = (2226918468 : BitVec 35) ∧ (certRowBV ⟨13, by decide⟩).2 = (25 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨13, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4857795672 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (25 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4857795672 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (25 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨14, by decide⟩).1 = (4857795672 : BitVec 35) ∧ (certRowBV ⟨14, by decide⟩).2 = (25 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨14, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5008790616 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (1 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5008790616 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (1 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨15, by decide⟩).1 = (5008790616 : BitVec 35) ∧ (certRowBV ⟨15, by decide⟩).2 = (1 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨15, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5654127749 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (13 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5654127749 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (13 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨16, by decide⟩).1 = (5654127749 : BitVec 35) ∧ (certRowBV ⟨16, by decide⟩).2 = (13 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨16, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26323657861 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (21 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26323657861 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (21 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨17, by decide⟩).1 = (26323657861 : BitVec 35) ∧ (certRowBV ⟨17, by decide⟩).2 = (21 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨17, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3322094725 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (21 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3322094725 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (21 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨18, by decide⟩).1 = (3322094725 : BitVec 35) ∧ (certRowBV ⟨18, by decide⟩).2 = (21 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨18, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26057319493 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (1 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26057319493 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (1 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨19, by decide⟩).1 = (26057319493 : BitVec 35) ∧ (certRowBV ⟨19, by decide⟩).2 = (1 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨19, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19346433093 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (25 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19346433093 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (25 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨20, by decide⟩).1 = (19346433093 : BitVec 35) ∧ (certRowBV ⟨20, by decide⟩).2 = (25 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨20, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19497428037 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (1 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19497428037 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (1 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨21, by decide⟩).1 = (19497428037 : BitVec 35) ∧ (certRowBV ⟨21, by decide⟩).2 = (1 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨21, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19464922118 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (13 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19464922118 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (13 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨22, by decide⟩).1 = (19464922118 : BitVec 35) ∧ (certRowBV ⟨22, by decide⟩).2 = (13 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨22, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5654127642 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (13 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5654127642 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (13 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨23, by decide⟩).1 = (5654127642 : BitVec 35) ∧ (certRowBV ⟨23, by decide⟩).2 = (13 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨23, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26323657754 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (21 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26323657754 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (21 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨24, by decide⟩).1 = (26323657754 : BitVec 35) ∧ (certRowBV ⟨24, by decide⟩).2 = (21 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨24, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3322094618 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (21 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3322094618 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (21 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨25, by decide⟩).1 = (3322094618 : BitVec 35) ∧ (certRowBV ⟨25, by decide⟩).2 = (21 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨25, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (10000475186 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (1 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (10000475186 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (1 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨26, by decide⟩).1 = (10000475186 : BitVec 35) ∧ (certRowBV ⟨26, by decide⟩).2 = (1 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨26, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3289588786 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (25 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3289588786 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (25 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨27, by decide⟩).1 = (3289588786 : BitVec 35) ∧ (certRowBV ⟨27, by decide⟩).2 = (25 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨27, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26442146866 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (1 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26442146866 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (1 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨28, by decide⟩).1 = (26442146866 : BitVec 35) ∧ (certRowBV ⟨28, by decide⟩).2 = (1 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨28, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4861338785 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (25 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4861338785 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (25 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨29, by decide⟩).1 = (4861338785 : BitVec 35) ∧ (certRowBV ⟨29, by decide⟩).2 = (25 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨29, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5012333729 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (1 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5012333729 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (1 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨30, by decide⟩).1 = (5012333729 : BitVec 35) ∧ (certRowBV ⟨30, by decide⟩).2 = (1 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨30, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4595000330 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (13 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4595000330 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (13 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨31, by decide⟩).1 = (4595000330 : BitVec 35) ∧ (certRowBV ⟨31, by decide⟩).2 = (13 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨31, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (2262967306 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (21 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (2262967306 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (21 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨32, by decide⟩).1 = (2262967306 : BitVec 35) ∧ (certRowBV ⟨32, by decide⟩).2 = (21 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨32, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (8941347874 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (1 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (8941347874 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (1 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨33, by decide⟩).1 = (8941347874 : BitVec 35) ∧ (certRowBV ⟨33, by decide⟩).2 = (1 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨33, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (2230461474 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (25 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (2230461474 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (25 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨34, by decide⟩).1 = (2230461474 : BitVec 35) ∧ (certRowBV ⟨34, by decide⟩).2 = (25 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨34, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5658265761 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (11 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5658265761 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (11 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨35, by decide⟩).1 = (5658265761 : BitVec 35) ∧ (certRowBV ⟨35, by decide⟩).2 = (11 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨35, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26327795873 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (19 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26327795873 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (19 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨36, by decide⟩).1 = (26327795873 : BitVec 35) ∧ (certRowBV ⟨36, by decide⟩).2 = (19 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨36, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3326232737 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (19 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3326232737 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (19 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨37, by decide⟩).1 = (3326232737 : BitVec 35) ∧ (certRowBV ⟨37, by decide⟩).2 = (19 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨37, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26061457418 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (7 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26061457418 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (7 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨38, by decide⟩).1 = (26061457418 : BitVec 35) ∧ (certRowBV ⟨38, by decide⟩).2 = (7 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨38, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19350571018 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (31 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19350571018 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (31 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨39, by decide⟩).1 = (19350571018 : BitVec 35) ∧ (certRowBV ⟨39, by decide⟩).2 = (31 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨39, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19501565962 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (7 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19501565962 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (7 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨40, by decide⟩).1 = (19501565962 : BitVec 35) ∧ (certRowBV ⟨40, by decide⟩).2 = (7 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨40, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19469060130 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (11 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19469060130 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (11 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨41, by decide⟩).1 = (19469060130 : BitVec 35) ∧ (certRowBV ⟨41, by decide⟩).2 = (11 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨41, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (10000894084 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (7 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (10000894084 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (7 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨42, by decide⟩).1 = (10000894084 : BitVec 35) ∧ (certRowBV ⟨42, by decide⟩).2 = (7 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨42, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3290007684 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (31 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3290007684 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (31 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨43, by decide⟩).1 = (3290007684 : BitVec 35) ∧ (certRowBV ⟨43, by decide⟩).2 = (31 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨43, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26442565764 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (7 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26442565764 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (7 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨44, by decide⟩).1 = (26442565764 : BitVec 35) ∧ (certRowBV ⟨44, by decide⟩).2 = (7 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨44, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19465340996 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (11 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19465340996 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (11 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨45, by decide⟩).1 = (19465340996 : BitVec 35) ∧ (certRowBV ⟨45, by decide⟩).2 = (11 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨45, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5654546520 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (11 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5654546520 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (11 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨46, by decide⟩).1 = (5654546520 : BitVec 35) ∧ (certRowBV ⟨46, by decide⟩).2 = (11 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨46, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26324076632 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (19 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26324076632 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (19 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨47, by decide⟩).1 = (26324076632 : BitVec 35) ∧ (certRowBV ⟨47, by decide⟩).2 = (19 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨47, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3322513496 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (19 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3322513496 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (19 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨48, by decide⟩).1 = (3322513496 : BitVec 35) ∧ (certRowBV ⟨48, by decide⟩).2 = (19 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨48, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4861757576 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (31 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4861757576 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (31 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨49, by decide⟩).1 = (4861757576 : BitVec 35) ∧ (certRowBV ⟨49, by decide⟩).2 = (31 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨49, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5012752520 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (7 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5012752520 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (7 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨50, by decide⟩).1 = (5012752520 : BitVec 35) ∧ (certRowBV ⟨50, by decide⟩).2 = (7 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨50, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4595419208 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (11 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4595419208 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (11 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨51, by decide⟩).1 = (4595419208 : BitVec 35) ∧ (certRowBV ⟨51, by decide⟩).2 = (11 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨51, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (2263386184 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (19 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (2263386184 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (19 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨52, by decide⟩).1 = (2263386184 : BitVec 35) ∧ (certRowBV ⟨52, by decide⟩).2 = (19 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨52, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (9208105120 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (19 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (9208105120 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (19 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨53, by decide⟩).1 = (9208105120 : BitVec 35) ∧ (certRowBV ⟨53, by decide⟩).2 = (19 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨53, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4980246688 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (11 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4980246688 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (11 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨54, by decide⟩).1 = (4980246688 : BitVec 35) ∧ (certRowBV ⟨54, by decide⟩).2 = (11 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨54, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5658663048 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (13 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5658663048 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (13 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨55, by decide⟩).1 = (5658663048 : BitVec 35) ∧ (certRowBV ⟨55, by decide⟩).2 = (13 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨55, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26328193160 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (21 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26328193160 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (21 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨56, by decide⟩).1 = (26328193160 : BitVec 35) ∧ (certRowBV ⟨56, by decide⟩).2 = (21 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨56, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3326630024 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (21 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3326630024 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (21 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨57, by decide⟩).1 = (3326630024 : BitVec 35) ∧ (certRowBV ⟨57, by decide⟩).2 = (21 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨57, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26061854792 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (1 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26061854792 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (1 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨58, by decide⟩).1 = (26061854792 : BitVec 35) ∧ (certRowBV ⟨58, by decide⟩).2 = (1 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨58, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19350968392 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (25 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19350968392 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (25 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨59, by decide⟩).1 = (19350968392 : BitVec 35) ∧ (certRowBV ⟨59, by decide⟩).2 = (25 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨59, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19501963336 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (1 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19501963336 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (1 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨60, by decide⟩).1 = (19501963336 : BitVec 35) ∧ (certRowBV ⟨60, by decide⟩).2 = (1 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨60, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (10005010592 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (1 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (10005010592 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (1 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨61, by decide⟩).1 = (10005010592 : BitVec 35) ∧ (certRowBV ⟨61, by decide⟩).2 = (1 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨61, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3294124192 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (25 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3294124192 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (25 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨62, by decide⟩).1 = (3294124192 : BitVec 35) ∧ (certRowBV ⟨62, by decide⟩).2 = (25 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨62, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26446682272 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (1 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26446682272 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (1 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨63, by decide⟩).1 = (26446682272 : BitVec 35) ∧ (certRowBV ⟨63, by decide⟩).2 = (1 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨63, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5654331781 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (14 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5654331781 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (14 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨64, by decide⟩).1 = (5654331781 : BitVec 35) ∧ (certRowBV ⟨64, by decide⟩).2 = (14 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨64, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26323861893 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (22 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26323861893 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (22 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨65, by decide⟩).1 = (26323861893 : BitVec 35) ∧ (certRowBV ⟨65, by decide⟩).2 = (22 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨65, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3322298757 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (22 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3322298757 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (22 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨66, by decide⟩).1 = (3322298757 : BitVec 35) ∧ (certRowBV ⟨66, by decide⟩).2 = (22 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨66, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26057523525 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (2 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26057523525 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (2 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨67, by decide⟩).1 = (26057523525 : BitVec 35) ∧ (certRowBV ⟨67, by decide⟩).2 = (2 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨67, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19346637125 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (26 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19346637125 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (26 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨68, by decide⟩).1 = (19346637125 : BitVec 35) ∧ (certRowBV ⟨68, by decide⟩).2 = (26 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨68, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19497632069 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (2 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19497632069 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (2 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨69, by decide⟩).1 = (19497632069 : BitVec 35) ∧ (certRowBV ⟨69, by decide⟩).2 = (2 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨69, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19465126150 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (14 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19465126150 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (14 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨70, by decide⟩).1 = (19465126150 : BitVec 35) ∧ (certRowBV ⟨70, by decide⟩).2 = (14 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨70, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5654331674 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (14 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5654331674 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (14 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨71, by decide⟩).1 = (5654331674 : BitVec 35) ∧ (certRowBV ⟨71, by decide⟩).2 = (14 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨71, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26323861786 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (22 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26323861786 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (22 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨72, by decide⟩).1 = (26323861786 : BitVec 35) ∧ (certRowBV ⟨72, by decide⟩).2 = (22 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨72, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3322298650 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (22 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3322298650 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (22 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨73, by decide⟩).1 = (3322298650 : BitVec 35) ∧ (certRowBV ⟨73, by decide⟩).2 = (22 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨73, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (10000679218 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (2 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (10000679218 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (2 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨74, by decide⟩).1 = (10000679218 : BitVec 35) ∧ (certRowBV ⟨74, by decide⟩).2 = (2 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨74, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3289792818 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (26 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3289792818 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (26 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨75, by decide⟩).1 = (3289792818 : BitVec 35) ∧ (certRowBV ⟨75, by decide⟩).2 = (26 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨75, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26442350898 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (2 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26442350898 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (2 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨76, by decide⟩).1 = (26442350898 : BitVec 35) ∧ (certRowBV ⟨76, by decide⟩).2 = (2 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨76, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (9204171140 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (22 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (9204171140 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (22 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨77, by decide⟩).1 = (9204171140 : BitVec 35) ∧ (certRowBV ⟨77, by decide⟩).2 = (22 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨77, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4976312708 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (14 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4976312708 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (14 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨78, by decide⟩).1 = (4976312708 : BitVec 35) ∧ (certRowBV ⟨78, by decide⟩).2 = (14 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨78, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (8937832772 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (2 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (8937832772 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (2 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨79, by decide⟩).1 = (8937832772 : BitVec 35) ∧ (certRowBV ⟨79, by decide⟩).2 = (2 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨79, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (2226946372 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (26 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (2226946372 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (26 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨80, by decide⟩).1 = (2226946372 : BitVec 35) ∧ (certRowBV ⟨80, by decide⟩).2 = (26 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨80, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4857823576 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (26 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4857823576 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (26 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨81, by decide⟩).1 = (4857823576 : BitVec 35) ∧ (certRowBV ⟨81, by decide⟩).2 = (26 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨81, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5008818520 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (2 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5008818520 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (2 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨82, by decide⟩).1 = (5008818520 : BitVec 35) ∧ (certRowBV ⟨82, by decide⟩).2 = (2 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨82, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (10001076612 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (4 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (10001076612 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (4 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨83, by decide⟩).1 = (10001076612 : BitVec 35) ∧ (certRowBV ⟨83, by decide⟩).2 = (4 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨83, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3290190212 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (28 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3290190212 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (28 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨84, by decide⟩).1 = (3290190212 : BitVec 35) ∧ (certRowBV ⟨84, by decide⟩).2 = (28 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨84, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26442748292 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (4 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26442748292 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (4 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨85, by decide⟩).1 = (26442748292 : BitVec 35) ∧ (certRowBV ⟨85, by decide⟩).2 = (4 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨85, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19465523524 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (8 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19465523524 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (8 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨86, by decide⟩).1 = (19465523524 : BitVec 35) ∧ (certRowBV ⟨86, by decide⟩).2 = (8 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨86, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5654729048 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (8 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5654729048 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (8 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨87, by decide⟩).1 = (5654729048 : BitVec 35) ∧ (certRowBV ⟨87, by decide⟩).2 = (8 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨87, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26324259160 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (16 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26324259160 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (16 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨88, by decide⟩).1 = (26324259160 : BitVec 35) ∧ (certRowBV ⟨88, by decide⟩).2 = (16 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨88, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3322696024 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (16 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3322696024 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (16 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨89, by decide⟩).1 = (3322696024 : BitVec 35) ∧ (certRowBV ⟨89, by decide⟩).2 = (16 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨89, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5658272161 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (8 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5658272161 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (8 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨90, by decide⟩).1 = (5658272161 : BitVec 35) ∧ (certRowBV ⟨90, by decide⟩).2 = (8 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨90, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26327802273 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (16 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26327802273 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (16 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨91, by decide⟩).1 = (26327802273 : BitVec 35) ∧ (certRowBV ⟨91, by decide⟩).2 = (16 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨91, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3326239137 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (16 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3326239137 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (16 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨92, by decide⟩).1 = (3326239137 : BitVec 35) ∧ (certRowBV ⟨92, by decide⟩).2 = (16 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨92, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26061463818 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (4 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26061463818 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (4 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨93, by decide⟩).1 = (26061463818 : BitVec 35) ∧ (certRowBV ⟨93, by decide⟩).2 = (4 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨93, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19350577418 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (28 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19350577418 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (28 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨94, by decide⟩).1 = (19350577418 : BitVec 35) ∧ (certRowBV ⟨94, by decide⟩).2 = (28 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨94, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19501572362 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (4 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19501572362 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (4 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨95, by decide⟩).1 = (19501572362 : BitVec 35) ∧ (certRowBV ⟨95, by decide⟩).2 = (4 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨95, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19469066530 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (8 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19469066530 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (8 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨96, by decide⟩).1 = (19469066530 : BitVec 35) ∧ (certRowBV ⟨96, by decide⟩).2 = (8 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨96, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (10000900484 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (4 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (10000900484 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (4 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨97, by decide⟩).1 = (10000900484 : BitVec 35) ∧ (certRowBV ⟨97, by decide⟩).2 = (4 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨97, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3290014084 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (28 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3290014084 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (28 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨98, by decide⟩).1 = (3290014084 : BitVec 35) ∧ (certRowBV ⟨98, by decide⟩).2 = (28 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨98, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26442572164 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (4 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26442572164 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (4 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨99, by decide⟩).1 = (26442572164 : BitVec 35) ∧ (certRowBV ⟨99, by decide⟩).2 = (4 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨99, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19465347396 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (8 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19465347396 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (8 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨100, by decide⟩).1 = (19465347396 : BitVec 35) ∧ (certRowBV ⟨100, by decide⟩).2 = (8 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨100, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5654552920 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (8 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5654552920 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (8 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨101, by decide⟩).1 = (5654552920 : BitVec 35) ∧ (certRowBV ⟨101, by decide⟩).2 = (8 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨101, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26324083032 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (16 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26324083032 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (16 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨102, by decide⟩).1 = (26324083032 : BitVec 35) ∧ (certRowBV ⟨102, by decide⟩).2 = (16 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨102, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3322519896 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (16 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3322519896 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (16 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨103, by decide⟩).1 = (3322519896 : BitVec 35) ∧ (certRowBV ⟨103, by decide⟩).2 = (16 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨103, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4861763976 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (28 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4861763976 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (28 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨104, by decide⟩).1 = (4861763976 : BitVec 35) ∧ (certRowBV ⟨104, by decide⟩).2 = (28 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨104, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5012758920 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (4 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5012758920 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (4 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨105, by decide⟩).1 = (5012758920 : BitVec 35) ∧ (certRowBV ⟨105, by decide⟩).2 = (4 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨105, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4595425608 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (8 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4595425608 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (8 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨106, by decide⟩).1 = (4595425608 : BitVec 35) ∧ (certRowBV ⟨106, by decide⟩).2 = (8 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨106, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (2263392584 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (16 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (2263392584 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (16 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨107, by decide⟩).1 = (2263392584 : BitVec 35) ∧ (certRowBV ⟨107, by decide⟩).2 = (16 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨107, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (9208111520 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (16 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (9208111520 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (16 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨108, by decide⟩).1 = (9208111520 : BitVec 35) ∧ (certRowBV ⟨108, by decide⟩).2 = (16 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨108, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4980253088 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (8 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4980253088 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (8 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨109, by decide⟩).1 = (4980253088 : BitVec 35) ∧ (certRowBV ⟨109, by decide⟩).2 = (8 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨109, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4857271941 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (28 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4857271941 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (28 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨110, by decide⟩).1 = (4857271941 : BitVec 35) ∧ (certRowBV ⟨110, by decide⟩).2 = (28 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨110, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5008266885 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (4 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5008266885 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (4 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨111, by decide⟩).1 = (5008266885 : BitVec 35) ∧ (certRowBV ⟨111, by decide⟩).2 = (4 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨111, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4590933573 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (8 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4590933573 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (8 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨112, by decide⟩).1 = (4590933573 : BitVec 35) ∧ (certRowBV ⟨112, by decide⟩).2 = (8 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨112, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (2258900549 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (16 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (2258900549 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (16 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨113, by decide⟩).1 = (2258900549 : BitVec 35) ∧ (certRowBV ⟨113, by decide⟩).2 = (16 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨113, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (8937281030 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (4 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (8937281030 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (4 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨114, by decide⟩).1 = (8937281030 : BitVec 35) ∧ (certRowBV ⟨114, by decide⟩).2 = (4 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨114, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (2226394630 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (28 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (2226394630 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (28 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨115, by decide⟩).1 = (2226394630 : BitVec 35) ∧ (certRowBV ⟨115, by decide⟩).2 = (28 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨115, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4857271834 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (28 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4857271834 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (28 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨116, by decide⟩).1 = (4857271834 : BitVec 35) ∧ (certRowBV ⟨116, by decide⟩).2 = (28 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨116, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5008266778 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (4 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5008266778 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (4 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨117, by decide⟩).1 = (5008266778 : BitVec 35) ∧ (certRowBV ⟨117, by decide⟩).2 = (4 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨117, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (9203619378 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (16 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (9203619378 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (16 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨118, by decide⟩).1 = (9203619378 : BitVec 35) ∧ (certRowBV ⟨118, by decide⟩).2 = (16 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨118, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4975760946 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (8 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4975760946 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (8 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨119, by decide⟩).1 = (4975760946 : BitVec 35) ∧ (certRowBV ⟨119, by decide⟩).2 = (8 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨119, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5654022789 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (14 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5654022789 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (14 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨120, by decide⟩).1 = (5654022789 : BitVec 35) ∧ (certRowBV ⟨120, by decide⟩).2 = (14 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨120, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26323552901 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (22 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26323552901 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (22 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨121, by decide⟩).1 = (26323552901 : BitVec 35) ∧ (certRowBV ⟨121, by decide⟩).2 = (22 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨121, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3321989765 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (22 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3321989765 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (22 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨122, by decide⟩).1 = (3321989765 : BitVec 35) ∧ (certRowBV ⟨122, by decide⟩).2 = (22 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨122, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26057214533 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (2 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26057214533 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (2 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨123, by decide⟩).1 = (26057214533 : BitVec 35) ∧ (certRowBV ⟨123, by decide⟩).2 = (2 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨123, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19346328133 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (26 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19346328133 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (26 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨124, by decide⟩).1 = (19346328133 : BitVec 35) ∧ (certRowBV ⟨124, by decide⟩).2 = (26 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨124, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19497323077 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (2 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19497323077 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (2 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨125, by decide⟩).1 = (19497323077 : BitVec 35) ∧ (certRowBV ⟨125, by decide⟩).2 = (2 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨125, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19464817158 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (14 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19464817158 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (14 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨126, by decide⟩).1 = (19464817158 : BitVec 35) ∧ (certRowBV ⟨126, by decide⟩).2 = (14 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨126, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5654022682 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (14 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5654022682 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (14 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨127, by decide⟩).1 = (5654022682 : BitVec 35) ∧ (certRowBV ⟨127, by decide⟩).2 = (14 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨127, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26323552794 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (22 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26323552794 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (22 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨128, by decide⟩).1 = (26323552794 : BitVec 35) ∧ (certRowBV ⟨128, by decide⟩).2 = (22 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨128, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3321989658 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (22 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3321989658 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (22 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨129, by decide⟩).1 = (3321989658 : BitVec 35) ∧ (certRowBV ⟨129, by decide⟩).2 = (22 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨129, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (10000370226 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (2 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (10000370226 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (2 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨130, by decide⟩).1 = (10000370226 : BitVec 35) ∧ (certRowBV ⟨130, by decide⟩).2 = (2 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨130, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3289483826 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (26 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3289483826 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (26 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨131, by decide⟩).1 = (3289483826 : BitVec 35) ∧ (certRowBV ⟨131, by decide⟩).2 = (26 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨131, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26442041906 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (2 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26442041906 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (2 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨132, by decide⟩).1 = (26442041906 : BitVec 35) ∧ (certRowBV ⟨132, by decide⟩).2 = (2 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨132, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4861233825 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (26 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4861233825 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (26 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨133, by decide⟩).1 = (4861233825 : BitVec 35) ∧ (certRowBV ⟨133, by decide⟩).2 = (26 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨133, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5012228769 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (2 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5012228769 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (2 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨134, by decide⟩).1 = (5012228769 : BitVec 35) ∧ (certRowBV ⟨134, by decide⟩).2 = (2 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨134, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (4594895370 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (14 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (4594895370 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (14 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨135, by decide⟩).1 = (4594895370 : BitVec 35) ∧ (certRowBV ⟨135, by decide⟩).2 = (14 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨135, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (2262862346 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (22 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (2262862346 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (22 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨136, by decide⟩).1 = (2262862346 : BitVec 35) ∧ (certRowBV ⟨136, by decide⟩).2 = (22 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨136, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (8941242914 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (2 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (8941242914 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (2 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨137, by decide⟩).1 = (8941242914 : BitVec 35) ∧ (certRowBV ⟨137, by decide⟩).2 = (2 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨137, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (2230356514 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (26 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (2230356514 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (26 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨138, by decide⟩).1 = (2230356514 : BitVec 35) ∧ (certRowBV ⟨138, by decide⟩).2 = (26 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨138, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (5658139297 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (8 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (5658139297 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (8 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨139, by decide⟩).1 = (5658139297 : BitVec 35) ∧ (certRowBV ⟨139, by decide⟩).2 = (8 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨139, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26327669409 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (16 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26327669409 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (16 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨140, by decide⟩).1 = (26327669409 : BitVec 35) ∧ (certRowBV ⟨140, by decide⟩).2 = (16 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨140, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (3326106273 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (16 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (3326106273 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (16 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨141, by decide⟩).1 = (3326106273 : BitVec 35) ∧ (certRowBV ⟨141, by decide⟩).2 = (16 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨141, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (26061330954 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (4 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (26061330954 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (4 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨142, by decide⟩).1 = (26061330954 : BitVec 35) ∧ (certRowBV ⟨142, by decide⟩).2 = (4 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨142, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19350444554 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (28 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19350444554 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (28 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨143, by decide⟩).1 = (19350444554 : BitVec 35) ∧ (certRowBV ⟨143, by decide⟩).2 = (28 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨143, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19501439498 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (4 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19501439498 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (4 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨144, by decide⟩).1 = (19501439498 : BitVec 35) ∧ (certRowBV ⟨144, by decide⟩).2 = (4 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨144, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩
  · have hb : (b == (19468933666 : BitVec 35)) = true := (Bool.and_eq_true_iff.mp h).1
    have hm : (m == (8 : BitVec 5)) = true := (Bool.and_eq_true_iff.mp h).2
    have hb' : b = (19468933666 : BitVec 35) := beq_iff_eq.mp hb
    have hm' : m = (8 : BitVec 5) := beq_iff_eq.mp hm
    have hrow : (certRowBV ⟨145, by decide⟩).1 = (19468933666 : BitVec 35) ∧ (certRowBV ⟨145, by decide⟩).2 = (8 : BitVec 5) := by
      decide +kernel
    exact ⟨⟨145, by decide⟩, hrow.1.trans hb'.symm, hrow.2.trans hm'.symm⟩



theorem c5b_u64Low35_bit_readback (x : UInt64) (i : Fin 35) :
    ((u64Low35 x &&& ((1 : BitVec 35) <<< i.val)) != 0) =
      (((x >>> i.val.toUInt64) &&& 1) != 0) := by
  have single : forall (a k : Nat), (a &&& 2 ^ k ≠ 0 ↔ a.testBit k = true) := by
    intro a k
    constructor
    · intro hne
      by_cases hTb : a.testBit k = true
      · exact hTb
      · exfalso
        apply hne
        have hFalse : a.testBit k = false := Bool.eq_false_iff.mpr hTb
        apply Nat.eq_of_testBit_eq
        intro j
        have h : (a &&& 2 ^ k).testBit j = (a.testBit j && (2 ^ k).testBit j) := Nat.testBit_and _ _ _
        rw [h, Nat.testBit_two_pow]
        by_cases hkj : k = j
        · subst hkj
          simp [hFalse]
        · simp [hkj]
    · intro hTrue hEq
      have h0 : ((a &&& 2 ^ k).testBit k = false) := by rw [hEq]; simp
      have h : ((a &&& 2 ^ k).testBit k = (a.testBit k && (2 ^ k).testBit k)) := Nat.testBit_and _ _ _
      rw [h, Nat.testBit_two_pow] at h0
      simp [hTrue] at h0
  have hlow : (u64Low35 x).toNat = x.toNat % 2 ^ 35 := by
    simp [u64Low35, BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
  have h1bv : (1 : BitVec 35).toNat = 1 := by simp
  have hmask : (((1 : BitVec 35) <<< i.val).toNat = 2 ^ i.val) := by
    have hShift : (((1 : BitVec 35) <<< i.val).toNat = (1 <<< i.val) % 2 ^ 35) := by
      rw [BitVec.toNat_shiftLeft, h1bv]
    rw [hShift]
    have hpow : (1 <<< i.val) = 2 ^ i.val := by simp [Nat.shiftLeft_eq]
    rw [hpow]
    apply Nat.mod_eq_of_lt
    exact Nat.pow_lt_pow_right (by decide) i.isLt
  have hleftNat : ((u64Low35 x &&& ((1 : BitVec 35) <<< i.val)).toNat = (x.toNat % 2 ^ 35) &&& 2 ^ i.val) := by
    rw [BitVec.toNat_and, hlow, hmask]
  have hShiftNat : (i.val.toUInt64).toNat = i.val := by
    have h : (i.val.toUInt64).toNat = i.val % 2 ^ 64 := by simp [Nat.toUInt64_eq]
    rw [h]
    apply Nat.mod_eq_of_lt
    have hk : i.val < 35 := i.isLt
    have h35 : (35 : Nat) < 2 ^ 64 := by decide
    omega
  have h1u : (1 : UInt64).toNat = 1 := by decide
  have hShift : (x >>> i.val.toUInt64).toNat = x.toNat >>> i.val := by
    rw [UInt64.toNat_shiftRight, hShiftNat]
    have hmod : i.val % 64 = i.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  have hrightNat : (((x >>> i.val.toUInt64) &&& 1).toNat = (x.toNat >>> i.val) &&& 1) := by
    rw [UInt64.toNat_and, hShift, h1u]
  have hleftNe : ((u64Low35 x &&& ((1 : BitVec 35) <<< i.val)) ≠ 0 ↔ (u64Low35 x &&& ((1 : BitVec 35) <<< i.val)).toNat ≠ 0) := by
    constructor
    · intro h h0
      apply h
      have hz : (0 : BitVec 35).toNat = 0 := by simp
      have hEq : (u64Low35 x &&& ((1 : BitVec 35) <<< i.val)).toNat = (0 : BitVec 35).toNat := by rw [h0, hz]
      exact BitVec.eq_of_toNat_eq hEq
    · intro h hEq
      apply h
      have hz : (0 : BitVec 35).toNat = 0 := by simp
      rw [hEq, hz]
  have hrightNe : ((((x >>> i.val.toUInt64) &&& 1)) ≠ 0 ↔ (((x >>> i.val.toUInt64) &&& 1)).toNat ≠ 0) := by
    constructor
    · intro h h0
      apply h
      have hEq : ((x >>> i.val.toUInt64) &&& 1).toNat = (0 : UInt64).toNat := by simp [h0]
      exact (UInt64.toNat_inj.mp hEq)
    · intro h hEq
      apply h
      rw [hEq]
      rfl
  have hleftIff : ((((u64Low35 x &&& ((1 : BitVec 35) <<< i.val)) != 0) = true) ↔ (x.toNat.testBit i.val = true)) := by
    rw [bne_iff_ne, hleftNe, hleftNat]
    have hmod : ((x.toNat % 2 ^ 35).testBit i.val = x.toNat.testBit i.val) := by
      have h : (x.toNat % 2 ^ 35).testBit i.val = (decide (i.val < 35) && x.toNat.testBit i.val) := Nat.testBit_mod_two_pow _ _ _
      rw [h]
      have hi : decide (i.val < 35) = true := decide_eq_true i.isLt
      rw [hi, Bool.true_and]
    have hiff : (((x.toNat % 2 ^ 35) &&& 2 ^ i.val ≠ 0) ↔ ((x.toNat % 2 ^ 35).testBit i.val = true)) := by
      exact single _ _
    rw [hiff, hmod]
  have hrightIff : (((((x >>> i.val.toUInt64) &&& 1) != 0) = true) ↔ (x.toNat.testBit i.val = true)) := by
    rw [bne_iff_ne, hrightNe, hrightNat]
    have hiff : ((((x.toNat >>> i.val) &&& 1) ≠ 0) ↔ ((x.toNat >>> i.val).testBit 0 = true)) := by
      have h1pow : (1 : Nat) = 2 ^ 0 := by simp
      rw [h1pow]
      exact single _ _
    rw [hiff]
    have hshr : ((x.toNat >>> i.val).testBit 0 = x.toNat.testBit (i.val + 0)) := Nat.testBit_shiftRight _
    rw [hshr, Nat.add_zero]
  apply (Bool.eq_iff_iff).mpr
  rw [hleftIff, hrightIff]



theorem c5b_u32Low5_bit_readback (x : UInt32) (i : Fin 5) :
    ((u32Low5 x &&& ((1 : BitVec 5) <<< i.val)) != 0) =
      (((x >>> i.val.toUInt32) &&& 1) != 0) := by
  have hi : i.val < 5 := i.isLt
  have h32 : (32 : Nat) = 2 ^ 5 := rfl
  have hU32round : (i.val.toUInt32).toNat = i.val := by
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.reducePow]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hU32mod : (i.val.toUInt32).toNat % 32 = i.val := by
    rw [hU32round, Nat.mod_eq_of_lt (by omega)]
  have hOneU32 : (1 : UInt32).toNat = 1 := rfl
  have hLowNat : (u32Low5 x).toNat = x.toNat % 32 := rfl
  have hMaskNat : (((1 : BitVec 5) <<< i.val)).toNat = 2 ^ i.val := by
    have h1 : BitVec.toNat (1 : BitVec 5) = 1 := rfl
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.one_mul]
    have hlt : 2 ^ i.val < 2 ^ 5 := Nat.pow_lt_pow_right (by decide) hi
    rw [Nat.mod_eq_of_lt hlt]
  have hLHSnat : (u32Low5 x &&& ((1 : BitVec 5) <<< i.val)).toNat
      = (x.toNat % 32) &&& (2 ^ i.val) := by
    rw [BitVec.toNat_and, hLowNat, hMaskNat]
  have hRHSnat : (((x >>> i.val.toUInt32) &&& 1)).toNat
      = (x.toNat >>> i.val) &&& 1 := by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, hU32mod, hOneU32]
  have hBV0 : (0 : BitVec 5).toNat = 0 := rfl
  have hU320 : (0 : UInt32).toNat = 0 := rfl
  have hLHSne : ((u32Low5 x &&& ((1 : BitVec 5) <<< i.val)) != 0)
      = ((((u32Low5 x &&& ((1 : BitVec 5) <<< i.val)).toNat) != 0)) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    constructor
    · intro hNe hCon
      apply hNe
      apply BitVec.eq_of_toNat_eq
      simp only [hCon]
      exact hBV0.symm
    · intro hNe hCon
      apply hNe
      rw [hCon, hBV0]
  have hRHSne : ((((x >>> i.val.toUInt32) &&& 1)) != 0)
      = (((((x >>> i.val.toUInt32) &&& 1)).toNat) != 0) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    constructor
    · intro hNe hCon
      apply hNe
      rw [← UInt32.toNat_inj, hCon, hU320]
    · intro hNe hCon
      apply hNe
      rw [hCon, hU320]
  rw [hLHSne, hRHSne, hLHSnat, hRHSnat]
  have hL : (((x.toNat % 32) &&& 2 ^ i.val) != 0)
      = ((x.toNat.testBit i.val)) := by
    rw [Bool.eq_iff_iff, bne_iff_ne]
    simp only [ne_eq]
    constructor
    · intro hNe
      cases hB : x.toNat.testBit i.val with
      | true => rfl
      | false =>
        exfalso
        apply hNe
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and, h32, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
        simp only [Nat.zero_testBit]
        by_cases hjk : j = i.val
        · subst hjk
          simp [hB, hi]
        · simp [Ne.symm hjk]
    · intro hT hEq
      have hEq32 : x.toNat % 32 = x.toNat % 2 ^ 5 := by rw [← h32]
      have hFalse : ((x.toNat % 32) &&& 2 ^ i.val).testBit i.val = false := by
        rw [hEq]
        exact Nat.zero_testBit i.val
      rw [Nat.testBit_and, hEq32, Nat.testBit_mod_two_pow,
        Nat.testBit_two_pow] at hFalse
      simp [hi, hT] at hFalse
  have hR : (((x.toNat >>> i.val) &&& 1) != 0)
      = ((x.toNat.testBit i.val)) := by
    rw [Bool.eq_iff_iff, bne_iff_ne]
    simp only [ne_eq]
    constructor
    · intro hNe
      cases hB : x.toNat.testBit i.val with
      | true => rfl
      | false =>
        exfalso
        apply hNe
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and, Nat.testBit_shiftRight]
        simp only [Nat.zero_testBit]
        have h1j : (1 : Nat).testBit j = decide (0 = j) := by
          have h : (1 : Nat) = 2 ^ 0 := rfl
          rw [h, Nat.testBit_two_pow]
        rw [h1j]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [decide_true]
          rw [Nat.add_zero, hB]
          rfl
        · simp [Ne.symm hj0]
    · intro hT hEq
      have hFalse : ((x.toNat >>> i.val) &&& 1).testBit 0 = false := by
        rw [hEq]
        exact Nat.zero_testBit 0
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero] at hFalse
      have h10 : (1 : Nat).testBit 0 = true := rfl
      rw [h10, Bool.and_true, hT] at hFalse
      cases hFalse
  rw [hL, hR]

theorem c5c_bv_valid_exact_uint_extract
    (bits : UInt64) (mask : UInt32)
    (hbits : bits >>> 35 = 0) (hmask : mask >>> 5 = 0)
    (hvalid : bvValid0 (u64Low35 bits) (u32Low5 mask) = true) :
    exists i : Fin 146,
      And (certMatchingEdgeBits.getD i.val 0 = bits)
        (certMatchingMasks.getD i.val 0 = mask) := by
  have hrows := bv_rows146_complete _ _ hvalid
  exact Exists.elim
    (c5b_rows_extract (u64Low35 bits) (u32Low5 mask) hrows)
    (fun i hi => Exists.intro i
      (certRowBV_exactUInt bits mask i hbits hmask hi.1 hi.2))



end SnarkBounds.CC5MatchingReadback
