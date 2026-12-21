module

public import Cubic.Matching.External.Edmonds
public import SnarkBounds.CC5Construction
public import SnarkBounds.CC5CostReflection
public import SnarkBounds.CC5MatchingBase
public import SnarkBounds.CC5PoleValid
public import SnarkBounds.CC5Popcount
public import SnarkBounds.CC5TransferTables

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph

namespace CC5CutAuto

/-- Shift-and-mask of one bit, as a natural number. -/
theorem uint64_shift_and_one_toNat (w : UInt64) (k : Nat) (hk : k < 64) :
    ((w >>> k.toUInt64) &&& (1 : UInt64)).toNat = w.toNat >>> k % 2 := by
  have hk' : (k.toUInt64).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hk', Nat.mod_eq_of_lt hk]
  rw [show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]

/-- Membership in the selected-index set is a bit test. -/
theorem c5fBitsIdx_mem_testBit (w : UInt64) (k : Fin 35) :
    k ∈ c5fBitsIdx w ↔ w.toNat.testBit k.val := by
  rw [c5fBitsIdx_mem_iff, Nat.testBit_eq_decide_div_mod_eq]
  have hk : k.val < 64 := by have := k.isLt; omega
  have h := uint64_shift_and_one_toNat w k.val hk
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    have h2 : ((w >>> k.val.toUInt64) &&& (1 : UInt64)).toNat ≠ 0 := by
      intro h0
      exact hne (UInt64.toNat_inj.mp (by rw [h0]; rfl))
    rw [h, Nat.shiftRight_eq_div_pow] at h2
    simp only [decide_eq_true_eq]
    omega
  · intro hb hz
    have h2 : ((w >>> k.val.toUInt64) &&& (1 : UInt64)).toNat = 0 := by
      rw [hz]; rfl
    rw [h, Nat.shiftRight_eq_div_pow] at h2
    simp only [decide_eq_true_eq] at hb
    omega

/-- Bits of a union of words are the union of the bit sets. -/
theorem c5fBitsIdx_or (a b : UInt64) :
    c5fBitsIdx (a ||| b) = c5fBitsIdx a ∪ c5fBitsIdx b := by
  ext k
  simp only [Finset.mem_union, c5fBitsIdx_mem_testBit, UInt64.toNat_or, Nat.testBit_or,
    Bool.or_eq_true]

/-- Popcount as a sum of bit tests over the first `k` positions. -/
theorem popcountFuel_eq_sum (k n : Nat) :
    popcountFuel k n = ∑ i ∈ Finset.range k, if n.testBit i then 1 else 0 := by
  induction k generalizing n with
  | zero => simp [popcountFuel]
  | succ k ih =>
    rw [Finset.sum_range_succ', popcountFuel_succ, ih]
    have h0 : (if n.testBit 0 then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h <;> simp [h]
    have hs : ∀ i, n.testBit (i + 1) = (n / 2).testBit i := fun i => Nat.testBit_succ n i
    simp only [hs]
    rw [h0]
    generalize (∑ i ∈ Finset.range k, if (n / 2).testBit i then 1 else 0) = S
    omega

/-- The selected-index set of a word has exactly `popcountFuel 35` elements. -/
theorem c5fBitsIdx_card (w : UInt64) :
    (c5fBitsIdx w).card = popcountFuel 35 w.toNat := by
  have key : ∀ k : Fin 35, ((((w >>> k.val.toUInt64) &&& (1 : UInt64)) != 0) = true) ↔
      w.toNat.testBit k.val := fun k => by
    have h := c5fBitsIdx_mem_testBit w k
    rw [c5fBitsIdx_mem_iff] at h
    exact h
  rw [popcountFuel_eq_sum, c5fBitsIdx, Finset.card_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if w.toNat.testBit i then 1 else 0) 35]
  apply Finset.sum_congr rfl
  intro k _
  simp only [key]

/-- Finite certificate for the union of the three selected rows. -/
theorem c5gThree_row_union_card (i0 i1 i2 : Fin 146) :
    ((c5fBitsIdx (certMatchingEdgeBits.getD i0.val 0)) ∪
      ((c5fBitsIdx (certMatchingEdgeBits.getD i1.val 0)) ∪
        (c5fBitsIdx (certMatchingEdgeBits.getD i2.val 0)))).card =
      popcount64
        ((certMatchingEdgeBits.getD i0.val 0) |||
         (certMatchingEdgeBits.getD i1.val 0) |||
         (certMatchingEdgeBits.getD i2.val 0)) := by
  have hb : ∀ i : Fin 146, (certMatchingEdgeBits.getD i.val 0).toNat < 2 ^ 35 := by
    decide +kernel
  have hlt : ((certMatchingEdgeBits.getD i0.val 0) |||
      (certMatchingEdgeBits.getD i1.val 0) |||
      (certMatchingEdgeBits.getD i2.val 0)).toNat < 2 ^ 35 := by
    rw [UInt64.toNat_or, UInt64.toNat_or]
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (hb i0) (hb i1)) (hb i2)
  rw [popcount64_eq_fuel35 _ hlt, ← c5fBitsIdx_or, ← c5fBitsIdx_or, c5fBitsIdx_card,
    UInt64.or_assoc]

/-- The union of the three selected internal-edge sets lies inside the
35-edge internal set. -/
theorem c5g_sel_union_subset
    (n : Nat) (c : Fin (4 * n)) (side : CC5Side)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) :
    (pvSelSet n M0 c side) ∪
        ((pvSelSet n M1 c side) ∪ (pvSelSet n M2 c side)) ⊆
      cc5ColInternalEdges n c side := by
  rw [Finset.union_subset_iff, Finset.union_subset_iff]
  exact ⟨pvSelSet_internal n M0 c side,
    pvSelSet_internal n M1 c side, pvSelSet_internal n M2 c side⟩

end CC5CutAuto
end SnarkBounds