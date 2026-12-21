module

public import SnarkBounds.DefectRatio.CC6UnitSearch
public import SnarkBounds.DefectRatio.CC6UnitRows0
public import SnarkBounds.DefectRatio.CC6UnitRows1
public import SnarkBounds.DefectRatio.CC6UnitRows2
public import SnarkBounds.DefectRatio.CC6UnitRows3
public import SnarkBounds.DefectRatio.CC6UnitRows4
public import SnarkBounds.DefectRatio.CC6UnitRows5
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The 19-vertex unit inequality (`lem:cc6blocks` structural proof)

Assembles the six row-chunk verifications `CC6UnitRows0..5` to establish the 19-vertex
unit inequality and boundary parity identity for every triple `(a, b, c)` of perfect
matchings of `Z` (`Finset EdgeIndexU`).
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph Cubic.GraphData SnarkBounds.CC4SevenBits

def unitMask (S : Finset EdgeIndexU) : Nat :=
  natMask (fun i => if h : i < 32 then decide (⟨i, h⟩ ∈ S) else false) 32

theorem unitMask_lt (S : Finset EdgeIndexU) : unitMask S < 2 ^ 32 :=
  natMask_lt _ 32

theorem testBit_unitMask (S : Finset EdgeIndexU) (i : EdgeIndexU) :
    (unitMask S).testBit i.val = decide (i ∈ S) := by
  rw [unitMask, testBit_natMask]
  simp [i.isLt]

private def uRowFinset (row : Nat × Nat × Nat) : Finset EdgeIndexU :=
  {Fin.ofNat 32 row.1, Fin.ofNat 32 row.2.1, Fin.ofNat 32 row.2.2}

private theorem unit_incident_row (v : Fin 19) (i : EdgeIndexU) :
    unitIncidentB v i = decide (i ∈ uRowFinset (unitIncidence.getD v.val (0, 0, 0))) := by
  have h : (List.finRange 19).all (fun v => (List.finRange 32).all fun i =>
      unitIncidentB v i == decide (i ∈ uRowFinset (unitIncidence.getD v.val (0, 0, 0)))) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h v (List.mem_finRange v)) i (List.mem_finRange i))

private theorem unitIncidence_valid :
    (List.finRange 19).all (fun v =>
      let r := unitIncidence.getD v.val (0, 0, 0)
      decide (r.1 < 32 ∧ r.2.1 < 32 ∧ r.2.2 < 32 ∧ r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2)) = true := by
  decide +kernel

theorem unit_matching_sound (M : Finset EdgeIndexU) (hM : IsPerfectMatchingU M) :
    unitMask M ∈ unitWords := by
  apply mem_levelsFrom_of_valid unitConstraints (unitMask M) 32 (unitMask_lt M)
  intro c hc
  obtain ⟨⟨i, j, k⟩, hr, rfl⟩ := List.mem_map.mp hc
  obtain ⟨v, hv, hget⟩ := List.mem_iff_getElem.mp hr
  have hv19 : v < 19 := by simpa [unitIncidence] using hv
  let vertex : Fin 19 := ⟨v, hv19⟩
  have hrow : unitIncidence.getD vertex.val (0, 0, 0) = (i, j, k) := by
    simp only [List.getD_eq_getElem?_getD, vertex, List.getElem?_eq_getElem hv, hget, Option.getD_some]
  have hval := of_decide_eq_true (List.all_eq_true.mp unitIncidence_valid vertex (List.mem_finRange vertex))
  rw [hrow] at hval
  obtain ⟨hi, hj, hk, hij, hik, hjk⟩ := hval
  let a : EdgeIndexU := ⟨i, hi⟩
  let b : EdgeIndexU := ⟨j, hj⟩
  let d : EdgeIndexU := ⟨k, hk⟩
  have hab : a ≠ b := fun h => hij (congrArg Fin.val h)
  have had : a ≠ d := fun h => hik (congrArg Fin.val h)
  have hbd : b ≠ d := fun h => hjk (congrArg Fin.val h)
  have hactual : M.filter (fun idx => unitIncidentB vertex idx = true) =
      ({a, b, d} : Finset EdgeIndexU).filter (fun idx => idx ∈ M) := by
    ext idx
    have ha' : Fin.ofNat 32 i = a := Fin.ext (Nat.mod_eq_of_lt hi)
    have hb' : Fin.ofNat 32 j = b := Fin.ext (Nat.mod_eq_of_lt hj)
    have hd' : Fin.ofNat 32 k = d := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [Finset.mem_filter, Finset.mem_filter, unit_incident_row, hrow, uRowFinset, ha', hb', hd']
    rw [decide_eq_true_eq]
    exact and_comm
  have hcard := hM vertex
  rw [hactual] at hcard
  have ha0 : (unitMask M).testBit i = decide (a ∈ M) := testBit_unitMask M a
  have hb0 : (unitMask M).testBit j = decide (b ∈ M) := testBit_unitMask M b
  have hd0 : (unitMask M).testBit k = decide (d ∈ M) := testBit_unitMask M d
  by_cases haM : a ∈ M <;> by_cases hbM : b ∈ M <;> by_cases hdM : d ∈ M <;>
    simp [consB, cntB, ha0, hb0, hd0, haM, hbM, hdM, hab, had, hbd, Finset.card_filter] at hcard ⊢

private theorem uAllRows : ∀ i, i < 165 → checkRowU i = true := by
  intro i hi
  by_cases h0 : i < 15
  · exact uRows0 i (Nat.zero_le _) h0
  · by_cases h1 : i < 32
    · exact uRows1 i (by omega) h1
    · by_cases h2 : i < 52
      · exact uRows2 i (by omega) h2
      · by_cases h3 : i < 76
        · exact uRows3 i (by omega) h3
        · by_cases h4 : i < 108
          · exact uRows4 i (by omega) h4
          · exact uRows5 i (by omega) hi

theorem unitWords_bound_all :
    ∀ x ∈ unitWords, ∀ y ∈ unitWords, ∀ z ∈ unitWords, ok3U x y z = true :=
  ok3U_all_of_rows uAllRows

/-- Number of counted edges (`0..24` internal and `28..31` base/leaving) uncovered by `(a, b, c)`. -/
def unitUncov (a b c : Finset EdgeIndexU) : Nat :=
  29 - (univ.filter fun i : EdgeIndexU => (i.val < 25 ∨ 28 ≤ i.val) ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)).card

/-- Finset-level entering/leaving connector parities and potential `h`. -/
def unitOddInFin (M : Finset EdgeIndexU) : Nat :=
  ((if (25 : EdgeIndexU) ∈ M then 1 else 0) +
   (if (26 : EdgeIndexU) ∈ M then 1 else 0) +
   (if (27 : EdgeIndexU) ∈ M then 1 else 0)) % 2

def unitOnFFin (M : Finset EdgeIndexU) : Nat :=
  if (28 : EdgeIndexU) ∈ M then 1 else 0

def unitOddOutFin (M : Finset EdgeIndexU) : Nat :=
  ((if (29 : EdgeIndexU) ∈ M then 1 else 0) +
   (if (30 : EdgeIndexU) ∈ M then 1 else 0) +
   (if (31 : EdgeIndexU) ∈ M then 1 else 0)) % 2

def unitEdgeCard (a b c : Finset EdgeIndexU) (i : EdgeIndexU) : Nat :=
  (if i ∈ a then 1 else 0) + (if i ∈ b then 1 else 0) + (if i ∈ c then 1 else 0)

/-- Finset-level connector potential `h(i0, i1, i2)`: `1` iff all 3 edges are singletons with a repeat. -/
def unitHFin (a b c : Finset EdgeIndexU) (i0 i1 i2 : EdgeIndexU) : Nat :=
  if unitEdgeCard a b c i0 = 1 ∧ unitEdgeCard a b c i1 = 1 ∧ unitEdgeCard a b c i2 = 1 ∧
      (¬ (i0 ∈ a ∨ i1 ∈ a ∨ i2 ∈ a) ∨ ¬ (i0 ∈ b ∨ i1 ∈ b ∨ i2 ∈ b) ∨ ¬ (i0 ∈ c ∨ i1 ∈ c ∨ i2 ∈ c))
  then 1 else 0

def unitProperFin (a b c : Finset EdgeIndexU) : Prop :=
  unitOddInFin a + unitOnFFin a + unitOddOutFin a = 1 ∧
  unitOddInFin b + unitOnFFin b + unitOddOutFin b = 1 ∧
  unitOddInFin c + unitOnFFin c + unitOddOutFin c = 1 ∧
  unitOddOutFin a + unitOddOutFin b + unitOddOutFin c = 1 ∧
  unitOnFFin a + unitOnFFin b + unitOnFFin c = 1

instance (a b c : Finset EdgeIndexU) : Decidable (unitProperFin a b c) := by
  unfold unitProperFin; infer_instance

private theorem unitCov_mask_eq (p : EdgeIndexU → Bool) (u : Nat) (hp : ∀ i : EdgeIndexU, u.testBit i.val = p i) :
    unitCov u = (univ.filter fun i : EdgeIndexU => (i.val < 25 ∨ 28 ≤ i.val) ∧ p i = true).card := by
  unfold unitCov
  rw [pc8_spec _ (Nat.and_lt_two_pow _ (by decide : 255 < 2 ^ 8)),
    pc8_spec _ (Nat.and_lt_two_pow _ (by decide : 255 < 2 ^ 8)),
    pc8_spec _ (Nat.and_lt_two_pow _ (by decide : 255 < 2 ^ 8)),
    pc8_spec _ (Nat.or_lt_two_pow
      (Nat.and_lt_two_pow _ (by decide : 1 < 2 ^ 8))
      (Nat.and_lt_two_pow _ (by decide : 30 < 2 ^ 8))),
    popcountFuel_eq_sum, popcountFuel_eq_sum, popcountFuel_eq_sum, popcountFuel_eq_sum]
  have hb0 (k : Nat) (hk : k < 8) :
      ((u &&& 255).testBit k) = p ⟨k, by omega⟩ := by
    rw [Nat.testBit_and, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp [hk, hp ⟨k, by omega⟩]
  have hb1 (k : Nat) (hk : k < 8) :
      (((u >>> 8) &&& 255).testBit k) = p ⟨8 + k, by omega⟩ := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, show (255 : Nat) = 2 ^ 8 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]
    simp [hk, hp ⟨8 + k, by omega⟩]
  have hb2 (k : Nat) (hk : k < 8) :
      (((u >>> 16) &&& 255).testBit k) = p ⟨16 + k, by omega⟩ := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, show (255 : Nat) = 2 ^ 8 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]
    simp [hk, hp ⟨16 + k, by omega⟩]
  have hs0 : ∑ k ∈ range 8, (if (u &&& 255).testBit k then 1 else 0) =
      ∑ k ∈ range 8, (if h : k < 8 then if p ⟨k, by omega⟩ = true then 1 else 0 else 0) :=
    Finset.sum_congr rfl fun k hk => by
      have hk8 := Finset.mem_range.mp hk
      simp only [hb0 k hk8, hk8, ↓reduceDIte]
  have hs1 : ∑ k ∈ range 8, (if ((u >>> 8) &&& 255).testBit k then 1 else 0) =
      ∑ k ∈ range 8, (if h : k < 8 then if p ⟨8 + k, by omega⟩ = true then 1 else 0 else 0) :=
    Finset.sum_congr rfl fun k hk => by
      have hk8 := Finset.mem_range.mp hk
      simp only [hb1 k hk8, hk8, ↓reduceDIte]
  have hs2 : ∑ k ∈ range 8, (if ((u >>> 16) &&& 255).testBit k then 1 else 0) =
      ∑ k ∈ range 8, (if h : k < 8 then if p ⟨16 + k, by omega⟩ = true then 1 else 0 else 0) :=
    Finset.sum_congr rfl fun k hk => by
      have hk8 := Finset.mem_range.mp hk
      simp only [hb2 k hk8, hk8, ↓reduceDIte]
  have hs3 : ∑ k ∈ range 8, (if (((u >>> 24) &&& 1) ||| ((u >>> 27) &&& 30)).testBit k then 1 else 0) =
      (if p 24 = true then 1 else 0) + (if p 28 = true then 1 else 0) +
      (if p 29 = true then 1 else 0) + (if p 30 = true then 1 else 0) +
      (if p 31 = true then 1 else 0) := by
    have ht1 : ∀ k : Fin 8, Nat.testBit 1 k.val = decide (k.val = 0) := fun k => by fin_cases k <;> decide
    have ht30 : ∀ k : Fin 8, Nat.testBit 30 k.val = decide (1 ≤ k.val ∧ k.val ≤ 4) := fun k => by fin_cases k <;> decide
    have hu24 : u.testBit 24 = p 24 := by simpa using hp 24
    have hu28 : u.testBit 28 = p 28 := by simpa using hp 28
    have hu29 : u.testBit 29 = p 29 := by simpa using hp 29
    have hu30 : u.testBit 30 = p 30 := by simpa using hp 30
    have hu31 : u.testBit 31 = p 31 := by simpa using hp 31
    rw [← Fin.sum_univ_eq_sum_range]
    have hsplit : ∑ k : Fin 8, (if (((u >>> 24) &&& 1) ||| ((u >>> 27) &&& 30)).testBit k.val then 1 else 0) =
        ∑ k : Fin 8,
          (if (decide (k.val = 0) && u.testBit (24 + k.val)) ||
              (decide (1 ≤ k.val ∧ k.val ≤ 4) && u.testBit (27 + k.val)) then 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_shiftRight, ht1 k, ht30 k, Bool.and_comm (u.testBit _),
        Bool.and_comm (u.testBit _)]
    rw [hsplit, Fin.sum_univ_eq_sum_range (fun k =>
      if (decide (k = 0) && u.testBit (24 + k)) ||
          (decide (1 ≤ k ∧ k ≤ 4) && u.testBit (27 + k)) then 1 else 0) 8]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
      hu24, hu28, hu29, hu30, hu31]
    norm_num
  rw [hs0, hs1, hs2, hs3]
  have hRHS : (univ.filter fun i : EdgeIndexU => (i.val < 25 ∨ 28 ≤ i.val) ∧ p i = true).card =
      ∑ i : EdgeIndexU, if (i.val < 25 ∨ 28 ≤ i.val) ∧ p i = true then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hRHS]
  have h88 : ∑ i : EdgeIndexU, (if (i.val < 25 ∨ 28 ≤ i.val) ∧ p i = true then 1 else 0) =
      (∑ k ∈ range 8, (if h : k < 8 then if p ⟨k, by omega⟩ = true then 1 else 0 else 0)) +
      (∑ k ∈ range 8, (if h : k < 8 then if p ⟨8 + k, by omega⟩ = true then 1 else 0 else 0)) +
      (∑ k ∈ range 8, (if h : k < 8 then if p ⟨16 + k, by omega⟩ = true then 1 else 0 else 0)) +
      ((if p 24 = true then 1 else 0) + (if p 28 = true then 1 else 0) +
       (if p 29 = true then 1 else 0) + (if p 30 = true then 1 else 0) +
       (if p 31 = true then 1 else 0)) := by
    have hLHS : ∑ i : EdgeIndexU, (if (i.val < 25 ∨ 28 ≤ i.val) ∧ p i = true then 1 else 0) =
        ∑ i : EdgeIndexU, if (i.val < 25 ∨ 28 ≤ i.val) ∧
          (if h : i.val < 32 then p ⟨i.val, h⟩ else false) = true then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_; simp [i.isLt]
    rw [hLHS, Fin.sum_univ_eq_sum_range (fun k => if (k < 25 ∨ 28 ≤ k) ∧
        (if h : k < 32 then p ⟨k, h⟩ else false) = true then 1 else 0) 32]
    · nth_rw 1 [show (32 : Nat) = 8 + 24 by decide]
      rw [Finset.sum_range_add]
      nth_rw 1 [show (24 : Nat) = 8 + 16 by decide]
      rw [Finset.sum_range_add]
      nth_rw 1 [show (16 : Nat) = 8 + 8 by decide]
      rw [Finset.sum_range_add]
      have ha : ∑ x ∈ range 8, (if (x < 25 ∨ 28 ≤ x) ∧
          (if h : x < 32 then p ⟨x, h⟩ else false) = true then 1 else 0) =
          ∑ k ∈ range 8, (if h : k < 8 then if p ⟨k, by omega⟩ = true then 1 else 0 else 0) := by
        apply Finset.sum_congr rfl; intro k hk
        have hk8 := Finset.mem_range.mp hk
        simp [show k < 25 by omega, show k < 32 by omega, hk8]
      have hb : ∑ x ∈ range 8, (if (8 + x < 25 ∨ 28 ≤ 8 + x) ∧
          (if h : 8 + x < 32 then p ⟨8 + x, h⟩ else false) = true then 1 else 0) =
          ∑ k ∈ range 8, (if h : k < 8 then if p ⟨8 + k, by omega⟩ = true then 1 else 0 else 0) := by
        apply Finset.sum_congr rfl; intro k hk
        have hk8 := Finset.mem_range.mp hk
        simp [show 8 + k < 25 by omega, show 8 + k < 32 by omega, hk8]
      have hc : ∑ x ∈ range 8, (if (16 + x < 25 ∨ 28 ≤ 16 + x) ∧
          (if h : 16 + x < 32 then p ⟨16 + x, h⟩ else false) = true then 1 else 0) =
          ∑ k ∈ range 8, (if h : k < 8 then if p ⟨16 + k, by omega⟩ = true then 1 else 0 else 0) := by
        apply Finset.sum_congr rfl; intro k hk
        have hk8 := Finset.mem_range.mp hk
        simp [show 16 + k < 25 by omega, show 16 + k < 32 by omega, hk8]
      have hd : ∑ x ∈ range 8, (if (24 + x < 25 ∨ 28 ≤ 24 + x) ∧
          (if h : 24 + x < 32 then p ⟨24 + x, h⟩ else false) = true then 1 else 0) =
          (if p 24 = true then 1 else 0) + (if p 28 = true then 1 else 0) +
          (if p 29 = true then 1 else 0) + (if p 30 = true then 1 else 0) +
          (if p 31 = true then 1 else 0) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
        norm_num
      have har1 : ∀ x : Nat, 8 + (8 + x) = 16 + x := fun x => by omega
      have har2 : ∀ x : Nat, 8 + (16 + x) = 24 + x := fun x => by omega
      simp only [har1, har2]
      rw [ha, hb, hc, hd]
      omega
  omega

private theorem unitOddIn_mask (M : Finset EdgeIndexU) :
    unitOddIn (unitMask M) = unitOddInFin M := by
  unfold unitOddIn unitOddInFin
  rw [shiftRight_and_one_eq, shiftRight_and_one_eq, shiftRight_and_one_eq,
    show (unitMask M).testBit 25 = decide ((25 : EdgeIndexU) ∈ M) from testBit_unitMask M 25,
    show (unitMask M).testBit 26 = decide ((26 : EdgeIndexU) ∈ M) from testBit_unitMask M 26,
    show (unitMask M).testBit 27 = decide ((27 : EdgeIndexU) ∈ M) from testBit_unitMask M 27,
    Nat.and_one_is_mod]
  simp [decide_eq_true_eq]

private theorem unitOnF_mask (M : Finset EdgeIndexU) :
    unitOnF (unitMask M) = unitOnFFin M := by
  unfold unitOnF unitOnFFin
  rw [shiftRight_and_one_eq, show (unitMask M).testBit 28 = decide ((28 : EdgeIndexU) ∈ M) from testBit_unitMask M 28]
  simp [decide_eq_true_eq]

private theorem unitOddOut_mask (M : Finset EdgeIndexU) :
    unitOddOut (unitMask M) = unitOddOutFin M := by
  unfold unitOddOut unitOddOutFin
  rw [shiftRight_and_one_eq, shiftRight_and_one_eq, shiftRight_and_one_eq,
    show (unitMask M).testBit 29 = decide ((29 : EdgeIndexU) ∈ M) from testBit_unitMask M 29,
    show (unitMask M).testBit 30 = decide ((30 : EdgeIndexU) ∈ M) from testBit_unitMask M 30,
    show (unitMask M).testBit 31 = decide ((31 : EdgeIndexU) ∈ M) from testBit_unitMask M 31,
    Nat.and_one_is_mod]
  simp [decide_eq_true_eq]

private lemma and_seven_eq_zero_iff (m : Nat) :
    (m &&& 7) = 0 ↔ m.testBit 0 = false ∧ m.testBit 1 = false ∧ m.testBit 2 = false := by
  have hb0 : Nat.testBit 7 0 = true := by decide
  have hb1 : Nat.testBit 7 1 = true := by decide
  have hb2 : Nat.testBit 7 2 = true := by decide
  have h0 : (m &&& 7).testBit 0 = m.testBit 0 := by rw [Nat.testBit_and, hb0, Bool.and_true]
  have h1 : (m &&& 7).testBit 1 = m.testBit 1 := by rw [Nat.testBit_and, hb1, Bool.and_true]
  have h2 : (m &&& 7).testBit 2 = m.testBit 2 := by rw [Nat.testBit_and, hb2, Bool.and_true]
  constructor
  · intro h
    rw [h] at h0 h1 h2
    exact ⟨h0.symm, h1.symm, h2.symm⟩
  · rintro ⟨b0, b1, b2⟩
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 3
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp [b0, b1, b2]
    · have hlt : 7 < 2 ^ k :=
        lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      have h7 : (7 : Nat).testBit k = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
        decide
      simp [h7]

private theorem unitH3_25_mask (a b c : Finset EdgeIndexU) :
    unitHS (unitMask a) (unitMask b) (unitMask c) = unitHFin a b c 25 26 27 := by
  unfold unitHS unitHFin unitEdgeCard
  dsimp only
  have h25 : (unitMask a).testBit 25 = decide ((25 : EdgeIndexU) ∈ a) := testBit_unitMask a 25
  have h26 : (unitMask a).testBit 26 = decide ((26 : EdgeIndexU) ∈ a) := testBit_unitMask a 26
  have h27 : (unitMask a).testBit 27 = decide ((27 : EdgeIndexU) ∈ a) := testBit_unitMask a 27
  have h25b : (unitMask b).testBit 25 = decide ((25 : EdgeIndexU) ∈ b) := testBit_unitMask b 25
  have h26b : (unitMask b).testBit 26 = decide ((26 : EdgeIndexU) ∈ b) := testBit_unitMask b 26
  have h27b : (unitMask b).testBit 27 = decide ((27 : EdgeIndexU) ∈ b) := testBit_unitMask b 27
  have h25c : (unitMask c).testBit 25 = decide ((25 : EdgeIndexU) ∈ c) := testBit_unitMask c 25
  have h26c : (unitMask c).testBit 26 = decide ((26 : EdgeIndexU) ∈ c) := testBit_unitMask c 26
  have h27c : (unitMask c).testBit 27 = decide ((27 : EdgeIndexU) ∈ c) := testBit_unitMask c 27
  have ha7 : (((unitMask a >>> 25) &&& 7) = 0) ↔ ¬ ((25 : EdgeIndexU) ∈ a ∨ (26 : EdgeIndexU) ∈ a ∨ (27 : EdgeIndexU) ∈ a) := by
    rw [and_seven_eq_zero_iff, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    rw [show 25 + 0 = 25 from rfl, show 25 + 1 = 26 from rfl, show 25 + 2 = 27 from rfl, h25, h26, h27]
    simp only [decide_eq_false_iff_not, not_or]
  have hb7 : (((unitMask b >>> 25) &&& 7) = 0) ↔ ¬ ((25 : EdgeIndexU) ∈ b ∨ (26 : EdgeIndexU) ∈ b ∨ (27 : EdgeIndexU) ∈ b) := by
    rw [and_seven_eq_zero_iff, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    rw [show 25 + 0 = 25 from rfl, show 25 + 1 = 26 from rfl, show 25 + 2 = 27 from rfl, h25b, h26b, h27b]
    simp only [decide_eq_false_iff_not, not_or]
  have hc7 : (((unitMask c >>> 25) &&& 7) = 0) ↔ ¬ ((25 : EdgeIndexU) ∈ c ∨ (26 : EdgeIndexU) ∈ c ∨ (27 : EdgeIndexU) ∈ c) := by
    rw [and_seven_eq_zero_iff, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    rw [show 25 + 0 = 25 from rfl, show 25 + 1 = 26 from rfl, show 25 + 2 = 27 from rfl, h25c, h26c, h27c]
    simp only [decide_eq_false_iff_not, not_or]
  simp only [shiftRight_and_one_eq, h25, h26, h27, h25b, h26b, h27b, h25c, h26c, h27c,
    Nat.beq_eq, Bool.and_eq_true, Bool.or_eq_true, ha7, hb7, hc7, or_assoc, and_assoc, decide_eq_true_eq]

private theorem unitH3_29_mask (a b c : Finset EdgeIndexU) :
    unitHT (unitMask a) (unitMask b) (unitMask c) = unitHFin a b c 29 30 31 := by
  unfold unitHT unitHFin unitEdgeCard
  dsimp only
  have h29 : (unitMask a).testBit 29 = decide ((29 : EdgeIndexU) ∈ a) := testBit_unitMask a 29
  have h30 : (unitMask a).testBit 30 = decide ((30 : EdgeIndexU) ∈ a) := testBit_unitMask a 30
  have h31 : (unitMask a).testBit 31 = decide ((31 : EdgeIndexU) ∈ a) := testBit_unitMask a 31
  have h29b : (unitMask b).testBit 29 = decide ((29 : EdgeIndexU) ∈ b) := testBit_unitMask b 29
  have h30b : (unitMask b).testBit 30 = decide ((30 : EdgeIndexU) ∈ b) := testBit_unitMask b 30
  have h31b : (unitMask b).testBit 31 = decide ((31 : EdgeIndexU) ∈ b) := testBit_unitMask b 31
  have h29c : (unitMask c).testBit 29 = decide ((29 : EdgeIndexU) ∈ c) := testBit_unitMask c 29
  have h30c : (unitMask c).testBit 30 = decide ((30 : EdgeIndexU) ∈ c) := testBit_unitMask c 30
  have h31c : (unitMask c).testBit 31 = decide ((31 : EdgeIndexU) ∈ c) := testBit_unitMask c 31
  have ha7 : (((unitMask a >>> 29) &&& 7) = 0) ↔ ¬ ((29 : EdgeIndexU) ∈ a ∨ (30 : EdgeIndexU) ∈ a ∨ (31 : EdgeIndexU) ∈ a) := by
    rw [and_seven_eq_zero_iff, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    rw [show 29 + 0 = 29 from rfl, show 29 + 1 = 30 from rfl, show 29 + 2 = 31 from rfl, h29, h30, h31]
    simp only [decide_eq_false_iff_not, not_or]
  have hb7 : (((unitMask b >>> 29) &&& 7) = 0) ↔ ¬ ((29 : EdgeIndexU) ∈ b ∨ (30 : EdgeIndexU) ∈ b ∨ (31 : EdgeIndexU) ∈ b) := by
    rw [and_seven_eq_zero_iff, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    rw [show 29 + 0 = 29 from rfl, show 29 + 1 = 30 from rfl, show 29 + 2 = 31 from rfl, h29b, h30b, h31b]
    simp only [decide_eq_false_iff_not, not_or]
  have hc7 : (((unitMask c >>> 29) &&& 7) = 0) ↔ ¬ ((29 : EdgeIndexU) ∈ c ∨ (30 : EdgeIndexU) ∈ c ∨ (31 : EdgeIndexU) ∈ c) := by
    rw [and_seven_eq_zero_iff, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    rw [show 29 + 0 = 29 from rfl, show 29 + 1 = 30 from rfl, show 29 + 2 = 31 from rfl, h29c, h30c, h31c]
    simp only [decide_eq_false_iff_not, not_or]
  simp only [shiftRight_and_one_eq, h29, h30, h31, h29b, h30b, h31b, h29c, h30c, h31c,
    Nat.beq_eq, Bool.and_eq_true, Bool.or_eq_true, ha7, hb7, hc7, or_assoc, and_assoc, decide_eq_true_eq]

/-- Parity theorem for any perfect matching `M : Finset EdgeIndexU` of `Z`. -/
theorem unit_matching_parity (M : Finset EdgeIndexU) (hM : IsPerfectMatchingU M) :
    unitOddInFin M + unitOnFFin M + unitOddOutFin M = 1 ∨
      unitOddInFin M + unitOnFFin M + unitOddOutFin M = 3 := by
  have h := unitWords_parity (unitMask M) (unit_matching_sound M hM)
  rwa [unitOddIn_mask, unitOnF_mask, unitOddOut_mask] at h

/-- Main Finset-level 19-vertex unit inequality (`FINITE_ARGUMENTS.md` / `lem:cc6blocks`). -/
theorem unit_potential_bound (a b c : Finset EdgeIndexU)
    (ha : IsPerfectMatchingU a) (hb : IsPerfectMatchingU b) (hc : IsPerfectMatchingU c) :
    let k := unitOddOutFin a + unitOddOutFin b + unitOddOutFin c
    let absK1 := if 1 ≤ k then k - 1 else 1 - k
    (if unitProperFin a b c then absK1 else max absK1 1) + unitHFin a b c 25 26 27 ≤
      unitUncov a b c + unitHFin a b c 29 30 31 := by
  have hok := unitWords_bound_all (unitMask a) (unit_matching_sound a ha)
    (unitMask b) (unit_matching_sound b hb) (unitMask c) (unit_matching_sound c hc)
  have hu : (unitMask a ||| unitMask b ||| unitMask c) < 2 ^ 32 :=
    Nat.or_lt_two_pow (Nat.or_lt_two_pow (unitMask_lt a) (unitMask_lt b)) (unitMask_lt c)
  have hbit (i : EdgeIndexU) : (unitMask a ||| unitMask b ||| unitMask c).testBit i.val =
      decide (i ∈ a ∨ i ∈ b ∨ i ∈ c) := by
    simp only [Nat.testBit_or, testBit_unitMask]
    by_cases h1 : i ∈ a <;> by_cases h2 : i ∈ b <;> by_cases h3 : i ∈ c <;> simp [h1, h2, h3]
  have hcov : unitCov (unitMask a ||| unitMask b ||| unitMask c) =
      (univ.filter fun i : EdgeIndexU => (i.val < 25 ∨ 28 ≤ i.val) ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)).card := by
    simpa only [decide_eq_true_eq] using unitCov_mask_eq (fun i => decide (i ∈ a ∨ i ∈ b ∨ i ∈ c)) _ hbit
  have hcard29 : (univ.filter fun i : EdgeIndexU => (i.val < 25 ∨ 28 ≤ i.val) ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)).card ≤ 29 := by
    have hsub : univ.filter (fun i : EdgeIndexU => (i.val < 25 ∨ 28 ≤ i.val) ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)) ⊆
        univ.filter (fun i : EdgeIndexU => i.val < 25 ∨ 28 ≤ i.val) := by
      intro i hi; simp_all
    have h29 : (univ.filter fun i : EdgeIndexU => i.val < 25 ∨ 28 ≤ i.val).card = 29 := by decide
    exact (Finset.card_le_card hsub).trans (le_of_eq h29)
  have hprop : unitProperB (unitMask a) (unitMask b) (unitMask c) = decide (unitProperFin a b c) := by
    rw [Bool.eq_iff_iff]
    simp only [unitProperB, unitProperFin, unitOddIn_mask, unitOnF_mask, unitOddOut_mask,
      Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, and_assoc]
  have hk_eq : unitOddOut (unitMask a) + unitOddOut (unitMask b) + unitOddOut (unitMask c) =
      unitOddOutFin a + unitOddOutFin b + unitOddOutFin c := by
    rw [unitOddOut_mask, unitOddOut_mask, unitOddOut_mask]
  have hk_le : unitOddOutFin a + unitOddOutFin b + unitOddOutFin c ≤ 3 := by
    have ha1 : unitOddOutFin a ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    have hb1 : unitOddOutFin b ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    have hc1 : unitOddOutFin c ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    omega
  have hhs_le : unitHFin a b c 25 26 27 ≤ 1 := by
    unfold unitHFin; split_ifs <;> omega
  dsimp only
  unfold ok3U at hok
  dsimp only at hok
  rw [hcov, hk_eq, unitH3_25_mask, unitH3_29_mask, hprop] at hok
  unfold unitUncov
  by_cases h26 : ((univ.filter fun i : EdgeIndexU => (i.val < 25 ∨ 28 ≤ i.val) ∧ (i ∈ a ∨ i ∈ b ∨ i ∈ c)).card).ble 26 = true
  · have hble := Nat.ble_eq.mp h26
    split_ifs <;> omega
  · simp only [h26, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hok
    by_cases hp : unitProperFin a b c <;>
      by_cases h1 : 1 ≤ unitOddOutFin a + unitOddOutFin b + unitOddOutFin c <;>
      simp [hp, h1] at hok ⊢ <;> omega

end SnarkBounds.DefectRatio
