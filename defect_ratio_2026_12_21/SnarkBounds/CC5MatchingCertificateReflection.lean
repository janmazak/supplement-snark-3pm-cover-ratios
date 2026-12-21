module

public import SnarkBounds.CC5MatchingReadback
public import SnarkBounds.CC5PoleValid
public import SnarkBounds.CC5BitAtoms

@[expose] public section


/-!
# Semantic UInt/BitVec readback for the CC5 certificate

This module reflects the executable UInt validity predicate to the finite
BitVec certificate and extracts an exact certificate row.
-/

namespace SnarkBounds.CC5MatchingReadback

open SnarkBounds

set_option maxHeartbeats 4000000 in
theorem c5c_valid_implies_expected_degrees
    (bits : UInt64) (mask : UInt32)
    (hvalid : isDPoleMatchingValid bits mask = true) :
    forall v : Fin 25,
      vertexDegreeInMatching v bits = pvExpected mask v := by
  have ofNotBne : ∀ (a b : Nat), ((!(a != b)) = true) → a = b := by
    intro a b h
    by_cases heq : a = b
    · exact heq
    · have ht : (a != b) = true := bne_iff_ne.mpr heq
      simp [ht] at h
  have loopHave : ∀ (l : List (Fin 25)), (Id.run do
      for v in l do
        let deg := vertexDegreeInMatching v bits
        let expected :=
          match terminalBitPos v with
          | some pos => if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1
          | none => 1
        if deg != expected then
          return false
      return true)
    = (l.all (fun v => (!(vertexDegreeInMatching v bits != (match terminalBitPos v with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))))) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.forIn_cons, List.all_cons]
      by_cases h : ((vertexDegreeInMatching a bits != (match terminalBitPos a with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)) = true)
      · simp only [ite_eq_left h, pure_bind]
        simp only [h, Bool.not_true, Bool.false_and]
        rfl
      · simp only [ite_eq_right h, pure_bind] at ih ⊢
        have hc : ((vertexDegreeInMatching a bits != (match terminalBitPos a with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) = false := Bool.eq_false_of_ne_true h
        rw [ih, hc, Bool.not_false, Bool.true_and]
  have hfin : List.finRange 25 =
      [(0 : Fin 25), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
        17, 18, 19, 20, 21, 22, 23, 24] := rfl
  have hAll : isDPoleMatchingValid bits mask = ((List.finRange 25).all (fun v => (!(vertexDegreeInMatching v bits != (match terminalBitPos v with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))))) := by
    have hLoop := loopHave (List.finRange 25)
    exact hLoop
  rw [hfin] at hAll
  rw [hAll] at hvalid
  have hall := List.all_eq_true.mp hvalid
  have h0 := hall (0 : Fin 25) (by decide)
  have h1 := hall (1 : Fin 25) (by decide)
  have h2 := hall (2 : Fin 25) (by decide)
  have h3 := hall (3 : Fin 25) (by decide)
  have h4 := hall (4 : Fin 25) (by decide)
  have h5 := hall (5 : Fin 25) (by decide)
  have h6 := hall (6 : Fin 25) (by decide)
  have h7 := hall (7 : Fin 25) (by decide)
  have h8 := hall (8 : Fin 25) (by decide)
  have h9 := hall (9 : Fin 25) (by decide)
  have h10 := hall (10 : Fin 25) (by decide)
  have h11 := hall (11 : Fin 25) (by decide)
  have h12 := hall (12 : Fin 25) (by decide)
  have h13 := hall (13 : Fin 25) (by decide)
  have h14 := hall (14 : Fin 25) (by decide)
  have h15 := hall (15 : Fin 25) (by decide)
  have h16 := hall (16 : Fin 25) (by decide)
  have h17 := hall (17 : Fin 25) (by decide)
  have h18 := hall (18 : Fin 25) (by decide)
  have h19 := hall (19 : Fin 25) (by decide)
  have h20 := hall (20 : Fin 25) (by decide)
  have h21 := hall (21 : Fin 25) (by decide)
  have h22 := hall (22 : Fin 25) (by decide)
  have h23 := hall (23 : Fin 25) (by decide)
  have h24 := hall (24 : Fin 25) (by decide)
  have g00 : vertexDegreeInMatching (0 : Fin 25) bits = pvExpected mask (0 : Fin 25) :=
    ofNotBne _ _ h0
  have g01 : vertexDegreeInMatching (1 : Fin 25) bits = pvExpected mask (1 : Fin 25) :=
    ofNotBne _ _ h1
  have g02 : vertexDegreeInMatching (2 : Fin 25) bits = pvExpected mask (2 : Fin 25) :=
    ofNotBne _ _ h2
  have g03 : vertexDegreeInMatching (3 : Fin 25) bits = pvExpected mask (3 : Fin 25) :=
    ofNotBne _ _ h3
  have g04 : vertexDegreeInMatching (4 : Fin 25) bits = pvExpected mask (4 : Fin 25) :=
    ofNotBne _ _ h4
  have g05 : vertexDegreeInMatching (5 : Fin 25) bits = pvExpected mask (5 : Fin 25) :=
    ofNotBne _ _ h5
  have g06 : vertexDegreeInMatching (6 : Fin 25) bits = pvExpected mask (6 : Fin 25) :=
    ofNotBne _ _ h6
  have g07 : vertexDegreeInMatching (7 : Fin 25) bits = pvExpected mask (7 : Fin 25) :=
    ofNotBne _ _ h7
  have g08 : vertexDegreeInMatching (8 : Fin 25) bits = pvExpected mask (8 : Fin 25) :=
    ofNotBne _ _ h8
  have g09 : vertexDegreeInMatching (9 : Fin 25) bits = pvExpected mask (9 : Fin 25) :=
    ofNotBne _ _ h9
  have g10 : vertexDegreeInMatching (10 : Fin 25) bits = pvExpected mask (10 : Fin 25) :=
    ofNotBne _ _ h10
  have g11 : vertexDegreeInMatching (11 : Fin 25) bits = pvExpected mask (11 : Fin 25) :=
    ofNotBne _ _ h11
  have g12 : vertexDegreeInMatching (12 : Fin 25) bits = pvExpected mask (12 : Fin 25) :=
    ofNotBne _ _ h12
  have g13 : vertexDegreeInMatching (13 : Fin 25) bits = pvExpected mask (13 : Fin 25) :=
    ofNotBne _ _ h13
  have g14 : vertexDegreeInMatching (14 : Fin 25) bits = pvExpected mask (14 : Fin 25) :=
    ofNotBne _ _ h14
  have g15 : vertexDegreeInMatching (15 : Fin 25) bits = pvExpected mask (15 : Fin 25) :=
    ofNotBne _ _ h15
  have g16 : vertexDegreeInMatching (16 : Fin 25) bits = pvExpected mask (16 : Fin 25) :=
    ofNotBne _ _ h16
  have g17 : vertexDegreeInMatching (17 : Fin 25) bits = pvExpected mask (17 : Fin 25) :=
    ofNotBne _ _ h17
  have g18 : vertexDegreeInMatching (18 : Fin 25) bits = pvExpected mask (18 : Fin 25) :=
    ofNotBne _ _ h18
  have g19 : vertexDegreeInMatching (19 : Fin 25) bits = pvExpected mask (19 : Fin 25) :=
    ofNotBne _ _ h19
  have g20 : vertexDegreeInMatching (20 : Fin 25) bits = pvExpected mask (20 : Fin 25) :=
    ofNotBne _ _ h20
  have g21 : vertexDegreeInMatching (21 : Fin 25) bits = pvExpected mask (21 : Fin 25) :=
    ofNotBne _ _ h21
  have g22 : vertexDegreeInMatching (22 : Fin 25) bits = pvExpected mask (22 : Fin 25) :=
    ofNotBne _ _ h22
  have g23 : vertexDegreeInMatching (23 : Fin 25) bits = pvExpected mask (23 : Fin 25) :=
    ofNotBne _ _ h23
  have g24 : vertexDegreeInMatching (24 : Fin 25) bits = pvExpected mask (24 : Fin 25) :=
    ofNotBne _ _ h24
  intro v
  fin_cases v
  · simpa using g00
  · simpa using g01
  · simpa using g02
  · simpa using g03
  · simpa using g04
  · simpa using g05
  · simpa using g06
  · simpa using g07
  · simpa using g08
  · simpa using g09
  · simpa using g10
  · simpa using g11
  · simpa using g12
  · simpa using g13
  · simpa using g14
  · simpa using g15
  · simpa using g16
  · simpa using g17
  · simpa using g18
  · simpa using g19
  · simpa using g20
  · simpa using g21
  · simpa using g22
  · simpa using g23
  · simpa using g24



set_option maxHeartbeats 4000000 in
theorem c5c_bv_uint_valid_eq (bits : UInt64) (mask : UInt32) :
    bvValid0 (u64Low35 bits) (u32Low5 mask) =
      isDPoleMatchingValid bits mask := by
  have land1 : ∀ (m k : UInt32), ((m >>> k) &&& 1) = 0 ∨ ((m >>> k) &&& 1) = 1 := by
    intro m k
    have hmod : ((m >>> k) &&& 1).toNat = (m >>> k).toNat % 2 := by
      rw [UInt32.toNat_and]
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [h1, Nat.and_one_is_mod]
    have hlt : ((m >>> k) &&& 1).toNat < 2 := by
      rw [hmod]
      exact Nat.mod_lt _ (by decide)
    have h01 : ((m >>> k) &&& 1).toNat = 0 ∨ ((m >>> k) &&& 1).toNat = 1 := by
      omega
    rcases h01 with h0 | h1
    · left
      have hz : (0 : UInt32).toNat = 0 := rfl
      exact UInt32.toNat_inj.mp (by rw [h0, hz])
    · right
      have ho : (1 : UInt32).toNat = 1 := rfl
      exact UInt32.toNat_inj.mp (by rw [h1, ho])
  have dual_gen : ∀ {α : Type} [BEq α] [LawfulBEq α] (x y : α),
      (((x == y)) = (!((x != y)))) := by
    intro α inst1 inst2 x y
    cases hxy : ((x == y))
    · have h1 : x ≠ y := by
        intro hc
        subst hc
        simp at hxy
      have h2 : ((x != y)) = true := bne_iff_ne.mpr h1
      simp [h2]
    · have h1 : x = y := beq_iff_eq.mp hxy
      subst h1
      simp
  have g00 : certEdgePairs[0]? = some (9, 13) := by rfl
  have g01 : certEdgePairs[1]? = some (9, 14) := by rfl
  have g02 : certEdgePairs[2]? = some (10, 11) := by rfl
  have g03 : certEdgePairs[3]? = some (10, 13) := by rfl
  have g04 : certEdgePairs[4]? = some (11, 15) := by rfl
  have g05 : certEdgePairs[5]? = some (12, 10) := by rfl
  have g06 : certEdgePairs[6]? = some (12, 14) := by rfl
  have g07 : certEdgePairs[7]? = some (14, 15) := by rfl
  have g08 : certEdgePairs[8]? = some (0, 1) := by rfl
  have g09 : certEdgePairs[9]? = some (0, 7) := by rfl
  have g10 : certEdgePairs[10]? = some (1, 3) := by rfl
  have g11 : certEdgePairs[11]? = some (1, 6) := by rfl
  have g12 : certEdgePairs[12]? = some (2, 5) := by rfl
  have g13 : certEdgePairs[13]? = some (2, 6) := by rfl
  have g14 : certEdgePairs[14]? = some (3, 4) := by rfl
  have g15 : certEdgePairs[15]? = some (3, 5) := by rfl
  have g16 : certEdgePairs[16]? = some (4, 8) := by rfl
  have g17 : certEdgePairs[17]? = some (5, 7) := by rfl
  have g18 : certEdgePairs[18]? = some (6, 8) := by rfl
  have g19 : certEdgePairs[19]? = some (7, 9) := by rfl
  have g20 : certEdgePairs[20]? = some (13, 16) := by rfl
  have g21 : certEdgePairs[21]? = some (15, 19) := by rfl
  have g22 : certEdgePairs[22]? = some (8, 11) := by rfl
  have g23 : certEdgePairs[23]? = some (4, 24) := by rfl
  have g24 : certEdgePairs[24]? = some (16, 17) := by rfl
  have g25 : certEdgePairs[25]? = some (16, 23) := by rfl
  have g26 : certEdgePairs[26]? = some (17, 21) := by rfl
  have g27 : certEdgePairs[27]? = some (17, 22) := by rfl
  have g28 : certEdgePairs[28]? = some (18, 22) := by rfl
  have g29 : certEdgePairs[29]? = some (18, 19) := by rfl
  have g30 : certEdgePairs[30]? = some (19, 24) := by rfl
  have g31 : certEdgePairs[31]? = some (20, 18) := by rfl
  have g32 : certEdgePairs[32]? = some (20, 21) := by rfl
  have g33 : certEdgePairs[33]? = some (20, 23) := by rfl
  have g34 : certEdgePairs[34]? = some (21, 24) := by rfl
  have t00 : terminalBitPos (0 : Fin 25) = some (certTerminalBitIndex .u) := by decide
  have t01 : terminalBitPos (1 : Fin 25) = none := by decide
  have t02 : terminalBitPos (2 : Fin 25) = some (certTerminalBitIndex .v) := by decide
  have t03 : terminalBitPos (3 : Fin 25) = none := by decide
  have t04 : terminalBitPos (4 : Fin 25) = none := by decide
  have t05 : terminalBitPos (5 : Fin 25) = none := by decide
  have t06 : terminalBitPos (6 : Fin 25) = none := by decide
  have t07 : terminalBitPos (7 : Fin 25) = none := by decide
  have t08 : terminalBitPos (8 : Fin 25) = none := by decide
  have t09 : terminalBitPos (9 : Fin 25) = none := by decide
  have t10 : terminalBitPos (10 : Fin 25) = none := by decide
  have t11 : terminalBitPos (11 : Fin 25) = none := by decide
  have t12 : terminalBitPos (12 : Fin 25) = some (certTerminalBitIndex .w) := by decide
  have t13 : terminalBitPos (13 : Fin 25) = none := by decide
  have t14 : terminalBitPos (14 : Fin 25) = none := by decide
  have t15 : terminalBitPos (15 : Fin 25) = none := by decide
  have t16 : terminalBitPos (16 : Fin 25) = none := by decide
  have t17 : terminalBitPos (17 : Fin 25) = none := by decide
  have t18 : terminalBitPos (18 : Fin 25) = none := by decide
  have t19 : terminalBitPos (19 : Fin 25) = none := by decide
  have t20 : terminalBitPos (20 : Fin 25) = none := by decide
  have t21 : terminalBitPos (21 : Fin 25) = none := by decide
  have t22 : terminalBitPos (22 : Fin 25) = some (certTerminalBitIndex .y) := by decide
  have t23 : terminalBitPos (23 : Fin 25) = some (certTerminalBitIndex .x) := by decide
  have t24 : terminalBitPos (24 : Fin 25) = none := by decide
  have cB00 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x300) = ((((b &&& ((1 : BitVec 35) <<< 8)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 9)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 8)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 9)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_pair b _ 8 9 (by decide) (by decide) (by decide)
  have cB01 : ∀ (b : BitVec 35), bvOneHot (b &&& 0xd00) = ((((b &&& ((1 : BitVec 35) <<< 8)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 10)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 11)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 8)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 10)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 11)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 8)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 10)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 11)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 8 10 11 (by decide) (by decide) (by decide) (by decide)
  have cB02 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x3000) = ((((b &&& ((1 : BitVec 35) <<< 12)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 13)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 12)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 13)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_pair b _ 12 13 (by decide) (by decide) (by decide)
  have cB03 : ∀ (b : BitVec 35), bvOneHot (b &&& 0xc400) = ((((b &&& ((1 : BitVec 35) <<< 10)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 14)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 15)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 10)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 14)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 15)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 10)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 14)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 15)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 10 14 15 (by decide) (by decide) (by decide) (by decide)
  have cB04 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x814000) = ((((b &&& ((1 : BitVec 35) <<< 14)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 16)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 23)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 14)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 16)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 23)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 14)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 16)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 23)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 14 16 23 (by decide) (by decide) (by decide) (by decide)
  have cB05 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x29000) = ((((b &&& ((1 : BitVec 35) <<< 12)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 15)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 17)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 12)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 15)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 17)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 12)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 15)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 17)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 12 15 17 (by decide) (by decide) (by decide) (by decide)
  have cB06 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x42800) = ((((b &&& ((1 : BitVec 35) <<< 11)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 13)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 18)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 11)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 13)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 18)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 11)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 13)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 18)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 11 13 18 (by decide) (by decide) (by decide) (by decide)
  have cB07 : ∀ (b : BitVec 35), bvOneHot (b &&& 0xa0200) = ((((b &&& ((1 : BitVec 35) <<< 9)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 17)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 19)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 9)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 17)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 19)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 9)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 17)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 19)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 9 17 19 (by decide) (by decide) (by decide) (by decide)
  have cB08 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x450000) = ((((b &&& ((1 : BitVec 35) <<< 16)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 18)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 22)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 16)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 18)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 22)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 16)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 18)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 22)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 16 18 22 (by decide) (by decide) (by decide) (by decide)
  have cB09 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x80003) = ((((b &&& ((1 : BitVec 35) <<< 0)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 1)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 19)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 0)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 1)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 19)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 0)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 1)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 19)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 0 1 19 (by decide) (by decide) (by decide) (by decide)
  have cB10 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x2c) = ((((b &&& ((1 : BitVec 35) <<< 2)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 3)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 5)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 2)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 3)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 5)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 2)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 3)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 5)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 2 3 5 (by decide) (by decide) (by decide) (by decide)
  have cB11 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x400014) = ((((b &&& ((1 : BitVec 35) <<< 2)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 4)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 22)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 2)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 4)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 22)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 2)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 4)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 22)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 2 4 22 (by decide) (by decide) (by decide) (by decide)
  have cB12 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x60) = ((((b &&& ((1 : BitVec 35) <<< 5)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 6)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 5)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 6)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_pair b _ 5 6 (by decide) (by decide) (by decide)
  have cB13 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x100009) = ((((b &&& ((1 : BitVec 35) <<< 0)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 3)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 20)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 0)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 3)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 20)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 0)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 3)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 20)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 0 3 20 (by decide) (by decide) (by decide) (by decide)
  have cB14 : ∀ (b : BitVec 35), bvOneHot (b &&& 0xc2) = ((((b &&& ((1 : BitVec 35) <<< 1)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 6)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 7)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 1)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 6)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 7)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 1)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 6)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 7)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 1 6 7 (by decide) (by decide) (by decide) (by decide)
  have cB15 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x200090) = ((((b &&& ((1 : BitVec 35) <<< 4)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 7)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 21)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 4)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 7)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 21)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 4)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 7)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 21)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 4 7 21 (by decide) (by decide) (by decide) (by decide)
  have cB16 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x3100000) = ((((b &&& ((1 : BitVec 35) <<< 20)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 24)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 25)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 20)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 24)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 25)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 20)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 24)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 25)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 20 24 25 (by decide) (by decide) (by decide) (by decide)
  have cB17 : ∀ (b : BitVec 35), bvOneHot (b &&& 0xd000000) = ((((b &&& ((1 : BitVec 35) <<< 24)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 26)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 27)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 24)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 26)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 27)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 24)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 26)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 27)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 24 26 27 (by decide) (by decide) (by decide) (by decide)
  have cB18 : ∀ (b : BitVec 35), bvOneHot (b &&& 0xb0000000) = ((((b &&& ((1 : BitVec 35) <<< 28)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 29)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 31)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 28)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 29)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 31)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 28)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 29)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 31)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 28 29 31 (by decide) (by decide) (by decide) (by decide)
  have cB19 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x60200000) = ((((b &&& ((1 : BitVec 35) <<< 21)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 29)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 30)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 21)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 29)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 30)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 21)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 29)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 30)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 21 29 30 (by decide) (by decide) (by decide) (by decide)
  have cB20 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x380000000) = ((((b &&& ((1 : BitVec 35) <<< 31)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 32)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 33)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 31)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 32)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 33)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 31)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 32)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 33)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 31 32 33 (by decide) (by decide) (by decide) (by decide)
  have cB21 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x504000000) = ((((b &&& ((1 : BitVec 35) <<< 26)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 32)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 34)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 26)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 32)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 34)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 26)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 32)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 34)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 26 32 34 (by decide) (by decide) (by decide) (by decide)
  have cB22 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x18000000) = ((((b &&& ((1 : BitVec 35) <<< 27)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 28)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 27)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 28)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_pair b _ 27 28 (by decide) (by decide) (by decide)
  have cB23 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x202000000) = ((((b &&& ((1 : BitVec 35) <<< 25)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 33)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 25)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 33)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_pair b _ 25 33 (by decide) (by decide) (by decide)
  have cB24 : ∀ (b : BitVec 35), bvOneHot (b &&& 0x440800000) = ((((b &&& ((1 : BitVec 35) <<< 23)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 30)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 34)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 23)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 30)) != 0) && (!((b &&& ((1 : BitVec 35) <<< 34)) != 0))) || ((!((b &&& ((1 : BitVec 35) <<< 23)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 30)) != 0)) && ((b &&& ((1 : BitVec 35) <<< 34)) != 0))) :=
    fun b => CC5BitAtoms.bvOneHot_three b _ 23 30 34 (by decide) (by decide) (by decide) (by decide)
  have cZ00 : ∀ (b : BitVec 35), ((b &&& 0x300) == 0) = ((!((b &&& ((1 : BitVec 35) <<< 8)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 9)) != 0))) :=
    fun b => CC5BitAtoms.zero_pair_bv b _ 8 9 (by decide) (by decide) (by decide)
  have cZ02 : ∀ (b : BitVec 35), ((b &&& 0x3000) == 0) = ((!((b &&& ((1 : BitVec 35) <<< 12)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 13)) != 0))) :=
    fun b => CC5BitAtoms.zero_pair_bv b _ 12 13 (by decide) (by decide) (by decide)
  have cZ12 : ∀ (b : BitVec 35), ((b &&& 0x60) == 0) = ((!((b &&& ((1 : BitVec 35) <<< 5)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 6)) != 0))) :=
    fun b => CC5BitAtoms.zero_pair_bv b _ 5 6 (by decide) (by decide) (by decide)
  have cZ22 : ∀ (b : BitVec 35), ((b &&& 0x18000000) == 0) = ((!((b &&& ((1 : BitVec 35) <<< 27)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 28)) != 0))) :=
    fun b => CC5BitAtoms.zero_pair_bv b _ 27 28 (by decide) (by decide) (by decide)
  have cZ23 : ∀ (b : BitVec 35), ((b &&& 0x202000000) == 0) = ((!((b &&& ((1 : BitVec 35) <<< 25)) != 0)) && (!((b &&& ((1 : BitVec 35) <<< 33)) != 0))) :=
    fun b => CC5BitAtoms.zero_pair_bv b _ 25 33 (by decide) (by decide) (by decide)
  have fvv00 : ((0 : Fin 25)).val = 0 := by rfl
  have d00 : vertexDegreeInMatching (0 : Fin 25) bits = ((if ((((bits >>> Nat.toUInt64 8) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 9) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (0 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (0 : Fin 25) bits i := by
      have h := pv_loop_eq (0 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv00]
    simp
  have fvv01 : ((1 : Fin 25)).val = 1 := by rfl
  have d01 : vertexDegreeInMatching (1 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 8) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 10) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 11) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (1 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (1 : Fin 25) bits i := by
      have h := pv_loop_eq (1 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv01]
    simp
  have fvv02 : ((2 : Fin 25)).val = 2 := by rfl
  have d02 : vertexDegreeInMatching (2 : Fin 25) bits = ((if ((((bits >>> Nat.toUInt64 12) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 13) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (2 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (2 : Fin 25) bits i := by
      have h := pv_loop_eq (2 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv02]
    simp
  have fvv03 : ((3 : Fin 25)).val = 3 := by rfl
  have d03 : vertexDegreeInMatching (3 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 10) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 14) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 15) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (3 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (3 : Fin 25) bits i := by
      have h := pv_loop_eq (3 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv03]
    simp
  have fvv04 : ((4 : Fin 25)).val = 4 := by rfl
  have d04 : vertexDegreeInMatching (4 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 14) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 16) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 23) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (4 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (4 : Fin 25) bits i := by
      have h := pv_loop_eq (4 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv04]
    simp
  have fvv05 : ((5 : Fin 25)).val = 5 := by rfl
  have d05 : vertexDegreeInMatching (5 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 12) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 15) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 17) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (5 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (5 : Fin 25) bits i := by
      have h := pv_loop_eq (5 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv05]
    simp
  have fvv06 : ((6 : Fin 25)).val = 6 := by rfl
  have d06 : vertexDegreeInMatching (6 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 11) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 13) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 18) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (6 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (6 : Fin 25) bits i := by
      have h := pv_loop_eq (6 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv06]
    simp
  have fvv07 : ((7 : Fin 25)).val = 7 := by rfl
  have d07 : vertexDegreeInMatching (7 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 9) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 17) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 19) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (7 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (7 : Fin 25) bits i := by
      have h := pv_loop_eq (7 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv07]
    simp
  have fvv08 : ((8 : Fin 25)).val = 8 := by rfl
  have d08 : vertexDegreeInMatching (8 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 16) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 18) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 22) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (8 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (8 : Fin 25) bits i := by
      have h := pv_loop_eq (8 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv08]
    simp
  have fvv09 : ((9 : Fin 25)).val = 9 := by rfl
  have d09 : vertexDegreeInMatching (9 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 0) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 1) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 19) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (9 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (9 : Fin 25) bits i := by
      have h := pv_loop_eq (9 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv09]
    simp
  have fvv10 : ((10 : Fin 25)).val = 10 := by rfl
  have d10 : vertexDegreeInMatching (10 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 2) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 3) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 5) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (10 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (10 : Fin 25) bits i := by
      have h := pv_loop_eq (10 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv10]
    simp
  have fvv11 : ((11 : Fin 25)).val = 11 := by rfl
  have d11 : vertexDegreeInMatching (11 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 2) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 4) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 22) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (11 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (11 : Fin 25) bits i := by
      have h := pv_loop_eq (11 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv11]
    simp
  have fvv12 : ((12 : Fin 25)).val = 12 := by rfl
  have d12 : vertexDegreeInMatching (12 : Fin 25) bits = ((if ((((bits >>> Nat.toUInt64 5) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 6) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (12 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (12 : Fin 25) bits i := by
      have h := pv_loop_eq (12 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv12]
    simp
  have fvv13 : ((13 : Fin 25)).val = 13 := by rfl
  have d13 : vertexDegreeInMatching (13 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 0) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 3) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 20) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (13 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (13 : Fin 25) bits i := by
      have h := pv_loop_eq (13 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv13]
    simp
  have fvv14 : ((14 : Fin 25)).val = 14 := by rfl
  have d14 : vertexDegreeInMatching (14 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 1) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 6) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 7) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (14 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (14 : Fin 25) bits i := by
      have h := pv_loop_eq (14 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv14]
    simp
  have fvv15 : ((15 : Fin 25)).val = 15 := by rfl
  have d15 : vertexDegreeInMatching (15 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 4) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 7) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 21) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (15 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (15 : Fin 25) bits i := by
      have h := pv_loop_eq (15 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv15]
    simp
  have fvv16 : ((16 : Fin 25)).val = 16 := by rfl
  have d16 : vertexDegreeInMatching (16 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 20) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 24) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 25) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (16 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (16 : Fin 25) bits i := by
      have h := pv_loop_eq (16 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv16]
    simp
  have fvv17 : ((17 : Fin 25)).val = 17 := by rfl
  have d17 : vertexDegreeInMatching (17 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 24) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 26) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 27) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (17 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (17 : Fin 25) bits i := by
      have h := pv_loop_eq (17 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv17]
    simp
  have fvv18 : ((18 : Fin 25)).val = 18 := by rfl
  have d18 : vertexDegreeInMatching (18 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 28) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 29) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 31) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (18 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (18 : Fin 25) bits i := by
      have h := pv_loop_eq (18 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv18]
    simp
  have fvv19 : ((19 : Fin 25)).val = 19 := by rfl
  have d19 : vertexDegreeInMatching (19 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 21) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 29) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 30) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (19 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (19 : Fin 25) bits i := by
      have h := pv_loop_eq (19 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv19]
    simp
  have fvv20 : ((20 : Fin 25)).val = 20 := by rfl
  have d20 : vertexDegreeInMatching (20 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 31) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 32) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 33) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (20 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (20 : Fin 25) bits i := by
      have h := pv_loop_eq (20 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv20]
    simp
  have fvv21 : ((21 : Fin 25)).val = 21 := by rfl
  have d21 : vertexDegreeInMatching (21 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 26) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 32) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 34) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (21 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (21 : Fin 25) bits i := by
      have h := pv_loop_eq (21 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv21]
    simp
  have fvv22 : ((22 : Fin 25)).val = 22 := by rfl
  have d22 : vertexDegreeInMatching (22 : Fin 25) bits = ((if ((((bits >>> Nat.toUInt64 27) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 28) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (22 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (22 : Fin 25) bits i := by
      have h := pv_loop_eq (22 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv22]
    simp
  have fvv23 : ((23 : Fin 25)).val = 23 := by rfl
  have d23 : vertexDegreeInMatching (23 : Fin 25) bits = ((if ((((bits >>> Nat.toUInt64 25) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 33) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (23 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (23 : Fin 25) bits i := by
      have h := pv_loop_eq (23 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv23]
    simp
  have fvv24 : ((24 : Fin 25)).val = 24 := by rfl
  have d24 : vertexDegreeInMatching (24 : Fin 25) bits = (((if ((((bits >>> Nat.toUInt64 23) &&& (1 : UInt64)) != 0)) then 1 else 0) + (if ((((bits >>> Nat.toUInt64 30) &&& (1 : UInt64)) != 0)) then 1 else 0)) + (if ((((bits >>> Nat.toUInt64 34) &&& (1 : UInt64)) != 0)) then 1 else 0)) := by
    have hsum : vertexDegreeInMatching (24 : Fin 25) bits = ∑ i ∈ Finset.range 35, pvIncr (24 : Fin 25) bits i := by
      have h := pv_loop_eq (24 : Fin 25) bits 35 0 (by omega) 0 (Nat.mod_one _) (Nat.zero_le _)
      rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
      simp only [vertexDegreeInMatching, bind_pure]
      exact h
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [pvIncr, g00, g01, g02, g03, g04, g05, g06, g07, g08, g09, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, fvv24]
    simp
  have eb00 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 0)) != 0))) = (((((bits >>> Nat.toUInt64 0) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨0, by decide⟩
  have eb01 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 1)) != 0))) = (((((bits >>> Nat.toUInt64 1) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨1, by decide⟩
  have eb02 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 2)) != 0))) = (((((bits >>> Nat.toUInt64 2) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨2, by decide⟩
  have eb03 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 3)) != 0))) = (((((bits >>> Nat.toUInt64 3) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨3, by decide⟩
  have eb04 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 4)) != 0))) = (((((bits >>> Nat.toUInt64 4) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨4, by decide⟩
  have eb05 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 5)) != 0))) = (((((bits >>> Nat.toUInt64 5) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨5, by decide⟩
  have eb06 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 6)) != 0))) = (((((bits >>> Nat.toUInt64 6) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨6, by decide⟩
  have eb07 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 7)) != 0))) = (((((bits >>> Nat.toUInt64 7) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨7, by decide⟩
  have eb08 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 8)) != 0))) = (((((bits >>> Nat.toUInt64 8) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨8, by decide⟩
  have eb09 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 9)) != 0))) = (((((bits >>> Nat.toUInt64 9) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨9, by decide⟩
  have eb10 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 10)) != 0))) = (((((bits >>> Nat.toUInt64 10) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨10, by decide⟩
  have eb11 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 11)) != 0))) = (((((bits >>> Nat.toUInt64 11) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨11, by decide⟩
  have eb12 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 12)) != 0))) = (((((bits >>> Nat.toUInt64 12) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨12, by decide⟩
  have eb13 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 13)) != 0))) = (((((bits >>> Nat.toUInt64 13) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨13, by decide⟩
  have eb14 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 14)) != 0))) = (((((bits >>> Nat.toUInt64 14) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨14, by decide⟩
  have eb15 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 15)) != 0))) = (((((bits >>> Nat.toUInt64 15) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨15, by decide⟩
  have eb16 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 16)) != 0))) = (((((bits >>> Nat.toUInt64 16) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨16, by decide⟩
  have eb17 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 17)) != 0))) = (((((bits >>> Nat.toUInt64 17) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨17, by decide⟩
  have eb18 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 18)) != 0))) = (((((bits >>> Nat.toUInt64 18) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨18, by decide⟩
  have eb19 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 19)) != 0))) = (((((bits >>> Nat.toUInt64 19) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨19, by decide⟩
  have eb20 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 20)) != 0))) = (((((bits >>> Nat.toUInt64 20) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨20, by decide⟩
  have eb21 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 21)) != 0))) = (((((bits >>> Nat.toUInt64 21) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨21, by decide⟩
  have eb22 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 22)) != 0))) = (((((bits >>> Nat.toUInt64 22) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨22, by decide⟩
  have eb23 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 23)) != 0))) = (((((bits >>> Nat.toUInt64 23) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨23, by decide⟩
  have eb24 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 24)) != 0))) = (((((bits >>> Nat.toUInt64 24) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨24, by decide⟩
  have eb25 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 25)) != 0))) = (((((bits >>> Nat.toUInt64 25) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨25, by decide⟩
  have eb26 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 26)) != 0))) = (((((bits >>> Nat.toUInt64 26) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨26, by decide⟩
  have eb27 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 27)) != 0))) = (((((bits >>> Nat.toUInt64 27) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨27, by decide⟩
  have eb28 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 28)) != 0))) = (((((bits >>> Nat.toUInt64 28) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨28, by decide⟩
  have eb29 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 29)) != 0))) = (((((bits >>> Nat.toUInt64 29) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨29, by decide⟩
  have eb30 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 30)) != 0))) = (((((bits >>> Nat.toUInt64 30) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨30, by decide⟩
  have eb31 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 31)) != 0))) = (((((bits >>> Nat.toUInt64 31) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨31, by decide⟩
  have eb32 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 32)) != 0))) = (((((bits >>> Nat.toUInt64 32) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨32, by decide⟩
  have eb33 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 33)) != 0))) = (((((bits >>> Nat.toUInt64 33) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨33, by decide⟩
  have eb34 : (((((u64Low35 bits &&& ((1 : BitVec 35) <<< 34)) != 0))) = (((((bits >>> Nat.toUInt64 34) &&& (1 : UInt64)) != 0)))) :=
    c5b_u64Low35_bit_readback bits ⟨34, by decide⟩
  have mB00 : ((((u32Low5 mask &&& 1) == 0)) = (!((((mask >>> (certTerminalBitIndex .u).val.toUInt32) &&& 1) == 1)))) := by
    have rb : ((((u32Low5 mask &&& 1) != 0)) = ((((mask >>> (certTerminalBitIndex .u).val.toUInt32) &&& 1) != 0))) :=
      c5b_u32Low5_bit_readback mask (certTerminalBitIndex .u)
    have hbeq : ((((u32Low5 mask &&& 1) == 0)) = (!((u32Low5 mask &&& 1) != 0))) := dual_gen _ _
    rw [hbeq, rb]
    rcases land1 mask (certTerminalBitIndex .u).val.toUInt32 with hY | hY
    · rw [hY]; decide
    · rw [hY]; decide
  have mB02 : ((((u32Low5 mask &&& 2) == 0)) = (!((((mask >>> (certTerminalBitIndex .v).val.toUInt32) &&& 1) == 1)))) := by
    have rb : ((((u32Low5 mask &&& 2) != 0)) = ((((mask >>> (certTerminalBitIndex .v).val.toUInt32) &&& 1) != 0))) :=
      c5b_u32Low5_bit_readback mask (certTerminalBitIndex .v)
    have hbeq : ((((u32Low5 mask &&& 2) == 0)) = (!((u32Low5 mask &&& 2) != 0))) := dual_gen _ _
    rw [hbeq, rb]
    rcases land1 mask (certTerminalBitIndex .v).val.toUInt32 with hY | hY
    · rw [hY]; decide
    · rw [hY]; decide
  have mB12 : ((((u32Low5 mask &&& 4) == 0)) = (!((((mask >>> (certTerminalBitIndex .w).val.toUInt32) &&& 1) == 1)))) := by
    have rb : ((((u32Low5 mask &&& 4) != 0)) = ((((mask >>> (certTerminalBitIndex .w).val.toUInt32) &&& 1) != 0))) :=
      c5b_u32Low5_bit_readback mask (certTerminalBitIndex .w)
    have hbeq : ((((u32Low5 mask &&& 4) == 0)) = (!((u32Low5 mask &&& 4) != 0))) := dual_gen _ _
    rw [hbeq, rb]
    rcases land1 mask (certTerminalBitIndex .w).val.toUInt32 with hY | hY
    · rw [hY]; decide
    · rw [hY]; decide
  have mB22 : ((((u32Low5 mask &&& 16) == 0)) = (!((((mask >>> (certTerminalBitIndex .y).val.toUInt32) &&& 1) == 1)))) := by
    have rb : ((((u32Low5 mask &&& 16) != 0)) = ((((mask >>> (certTerminalBitIndex .y).val.toUInt32) &&& 1) != 0))) :=
      c5b_u32Low5_bit_readback mask (certTerminalBitIndex .y)
    have hbeq : ((((u32Low5 mask &&& 16) == 0)) = (!((u32Low5 mask &&& 16) != 0))) := dual_gen _ _
    rw [hbeq, rb]
    rcases land1 mask (certTerminalBitIndex .y).val.toUInt32 with hY | hY
    · rw [hY]; decide
    · rw [hY]; decide
  have mB23 : ((((u32Low5 mask &&& 8) == 0)) = (!((((mask >>> (certTerminalBitIndex .x).val.toUInt32) &&& 1) == 1)))) := by
    have rb : ((((u32Low5 mask &&& 8) != 0)) = ((((mask >>> (certTerminalBitIndex .x).val.toUInt32) &&& 1) != 0))) :=
      c5b_u32Low5_bit_readback mask (certTerminalBitIndex .x)
    have hbeq : ((((u32Low5 mask &&& 8) == 0)) = (!((u32Low5 mask &&& 8) != 0))) := dual_gen _ _
    rw [hbeq, rb]
    rcases land1 mask (certTerminalBitIndex .x).val.toUInt32 with hY | hY
    · rw [hY]; decide
    · rw [hY]; decide
  have e00 : ((if (((u32Low5 mask &&& 1) == 0)) then bvOneHot (u64Low35 bits &&& 0x300) else ((u64Low35 bits &&& 0x300) == 0))) = ((!(vertexDegreeInMatching (0 : Fin 25) bits != (match terminalBitPos (0 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 8) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 9) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((mask >>> (certTerminalBitIndex .u).val.toUInt32) &&& 1) == 1)) = true) <;> simp only [d00, cB00 (u64Low35 bits), cZ00 (u64Low35 bits), eb08, eb09, mB00, t00, h0, h1, h2] <;> try decide
  have e01 : (bvOneHot (u64Low35 bits &&& 0xd00)) = ((!(vertexDegreeInMatching (1 : Fin 25) bits != (match terminalBitPos (1 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 8) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 10) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 11) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d01, cB01 (u64Low35 bits), eb08, eb10, eb11, t01, h0, h1, h2] <;> try decide
  have e02 : ((if (((u32Low5 mask &&& 2) == 0)) then bvOneHot (u64Low35 bits &&& 0x3000) else ((u64Low35 bits &&& 0x3000) == 0))) = ((!(vertexDegreeInMatching (2 : Fin 25) bits != (match terminalBitPos (2 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 12) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 13) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((mask >>> (certTerminalBitIndex .v).val.toUInt32) &&& 1) == 1)) = true) <;> simp only [d02, cB02 (u64Low35 bits), cZ02 (u64Low35 bits), eb12, eb13, mB02, t02, h0, h1, h2] <;> try decide
  have e03 : (bvOneHot (u64Low35 bits &&& 0xc400)) = ((!(vertexDegreeInMatching (3 : Fin 25) bits != (match terminalBitPos (3 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 10) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 14) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 15) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d03, cB03 (u64Low35 bits), eb10, eb14, eb15, t03, h0, h1, h2] <;> try decide
  have e04 : (bvOneHot (u64Low35 bits &&& 0x814000)) = ((!(vertexDegreeInMatching (4 : Fin 25) bits != (match terminalBitPos (4 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 14) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 16) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 23) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d04, cB04 (u64Low35 bits), eb14, eb16, eb23, t04, h0, h1, h2] <;> try decide
  have e05 : (bvOneHot (u64Low35 bits &&& 0x29000)) = ((!(vertexDegreeInMatching (5 : Fin 25) bits != (match terminalBitPos (5 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 12) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 15) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 17) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d05, cB05 (u64Low35 bits), eb12, eb15, eb17, t05, h0, h1, h2] <;> try decide
  have e06 : (bvOneHot (u64Low35 bits &&& 0x42800)) = ((!(vertexDegreeInMatching (6 : Fin 25) bits != (match terminalBitPos (6 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 11) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 13) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 18) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d06, cB06 (u64Low35 bits), eb11, eb13, eb18, t06, h0, h1, h2] <;> try decide
  have e07 : (bvOneHot (u64Low35 bits &&& 0xa0200)) = ((!(vertexDegreeInMatching (7 : Fin 25) bits != (match terminalBitPos (7 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 9) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 17) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 19) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d07, cB07 (u64Low35 bits), eb09, eb17, eb19, t07, h0, h1, h2] <;> try decide
  have e08 : (bvOneHot (u64Low35 bits &&& 0x450000)) = ((!(vertexDegreeInMatching (8 : Fin 25) bits != (match terminalBitPos (8 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 16) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 18) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 22) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d08, cB08 (u64Low35 bits), eb16, eb18, eb22, t08, h0, h1, h2] <;> try decide
  have e09 : (bvOneHot (u64Low35 bits &&& 0x80003)) = ((!(vertexDegreeInMatching (9 : Fin 25) bits != (match terminalBitPos (9 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 0) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 1) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 19) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d09, cB09 (u64Low35 bits), eb00, eb01, eb19, t09, h0, h1, h2] <;> try decide
  have e10 : (bvOneHot (u64Low35 bits &&& 0x2c)) = ((!(vertexDegreeInMatching (10 : Fin 25) bits != (match terminalBitPos (10 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 2) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 3) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 5) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d10, cB10 (u64Low35 bits), eb02, eb03, eb05, t10, h0, h1, h2] <;> try decide
  have e11 : (bvOneHot (u64Low35 bits &&& 0x400014)) = ((!(vertexDegreeInMatching (11 : Fin 25) bits != (match terminalBitPos (11 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 2) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 4) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 22) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d11, cB11 (u64Low35 bits), eb02, eb04, eb22, t11, h0, h1, h2] <;> try decide
  have e12 : ((if (((u32Low5 mask &&& 4) == 0)) then bvOneHot (u64Low35 bits &&& 0x60) else ((u64Low35 bits &&& 0x60) == 0))) = ((!(vertexDegreeInMatching (12 : Fin 25) bits != (match terminalBitPos (12 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 5) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 6) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((mask >>> (certTerminalBitIndex .w).val.toUInt32) &&& 1) == 1)) = true) <;> simp only [d12, cB12 (u64Low35 bits), cZ12 (u64Low35 bits), eb05, eb06, mB12, t12, h0, h1, h2] <;> try decide
  have e13 : (bvOneHot (u64Low35 bits &&& 0x100009)) = ((!(vertexDegreeInMatching (13 : Fin 25) bits != (match terminalBitPos (13 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 0) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 3) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 20) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d13, cB13 (u64Low35 bits), eb00, eb03, eb20, t13, h0, h1, h2] <;> try decide
  have e14 : (bvOneHot (u64Low35 bits &&& 0xc2)) = ((!(vertexDegreeInMatching (14 : Fin 25) bits != (match terminalBitPos (14 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 1) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 6) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 7) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d14, cB14 (u64Low35 bits), eb01, eb06, eb07, t14, h0, h1, h2] <;> try decide
  have e15 : (bvOneHot (u64Low35 bits &&& 0x200090)) = ((!(vertexDegreeInMatching (15 : Fin 25) bits != (match terminalBitPos (15 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 4) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 7) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 21) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d15, cB15 (u64Low35 bits), eb04, eb07, eb21, t15, h0, h1, h2] <;> try decide
  have e16 : (bvOneHot (u64Low35 bits &&& 0x3100000)) = ((!(vertexDegreeInMatching (16 : Fin 25) bits != (match terminalBitPos (16 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 20) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 24) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 25) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d16, cB16 (u64Low35 bits), eb20, eb24, eb25, t16, h0, h1, h2] <;> try decide
  have e17 : (bvOneHot (u64Low35 bits &&& 0xd000000)) = ((!(vertexDegreeInMatching (17 : Fin 25) bits != (match terminalBitPos (17 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 24) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 26) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 27) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d17, cB17 (u64Low35 bits), eb24, eb26, eb27, t17, h0, h1, h2] <;> try decide
  have e18 : (bvOneHot (u64Low35 bits &&& 0xb0000000)) = ((!(vertexDegreeInMatching (18 : Fin 25) bits != (match terminalBitPos (18 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 28) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 29) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 31) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d18, cB18 (u64Low35 bits), eb28, eb29, eb31, t18, h0, h1, h2] <;> try decide
  have e19 : (bvOneHot (u64Low35 bits &&& 0x60200000)) = ((!(vertexDegreeInMatching (19 : Fin 25) bits != (match terminalBitPos (19 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 21) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 29) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 30) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d19, cB19 (u64Low35 bits), eb21, eb29, eb30, t19, h0, h1, h2] <;> try decide
  have e20 : (bvOneHot (u64Low35 bits &&& 0x380000000)) = ((!(vertexDegreeInMatching (20 : Fin 25) bits != (match terminalBitPos (20 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 31) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 32) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 33) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d20, cB20 (u64Low35 bits), eb31, eb32, eb33, t20, h0, h1, h2] <;> try decide
  have e21 : (bvOneHot (u64Low35 bits &&& 0x504000000)) = ((!(vertexDegreeInMatching (21 : Fin 25) bits != (match terminalBitPos (21 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 26) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 32) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 34) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d21, cB21 (u64Low35 bits), eb26, eb32, eb34, t21, h0, h1, h2] <;> try decide
  have e22 : ((if (((u32Low5 mask &&& 16) == 0)) then bvOneHot (u64Low35 bits &&& 0x18000000) else ((u64Low35 bits &&& 0x18000000) == 0))) = ((!(vertexDegreeInMatching (22 : Fin 25) bits != (match terminalBitPos (22 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 27) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 28) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((mask >>> (certTerminalBitIndex .y).val.toUInt32) &&& 1) == 1)) = true) <;> simp only [d22, cB22 (u64Low35 bits), cZ22 (u64Low35 bits), eb27, eb28, mB22, t22, h0, h1, h2] <;> try decide
  have e23 : ((if (((u32Low5 mask &&& 8) == 0)) then bvOneHot (u64Low35 bits &&& 0x202000000) else ((u64Low35 bits &&& 0x202000000) == 0))) = ((!(vertexDegreeInMatching (23 : Fin 25) bits != (match terminalBitPos (23 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 25) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 33) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((mask >>> (certTerminalBitIndex .x).val.toUInt32) &&& 1) == 1)) = true) <;> simp only [d23, cB23 (u64Low35 bits), cZ23 (u64Low35 bits), eb25, eb33, mB23, t23, h0, h1, h2] <;> try decide
  have e24 : (bvOneHot (u64Low35 bits &&& 0x440800000)) = ((!(vertexDegreeInMatching (24 : Fin 25) bits != (match terminalBitPos (24 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)))) := by
    by_cases h0 : (((((bits >>> Nat.toUInt64 23) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h1 : (((((bits >>> Nat.toUInt64 30) &&& (1 : UInt64)) != 0)) = true) <;> by_cases h2 : (((((bits >>> Nat.toUInt64 34) &&& (1 : UInt64)) != 0)) = true) <;> simp only [d24, cB24 (u64Low35 bits), eb23, eb30, eb34, t24, h0, h1, h2] <;> try decide
  have loopHave : ∀ (l : List (Fin 25)), (Id.run do
      for v in l do
        let deg := vertexDegreeInMatching v bits
        let expected :=
          match terminalBitPos v with
          | some pos => if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1
          | none => 1
        if deg != expected then
          return false
      return true)
    = (l.all (fun v => (!(vertexDegreeInMatching v bits != (match terminalBitPos v with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))))) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.forIn_cons, List.all_cons]
      by_cases h : ((vertexDegreeInMatching a bits != (match terminalBitPos a with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1)) = true)
      · simp only [ite_eq_left h, pure_bind]
        simp only [h, Bool.not_true, Bool.false_and]
        rfl
      · simp only [ite_eq_right h, pure_bind] at ih ⊢
        have hc : ((vertexDegreeInMatching a bits != (match terminalBitPos a with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) = false := Bool.eq_false_of_ne_true h
        rw [ih, hc, Bool.not_false, Bool.true_and]
  have hfin : List.finRange 25 =
      [(0 : Fin 25), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
        17, 18, 19, 20, 21, 22, 23, 24] := rfl
  have hU : isDPoleMatchingValid bits mask = ((!(vertexDegreeInMatching (0 : Fin 25) bits != (match terminalBitPos (0 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (1 : Fin 25) bits != (match terminalBitPos (1 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (2 : Fin 25) bits != (match terminalBitPos (2 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (3 : Fin 25) bits != (match terminalBitPos (3 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (4 : Fin 25) bits != (match terminalBitPos (4 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (5 : Fin 25) bits != (match terminalBitPos (5 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (6 : Fin 25) bits != (match terminalBitPos (6 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (7 : Fin 25) bits != (match terminalBitPos (7 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (8 : Fin 25) bits != (match terminalBitPos (8 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (9 : Fin 25) bits != (match terminalBitPos (9 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (10 : Fin 25) bits != (match terminalBitPos (10 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (11 : Fin 25) bits != (match terminalBitPos (11 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (12 : Fin 25) bits != (match terminalBitPos (12 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (13 : Fin 25) bits != (match terminalBitPos (13 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (14 : Fin 25) bits != (match terminalBitPos (14 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (15 : Fin 25) bits != (match terminalBitPos (15 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (16 : Fin 25) bits != (match terminalBitPos (16 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (17 : Fin 25) bits != (match terminalBitPos (17 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (18 : Fin 25) bits != (match terminalBitPos (18 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (19 : Fin 25) bits != (match terminalBitPos (19 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (20 : Fin 25) bits != (match terminalBitPos (20 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (21 : Fin 25) bits != (match terminalBitPos (21 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (22 : Fin 25) bits != (match terminalBitPos (22 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (23 : Fin 25) bits != (match terminalBitPos (23 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && ((!(vertexDegreeInMatching (24 : Fin 25) bits != (match terminalBitPos (24 : Fin 25) with | some pos => (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1) | none => 1))) && true))))))))))))))))))))))))) := by
    have hLoop := loopHave (List.finRange 25)
    rw [hfin] at hLoop
    simp only [List.all_cons, List.all_nil] at hLoop
    exact hLoop
  rw [hU]
  simp only [bvValid0]
  simp only [e00, e01, e02, e03, e04, e05, e06, e07, e08, e09, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, Bool.and_assoc, Bool.and_true]



theorem c5c_uint_valid_exact_extract
    (bits : UInt64) (mask : UInt32)
    (hbits : bits >>> 35 = 0) (hmask : mask >>> 5 = 0)
    (hvalid : isDPoleMatchingValid bits mask = true) :
    exists i : Fin 146,
      And (certMatchingEdgeBits.getD i.val 0 = bits)
        (certMatchingMasks.getD i.val 0 = mask) := by
  apply c5c_bv_valid_exact_uint_extract bits mask hbits hmask
  rw [c5c_bv_uint_valid_eq]
  exact hvalid



end SnarkBounds.CC5MatchingReadback
