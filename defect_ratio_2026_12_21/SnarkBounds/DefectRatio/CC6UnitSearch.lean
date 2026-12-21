module

public import SnarkBounds.DefectRatio.BitMask
public import SnarkBounds.CC4SevenBitSearch
public import SnarkBounds.CC6YLowCut
public import Cubic.GraphData

@[expose] public section

/-!
# Symmetric triple checker for the 19-vertex unit `Z` (`lem:cc6blocks`)

Defines the 19-vertex unit `Z` (internal links `0..24`, entering connector `25..27`,
base edge `f = 28`, leaving connector `29..31`), enumerates its `165` perfect
matchings (`unitWords`), and provides the symmetric hoisted triple checker `checkRowU`
so that `unitWords_bound_check` can be split across small row chunks in `CC6UnitRows0..5`.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph Cubic.GraphData SnarkBounds.CC4SevenBits

abbrev EdgeIndexU := Fin 32

/-- All `25` internal links of the `19`-vertex unit `Z` on `Fin 19`. -/
def unitLinks : List (Nat × Nat) :=
  SnarkBounds.cc6YEdgePairs ++ [(13, 18)]

theorem unitLinks_length : unitLinks.length = 25 := by
  decide

def unitLinkEnds (i : Fin 25) : Fin 19 × Fin 19 :=
  let e := unitLinks.get (Fin.cast unitLinks_length.symm i)
  (Fin.ofNat 19 e.1, Fin.ofNat 19 e.2)

def unitEdgesFinset : Finset (Sym2 (Fin 19)) :=
  ((List.finRange 25).map fun i => s((unitLinkEnds i).1, (unitLinkEnds i).2)).toFinset

def unitGraph : SimpleGraph (Fin 19) :=
  graphOfEdgeFinset unitEdgesFinset

instance : DecidableRel unitGraph.Adj :=
  graphOfEdgeFinsetDecidableAdj unitEdgesFinset

theorem unitGraph_edgeFinset : unitGraph.edgeFinset = unitEdgesFinset :=
  graphOfEdgeFinset_edgeFinset unitEdgesFinset (by decide)

def unitLinkAt (i : Fin 25) : ↥unitGraph.edgeFinset :=
  ⟨s((unitLinkEnds i).1, (unitLinkEnds i).2), by
    rw [unitGraph_edgeFinset, unitEdgesFinset, List.mem_toFinset]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

theorem unitLinkAt_bijective : Function.Bijective unitLinkAt := by
  constructor
  · intro i j h
    have heq : s((unitLinkEnds i).1, (unitLinkEnds i).2) = s((unitLinkEnds j).1, (unitLinkEnds j).2) :=
      congrArg Subtype.val h
    have hall : (List.finRange 25).all (fun a => (List.finRange 25).all fun b =>
        decide (s((unitLinkEnds a).1, (unitLinkEnds a).2) = s((unitLinkEnds b).1, (unitLinkEnds b).2) → a = b)) = true := by
      decide +kernel
    exact of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp hall i (List.mem_finRange i))
        j (List.mem_finRange j)) heq
  · intro e
    have he : e.val ∈ unitEdgesFinset := by
      rw [← unitGraph_edgeFinset]
      exact e.property
    rw [unitEdgesFinset, List.mem_toFinset, List.mem_map] at he
    obtain ⟨i, _, hi⟩ := he
    exact ⟨i, Subtype.ext hi⟩

/-- End-vertices of the `7` dangling edges `(in0, in1, in2, f, out0, out1, out2)`. -/
def unitDanglingVert : Fin 7 → Fin 19
  | 0 => 9
  | 1 => 12
  | 2 => 18
  | 3 => 18
  | 4 => 0
  | 5 => 1
  | 6 => 14

def unitIncidentB (v : Fin 19) (i : EdgeIndexU) : Bool :=
  if h : i.val < 25 then
    decide (v ∈ (unitLinkAt ⟨i.val, h⟩).val)
  else
    decide (v = unitDanglingVert ⟨i.val - 25, by omega⟩)

def IsPerfectMatchingU (M : Finset EdgeIndexU) : Prop :=
  ∀ v : Fin 19, (M.filter fun i => unitIncidentB v i = true).card = 1

instance (M : Finset EdgeIndexU) : Decidable (IsPerfectMatchingU M) := by
  unfold IsPerfectMatchingU
  infer_instance

/-- Vertex-incidence table for vertices `0 .. 18` of the `19`-vertex unit `Z`. -/
def unitIncidence : List (Nat × Nat × Nat) :=
  [ (0, 1, 29), (2, 3, 30), (2, 4, 5), (4, 6, 7), (6, 8, 9),
    (8, 10, 11), (10, 12, 13), (12, 14, 15), (0, 14, 16), (17, 18, 25),
    (17, 19, 20), (19, 21, 22), (21, 23, 26), (1, 9, 24), (11, 18, 31),
    (3, 13, 20), (5, 15, 22), (7, 16, 23), (24, 27, 28) ]

def unitConstraints : List (List Nat × Bool) :=
  unitIncidence.map fun (a, b, c) => ([a, b, c], true)

/-- Exact `165` perfect matchings of `Z` computed by `CC4SevenBits.levelsFrom`. -/
def unitWords : List Nat :=
  levelsFrom unitConstraints 0 32 [0]

theorem unitWords_length : unitWords.length = 165 := by
  decide +kernel

theorem unitWords_lt : ∀ w ∈ unitWords, w < 2 ^ 32 := by
  decide +kernel

/-- Popcount of the `29` counted edges of the unit (`0..24` and `28..31`). -/
def unitCov (u : Nat) : Nat :=
  pc8 (u &&& 255) + pc8 ((u >>> 8) &&& 255) + pc8 ((u >>> 16) &&& 255) +
    pc8 (((u >>> 24) &&& 1) ||| ((u >>> 27) &&& 30))

theorem unitWords_cov_le_13 : ∀ w ∈ unitWords, unitCov w ≤ 13 := by
  decide +kernel

/-- Bit parity of matching `m` on the entering connector `(25, 26, 27)`. -/
def unitOddIn (m : Nat) : Nat :=
  (((m >>> 25) &&& 1) + ((m >>> 26) &&& 1) + ((m >>> 27) &&& 1)) &&& 1

/-- Whether matching `m` uses base edge `f` (`28`). -/
def unitOnF (m : Nat) : Nat :=
  (m >>> 28) &&& 1

/-- Bit parity of matching `m` on the leaving connector `(29, 30, 31)`. -/
def unitOddOut (m : Nat) : Nat :=
  (((m >>> 29) &&& 1) + ((m >>> 30) &&& 1) + ((m >>> 31) &&& 1)) &&& 1

theorem unitWords_parity :
    ∀ w ∈ unitWords, unitOddIn w + unitOnF w + unitOddOut w = 1 ∨
      unitOddIn w + unitOnF w + unitOddOut w = 3 := by
  decide +kernel

/-- Entering connector potential `h(s)` (`1` iff all `3` labels are singletons with a repeat). -/
def unitHS (x y z : Nat) : Nat :=
  let s0 := Nat.beq (((x >>> 25) &&& 1) + ((y >>> 25) &&& 1) + ((z >>> 25) &&& 1)) 1
  let s1 := Nat.beq (((x >>> 26) &&& 1) + ((y >>> 26) &&& 1) + ((z >>> 26) &&& 1)) 1
  let s2 := Nat.beq (((x >>> 27) &&& 1) + ((y >>> 27) &&& 1) + ((z >>> 27) &&& 1)) 1
  let rep := Nat.beq ((x >>> 25) &&& 7) 0 || Nat.beq ((y >>> 25) &&& 7) 0 || Nat.beq ((z >>> 25) &&& 7) 0
  if s0 && s1 && s2 && rep then 1 else 0

/-- Leaving connector potential `h(t)` (`1` iff all `3` labels are singletons with a repeat). -/
def unitHT (x y z : Nat) : Nat :=
  let s0 := Nat.beq (((x >>> 29) &&& 1) + ((y >>> 29) &&& 1) + ((z >>> 29) &&& 1)) 1
  let s1 := Nat.beq (((x >>> 30) &&& 1) + ((y >>> 30) &&& 1) + ((z >>> 30) &&& 1)) 1
  let s2 := Nat.beq (((x >>> 31) &&& 1) + ((y >>> 31) &&& 1) + ((z >>> 31) &&& 1)) 1
  let rep := Nat.beq ((x >>> 29) &&& 7) 0 || Nat.beq ((y >>> 29) &&& 7) 0 || Nat.beq ((z >>> 29) &&& 7) 0
  if s0 && s1 && s2 && rep then 1 else 0

theorem unitHS_comm12 (x y z : Nat) : unitHS x y z = unitHS y x z := by
  unfold unitHS
  have h1 : ((x >>> 25) &&& 1) + ((y >>> 25) &&& 1) = ((y >>> 25) &&& 1) + ((x >>> 25) &&& 1) := by omega
  have h2 : ((x >>> 26) &&& 1) + ((y >>> 26) &&& 1) = ((y >>> 26) &&& 1) + ((x >>> 26) &&& 1) := by omega
  have h3 : ((x >>> 27) &&& 1) + ((y >>> 27) &&& 1) = ((y >>> 27) &&& 1) + ((x >>> 27) &&& 1) := by omega
  have hr : (Nat.beq ((x >>> 25) &&& 7) 0 || Nat.beq ((y >>> 25) &&& 7) 0) =
      (Nat.beq ((y >>> 25) &&& 7) 0 || Nat.beq ((x >>> 25) &&& 7) 0) := Bool.or_comm _ _
  rw [h1, h2, h3, hr]

theorem unitHS_comm23 (x y z : Nat) : unitHS x y z = unitHS x z y := by
  unfold unitHS
  have h1 : ((x >>> 25) &&& 1) + ((y >>> 25) &&& 1) + ((z >>> 25) &&& 1) =
      ((x >>> 25) &&& 1) + ((z >>> 25) &&& 1) + ((y >>> 25) &&& 1) := by omega
  have h2 : ((x >>> 26) &&& 1) + ((y >>> 26) &&& 1) + ((z >>> 26) &&& 1) =
      ((x >>> 26) &&& 1) + ((z >>> 26) &&& 1) + ((y >>> 26) &&& 1) := by omega
  have h3 : ((x >>> 27) &&& 1) + ((y >>> 27) &&& 1) + ((z >>> 27) &&& 1) =
      ((x >>> 27) &&& 1) + ((z >>> 27) &&& 1) + ((y >>> 27) &&& 1) := by omega
  have hr : (Nat.beq ((x >>> 25) &&& 7) 0 || Nat.beq ((y >>> 25) &&& 7) 0 || Nat.beq ((z >>> 25) &&& 7) 0) =
      (Nat.beq ((x >>> 25) &&& 7) 0 || Nat.beq ((z >>> 25) &&& 7) 0 || Nat.beq ((y >>> 25) &&& 7) 0) := by
    rw [Bool.or_assoc, Bool.or_comm (Nat.beq ((y >>> 25) &&& 7) 0), ← Bool.or_assoc]
  rw [h1, h2, h3, hr]

theorem unitHT_comm12 (x y z : Nat) : unitHT x y z = unitHT y x z := by
  unfold unitHT
  have h1 : ((x >>> 29) &&& 1) + ((y >>> 29) &&& 1) = ((y >>> 29) &&& 1) + ((x >>> 29) &&& 1) := by omega
  have h2 : ((x >>> 30) &&& 1) + ((y >>> 30) &&& 1) = ((y >>> 30) &&& 1) + ((x >>> 30) &&& 1) := by omega
  have h3 : ((x >>> 31) &&& 1) + ((y >>> 31) &&& 1) = ((y >>> 31) &&& 1) + ((x >>> 31) &&& 1) := by omega
  have hr : (Nat.beq ((x >>> 29) &&& 7) 0 || Nat.beq ((y >>> 29) &&& 7) 0) =
      (Nat.beq ((y >>> 29) &&& 7) 0 || Nat.beq ((x >>> 29) &&& 7) 0) := Bool.or_comm _ _
  rw [h1, h2, h3, hr]

theorem unitHT_comm23 (x y z : Nat) : unitHT x y z = unitHT x z y := by
  unfold unitHT
  have h1 : ((x >>> 29) &&& 1) + ((y >>> 29) &&& 1) + ((z >>> 29) &&& 1) =
      ((x >>> 29) &&& 1) + ((z >>> 29) &&& 1) + ((y >>> 29) &&& 1) := by omega
  have h2 : ((x >>> 30) &&& 1) + ((y >>> 30) &&& 1) + ((z >>> 30) &&& 1) =
      ((x >>> 30) &&& 1) + ((z >>> 30) &&& 1) + ((y >>> 30) &&& 1) := by omega
  have h3 : ((x >>> 31) &&& 1) + ((y >>> 31) &&& 1) + ((z >>> 31) &&& 1) =
      ((x >>> 31) &&& 1) + ((z >>> 31) &&& 1) + ((y >>> 31) &&& 1) := by omega
  have hr : (Nat.beq ((x >>> 29) &&& 7) 0 || Nat.beq ((y >>> 29) &&& 7) 0 || Nat.beq ((z >>> 29) &&& 7) 0) =
      (Nat.beq ((x >>> 29) &&& 7) 0 || Nat.beq ((z >>> 29) &&& 7) 0 || Nat.beq ((y >>> 29) &&& 7) 0) := by
    rw [Bool.or_assoc, Bool.or_comm (Nat.beq ((y >>> 29) &&& 7) 0), ← Bool.or_assoc]
  rw [h1, h2, h3, hr]

/-- Equivalence between `unitH3` and explicit 3-bit repeat formula `(b0 ||| b1 ||| b2 ≠ 7)`. -/
private theorem unitH3_3bit_check :
    (List.range 8).all (fun a => (List.range 8).all fun b => (List.range 8).all fun c =>
      let b0 := (a &&& 1) + 2 * (b &&& 1) + 4 * (c &&& 1)
      let b1 := ((a >>> 1) &&& 1) + 2 * ((b >>> 1) &&& 1) + 4 * ((c >>> 1) &&& 1)
      let b2 := ((a >>> 2) &&& 1) + 2 * ((b >>> 2) &&& 1) + 4 * ((c >>> 2) &&& 1)
      let s0 := Nat.beq b0 1 || Nat.beq b0 2 || Nat.beq b0 4
      let s1 := Nat.beq b1 1 || Nat.beq b1 2 || Nat.beq b1 4
      let s2 := Nat.beq b2 1 || Nat.beq b2 2 || Nat.beq b2 4
      let r1 := if s0 && s1 && s2 && !Nat.beq (b0 ||| b1 ||| b2) 7 then 1 else 0
      let r0 := if Nat.beq ((a &&& 1) + (b &&& 1) + (c &&& 1)) 1 &&
          Nat.beq (((a >>> 1) &&& 1) + ((b >>> 1) &&& 1) + ((c >>> 1) &&& 1)) 1 &&
          Nat.beq (((a >>> 2) &&& 1) + ((b >>> 2) &&& 1) + ((c >>> 2) &&& 1)) 1 &&
          (Nat.beq a 0 || Nat.beq b 0 || Nat.beq c 0) then 1 else 0
      Nat.beq r0 r1) = true := by
  decide +kernel

private theorem and_seven_lt (n : Nat) : (n &&& 7) < 8 := by
  have hle : n &&& 7 ≤ 7 := Nat.and_le_right
  omega

private theorem shift_and_seven_bit (n base j : Nat) (hj : j ≤ 2) :
    (((n >>> base) &&& 7) >>> j) &&& 1 = (n >>> (base + j)) &&& 1 := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b = 0
  · subst hb
    have hj7 : ((7 : Nat).testBit j) = true := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_one_zero,
      Nat.add_zero, Bool.and_true, hj7]
  · have h1b : (1 : Nat).testBit b = false :=
      Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb)
    rw [Nat.testBit_and, Nat.testBit_and, h1b, Bool.and_false, Bool.and_false]

theorem unitHS_eq_explicit (x y z : Nat) :
    unitHS x y z =
      let b0 := ((x >>> 25) &&& 1) + 2 * ((y >>> 25) &&& 1) + 4 * ((z >>> 25) &&& 1)
      let b1 := ((x >>> 26) &&& 1) + 2 * ((y >>> 26) &&& 1) + 4 * ((z >>> 26) &&& 1)
      let b2 := ((x >>> 27) &&& 1) + 2 * ((y >>> 27) &&& 1) + 4 * ((z >>> 27) &&& 1)
      let s0 := Nat.beq b0 1 || Nat.beq b0 2 || Nat.beq b0 4
      let s1 := Nat.beq b1 1 || Nat.beq b1 2 || Nat.beq b1 4
      let s2 := Nat.beq b2 1 || Nat.beq b2 2 || Nat.beq b2 4
      if s0 && s1 && s2 && !Nat.beq (b0 ||| b1 ||| b2) 7 then 1 else 0 := by
  let a := (x >>> 25) &&& 7
  let b := (y >>> 25) &&& 7
  let c := (z >>> 25) &&& 7
  have ha := List.mem_range.mpr (and_seven_lt (x >>> 25))
  have hb := List.mem_range.mpr (and_seven_lt (y >>> 25))
  have hc := List.mem_range.mpr (and_seven_lt (z >>> 25))
  have hchk := Nat.beq_eq.mp (of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp unitH3_3bit_check a ha) b hb) c hc))
  have ha0 : a &&& 1 = (x >>> 25) &&& 1 := by simpa [a] using shift_and_seven_bit x 25 0 (by decide)
  have hb0 : b &&& 1 = (y >>> 25) &&& 1 := by simpa [b] using shift_and_seven_bit y 25 0 (by decide)
  have hc0 : c &&& 1 = (z >>> 25) &&& 1 := by simpa [c] using shift_and_seven_bit z 25 0 (by decide)
  have ha1 : (a >>> 1) &&& 1 = (x >>> 26) &&& 1 := by simpa [a] using shift_and_seven_bit x 25 1 (by decide)
  have hb1 : (b >>> 1) &&& 1 = (y >>> 26) &&& 1 := by simpa [b] using shift_and_seven_bit y 25 1 (by decide)
  have hc1 : (c >>> 1) &&& 1 = (z >>> 26) &&& 1 := by simpa [c] using shift_and_seven_bit z 25 1 (by decide)
  have ha2 : (a >>> 2) &&& 1 = (x >>> 27) &&& 1 := by simpa [a] using shift_and_seven_bit x 25 2 (by decide)
  have hb2 : (b >>> 2) &&& 1 = (y >>> 27) &&& 1 := by simpa [b] using shift_and_seven_bit y 25 2 (by decide)
  have hc2 : (c >>> 2) &&& 1 = (z >>> 27) &&& 1 := by simpa [c] using shift_and_seven_bit z 25 2 (by decide)
  dsimp only [unitHS]
  rw [← ha0, ← hb0, ← hc0, ← ha1, ← hb1, ← hc1, ← ha2, ← hb2, ← hc2]
  exact hchk

theorem unitHT_eq_explicit (x y z : Nat) :
    unitHT x y z =
      let b0 := ((x >>> 29) &&& 1) + 2 * ((y >>> 29) &&& 1) + 4 * ((z >>> 29) &&& 1)
      let b1 := ((x >>> 30) &&& 1) + 2 * ((y >>> 30) &&& 1) + 4 * ((z >>> 30) &&& 1)
      let b2 := ((x >>> 31) &&& 1) + 2 * ((y >>> 31) &&& 1) + 4 * ((z >>> 31) &&& 1)
      let s0 := Nat.beq b0 1 || Nat.beq b0 2 || Nat.beq b0 4
      let s1 := Nat.beq b1 1 || Nat.beq b1 2 || Nat.beq b1 4
      let s2 := Nat.beq b2 1 || Nat.beq b2 2 || Nat.beq b2 4
      if s0 && s1 && s2 && !Nat.beq (b0 ||| b1 ||| b2) 7 then 1 else 0 := by
  let a := (x >>> 29) &&& 7
  let b := (y >>> 29) &&& 7
  let c := (z >>> 29) &&& 7
  have ha := List.mem_range.mpr (and_seven_lt (x >>> 29))
  have hb := List.mem_range.mpr (and_seven_lt (y >>> 29))
  have hc := List.mem_range.mpr (and_seven_lt (z >>> 29))
  have hchk := Nat.beq_eq.mp (of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp unitH3_3bit_check a ha) b hb) c hc))
  have ha0 : a &&& 1 = (x >>> 29) &&& 1 := by simpa [a] using shift_and_seven_bit x 29 0 (by decide)
  have hb0 : b &&& 1 = (y >>> 29) &&& 1 := by simpa [b] using shift_and_seven_bit y 29 0 (by decide)
  have hc0 : c &&& 1 = (z >>> 29) &&& 1 := by simpa [c] using shift_and_seven_bit z 29 0 (by decide)
  have ha1 : (a >>> 1) &&& 1 = (x >>> 30) &&& 1 := by simpa [a] using shift_and_seven_bit x 29 1 (by decide)
  have hb1 : (b >>> 1) &&& 1 = (y >>> 30) &&& 1 := by simpa [b] using shift_and_seven_bit y 29 1 (by decide)
  have hc1 : (c >>> 1) &&& 1 = (z >>> 30) &&& 1 := by simpa [c] using shift_and_seven_bit z 29 1 (by decide)
  have ha2 : (a >>> 2) &&& 1 = (x >>> 31) &&& 1 := by simpa [a] using shift_and_seven_bit x 29 2 (by decide)
  have hb2 : (b >>> 2) &&& 1 = (y >>> 31) &&& 1 := by simpa [b] using shift_and_seven_bit y 29 2 (by decide)
  have hc2 : (c >>> 2) &&& 1 = (z >>> 31) &&& 1 := by simpa [c] using shift_and_seven_bit z 29 2 (by decide)
  dsimp only [unitHT]
  rw [← ha0, ← hb0, ← hc0, ← ha1, ← hb1, ← hc1, ← ha2, ← hb2, ← hc2]
  exact hchk

/-- Properness condition of `FINITE_ARGUMENTS.md` for `(x, y, z)`. -/
def unitProperB (x y z : Nat) : Bool :=
  Nat.beq (unitOddIn x + unitOnF x + unitOddOut x) 1 &&
  Nat.beq (unitOddIn y + unitOnF y + unitOddOut y) 1 &&
  Nat.beq (unitOddIn z + unitOnF z + unitOddOut z) 1 &&
  Nat.beq (unitOddOut x + unitOddOut y + unitOddOut z) 1 &&
  Nat.beq (unitOnF x + unitOnF y + unitOnF z) 1

theorem unitProperB_comm12 (x y z : Nat) : unitProperB x y z = unitProperB y x z := by
  unfold unitProperB
  have h1 : (Nat.beq (unitOddIn x + unitOnF x + unitOddOut x) 1 &&
      Nat.beq (unitOddIn y + unitOnF y + unitOddOut y) 1) =
      (Nat.beq (unitOddIn y + unitOnF y + unitOddOut y) 1 &&
      Nat.beq (unitOddIn x + unitOnF x + unitOddOut x) 1) := Bool.and_comm _ _
  have h2 : unitOddOut x + unitOddOut y = unitOddOut y + unitOddOut x := by omega
  have h3 : unitOnF x + unitOnF y = unitOnF y + unitOnF x := by omega
  rw [h1, h2, h3]

theorem unitProperB_comm23 (x y z : Nat) : unitProperB x y z = unitProperB x z y := by
  unfold unitProperB
  have h1 : (Nat.beq (unitOddIn y + unitOnF y + unitOddOut y) 1 &&
      Nat.beq (unitOddIn z + unitOnF z + unitOddOut z) 1) =
      (Nat.beq (unitOddIn z + unitOnF z + unitOddOut z) 1 &&
      Nat.beq (unitOddIn y + unitOnF y + unitOddOut y) 1) := Bool.and_comm _ _
  have h2 : unitOddOut x + unitOddOut y + unitOddOut z =
      unitOddOut x + unitOddOut z + unitOddOut y := by omega
  have h3 : unitOnF x + unitOnF y + unitOnF z = unitOnF x + unitOnF z + unitOnF y := by omega
  simp only [Bool.and_assoc] at *
  rw [← Bool.and_assoc (Nat.beq (unitOddIn y + unitOnF y + unitOddOut y) 1), h1, Bool.and_assoc, h2, h3]

/-- Hoisted pair checker for the 19-vertex unit inequality. -/
def ok3UPair (ab s25 s26 s27 rIn s29 s30 s31 rOut : Nat)
    (propXY : Bool) (outXY fXY : Nat) (z : Nat) : Bool :=
  let cov := unitCov (ab ||| z)
  if Nat.ble cov 26 then true
  else
    let c := 29 - cov
    let k := outXY + unitOddOut z
    let absK1 := if 1 ≤ k then k - 1 else 1 - k
    let pz := Nat.beq (unitOddIn z + unitOnF z + unitOddOut z) 1
    let proper := propXY && pz && Nat.beq k 1 && Nat.beq (fXY + unitOnF z) 1
    let rhs := if proper then absK1 else max absK1 1
    let hs := if Nat.beq (s25 + ((z >>> 25) &&& 1)) 1 &&
        Nat.beq (s26 + ((z >>> 26) &&& 1)) 1 &&
        Nat.beq (s27 + ((z >>> 27) &&& 1)) 1 &&
        (Nat.beq rIn 1 || Nat.beq ((z >>> 25) &&& 7) 0) then 1 else 0
    let ht := if Nat.beq (s29 + ((z >>> 29) &&& 1)) 1 &&
        Nat.beq (s30 + ((z >>> 30) &&& 1)) 1 &&
        Nat.beq (s31 + ((z >>> 31) &&& 1)) 1 &&
        (Nat.beq rOut 1 || Nat.beq ((z >>> 29) &&& 7) 0) then 1 else 0
    Nat.ble (rhs + hs) (c + ht)

def ok3U (x y z : Nat) : Bool :=
  let cov := unitCov (x ||| y ||| z)
  if Nat.ble cov 26 then true
  else
    let c := 29 - cov
    let k := unitOddOut x + unitOddOut y + unitOddOut z
    let absK1 := if 1 ≤ k then k - 1 else 1 - k
    let rhs := if unitProperB x y z then absK1 else max absK1 1
    Nat.ble (rhs + unitHS x y z) (c + unitHT x y z)

theorem ok3UPair_eq_ok3U (x y z : Nat) :
    ok3UPair (x ||| y)
      (((x >>> 25) &&& 1) + ((y >>> 25) &&& 1))
      (((x >>> 26) &&& 1) + ((y >>> 26) &&& 1))
      (((x >>> 27) &&& 1) + ((y >>> 27) &&& 1))
      (if Nat.beq ((x >>> 25) &&& 7) 0 || Nat.beq ((y >>> 25) &&& 7) 0 then 1 else 0)
      (((x >>> 29) &&& 1) + ((y >>> 29) &&& 1))
      (((x >>> 30) &&& 1) + ((y >>> 30) &&& 1))
      (((x >>> 31) &&& 1) + ((y >>> 31) &&& 1))
      (if Nat.beq ((x >>> 29) &&& 7) 0 || Nat.beq ((y >>> 29) &&& 7) 0 then 1 else 0)
      (Nat.beq (unitOddIn x + unitOnF x + unitOddOut x) 1 &&
       Nat.beq (unitOddIn y + unitOnF y + unitOddOut y) 1)
      (unitOddOut x + unitOddOut y)
      (unitOnF x + unitOnF y) z = ok3U x y z := by
  unfold ok3UPair ok3U unitProperB unitHS unitHT
  have h1 : Nat.beq (if Nat.beq ((x >>> 25) &&& 7) 0 || Nat.beq ((y >>> 25) &&& 7) 0 then 1 else 0) 1 =
      (Nat.beq ((x >>> 25) &&& 7) 0 || Nat.beq ((y >>> 25) &&& 7) 0) := by
    cases Nat.beq ((x >>> 25) &&& 7) 0 || Nat.beq ((y >>> 25) &&& 7) 0 <;> rfl
  have h2 : Nat.beq (if Nat.beq ((x >>> 29) &&& 7) 0 || Nat.beq ((y >>> 29) &&& 7) 0 then 1 else 0) 1 =
      (Nat.beq ((x >>> 29) &&& 7) 0 || Nat.beq ((y >>> 29) &&& 7) 0) := by
    cases Nat.beq ((x >>> 29) &&& 7) 0 || Nat.beq ((y >>> 29) &&& 7) 0 <;> rfl
  simp only [h1, h2, Nat.add_assoc, Bool.and_assoc, Bool.or_assoc]

theorem ok3U_comm12 (x y z : Nat) : ok3U x y z = ok3U y x z := by
  unfold ok3U
  have hu : x ||| y = y ||| x := Nat.or_comm x y
  have hk : unitOddOut x + unitOddOut y = unitOddOut y + unitOddOut x := by omega
  rw [hu, hk, unitProperB_comm12, unitHS_comm12, unitHT_comm12]

theorem ok3U_comm23 (x y z : Nat) : ok3U x y z = ok3U x z y := by
  unfold ok3U
  have hu : ((x ||| y) ||| z) = ((x ||| z) ||| y) := by
    rw [Nat.or_assoc, Nat.or_comm y z, ← Nat.or_assoc]
  have hk : unitOddOut x + unitOddOut y + unitOddOut z =
      unitOddOut x + unitOddOut z + unitOddOut y := by omega
  simp only [hu, hk, unitProperB_comm23, unitHS_comm23, unitHT_comm23]

private theorem unitCov_eq_popcount (u : Nat) :
    unitCov u =
      (SnarkBounds.popcountFuel 8 (u &&& 255)) + (SnarkBounds.popcountFuel 8 ((u >>> 8) &&& 255)) +
      (SnarkBounds.popcountFuel 8 ((u >>> 16) &&& 255)) +
      (SnarkBounds.popcountFuel 8 (((u >>> 24) &&& 1) ||| ((u >>> 27) &&& 30))) := by
  unfold unitCov
  have h1 : u &&& 255 < 256 := Nat.lt_succ_iff.mpr Nat.and_le_right
  have h2 : (u >>> 8) &&& 255 < 256 := Nat.lt_succ_iff.mpr Nat.and_le_right
  have h3 : (u >>> 16) &&& 255 < 256 := Nat.lt_succ_iff.mpr Nat.and_le_right
  have h4a : (u >>> 24) &&& 1 < 2 ^ 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have h4b : (u >>> 27) &&& 30 < 2 ^ 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have h4 : (((u >>> 24) &&& 1) ||| ((u >>> 27) &&& 30)) < 256 := by
    change (((u >>> 24) &&& 1) ||| ((u >>> 27) &&& 30)) < 2 ^ 8
    exact Nat.or_lt_two_pow h4a h4b
  rw [pc8_spec _ h1, pc8_spec _ h2, pc8_spec _ h3, pc8_spec _ h4]

private theorem popcountFuel_8_or_le (a b : Nat) :
    SnarkBounds.popcountFuel 8 (a ||| b) ≤
      SnarkBounds.popcountFuel 8 a + SnarkBounds.popcountFuel 8 b := by
  rw [popcountFuel_eq_sum, popcountFuel_eq_sum, popcountFuel_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  simp only [Nat.testBit_or]
  cases a.testBit k <;> cases b.testBit k <;> decide

private theorem unitCov_or_le (a b : Nat) :
    unitCov (a ||| b) ≤ unitCov a + unitCov b := by
  rw [unitCov_eq_popcount, unitCov_eq_popcount, unitCov_eq_popcount]
  have ha : (a ||| b) &&& 255 = (a &&& 255) ||| (b &&& 255) := by
    apply Nat.eq_of_testBit_eq; intro k; simp [Bool.and_or_distrib_right]
  have hb : ((a ||| b) >>> 8) &&& 255 = ((a >>> 8) &&& 255) ||| ((b >>> 8) &&& 255) := by
    apply Nat.eq_of_testBit_eq; intro k; simp [Bool.and_or_distrib_right]
  have hc : ((a ||| b) >>> 16) &&& 255 = ((a >>> 16) &&& 255) ||| ((b >>> 16) &&& 255) := by
    apply Nat.eq_of_testBit_eq; intro k; simp [Bool.and_or_distrib_right]
  have hd : ((((a ||| b) >>> 24) &&& 1) ||| (((a ||| b) >>> 27) &&& 30)) =
      (((a >>> 24) &&& 1) ||| ((a >>> 27) &&& 30)) |||
      (((b >>> 24) &&& 1) ||| ((b >>> 27) &&& 30)) := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight]
    cases a.testBit (24 + k) <;> cases b.testBit (24 + k) <;>
      cases a.testBit (27 + k) <;> cases b.testBit (27 + k) <;>
      cases (Nat.testBit 1 k) <;> cases (Nat.testBit 30 k) <;> rfl
  rw [ha, hb, hc, hd]
  have p1 := popcountFuel_8_or_le (a &&& 255) (b &&& 255)
  have p2 := popcountFuel_8_or_le ((a >>> 8) &&& 255) ((b >>> 8) &&& 255)
  have p3 := popcountFuel_8_or_le ((a >>> 16) &&& 255) ((b >>> 16) &&& 255)
  have p4 := popcountFuel_8_or_le (((a >>> 24) &&& 1) ||| ((a >>> 27) &&& 30))
    (((b >>> 24) &&& 1) ||| ((b >>> 27) &&& 30))
  omega

private theorem ok3U_of_cov_le_13 (a b z : Nat)
    (hab : unitCov (a ||| b) ≤ 13) (hz : unitCov z ≤ 13) : ok3U a b z = true := by
  have hle : unitCov (a ||| b ||| z) ≤ 26 := by
    have := unitCov_or_le (a ||| b) z
    omega
  unfold ok3U
  simp [Nat.ble_eq.mpr hle]

def checkTailU (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs =>
    (Nat.ble (unitCov (a ||| b)) 13 ||
      (b :: bs).all (ok3UPair (a ||| b)
        (((a >>> 25) &&& 1) + ((b >>> 25) &&& 1))
        (((a >>> 26) &&& 1) + ((b >>> 26) &&& 1))
        (((a >>> 27) &&& 1) + ((b >>> 27) &&& 1))
        (if Nat.beq ((a >>> 25) &&& 7) 0 || Nat.beq ((b >>> 25) &&& 7) 0 then 1 else 0)
        (((a >>> 29) &&& 1) + ((b >>> 29) &&& 1))
        (((a >>> 30) &&& 1) + ((b >>> 30) &&& 1))
        (((a >>> 31) &&& 1) + ((b >>> 31) &&& 1))
        (if Nat.beq ((a >>> 29) &&& 7) 0 || Nat.beq ((b >>> 29) &&& 7) 0 then 1 else 0)
        (Nat.beq (unitOddIn a + unitOnF a + unitOddOut a) 1 &&
         Nat.beq (unitOddIn b + unitOnF b + unitOddOut b) 1)
        (unitOddOut a + unitOddOut b)
        (unitOnF a + unitOnF b))) &&
    checkTailU a bs

def checkRowU (i : Nat) : Bool :=
  match unitWords.drop i with
  | [] => true
  | a :: rest => checkTailU a (a :: rest)

private theorem checkTailU_sound (a : Nat) (l : List Nat) (hl_cov : ∀ z ∈ l, unitCov z ≤ 13)
    (hchk : checkTailU a l = true) : ∀ b ∈ l, ∀ c ∈ l, ok3U a b c = true := by
  induction l with
  | nil => intro b hb; cases hb
  | cons x xs ih =>
    rw [checkTailU, Bool.and_eq_true, Bool.or_eq_true] at hchk
    obtain ⟨hpair, htail⟩ := hchk
    have hfirst : ∀ c ∈ x :: xs, ok3U a x c = true := by
      intro c hc
      rcases hpair with hcov | hall
      · rw [Nat.ble_eq] at hcov
        exact ok3U_of_cov_le_13 a x c hcov (hl_cov c hc)
      · rw [List.all_eq_true] at hall
        rw [← ok3UPair_eq_ok3U a x c]
        exact hall c hc
    have hrest : ∀ b ∈ xs, ∀ c ∈ xs, ok3U a b c = true :=
      ih (fun z hz => hl_cov z (List.mem_cons_of_mem x hz)) htail
    intro b hb c hc
    rcases List.mem_cons.mp hb with hbx | hb_xs
    · rw [hbx]
      exact hfirst c hc
    · rcases List.mem_cons.mp hc with hcx | hc_xs
      · rw [hcx, ok3U_comm23]
        exact hfirst b (List.mem_cons_of_mem x hb_xs)
      · exact hrest b hb_xs c hc_xs

private theorem ok3U_drop (hrows : ∀ i, i < 165 → checkRowU i = true) (i : Nat)
    (hi : ∀ j, i ≤ j → j < 165 → checkRowU j = true) :
    ∀ x ∈ unitWords.drop i, ∀ y ∈ unitWords.drop i, ∀ z ∈ unitWords.drop i,
      ok3U x y z = true := by
  have hlen : unitWords.length = 165 := unitWords_length
  match hm : 165 - i with
  | 0 =>
    have hi165 : 165 ≤ i := by omega
    have hdrop : unitWords.drop i = [] := List.drop_of_length_le (by omega)
    intro x hx; rw [hdrop] at hx; cases hx
  | _ + 1 =>
    have hi_lt : i < 165 := by omega
    have hdrop_ne : i < unitWords.length := by omega
    have hdrop : unitWords.drop i = unitWords[i] :: unitWords.drop (i + 1) :=
      List.drop_eq_getElem_cons hdrop_ne
    have hrow := hi i (Nat.le_refl i) hi_lt
    unfold checkRowU at hrow
    rw [hdrop] at hrow
    have hcov_drop : ∀ z ∈ unitWords[i] :: unitWords.drop (i + 1), unitCov z ≤ 13 := by
      intro z hz
      rw [← hdrop] at hz
      exact unitWords_cov_le_13 z (List.mem_of_mem_drop hz)
    have hfirst := checkTailU_sound unitWords[i] (unitWords[i] :: unitWords.drop (i + 1)) hcov_drop hrow
    have ih := ok3U_drop hrows (i + 1) (fun j hj1 hj2 => hi j (by omega) hj2)
    rw [hdrop]
    intro x hx y hy z hz
    rcases List.mem_cons.mp hx with hxi | hx'
    · rw [hxi]; exact hfirst y hy z hz
    · rcases List.mem_cons.mp hy with hyi | hy'
      · rw [hyi, ok3U_comm12]; exact hfirst x hx z hz
      · rcases List.mem_cons.mp hz with hzi | hz'
        · rw [hzi, ok3U_comm23, ok3U_comm12]; exact hfirst x hx y hy
        · exact ih x hx' y hy' z hz'
termination_by 165 - i

theorem ok3U_all_of_rows (hrows : ∀ i, i < 165 → checkRowU i = true) :
    ∀ x ∈ unitWords, ∀ y ∈ unitWords, ∀ z ∈ unitWords, ok3U x y z = true := by
  simpa only [List.drop_zero] using ok3U_drop hrows 0 (fun j _ hj => hrows j hj)

end SnarkBounds.DefectRatio
