module

public import SnarkBounds.CC5Construction
public import SnarkBounds.CC5MatchingBase
public import Cubic.Basic

@[expose] public section


/-!
# Column-state reflection for the CC5 lift cut bound (helper)

Goal: reflect an arbitrary shore `X` of `cc5Lift n` into the circular
paired-column walk over `CC5CutAuto` states and prove the exact
boundary-cost accounting identity

  `(boundary (cc5Lift n) X).card = closedWalkCost (colWalk n X)`

together with the budget consequences (every step is a budget edge,
all visited states lie in the verified `dPairedMasks` table).

The excursion-shore classification of the single positive block
(a cost-`<= 4` empty/full excursion has (finite) shore `<= 2`) is the
remaining finite-check gap; it is stated explicitly in Section 6.
-/

namespace SnarkBounds
namespace CC5CutAuto

open Finset SimpleGraph

/-! ## 1. Vertex-mask encoding of a column fiber -/

/-- Membership predicate of the `(c, side)` fiber of `X`, as a `Bool`
function on `Fin 25` (mirrors `pvSel` in `CC5PoleValid`). -/
def colPred (n : Nat) (c : Fin (4 * n)) (side : CC5Side)
    (X : Finset (CC5Vertex n)) (z : Fin 25) : Bool :=
  decide ((⟨c, side, z⟩ : CC5Vertex n) ∈ X)

/-- Bitmask of the `(c, side)` fiber of `X` (mirrors `pvNat`). -/
def colMask (n : Nat) (c : Fin (4 * n)) (side : CC5Side)
    (X : Finset (CC5Vertex n)) : Nat :=
  (List.finRange 25).foldl
    (fun acc k => if colPred n c side X k then acc ||| 2 ^ k.val else acc) 0

/-- Fold characterization (copy of `pv_foldl_testBit` at `Fin 25`). -/
theorem colFold_testBit (P : Fin 25 → Bool) (l : List (Fin 25))
    (acc j : Nat) :
    (((l.foldl (fun a k => if P k then a ||| 2 ^ k.val else a) acc).testBit j) =
      true) ↔
    ((acc.testBit j = true) ∨ (∃ k ∈ l, P k = true ∧ k.val = j)) := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih]
    by_cases hP : P hd = true
    · rw [ite_eq_left hP, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq]
      simp only [List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨k, hk, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hd, Or.inl rfl, hP, h⟩
        · exact Or.inr ⟨k, Or.inr hk, h1, h2⟩
      · rintro (h | ⟨k, rfl | hk, h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨k, hk, h1, h2⟩
    · rw [ite_eq_right hP]
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨k, hk, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inr hk, h1, h2⟩
      · rintro (h | ⟨k, rfl | hk, h1, h2⟩)
        · exact Or.inl h
        · exact absurd h1 hP
        · exact Or.inr ⟨k, hk, h1, h2⟩

/-- Test-bit characterization of the column mask. -/
theorem colMask_testBit (n : Nat) (c : Fin (4 * n)) (side : CC5Side)
    (X : Finset (CC5Vertex n)) (j : Nat) :
    ((colMask n c side X).testBit j = true) ↔
      (∃ k : Fin 25, colPred n c side X k = true ∧ k.val = j) := by
  rw [colMask, colFold_testBit, Nat.zero_testBit]
  constructor
  · rintro (hfalse | ⟨k, hk, h1, h2⟩)
    · exact absurd hfalse (by decide)
    · exact ⟨k, h1, h2⟩
  · rintro ⟨k, h1, h2⟩
    exact Or.inr ⟨k, List.mem_finRange k, h1, h2⟩

/-- The column mask lies in the 25-bit range. -/
theorem colMask_lt (n : Nat) (c : Fin (4 * n)) (side : CC5Side)
    (X : Finset (CC5Vertex n)) : colMask n c side X < 2 ^ 25 := by
  apply Nat.lt_of_testBit (i := 25)
  · -- bit 25 of the mask is false: any witness would have val 25, impossible
    by_cases h : (colMask n c side X).testBit 25 = true
    · obtain ⟨k, _, hk2⟩ := (colMask_testBit n c side X 25).mp h
      have := k.isLt
      omega
    · exact Bool.eq_false_of_ne_true h
  · -- bit 25 of 2^25 is true
    rw [Nat.testBit_two_pow, decide_eq_true_eq]
  · -- higher bits agree (both false)
    intro j hj
    have hmask : (colMask n c side X).testBit j = false := by
      by_cases h : (colMask n c side X).testBit j = true
      · obtain ⟨k, _, hk2⟩ := (colMask_testBit n c side X j).mp h
        have := k.isLt
        omega
      · exact Bool.eq_false_of_ne_true h
    have hpow : ((2 : Nat) ^ 25).testBit j = false :=
      Nat.testBit_eq_false_of_lt (by
        calc (2 : Nat) ^ 25 < 2 ^ j := Nat.pow_lt_pow_right (by decide) hj
        _ = 2 ^ j := rfl)
    rw [hmask, hpow]

/-- The fiber finset of one pole. -/
def colFin (n : Nat) (c : Fin (4 * n)) (side : CC5Side)
    (X : Finset (CC5Vertex n)) : Finset DVertexCC5 :=
  Finset.univ.filter (fun z => (⟨c, side, z⟩ : CC5Vertex n) ∈ X)

/-- Paired-column state of column `c`. -/
def colState (n : Nat) (X : Finset (CC5Vertex n)) (c : Fin (4 * n)) :
    Nat × Nat :=
  (colMask n c .A X, colMask n c .B X)

/-- Circular list of column states in index order. -/
def colWalk (n : Nat) (X : Finset (CC5Vertex n)) : List (Nat × Nat) :=
  (List.finRange (4 * n)).map (colState n X)

theorem colWalk_length (n : Nat) (X : Finset (CC5Vertex n)) :
    (colWalk n X).length = 4 * n := by
  simp [colWalk]

/-- `cc5Next` has no fixed point for `n ≥ 2`. -/
lemma cc5Next_ne_self (n : Nat) [NeZero (4 * n)] (_hn : 2 ≤ n)
    (i : Fin (4 * n)) : cc5Next n i ≠ i := by
  intro hi
  have hv := congrArg Fin.val hi
  dsimp [cc5Next] at hv
  by_cases hlast : i.val + 1 = 4 * n
  · rw [hlast, Nat.mod_self] at hv
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < 4 * n)] at hv
    omega

/-! ## 3. Edge partition (accounting proof) -/

/-- Cast of a small number to `Fin 25` equals the explicit pair. -/
theorem natCast_fin25_eq_mk (a : Nat) (ha : a < 25) :
    (Fin.ofNat 25 a = ⟨a, ha⟩) := by
  apply Fin.ext
  change a % 25 = a
  rw [Nat.mod_eq_of_lt ha]

/-- Casts below 25 are injective. -/
theorem fin25_cast_inj {a b : Nat} (ha : a < 25) (hb : b < 25)
    (h : (Fin.ofNat 25 a = Fin.ofNat 25 b)) : a = b := by
  have hval := congrArg Fin.val h
  change a % 25 = b % 25 at hval
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
  exact hval

/-- Map from ordered pairs to pole edges. -/
def pairToD (p : Nat × Nat) : Sym2 DVertexCC5 :=
  s(Fin.ofNat 25 p.1, Fin.ofNat 25 p.2)

theorem cc5ColSeamEdges_card (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (c : Fin (4 * n)) : (cc5ColSeamEdges n c).card = 4 := by
  have hne_self : cc5Next n c ≠ c := cc5Next_ne_self n hn c
  have hAB : CC5Side.A ≠ CC5Side.B := by decide
  have huv : dTerminalVertex DTerminal.u ≠ dTerminalVertex DTerminal.v :=
    fun h => (by decide : DTerminal.u ≠ DTerminal.v) (dTerminalVertex_injective h)
  have hyu : dTerminalVertex DTerminal.y ≠ dTerminalVertex DTerminal.u :=
    fun h => (by decide : DTerminal.y ≠ DTerminal.u) (dTerminalVertex_injective h)
  have e12 : s((⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n)) ≠
      s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv (cc5Vertex_eq_of_eq h1)
    · exact hAB (cc5Side_eq_of_eq h1)
  have e13 : s((⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n)) ≠
      s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hAB (cc5Side_eq_of_eq h1)
    · exact hne_self (cc5Col_eq_of_eq h1).symm
  have e14 : s((⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n)) ≠
      s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hAB (cc5Side_eq_of_eq h1)
    · exact hne_self (cc5Col_eq_of_eq h1).symm
  have e23 : s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)) ≠
      s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hAB (cc5Side_eq_of_eq h1)
    · exact hne_self (cc5Col_eq_of_eq h1).symm
  have e24 : s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)) ≠
      s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hAB (cc5Side_eq_of_eq h1)
    · exact hne_self (cc5Col_eq_of_eq h1).symm
  have e34 : s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)) ≠
      s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hyu (cc5Vertex_eq_of_eq h1)
    · exact hne_self (cc5Col_eq_of_eq h1).symm
  have hset : cc5ColSeamEdges n c =
      {s((⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n),
        (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n)),
       s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
        (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)),
       s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)),
       s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n))} := rfl
  have hnot1 : s((⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n)) ∉
      ({s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
        (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)),
       s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)),
       s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n))} :
        Finset (Sym2 (CC5Vertex n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨e12, e13, e14⟩
  have hnot2 : s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)) ∉
      ({s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)),
       s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n))} :
        Finset (Sym2 (CC5Vertex n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨e23, e24⟩
  have hnot3 : s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)) ∉
      ({s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n))} :
        Finset (Sym2 (CC5Vertex n))) := by
    simp only [Finset.mem_singleton]
    exact e34
  rw [hset, Finset.card_insert_of_notMem hnot1,
    Finset.card_insert_of_notMem hnot2,
    Finset.card_insert_of_notMem hnot3, Finset.card_singleton]

/-- The three seam non-membership facts (shared by card and piece counts). -/
theorem seam_not_mem_all (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (c : Fin (4 * n)) :
    s((⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n)) ∉
      ({s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
        (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)),
       s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)),
       s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n))} :
        Finset (Sym2 (CC5Vertex n))) ∧
    s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)) ∉
      ({s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)),
       s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n))} :
        Finset (Sym2 (CC5Vertex n))) ∧
    s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)) ∉
      ({s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n))} :
        Finset (Sym2 (CC5Vertex n))) := by
  have hne_self : cc5Next n c ≠ c := cc5Next_ne_self n hn c
  have hAB : CC5Side.A ≠ CC5Side.B := by decide
  have huv : dTerminalVertex DTerminal.u ≠ dTerminalVertex DTerminal.v :=
    fun h => (by decide : DTerminal.u ≠ DTerminal.v) (dTerminalVertex_injective h)
  have hyu : dTerminalVertex DTerminal.y ≠ dTerminalVertex DTerminal.u :=
    fun h => (by decide : DTerminal.y ≠ DTerminal.u) (dTerminalVertex_injective h)
  have e12 : s((⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n)) ≠
      s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv (cc5Vertex_eq_of_eq h1)
    · exact hAB (cc5Side_eq_of_eq h1)
  have e13 : s((⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n)) ≠
      s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hAB (cc5Side_eq_of_eq h1)
    · exact hne_self (cc5Col_eq_of_eq h1).symm
  have e14 : s((⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n)) ≠
      s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hAB (cc5Side_eq_of_eq h1)
    · exact hne_self (cc5Col_eq_of_eq h1).symm
  have e23 : s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)) ≠
      s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hAB (cc5Side_eq_of_eq h1)
    · exact hne_self (cc5Col_eq_of_eq h1).symm
  have e24 : s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)) ≠
      s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hAB (cc5Side_eq_of_eq h1)
    · exact hne_self (cc5Col_eq_of_eq h1).symm
  have e34 : s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)) ≠
      s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hyu (cc5Vertex_eq_of_eq h1)
    · exact hne_self (cc5Col_eq_of_eq h1).symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨e12, e13, e14⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨e23, e24⟩
  · simp only [Finset.mem_singleton]
    exact e34

/-- Indicator flip between membership and `==` tests. -/
theorem if_conn_eq (P : Prop) [Decidable P] (b1 b2 : Bool)
    (h : P ↔ (b1 == b2) = false) :
    (if P then (1 : Nat) else 0) = (if b1 == b2 then 0 else 1) := by
  by_cases hP : P
  · rw [ite_eq_left hP]
    have hf := h.mp hP
    exact (ite_eq_right (fun ht => by
      rw [hf] at ht
      exact (by decide : ¬(false = true)) ht)).symm
  · rw [ite_eq_right hP]
    have ht : (b1 == b2) = true :=
      Bool.eq_true_of_ne_false (fun hf => hP (h.mpr hf))
    exact (ite_eq_left ht).symm

/-- The seam set as an explicit literal (reusable `rfl`). -/
theorem seamSet_eq (n : Nat) [NeZero (4 * n)] (c : Fin (4 * n)) :
    cc5ColSeamEdges n c =
      {s((⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n),
        (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n)),
       s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
        (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)),
       s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)),
       s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
        (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n))} := rfl

/-- Every internal-A edge has both endpoints in the `(c, A)` fiber. -/
theorem internalEdge_endpoints_A (n : Nat) (c : Fin (4 * n))
    (e : Sym2 (CC5Vertex n)) (he : e ∈ cc5ColInternalEdges n c .A) :
    ∃ u v : DVertexCC5,
      e = s((⟨c, .A, u⟩ : CC5Vertex n), (⟨c, .A, v⟩ : CC5Vertex n)) := by
  rw [cc5ColInternalEdges, Finset.mem_image] at he
  obtain ⟨e0, -, rfl⟩ := he
  obtain ⟨u, v, rfl⟩ := sym2_exists e0
  exact ⟨u, v, Sym2.map_mk _ _ _⟩

/-- Every internal-B edge has both endpoints in the `(c, B)` fiber. -/
theorem internalEdge_endpoints_B (n : Nat) (c : Fin (4 * n))
    (e : Sym2 (CC5Vertex n)) (he : e ∈ cc5ColInternalEdges n c .B) :
    ∃ u v : DVertexCC5,
      e = s((⟨c, .B, u⟩ : CC5Vertex n), (⟨c, .B, v⟩ : CC5Vertex n)) := by
  rw [cc5ColInternalEdges, Finset.mem_image] at he
  obtain ⟨e0, -, rfl⟩ := he
  obtain ⟨u, v, rfl⟩ := sym2_exists e0
  exact ⟨u, v, Sym2.map_mk _ _ _⟩

/-- Within-column charged parts are pairwise disjoint. -/
theorem charged_parts_disjoint (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (c : Fin (4 * n)) :
    Disjoint (cc5ColInternalEdges n c .A) (cc5ColInternalEdges n c .B) ∧
    Disjoint (cc5ColInternalEdges n c .A ∪ cc5ColInternalEdges n c .B)
      ({cc5ColRungEdge n c} : Finset (Sym2 (CC5Vertex n))) ∧
    Disjoint
      (cc5ColInternalEdges n c .A ∪ cc5ColInternalEdges n c .B ∪
        {cc5ColRungEdge n c})
      (cc5ColSeamEdges n c) := by
  have hne_self : cc5Next n c ≠ c := cc5Next_ne_self n hn c
  have hAB : CC5Side.A ≠ CC5Side.B := by decide
  have hBA : CC5Side.B ≠ CC5Side.A := by decide
  have dAB : ∀ e ∈ cc5ColInternalEdges n c .A,
      ∀ f ∈ cc5ColInternalEdges n c .B, e ≠ f := by
    intro e he f hf hcontra
    obtain ⟨u, v, rfl⟩ := internalEdge_endpoints_A n c e he
    obtain ⟨u', v', heq⟩ := internalEdge_endpoints_B n c f hf
    rw [heq] at hcontra
    rcases Sym2.eq_iff.mp hcontra with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hAB (cc5Side_eq_of_eq h1)
    · exact hAB (cc5Side_eq_of_eq h1)
  have dAR : ∀ e ∈ cc5ColInternalEdges n c .A,
      e ≠ cc5ColRungEdge n c := by
    intro e he hcontra
    obtain ⟨u, v, rfl⟩ := internalEdge_endpoints_A n c e he
    have hrung : cc5ColRungEdge n c =
        s((⟨c, .A, dTerminalVertex .w⟩ : CC5Vertex n),
          (⟨c, .B, dTerminalVertex .w⟩ : CC5Vertex n)) := rfl
    rw [hrung] at hcontra
    rcases Sym2.eq_iff.mp hcontra with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hAB (cc5Side_eq_of_eq h2)
    · exact hAB (cc5Side_eq_of_eq h1)
  have dBR : ∀ e ∈ cc5ColInternalEdges n c .B,
      e ≠ cc5ColRungEdge n c := by
    intro e he hcontra
    obtain ⟨u, v, rfl⟩ := internalEdge_endpoints_B n c e he
    have hrung : cc5ColRungEdge n c =
        s((⟨c, .A, dTerminalVertex .w⟩ : CC5Vertex n),
          (⟨c, .B, dTerminalVertex .w⟩ : CC5Vertex n)) := rfl
    rw [hrung] at hcontra
    rcases Sym2.eq_iff.mp hcontra with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hBA (cc5Side_eq_of_eq h1)
    · exact hBA (cc5Side_eq_of_eq h2)
  have dAS : ∀ e ∈ cc5ColInternalEdges n c .A,
      ∀ f ∈ cc5ColSeamEdges n c, e ≠ f := by
    intro e he f hf hcontra
    obtain ⟨u, v, rfl⟩ := internalEdge_endpoints_A n c e he
    rw [seamSet_eq] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · rcases Sym2.eq_iff.mp hcontra with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne_self (cc5Col_eq_of_eq h2).symm
      · exact hne_self (cc5Col_eq_of_eq h1).symm
    · rcases Sym2.eq_iff.mp hcontra with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne_self (cc5Col_eq_of_eq h2).symm
      · exact hne_self (cc5Col_eq_of_eq h1).symm
    · rcases Sym2.eq_iff.mp hcontra with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hAB (cc5Side_eq_of_eq h1)
      · exact hne_self (cc5Col_eq_of_eq h1).symm
    · rcases Sym2.eq_iff.mp hcontra with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hAB (cc5Side_eq_of_eq h1)
      · exact hne_self (cc5Col_eq_of_eq h1).symm
  have dBS : ∀ e ∈ cc5ColInternalEdges n c .B,
      ∀ f ∈ cc5ColSeamEdges n c, e ≠ f := by
    intro e he f hf hcontra
    obtain ⟨u, v, rfl⟩ := internalEdge_endpoints_B n c e he
    rw [seamSet_eq] at hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · rcases Sym2.eq_iff.mp hcontra with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hBA (cc5Side_eq_of_eq h1)
      · exact hne_self (cc5Col_eq_of_eq h1).symm
    · rcases Sym2.eq_iff.mp hcontra with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hBA (cc5Side_eq_of_eq h1)
      · exact hne_self (cc5Col_eq_of_eq h1).symm
    · rcases Sym2.eq_iff.mp hcontra with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne_self (cc5Col_eq_of_eq h2).symm
      · exact hne_self (cc5Col_eq_of_eq h1).symm
    · rcases Sym2.eq_iff.mp hcontra with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne_self (cc5Col_eq_of_eq h2).symm
      · exact hne_self (cc5Col_eq_of_eq h1).symm
  have dRS : cc5ColRungEdge n c ∉ cc5ColSeamEdges n c := by
    rw [seamSet_eq]
    have hrung : cc5ColRungEdge n c =
        s((⟨c, .A, dTerminalVertex .w⟩ : CC5Vertex n),
          (⟨c, .B, dTerminalVertex .w⟩ : CC5Vertex n)) := rfl
    rw [hrung]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne_self (cc5Col_eq_of_eq h2).symm
      · exact hne_self (cc5Col_eq_of_eq h1).symm
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne_self (cc5Col_eq_of_eq h2).symm
      · exact hne_self (cc5Col_eq_of_eq h1).symm
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hAB (cc5Side_eq_of_eq h1)
      · exact hne_self (cc5Col_eq_of_eq h1).symm
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hAB (cc5Side_eq_of_eq h1)
      · exact hne_self (cc5Col_eq_of_eq h1).symm
  have djAB : Disjoint (cc5ColInternalEdges n c .A) (cc5ColInternalEdges n c .B) :=
    Finset.disjoint_left.mpr (fun e he hf => dAB e he _ hf rfl)
  have djR : Disjoint (cc5ColInternalEdges n c .A ∪ cc5ColInternalEdges n c .B)
      ({cc5ColRungEdge n c} : Finset (Sym2 (CC5Vertex n))) := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · exact Finset.disjoint_left.mpr
        (fun e he hf => dAR e he (Finset.mem_singleton.mp hf))
    · exact Finset.disjoint_left.mpr
        (fun e he hf => dBR e he (Finset.mem_singleton.mp hf))
  have djS : Disjoint
      (cc5ColInternalEdges n c .A ∪ cc5ColInternalEdges n c .B ∪
        {cc5ColRungEdge n c})
      (cc5ColSeamEdges n c) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Finset.disjoint_left.mpr (fun e he hf => dAS e he _ hf rfl)
    · exact Finset.disjoint_left.mpr (fun e he hf => dBS e he _ hf rfl)
    · exact Finset.disjoint_left.mpr (fun e he hf => by
        rw [Finset.mem_singleton.mp he] at hf
        exact dRS hf)
  exact ⟨djAB, djR, djS⟩

/-- The charged set has 75 edges. -/
theorem charged_card (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (c : Fin (4 * n)) : (cc5ColChargedEdges n c).card = 75 := by
  obtain ⟨djAB, djR, djS⟩ := charged_parts_disjoint n hn c
  have cIA : (cc5ColInternalEdges n c .A).card = 35 := by
    rw [cc5ColInternalEdges,
      Finset.card_image_of_injective _ (Sym2.map.injective (cc5Emb_injective n c .A)),
      dInternalEdges_card]
  have cIB : (cc5ColInternalEdges n c .B).card = 35 := by
    rw [cc5ColInternalEdges,
      Finset.card_image_of_injective _ (Sym2.map.injective (cc5Emb_injective n c .B)),
      dInternalEdges_card]
  have hunion : cc5ColChargedEdges n c =
      cc5ColInternalEdges n c .A ∪ cc5ColInternalEdges n c .B ∪
        {cc5ColRungEdge n c} ∪ cc5ColSeamEdges n c := rfl
  rw [hunion, Finset.card_union_of_disjoint djS, Finset.card_union_of_disjoint djR,
    Finset.card_union_of_disjoint djAB, cIA, cIB, Finset.card_singleton,
    cc5ColSeamEdges_card n hn c]

/-- Union-card bound by induction (no disjointness needed). -/
theorem card_biUnion_le_sum {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) :
    (s.biUnion t).card ≤ ∑ i ∈ s, (t i).card := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)

/-- Counting forces pairwise disjointness (cover plus exact count). -/
theorem disjoint_of_sum_eq {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) :
    ∀ (U : Finset α) (_hcover : U ⊆ s.biUnion t)
      (_hcount : ∑ i ∈ s, (t i).card = U.card),
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j)) := by
  induction s using Finset.induction with
  | empty =>
    intro U hcover hcount i hi
    simp at hi
  | insert a s ha ih =>
    intro U hcover hcount
    simp only [Finset.biUnion_insert] at hcover ⊢
    rw [Finset.sum_insert ha] at hcount
    have hBs : (s.biUnion t).card ≤ ∑ i ∈ s, (t i).card :=
      card_biUnion_le_sum s t
    have hUle : U.card ≤ ((t a ∪ s.biUnion t)).card :=
      Finset.card_le_card hcover
    have hunion_le : ((t a ∪ s.biUnion t)).card ≤
        (t a).card + (s.biUnion t).card :=
      Finset.card_union_le _ _
    have hBeq : (s.biUnion t).card = ∑ i ∈ s, (t i).card := by omega
    have hinter : ((t a) ∩ (s.biUnion t)).card = 0 := by
      have h := Finset.card_union_add_card_inter (t a) (s.biUnion t)
      omega
    have hdisjA : Disjoint (t a) (s.biUnion t) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.card_eq_zero.mp hinter
    have ih_disj := ih (s.biUnion t) (Finset.Subset.rfl) hBeq.symm
    intro i hi j hj hne
    simp only [Finset.mem_insert] at hi hj
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact absurd rfl hne
    · apply Finset.disjoint_left.mpr
      intro e h1 h2
      have hB : e ∈ s.biUnion t :=
        Finset.mem_biUnion.mpr ⟨j, hj, h2⟩
      exact Finset.disjoint_left.mp hdisjA h1 hB
    · apply Finset.disjoint_left.mpr
      intro e h1 h2
      have hB : e ∈ s.biUnion t :=
        Finset.mem_biUnion.mpr ⟨i, hi, h1⟩
      exact Finset.disjoint_left.mp hdisjA.symm hB h2
    · exact ih_disj i hi j hj hne

/-- Counting forces disjointness and exact cover. -/
theorem pairwiseDisjoint_of_sum_eq {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (U : Finset α)
    (hcover : U ⊆ s.biUnion t)
    (hcount : ∑ i ∈ s, (t i).card = U.card) :
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j)) ∧ s.biUnion t = U := by
  have hdisj := disjoint_of_sum_eq s t U hcover hcount
  refine ⟨hdisj, ?_⟩
  have hpd : Set.PairwiseDisjoint (↑s) t :=
    fun i hi j hj hne =>
      hdisj i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hne
  have hcard : (s.biUnion t).card = U.card := by
    rw [Finset.card_biUnion hpd]
    exact hcount
  exact (Finset.eq_of_subset_of_card_le hcover (by omega)).symm

/-- Cross-column charged sets are pairwise disjoint with union `edgeFinset`. -/
theorem charged_partition (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n) :
    (∀ c1 : Fin (4 * n), ∀ c2 : Fin (4 * n), c1 ≠ c2 →
      Disjoint (cc5ColChargedEdges n c1) (cc5ColChargedEdges n c2)) ∧
    (Finset.univ.biUnion (fun c : Fin (4 * n) => cc5ColChargedEdges n c) =
      (cc5Lift n).edgeFinset) := by
  have : NeZero (4 * n) := ⟨by omega⟩
  have hcover : (cc5Lift n).edgeFinset ⊆
      Finset.univ.biUnion (fun c : Fin (4 * n) => cc5ColChargedEdges n c) :=
    edgeFinset_subset_biUnion_cc5ColChargedEdges n hn
  have hcount : ∑ _c ∈ (Finset.univ : Finset (Fin (4 * n))),
      (cc5ColChargedEdges n _c).card = ((cc5Lift n).edgeFinset).card := by
    have hsum : ∑ c ∈ (Finset.univ : Finset (Fin (4 * n))),
        (cc5ColChargedEdges n c).card =
        ∑ _c ∈ (Finset.univ : Finset (Fin (4 * n))), 75 :=
      Finset.sum_congr rfl (fun c _ => charged_card n hn c)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      cc5Lift_edge_card n hn]
    simp only [nsmul_eq_mul, Nat.cast_id]
    ring
  obtain ⟨hdisj, hunion⟩ :=
    pairwiseDisjoint_of_sum_eq _ _ _ hcover hcount
  refine ⟨fun c1 c2 hne => hdisj c1 (Finset.mem_univ c1) c2
    (Finset.mem_univ c2) hne, hunion⟩

/-- Boundary equals the sum of per-column pieces. -/
theorem boundary_eq_sumPieces (n : Nat) [NeZero (4 * n)] (hn : 2 ≤ n)
    (X : Finset (CC5Vertex n)) :
    (SimpleGraph.edgeBoundary (cc5Lift n) X).card =
      ∑ c ∈ (Finset.univ : Finset (Fin (4 * n))),
        (((cc5ColChargedEdges n c) ∩ SimpleGraph.edgeBoundary (cc5Lift n) X).card) := by
  classical
  obtain ⟨hdisj, hunion⟩ := charged_partition n hn
  have hparts : SimpleGraph.edgeBoundary (cc5Lift n) X
      = Finset.univ.biUnion
        (fun c : Fin (4 * n) => (cc5ColChargedEdges n c) ∩
          SimpleGraph.edgeBoundary (cc5Lift n) X) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro he
      have hedge : e ∈ (cc5Lift n).edgeFinset := (Finset.mem_filter.mp he).1
      rw [← hunion] at hedge
      rw [Finset.mem_biUnion] at hedge
      obtain ⟨c, _, hce⟩ := hedge
      exact ⟨c, Finset.mem_univ c, hce, he⟩
    · rintro ⟨c, _, -, he⟩
      exact he
  have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (4 * n))))
      (fun c : Fin (4 * n) => (cc5ColChargedEdges n c) ∩
        SimpleGraph.edgeBoundary (cc5Lift n) X) :=
    fun i hi j hj hne =>
      Finset.disjoint_left.mpr (fun e h1 h2 =>
        Finset.disjoint_left.mp (hdisj i j hne)
          (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1)
  conv_lhs => rw [hparts]
  rw [Finset.card_biUnion hpd]

end CC5CutAuto
end SnarkBounds
