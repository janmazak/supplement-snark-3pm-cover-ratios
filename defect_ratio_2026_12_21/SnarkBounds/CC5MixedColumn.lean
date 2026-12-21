module

public import SnarkBounds.CC5MixedCycle
public import SnarkBounds.CC5MixedPole
public import SnarkBounds.CC5MixedShores

@[expose] public section

/-
# Column states of the combined budget-four automaton

A paired column is a state `St` (kind, side masks `a`, `b`, and their pole
boundaries). The lists of pole masks come from the chunked enumeration
`CC5MixedShores`; `stateListK2` builds the states of a kind from two mask lists.
-/


namespace SnarkBounds
namespace CC5MixedAutomaton

open SnarkBounds.CC5MixedCycle SnarkBounds.CC5MixedPole

/-- A paired column state: kind, side masks, and their pole boundaries. -/
structure St where
  kind : Bool
  a : Nat
  b : Nat
  la : Nat
  lb : Nat
deriving DecidableEq

/-- Pole of a state's kind. -/
abbrev St.pole (s : St) : Pole := CC5MixedPole.pole s.kind

/-- Canonical state of masks `a`, `b` in a column of kind `k`. -/
def mkSt (k : Bool) (a b : Nat) : St :=
  ⟨k, a, b, cutUpTo (pole k) (pole k).n a, cutUpTo (pole k) (pole k).n b⟩

/-- Rung charge: the two `w` vertices lie on different sides. -/
def rung (s : St) : Nat :=
  if s.a.testBit s.pole.tw == s.b.testBit s.pole.tw then 0 else 1

/-- Local charge of a column state. -/
def locS (s : St) : Nat := s.la + s.lb + rung s

/-- Number of cut lanes from column `s` to its successor `t` (joining pattern of
`cc5DilutionJoiningRel`). -/
def conn (s t : St) : Nat :=
  (if s.a.testBit s.pole.tu == t.b.testBit t.pole.tv then 0 else 1) +
  (if s.a.testBit s.pole.tv == t.b.testBit t.pole.tx then 0 else 1) +
  (if s.b.testBit s.pole.ty == t.a.testBit t.pole.tx then 0 else 1) +
  (if s.b.testBit s.pole.tu == t.a.testBit t.pole.ty then 0 else 1)

/-- Transition cost: lanes cut plus the local charge of the target column. -/
def cost (s t : St) : Nat := conn s t + locS t

/-- Popcount of the first `n` bits of `m`. -/
def popc (m n : Nat) : Nat := (List.range n).countP (fun i => m.testBit i)

/-- Shore size of a column state. -/
def sz (s : St) : Nat := popc s.a s.pole.n + popc s.b s.pole.n

/-- Complement size of a column state (cell size minus shore size). -/
def csz (s : St) : Nat := 2 * s.pole.n - sz s

/-- The full pole mask of a kind. -/
def fullMask (k : Bool) : Nat := 2 ^ (pole k).n - 1

/-- Background of the empty type: both masks empty, both boundaries zero. -/
def isBb (s : St) : Bool := s.a == 0 && s.b == 0 && s.la == 0 && s.lb == 0

/-- Background of the full type. -/
def isOb (s : St) : Bool :=
  s.a == fullMask s.kind && s.b == fullMask s.kind && s.la == 0 && s.lb == 0

def isB (s : St) : Prop := isBb s = true
def isO (s : St) : Prop := isOb s = true

/-- Non-background states. -/
def nonHomog (s : St) : Bool := !(isBb s || isOb s)

/-- The two empty states and the two full states. -/
def bStates : List St := [⟨true, 0, 0, 0, 0⟩, ⟨false, 0, 0, 0, 0⟩]

def oStates : List St :=
  [⟨true, fullMask true, fullMask true, 0, 0⟩, ⟨false, fullMask false, fullMask false, 0, 0⟩]

/-- Pole-mask lists of a kind with boundary at most four, from the chunked enumeration. -/
def shoreLeaves : Bool → List Nat
  | true => CC5MixedShores.shoreLeavesA
  | false => CC5MixedShores.shoreLeavesN

/-- Pole masks of kind `k` paired with their internal boundaries. -/
def pairsOf (k : Bool) (L : List Nat) : List (Nat × Nat) :=
  L.map fun m => (m, cutUpTo (pole k) (pole k).n m)

/-- Pole masks of a kind with their internal boundaries (budget four). -/
def shoresWithBnd (k : Bool) : List (Nat × Nat) := pairsOf k (shoreLeaves k)

theorem localShores_eq_shoreLeaves (k : Bool) : localShores (pole k) 4 = shoreLeaves k := by
  cases k
  · exact CC5MixedShores.localShores_poleN
  · exact CC5MixedShores.localShores_poleA

/-- States of kind `k` whose first side mask is taken from `L1` and second from `L2`
(the same pairs in the same order as the reflective definition). -/
def stateListK2 (k : Bool) (L1 L2 : List (Nat × Nat)) : List St :=
  L1.flatMap fun p =>
    L2.filterMap fun q =>
      let s : St := ⟨k, p.1, q.1, p.2, q.2⟩
      if locS s ≤ 4 then some s else none

theorem stateListK2_append (k : Bool) (L1 L2 L3 : List (Nat × Nat)) :
    stateListK2 k (L1 ++ L2) L3 = stateListK2 k L1 L3 ++ stateListK2 k L2 L3 := by
  simp only [stateListK2, List.flatMap_append]

/-- The reflective state list of all kinds from the two pole lists. -/
def stateListFrom (LA LN : List (Nat × Nat)) : List St :=
  stateListK2 true LA LA ++ stateListK2 false LN LN

theorem mem_stateListK2 (k : Bool) (L : List (Nat × Nat)) (a b la lb : Nat)
    (ha : (a, la) ∈ L) (hb : (b, lb) ∈ L) (h : locS ⟨k, a, b, la, lb⟩ ≤ 4) :
    (⟨k, a, b, la, lb⟩ : St) ∈ stateListK2 k L L := by
  unfold stateListK2
  rw [List.mem_flatMap]
  refine ⟨(a, la), ha, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨(b, lb), hb, ?_⟩
  simp [h]

end CC5MixedAutomaton
end SnarkBounds
