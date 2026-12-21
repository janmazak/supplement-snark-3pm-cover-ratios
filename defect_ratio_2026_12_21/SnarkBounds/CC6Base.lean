module

public import Cubic.CircuitSuperposition
public import SnarkBounds.TransferTBRR
public import Cubic.GraphData

@[expose] public section


/-!
# Explicit base cells for the cyclic-six dilution

This module fixes `P_3`, the neutral one-vertex cell, the circuit order, and
the antipodal pairing used in the legacy grouped-order CC6 candidate.
-/

namespace SnarkBounds

open Cubic.CircuitSuperposition

open SimpleGraph Finset

abbrev CC6P3Vertex := Fin 9

/-- Petersen graph minus vertex 0, increasingly relabelled from `{1,...,9}`
to `Fin 9`. -/
def cc6P3Edges : Finset (Sym2 CC6P3Vertex) :=
  ([s(0,1), s(1,2), s(2,3), s(0,5), s(1,6), s(2,7), s(3,8),
    s(4,6), s(6,8), s(8,5), s(5,7), s(7,4)] :
      List (Sym2 CC6P3Vertex)).toFinset

def cc6P3Graph : SimpleGraph CC6P3Vertex := Cubic.GraphData.graphOfEdgeFinset cc6P3Edges

noncomputable instance cc6P3GraphDecidableAdj : DecidableRel cc6P3Graph.Adj :=
  Classical.decRel _

/-- The distinguished path `(1,2,3,8,5)` in original Petersen labels. -/
def cc6P3CircuitVertex : Fin 5 -> CC6P3Vertex
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 7
  | 4 => 4

def cc6ActiveCellCount (x t : Nat) : Nat := 2 * t * x
def cc6NeutralCellCount (y t : Nat) : Nat := 2 * t * y
def cc6CellCount (x y t : Nat) : Nat :=
  cc6ActiveCellCount x t + cc6NeutralCellCount y t
def cc6BaseOrder (x y t : Nat) : Nat :=
  9 * cc6ActiveCellCount x t + cc6NeutralCellCount y t
def cc6CircuitLength (x y t : Nat) : Nat :=
  5 * cc6ActiveCellCount x t + cc6NeutralCellCount y t

abbrev CC6BaseVertex (x y t : Nat) := Fin (cc6BaseOrder x y t)

def cc6ActiveBaseVertex (x y t : Nat)
    (i : Fin (cc6ActiveCellCount x t)) (z : CC6P3Vertex) :
    CC6BaseVertex x y t :=
  ⟨9 * i.val + z.val, by
    dsimp [cc6BaseOrder]
    have hi := i.isLt
    have hz := z.isLt
    omega⟩

def cc6NeutralBaseVertex (x y t : Nat)
    (i : Fin (cc6NeutralCellCount y t)) : CC6BaseVertex x y t :=
  ⟨9 * cc6ActiveCellCount x t + i.val, by
    dsimp [cc6BaseOrder]
    omega⟩

def cc6CircuitVertex (x y t : Nat)
    (k : Fin (cc6CircuitLength x y t)) : CC6BaseVertex x y t :=
  if h : k.val < 5 * cc6ActiveCellCount x t then
    cc6ActiveBaseVertex x y t
      ⟨k.val / 5, by omega⟩
      (cc6P3CircuitVertex ⟨k.val % 5, Nat.mod_lt _ (by decide)⟩)
  else
    cc6NeutralBaseVertex x y t
      ⟨k.val - 5 * cc6ActiveCellCount x t, by
        have hk := k.isLt
        dsimp [cc6CircuitLength] at hk
        omega⟩

def cc6CellEndVertex (x y t : Nat) (i : Fin (cc6CellCount x y t)) :
    CC6BaseVertex x y t :=
  if h : i.val < cc6ActiveCellCount x t then
    cc6ActiveBaseVertex x y t ⟨i.val, h⟩ 3
  else
    cc6NeutralBaseVertex x y t
      ⟨i.val - cc6ActiveCellCount x t, by
        have hi := i.isLt
        dsimp [cc6CellCount] at hi
        omega⟩

def cc6BaseRel (x y t : Nat) [NeZero (cc6CircuitLength x y t)]
    (a b : CC6BaseVertex x y t) : Prop :=
  (∃ i u v, cc6P3Graph.Adj u v ∧
    ((a = cc6ActiveBaseVertex x y t i u ∧
      b = cc6ActiveBaseVertex x y t i v) ∨
     (b = cc6ActiveBaseVertex x y t i u ∧
      a = cc6ActiveBaseVertex x y t i v))) ∨
  (∃ k,
    (a = cc6CircuitVertex x y t k ∧
      b = cc6CircuitVertex x y t (circuitNext (cc6CircuitLength x y t) k)) ∨
    (b = cc6CircuitVertex x y t k ∧
      a = cc6CircuitVertex x y t (circuitNext (cc6CircuitLength x y t) k))) ∨
  (∃ i : Fin (cc6CellCount x y t / 2),
    let left : Fin (cc6CellCount x y t) :=
      ⟨i.val, by
        have hi := i.isLt
        omega⟩
    let right : Fin (cc6CellCount x y t) :=
      ⟨i.val + cc6CellCount x y t / 2, by
        have hi := i.isLt
        omega⟩
    (a = cc6CellEndVertex x y t left ∧ b = cc6CellEndVertex x y t right) ∨
    (b = cc6CellEndVertex x y t left ∧ a = cc6CellEndVertex x y t right))

noncomputable def cc6BaseGraph (x y t : Nat) :
    SimpleGraph (CC6BaseVertex x y t) :=
  if h : 0 < cc6CircuitLength x y t then
    letI : NeZero (cc6CircuitLength x y t) := ⟨Nat.ne_of_gt h⟩
    SimpleGraph.fromRel (cc6BaseRel x y t)
  else ⊥

noncomputable instance cc6BaseGraphDecidableAdj (x y t : Nat) :
    DecidableRel (cc6BaseGraph x y t).Adj := Classical.decRel _

/-- The 18-vertex proper superedge obtained from `J_5` by deleting vertices
10 and 1, increasingly relabelled. -/
def cc6YEdges : Finset (Sym2 (Fin 18)) :=
  ([s(0,8), s(0,13), s(1,2), s(1,15), s(2,3), s(2,16), s(3,4),
    s(3,17), s(4,5), s(4,13), s(5,6), s(5,14), s(6,7), s(6,15),
    s(7,8), s(7,16), s(8,17), s(9,10), s(9,14), s(10,11),
    s(10,15), s(11,12), s(11,16), s(12,17)] :
      List (Sym2 (Fin 18))).toFinset

noncomputable def cc6ProperSuperedge : ProperSuperedge where
  Vertex := Fin 18
  vertexFintype := inferInstance
  vertexDecidableEq := inferInstance
  graph := Cubic.GraphData.graphOfEdgeFinset cc6YEdges
  graphDecidableAdj := Classical.decRel _
  left | 0 => 9 | 1 => 12 | 2 => 13
  right | 0 => 0 | 1 => 1 | 2 => 14

private lemma cc6P3CircuitVertex_injective : Function.Injective cc6P3CircuitVertex := by
  intro a b h
  fin_cases a <;> fin_cases b <;> revert h <;> decide

theorem cc6CircuitVertex_injective (x y t : Nat) :
    Function.Injective (cc6CircuitVertex x y t) := by
  intro k1 k2 h
  have h_val := congrArg Fin.val h
  dsimp [cc6CircuitVertex, cc6ActiveBaseVertex, cc6NeutralBaseVertex] at h_val
  split_ifs at h_val with h1 h2
  · set r1 := (cc6P3CircuitVertex ⟨k1.val % 5, Nat.mod_lt _ (by decide)⟩).val
    set r2 := (cc6P3CircuitVertex ⟨k2.val % 5, Nat.mod_lt _ (by decide)⟩).val
    change 9 * (k1.val / 5) + r1 = 9 * (k2.val / 5) + r2 at h_val
    have hr1 : r1 < 9 := (cc6P3CircuitVertex ⟨k1.val % 5, Nat.mod_lt _ (by decide)⟩).isLt
    have hr2 : r2 < 9 := (cc6P3CircuitVertex ⟨k2.val % 5, Nat.mod_lt _ (by decide)⟩).isLt
    have hd : k1.val / 5 = k2.val / 5 ∧ r1 = r2 := by omega
    have h_p3_eq : cc6P3CircuitVertex ⟨k1.val % 5, Nat.mod_lt _ (by decide)⟩ =
                   cc6P3CircuitVertex ⟨k2.val % 5, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext hd.2
    have h_fin5_eq := cc6P3CircuitVertex_injective h_p3_eq
    have h_mod : k1.val % 5 = k2.val % 5 := congrArg Fin.val h_fin5_eq
    have hk1_eq := Nat.div_add_mod k1.val 5
    have hk2_eq := Nat.div_add_mod k2.val 5
    have h_div := hd.1
    ext
    omega
  · set r1 := (cc6P3CircuitVertex ⟨k1.val % 5, Nat.mod_lt _ (by decide)⟩).val
    change 9 * (k1.val / 5) + r1 = 9 * cc6ActiveCellCount x t + (k2.val - 5 * cc6ActiveCellCount x t) at h_val
    have hr1 : r1 < 9 := (cc6P3CircuitVertex ⟨k1.val % 5, Nat.mod_lt _ (by decide)⟩).isLt
    have hk1_eq := Nat.div_add_mod k1.val 5
    omega
  · set r2 := (cc6P3CircuitVertex ⟨k2.val % 5, Nat.mod_lt _ (by decide)⟩).val
    change 9 * cc6ActiveCellCount x t + (k1.val - 5 * cc6ActiveCellCount x t) = 9 * (k2.val / 5) + r2 at h_val
    have hr2 : r2 < 9 := (cc6P3CircuitVertex ⟨k2.val % 5, Nat.mod_lt _ (by decide)⟩).isLt
    have hk2_eq := Nat.div_add_mod k2.val 5
    omega
  · change 9 * cc6ActiveCellCount x t + (k1.val - 5 * cc6ActiveCellCount x t) = 9 * cc6ActiveCellCount x t + (k2.val - 5 * cc6ActiveCellCount x t) at h_val
    ext
    omega

noncomputable def cc6CircuitData (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    CircuitData where
  BaseVertex := CC6BaseVertex x y t
  baseFintype := inferInstance
  baseDecidableEq := inferInstance
  baseGraph := cc6BaseGraph x y t
  baseDecidableAdj := Classical.decRel _
  length := cc6CircuitLength x y t
  length_pos := by
    have ha : 0 < cc6ActiveCellCount x t := by
      dsimp [cc6ActiveCellCount]
      nlinarith
    dsimp [cc6CircuitLength]
    omega
  circuitVertex := cc6CircuitVertex x y t
  circuitVertex_injective := cc6CircuitVertex_injective x y t
  circuitAdj := by
    intro i
    have ha_pos : 0 < cc6ActiveCellCount x t := by
      dsimp [cc6ActiveCellCount]
      nlinarith
    have hL_pos : 0 < cc6CircuitLength x y t := by
      dsimp [cc6CircuitLength]
      omega
    have hL2 : 2 ≤ cc6CircuitLength x y t := by
      dsimp [cc6CircuitLength, cc6ActiveCellCount]
      nlinarith
    have : NeZero (cc6CircuitLength x y t) := ⟨Nat.ne_of_gt hL_pos⟩
    dsimp [cc6BaseGraph]
    rw [dite_eq_left hL_pos]
    rw [SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩))⟩
    intro heq
    have hi_eq := cc6CircuitVertex_injective x y t heq
    have h_val := congrArg Fin.val hi_eq
    dsimp [Cubic.CircuitSuperposition.circuitNext, circuitNext] at h_val
    have hi_lt := i.isLt
    by_cases h_mod : i.val + 1 = cc6CircuitLength x y t
    · rw [h_mod, Nat.mod_self] at h_val
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h_val
      omega

end SnarkBounds
