module

public import SnarkBounds.CC6Base
public import Cubic.GraphData
public import SnarkBounds.Boundary
public import Cubic.Basic
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.DeriveFintype

@[expose] public section


namespace SnarkBounds

open Cubic.CircuitSuperposition

def cc6YLeft : Fin 3 -> Fin 18
  | 0 => 9
  | 1 => 12
  | 2 => 13

def cc6YRight : Fin 3 -> Fin 18
  | 0 => 0
  | 1 => 1
  | 2 => 14

lemma cc6ProperSuperedge_left_eq : cc6ProperSuperedge.left = cc6YLeft := by
  ext j; fin_cases j <;> rfl

lemma cc6ProperSuperedge_right_eq : cc6ProperSuperedge.right = cc6YRight := by
  ext j; fin_cases j <;> rfl

def cc6YGraph : SimpleGraph (Fin 18) := Cubic.GraphData.graphOfEdgeFinset cc6YEdges

instance : DecidableRel cc6YGraph.Adj := Cubic.GraphData.graphOfEdgeFinsetDecidableAdj cc6YEdges

lemma cc6ProperSuperedge_graph_eq : cc6ProperSuperedge.graph = cc6YGraph := rfl

instance cc6ProperSuperedgeGraphDecidableRel :
    DecidableRel cc6ProperSuperedge.graph.Adj :=
  Cubic.GraphData.graphOfEdgeFinsetDecidableAdj cc6YEdges

/-- Six-bit connector signature for a shore in the 18-vertex proper superedge. -/
structure CC6YSignature where
  l0 : Bool
  l1 : Bool
  l2 : Bool
  r0 : Bool
  r1 : Bool
  r2 : Bool
deriving DecidableEq, Fintype, Repr

def CC6YSignature.left : CC6YSignature -> Fin 3 -> Bool
  | s, 0 => s.l0
  | s, 1 => s.l1
  | s, 2 => s.l2

def CC6YSignature.right : CC6YSignature -> Fin 3 -> Bool
  | s, 0 => s.r0
  | s, 1 => s.r1
  | s, 2 => s.r2

/-- Signature of a shore in `cc6ProperSuperedge`. -/
def cc6YSignature (U : Finset (Fin 18)) : CC6YSignature := {
  l0 := decide (cc6YLeft 0 ∈ U)
  l1 := decide (cc6YLeft 1 ∈ U)
  l2 := decide (cc6YLeft 2 ∈ U)
  r0 := decide (cc6YRight 0 ∈ U)
  r1 := decide (cc6YRight 1 ∈ U)
  r2 := decide (cc6YRight 2 ∈ U)
}

lemma cc6YSignature_left_eq (U : Finset (Fin 18)) (j : Fin 3) :
    (cc6YSignature U).left j = decide (cc6YLeft j ∈ U) := by
  fin_cases j <;> rfl

lemma cc6YSignature_right_eq (U : Finset (Fin 18)) (j : Fin 3) :
    (cc6YSignature U).right j = decide (cc6YRight j ∈ U) := by
  fin_cases j <;> rfl

lemma cc6YSignature_left_iff (U : Finset (Fin 18)) (j : Fin 3) :
    (cc6YSignature U).left j = true ↔ cc6YLeft j ∈ U := by
  rw [cc6YSignature_left_eq, decide_eq_true_iff]

lemma cc6YSignature_right_iff (U : Finset (Fin 18)) (j : Fin 3) :
    (cc6YSignature U).right j = true ↔ cc6YRight j ∈ U := by
  rw [cc6YSignature_right_eq, decide_eq_true_iff]

/-- Local cut cost of a shore in `cc6ProperSuperedge`. -/
def cc6YCutCost (U : Finset (Fin 18)) : Nat :=
  (SimpleGraph.edgeBoundary cc6YGraph U).card

lemma cc6YCutCost_eq (U : Finset (Fin 18)) :
    cc6YCutCost U = (SimpleGraph.edgeBoundary cc6ProperSuperedge.graph U).card := by
  unfold cc6YCutCost cc6YGraph cc6ProperSuperedge
  rfl

/-- Low-cut state recording signature and local cost. -/
structure CC6YCutState where
  signature : CC6YSignature
  cost : Nat
deriving DecidableEq, Repr

def cc6YCutState (U : Finset (Fin 18)) : CC6YCutState := {
  signature := cc6YSignature U
  cost := cc6YCutCost U
}

/-- The exact list of all 148 achievable low-cut states of cost below six. -/
def cc6YLowCutTable : List CC6YCutState := [
  ⟨⟨false, false, false, false, false, false⟩, 0⟩,
  ⟨⟨true, true, true, true, true, true⟩, 0⟩,
  ⟨⟨false, false, false, false, false, true⟩, 2⟩,
  ⟨⟨false, false, false, false, true, false⟩, 2⟩,
  ⟨⟨false, false, false, true, false, false⟩, 2⟩,
  ⟨⟨false, false, true, false, false, false⟩, 2⟩,
  ⟨⟨false, false, true, true, false, false⟩, 2⟩,
  ⟨⟨false, true, false, false, false, false⟩, 2⟩,
  ⟨⟨false, true, true, true, true, false⟩, 2⟩,
  ⟨⟨false, true, true, true, true, true⟩, 2⟩,
  ⟨⟨true, false, false, false, false, false⟩, 2⟩,
  ⟨⟨true, false, false, false, false, true⟩, 2⟩,
  ⟨⟨true, false, true, true, true, true⟩, 2⟩,
  ⟨⟨true, true, false, false, true, true⟩, 2⟩,
  ⟨⟨true, true, false, true, true, true⟩, 2⟩,
  ⟨⟨true, true, true, false, true, true⟩, 2⟩,
  ⟨⟨true, true, true, true, false, true⟩, 2⟩,
  ⟨⟨true, true, true, true, true, false⟩, 2⟩,
  ⟨⟨false, false, false, false, false, false⟩, 3⟩,
  ⟨⟨false, false, false, false, false, true⟩, 3⟩,
  ⟨⟨false, false, false, false, true, false⟩, 3⟩,
  ⟨⟨false, false, false, true, false, false⟩, 3⟩,
  ⟨⟨false, false, true, false, false, false⟩, 3⟩,
  ⟨⟨false, false, true, true, false, false⟩, 3⟩,
  ⟨⟨false, true, false, false, false, false⟩, 3⟩,
  ⟨⟨false, true, true, true, true, false⟩, 3⟩,
  ⟨⟨false, true, true, true, true, true⟩, 3⟩,
  ⟨⟨true, false, false, false, false, false⟩, 3⟩,
  ⟨⟨true, false, false, false, false, true⟩, 3⟩,
  ⟨⟨true, false, true, true, true, true⟩, 3⟩,
  ⟨⟨true, true, false, false, true, true⟩, 3⟩,
  ⟨⟨true, true, false, true, true, true⟩, 3⟩,
  ⟨⟨true, true, true, false, true, true⟩, 3⟩,
  ⟨⟨true, true, true, true, false, true⟩, 3⟩,
  ⟨⟨true, true, true, true, true, false⟩, 3⟩,
  ⟨⟨true, true, true, true, true, true⟩, 3⟩,
  ⟨⟨false, false, false, false, false, false⟩, 4⟩,
  ⟨⟨false, false, false, false, false, true⟩, 4⟩,
  ⟨⟨false, false, false, false, true, false⟩, 4⟩,
  ⟨⟨false, false, false, false, true, true⟩, 4⟩,
  ⟨⟨false, false, false, true, false, false⟩, 4⟩,
  ⟨⟨false, false, false, true, false, true⟩, 4⟩,
  ⟨⟨false, false, false, true, true, false⟩, 4⟩,
  ⟨⟨false, false, true, false, false, false⟩, 4⟩,
  ⟨⟨false, false, true, false, false, true⟩, 4⟩,
  ⟨⟨false, false, true, false, true, false⟩, 4⟩,
  ⟨⟨false, false, true, true, false, false⟩, 4⟩,
  ⟨⟨false, false, true, true, false, true⟩, 4⟩,
  ⟨⟨false, false, true, true, true, false⟩, 4⟩,
  ⟨⟨false, false, true, true, true, true⟩, 4⟩,
  ⟨⟨false, true, false, false, false, false⟩, 4⟩,
  ⟨⟨false, true, false, false, false, true⟩, 4⟩,
  ⟨⟨false, true, false, false, true, false⟩, 4⟩,
  ⟨⟨false, true, false, false, true, true⟩, 4⟩,
  ⟨⟨false, true, false, true, false, false⟩, 4⟩,
  ⟨⟨false, true, false, true, true, false⟩, 4⟩,
  ⟨⟨false, true, false, true, true, true⟩, 4⟩,
  ⟨⟨false, true, true, false, false, false⟩, 4⟩,
  ⟨⟨false, true, true, false, true, false⟩, 4⟩,
  ⟨⟨false, true, true, false, true, true⟩, 4⟩,
  ⟨⟨false, true, true, true, false, false⟩, 4⟩,
  ⟨⟨false, true, true, true, false, true⟩, 4⟩,
  ⟨⟨false, true, true, true, true, false⟩, 4⟩,
  ⟨⟨false, true, true, true, true, true⟩, 4⟩,
  ⟨⟨true, false, false, false, false, false⟩, 4⟩,
  ⟨⟨true, false, false, false, false, true⟩, 4⟩,
  ⟨⟨true, false, false, false, true, false⟩, 4⟩,
  ⟨⟨true, false, false, false, true, true⟩, 4⟩,
  ⟨⟨true, false, false, true, false, false⟩, 4⟩,
  ⟨⟨true, false, false, true, false, true⟩, 4⟩,
  ⟨⟨true, false, false, true, true, true⟩, 4⟩,
  ⟨⟨true, false, true, false, false, false⟩, 4⟩,
  ⟨⟨true, false, true, false, false, true⟩, 4⟩,
  ⟨⟨true, false, true, false, true, true⟩, 4⟩,
  ⟨⟨true, false, true, true, false, false⟩, 4⟩,
  ⟨⟨true, false, true, true, false, true⟩, 4⟩,
  ⟨⟨true, false, true, true, true, false⟩, 4⟩,
  ⟨⟨true, false, true, true, true, true⟩, 4⟩,
  ⟨⟨true, true, false, false, false, false⟩, 4⟩,
  ⟨⟨true, true, false, false, false, true⟩, 4⟩,
  ⟨⟨true, true, false, false, true, false⟩, 4⟩,
  ⟨⟨true, true, false, false, true, true⟩, 4⟩,
  ⟨⟨true, true, false, true, false, true⟩, 4⟩,
  ⟨⟨true, true, false, true, true, false⟩, 4⟩,
  ⟨⟨true, true, false, true, true, true⟩, 4⟩,
  ⟨⟨true, true, true, false, false, true⟩, 4⟩,
  ⟨⟨true, true, true, false, true, false⟩, 4⟩,
  ⟨⟨true, true, true, false, true, true⟩, 4⟩,
  ⟨⟨true, true, true, true, false, false⟩, 4⟩,
  ⟨⟨true, true, true, true, false, true⟩, 4⟩,
  ⟨⟨true, true, true, true, true, false⟩, 4⟩,
  ⟨⟨true, true, true, true, true, true⟩, 4⟩,
  ⟨⟨false, false, false, false, false, false⟩, 5⟩,
  ⟨⟨false, false, false, false, false, true⟩, 5⟩,
  ⟨⟨false, false, false, false, true, false⟩, 5⟩,
  ⟨⟨false, false, false, false, true, true⟩, 5⟩,
  ⟨⟨false, false, false, true, false, false⟩, 5⟩,
  ⟨⟨false, false, false, true, false, true⟩, 5⟩,
  ⟨⟨false, false, false, true, true, false⟩, 5⟩,
  ⟨⟨false, false, true, false, false, false⟩, 5⟩,
  ⟨⟨false, false, true, false, false, true⟩, 5⟩,
  ⟨⟨false, false, true, false, true, false⟩, 5⟩,
  ⟨⟨false, false, true, true, false, false⟩, 5⟩,
  ⟨⟨false, false, true, true, false, true⟩, 5⟩,
  ⟨⟨false, false, true, true, true, false⟩, 5⟩,
  ⟨⟨false, false, true, true, true, true⟩, 5⟩,
  ⟨⟨false, true, false, false, false, false⟩, 5⟩,
  ⟨⟨false, true, false, false, false, true⟩, 5⟩,
  ⟨⟨false, true, false, false, true, false⟩, 5⟩,
  ⟨⟨false, true, false, false, true, true⟩, 5⟩,
  ⟨⟨false, true, false, true, false, false⟩, 5⟩,
  ⟨⟨false, true, false, true, true, false⟩, 5⟩,
  ⟨⟨false, true, false, true, true, true⟩, 5⟩,
  ⟨⟨false, true, true, false, false, false⟩, 5⟩,
  ⟨⟨false, true, true, false, true, false⟩, 5⟩,
  ⟨⟨false, true, true, false, true, true⟩, 5⟩,
  ⟨⟨false, true, true, true, false, false⟩, 5⟩,
  ⟨⟨false, true, true, true, false, true⟩, 5⟩,
  ⟨⟨false, true, true, true, true, false⟩, 5⟩,
  ⟨⟨false, true, true, true, true, true⟩, 5⟩,
  ⟨⟨true, false, false, false, false, false⟩, 5⟩,
  ⟨⟨true, false, false, false, false, true⟩, 5⟩,
  ⟨⟨true, false, false, false, true, false⟩, 5⟩,
  ⟨⟨true, false, false, false, true, true⟩, 5⟩,
  ⟨⟨true, false, false, true, false, false⟩, 5⟩,
  ⟨⟨true, false, false, true, false, true⟩, 5⟩,
  ⟨⟨true, false, false, true, true, true⟩, 5⟩,
  ⟨⟨true, false, true, false, false, false⟩, 5⟩,
  ⟨⟨true, false, true, false, false, true⟩, 5⟩,
  ⟨⟨true, false, true, false, true, true⟩, 5⟩,
  ⟨⟨true, false, true, true, false, false⟩, 5⟩,
  ⟨⟨true, false, true, true, false, true⟩, 5⟩,
  ⟨⟨true, false, true, true, true, false⟩, 5⟩,
  ⟨⟨true, false, true, true, true, true⟩, 5⟩,
  ⟨⟨true, true, false, false, false, false⟩, 5⟩,
  ⟨⟨true, true, false, false, false, true⟩, 5⟩,
  ⟨⟨true, true, false, false, true, false⟩, 5⟩,
  ⟨⟨true, true, false, false, true, true⟩, 5⟩,
  ⟨⟨true, true, false, true, false, true⟩, 5⟩,
  ⟨⟨true, true, false, true, true, false⟩, 5⟩,
  ⟨⟨true, true, false, true, true, true⟩, 5⟩,
  ⟨⟨true, true, true, false, false, true⟩, 5⟩,
  ⟨⟨true, true, true, false, true, false⟩, 5⟩,
  ⟨⟨true, true, true, false, true, true⟩, 5⟩,
  ⟨⟨true, true, true, true, false, false⟩, 5⟩,
  ⟨⟨true, true, true, true, false, true⟩, 5⟩,
  ⟨⟨true, true, true, true, true, false⟩, 5⟩,
  ⟨⟨true, true, true, true, true, true⟩, 5⟩,
]

def cc6YLowCutTableFinset : Finset CC6YCutState := cc6YLowCutTable.toFinset

theorem cc6YLowCutTable_length : cc6YLowCutTable.length = 148 := by rfl

theorem cc6YLowCutTable_cost_lt_six (s : CC6YCutState) (hs : s ∈ cc6YLowCutTable) : s.cost < 6 := by
  have hall : cc6YLowCutTable.all (fun x => decide (x.cost < 6)) = true := by decide
  have hmem := List.all_eq_true.mp hall s hs
  exact of_decide_eq_true hmem

/-- Explicit shore witness realizing each low-cut state. -/
def cc6YLowCutWitness : CC6YCutState -> Finset (Fin 18)
  | ⟨⟨false, false, false, false, false, false⟩, 0⟩ => ∅
  | ⟨⟨true, true, true, true, true, true⟩, 0⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, false, true⟩, 2⟩ => {(⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, true, false⟩, 2⟩ => {(⟨1, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, true, false, false⟩, 2⟩ => {(⟨0, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, false, false, false⟩, 2⟩ => {(⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, true, false, false⟩, 2⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, false, false, false⟩, 2⟩ => {(⟨12, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, true, true, false⟩, 2⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, true, true, true⟩, 2⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, false, false, false⟩, 2⟩ => {(⟨9, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, false, false, true⟩, 2⟩ => {(⟨9, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, true, true, true⟩, 2⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, false, true, true⟩, 2⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, true, true, true⟩, 2⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, false, true, true⟩, 2⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, false, true⟩, 2⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, true, false⟩, 2⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, false, false⟩, 3⟩ => {(⟨2, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, false, true⟩, 3⟩ => {(⟨5, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, true, false⟩, 3⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, true, false, false⟩, 3⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, false, false, false⟩, 3⟩ => {(⟨4, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, true, false, false⟩, 3⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, false, false, false⟩, 3⟩ => {(⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, true, true, false⟩, 3⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, true, true, true⟩, 3⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, false, false, false⟩, 3⟩ => {(⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, false, false, true⟩, 3⟩ => {(⟨5, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, true, true, true⟩, 3⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, false, true, true⟩, 3⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, true, true, true⟩, 3⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, false, true, true⟩, 3⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, false, true⟩, 3⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, true, false⟩, 3⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, true, true⟩, 3⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, false, false⟩, 4⟩ => {(⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, false, true⟩, 4⟩ => {(⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, true, false⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, true, true⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, true, false, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, true, false, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, true, true, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, false, false, false⟩, 4⟩ => {(⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, false, false, true⟩, 4⟩ => {(⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, false, true, false⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, true, false, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, true, false, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, true, true, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, true, true, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, false, false, false⟩, 4⟩ => {(⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, false, false, true⟩, 4⟩ => {(⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, false, true, false⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, false, true, true⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, true, false, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, true, true, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, true, true, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, false, false, false⟩, 4⟩ => {(⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, false, true, false⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, false, true, true⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, true, false, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, true, false, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, true, true, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, true, true, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, false, false, false⟩, 4⟩ => {(⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, false, false, true⟩, 4⟩ => {(⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, false, true, false⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, false, true, true⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, true, false, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, true, false, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, true, true, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, false, false, false⟩, 4⟩ => {(⟨9, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, false, false, true⟩, 4⟩ => {(⟨9, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, false, true, true⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, true, false, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, true, false, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, true, true, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, true, true, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, false, false, false⟩, 4⟩ => {(⟨9, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, false, false, true⟩, 4⟩ => {(⟨9, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, false, true, false⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, false, true, true⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, true, false, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, true, true, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, true, true, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, false, false, true⟩, 4⟩ => {(⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, false, true, false⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, false, true, true⟩, 4⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, false, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, false, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, true, false⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, true, true⟩, 4⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, false, false⟩, 5⟩ => {(⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, false, true⟩, 5⟩ => {(⟨2, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, true, false⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, false, true, true⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, true, false, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, true, false, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, false, true, true, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, false, false, false⟩, 5⟩ => {(⟨2, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, false, false, true⟩, 5⟩ => {(⟨4, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, false, true, false⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, true, false, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, true, false, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, true, true, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, false, true, true, true, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, false, false, false⟩, 5⟩ => {(⟨2, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, false, false, true⟩, 5⟩ => {(⟨5, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, false, true, false⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, false, true, true⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, true, false, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, true, true, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, false, true, true, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, false, false, false⟩, 5⟩ => {(⟨4, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, false, true, false⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, false, true, true⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, true, false, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, true, false, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, true, true, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨false, true, true, true, true, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, false, false, false⟩, 5⟩ => {(⟨2, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, false, false, true⟩, 5⟩ => {(⟨2, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, false, true, false⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, false, true, true⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, true, false, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, true, false, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, false, true, true, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, false, false, false⟩, 5⟩ => {(⟨4, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, false, false, true⟩, 5⟩ => {(⟨4, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, false, true, true⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, true, false, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, true, false, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, true, true, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨true, false, true, true, true, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, false, false, false⟩, 5⟩ => {(⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, false, false, true⟩, 5⟩ => {(⟨5, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, false, true, false⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, false, true, true⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, true, false, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, true, true, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, false, true, true, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, false, false, true⟩, 5⟩ => {(⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, false, true, false⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, false, true, true⟩, 5⟩ => {(⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, false, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18), (⟨17, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, false, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, true, false⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨7, by decide⟩ : Fin 18), (⟨8, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | ⟨⟨true, true, true, true, true, true⟩, 5⟩ => {(⟨0, by decide⟩ : Fin 18), (⟨1, by decide⟩ : Fin 18), (⟨2, by decide⟩ : Fin 18), (⟨3, by decide⟩ : Fin 18), (⟨4, by decide⟩ : Fin 18), (⟨5, by decide⟩ : Fin 18), (⟨6, by decide⟩ : Fin 18), (⟨9, by decide⟩ : Fin 18), (⟨10, by decide⟩ : Fin 18), (⟨11, by decide⟩ : Fin 18), (⟨12, by decide⟩ : Fin 18), (⟨13, by decide⟩ : Fin 18), (⟨14, by decide⟩ : Fin 18), (⟨15, by decide⟩ : Fin 18), (⟨16, by decide⟩ : Fin 18)}
  | _ => ∅

def cc6YEdgePairs : List (Nat × Nat) :=
  [(0,8), (0,13), (1,2), (1,15), (2,3), (2,16), (3,4),
   (3,17), (4,5), (4,13), (5,6), (5,14), (6,7), (6,15),
   (7,8), (7,16), (8,17), (9,10), (9,14), (10,11),
   (10,15), (11,12), (11,16), (12,17)]

def maskCutCost (m : Nat) : Nat :=
  cc6YEdgePairs.foldl (fun acc (u, v) =>
    if ((m >>> u) &&& 1 != (m >>> v) &&& 1) then acc + 1 else acc) 0

def maskSignature (m : Nat) : CC6YSignature := {
  l0 := (m >>> 9) &&& 1 == 1
  l1 := (m >>> 12) &&& 1 == 1
  l2 := (m >>> 13) &&& 1 == 1
  r0 := (m >>> 0) &&& 1 == 1
  r1 := (m >>> 1) &&& 1 == 1
  r2 := (m >>> 14) &&& 1 == 1
}

def maskCutState (m : Nat) : CC6YCutState := {
  signature := maskSignature m
  cost := maskCutCost m
}

def maskToFinset (m : Nat) : Finset (Fin 18) :=
  Finset.univ.filter (fun (v : Fin 18) => (m >>> v.val) &&& 1 == 1)

/-- Minimum achievable cut cost for each 6-bit connector signature. -/
def cc6YMinCutCost : CC6YSignature -> Nat
  | ⟨false, false, false, false, false, false⟩ => 0
  | ⟨false, false, false, false, false, true⟩ => 2
  | ⟨false, false, false, false, true, false⟩ => 2
  | ⟨false, false, false, false, true, true⟩ => 4
  | ⟨false, false, false, true, false, false⟩ => 2
  | ⟨false, false, false, true, false, true⟩ => 4
  | ⟨false, false, false, true, true, false⟩ => 4
  | ⟨false, false, false, true, true, true⟩ => 6
  | ⟨false, false, true, false, false, false⟩ => 2
  | ⟨false, false, true, false, false, true⟩ => 4
  | ⟨false, false, true, false, true, false⟩ => 4
  | ⟨false, false, true, false, true, true⟩ => 6
  | ⟨false, false, true, true, false, false⟩ => 2
  | ⟨false, false, true, true, false, true⟩ => 4
  | ⟨false, false, true, true, true, false⟩ => 4
  | ⟨false, false, true, true, true, true⟩ => 4
  | ⟨false, true, false, false, false, false⟩ => 2
  | ⟨false, true, false, false, false, true⟩ => 4
  | ⟨false, true, false, false, true, false⟩ => 4
  | ⟨false, true, false, false, true, true⟩ => 4
  | ⟨false, true, false, true, false, false⟩ => 4
  | ⟨false, true, false, true, false, true⟩ => 6
  | ⟨false, true, false, true, true, false⟩ => 4
  | ⟨false, true, false, true, true, true⟩ => 4
  | ⟨false, true, true, false, false, false⟩ => 4
  | ⟨false, true, true, false, false, true⟩ => 6
  | ⟨false, true, true, false, true, false⟩ => 4
  | ⟨false, true, true, false, true, true⟩ => 4
  | ⟨false, true, true, true, false, false⟩ => 4
  | ⟨false, true, true, true, false, true⟩ => 4
  | ⟨false, true, true, true, true, false⟩ => 2
  | ⟨false, true, true, true, true, true⟩ => 2
  | ⟨true, false, false, false, false, false⟩ => 2
  | ⟨true, false, false, false, false, true⟩ => 2
  | ⟨true, false, false, false, true, false⟩ => 4
  | ⟨true, false, false, false, true, true⟩ => 4
  | ⟨true, false, false, true, false, false⟩ => 4
  | ⟨true, false, false, true, false, true⟩ => 4
  | ⟨true, false, false, true, true, false⟩ => 6
  | ⟨true, false, false, true, true, true⟩ => 4
  | ⟨true, false, true, false, false, false⟩ => 4
  | ⟨true, false, true, false, false, true⟩ => 4
  | ⟨true, false, true, false, true, false⟩ => 6
  | ⟨true, false, true, false, true, true⟩ => 4
  | ⟨true, false, true, true, false, false⟩ => 4
  | ⟨true, false, true, true, false, true⟩ => 4
  | ⟨true, false, true, true, true, false⟩ => 4
  | ⟨true, false, true, true, true, true⟩ => 2
  | ⟨true, true, false, false, false, false⟩ => 4
  | ⟨true, true, false, false, false, true⟩ => 4
  | ⟨true, true, false, false, true, false⟩ => 4
  | ⟨true, true, false, false, true, true⟩ => 2
  | ⟨true, true, false, true, false, false⟩ => 6
  | ⟨true, true, false, true, false, true⟩ => 4
  | ⟨true, true, false, true, true, false⟩ => 4
  | ⟨true, true, false, true, true, true⟩ => 2
  | ⟨true, true, true, false, false, false⟩ => 6
  | ⟨true, true, true, false, false, true⟩ => 4
  | ⟨true, true, true, false, true, false⟩ => 4
  | ⟨true, true, true, false, true, true⟩ => 2
  | ⟨true, true, true, true, false, false⟩ => 4
  | ⟨true, true, true, true, false, true⟩ => 2
  | ⟨true, true, true, true, true, false⟩ => 2
  | ⟨true, true, true, true, true, true⟩ => 0

end SnarkBounds
