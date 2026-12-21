module

public import Cubic.GraphData
public import SnarkBounds.GraphProperties
public import SnarkBounds.GraphIsoCoverage
public import SnarkBounds.CyclicConnectivity
public import SnarkBounds.BoundaryMembership
public import SnarkBounds.FourPoleClosure
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Cubic.Basic

@[expose] public section


/-!
# Pole `D` of the four-periodic cyclic-connectivity-5 lift

The five-terminal pole `D` on `Fin 25`: its internal edges, terminal vertices,
the cycle of length five, and the terminal-distance facts. The column-five
colour graph built from `D` lives in `SnarkBounds.CC5Construction.ColGraph`.
-/

namespace SnarkBounds

open SimpleGraph Finset

abbrev DVertexCC5 := Fin 25

inductive DTerminal
  | u | v | w | x | y
  deriving DecidableEq, Repr

instance : Fintype DTerminal where
  elems := {.u, .v, .w, .x, .y}
  complete := by intro t; cases t <;> simp

def dTerminalVertex : DTerminal -> DVertexCC5
  | .u => 0
  | .v => 2
  | .w => 12
  | .x => 23
  | .y => 22

/-- The 35 internal edges of the Jin--Steffen five-pole `D`. -/
def dInternalEdges : Finset (Sym2 DVertexCC5) :=
  ([s(9,13), s(9,14), s(10,11), s(10,13), s(11,15), s(12,10),
    s(12,14), s(14,15), s(0,1), s(0,7), s(1,3), s(1,6), s(2,5),
    s(2,6), s(3,4), s(3,5), s(4,8), s(5,7), s(6,8), s(7,9),
    s(13,16), s(15,19), s(8,11), s(4,24), s(16,17), s(16,23),
    s(17,21), s(17,22), s(18,22), s(18,19), s(19,24), s(20,18),
    s(20,21), s(20,23), s(21,24)] : List (Sym2 DVertexCC5)).toFinset

def dGraph : SimpleGraph DVertexCC5 := Cubic.GraphData.graphOfEdgeFinset dInternalEdges

instance dGraphDecidableAdj : DecidableRel dGraph.Adj :=
  Cubic.GraphData.graphOfEdgeFinsetDecidableAdj dInternalEdges

theorem dInternalEdges_card : dInternalEdges.card = 35 := by
  decide +kernel

theorem dTerminalVertex_injective : Function.Injective dTerminalVertex := by
  intro a b h
  have key : ∀ a b : DTerminal, dTerminalVertex a = dTerminalVertex b → a = b := by
    decide +kernel
  exact key a b h

lemma dGraph_edgeFinset_eq : dGraph.edgeFinset = dInternalEdges :=
  Cubic.GraphData.graphOfEdgeFinset_edgeFinset dInternalEdges (by decide)

lemma dGraph_adj_iff (u v : DVertexCC5) :
    dGraph.Adj u v ↔ s(u, v) ∈ dInternalEdges := by
  have hd := dGraph_edgeFinset_eq
  rw [← mem_edgeSet, ← mem_edgeFinset, hd]

theorem dGraph_terminal_degree (t : DTerminal) :
    (SimpleGraph.incident dGraph (dTerminalVertex t)).card = 2 := by
  rw [SimpleGraph.incident, dGraph_edgeFinset_eq]
  fin_cases t <;> decide

theorem dGraph_nonterminal_degree (z : DVertexCC5)
    (h : ∀ t, z ≠ dTerminalVertex t) :
    (SimpleGraph.incident dGraph z).card = 3 := by
  rw [SimpleGraph.incident, dGraph_edgeFinset_eq]
  revert z h
  decide

def dParent : DVertexCC5 → DVertexCC5
  | 0 => 0
  | 1 => 0
  | 2 => 5
  | 3 => 1
  | 4 => 3
  | 5 => 7
  | 6 => 1
  | 7 => 0
  | 8 => 4
  | 9 => 7
  | 10 => 13
  | 11 => 10
  | 12 => 10
  | 13 => 9
  | 14 => 9
  | 15 => 14
  | 16 => 13
  | 17 => 16
  | 18 => 22
  | 19 => 18
  | 20 => 18
  | 21 => 17
  | 22 => 17
  | 23 => 16
  | 24 => 21
  | _ => 0

lemma dParent_adj_or_self (v : DVertexCC5) :
    v = dParent v ∨ dGraph.Adj v (dParent v) := by
  have hd := dGraph_adj_iff
  simp_rw [hd]
  fin_cases v <;> decide

lemma dParent_reachable (v : DVertexCC5) :
    dGraph.Reachable v (dParent v) := by
  rcases dParent_adj_or_self v with hv | hadj
  · nth_rw 1 [hv]
  · exact hadj.reachable

lemma dParent_iterate_reachable (k : Nat) (v : DVertexCC5) :
    dGraph.Reachable v (dParent^[k] v) := by
  induction k generalizing v with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih v).trans (dParent_reachable (dParent^[k] v))

def dCycle5 : dGraph.Walk (0 : DVertexCC5) 0 :=
  Walk.cons (u := 0) (v := 1) (by rw [dGraph_adj_iff]; decide)
  (Walk.cons (u := 1) (v := 3) (by rw [dGraph_adj_iff]; decide)
  (Walk.cons (u := 3) (v := 5) (by rw [dGraph_adj_iff]; decide)
  (Walk.cons (u := 5) (v := 7) (by rw [dGraph_adj_iff]; decide)
  (Walk.cons (u := 7) (v := 0) (by rw [dGraph_adj_iff]; decide) Walk.nil))))

lemma dCycle5_isCycle : dCycle5.IsCycle := by
  refine ⟨⟨⟨by decide⟩, fun h => by contradiction⟩, by decide⟩

lemma no_walk_two {u v : DVertexCC5} (p : dGraph.Walk u v) (hp : p.length = 2) :
    ∃ z, dGraph.Adj u z ∧ dGraph.Adj z v := by
  cases p with
  | nil => contradiction
  | cons h1 p' =>
    cases p' with
    | nil =>
      dsimp [Walk.length] at hp
      contradiction
    | cons h2 p'' =>
      cases p'' with
      | nil => exact ⟨_, h1, h2⟩
      | cons h3 p''' =>
        dsimp [Walk.length] at hp
        omega

inductive CC5Side
  | A | B
  deriving DecidableEq, Repr

instance : Fintype CC5Side where
  elems := {.A, .B}
  complete := by intro s; cases s <;> simp


end SnarkBounds
