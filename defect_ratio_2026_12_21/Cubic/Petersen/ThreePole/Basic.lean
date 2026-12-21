module
public import Cubic.Petersen.Basic
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Petersen three-pole core

The three-pole is the Petersen graph with old vertex `0` deleted.  Its
vertices are reindexed by `Fin.succ : Fin 9 -> Fin 10`; the three exposed
terminals attach at old vertices `1, 4, 5`, represented here by `0, 3, 4`.
This file only describes the ordinary internal graph and the terminal map.
Matching semantics, including the semiedges, are in `Matching.lean`.
-/

namespace Cubic.Petersen.ThreePole

open SimpleGraph

/-- The twelve internal edges of the Petersen graph after deleting old vertex
`0`, with the surviving vertices reindexed by `Fin 9`. -/
def poleEdges : List (Sym2 (Fin 9)) :=
  [ s(0, 1), s(1, 2), s(2, 3),
    s(0, 5), s(1, 6), s(2, 7), s(3, 8),
    s(4, 6), s(6, 8), s(8, 5), s(5, 7), s(7, 4) ]

/-- The three semiedge attachment vertices, in terminal order. -/
def poleTerminal : Fin 3 -> Fin 9
  | 0 => 0
  | 1 => 3
  | 2 => 4

/-- The three terminal vertices of the pole, as a list. -/
def poleTerminals : List (Fin 9) := [0, 3, 4]

/-- The ordinary internal graph of the three-pole. -/
def graph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromEdgeSet poleEdges.toFinset

instance : DecidableRel graph.Adj := by
  intro u v
  change Decidable (s(u, v) ∈ poleEdges.toFinset ∧ u ≠ v)
  infer_instance

/-- The three terminal vertices are pairwise distinct. -/
theorem poleTerminal_injective : Function.Injective poleTerminal := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [poleTerminal] at h ⊢

/-- Each terminal vertex lies in `poleTerminals`. -/
theorem poleTerminal_mem (j : Fin 3) : poleTerminal j ∈ poleTerminals := by
  fin_cases j <;> simp [poleTerminal, poleTerminals]

/-- Adjacency in the pole graph is membership of the pair in `poleEdges`, with distinct ends. -/
theorem graph_adj_iff (u v : Fin 9) :
    graph.Adj u v ↔ s(u, v) ∈ poleEdges.toFinset ∧ u ≠ v := by
  rfl

/-- The reindexing from the three-pole vertices to the shared Petersen graph. -/
def toPetersen (u : Fin 9) : Fin 10 := u.succ

/-- The reindexing `toPetersen` from the pole vertices to Petersen vertices is injective. -/
theorem toPetersen_injective : Function.Injective toPetersen := by
  intro u v h
  apply Fin.ext
  have hv := congrArg (fun x : Fin 10 => x.val) h
  simpa [toPetersen] using Nat.succ.inj hv

/-- Exact semantic correspondence to the shared Petersen graph: this is an adjacency
statement, so it does not depend on either edge-list ordering. -/
theorem adj_iff_shared (u v : Fin 9) :
    graph.Adj u v ↔ Cubic.Petersen.graph.Adj (toPetersen u) (toPetersen v) := by
  fin_cases u <;> fin_cases v <;> decide

/-- The pole has nine vertices. -/
theorem order : Fintype.card (Fin 9) = 9 := by decide

/-- The pole graph has twelve internal edges. -/
theorem size : graph.edgeFinset.card = 12 := by decide

/-- Internal degree is two at the terminals `0, 3, 4` and three at the other pole vertices. -/
theorem incident_degree (u : Fin 9) :
    (SimpleGraph.incident graph u).card =
      if u = 0 ∨ u = 3 ∨ u = 4 then 2 else 3 := by
  fin_cases u <;> decide

/-- Each terminal vertex has two internal edges. -/
theorem terminal_degree (j : Fin 3) :
    (SimpleGraph.incident graph (poleTerminal j)).card = 2 := by
  fin_cases j <;> decide

/-- Each non-terminal pole vertex has three internal edges. -/
theorem internal_degree_of_not_terminal (u : Fin 9)
    (hu : u ∉ poleTerminals) :
    (SimpleGraph.incident graph u).card = 3 := by
  fin_cases u <;> simp [poleTerminals] at hu ⊢ <;> decide

/-- A five-cycle `0-1-6-8-5-0` of the pole graph, as a walk. -/
def cycle5 : graph.Walk (0 : Fin 9) 0 :=
  Walk.cons (u := 0) (v := 1) (by decide)
  (Walk.cons (u := 1) (v := 6) (by decide)
  (Walk.cons (u := 6) (v := 8) (by decide)
  (Walk.cons (u := 8) (v := 5) (by decide)
  (Walk.cons (u := 5) (v := 0) (by decide) Walk.nil))))

/-- `cycle5` is a cycle. -/
theorem cycle5_isCycle : cycle5.IsCycle := by
  refine ⟨⟨⟨by decide⟩, fun h => by contradiction⟩, by decide⟩

/-- `cycle5` has length five. -/
theorem cycle5_length : cycle5.length = 5 := by
  simp [cycle5]

end Cubic.Petersen.ThreePole
