module

public import SnarkBounds.DefectRatio.CC6CutGraph

@[expose] public section

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph Cubic.GraphData

instance cc6PoleSize_neZero (L : CC6Letter) : NeZero (cc6PoleSize L) :=
  ⟨by cases L <;> decide⟩

def cc6ClosureSeamEdges (L : CC6Letter) : List (Nat × Nat) :=
  match L with
  | .P => [(100, 19), (101, 22), (114, 1)]
  | .N => [(40, 13), (41, 16), (54, 0)]

def cc6ClosureEdges (L : CC6Letter) : List (Nat × Nat) :=
  match L with
  | .P => p6Links ++ cc6ClosureSeamEdges .P
  | .N => n6Links ++ cc6ClosureSeamEdges .N

def cc6ClosureSeamEdgesFinset (L : CC6Letter) : Finset (Sym2 (Fin (cc6PoleSize L))) :=
  ((List.finRange 3).map fun j => s(cc6Right L j, cc6Left L j)).toFinset

def cc6ClosedPoleEdgesFinset (L : CC6Letter) : Finset (Sym2 (Fin (cc6PoleSize L))) :=
  ((cc6ClosureEdges L).map fun e =>
    s(Fin.ofNat (cc6PoleSize L) e.1, Fin.ofNat (cc6PoleSize L) e.2)).toFinset

def cc6ClosedPoleGraph (L : CC6Letter) : SimpleGraph (Fin (cc6PoleSize L)) :=
  Cubic.GraphData.graphOfEdgeFinset (cc6ClosedPoleEdgesFinset L)

instance cc6ClosedPoleGraphDecidableAdj (L : CC6Letter) :
    DecidableRel (cc6ClosedPoleGraph L).Adj :=
  Cubic.GraphData.graphOfEdgeFinsetDecidableAdj (cc6ClosedPoleEdgesFinset L)

def cc6ClosedPoleAdjL (L : CC6Letter) : List (List Nat) :=
  cc6AdjListOf (cc6PoleSize L) (cc6ClosureEdges L)

private theorem cc6ClosureEdges_bnd (L : CC6Letter) :
    ∀ e ∈ cc6ClosureEdges L,
      e.1 < cc6PoleSize L ∧ e.2 < cc6PoleSize L ∧ e.1 ≠ e.2 := by
  cases L
  · intro e he
    simp only [cc6ClosureEdges, cc6ClosureSeamEdges, List.mem_append] at he ⊢
    rcases he with he | he
    · exact p6Links_bnd e he
    · simp at he
      rcases he with rfl | rfl | rfl <;> decide
  · intro e he
    simp only [cc6ClosureEdges, cc6ClosureSeamEdges, List.mem_append] at he ⊢
    rcases he with he | he
    · exact n6Links_bnd e he
    · simp at he
      rcases he with rfl | rfl | rfl <;> decide

theorem cc6ClosedPoleAdjL_sound (L : CC6Letter) (u v : Fin (cc6PoleSize L))
    (huv : (cc6ClosedPoleGraph L).Adj u v) : v.val ∈ (cc6ClosedPoleAdjL L).getD u.val [] := by
  have hE : cc6ClosedPoleEdgesFinset L =
      ((cc6ClosureEdges L).map fun e =>
        s(Fin.ofNat (cc6PoleSize L) e.1, Fin.ofNat (cc6PoleSize L) e.2)).toFinset := rfl
  exact (mem_adjListOf_iff (cc6ClosureEdges L) (cc6ClosureEdges_bnd L)
    (cc6ClosedPoleEdgesFinset L) hE u v.val).2 ⟨v.isLt, huv⟩

theorem cc6ClosedPole_no_short_cycle (L : CC6Letter) {u : Fin (cc6PoleSize L)}
    (w : (cc6ClosedPoleGraph L).Walk u u) (hw : w.IsCycle) : 6 ≤ w.length := by
  have hok : noShortCyclesCheck (cc6ClosedPoleAdjL L) (cc6PoleSize L) = true := by
    cases L <;> decide +kernel
  exact noShortCycles_sound (cc6ClosedPoleGraph L) (cc6ClosedPoleAdjL L)
    (fun u v huv => cc6ClosedPoleAdjL_sound L u v huv) hok w hw

/-!
One-block transfer interface for the word graph:

For `W : Fin 1 → CC6Letter`, the intended graph embedding is
`cc6WordGraph W →g cc6ClosedPoleGraph (W 0)` with vertex map
`x ↦ ⟨x.2.val, by simpa [congrArg W (Subsingleton.elim x.1 0)] using x.2.isLt⟩`.
Its injectivity follows from equality of the `Fin 1` block indices and then
equality of the `Fin` values. For adjacency preservation, split
`cc6WordGraph_adj_iff` into its two clauses: the internal clause transports
the pole adjacency across the unique block-index equality; the junction clause
is one of the three edges `cc6Right (W 0) lane -- cc6Left (W 0) lane`, already
included in `cc6ClosedPoleEdgesFinset`. Once this embedding is established,
`Walk.IsCycle.map` and `cc6ClosedPole_no_short_cycle` give girth at least six
for every one-block word closure.
-/

end SnarkBounds.DefectRatio
