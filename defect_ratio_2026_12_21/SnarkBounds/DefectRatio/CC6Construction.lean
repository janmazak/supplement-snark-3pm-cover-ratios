module

public import SnarkBounds.DefectRatio.CC6Word
public import SnarkBounds.BoundaryMembership
public import Cubic.Petersen.Basic

@[expose] public section

/-!
Finite correspondence for the labelled pieces of the Section 9 construction.
The paper calls the six-pole `F`. The edge list uses the older name `Y`.
-/

namespace SnarkBounds.DefectRatio

open SimpleGraph

def p6CyclePair (i : Fin 6) : Sym2 (Fin 10) :=
  s(Fin.ofNat 10 (p6CycleVert i), Fin.ofNat 10 (p6CycleVert (i + 1)))

/-- The chosen ordered cycle is exactly the part outside the closed neighbourhood of vertex 9. -/
theorem p6_cycle_vertices_iff (v : Fin 10) :
    (∃ i : Fin 6, p6CycleVert i = v.val) ↔
      v ≠ 9 ∧ ¬ Cubic.Petersen.graph.Adj 9 v := by
  fin_cases v <;> decide +kernel

theorem p6_cycle_adjacency (i : Fin 6) :
    Cubic.Petersen.graph.Adj (Fin.ofNat 10 (p6CycleVert i))
      (Fin.ofNat 10 (p6CycleVert (i + 1))) := by
  fin_cases i <;> decide +kernel

def p6BasePair (e : Nat × Nat) : Sym2 (Fin 10) :=
  s(Fin.ofNat 10 e.1, Fin.ofNat 10 e.2)

/-- The retained base links are precisely the Petersen edges outside the cycle. -/
theorem p6_base_adjacency (u v : Fin 10) :
    s(u, v) ∈ (p6BaseEdges.map p6BasePair).toFinset ↔
      Cubic.Petersen.graph.Adj u v ∧ ∀ i : Fin 6, s(u, v) ≠ p6CyclePair i := by
  revert u v
  decide +kernel

def n6CyclePair (i : Fin 3) : Sym2 (Fin 4) :=
  s(Fin.ofNat 4 (n6CycleVert i), Fin.ofNat 4 (n6CycleVert (i + 1)))

def n6BasePair (e : Nat × Nat) : Sym2 (Fin 4) :=
  s(Fin.ofNat 4 e.1, Fin.ofNat 4 e.2)

/-- The retained base links in the complete graph are precisely those outside the triangle. -/
theorem n6_base_adjacency (u v : Fin 4) :
    s(u, v) ∈ (n6BaseEdges.map n6BasePair).toFinset ↔
      u ≠ v ∧ ∀ i : Fin 3, s(u, v) ≠ n6CyclePair i := by
  revert u v
  decide +kernel

/-- Relabel the eighteen vertices that remain after removing 1 and 10 from `J_5`. -/
def cc6FlowerLabel (v : Fin 18) : Nat :=
  if v.val = 0 then 0 else if v.val < 9 then v.val + 1 else v.val + 2

theorem cc6_flower_label_iff (v : Fin 20) :
    (∃ u : Fin 18, cc6FlowerLabel u = v.val) ↔ v ≠ 1 ∧ v ≠ 10 := by
  revert v
  decide +kernel

def cc6FlowerRings : List (Nat × Nat) :=
  ((List.range 10).map fun i => (i, (i + 1) % 10)) ++
  ((List.range 5).map fun i => (10 + i, 10 + (i + 1) % 5))

def cc6FlowerSpokes : List (Nat × Nat) :=
  (List.range 5).flatMap fun i => [(15 + i, i), (15 + i, 5 + i), (15 + i, 10 + i)]

def cc6PairListed (es : List (Nat × Nat)) (u v : Nat) : Bool :=
  es.any fun (a, b) => (a == u && b == v) || (a == v && b == u)

/-- The compact edge list of the six-pole is the restriction of the labelled flower graph. -/
theorem cc6_flower_links (u v : Fin 18) :
    cc6PairListed SnarkBounds.cc6YEdgePairs u.val v.val =
      cc6PairListed (cc6FlowerRings ++ cc6FlowerSpokes) (cc6FlowerLabel u) (cc6FlowerLabel v) := by
  revert u v
  decide +kernel

/-- The first and last copy use the paper's connector order in the flower labels. -/
theorem cc6_flower_ordered_terminals :
    ([9, 12, 13] : List (Fin 18)).map cc6FlowerLabel = [11, 14, 15] ∧
    ([0, 1, 14] : List (Fin 18)).map cc6FlowerLabel = [0, 2, 16] := by
  decide +kernel

/-- The two ordered input lists used to assign edge variables in the cut templates. -/
def cc6PoleLinkPairs : (L : CC6Letter) → List (Fin (cc6PoleSize L) × Fin (cc6PoleSize L))
  | .P => p6Links.map fun e => (Fin.ofNat 118 e.1, Fin.ofNat 118 e.2)
  | .N => n6Links.map fun e => (Fin.ofNat 58 e.1, Fin.ofNat 58 e.2)

private def crosses {V : Type*} [DecidableEq V] (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ S) != decide (v ∈ S), fun u v => by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]⟩

set_option backward.isDefEq.respectTransparency false in
/-- Count the internal boundary in list order, keeping the cut test used by the CNF. -/
theorem cc6_poleBoundary_card_eq_countP (L : CC6Letter) (S : Finset (Fin (cc6PoleSize L))) :
    ((cc6PoleGraph L).edgeBoundary S).card =
      (cc6PoleLinkPairs L).countP (fun e => decide (e.1 ∈ S) != decide (e.2 ∈ S)) := by
  let es := (cc6PoleLinkPairs L).map fun e => s(e.1, e.2)
  have hlist : (cc6PoleGraph L).edgeFinset = es.toFinset := by
    cases L
    · ext e
      rw [SimpleGraph.mem_edgeFinset]
      change e ∈ p6Graph.edgeSet ↔ e ∈ es.toFinset
      rw [← SimpleGraph.mem_edgeFinset, p6Graph_edgeFinset, p6EdgesFinset_eq_map]
      simp only [es, cc6PoleLinkPairs, List.map_map, Function.comp_def]
      exact Iff.rfl
    · ext e
      rw [SimpleGraph.mem_edgeFinset]
      change e ∈ n6Graph.edgeSet ↔ e ∈ es.toFinset
      rw [← SimpleGraph.mem_edgeFinset, n6Graph_edgeFinset, n6EdgesFinset_eq_map]
      simp only [es, cc6PoleLinkPairs, List.map_map, Function.comp_def]
      exact Iff.rfl
  have hnd : es.Nodup := by
    cases L
    · simpa only [es, cc6PoleSize, cc6PoleLinkPairs, List.map_map, Function.comp_def] using
        map_sym2_nodup_of_canon p6Links_bnd p6Links_nodup
    · simpa only [es, cc6PoleSize, cc6PoleLinkPairs, List.map_map, Function.comp_def] using
        map_sym2_nodup_of_canon n6Links_bnd n6Links_nodup
  have hboundary : (cc6PoleGraph L).edgeBoundary S = es.toFinset.filter (crosses S · = true) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_filter, ← hlist, SimpleGraph.mem_edgeFinset,
        SnarkBounds.pair_mem_boundary_iff_adj]
      change (_ ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S))) ↔
        (_ ∧ (decide (u ∈ S) != decide (v ∈ S)) = true)
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  rw [hboundary, hnd.card_eq_countP, List.countP_map]
  congr 1

end SnarkBounds.DefectRatio
