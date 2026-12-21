module

public import Cubic.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

@[expose] public section

/-!
# Circular composition in the small-cuts lemma

The graph is presented with the vertex partition of a circular word and its
indexed junction edges. Removing the junction edges recovers the links of
the blocks, including for a word of length one.
-/

open Finset SimpleGraph

namespace SnarkBounds

/-- A circular composition of `n + 1` blocks, with `m` edges at each junction.
The vertices incident with the ordered semiedges are recorded in `left`
and `right`. Their ambient edges are distinct even when two semiedges
have the same end-vertex. -/
structure SmallCutComposition {V : Type*} (G : SimpleGraph V) (n m : ℕ) where
  blockOf : V → Fin (n + 1)
  left : Fin (n + 1) → Fin m → V
  right : Fin (n + 1) → Fin m → V
  left_block : ∀ i j, blockOf (left i j) = i
  right_block : ∀ i j, blockOf (right i j) = i
  junction_adj : ∀ i j, G.Adj (right i j) (left (i + 1) j)
  junction_injective : Function.Injective
    (fun p : Fin (n + 1) × Fin m => s(right p.1 p.2, left (p.1 + 1) p.2))
  link_same_block : ∀ ⦃u v⦄, G.Adj u v →
    (∀ i j, s(u, v) ≠ s(right i j, left (i + 1) j)) → blockOf u = blockOf v

namespace SmallCutComposition

variable {V : Type*} {G : SimpleGraph V} {n m : ℕ}

/-- The edge at one position of an outgoing junction. -/
def junctionEdge (D : SmallCutComposition G n m) (p : Fin (n + 1) × Fin m) :
    Sym2 V :=
  s(D.right p.1 p.2, D.left (p.1 + 1) p.2)

/-- The graph of links in the block, on that block's vertex set. -/
def blockGraph (D : SmallCutComposition G n m) (i : Fin (n + 1)) :
    SimpleGraph {v : V // D.blockOf v = i} :=
  (G.deleteEdges (Set.range D.junctionEdge)).induce {v | D.blockOf v = i}

/-- The ambient copies of a block's links. -/
noncomputable def links [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (D : SmallCutComposition G n m) (i : Fin (n + 1)) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e =>
    e ∉ Set.range D.junctionEdge ∧ ∀ v ∈ e, D.blockOf v = i)

/-- The ambient edges of the outgoing junction. -/
noncomputable def junctions [DecidableEq V]
    (D : SmallCutComposition G n m) (i : Fin (n + 1)) : Finset (Sym2 V) :=
  univ.image (fun j => D.junctionEdge (i, j))

lemma mem_links_mk [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (D : SmallCutComposition G n m) (i : Fin (n+1)) (u v : V) :
    s(u, v) ∈ D.links i ↔ G.Adj u v ∧ s(u, v) ∉ Set.range D.junctionEdge ∧
      D.blockOf u = i ∧ D.blockOf v = i := by
  classical
  simp [links, SimpleGraph.mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp]

lemma adjacent_blocks (D : SmallCutComposition G n m) {u v : V} (h : G.Adj u v) :
    D.blockOf u = D.blockOf v ∨ D.blockOf v = D.blockOf u + 1 ∨
      D.blockOf u = D.blockOf v + 1 := by
  by_cases hj : s(u, v) ∈ Set.range D.junctionEdge
  · obtain ⟨⟨i, j⟩, he⟩ := hj
    have he' : s(D.right i j, D.left (i + 1) j) = s(u, v) := he
    rcases Sym2.eq_iff.mp he' with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Or.inr (Or.inl (by rw [← hu, ← hv, D.left_block, D.right_block]))
    · exact Or.inr (Or.inr (by rw [← hu, ← hv, D.left_block, D.right_block]))
  · exact Or.inl (D.link_same_block h (fun i j he => hj ⟨(i, j), he.symm⟩))

/-- Vertices of a consecutive strip starting at `start`, of length `len`. -/
def stripVertices [Fintype V]
    (D : SmallCutComposition G n m) (start : Fin (n + 1)) (len : ℕ) :
    Finset V :=
  univ.filter (fun v => (D.blockOf v - start).val < len)

@[simp] lemma mem_stripVertices [Fintype V]
    (D : SmallCutComposition G n m) (start : Fin (n + 1)) (len : ℕ) (v : V) :
    v ∈ D.stripVertices start len ↔ (D.blockOf v - start).val < len := by
  simp [stripVertices]

section Disjoint

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

lemma disjoint_links (D : SmallCutComposition G n m) {i j : Fin (n + 1)}
    (hij : i ≠ j) : Disjoint (D.links i) (D.links j) := by
  refine Finset.disjoint_left.mpr ?_
  intro e hi hj
  obtain ⟨u, v, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
  have hi' := ((D.mem_links_mk i u v).mp hi).2.2.1
  have hj' := ((D.mem_links_mk j u v).mp hj).2.2.1
  exact hij (hi'.symm.trans hj')

omit [Fintype V] [DecidableRel G.Adj] in
lemma disjoint_junctions (D : SmallCutComposition G n m) {i j : Fin (n + 1)}
    (hij : i ≠ j) : Disjoint (D.junctions i) (D.junctions j) := by
  refine Finset.disjoint_left.mpr ?_
  intro e hi hj
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hj
  have he : D.junctionEdge (i, a) = D.junctionEdge (j, b) := ha.trans hb.symm
  exact hij (congrArg Prod.fst (D.junction_injective he))

lemma disjoint_links_junctions (D : SmallCutComposition G n m) (i j : Fin (n + 1)) :
    Disjoint (D.links i) (D.junctions j) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro e hi hj
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hj
  have hno := (Finset.mem_filter.mp hi).2.1
  exact hno ⟨(j, a), ha⟩

end Disjoint

end SmallCutComposition

/-- The disjoint paths pairing the left and right semiedges of each block.
The pairing may differ from the ordering used at a junction. -/
structure SmallCutConnectorPaths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m : ℕ} (D : SmallCutComposition G n m) where
  rightIndex : Fin (n + 1) → Equiv.Perm (Fin m)
  path : ∀ i j, {p : G.Walk (D.left i j) (D.right i (rightIndex i j)) // p.IsPath}
  edge_in_links : ∀ i j e, e ∈ (path i j).val.edges → e ∈ D.links i
  disjoint : ∀ i ⦃j j'⦄, j ≠ j' →
    Disjoint (path i j).val.edges.toFinset (path i j').val.edges.toFinset

end SnarkBounds
