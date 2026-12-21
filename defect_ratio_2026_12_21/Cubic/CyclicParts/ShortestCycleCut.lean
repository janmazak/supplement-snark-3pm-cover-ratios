module
public import Cubic.Basic
public import Cubic.InducedCycle
public import Cubic.CyclicParts.ForestCount
public import Cubic.CyclicParts.ShortestCycle
public import Cubic.CyclicParts.CycleCountHelpers

meta import Mathlib.Tactic.Set

@[expose] public section

/-!
# The cut of a shortest cycle in finite simple cubic graphs

Let `c` be a shortest cycle of a finite simple cubic graph `G`, with vertex set `S`. Every vertex of
`S` has exactly one neighbour outside `S`, so `|δS| = |S| = c.length` (`card_edgeBoundary_shortest`).

* `exists_isCyclicCut_card_of_isShortestCycle` (paper Proposition 1, Proposition 2 for `cc ≤ g`):
  either `δS` is a cycle-separating cut of size `g = c.length`, or the order and girth are the
  exceptional pair `(4, 3)` (K4) or `(6, 4)` (K3,3). These are the simple cubic exceptions; the
  multigraph exception `Θ2` has no simple form and is not in scope here.
* `not_exists_isCyclicCut_iff`: a finite simple cubic graph has no cycle-separating edge cut exactly
  in the two exceptional cases. The exceptions are shown to have no cut by an order count.
* `card_le_of_cyclicShore`: a cyclic shore has at least `g` vertices.

The proof of the first item: if the outside `H = V ∖ S` is acyclic, the forest identity gives
`g = |H| + 2c(H)`. For `g ≥ 5` every outside vertex has at most one neighbour in `S`, so
`g = |S| ≤ |H|`, a contradiction. For `g ∈ {3, 4}` the identity leaves only `(|H|, c(H)) = (1, 1)`
or `(2, 1)`, which give the exceptional orders.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex of a shortest cycle `c` in a cubic graph has exactly one neighbour outside the
vertex set of `c`. -/
theorem unique_outside_of_isShortestCycle {G : SimpleGraph V} [DecidableRel G.Adj] (hC : IsCubic G)
    {v : V} {c : G.Walk v v} (hc : IsShortestCycle c) {x : V} (hx : x ∈ c.support) :
    ∃! w, w ∉ c.support.toFinset ∧ G.Adj x w := by
  classical
  set S := c.support.toFinset with hS
  have hmemS : ∀ u, u ∈ S ↔ u ∈ c.support := fun u => List.mem_toFinset
  have hxS : x ∈ S := (hmemS x).mpr hx
  -- the neighbours of `x` on the cycle are exactly the two cycle-neighbours
  have h2 := hc.1.ncard_neighborSet_toSubgraph_eq_two hx
  obtain ⟨a, b, hab, hN⟩ := Set.ncard_eq_two.mp h2
  have hmemN : ∀ u, u ∈ c.toSubgraph.neighborSet x ↔ s(x, u) ∈ c.edges := by
    intro u
    rw [Subgraph.mem_neighborSet, ← Walk.mem_edges_toSubgraph]
    exact Iff.rfl
  have hfilt : (G.neighborFinset x).filter (· ∈ S) = {a, b} := by
    ext u
    simp only [mem_filter, mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hadj, huS⟩
      have hedge := adj_mem_edges_of_isShortestCycle hc hx ((hmemS u).mp huS) hadj
      have hu : u ∈ c.toSubgraph.neighborSet x := (hmemN u).mpr hedge
      rw [hN] at hu
      simpa using hu
    · rintro (h | h) <;> rw [h]
      · have ha : a ∈ c.toSubgraph.neighborSet x := by rw [hN]; simp
        have hedge := (hmemN a).mp ha
        exact ⟨c.adj_of_mem_edges hedge, (hmemS a).mpr (c.snd_mem_support_of_mem_edges hedge)⟩
      · have hb : b ∈ c.toSubgraph.neighborSet x := by rw [hN]; simp
        have hedge := (hmemN b).mp hb
        exact ⟨c.adj_of_mem_edges hedge, (hmemS b).mpr (c.snd_mem_support_of_mem_edges hedge)⟩
  have hdeg : (G.neighborFinset x).card = 3 := by
    rw [card_neighborFinset_eq_degree]
    exact hC x
  have hsplit := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x)
    (fun u => u ∈ S)
  rw [hfilt, card_pair hab, hdeg] at hsplit
  have hone : ((G.neighborFinset x).filter (fun w => w ∉ S)).card = 1 := by omega
  exact exists_unique_outside_of_card G S x hone

/-- The boundary of the vertex set of a shortest cycle in a cubic graph has size `c.length`. -/
theorem card_edgeBoundary_isShortestCycle {G : SimpleGraph V} [DecidableRel G.Adj] (hC : IsCubic G)
    {v : V} {c : G.Walk v v} (hc : IsShortestCycle c) :
    (edgeBoundary G c.support.toFinset).card = c.length := by
  rw [card_edgeBoundary_eq_card_of_unique_outside G c.support.toFinset]
  · exact card_support_toFinset_of_isCycle hc.1
  · intro y hy
    exact unique_outside_of_isShortestCycle hC hc ((List.mem_toFinset).mp hy)

omit [Fintype V] in
/-- A cyclic shore has at least `g` vertices, where `g` is the length of a shortest cycle. -/
theorem card_le_of_cyclicShore {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : IsShortestCycle c)
    {X : Finset V} (h : cyclicShore G X) : c.length ≤ X.card := by
  unfold cyclicShore at h
  have hex : ∃ (u : (X : Set V)) (d : (G.induce (X : Set V)).Walk u u), d.IsCycle := by
    by_contra hcon
    apply h
    intro u d hd
    exact hcon ⟨u, d, hd⟩
  obtain ⟨u, d, hd⟩ := hex
  have hinj : Function.Injective (indHom (G := G) (X : Set V)) :=
    fun a b hab => Subtype.val_injective hab
  have hm : ((d.map (indHom (X : Set V))).IsCycle) :=
    (Walk.isCycle_map_iff_of_injective hinj).mpr hd
  have hsub : ∀ z ∈ (d.map (indHom (X : Set V))).support, z ∈ X := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact Finset.mem_coe.mp a.2
  exact le_trans (hc.2 _ hm) (length_le_card_of_isCycle_of_support_subset _ hm hsub)

/-- Paper Proposition 1 and the bound `cc ≤ g` for finite simple cubic graphs, in the form: for a
shortest cycle `c`, either `δ(V(c))` is a cycle-separating edge cut of size `g = c.length`, or the
graph is one of the two simple exceptions, of order `4` and girth `3` (K4) or of order `6` and girth
`4` (K3,3). -/
theorem exists_isCyclicCut_card_of_isShortestCycle {G : SimpleGraph V} [DecidableRel G.Adj]
    (hC : IsCubic G) {v : V} {c : G.Walk v v} (hc : IsShortestCycle c) :
    (∃ X, IsCyclicCut G X ∧ (edgeBoundary G X).card = c.length) ∨
      (Fintype.card V = 4 ∧ c.length = 3) ∨ (Fintype.card V = 6 ∧ c.length = 4) := by
  classical
  set S := c.support.toFinset with hS
  have hmemS : ∀ u, u ∈ S ↔ u ∈ c.support := fun u => List.mem_toFinset
  have hδ : (edgeBoundary G S).card = c.length := card_edgeBoundary_isShortestCycle hC hc
  have hSc : S.card = c.length := card_support_toFinset_of_isCycle hc.1
  have hg3 : 3 ≤ c.length := hc.1.three_le_length
  have hv : v ∈ S := (hmemS v).mpr c.start_mem_support
  obtain ⟨w0, ⟨hw0S, hw0adj⟩, -⟩ := unique_outside_of_isShortestCycle hC hc c.start_mem_support
  have hw0H : w0 ∈ univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw0S⟩
  have hHne : (univ \ S).Nonempty := ⟨w0, hw0H⟩
  have hSne : S.Nonempty := ⟨v, hv⟩
  have hcycS : cyclicShore G S :=
    not_acyclic_induce_of_cycle c hc.1 (S : Set V) (fun x hx => (hmemS x).mpr hx)
  by_cases hH : cyclicShore G (univ \ S)
  · exact Or.inl ⟨S, ⟨hSne, hHne, hcycS, hH⟩, hδ⟩
  · right
    have hHa : (G.induce ((univ \ S : Finset V) : Set V)).IsAcyclic := by
      unfold cyclicShore at hH
      exact not_not.mp hH
    have hforest := card_edgeBoundary_eq_card_add_two_mul_card_connectedComponent G hC (univ \ S) hHa
    rw [edgeBoundary_compl, hδ] at hforest
    have : Nonempty ((univ \ S : Finset V) : Set V) := ⟨⟨w0, hw0H⟩⟩
    have hk : 0 < Nat.card (G.induce ((univ \ S : Finset V) : Set V)).ConnectedComponent :=
      Nat.card_pos
    have hm : 0 < (univ \ S).card := Finset.card_pos.mpr hHne
    have hcard : (univ \ S).card + S.card = Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (subset_univ S), Finset.card_univ]
    by_cases hbig : 5 ≤ c.length
    · exfalso
      -- every outside vertex has at most one neighbour on the cycle
      have hspec : ∀ x ∈ S, ∃ w, w ∉ S ∧ G.Adj x w := fun x hx =>
        ((unique_outside_of_isShortestCycle hC hc ((hmemS x).mp hx)).exists).imp
          fun w hw => ⟨hw.1, hw.2⟩
      choose! f hf using hspec
      have hinj : S.card ≤ (univ \ S).card := by
        refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hf x (Finset.mem_coe.mp hx)).1⟩)
        · by_contra hne
          have hx' := Finset.mem_coe.mp hx
          have hy' := Finset.mem_coe.mp hy
          have hfx := hf x hx'
          have hfy := hf y hy'
          refine false_of_two_outside_neighbours hc hbig ((hmemS x).mp hx') ((hmemS y).mp hy')
            (w := f x) (fun h => hfx.1 ((hmemS _).mpr h)) hne hfx.2 ?_
          rw [hxy]
          exact hfy.2
      omega
    · have hg : c.length = 3 ∨ c.length = 4 := by omega
      rcases hg with h3 | h4
      · exact Or.inl ⟨by omega, h3⟩
      · exact Or.inr ⟨by omega, h4⟩

/-- A finite simple cubic graph has no cycle-separating edge cut exactly in the two simple exceptional
cases of paper Proposition 1: order `4` with girth `3` (K4) and order `6` with girth `4` (K3,3). -/
theorem not_exists_isCyclicCut_iff {G : SimpleGraph V} [DecidableRel G.Adj] (hC : IsCubic G)
    {v : V} {c : G.Walk v v} (hc : IsShortestCycle c) :
    (¬ ∃ X, IsCyclicCut G X) ↔
      ((Fintype.card V = 4 ∧ c.length = 3) ∨ (Fintype.card V = 6 ∧ c.length = 4)) := by
  constructor
  · intro hn
    rcases exists_isCyclicCut_card_of_isShortestCycle hC hc with ⟨X, hX, -⟩ | h | h
    · exact absurd ⟨X, hX⟩ hn
    · exact Or.inl h
    · exact Or.inr h
  · rintro (⟨hn, hl⟩ | ⟨hn, hl⟩) ⟨X, hX⟩ <;> obtain ⟨-, -, h1, h2⟩ := hX
    · have a1 := card_le_of_cyclicShore hc h1
      have a2 := card_le_of_cyclicShore hc h2
      have hcard : (univ \ X).card + X.card = Fintype.card V := by
        rw [Finset.card_sdiff_add_card_eq_card (subset_univ X), Finset.card_univ]
      omega
    · have a1 := card_le_of_cyclicShore hc h1
      have a2 := card_le_of_cyclicShore hc h2
      have hcard : (univ \ X).card + X.card = Fintype.card V := by
        rw [Finset.card_sdiff_add_card_eq_card (subset_univ X), Finset.card_univ]
      omega

end SimpleGraph
