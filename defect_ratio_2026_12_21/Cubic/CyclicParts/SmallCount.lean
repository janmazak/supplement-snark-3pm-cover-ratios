module
public import Cubic.CyclicParts.Basic
public import Cubic.CyclicParts.ForestCount
public import Mathlib.Combinatorics.SimpleGraph.Girth

meta import Mathlib.Tactic.Set

@[expose] public section

/-!
# Small counts for cyclic parts in cubic graphs

* `SimpleGraph.card_union_le_two_mul_sub_four`: two disjoint nonempty acyclic shores with boundary
  at most `k` have union of size at most `2k - 4`.
* `SimpleGraph.not_card_le_two_mul_sub_four`: for `k ≤ 5` and `k < g`, a cyclic part with boundary
  of size `k` has more than `2k - 4` vertices, when the girth is at least `g`.

The girth hypothesis is Mathlib's `(g : ℕ∞) ≤ G.egirth`, equivalently every cycle of `G` has length
at least `g` (`SimpleGraph.le_egirth`).
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonempty acyclic shore of a cubic graph has `|X| + 2 ≤ |δX|`. -/
theorem card_add_two_le_card_edgeBoundary_of_isAcyclic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) {X : Finset V} (hXne : X.Nonempty) (hXa : (G.induce (X : Set V)).IsAcyclic) :
    X.card + 2 ≤ (edgeBoundary G X).card := by
  have h := card_edgeBoundary_eq_card_add_two_mul_card_connectedComponent G hC X hXa
  obtain ⟨x, hx⟩ := hXne
  have : Nonempty (X : Set V) := ⟨⟨x, hx⟩⟩
  have hc : 0 < Nat.card (G.induce (X : Set V)).ConnectedComponent := Nat.card_pos
  omega

/-- Lemma A: two disjoint nonempty acyclic shores with boundary at most `k` have union of size at
most `2k - 4`. -/
theorem card_union_le_two_mul_sub_four (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G)
    {k : ℕ} {X Y : Finset V} (hXY : Disjoint X Y) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hXa : (G.induce (X : Set V)).IsAcyclic) (hYa : (G.induce (Y : Set V)).IsAcyclic)
    (hXk : (edgeBoundary G X).card ≤ k) (hYk : (edgeBoundary G Y).card ≤ k) :
    (X ∪ Y).card ≤ 2 * k - 4 := by
  have h1 := card_add_two_le_card_edgeBoundary_of_isAcyclic G hC hXne hXa
  have h2 := card_add_two_le_card_edgeBoundary_of_isAcyclic G hC hYne hYa
  rw [card_union_of_disjoint hXY]
  omega

/-- Lemma B: for `k ≤ 5` and `k < g`, a cyclic part `D` with `|δD| = k` has `|D| > 2k - 4`, when
every cycle of `G` has length at least `g`.

Proof sketch. Let `H = G[D]`. By independence of `δD`, each vertex of `D` has at most one neighbour
outside `D`, so has `H`-degree `2` or `3`. With `b` the number of degree-`3` vertices, the degree
sum and `3|D| = 2 e(H) + k` give `|D| = k + b`, and `2 e(H) = 2|D| + b` makes `b` even. If
`|D| ≤ 2k - 4` then `b ≤ 1`, so `b = 0`: `H` is 2-regular, hence not acyclic, and a cycle of `H`
has length at most `|D| = k < g`. -/
theorem not_card_le_two_mul_sub_four (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G)
    {g k : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) (hk5 : k ≤ 5) (hkg : k < g)
    {D : Finset V} (hD : IsMinimumCyclicCut G D) (hkD : (edgeBoundary G D).card = k) :
    2 * k - 4 < D.card := by
  by_contra hle
  simp only [not_lt] at hle
  have hDne : D.Nonempty := hD.1.1
  have hind := minimum_cyclic_cut_independent G hC D hD
  set H := G.induce (D : Set V) with hHdef
  -- every vertex of `D` has at most one neighbour outside `D`
  have hout : ∀ w : (D : Set V),
      ((G.neighborFinset w.1).filter (fun u => u ∉ D)).card ≤ 1 := by
    intro w
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ha hb
    by_contra hab
    have hmem : ∀ x, x ∉ D → G.Adj w.1 x → s(w.1, x) ∈ edgeBoundary G D := by
      intro x hx hadj
      simp only [edgeBoundary, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      exact ⟨hadj, w.1, Finset.mem_coe.mp w.2, x, hx, rfl⟩
    have hne : s(w.1, a) ≠ s(w.1, b) := fun h => hab (Sym2.congr_right.mp h)
    exact hind _ (hmem a ha.2 ha.1) _ (hmem b hb.2 hb.1) hne w.1
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  -- the degree of `w` in `H` plus the number of its outside neighbours is `3`
  have hdeg : ∀ w : (D : Set V),
      H.degree w + ((G.neighborFinset w.1).filter (fun u => u ∉ D)).card = 3 := by
    intro w
    have hinner : H.degree w = ((G.neighborFinset w.1).filter (fun u => u ∈ D)).card := by
      rw [← H.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ => (x : V)) ?_ ?_ ?_
      · intro x hx
        simp only [SimpleGraph.mem_neighborFinset, hHdef, SimpleGraph.induce_adj] at hx
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hx, x.2⟩
      · intro x _ y _ hxy
        exact Subtype.ext hxy
      · intro b hb
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hb
        refine ⟨⟨b, hb.2⟩, ?_, rfl⟩
        simp only [SimpleGraph.mem_neighborFinset, hHdef, SimpleGraph.induce_adj]
        exact hb.1
    have hsplit := Finset.card_filter_add_card_filter_not (s := G.neighborFinset w.1)
      (fun u => u ∈ D)
    have hcard : (G.neighborFinset w.1).card = 3 := by
      rw [G.card_neighborFinset_eq_degree]
      exact hC w.1
    rw [hinner]
    omega
  have hbound : ∀ w : (D : Set V), H.degree w = 2 ∨ H.degree w = 3 := by
    intro w
    have := hdeg w
    have := hout w
    omega
  -- the number of degree-3 vertices of `H`
  set B := (univ.filter (fun w : (D : Set V) => H.degree w = 3)).card with hBdef
  have hsum : ∑ w : (D : Set V), H.degree w = 2 * D.card + B := by
    have h2 : ∀ w : (D : Set V), H.degree w = 2 + (if H.degree w = 3 then 1 else 0) := by
      intro w
      rcases hbound w with h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun w _ => h2 w), Finset.sum_add_distrib, Finset.sum_boole]
    simp [hBdef, mul_comm]
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hcub := cubic_degree_sum G hC D
  have hint : (internalEdges G D).card = H.edgeFinset.card :=
    internalEdges_card_eq_induce_edgeFinset_card G D
  have h4 : Fintype.card (D : Set V) = D.card := by simp
  -- `|D| = k + B` and `B` even
  have hDpos : 0 < D.card := Finset.card_pos.mpr hDne
  have hBeven : D.card = k + B ∧ B % 2 = 0 := by
    constructor <;> omega
  have hB0 : B = 0 := by omega
  have hdeg2 : ∀ w : (D : Set V), H.degree w = 2 := by
    intro w
    rcases hbound w with h | h
    · exact h
    · exfalso
      have hpos : 0 < B := Finset.card_pos.mpr ⟨w, by simp [h]⟩
      omega
  -- `H` is 2-regular, hence not acyclic
  have hnotac : ¬ H.IsAcyclic := by
    intro hac
    have h1 := IsAcyclic.card_edgeFinset_add_card_connectedComponent H hac
    obtain ⟨x, hx⟩ := hDne
    have : Nonempty (D : Set V) := ⟨⟨x, Finset.mem_coe.mpr hx⟩⟩
    have hc : 0 < Nat.card H.ConnectedComponent := Nat.card_pos
    omega
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hnotac
  obtain ⟨a, c, hc⟩ := hnotac
  have hlenH : c.length ≤ D.card := by
    have h5 := hc.support_nodup.length_le_card
    have h6 : c.support.tail.length = c.length := by simp
    omega
  let f : H →g G := (Embedding.induce (G := G) (D : Set V)).toHom
  have hfinj : Function.Injective f := fun x y hxy => Subtype.ext hxy
  have hcycG : (c.map f).IsCycle := (Walk.isCycle_map_iff_of_injective hfinj).mpr hc
  have hg' : g ≤ (c.map f).length := by
    exact_mod_cast SimpleGraph.le_egirth.mp hg a _ hcycG
  rw [Walk.length_map] at hg'
  omega

end SimpleGraph
