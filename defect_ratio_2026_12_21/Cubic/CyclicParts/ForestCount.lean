module
public import Cubic.SmallCuts

meta import Mathlib.Tactic.Set

@[expose] public section

/-!
# Forest counts in cubic simple graphs

For a finite forest `F` on a finite vertex type with `c` connected components:

* `SimpleGraph.IsAcyclic.card_edgeFinset_add_card_connectedComponent`: `|E(F)| + c = |V(F)|`.

For a finite simple cubic graph `G` and a finite vertex set `S` whose induced graph `G[S]` is a
forest with `c` components:

* `SimpleGraph.card_edgeBoundary_eq_card_add_two_mul_card_connectedComponent`: `|δS| = |S| + 2c`,
  i.e. `|S| = |δS| - 2c`;
* `SimpleGraph.card_degree_one_eq_card_degree_three_add_two_mul`: if `G[S]` has no isolated vertex,
  then `v₁ = v₃ + 2c`, where `vᵢ` counts the vertices of degree `i` in `G[S]`.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite forest on a finite vertex type has `|E| + c = |V|` edges, vertices and components. -/
theorem IsAcyclic.card_edgeFinset_add_card_connectedComponent {W : Type*} [Fintype W]
    [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.IsAcyclic) :
    H.edgeFinset.card + Nat.card H.ConnectedComponent = Fintype.card W := by
  classical
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  -- the vertex set of a component
  let X : H.ConnectedComponent → Finset W := fun C => C.supp.toFinset
  have hXmem : ∀ C w, w ∈ X C ↔ H.connectedComponentMk w = C := by
    intro C w
    simp [X, ConnectedComponent.mem_supp_iff]
  -- vertices split by components
  have hV : Fintype.card W = ∑ C : H.ConnectedComponent, (X C).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk)
      (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun C _ => ?_
    congr 1
    ext v
    simp [hXmem]
  -- edges split by components
  let E : H.ConnectedComponent → Finset (Sym2 W) :=
    fun C => H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ C.supp)
  have hEsum : H.edgeFinset.card = ∑ C : H.ConnectedComponent, (E C).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [mem_biUnion, mem_univ, true_and, E, mem_filter]
      constructor
      · intro he
        obtain ⟨a, b, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
        have hab : H.Adj a b := by simpa using he
        refine ⟨H.connectedComponentMk a, he, fun u hu => ?_⟩
        rw [ConnectedComponent.mem_supp_iff]
        rcases Sym2.mem_iff.1 hu with rfl | rfl
        · rfl
        · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm
      · rintro ⟨C, he, -⟩
        exact he
    · intro C _ D _ hCD
      show Disjoint (E C) (E D)
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨a, b, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
      have ha1 := (mem_filter.1 he1).2 a (Sym2.mem_mk_left _ _)
      have ha2 := (mem_filter.1 he2).2 a (Sym2.mem_mk_left _ _)
      rw [ConnectedComponent.mem_supp_iff] at ha1 ha2
      exact hCD (ha1.symm.trans ha2)
  -- each component is a tree
  have hTree : ∀ C : H.ConnectedComponent, (E C).card + 1 = (X C).card := by
    intro C
    have ht := hH.isTree_connectedComponent C
    have hEC : (E C).card = C.toSimpleGraph.edgeFinset.card := by
      have hinj : Function.Injective (Sym2.map (Subtype.val : C → W)) :=
        Sym2.map.injective Subtype.val_injective
      rw [← Finset.card_image_of_injective _ hinj]
      congr 1
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [E, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Finset.mem_image, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        constructor
        · rintro ⟨hadj, hx, hy⟩
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hadj, rfl⟩
        · rintro ⟨eH, heH, heq⟩
          induction eH using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨heH, a.2, b.2⟩
            · exact ⟨heH.symm, b.2, a.2⟩
    have hcardC : Fintype.card C = (X C).card := by
      show Fintype.card C = (C.supp.toFinset).card
      rw [Set.toFinset_card]
      rfl
    have hcount := ht.card_edgeFinset
    rw [hEC, ← hcardC]
    exact hcount
  have hone : Fintype.card H.ConnectedComponent = ∑ _C : H.ConnectedComponent, 1 := by
    simp
  rw [hV, hEsum, hone, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun C _ => hTree C

/-- Cubic shore count for an acyclic vertex set: `|δS| = |S| + 2c`, where `c` is the number of
components of `G[S]`. -/
theorem card_edgeBoundary_eq_card_add_two_mul_card_connectedComponent
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (S : Finset V)
    (hS : (G.induce (S : Set V)).IsAcyclic) :
    (edgeBoundary G S).card =
      S.card + 2 * Nat.card (G.induce (S : Set V)).ConnectedComponent := by
  have h1 := cubic_degree_sum G hC S
  have h2 : (internalEdges G S).card = (G.induce (S : Set V)).edgeFinset.card :=
    internalEdges_card_eq_induce_edgeFinset_card G S
  have h3 := IsAcyclic.card_edgeFinset_add_card_connectedComponent (G.induce (S : Set V)) hS
  have h4 : Fintype.card (S : Set V) = S.card := by simp
  omega

/-- Degree count of an acyclic vertex set without isolated vertices in a cubic graph:
`v₁ = v₃ + 2c`, where `vᵢ` is the number of vertices of degree `i` in `G[S]` and `c` the number of
its components. -/
theorem card_degree_one_eq_card_degree_three_add_two_mul
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (S : Finset V)
    (hS : (G.induce (S : Set V)).IsAcyclic)
    (hiso : ∀ w : (S : Set V), (G.induce (S : Set V)).degree w ≠ 0) :
    (univ.filter (fun w : (S : Set V) => (G.induce (S : Set V)).degree w = 1)).card =
      (univ.filter (fun w : (S : Set V) => (G.induce (S : Set V)).degree w = 3)).card +
        2 * Nat.card (G.induce (S : Set V)).ConnectedComponent := by
  set H := G.induce (S : Set V) with hHdef
  have hle : ∀ w : (S : Set V), H.degree w ≤ 3 := by
    intro w
    rw [← H.card_neighborFinset_eq_degree, ← hC w.1, ← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_injOn (fun x : (S : Set V) => (x : V))
    · intro x hx
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      exact Subtype.ext hxy
  have hpt : ∀ w : (S : Set V), ((H.degree w : ℕ) : ℤ) - 2 =
      (if H.degree w = 3 then 1 else 0) - (if H.degree w = 1 then 1 else 0) := by
    intro w
    have h1 : H.degree w ≠ 0 := hiso w
    have h2 := hle w
    split_ifs <;> omega
  have hA : ∑ w : (S : Set V), (((H.degree w : ℕ) : ℤ) - 2) =
      2 * (H.edgeFinset.card : ℤ) - 2 * (Fintype.card (S : Set V) : ℤ) := by
    have hdeg := H.sum_degrees_eq_twice_card_edges
    have hdeg' : ∑ w : (S : Set V), ((H.degree w : ℕ) : ℤ) = 2 * (H.edgeFinset.card : ℤ) := by
      rw [← Nat.cast_sum, hdeg, Nat.cast_mul]
      simp
    have hconst : ∑ _w : (S : Set V), (2 : ℤ) = 2 * (Fintype.card (S : Set V) : ℤ) := by
      simp [mul_comm]
    rw [Finset.sum_sub_distrib, hdeg', hconst]
  have hB : ∑ w : (S : Set V), ((if H.degree w = 3 then 1 else 0 : ℤ) -
      (if H.degree w = 1 then 1 else 0 : ℤ)) =
      ((univ.filter (fun w : (S : Set V) => H.degree w = 3)).card : ℤ) -
        ((univ.filter (fun w : (S : Set V) => H.degree w = 1)).card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hsum := Finset.sum_congr rfl (fun w (_ : w ∈ (univ : Finset (S : Set V))) => hpt w)
  rw [hB, hA] at hsum
  have h3 := IsAcyclic.card_edgeFinset_add_card_connectedComponent H hS
  have h4 : Fintype.card (S : Set V) = S.card := by simp
  show (univ.filter (fun w : (S : Set V) => H.degree w = 1)).card =
      (univ.filter (fun w : (S : Set V) => H.degree w = 3)).card +
        2 * Nat.card H.ConnectedComponent
  omega

end SimpleGraph
