module

public import Cubic.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.Tauto

@[expose] public section

/-! Cubic graphs with cyclic edge-connectivity at least three or four are connected
and have no bridge. The four-version statements follow from the three-version ones by monotonicity. -/

namespace SimpleGraph

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite nonempty graph with minimum degree at least two is not acyclic. -/
lemma not_isAcyclic_of_two_le_degree
    {W : Type*} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hdeg : ∀ w, 2 ≤ G.degree w) : ¬ G.IsAcyclic := by
  classical
  intro hacyc
  let w0 : W := Classical.choice (inferInstance : Nonempty W)
  let c : G.ConnectedComponent := G.connectedComponentMk w0
  let K : SimpleGraph c.supp := G.induce c.supp
  have hKacyc : K.IsAcyclic := by
    intro w p hp
    have hpmap :
        (p.map (SimpleGraph.Embedding.induce (G := G) c.supp).toHom).IsCycle :=
      hp.map (SimpleGraph.Embedding.induce (G := G) c.supp).injective
    exact hacyc _ hpmap
  let _ : Fintype c.supp := Subtype.fintype (Membership.mem c.supp)
  have hKtree : K.IsTree := ⟨by simpa [SimpleGraph.ConnectedComponent.toSimpleGraph]
    using c.connected_toSimpleGraph, hKacyc⟩
  have hKdeg : ∀ w : c.supp, 2 ≤ K.degree w := by
    intro w
    have hsubset : G.neighborSet w.1 ⊆ c.supp := by
      intro z hz
      exact (c.mem_supp_congr_adj hz).mp w.2
    have hdeq : K.degree w = G.degree w := by
      change (G.induce c.supp).degree w = G.degree w
      simpa only using (SimpleGraph.degree_induce_of_neighborSet_subset hsubset)
    exact hdeq.symm ▸ hdeg w.1
  have hle : ∑ w : c.supp, 2 ≤ ∑ w : c.supp, K.degree w :=
    Finset.sum_le_sum fun w _ => hKdeg w
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges K
  have htreeCard := hKtree.card_edgeFinset
  have hle' : 2 * Fintype.card c.supp ≤ 2 * K.edgeFinset.card := by
    calc
      2 * Fintype.card c.supp = ∑ _w : c.supp, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ w : c.supp, K.degree w := hle
      _ = 2 * K.edgeFinset.card := hsum
  omega

omit [DecidableEq V] in
/-- An edge of the finite edge set gives an adjacency. -/
lemma edgeFinset_mem_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (h : s(a, b) ∈ G.edgeFinset) : G.Adj a b :=
  (SimpleGraph.mem_edgeSet G).mp (SimpleGraph.mem_edgeFinset.mp h)

omit [DecidableEq V] in
/-- An adjacency gives its edge in the finite edge set. -/
lemma adj_mem_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (h : G.Adj a b) : s(a, b) ∈ G.edgeFinset :=
  SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr h)

/-- A cubic graph with cyclic edge-connectivity at least three is connected. -/
lemma connected_of_cubic_of_cyclicallyAtLeast_three
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hC : IsCubic G) (hCC3 : CyclicallyAtLeast G 3) : G.Connected := by
  classical
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, inferInstance⟩
  by_contra hnot
  have hpre : ¬ G.Preconnected := by
    intro hp
    exact hnot hp
  simp only [SimpleGraph.Preconnected, not_forall] at hpre
  obtain ⟨u, v, huv⟩ := hpre
  let c : G.ConnectedComponent := G.connectedComponentMk u
  let _ : Fintype c.supp := Subtype.fintype (Membership.mem c.supp)
  let X : Finset W := c.supp.toFinset
  have huX : u ∈ X := by simp [X, c]
  have hvX : v ∉ X := by
    simp only [X, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff, c]
    intro heq
    exact huv (SimpleGraph.ConnectedComponent.exact heq.symm)
  have hneighbor (w : W) (hw : w ∈ X) : G.neighborSet w ⊆ (X : Set W) := by
    intro z hz
    have hwc : w ∈ c.supp := by simpa [X] using hw
    have hzc : z ∈ c.supp := (c.mem_supp_congr_adj hz).mp hwc
    simpa [X] using hzc
  have componentCyclic (d : G.ConnectedComponent) :
      ¬(G.induce d.supp).IsAcyclic := by
    let _ : Fintype d.supp := Subtype.fintype (Membership.mem d.supp)
    let _ : Nonempty d.supp := ⟨⟨d.out, d.out_eq⟩⟩
    apply not_isAcyclic_of_two_le_degree (G.induce d.supp)
    intro w
    have hsubset : G.neighborSet w.1 ⊆ d.supp := by
      intro z hz
      exact (d.mem_supp_congr_adj hz).mp w.2
    have hdeq : (G.induce d.supp).degree w = G.degree w :=
      by simpa only using (SimpleGraph.degree_induce_of_neighborSet_subset hsubset)
    rw [hdeq, hC w.1]
    omega
  have hcycX : cyclicShore G X := by
    unfold cyclicShore
    have hset : ((X : Finset W) : Set W) = c.supp := by ext z; simp [X]
    rw [hset]
    exact componentCyclic c
  have hcycCompl : cyclicShore G (Finset.univ \ X) := by
    let d : G.ConnectedComponent := G.connectedComponentMk v
    have hdc : d ≠ c := by
      intro h
      apply huv
      exact SimpleGraph.ConnectedComponent.exact h.symm
    have hdsub : d.supp ⊆ ((Finset.univ \ X : Finset W) : Set W) := by
      intro z hzd
      simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff,
        Set.mem_univ, true_and]
      intro hzX
      have hzc : z ∈ c.supp := by simpa [X] using hzX
      exact hdc (SimpleGraph.ConnectedComponent.eq_of_common_vertex hzd hzc)
    intro hcomp
    apply componentCyclic d
    intro w p hp
    let f := G.induceHomOfLE hdsub
    have hpmap : (p.map f.toHom).IsCycle := hp.map f.injective
    exact hcomp _ hpmap
  have hboundary : edgeBoundary G X = ∅ := by
    ext edge
    simp only [edgeBoundary, Finset.mem_filter]
    constructor
    · intro hedge
      obtain ⟨hedgeG, x, hx, y, hy, hxy⟩ := hedge
      have hadj : G.Adj x y := by
        rw [hxy] at hedgeG
        exact edgeFinset_mem_adj G hedgeG
      exact (hy (hneighbor x hx hadj)).elim
    · intro hedge
      cases hedge
  have hcut : IsCyclicCut G X :=
    ⟨⟨u, huX⟩, ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvX⟩⟩,
      hcycX, hcycCompl⟩
  have := hCC3 X hcut
  rw [hboundary, Finset.card_empty] at this
  omega

/-- A cubic graph with cyclic edge-connectivity at least four is connected. -/
theorem connected_of_cubic_of_cyclicallyAtLeast_four
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hC : IsCubic G) (hCC4 : CyclicallyAtLeast G 4) : G.Connected := by
  apply connected_of_cubic_of_cyclicallyAtLeast_three G hC
  intro X hX
  exact (hCC4 X hX).trans' (by omega)

/-- Deleting one edge removes it from the incident edge set of each vertex. -/
lemma incident_deleteEdges_singleton {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (edge : Sym2 W) (w : W) :
    incident (G.deleteEdges ({edge} : Set (Sym2 W))) w =
      (incident G w).erase edge := by
  ext f
  simp only [incident, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
    Finset.mem_erase]
  tauto

/-- Deleting one edge from a cubic graph leaves every vertex of degree at least two. -/
lemma deleteEdges_singleton_degree_ge_two_of_cubic
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hC : IsCubic G)
    (edge : Sym2 W) (w : W) :
    2 ≤ (G.deleteEdges ({edge} : Set (Sym2 W))).degree w := by
  rw [← incident_card_eq_degree]
  rw [incident_deleteEdges_singleton G edge w]
  by_cases he : edge ∈ incident G w
  · rw [Finset.card_erase_of_mem he, incident_card_eq_degree G w, hC w]
  · rw [erase_eq_of_notMem he, incident_card_eq_degree G w, hC w]
    omega

/-- A cubic graph with cyclic edge-connectivity at least three has no bridge. -/
theorem hasNoBridge_of_cubic_of_cyclicallyAtLeast_three
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hC : IsCubic G) (hCC3 : CyclicallyAtLeast G 3) : HasNoBridge G := by
  classical
  intro edge hedge hbridge
  induction edge using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.isBridge_iff] at hbridge
    let D : SimpleGraph W := G.deleteEdges ({s(u, v)} : Set (Sym2 W))
    have huv : ¬D.Reachable u v := hbridge
    let c : D.ConnectedComponent := D.connectedComponentMk u
    let _ : Fintype c.supp := Subtype.fintype (Membership.mem c.supp)
    let X : Finset W := c.supp.toFinset
    have huX : u ∈ X := by simp [X, c]
    have hvX : v ∉ X := by
      simp only [X, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff, c]
      intro heq
      exact huv (SimpleGraph.ConnectedComponent.exact heq.symm)
    have componentCyclic (d : D.ConnectedComponent) :
        ¬(D.induce d.supp).IsAcyclic := by
      let _ : Fintype d.supp := Subtype.fintype (Membership.mem d.supp)
      let _ : Nonempty d.supp := ⟨⟨d.out, d.out_eq⟩⟩
      apply not_isAcyclic_of_two_le_degree (D.induce d.supp)
      intro w
      have hsubset : D.neighborSet w.1 ⊆ d.supp := by
        intro z hz
        exact (d.mem_supp_congr_adj hz).mp w.2
      have hdeq : (D.induce d.supp).degree w = D.degree w :=
        by simpa only using (SimpleGraph.degree_induce_of_neighborSet_subset hsubset)
      rw [hdeq]
      exact deleteEdges_singleton_degree_ge_two_of_cubic G hC s(u, v) w.1
    have hcycX : cyclicShore G X := by
      unfold cyclicShore
      have hset : ((X : Finset W) : Set W) = c.supp := by ext z; simp [X]
      rw [hset]
      intro hacyc
      apply componentCyclic c
      intro w p hp
      have hle : D.induce c.supp ≤ G.induce c.supp := by
        intro x y hxy
        exact SimpleGraph.deleteEdges_le ({s(u, v)} : Set (Sym2 W)) hxy
      exact hacyc _ (hp.mapLe hle)
    have hcycCompl : cyclicShore G (Finset.univ \ X) := by
      let d : D.ConnectedComponent := D.connectedComponentMk v
      have hdc : d ≠ c := by
        intro h
        apply huv
        exact SimpleGraph.ConnectedComponent.exact h.symm
      have hdsub : d.supp ⊆ ((Finset.univ \ X : Finset W) : Set W) := by
        intro z hzd
        simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff,
          Set.mem_univ, true_and]
        intro hzX
        have hzc : z ∈ c.supp := by simpa [X] using hzX
        exact hdc (SimpleGraph.ConnectedComponent.eq_of_common_vertex hzd hzc)
      intro hacyc
      apply componentCyclic d
      intro w p hp
      have hle : D.induce d.supp ≤ G.induce d.supp := by
        intro x y hxy
        exact SimpleGraph.deleteEdges_le ({s(u, v)} : Set (Sym2 W)) hxy
      let f : D.induce d.supp →g G.induce ((Finset.univ \ X : Finset W) : Set W) :=
        (G.induceHomOfLE hdsub).toHom.comp (.ofLE hle)
      have hfinj : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z : ((Finset.univ \ X : Finset W) : Set W) => z.1) hxy
      exact hacyc _ (hp.map hfinj)
    have hboundary : edgeBoundary G X = {s(u, v)} := by
      ext f
      constructor
      · intro hf
        obtain ⟨hfG, x, hx, y, hy, hfxy⟩ := Finset.mem_filter.mp hf
        by_cases hfeq : f = s(u, v)
        · simp [hfeq]
        · exfalso
          have hadjG : G.Adj x y := by
            rw [hfxy] at hfG
            exact edgeFinset_mem_adj G hfG
          have hxyne : s(x, y) ≠ s(u, v) := by
            intro h
            exact hfeq (hfxy.trans h)
          have hadjD : D.Adj x y := by
            simp only [D, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            exact ⟨hadjG, hxyne⟩
          have hxc : x ∈ c.supp := by simpa [X] using hx
          have hyc : y ∈ c.supp := (c.mem_supp_congr_adj hadjD).mp hxc
          exact hy (by simpa [X] using hyc)
      · intro hf
        have hfeq : f = s(u, v) := by simpa using hf
        subst f
        apply Finset.mem_filter.mpr
        exact ⟨hedge, ⟨u, huX, v, hvX, rfl⟩⟩
    have hcut : IsCyclicCut G X :=
      ⟨⟨u, huX⟩, ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvX⟩⟩,
        hcycX, hcycCompl⟩
    have hthree := hCC3 X hcut
    rw [hboundary, Finset.card_singleton] at hthree
    omega

/-- A cubic graph with cyclic edge-connectivity at least four has no bridge. -/
theorem hasNoBridge_of_cubic_of_cyclicallyAtLeast_four
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hC : IsCubic G) (hCC4 : CyclicallyAtLeast G 4) : HasNoBridge G := by
  apply hasNoBridge_of_cubic_of_cyclicallyAtLeast_three G hC
  intro X hX
  exact (hCC4 X hX).trans' (by omega)


end SimpleGraph
