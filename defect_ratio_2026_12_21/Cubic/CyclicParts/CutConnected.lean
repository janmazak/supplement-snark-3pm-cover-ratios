module
public import Cubic.CyclicParts.CutDegrees
public import Cubic.CyclicParts.ThreadCycles
public import Cubic.Connectivity

@[expose] public section

/-!
# Connectedness of a small induced subgraph with independent boundary

Let `G` be a finite simple cubic graph and `P` a nonempty vertex set with independent edge
boundary and `|P| ≤ 2 * k - 4` for some `k` below every cycle length of `G`. Then the induced
subgraph `G[P]` is connected.

Every vertex of `P` has at least two neighbours in `P` (by `cut_innerDeg_ge_two`), so every
connected component of `G[P]` has minimum degree at least two and hence contains a cycle
(`not_isAcyclic_of_two_le_degree`). Two distinct components would give two vertex-disjoint
cycles of `G` supported in `P`, each of length at least `g`, contradicting
`exists_common_vertex_of_cycles` since `|P| < 2 * g`. The boundary size `k` itself is not
needed, only the numerical bound on `|P|`.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A nonempty set with independent boundary and `|P| ≤ 2 * k - 4` for `k` below the girth
induces a connected subgraph: every component has minimum degree two, hence a cycle, and two
components would give two disjoint cycles of total length at least `2 * g`. -/
theorem induce_connected_of_small_cyclic_part {g k : ℕ} (hC : IsCubic G)
    (hg : (g : ℕ∞) ≤ G.egirth) (hkg : k < g)
    {P : Finset V} (hP : P.card ≤ 2 * k - 4)
    (hindependent : IndependentEdges (edgeBoundary G P))
    (hnonempty : P.Nonempty) :
    (G.induce (P : Set V)).Connected := by
  classical
  have hdeg : ∀ w : ↥(P : Set V), 2 ≤ (G.induce (P : Set V)).degree w := by
    intro w
    have hinner : (G.induce (P : Set V)).degree w =
        ((G.neighborFinset w.1).filter (fun u => u ∈ P)).card := by
      rw [← (G.induce (P : Set V)).card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ => (x : V)) ?_ ?_ ?_
      · intro x hx
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hx
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hx, x.2⟩
      · intro x _ y _ hxy
        exact Subtype.ext hxy
      · intro b hb
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hb
        refine ⟨⟨b, hb.2⟩, ?_, rfl⟩
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
        exact hb.1
    rw [hinner, filter_neighborFinset_eq_innerNbrs G P w.1]
    exact cut_innerDeg_ge_two G hC hindependent (Finset.mem_coe.mp w.2)
  have compCycle : ∀ (d : (G.induce (P : Set V)).ConnectedComponent) (x : ↥(P : Set V)),
      x ∈ d.supp →
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
        (∀ y ∈ c.support, ∃ hy : y ∈ (P : Set V),
          (⟨y, hy⟩ : ↥(P : Set V)) ∈ d.supp) := by
    intro d x hxd
    have : Fintype ↥d.supp := Subtype.fintype (Membership.mem d.supp)
    have : Nonempty ↥d.supp := ⟨⟨x, hxd⟩⟩
    have hKdeg : ∀ w : ↥d.supp,
        2 ≤ ((G.induce (P : Set V)).induce d.supp).degree w := by
      intro w
      have hsubset : (G.induce (P : Set V)).neighborSet w.val ⊆ d.supp := by
        intro z hz
        exact (d.mem_supp_congr_adj hz).mp w.2
      have hdeq : ((G.induce (P : Set V)).induce d.supp).degree w =
          (G.induce (P : Set V)).degree w.val := by
        convert SimpleGraph.degree_induce_of_neighborSet_subset hsubset
      rw [hdeq]
      exact hdeg w.val
    have hnac : ¬ ((G.induce (P : Set V)).induce d.supp).IsAcyclic :=
      not_isAcyclic_of_two_le_degree _ hKdeg
    have hexC : ∃ (t : ↥d.supp)
        (q : ((G.induce (P : Set V)).induce d.supp).Walk t t), q.IsCycle := by
      by_contra hall
      push Not at hall
      exact hnac hall
    obtain ⟨_, q, hq⟩ := hexC
    let E₁ := SimpleGraph.Embedding.induce (G := G.induce (P : Set V)) d.supp
    let E₂ := SimpleGraph.Embedding.induce (G := G) (P : Set V)
    have hinj : Function.Injective ⇑(E₂.toHom.comp E₁.toHom) :=
      E₂.injective.comp E₁.injective
    have hqG : (q.map (E₂.toHom.comp E₁.toHom)).IsCycle :=
      Walk.IsCycle.map hinj hq
    refine ⟨_, _, hqG, ?_⟩
    intro y hy
    rw [Walk.support_map] at hy
    obtain ⟨z, -, hzy⟩ := List.mem_map.mp hy
    subst y
    exact ⟨(z.val).2, z.2⟩
  by_contra hcon
  obtain ⟨v₀, hv₀⟩ := hnonempty
  have hne : Nonempty ↥(P : Set V) := ⟨⟨v₀, Finset.mem_coe.mpr hv₀⟩⟩
  have hex : ∃ a b : ↥(P : Set V), ¬ (G.induce (P : Set V)).Reachable a b := by
    by_contra hall
    push Not at hall
    exact hcon ((SimpleGraph.connected_iff _).2 ⟨hall, hne⟩)
  obtain ⟨a, b, hab⟩ := hex
  obtain ⟨_, c₁, hcyc₁, hsupp₁⟩ := compCycle
    ((G.induce (P : Set V)).connectedComponentMk a) a
    ((ConnectedComponent.mem_supp_iff _ a).mpr rfl)
  obtain ⟨_, c₂, hcyc₂, hsupp₂⟩ := compCycle
    ((G.induce (P : Set V)).connectedComponentMk b) b
    ((ConnectedComponent.mem_supp_iff _ b).mpr rfl)
  have hdisj : ∀ x ∈ c₁.support, x ∈ c₂.support → False := by
    intro x hx₁ hx₂
    obtain ⟨_, hxd⟩ := hsupp₁ x hx₁
    obtain ⟨_, hxd'⟩ := hsupp₂ x hx₂
    have hcc : (G.induce (P : Set V)).connectedComponentMk a =
        (G.induce (P : Set V)).connectedComponentMk b :=
      ConnectedComponent.eq_of_common_vertex hxd hxd'
    exact hab (ConnectedComponent.exact hcc)
  have hPlt : P.card < 2 * g := by omega
  obtain ⟨x, hx₁, hx₂⟩ := exists_common_vertex_of_cycles hg hcyc₁ hcyc₂
    (fun x hx => Finset.mem_coe.mp (hsupp₁ x hx).1)
    (fun x hx => Finset.mem_coe.mp (hsupp₂ x hx).1) hPlt
  exact hdisj x hx₁ hx₂

end SimpleGraph
