module
public import Cubic.CyclicParts.VertexTransitiveCyclicConn
public import Cubic.CyclicParts.VertexTransitiveCc
public import Cubic.CyclicParts.ForestCount
public import Cubic.CyclicParts.PairwiseCycles

@[expose] public section

/-!
# Non-trivial proper atoms (Nedela–Škoviera, Proposition 5 and Theorem 17)

Paper definitions, for a finite simple cubic graph `G`:
* a cyclic part is a vertex set `P` with `δP` a minimum cycle-separating cut (`IsMinimumCyclicCut`);
* an atom is a cyclic part minimal under inclusion (`IsAtom`, the same notion as in `Basic`);
* a cyclic part is *trivial* if it consists of a single cycle, i.e. the induced subgraph `G[P]` is a
  cycle (`IsTrivialCyclicPart`); otherwise it is *non-trivial*;
* a *proper* atom is an atom with the minimum number of vertices among all atoms (`IsProperAtom`).

Proved here:
* `not_cyclicallyAtLeast_iff_exists_isProperAtom_not_isTrivial`: Proposition 5, both directions
  (`not_cyclicallyAtLeast_of_isProperAtom_of_not_isTrivial` is `⇒`, `exists_isProperAtom_not_isTrivial_of_not_cyclicallyAtLeast`
  is `⇐`);
* `isTrivialCyclicPart_of_isProperAtom_of_isVertexTransitive`: a vertex-transitive connected cubic
  graph has no non-trivial proper atom (Theorem 17, vertex-transitive case);
* `cyclicallyAtLeast_of_isVertexTransitive_via_atoms`: the "in particular" `cc(G) ≥ g` of Theorem 17
  for vertex-transitive graphs, derived from the two results above.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A cyclic part `P` is trivial if it consists of a single cycle: the induced subgraph `G[P]` is a
cycle `c`, i.e. `c` runs through exactly the vertices of `P` and every edge of `G` inside `P` is an
edge of `c`. -/
def IsTrivialCyclicPart (G : SimpleGraph V) (P : Finset V) : Prop :=
  ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ c.support.toFinset = P ∧
    ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → s(u, v) ∈ c.edges

/-- A proper atom: an atom with the minimum number of vertices among all atoms of `G`. -/
def IsProperAtom (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  IsAtom G A ∧ ∀ B, IsAtom G B → A.card ≤ B.card

omit [Fintype V] in
/-- A cyclic shore contains a cycle, which has at least `g` edges. -/
theorem girth_le_card_of_cyclicShore {G : SimpleGraph V} {g : ℕ} (hg : G.egirth = g)
    {X : Finset V} (hX : cyclicShore G X) : g ≤ X.card := by
  obtain ⟨u, d, hd, hdX⟩ := exists_cycle_subset_of_cyclicShore hX
  have h1 : G.egirth ≤ d.length := hd.egirth_le_length
  rw [hg] at h1
  have h2 : d.length ≤ X.card := length_le_card_of_isCycle_of_support_subset d hd hdX
  have h3 : g ≤ d.length := by exact_mod_cast h1
  omega

/-- Paper Proposition 5 (direction `⇒`, as used in Theorem 17): if `G` is a finite simple cubic graph
of girth `g` and `A` is a non-trivial proper atom, then `cc(G) < g`, i.e. some cycle-separating edge
cut has fewer than `g` edges.

Paper proof, formalized: assume `cc(G) ≥ g`. A shortest cycle `c` of length `g` has `S = V(c)` with
`|δS| = g`, so `S` is a minimum cyclic cut. An atom `A'` inside `S` has `|A'| ≤ g`, hence
`|A| ≤ g` by properness. A cycle `d` inside `A` has `g ≤ |d| ≤ |A| ≤ g`, so `V(d) = A`, and a chord
of `d` would close a shorter cycle; so `G[A] = d` and `A` is trivial. -/
theorem not_cyclicallyAtLeast_of_isProperAtom_of_not_isTrivial (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsCubic G) {g : ℕ} (hg : G.egirth = g) {A : Finset V}
    (hA : IsProperAtom G A) (hnt : ¬ IsTrivialCyclicPart G A) :
    ¬ G.CyclicallyAtLeast g := by
  intro h
  have hAcut : IsCyclicCut G A := hA.1.1.1
  have hV : 2 * g ≤ Fintype.card V := by
    have h1 := girth_le_card_of_cyclicShore hg hAcut.2.2.1
    have h2 := girth_le_card_of_cyclicShore hg hAcut.2.2.2
    have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ] at h3
    omega
  obtain ⟨a, c, hsh, hl⟩ := exists_isShortestCycle_of_egirth G hg
  have hg3 : 3 ≤ c.length := hsh.1.three_le_length
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = c.support.toFinset := ⟨_, rfl⟩
  have hSc : S.card = g := by rw [hS, card_support_toFinset_of_isCycle hsh.1, hl]
  have hδ : (edgeBoundary G S).card = g := by
    rw [hS, card_edgeBoundary_isShortestCycle hC hsh, hl]
  have hmemS : ∀ u, u ∈ S ↔ u ∈ c.support := fun u => by rw [hS, List.mem_toFinset]
  have hcycS : cyclicShore G S :=
    not_acyclic_induce_of_cycle c hsh.1 (S : Set V) (fun x hx => (hmemS x).mpr hx)
  have hcardc : (univ \ S).card + S.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  have hcne : (univ \ S).Nonempty := Finset.card_pos.mp (by omega)
  have hcut : IsCyclicCut G S := by
    refine ⟨⟨a, (hmemS a).mpr c.start_mem_support⟩, hcne, hcycS, ?_⟩
    by_contra hH
    have hHa : (G.induce ((univ \ S : Finset V) : Set V)).IsAcyclic := by
      unfold cyclicShore at hH
      exact not_not.mp hH
    have hforest := card_edgeBoundary_eq_card_add_two_mul_card_connectedComponent G hC
      (univ \ S) hHa
    rw [edgeBoundary_compl, hδ] at hforest
    obtain ⟨w, hw⟩ := hcne
    have : Nonempty ((univ \ S : Finset V) : Set V) := ⟨⟨w, Finset.mem_coe.mpr hw⟩⟩
    have hk : 0 < Nat.card (G.induce ((univ \ S : Finset V) : Set V)).ConnectedComponent :=
      Nat.card_pos
    omega
  have hmin : IsMinimumCyclicCut G S :=
    ⟨hcut, fun Y hY => by rw [hδ]; exact h Y hY⟩
  obtain ⟨A', hA'⟩ := exists_minimal_of_wellFoundedLT
    (fun B : Finset V => IsMinimumCyclicCut G B ∧ B ⊆ S) ⟨S, hmin, subset_refl S⟩
  have hatom : IsAtom G A' :=
    ⟨hA'.1.1, fun B hB hBA => le_antisymm hBA (hA'.2 ⟨hB, hBA.trans hA'.1.2⟩ hBA)⟩
  have hA'S : A'.card ≤ g := by
    have := Finset.card_le_card hA'.1.2
    omega
  have hAle : A.card ≤ g := (hA.2 A' hatom).trans hA'S
  obtain ⟨u, d, hd, hdA⟩ := exists_cycle_subset_of_cyclicShore hAcut.2.2.1
  have hdlen_ge : g ≤ d.length := by
    have h1 : G.egirth ≤ d.length := hd.egirth_le_length
    rw [hg] at h1
    exact_mod_cast h1
  have hdlen_le : d.length ≤ A.card := length_le_card_of_isCycle_of_support_subset d hd hdA
  have hdlen : d.length = g := by omega
  have hdsh : IsShortestCycle d := by
    refine ⟨hd, fun {_} e he => ?_⟩
    have h1 : G.egirth ≤ e.length := he.egirth_le_length
    rw [hg] at h1
    have h2 : g ≤ e.length := by exact_mod_cast h1
    omega
  have hsupp : d.support.toFinset = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact hdA x (List.mem_toFinset.mp hx)
    · have := card_support_toFinset_of_isCycle hd
      omega
  refine hnt ⟨u, d, hd, hsupp, fun x hx y hy hxy => ?_⟩
  rw [← hsupp] at hx hy
  exact adj_mem_edges_of_isShortestCycle hdsh (List.mem_toFinset.mp hx)
    (List.mem_toFinset.mp hy) hxy

/-- Paper Theorem 17, vertex-transitive case: a finite simple connected cubic vertex-transitive graph
of girth `g` has no non-trivial proper atom. -/
theorem isTrivialCyclicPart_of_isProperAtom_of_isVertexTransitive (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsCubic G) (hconn : G.Connected)
    (hvt : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) {g : ℕ} (hg : G.egirth = g) {A : Finset V}
    (hA : IsProperAtom G A) : IsTrivialCyclicPart G A := by
  by_contra hnt
  have hnc := not_cyclicallyAtLeast_of_isProperAtom_of_not_isTrivial G hC hg hA hnt
  obtain ⟨X, hX, hXlt⟩ : ∃ X, IsCyclicCut G X ∧ (edgeBoundary G X).card < g := by
    unfold CyclicallyAtLeast at hnc
    push Not at hnc
    exact hnc
  have hkg : (edgeBoundary G A).card < g := lt_of_le_of_lt (hA.1.1.2 X hX) hXlt
  exact false_of_isAtom_vertexTransitive G hC hconn hvt (le_of_eq (by rw [hg])) hkg hA.1 rfl

omit [Fintype V] in
/-- A trivial cyclic part has at least `g` vertices: it is the vertex set of a cycle of `G`. -/
theorem girth_le_card_of_isTrivialCyclicPart {G : SimpleGraph V} {g : ℕ} (hg : G.egirth = g)
    {P : Finset V} (hP : IsTrivialCyclicPart G P) : g ≤ P.card := by
  obtain ⟨a, c, hc, hsupp, -⟩ := hP
  have h1 : G.egirth ≤ c.length := hc.egirth_le_length
  rw [hg] at h1
  have h2 : g ≤ c.length := by exact_mod_cast h1
  have h3 := card_support_toFinset_of_isCycle hc
  rw [hsupp] at h3
  omega

/-- In a finite simple cubic graph a trivial cyclic part `P` satisfies `|δP| = |P|`: each vertex of
the cycle has exactly two neighbours in `P` (its cycle neighbours, since `G[P]` is that cycle), hence
exactly one neighbour outside `P`. -/
theorem card_edgeBoundary_of_isTrivialCyclicPart (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) {P : Finset V} (hP : IsTrivialCyclicPart G P) :
    (edgeBoundary G P).card = P.card := by
  obtain ⟨a, c, hc, hsupp, hint⟩ := hP
  refine card_edgeBoundary_eq_card_of_unique_outside G P ?_
  intro y hy
  have hyS : y ∈ c.support := List.mem_toFinset.mp (by rw [hsupp]; exact hy)
  have hmemN : ∀ w, w ∈ c.toSubgraph.neighborSet y ↔ s(y, w) ∈ c.edges := by
    intro w
    rw [Subgraph.mem_neighborSet, ← Walk.mem_edges_toSubgraph]
    exact Iff.rfl
  have hset : (((G.neighborFinset y).filter (fun w => w ∈ P)) : Set V) =
      c.toSubgraph.neighborSet y := by
    ext w
    rw [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset, hmemN]
    constructor
    · rintro ⟨hadj, hwP⟩
      exact hint y hy w hwP hadj
    · intro h
      have hwS : w ∈ c.support := c.snd_mem_support_of_mem_edges h
      have hwP : w ∈ P := by
        have hw' : w ∈ c.support.toFinset := List.mem_toFinset.mpr hwS
        rwa [hsupp] at hw'
      exact ⟨c.adj_of_mem_edges h, hwP⟩
  have hcard2 : ((G.neighborFinset y).filter (fun w => w ∈ P)).card = 2 := by
    rw [← Set.ncard_coe_finset, hset]
    exact hc.ncard_neighborSet_toSubgraph_eq_two hyS
  have hdeg : (G.neighborFinset y).card = 3 := by
    rw [card_neighborFinset_eq_degree]
    exact hC y
  have hsplit := Finset.card_filter_add_card_filter_not (s := G.neighborFinset y) (fun w => w ∈ P)
  rw [hcard2, hdeg] at hsplit
  have hone : ((G.neighborFinset y).filter (fun w => w ∉ P)).card = 1 := by omega
  exact exists_unique_outside_of_card G P y hone

/-- Paper Proposition 5, direction `⇐`: if `cc(G) < g` then `G` has a non-trivial proper atom.

Paper proof, formalized: a cycle-separating cut `X` with `|δX| < g` gives an atom `A0`, and a
proper atom `A` is an atom of minimum size. If `A` were trivial, then `|δA| = |A| ≥ g` by
`card_edgeBoundary_of_isTrivialCyclicPart` and `girth_le_card_of_isTrivialCyclicPart`, while
`|δA| ≤ |δX| < g` because `A` is a minimum cut. -/
theorem exists_isProperAtom_not_isTrivial_of_not_cyclicallyAtLeast (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsCubic G) {g : ℕ} (hg : G.egirth = g)
    (hnc : ¬ G.CyclicallyAtLeast g) : ∃ A, IsProperAtom G A ∧ ¬ IsTrivialCyclicPart G A := by
  classical
  obtain ⟨X, hX, hXlt⟩ : ∃ X, IsCyclicCut G X ∧ (edgeBoundary G X).card < g := by
    unfold CyclicallyAtLeast at hnc
    push Not at hnc
    exact hnc
  obtain ⟨A0, hA0⟩ := exists_isAtom G ⟨X, hX⟩
  obtain ⟨A, hAmem, hAmin⟩ := Finset.exists_min_image (Finset.univ.filter (IsAtom G)) Finset.card
    ⟨A0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA0⟩⟩
  have hA : IsAtom G A := (Finset.mem_filter.mp hAmem).2
  refine ⟨A, ⟨hA, fun B hB => hAmin B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)⟩, ?_⟩
  intro htriv
  have h1 : (edgeBoundary G A).card ≤ (edgeBoundary G X).card := hA.1.2 X hX
  have h2 := card_edgeBoundary_of_isTrivialCyclicPart G hC htriv
  have h3 := girth_le_card_of_isTrivialCyclicPart hg htriv
  omega

/-- Paper Proposition 5 (both directions): for a finite simple cubic graph `G` of girth `g`,
`cc(G) < g` if and only if `G` has a non-trivial proper atom. -/
theorem not_cyclicallyAtLeast_iff_exists_isProperAtom_not_isTrivial (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsCubic G) {g : ℕ} (hg : G.egirth = g) :
    ¬ G.CyclicallyAtLeast g ↔ ∃ A, IsProperAtom G A ∧ ¬ IsTrivialCyclicPart G A :=
  ⟨exists_isProperAtom_not_isTrivial_of_not_cyclicallyAtLeast G hC hg,
    fun ⟨_, hA, hnt⟩ => not_cyclicallyAtLeast_of_isProperAtom_of_not_isTrivial G hC hg hA hnt⟩

/-- Contrapositive of Proposition 5 (`⇐`): if every proper atom of a finite simple cubic graph of
girth `g` is trivial, then `cc(G) ≥ g`. -/
theorem cyclicallyAtLeast_of_forall_isProperAtom_isTrivial (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsCubic G) {g : ℕ} (hg : G.egirth = g)
    (htriv : ∀ A, IsProperAtom G A → IsTrivialCyclicPart G A) : G.CyclicallyAtLeast g := by
  by_contra hnc
  obtain ⟨A, hA, hnt⟩ := exists_isProperAtom_not_isTrivial_of_not_cyclicallyAtLeast G hC hg hnc
  exact hnt (htriv A hA)

/-- Paper Theorem 17, "in particular" part for vertex-transitive graphs, via the atom route: a finite
simple connected cubic vertex-transitive graph of girth `g` satisfies `cc(G) ≥ g`. The atom form
`isTrivialCyclicPart_of_isProperAtom_of_isVertexTransitive` and Proposition 5 (`⇐`) give this.
The first conjunct of `cyclicallyAtLeast_girth_and_cycleRank_of_isVertexTransitive` is this same
statement, proved there directly. In the exceptional graphs K4 and K3,3 no cycle-separating cut
exists and `CyclicallyAtLeast` holds vacuously, so no separate case is needed. -/
theorem cyclicallyAtLeast_of_isVertexTransitive_via_atoms (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsCubic G) (hconn : G.Connected)
    (hvt : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) {g : ℕ} (hg : G.egirth = g) :
    G.CyclicallyAtLeast g := by
  by_contra hnc
  obtain ⟨A, hA, hnt⟩ :=
    (not_cyclicallyAtLeast_iff_exists_isProperAtom_not_isTrivial G hC hg).mp hnc
  exact hnt (isTrivialCyclicPart_of_isProperAtom_of_isVertexTransitive G hC hconn hvt hg hA)

end SimpleGraph
