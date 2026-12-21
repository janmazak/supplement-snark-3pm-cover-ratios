module
public import Cubic.CyclicParts.CutDegrees
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth

@[expose] public section

/-!
# Branch vertices of a small minimum-cut shore

Task A6.3 of the Nedela-Skoviera thread-lifting assembly. Let `G` be a finite simple cubic
graph and `P` a vertex set whose edge boundary is independent (pairwise disjoint edges).
Write `k` for the size of the boundary. Assume the A6.2 interface, namely that the induced
subgraph `G[P]` is connected, together with a girth bound `k < g` where `g` is at most the
extended girth of `G`, and that `P` is nonempty.

This module proves that the branch set is nonempty and that every vertex of `P` is joined
to a branch vertex by a walk of `G` whose support lies in `P`. The latter is exactly the
`hconn` hypothesis of `sum_thrInner_eq` in `Cubic.CyclicParts.ThreadInnerCount`.

The bound `P.card <= 2 * k - 4` from the assembly is intentionally not assumed: it is not
needed for either conclusion. No extra hypothesis (in particular no `0 < k`) is needed.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A6.3, first part: the branch set of a connected shore with independent boundary is
nonempty, under the girth bound `k < g`.

If the branch set were empty, every vertex of `P` would have inner degree exactly two, so
`P.card` would equal the boundary size `k` (by `cut_degree_two_count`). The induced
subgraph `G[P]` would then be connected and 2-regular, hence not a forest; a cycle of
`G[P]` maps to a cycle of `G` of length at most `P.card`. The girth bound gives
`g <= P.card = k`, contradicting `k < g`. -/
theorem branchSet_nonempty {P : Finset V} {k g : ℕ}
    (hC : IsCubic G)
    (hind : IndependentEdges (edgeBoundary G P))
    (hk : (edgeBoundary G P).card = k)
    (hPne : P.Nonempty)
    (hkg : k < g)
    (hg : (g : ENat) ≤ G.egirth)
    (hconn : (G.induce (↑P : Set V)).Connected) :
    (branchSet G P).Nonempty := by
  classical
  have hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3 :=
    fun v hv => ⟨cut_innerDeg_ge_two G hC hind hv, innerDeg_le_three_of_cubic G hC P v⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hdeg2 : ∀ v ∈ P, innerDeg G P v = 2 := by
    intro v hv
    refine innerDeg_eq_two G hP hv ?_
    rw [hempty]
    exact Finset.notMem_empty v
  have hfilter : P.filter (fun v => innerDeg G P v = 2) = P := by
    ext v
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).1
    · intro hv
      exact Finset.mem_filter.mpr ⟨hv, hdeg2 v hv⟩
  have hcount := cut_degree_two_count G hC hind
  rw [hfilter] at hcount
  have hcardPk : P.card = k := by omega
  have hdeg_link : ∀ w : ↥(↑P : Set V),
      (G.induce (↑P : Set V)).degree w = innerDeg G P w.val := by
    intro w
    show (G.induce (↑P : Set V)).degree w = (innerNbrs G P w.val).card
    have hmap := map_neighborFinset_induce (G := G) (s := (↑P : Set V)) w
    have hcard : ((G.induce (↑P : Set V)).neighborFinset w).card
        = (G.neighborFinset w.val ∩ P).card := by
      have h1 := congrArg Finset.card hmap
      rw [Finset.card_map] at h1
      convert h1 using 2
      all_goals (ext y; simp)
    have hinter : G.neighborFinset w.val ∩ P = innerNbrs G P w.val := by
      ext y
      simp [mem_innerNbrs G]
    have hdeg : (G.induce (↑P : Set V)).degree w
        = ((G.induce (↑P : Set V)).neighborFinset w).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
    rw [hdeg, hcard, hinter]
  have hnacyc : ¬ (G.induce (↑P : Set V)).IsAcyclic := by
    intro hacyc
    have htree : (G.induce (↑P : Set V)).IsTree := IsTree.mk hconn hacyc
    obtain ⟨x, hx⟩ := hPne
    have h1lt : 1 < (innerNbrs G P x).card := by
      have h2 : (innerNbrs G P x).card = 2 := hdeg2 x hx
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
    have haP : a ∈ P := ((mem_innerNbrs G).mp ha).2
    have hbP : b ∈ P := ((mem_innerNbrs G).mp hb).2
    have hNT : Nontrivial (↥(↑P : Set V)) :=
      ⟨⟨a, Finset.mem_coe.mpr haP⟩, ⟨b, Finset.mem_coe.mpr hbP⟩,
        fun h => hab (Subtype.ext_iff.mp h)⟩
    obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
    have hvP : v.val ∈ P := Finset.mem_coe.mp v.property
    rw [hdeg_link v, hdeg2 v.val hvP] at hv
    omega
  obtain ⟨_, w, hw, _⟩ := exists_egirth_eq_length.mpr hnacyc
  let emb : (G.induce (↑P : Set V)) ↪g G := Embedding.induce (s := (↑P : Set V))
  have hinj : Function.Injective ⇑(emb.toHom) := by
    rw [Embedding.coe_toHom]
    exact emb.injective
  have hq : (w.map emb.toHom).IsCycle := hw.map hinj
  have hglen : (g : ENat) ≤ ((w.map emb.toHom).length : ℕ) := le_egirth.mp hg _ _ hq
  rw [Walk.length_map] at hglen
  have hglen' : g ≤ w.length := ENat.natCast_le_natCast.mp hglen
  have hlen_le : w.length ≤ P.card := by
    have hnod := hw.nodup_dropLast_support
    have hlen' : w.support.dropLast.length = w.length := by
      rw [← Walk.support_dropLast hw.not_nil, Walk.length_support,
        Walk.length_dropLast_add_one hw.not_nil]
    have hcard : (w.support.dropLast.toFinset).card = w.length := by
      rw [List.toFinset_card_of_nodup hnod, hlen']
    have hsub :
        w.support.dropLast.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ P := by
      intro y hy
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_coe.mp z.property
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, hcard] at hle
    exact hle
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The support of the image in `G` of a walk of `G[P]` lies in `P`. -/
theorem support_map_induce_subset {P : Finset V} {u v : ↥(↑P : Set V)}
    (q : (G.induce (↑P : Set V)).Walk u v) :
    ∀ y ∈ (q.map (Embedding.induce (s := (↑P : Set V))).toHom).support, y ∈ P := by
  intro y hy
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hy
  obtain ⟨z, _, rfl⟩ := hy
  exact Finset.mem_coe.mp z.property

/-- A6.3, second part: every vertex of `P` is joined to a branch vertex by a walk of `G`
staying inside `P`. This is the `hconn` hypothesis of `sum_thrInner_eq`. Only the
nonemptiness of the branch set and the A6.2 connectivity hypothesis are needed. -/
theorem exists_walk_to_branch {P : Finset V}
    (hB : (branchSet G P).Nonempty)
    (hconn : (G.induce (↑P : Set V)).Connected) :
    ∀ x ∈ P, ∃ b ∈ branchSet G P, ∃ w : G.Walk x b, ∀ y ∈ w.support, y ∈ P := by
  classical
  obtain ⟨b, hb⟩ := hB
  have hbP : b ∈ (↑P : Set V) := Finset.mem_coe.mpr ((Finset.mem_filter.mp hb).1)
  intro x hx
  have hxP : x ∈ (↑P : Set V) := Finset.mem_coe.mpr hx
  obtain ⟨p⟩ := hconn ⟨x, hxP⟩ ⟨b, hbP⟩
  refine ⟨b, hb, (p.map (Embedding.induce (s := (↑P : Set V))).toHom).copy rfl rfl, ?_⟩
  intro y hy
  exact support_map_induce_subset G p y hy

end SimpleGraph
