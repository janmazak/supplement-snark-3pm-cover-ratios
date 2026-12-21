module
public import Cubic.Multigraph.Bridgeless
public import Cubic.Multigraph.CutParity
public import Cubic.Multigraph.Matching
public import Mathlib.Data.Set.Card.Arithmetic
meta import Mathlib.Tactic.Set

@[expose] public section

/-!
# Petersen's perfect-matching theorem for bridgeless cubic multigraphs

A finite multigraph `G` whose vertices all have degree three (a loop counts twice) and which is
bridgeless (every cut `S | V(G) \ S` has at least two boundary edges, see `Graph.IsBridgeless`) has
a perfect matching. The proof is Tutte's theorem `Graph.tutte` for the underlying simple graph:

* for a Tutte violator `U`, every odd component `T` of the graph obtained by deleting `U` has an
  odd edge boundary (`Graph.edgeBoundary_ncard_mod_two_of_cubic`), hence at least three boundary
  edges by bridgelessness, and every boundary edge of `T` is incident with `U`;
* the boundaries of distinct components are disjoint, and at most three edges meet each vertex of
  `U`, so there are at most `|U|` odd components.

Loops and parallel edges are allowed. A loop never lies on a cut, so the argument is unchanged.
-/

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- Counting core of the Tutte argument. Given odd vertex sets `T i` (indexed by a finite type)
inside `V(G)`, disjoint from `U`, closed under adjacency outside `U`, and pairwise disjoint, the
number of indices is at most `|U|`, for a finite bridgeless cubic multigraph `G`. -/
theorem card_le_of_odd_boundary_family (hV : V(G).Finite) (hE : E(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3) (hb : G.IsBridgeless)
    {ι : Type*} [Finite ι] {U : Set α} (T : ι → Set α)
    (hUV : U ⊆ V(G)) (hTV : ∀ i, T i ⊆ V(G)) (hTU : ∀ i, Disjoint (T i) U)
    (hodd : ∀ i, Odd (T i).ncard)
    (hclose : ∀ i, ∀ x ∈ T i, ∀ y, y ∉ U → G.Adj x y → y ∈ T i)
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j)) :
    Nat.card ι ≤ U.ncard := by
  classical
  have hUf : U.Finite := hV.subset hUV
  have hTf : ∀ i, (T i).Finite := fun i => hV.subset (hTV i)
  -- every boundary edge of a component has its outer end in `U`
  have hexit : ∀ i, ∀ e ∈ G.edgeBoundary (T i), ∃ x y, G.IsLink e x y ∧ x ∈ T i ∧ y ∈ U := by
    rintro i e ⟨x, hx, y, hy, hl⟩
    refine ⟨x, y, hl, hx, ?_⟩
    by_contra hyU
    exact hy (hclose i x hx y hyU hl.adj)
  have hpar : ∀ i, (G.edgeBoundary (T i)).ncard % 2 = 1 := fun i => by
    rw [edgeBoundary_ncard_mod_two_of_cubic G hE (hTf i) (fun v hv => hC v (hTV i hv))]
    exact Nat.odd_iff.mp (hodd i)
  -- each odd component has at least three boundary edges
  have hcard3 : ∀ i, 3 ≤ (G.edgeBoundary (T i)).ncard := by
    intro i
    have hne : (G.edgeBoundary (T i)).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by have := hpar i; omega)
    obtain ⟨e, he⟩ := hne
    obtain ⟨x, y, hl, hx, hy⟩ := hexit i e he
    have h2 := hb (T i) (hTV i) ⟨x, hx⟩
      ⟨y, hl.right_mem, fun hyT => Set.disjoint_left.mp (hTU i) hyT hy⟩
    have := hpar i
    omega
  -- boundaries of distinct components are disjoint
  have hdisjB : Pairwise fun i j => Disjoint (G.edgeBoundary (T i)) (G.edgeBoundary (T j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro e he he'
    obtain ⟨x, y, hl, hx, hy⟩ := hexit i e he
    obtain ⟨x', y', hl', hx', hy'⟩ := hexit j e he'
    rcases hl.inc_left.eq_or_eq_of_isLink hl' with h | h
    · exact Set.disjoint_left.mp (hdisj hij) hx (by rw [h]; exact hx')
    · exact Set.disjoint_left.mp (hTU i) hx (by rw [h]; exact hy')
  -- all boundary edges meet `U`
  set EU : Set β := ⋃ u ∈ U, {e | G.Inc e u} with hEU
  have hcov : ∀ i, G.edgeBoundary (T i) ⊆ EU := by
    intro i e he
    obtain ⟨x, y, hl, -, hy⟩ := hexit i e he
    exact Set.mem_biUnion hy hl.inc_right
  have hEUE : EU ⊆ E(G) := by
    intro e he
    obtain ⟨u, -, hu⟩ := Set.mem_iUnion₂.mp he
    exact (show G.Inc e u from hu).edge_mem
  have hinc_le : ∀ u, {e | G.Inc e u}.ncard ≤ G.degree u := fun u => by
    unfold degree
    rw [← Nat.card_coe_set_eq]
    exact Nat.le_add_right _ _
  -- at most three edges meet each vertex, so `|EU| ≤ 3 |U|`
  have hEU_le : EU.ncard ≤ 3 * U.ncard := by
    have hEQ : EU = ⋃ u ∈ hUf.toFinset, {e | G.Inc e u} := by
      ext e
      simp [hEU]
    have h1 : EU.ncard ≤ ∑ u ∈ hUf.toFinset, {e | G.Inc e u}.ncard := by
      rw [hEQ]
      exact Finset.set_ncard_biUnion_le _ _
    have h2 : ∑ u ∈ hUf.toFinset, {e | G.Inc e u}.ncard ≤ ∑ _u ∈ hUf.toFinset, 3 :=
      Finset.sum_le_sum fun u hu => by
        have huU : u ∈ U := hUf.mem_toFinset.mp hu
        have h3 := hinc_le u
        rw [hC u (hUV huU)] at h3
        exact h3
    have h3 : hUf.toFinset.card = U.ncard := (Set.ncard_eq_toFinset_card U hUf).symm
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  -- the boundaries of the components are disjoint subsets of `EU`
  have : Fintype ι := Fintype.ofFinite ι
  have hBf : ∀ i, (G.edgeBoundary (T i)).Finite := fun i => hE.subset (edgeBoundary_subset _)
  have hsum : (⋃ i, G.edgeBoundary (T i)).ncard = ∑ i, (G.edgeBoundary (T i)).ncard := by
    rw [Set.ncard_iUnion_of_finite hBf hdisjB, finsum_eq_sum_of_fintype]
  have hlow : ∑ _i : ι, 3 ≤ ∑ i, (G.edgeBoundary (T i)).ncard :=
    Finset.sum_le_sum fun i _ => hcard3 i
  have hcardι : ∑ _i : ι, 3 = 3 * Nat.card ι := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
  have hmono : (⋃ i, G.edgeBoundary (T i)).ncard ≤ EU.ncard :=
    Set.ncard_le_ncard (Set.iUnion_subset hcov) (hE.subset hEUE)
  omega

/-- Petersen's theorem for multigraphs: a finite bridgeless multigraph in which every vertex has
degree three has a perfect matching. Loops and parallel edges are allowed. -/
theorem exists_isPerfectMatching_of_isBridgeless (hV : V(G).Finite) (hE : E(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3) (hb : G.IsBridgeless) :
    ∃ M, G.IsPerfectMatching M := by
  classical
  have : Finite V(G) := hV.to_subtype
  rw [G.tutte]
  rintro U hU
  unfold SimpleGraph.IsTutteViolator at hU
  -- the vertex sets of the odd components of `G - U`, as sets of vertices of `G`
  set D := ((⊤ : G.toSimpleGraph.Subgraph).deleteVerts U).coe with hD
  let Sv : ((⊤ : G.toSimpleGraph.Subgraph).deleteVerts U).verts → α := fun v => v.1.1
  have Sv_inj : Function.Injective Sv := fun a b h => Subtype.ext (Subtype.ext h)
  let Tc : D.ConnectedComponent → Set α := fun c => Sv '' c.supp
  let Uα : Set α := Subtype.val '' U
  have Tc_sub : ∀ c, ∀ x ∈ Tc c, x ∈ V(G) := by
    rintro c x ⟨v, -, rfl⟩
    exact v.1.2
  have Tc_disj : ∀ c, ∀ x ∈ Tc c, x ∉ Uα := by
    rintro c x ⟨v, -, rfl⟩ ⟨w, hw, hwv⟩
    have hwv' : w = v.1 := Subtype.ext hwv
    have hvU : v.1 ∈ U := by rw [← hwv']; exact hw
    exact v.2.2 hvU
  have Tc_close : ∀ c, ∀ x ∈ Tc c, ∀ y, y ∉ Uα → G.Adj x y → y ∈ Tc c := by
    rintro c x ⟨v, hvc, rfl⟩ y hyU hxy
    by_cases hne : (v.1.1 : α) = y
    · exact ⟨v, hvc, hne⟩
    have hyV : y ∈ V(G) := hxy.right_mem
    let w : ((⊤ : G.toSimpleGraph.Subgraph).deleteVerts U).verts :=
      ⟨⟨y, hyV⟩, Set.mem_univ _, fun h => hyU ⟨⟨y, hyV⟩, h, rfl⟩⟩
    refine ⟨w, ?_, rfl⟩
    have hadj : D.Adj v w := by
      rw [hD, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj]
      refine ⟨v.2.1, v.2.2, w.2.1, w.2.2, ?_⟩
      refine SimpleGraph.Subgraph.top_adj.mpr ⟨fun h => hne (congrArg Subtype.val h), ?_⟩
      exact hxy
    have hcc := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvc ⊢
    exact hcc.symm.trans hvc
  have hodd : ∀ i : D.oddComponents, Odd (Tc i.1).ncard := fun i => by
    have h1 : (Tc i.1).ncard = i.1.supp.ncard := Set.ncard_image_of_injective _ Sv_inj
    rw [h1]
    exact i.2
  have hdisj : Pairwise fun i j : D.oddComponents => Disjoint (Tc i.1) (Tc j.1) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    have hwv' : w = v := Sv_inj hwv
    subst hwv'
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv hw
    exact hij (Subtype.ext (hv.symm.trans hw))
  have hUα : Uα.ncard = U.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  have key := card_le_of_odd_boundary_family (G := G) hV hE hC hb (ι := D.oddComponents)
    (U := Uα) (fun i => Tc i.1)
    (by rintro x ⟨w, -, rfl⟩; exact w.2)
    (fun i x hx => Tc_sub i.1 x hx)
    (fun i => Set.disjoint_left.mpr fun x hx hxU => Tc_disj i.1 x hx hxU)
    hodd
    (fun i => Tc_close i.1)
    hdisj
  have hcardι : Nat.card D.oddComponents = D.oddComponents.ncard := Nat.card_coe_set_eq _
  omega

end Graph
