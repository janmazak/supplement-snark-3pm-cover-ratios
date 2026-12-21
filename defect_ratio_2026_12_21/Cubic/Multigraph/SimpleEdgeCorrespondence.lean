module
public import Cubic.Multigraph.Degree
public import Cubic.Multigraph.Multipole
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Finite
@[expose] public section

/-!
# The exact simple-graph view of a simple multigraph

`Graph.toSimpleGraph` forgets edge names. For a simple graph this loss is harmless: every
unordered pair of adjacent vertices names exactly one multigraph edge. This file packages that
correspondence as an equivalence, so properties indexed by actual multigraph edges can be moved to
the `Sym2` edges used by Mathlib's `SimpleGraph` API.

No equivalence is asserted for nonsimple multigraphs: parallel edges collapse and loops disappear.
-/

namespace Graph

variable {α β : Type*} (G : Graph α β)

private noncomputable def endpointData (e : E(G)) : α × α := by
  classical
  let hx := Classical.choose (G.exists_isLink_of_mem_edgeSet e.2)
  exact (hx, Classical.choose (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2)))

private theorem endpointData_spec (e : E(G)) :
    G.IsLink e (endpointData G e).1 (endpointData G e).2 := by
  classical
  exact Classical.choose_spec (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))

private noncomputable def endpoints (e : E(G)) : Sym2 (V(G)) :=
  s(⟨(endpointData G e).1, (endpointData_spec G e).left_mem⟩,
    ⟨(endpointData G e).2, (endpointData_spec G e).right_mem⟩)

private theorem endpoints_eq_of_isLink {e : E(G)} {x y : α}
    (h : G.IsLink e x y) :
    endpoints G e = s(⟨x, h.left_mem⟩, ⟨y, h.right_mem⟩) := by
  classical
  have hp := (endpointData_spec G e).isLink_iff_sym2_eq.mp h
  rcases Sym2.eq_iff.mp hp with hxy | hxy
  · rcases hxy with ⟨h₁, h₂⟩
    subst h₁
    subst h₂
    rfl
  · rcases hxy with ⟨h₁, h₂⟩
    subst h₁
    subst h₂
    exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- For a simple multigraph, actual edge names correspond bijectively to the unordered edges of
its underlying `SimpleGraph`. The vertex carrier is the actual-vertex subtype `V(G)`. -/
noncomputable def edgeEquivSimpleGraph [G.Simple] : E(G) ≃ G.toSimpleGraph.edgeSet := by
  classical
  let endpointData (e : E(G)) : α × α := by
    let hx := Classical.choose (G.exists_isLink_of_mem_edgeSet e.2)
    exact (hx, Classical.choose (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2)))
  have endpointData_spec (e : E(G)) :
      G.IsLink e (endpointData e).1 (endpointData e).2 := by
    exact Classical.choose_spec (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))
  let endpoints (e : E(G)) : Sym2 (V(G)) :=
    s(⟨(endpointData e).1, (endpointData_spec e).left_mem⟩,
      ⟨(endpointData e).2, (endpointData_spec e).right_mem⟩)
  have endpoints_eq_of_isLink {e : E(G)} {x y : α}
      (h : G.IsLink e x y) :
      endpoints e = s(⟨x, h.left_mem⟩, ⟨y, h.right_mem⟩) := by
    have hp := (endpointData_spec e).isLink_iff_sym2_eq.mp h
    rcases Sym2.eq_iff.mp hp with hxy | hxy
    · rcases hxy with ⟨h₁, h₂⟩
      subst h₁
      subst h₂
      rfl
    · rcases hxy with ⟨h₁, h₂⟩
      subst h₁
      subst h₂
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  let toEdge : E(G) → G.toSimpleGraph.edgeSet := fun e =>
    ⟨endpoints e, by
      have h := endpointData_spec e
      have hadj : G.toSimpleGraph.Adj
          ⟨(endpointData e).1, (endpointData_spec e).left_mem⟩
          ⟨(endpointData e).2, (endpointData_spec e).right_mem⟩ :=
        ⟨by
          intro h
          apply (endpointData_spec e).adj.ne
          exact congrArg Subtype.val h,
          ⟨e.1, endpointData_spec e⟩⟩
      simpa [endpoints] using (SimpleGraph.mem_edgeSet G.toSimpleGraph).2 hadj⟩
  refine Equiv.ofBijective toEdge ⟨?_, ?_⟩
  · intro e f hef
    apply Subtype.ext
    have he := endpointData_spec e
    have hf := endpointData_spec f
    have hends : endpoints e = endpoints f := congrArg Subtype.val hef
    change (Sym2.mk (⟨(endpointData e).1, (endpointData_spec e).left_mem⟩ : V(G))
        (⟨(endpointData e).2, (endpointData_spec e).right_mem⟩ : V(G)) : Sym2 (V(G))) =
      Sym2.mk (⟨(endpointData f).1, (endpointData_spec f).left_mem⟩ : V(G))
        (⟨(endpointData f).2, (endpointData_spec f).right_mem⟩ : V(G)) at hends
    have hp := (Sym2.eq_iff.mp hends)
    rcases hp with hxy | hxy
    · rcases hxy with ⟨h₁, h₂⟩
      have hflink : G.IsLink f (endpointData e).1 (endpointData e).2 := by
        apply hf.isLink_iff_sym2_eq.mpr
        exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h₁.symm,
          congrArg Subtype.val h₂.symm⟩)
      exact he.eq hflink
    · rcases hxy with ⟨h₁, h₂⟩
      have hflink : G.IsLink f (endpointData e).1 (endpointData e).2 := by
        apply hf.isLink_iff_sym2_eq.mpr
        exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h₂.symm,
          congrArg Subtype.val h₁.symm⟩)
      exact he.eq hflink
  · intro e
    obtain ⟨u, v, huv⟩ := Sym2.exists.mp ⟨e.1, rfl⟩
    have hmem : s(u, v) ∈ G.toSimpleGraph.edgeSet := by simpa [huv] using e.2
    have hadj := (SimpleGraph.mem_edgeSet G.toSimpleGraph).1 hmem
    obtain ⟨_, hadjG⟩ := hadj
    obtain ⟨f, hf⟩ := hadjG
    refine ⟨⟨f, hf.edge_mem⟩, ?_⟩
    apply Subtype.ext
    change endpoints ⟨f, hf.edge_mem⟩ = e.1
    rw [endpoints_eq_of_isLink hf, ← huv]

/-- The edge correspondence sends a link to the unordered pair of its endpoints. -/
theorem edgeEquivSimpleGraph_apply_of_isLink [G.Simple] {e : β} {x y : α}
    (h : G.IsLink e x y) :
    G.edgeEquivSimpleGraph ⟨e, h.edge_mem⟩ =
      ⟨s(⟨x, h.left_mem⟩, ⟨y, h.right_mem⟩), by
        apply (SimpleGraph.mem_edgeSet G.toSimpleGraph).2
        refine ⟨?_, ⟨e, h⟩⟩
        intro heq
        apply h.adj.ne
        exact congrArg Subtype.val heq⟩ := by
  apply Subtype.ext
  change endpoints G ⟨e, h.edge_mem⟩ = _
  exact endpoints_eq_of_isLink G h

/-- Incidence is preserved by the edge equivalence, with vertices represented by the actual
vertex subtype of `G.toSimpleGraph`. -/
theorem edgeEquivSimpleGraph_incidence_iff [G.Simple] {e : E(G)} {x : V(G)} :
    G.Inc e.1 x.1 ↔ x ∈ (G.edgeEquivSimpleGraph e).1 := by
  have h := endpointData_spec G e
  rw [edgeEquivSimpleGraph_apply_of_isLink G h]
  change G.Inc e.1 x.1 ↔ x ∈ endpoints G e
  rw [endpoints_eq_of_isLink G h]
  simp only [Sym2.mem_iff]
  constructor
  · intro hx
    rcases hx.eq_or_eq_of_isLink h with hxp | hxq
    · exact Or.inl (Subtype.ext hxp)
    · exact Or.inr (Subtype.ext hxq)
  · rintro (hx | hx)
    · have hx' : x.1 = (endpointData G e).1 := congrArg Subtype.val hx
      rw [hx']
      exact h.inc_left
    · have hx' : x.1 = (endpointData G e).2 := congrArg Subtype.val hx
      rw [hx']
      exact h.inc_right

private noncomputable def incidenceEdgeEquivSimpleGraph [G.Simple] (x : V(G)) :
    {e : β // G.Inc e x.1} ≃ G.toSimpleGraph.incidenceSet x where
  toFun e := ⟨(G.edgeEquivSimpleGraph ⟨e.1, e.2.edge_mem⟩).1,
    ⟨(G.edgeEquivSimpleGraph ⟨e.1, e.2.edge_mem⟩).2,
      (G.edgeEquivSimpleGraph_incidence_iff).mp e.2⟩⟩
  invFun e := by
    let f := G.edgeEquivSimpleGraph.symm ⟨e.1, e.2.1⟩
    refine ⟨f.1, ?_⟩
    apply (G.edgeEquivSimpleGraph_incidence_iff).mpr
    have heq := congrArg Subtype.val (G.edgeEquivSimpleGraph.apply_symm_apply
      ⟨e.1, e.2.1⟩)
    simpa [f, heq] using e.2.2
  left_inv e := by
    apply Subtype.ext
    change (G.edgeEquivSimpleGraph.symm
      (G.edgeEquivSimpleGraph ⟨e.1, e.2.edge_mem⟩)).1 = e.1
    exact congrArg Subtype.val ((G.edgeEquivSimpleGraph).symm_apply_apply
      ⟨e.1, e.2.edge_mem⟩)
  right_inv e := by
    apply Subtype.ext
    change (G.edgeEquivSimpleGraph
      (G.edgeEquivSimpleGraph.symm ⟨e.1, e.2.1⟩)).1 = e.1
    exact congrArg Subtype.val ((G.edgeEquivSimpleGraph).apply_symm_apply
      ⟨e.1, e.2.1⟩)

/-- At every vertex of a simple multigraph, the multigraph degree equals the degree in the
underlying `SimpleGraph`, when the corresponding neighbor set is finitely enumerable. -/
theorem degree_eq_toSimpleGraph_degree [G.Simple]
    (x : V(G)) [Fintype (G.toSimpleGraph.neighborSet x)] :
    G.degree x.1 = G.toSimpleGraph.degree x := by
  classical
  unfold Graph.degree
  have hloop : Nat.card {e : β // G.IsLoopAt e x.1} = 0 := by
    exact @Nat.card_of_isEmpty {e : β // G.IsLoopAt e x.1}
      ⟨fun e => G.not_isLoopAt e.1 x.1 e.2⟩
  rw [hloop, Nat.add_zero]
  rw [Nat.card_congr (incidenceEdgeEquivSimpleGraph G x)]
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_incidenceSet_eq_degree]

/-- Selected multigraph degree is the degree in the `SimpleGraph` obtained by restricting to
those selected edge names. -/
theorem selectedDegree_eq_restrict_toSimpleGraph_degree [G.Simple] (S : Set β)
    (x : V(G.restrict S))
    [Fintype ((G.restrict S).toSimpleGraph.neighborSet x)] :
    G.selectedDegree S x.1 = (G.restrict S).toSimpleGraph.degree x := by
  rw [G.selectedDegree_eq_degree_restrict]
  have hSimple : (G.restrict S).Simple := Graph.Simple.anti Graph.restrict_le
  exact @degree_eq_toSimpleGraph_degree α β (G.restrict S) hSimple x inferInstance

/-- A selected set of actual multigraph edges, transported through the edge equivalence. -/
def selectedSimpleEdges [G.Simple] (S : Set (E(G))) : Set (G.toSimpleGraph.edgeSet) :=
  Set.image (G.edgeEquivSimpleGraph) S

@[simp]
theorem mem_selectedSimpleEdges [G.Simple] (S : Set (E(G)))
    (e : G.toSimpleGraph.edgeSet) :
    e ∈ G.selectedSimpleEdges S ↔ G.edgeEquivSimpleGraph.symm e ∈ S := by
  simp [selectedSimpleEdges]

/-- Proper colouring of the actual edge names and proper colouring of the corresponding
`SimpleGraph` edges are equivalent. The simple-graph condition uses incident unordered pairs. -/
theorem toSimpleGraph_isProperEdgeColouring_iff [G.Simple] {κ : Type*}
    (c : G.toSimpleGraph.edgeSet → κ) :
    (∀ v : V(G), ∀ e f : E(G), G.Inc e.1 v.1 → G.Inc f.1 v.1 →
      c (G.edgeEquivSimpleGraph e) = c (G.edgeEquivSimpleGraph f) → e = f) ↔
    (∀ v : V(G), ∀ e f : G.toSimpleGraph.edgeSet,
      v ∈ e.1 → v ∈ f.1 → c e = c f → e = f) := by
  constructor
  · intro h v e f he hf hcol
    obtain ⟨e', rfl⟩ := (G.edgeEquivSimpleGraph).surjective e
    obtain ⟨f', rfl⟩ := (G.edgeEquivSimpleGraph).surjective f
    exact congrArg G.edgeEquivSimpleGraph (h v e' f'
      ((G.edgeEquivSimpleGraph_incidence_iff).mpr he)
      ((G.edgeEquivSimpleGraph_incidence_iff).mpr hf) hcol)
  · intro h v e f he hf hcol
    have hEq := h v (G.edgeEquivSimpleGraph e) (G.edgeEquivSimpleGraph f)
      ((G.edgeEquivSimpleGraph_incidence_iff).mp he)
      ((G.edgeEquivSimpleGraph_incidence_iff).mp hf) hcol
    exact (G.edgeEquivSimpleGraph).injective hEq

/-- Extend a colouring of the actual edges to the ambient edge-name type. Edges outside `G` are
assigned `none`, so the construction needs no arbitrary colour. -/
noncomputable def liftSimpleEdgeColouring [G.Simple] {κ : Type*}
    (c : G.toSimpleGraph.edgeSet → κ) : β → Option κ := by
  classical
  exact fun e => if he : e ∈ E(G) then some (c (G.edgeEquivSimpleGraph ⟨e, he⟩)) else none

/-- The multipole colouring predicate on a closed simple multigraph is exactly the usual
incident-edge condition on its `SimpleGraph` edges. -/
theorem toMultipole_isProperColouring_iff [G.Simple] {κ : Type*}
    (c : G.toSimpleGraph.edgeSet → κ) :
    G.toMultipole.IsProperColouring (G.liftSimpleEdgeColouring c) ↔
      ∀ v : V(G), ∀ e f : G.toSimpleGraph.edgeSet,
        v ∈ e.1 → v ∈ f.1 → c e = c f → e = f := by
  classical
  constructor
  · intro hm
    have hactual : ∀ v : V(G), ∀ e f : E(G), G.Inc e.1 v.1 → G.Inc f.1 v.1 →
        c (G.edgeEquivSimpleGraph e) = c (G.edgeEquivSimpleGraph f) → e = f := by
      intro v e f he hf hcol
      have hv := hm v.1 (by simp)
      apply Subtype.ext
      apply hv.2 e.1 f.1 he hf
      have hsome : some (c (G.edgeEquivSimpleGraph e)) =
          some (c (G.edgeEquivSimpleGraph f)) := congrArg (fun z => some z) hcol
      simpa [liftSimpleEdgeColouring, he.edge_mem, hf.edge_mem] using hsome
    exact (G.toSimpleGraph_isProperEdgeColouring_iff c).mp hactual
  · intro hs
    have hactual := (G.toSimpleGraph_isProperEdgeColouring_iff c).mpr hs
    simp only [Multipole.IsProperColouring, toMultipole_internal]
    intro x hx
    refine ⟨fun e => G.not_isLoopAt e x, ?_⟩
    intro e f he hf hcol
    have heMem : e ∈ E(G) := he.edge_mem
    have hfMem : f ∈ E(G) := hf.edge_mem
    have hcolor : c (G.edgeEquivSimpleGraph ⟨e, heMem⟩) =
        c (G.edgeEquivSimpleGraph ⟨f, hfMem⟩) := by
      have hsome : some (c (G.edgeEquivSimpleGraph ⟨e, heMem⟩)) =
          some (c (G.edgeEquivSimpleGraph ⟨f, hfMem⟩)) := by
        simpa [liftSimpleEdgeColouring, heMem, hfMem] using hcol
      exact Option.some.inj hsome
    exact congrArg Subtype.val (hactual ⟨x, hx⟩ ⟨e, heMem⟩ ⟨f, hfMem⟩
      he hf hcolor)

end Graph
