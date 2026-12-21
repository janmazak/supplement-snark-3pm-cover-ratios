module

public import Cubic.Multigraph.Regular
public import Cubic.Multigraph.State
public import Cubic.Multigraph.Transport
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

/-!
# Incidence bijections of multipoles

An `Graph.Multipole.IncBijection M N` is a bijection between the vertex sets and between the edge
sets of two multipoles that preserves incidence and terminal status. Vertices and edges are taken
as subtypes of the actual vertex and edge sets, so no equivalence of the ambient types is needed,
and parallel edges and loops are carried along by the edge bijection.

The file collects the general transports along such a bijection:

* `IncBijection.refl`, `IncBijection.symm`;
* `IncBijection.terminalEquiv`, `IncBijection.internalEquiv`: the terminals and the internal
  vertices correspond;
* `IncBijection.incEquiv`, `IncBijection.loopEquiv`, `IncBijection.degree_eq`: degrees (loops
  counted twice) are preserved, and `IncBijection.natCard_vertex_eq` preserves the vertex count;
* `IncBijection.isRegularOfDegree_iff`: regularity of every degree is invariant;
* `IncBijection.isLink_symm_of`, `IncBijection.simple_of`: simplicity is transported;
* `IncBijection.preimageSet`, `IncBijection.selectedDegree_preimageSet` (the primitive law), and
  `IncBijection.isLocalDegreeState_preimage_iff` for an arbitrary local degree predicate, with its
  instances `isDegreeState_preimage_iff`, `isMatchingState_preimage_iff`,
  `isPerfectMatchingState_preimage_iff`, `isFactorTwoState_preimage_iff` and
  `isPathCycleState_preimage_iff`: selected degree states correspond when the target set lies in
  the actual edge set.

Consumers that identify two multipoles through an explicit correspondence of their vertices and
edges use these lemmas instead of re-deriving the cardinality transports.

Conversions with `Graph.Multipole.Iso` (in both directions): `Iso.toIncBijection` restricts an
isomorphism to the actual vertices and edges; `IncBijection.nonempty_iso` and `IncBijection.toIso`
extend an incidence bijection to an isomorphism of the ambient types, which needs countable ambient types
and infinite complements of the vertex and edge sets.
-/

namespace Graph

/-- A loop is an incident edge whose only incident vertex is the given one. -/
theorem isLoopAt_iff_forall_inc {α β : Type*} {K : Graph α β} {f : β} {y : α} :
    K.IsLoopAt f y ↔ K.Inc f y ∧ ∀ z, K.Inc f z → z = y := by
  constructor
  · intro h
    have h' := isLink_iff_inc.1 h
    exact ⟨h'.1, fun z hz => (h'.2.2 z hz).elim id id⟩
  · rintro ⟨h1, h2⟩
    exact isLink_iff_inc.2 ⟨h1, h1, fun z hz => Or.inl (h2 z hz)⟩

namespace Multipole

/-- A bijection of the vertices and of the edges of two multipoles that preserves incidence and
terminal status. The bijections are on the actual vertex and edge sets of the underlying
multigraphs. -/
@[ext]
structure IncBijection {α β α' β' : Type*} (M : Multipole α β) (N : Multipole α' β') where
  /-- Vertex bijection on the vertex set. -/
  vertex : M.graph.vertexSet ≃ N.graph.vertexSet
  /-- Edge bijection on the edge set. -/
  edge : M.graph.edgeSet ≃ N.graph.edgeSet
  /-- Incidence is preserved in both directions. -/
  inc : ∀ (e : M.graph.edgeSet) (x : M.graph.vertexSet),
    M.graph.Inc e.1 x.1 ↔ N.graph.Inc (edge e).1 (vertex x).1
  /-- Terminal status is preserved. -/
  terminal : ∀ x : M.graph.vertexSet, x.1 ∈ M.terminals ↔ (vertex x).1 ∈ N.terminals

variable {α β : Type*}

/-- An internal vertex of a multipole, viewed as an element of the vertex set of its graph. -/
def internalVertex {M : Multipole α β} (x : M.internal) : M.graph.vertexSet :=
  ⟨x.1, x.2.1⟩

/-- The underlying vertex of an internal vertex is its original vertex. -/
@[simp] theorem internalVertex_val {M : Multipole α β} (x : M.internal) :
    (internalVertex x).1 = x.1 :=
  rfl

namespace IncBijection

variable {α β α' β' : Type*} {M : Multipole α β} {N : Multipole α' β'}

/-- The identity bijection of a multipole. -/
def refl (M : Multipole α β) : IncBijection M M where
  vertex := Equiv.refl _
  edge := Equiv.refl _
  inc _ _ := Iff.rfl
  terminal _ := Iff.rfl

/-- The inverse of an incidence bijection is an incidence bijection. -/
def symm (φ : IncBijection M N) : IncBijection N M where
  vertex := φ.vertex.symm
  edge := φ.edge.symm
  inc f x := by
    have h := φ.inc (φ.edge.symm f) (φ.vertex.symm x)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  terminal x := by
    have h := φ.terminal (φ.vertex.symm x)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- An incidence bijection restricts to a bijection of the terminals. -/
def terminalEquiv (φ : IncBijection M N) : M.terminals ≃ N.terminals where
  toFun t := ⟨(φ.vertex ⟨t.1, M.terminals_subset t.2⟩).1, (φ.terminal _).1 t.2⟩
  invFun t := ⟨(φ.vertex.symm ⟨t.1, N.terminals_subset t.2⟩).1,
    (φ.terminal (φ.vertex.symm ⟨t.1, N.terminals_subset t.2⟩)).2 (by
      simp only [Equiv.apply_symm_apply]; exact t.2)⟩
  left_inv t := Subtype.ext (by simp)
  right_inv t := Subtype.ext (by simp)

/-- An incidence bijection preserves the link relation, on actual edges and vertices. -/
theorem isLink_iff (φ : IncBijection M N) (e : M.graph.edgeSet) (x y : M.graph.vertexSet) :
    M.graph.IsLink e.1 x.1 y.1 ↔ N.graph.IsLink (φ.edge e).1 (φ.vertex x).1 (φ.vertex y).1 := by
  rw [Graph.isLink_iff_inc, Graph.isLink_iff_inc]
  constructor
  · rintro ⟨hx, hy, hz⟩
    refine ⟨(φ.inc e x).1 hx, (φ.inc e y).1 hy, fun z hz' => ?_⟩
    have hφ : (φ.vertex (φ.vertex.symm ⟨z, hz'.vertex_mem⟩)).1 = z :=
      congrArg Subtype.val (φ.vertex.apply_symm_apply _)
    have hIn : M.graph.Inc e.1 (φ.vertex.symm ⟨z, hz'.vertex_mem⟩).1 :=
      (φ.inc e (φ.vertex.symm ⟨z, hz'.vertex_mem⟩)).2 (by rw [hφ]; exact hz')
    rcases hz _ hIn with h | h
    · refine Or.inl ?_
      rw [← hφ, Subtype.ext h]
    · refine Or.inr ?_
      rw [← hφ, Subtype.ext h]
  · rintro ⟨hx, hy, hz⟩
    refine ⟨(φ.inc e x).mpr hx, (φ.inc e y).mpr hy, fun w hw => ?_⟩
    have hwv : w ∈ M.graph.vertexSet := hw.vertex_mem
    rcases hz (φ.vertex ⟨w, hwv⟩).1 ((φ.inc e ⟨w, hwv⟩).1 hw) with h | h
    · exact Or.inl (congrArg Subtype.val (φ.vertex.injective (Subtype.ext h)))
    · exact Or.inr (congrArg Subtype.val (φ.vertex.injective (Subtype.ext h)))

/-- An incidence bijection preserves the number of vertices of a multipole. -/
theorem natCard_vertex_eq (φ : IncBijection M N) :
    Nat.card M.graph.vertexSet = Nat.card N.graph.vertexSet :=
  Nat.card_congr φ.vertex

/-- The edges at a vertex correspond to the edges at its image under an incidence bijection. -/
noncomputable def incEquiv (φ : IncBijection M N) (x : M.graph.vertexSet) :
    {e : β // M.graph.Inc e x.1} ≃ {f : β' // N.graph.Inc f (φ.vertex x).1} where
  toFun e := ⟨(φ.edge ⟨e.1, e.2.edge_mem⟩).1, by
    have h := (φ.inc ⟨e.1, e.2.edge_mem⟩ x).1 e.2
    exact h⟩
  invFun f :=
    ⟨(φ.edge.symm ⟨f.1, f.2.edge_mem⟩).1,
      (φ.inc (φ.edge.symm ⟨f.1, f.2.edge_mem⟩) x).2 (by simpa using f.2)⟩
  left_inv e := by
    apply Subtype.ext
    simp
  right_inv f := by
    apply Subtype.ext
    simp

/-- The loops at a vertex correspond to the loops at its image under an incidence bijection. -/
noncomputable def loopEquiv (φ : IncBijection M N) (x : M.graph.vertexSet) :
    {e : β // M.graph.IsLoopAt e x.1} ≃ {f : β' // N.graph.IsLoopAt f (φ.vertex x).1} where
  toFun e := ⟨(φ.edge ⟨e.1, e.2.edge_mem⟩).1, (φ.isLink_iff ⟨e.1, e.2.edge_mem⟩ x x).1 e.2⟩
  invFun f :=
    ⟨(φ.edge.symm ⟨f.1, f.2.edge_mem⟩).1,
      (φ.isLink_iff (φ.edge.symm ⟨f.1, f.2.edge_mem⟩) x x).2 (by simpa using f.2)⟩
  left_inv e := by
    apply Subtype.ext
    simp
  right_inv f := by
    apply Subtype.ext
    simp

/-- The degree of a vertex is preserved by an incidence bijection (loops counted twice). -/
theorem degree_eq (φ : IncBijection M N) (x : M.graph.vertexSet) :
    M.graph.degree x.1 = N.graph.degree (φ.vertex x).1 := by
  unfold Graph.degree
  rw [Nat.card_congr (incEquiv φ x), Nat.card_congr (loopEquiv φ x)]

/-- Regularity of degree `d` is preserved in the forward direction along an incidence bijection. -/
theorem isRegularOfDegree_of (φ : IncBijection M N) (d : ℕ) (h : M.IsRegularOfDegree d) :
    N.IsRegularOfDegree d := by
  obtain ⟨hf, hdeg⟩ := h
  refine ⟨?_, fun y hy => ?_⟩
  · have : Finite M.graph.edgeSet := Set.finite_coe_iff.mpr hf
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ φ.edge)
  · have hyV : y ∈ N.graph.vertexSet := hy.1
    let x : M.graph.vertexSet := φ.vertex.symm ⟨y, hyV⟩
    have hx : x.1 ∈ M.internal := by
      refine ⟨x.2, fun hterm => ?_⟩
      have h1 := (φ.terminal x).1 hterm
      have h2 : (φ.vertex x).1 = y := by simp [x]
      rw [h2] at h1
      exact hy.2 h1
    have h := hdeg x.1 hx
    rw [degree_eq φ x] at h
    have h2 : (φ.vertex x).1 = y := by simp [x]
    rw [h2] at h
    exact h

/-- Regularity of every degree is invariant under an incidence bijection. -/
theorem isRegularOfDegree_iff (φ : IncBijection M N) (d : ℕ) :
    M.IsRegularOfDegree d ↔ N.IsRegularOfDegree d :=
  ⟨isRegularOfDegree_of φ d, isRegularOfDegree_of φ.symm d⟩

/-- An incidence bijection carries a link of `N` back to a link of `M` between the preimages. -/
theorem isLink_symm_of (φ : IncBijection M N) {g : β'} {x y : α'}
    (hg : N.graph.IsLink g x y) :
    M.graph.IsLink (φ.edge.symm ⟨g, hg.edge_mem⟩).1 (φ.vertex.symm ⟨x, hg.left_mem⟩).1
      (φ.vertex.symm ⟨y, hg.right_mem⟩).1 := by
  exact (φ.isLink_iff (φ.edge.symm ⟨g, hg.edge_mem⟩) (φ.vertex.symm ⟨x, hg.left_mem⟩)
    (φ.vertex.symm ⟨y, hg.right_mem⟩)).2 (by simpa only [Equiv.apply_symm_apply] using hg)

/-- Simplicity is transported along an incidence bijection: loops of `N` pull back to loops of
`M`, and two distinct edges of `N` with the same ends pull back to two distinct edges of `M`
with the same ends. -/
theorem simple_of (φ : IncBijection M N) [M.graph.Simple] : N.graph.Simple where
  not_isLoopAt g x h := by
    have h' := φ.isLink_symm_of h
    exact M.graph.not_isLoopAt _ _ h'
  eq_of_isLink e f x y he hf := by
    have h1 := φ.isLink_symm_of he
    have h2 := φ.isLink_symm_of hf
    have h3 := congrArg Subtype.val (φ.edge.symm.injective
      (Subtype.ext (h1.eq h2)))
    exact h3

/-- An incidence bijection restricts to a bijection of the internal vertices (the vertices that are
not terminals), since it preserves terminal status. -/
noncomputable def internalEquiv (φ : IncBijection M N) : M.internal ≃ N.internal where
  toFun x := ⟨(φ.vertex (internalVertex x)).1,
    (φ.vertex (internalVertex x)).2, fun h => x.2.2 ((φ.terminal (internalVertex x)).2 h)⟩
  invFun y := ⟨(φ.vertex.symm (internalVertex y)).1,
    (φ.vertex.symm (internalVertex y)).2, fun h =>
      y.2.2 (by
        have h' := (φ.terminal (φ.vertex.symm (internalVertex y))).1 h
        rwa [Equiv.apply_symm_apply] at h')⟩
  left_inv x := by
    apply Subtype.ext
    show (φ.vertex.symm (φ.vertex (internalVertex x))).1 = x.1
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv y := by
    apply Subtype.ext
    show (φ.vertex (φ.vertex.symm (internalVertex y))).1 = y.1
    rw [Equiv.apply_symm_apply]
    rfl

/-- The internal equivalence acts on underlying vertices by the vertex bijection. -/
@[simp] theorem internalEquiv_apply (φ : IncBijection M N) (x : M.internal) :
    (φ.internalEquiv x).1 = (φ.vertex (internalVertex x)).1 :=
  rfl

/-- The edges of `M` whose image under an incidence bijection lies in `T`. -/
def preimageSet (φ : IncBijection M N) (T : Set β') : Set β :=
  {e | ∃ h : e ∈ M.graph.edgeSet, (φ.edge ⟨e, h⟩).1 ∈ T}

/-- Cardinality transport: a predicate on the edges of `M` that corresponds to a predicate on the
edges of `N` under `φ`, restricted to the preimage of `T`, has the same cardinality as the
restricted predicate on `N`. -/
theorem card_transport (φ : IncBijection M N) (P : β → Prop) (P' : β' → Prop)
    (hPE : ∀ e, P e → e ∈ M.graph.edgeSet) (hPE' : ∀ f, P' f → f ∈ N.graph.edgeSet)
    (hP : ∀ (e : β) (h : e ∈ M.graph.edgeSet), P e ↔ P' (φ.edge ⟨e, h⟩).1) (T : Set β') :
    Nat.card {e : β // P e ∧ e ∈ φ.preimageSet T} = Nat.card {f : β' // P' f ∧ f ∈ T} := by
  refine Nat.card_congr
    { toFun := fun e => ⟨(φ.edge ⟨e.1, hPE _ e.2.1⟩).1, (hP _ (hPE _ e.2.1)).1 e.2.1,
        (show ∃ h : e.1 ∈ M.graph.edgeSet, (φ.edge ⟨e.1, h⟩).1 ∈ T from e.2.2).choose_spec⟩
      invFun := fun f =>
        ⟨(φ.edge.symm ⟨f.1, hPE' _ f.2.1⟩).1,
          (hP _ (φ.edge.symm ⟨f.1, hPE' _ f.2.1⟩).2).2 (by
            have h : (φ.edge ⟨(φ.edge.symm ⟨f.1, hPE' _ f.2.1⟩).1,
                (φ.edge.symm ⟨f.1, hPE' _ f.2.1⟩).2⟩).1 = f.1 :=
              congrArg Subtype.val (φ.edge.apply_symm_apply _)
            rw [h]
            exact f.2.1),
          ⟨(φ.edge.symm ⟨f.1, hPE' _ f.2.1⟩).2, by
            show (φ.edge ⟨(φ.edge.symm ⟨f.1, hPE' _ f.2.1⟩).1,
                (φ.edge.symm ⟨f.1, hPE' _ f.2.1⟩).2⟩).1 ∈ T
            have h : (φ.edge ⟨(φ.edge.symm ⟨f.1, hPE' _ f.2.1⟩).1,
                (φ.edge.symm ⟨f.1, hPE' _ f.2.1⟩).2⟩).1 = f.1 :=
              congrArg Subtype.val (φ.edge.apply_symm_apply _)
            rw [h]
            exact f.2.2⟩⟩
      left_inv := fun e => Subtype.ext (by
        have h := congrArg Subtype.val (φ.edge.symm_apply_apply ⟨e.1, hPE _ e.2.1⟩)
        exact h)
      right_inv := fun f => Subtype.ext (by
        have h := congrArg Subtype.val (φ.edge.apply_symm_apply ⟨f.1, hPE' _ f.2.1⟩)
        exact h) }

/-- Loops are preserved by an incidence bijection, in the form of the preimage of a selected edge. -/
theorem isLoopAt_iff_preimage (φ : IncBijection M N) (e : β) (h : e ∈ M.graph.edgeSet)
    (x : M.graph.vertexSet) :
    M.graph.IsLoopAt e x.1 ↔ N.graph.IsLoopAt (φ.edge ⟨e, h⟩).1 (φ.vertex x).1 := by
  rw [isLoopAt_iff_forall_inc, isLoopAt_iff_forall_inc]
  constructor
  · rintro ⟨hinc, hall⟩
    refine ⟨(φ.inc ⟨e, h⟩ x).1 hinc, ?_⟩
    intro z hz
    have hzV : z ∈ N.graph.vertexSet := hz.vertex_mem
    set y := φ.vertex.symm ⟨z, hzV⟩ with hy_def
    have hvy : (φ.vertex y).1 = z := congrArg Subtype.val (φ.vertex.apply_symm_apply _)
    have hyinc : M.graph.Inc e y.1 := (φ.inc ⟨e, h⟩ y).2 (by rw [hvy]; exact hz)
    have hyx : y = x := Subtype.ext (hall y.1 hyinc)
    rw [← hvy, hyx]
  · rintro ⟨hinc, hall⟩
    refine ⟨(φ.inc ⟨e, h⟩ x).2 hinc, ?_⟩
    intro y hy
    have hyV : y ∈ M.graph.vertexSet := hy.vertex_mem
    have hcur : (φ.vertex ⟨y, hyV⟩).1 = (φ.vertex x).1 :=
      hall _ ((φ.inc ⟨e, h⟩ ⟨y, hyV⟩).1 hy)
    have hsub : (⟨y, hyV⟩ : M.graph.vertexSet) = x :=
      φ.vertex.injective (Subtype.ext hcur)
    exact congrArg Subtype.val hsub

/-- Selected degree is preserved along an incidence bijection, from the selected set `T` of `N`
pulled back to the edges of `M`. -/
theorem selectedDegree_preimageSet (φ : IncBijection M N) (T : Set β') (x : M.graph.vertexSet) :
    M.graph.selectedDegree (φ.preimageSet T) x.1 = N.graph.selectedDegree T (φ.vertex x).1 := by
  unfold Graph.selectedDegree
  congr 1
  · exact card_transport φ (fun e => M.graph.Inc e x.1) (fun f => N.graph.Inc f (φ.vertex x).1)
      (fun _ he => he.edge_mem) (fun _ hf => hf.edge_mem) (fun e h => φ.inc ⟨e, h⟩ x) T
  · exact card_transport φ (fun e => M.graph.IsLoopAt e x.1)
      (fun f => N.graph.IsLoopAt f (φ.vertex x).1)
      (fun _ he => he.edge_mem) (fun _ hf => hf.edge_mem)
      (fun e h => isLoopAt_iff_preimage φ e h x) T

/-- The single transport law for local degree states along an incidence bijection, for an arbitrary
local degree predicate `P`. It is derived from the primitive `selectedDegree_preimageSet`. The
hypothesis `T ⊆ E(N)` is needed: pulling back discards names outside the actual edge set, so a
state of `M` cannot see such invalid elements of `T`. -/
theorem isLocalDegreeState_preimage_iff (φ : IncBijection M N) (P : ℕ → Prop) {T : Set β'}
    (hT : T ⊆ E(N.graph)) :
    M.IsLocalDegreeState P (φ.preimageSet T) ↔ N.IsLocalDegreeState P T := by
  constructor
  · rintro ⟨-, hfin, hdeg⟩
    refine ⟨hT, ?_, ?_⟩
    · have hA : (Subtype.val ⁻¹' φ.preimageSet T : Set M.graph.edgeSet).Finite :=
        Set.Finite.preimage Subtype.val_injective.injOn hfin
      have hEq : Subtype.val '' (φ.edge '' (Subtype.val ⁻¹' φ.preimageSet T)) = T := by
        ext f
        constructor
        · rintro ⟨g, ⟨e, he, rfl⟩, rfl⟩
          obtain ⟨_, hT'⟩ := he
          exact hT'
        · intro hf
          have hfN : f ∈ E(N.graph) := hT hf
          have hback : φ.edge (φ.edge.symm ⟨f, hfN⟩) = ⟨f, hfN⟩ := φ.edge.apply_symm_apply _
          refine ⟨⟨f, hfN⟩, ⟨φ.edge.symm ⟨f, hfN⟩, ?_, hback⟩, rfl⟩
          refine ⟨(φ.edge.symm ⟨f, hfN⟩).2, ?_⟩
          show (φ.edge (φ.edge.symm ⟨f, hfN⟩)).1 ∈ T
          rw [hback]
          exact hf
      have hfinT := (hA.image φ.edge).image Subtype.val
      rwa [hEq] at hfinT
    · intro y hy
      have hyV : y ∈ N.graph.vertexSet := hy.1
      set x : M.graph.vertexSet := φ.vertex.symm ⟨y, hyV⟩ with hx_def
      have hxy : (φ.vertex x).1 = y := congrArg Subtype.val (φ.vertex.apply_symm_apply _)
      have hxint : x.1 ∈ M.internal := ⟨x.2, fun ht => hy.2 (hxy ▸ (φ.terminal x).1 ht)⟩
      have hsd : M.graph.selectedDegree (φ.preimageSet T) x.1 = N.graph.selectedDegree T y := by
        rw [← hxy]
        exact selectedDegree_preimageSet φ T x
      have h := hdeg x.1 hxint
      show P (N.graph.selectedDegree T y)
      rw [← hsd]
      exact h
  · rintro ⟨-, hfin, hdeg⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro e ⟨h, -⟩
      exact h
    · have hT' : (Subtype.val ⁻¹' T : Set N.graph.edgeSet).Finite :=
        Set.Finite.preimage Subtype.val_injective.injOn hfin
      have hA : (φ.edge ⁻¹' (Subtype.val ⁻¹' T : Set N.graph.edgeSet) :
          Set M.graph.edgeSet).Finite :=
        Set.Finite.preimage φ.edge.injective.injOn hT'
      refine (hA.image Subtype.val).subset ?_
      intro e he
      obtain ⟨h, hT''⟩ := he
      exact ⟨⟨e, h⟩, hT'', rfl⟩
    · intro x hx
      have hxV : x ∈ M.graph.vertexSet := hx.1
      have hx' : (φ.vertex ⟨x, hxV⟩).1 ∈ N.internal :=
        ⟨(φ.vertex ⟨x, hxV⟩).2, fun ht => hx.2 ((φ.terminal ⟨x, hxV⟩).2 ht)⟩
      have hsd : M.graph.selectedDegree (φ.preimageSet T) x =
          N.graph.selectedDegree T (φ.vertex ⟨x, hxV⟩).1 :=
        selectedDegree_preimageSet φ T ⟨x, hxV⟩
      show P (M.graph.selectedDegree (φ.preimageSet T) x)
      rw [hsd]
      exact hdeg _ hx'

/-- Degree-`k` states correspond along an incidence bijection, for `T ⊆ E(N)`. -/
theorem isDegreeState_preimage_iff (φ : IncBijection M N) (k : ℕ) {T : Set β'}
    (hT : T ⊆ E(N.graph)) :
    M.IsDegreeState k (φ.preimageSet T) ↔ N.IsDegreeState k T :=
  φ.isLocalDegreeState_preimage_iff (· = k) hT

/-- Matching states correspond along an incidence bijection, for `T ⊆ E(N)`. -/
theorem isMatchingState_preimage_iff (φ : IncBijection M N) {T : Set β'}
    (hT : T ⊆ E(N.graph)) :
    M.IsMatchingState (φ.preimageSet T) ↔ N.IsMatchingState T :=
  φ.isLocalDegreeState_preimage_iff (· ≤ 1) hT

/-- Perfect-matching states correspond along an incidence bijection, for `T ⊆ E(N)`. -/
theorem isPerfectMatchingState_preimage_iff (φ : IncBijection M N) {T : Set β'}
    (hT : T ⊆ E(N.graph)) :
    M.IsPerfectMatchingState (φ.preimageSet T) ↔ N.IsPerfectMatchingState T :=
  φ.isDegreeState_preimage_iff 1 hT

/-- Factor-two states correspond along an incidence bijection, for `T ⊆ E(N)`. -/
theorem isFactorTwoState_preimage_iff (φ : IncBijection M N) {T : Set β'}
    (hT : T ⊆ E(N.graph)) :
    M.IsFactorTwoState (φ.preimageSet T) ↔ N.IsFactorTwoState T :=
  φ.isDegreeState_preimage_iff 2 hT

/-- Path-cycle states correspond along an incidence bijection, for `T ⊆ E(N)`. -/
theorem isPathCycleState_preimage_iff (φ : IncBijection M N) {T : Set β'}
    (hT : T ⊆ E(N.graph)) :
    M.IsPathCycleState (φ.preimageSet T) ↔ N.IsPathCycleState T :=
  φ.isLocalDegreeState_preimage_iff (fun d => d = 0 ∨ d = 2) hT

end IncBijection

/-! ### Conversions between isomorphisms and incidence bijections -/

namespace Iso

variable {M : Multipole α β} {N : Multipole α' β'}

/-- A multipole isomorphism restricts to an incidence bijection of the actual vertices and edges. -/
def toIncBijection (f : Iso M N) : IncBijection M N where
  vertex := Equiv.subtypeEquiv f.graphIso.vertexEquiv (fun x => f.graphIso.vertex_mem_iff x)
  edge := Equiv.subtypeEquiv f.graphIso.edgeEquiv (fun e => f.graphIso.edge_mem_iff e)
  inc e x := (f.graphIso.toEmbedding.inc_iff e.1 x.1).symm
  terminal x := f.terminal_iff x.1

/-- The vertex of an isomorphism's incidence bijection is the vertex map of the isomorphism. -/
@[simp] theorem toIncBijection_vertex_val (f : Iso M N) (x : M.graph.vertexSet) :
    (f.toIncBijection.vertex x).1 = f.graphIso.vertexEquiv x.1 :=
  rfl

/-- The edge of an isomorphism's incidence bijection is the edge map of the isomorphism. -/
@[simp] theorem toIncBijection_edge_val (f : Iso M N) (e : M.graph.edgeSet) :
    (f.toIncBijection.edge e).1 = f.graphIso.edgeEquiv e.1 :=
  rfl

end Iso

namespace IncBijection

variable {M : Multipole α β} {N : Multipole α' β'}

/-- An incidence bijection extends to a multipole isomorphism when the ambient types are countable and
the complements of the vertex and edge sets are infinite. The extension of the vertex and edge maps
comes from `Graph.exists_equiv_extend`; it is not unique, so only nonemptiness is stated here. -/
theorem nonempty_iso [Countable α] [Countable β] [Countable α'] [Countable β']
    (φ : IncBijection M N) (hVc : (M.graph.vertexSet)ᶜ.Infinite) (hVc' : (N.graph.vertexSet)ᶜ.Infinite)
    (hEc : (M.graph.edgeSet)ᶜ.Infinite) (hEc' : (N.graph.edgeSet)ᶜ.Infinite) :
    Nonempty (Iso M N) := by
  classical
  obtain ⟨a', ha'⟩ := hVc'.nonempty
  obtain ⟨b', hb'⟩ := hEc'.nonempty
  let fV : α → α' := fun x => if h : x ∈ M.graph.vertexSet then (φ.vertex ⟨x, h⟩).1 else a'
  let fE : β → β' := fun e => if h : e ∈ M.graph.edgeSet then (φ.edge ⟨e, h⟩).1 else b'
  have hfV : ∀ x (h : x ∈ M.graph.vertexSet), fV x = (φ.vertex ⟨x, h⟩).1 := fun x h => dite_eq_left h
  have hfE : ∀ e (h : e ∈ M.graph.edgeSet), fE e = (φ.edge ⟨e, h⟩).1 := fun e h => dite_eq_left h
  have hVinj : Set.InjOn fV M.graph.vertexSet := by
    intro x hx y hy hxy
    rw [hfV x hx, hfV y hy] at hxy
    exact congrArg Subtype.val (φ.vertex.injective (Subtype.ext hxy))
  have hEinj : Set.InjOn fE M.graph.edgeSet := by
    intro e he f hf hef
    rw [hfE e he, hfE f hf] at hef
    exact congrArg Subtype.val (φ.edge.injective (Subtype.ext hef))
  have hVimg : fV '' M.graph.vertexSet = N.graph.vertexSet := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hfV x hx]
      exact (φ.vertex ⟨x, hx⟩).2
    · intro hy
      refine ⟨(φ.vertex.symm ⟨y, hy⟩).1, (φ.vertex.symm ⟨y, hy⟩).2, ?_⟩
      rw [hfV _ (φ.vertex.symm ⟨y, hy⟩).2]
      simp
  have hEimg : fE '' M.graph.edgeSet = N.graph.edgeSet := by
    ext y
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [hfE e he]
      exact (φ.edge ⟨e, he⟩).2
    · intro hy
      refine ⟨(φ.edge.symm ⟨y, hy⟩).1, (φ.edge.symm ⟨y, hy⟩).2, ?_⟩
      rw [hfE _ (φ.edge.symm ⟨y, hy⟩).2]
      simp
  obtain ⟨eV, hVext, hVmem⟩ := Graph.exists_equiv_extend fV hVinj hVimg hVc hVc'
  obtain ⟨eE, hEext, hEmem⟩ := Graph.exists_equiv_extend fE hEinj hEimg hEc hEc'
  have hVv : ∀ x (hx : x ∈ M.graph.vertexSet), eV x = (φ.vertex ⟨x, hx⟩).1 :=
    fun x hx => (hVext x hx).trans (hfV x hx)
  have hEv : ∀ e (he : e ∈ M.graph.edgeSet), eE e = (φ.edge ⟨e, he⟩).1 :=
    fun e he => (hEext e he).trans (hfE e he)
  have hlink : ∀ e x y, M.graph.IsLink e x y ↔ N.graph.IsLink (eE e) (eV x) (eV y) := by
    intro e x y
    constructor
    · intro h
      have he : e ∈ M.graph.edgeSet := h.edge_mem
      have hx : x ∈ M.graph.vertexSet := h.left_mem
      have hy : y ∈ M.graph.vertexSet := h.right_mem
      rw [hEv e he, hVv x hx, hVv y hy]
      exact (φ.isLink_iff ⟨e, he⟩ ⟨x, hx⟩ ⟨y, hy⟩).1 h
    · intro h
      have he : e ∈ M.graph.edgeSet := (hEmem e).2 h.edge_mem
      have hx : x ∈ M.graph.vertexSet := (hVmem x).2 h.left_mem
      have hy : y ∈ M.graph.vertexSet := (hVmem y).2 h.right_mem
      rw [hEv e he, hVv x hx, hVv y hy] at h
      exact (φ.isLink_iff ⟨e, he⟩ ⟨x, hx⟩ ⟨y, hy⟩).2 h
  have hterm : ∀ x, x ∈ M.terminals ↔ eV x ∈ N.terminals := by
    intro x
    by_cases hx : x ∈ M.graph.vertexSet
    · rw [hVv x hx]
      exact φ.terminal ⟨x, hx⟩
    · have hnot : eV x ∉ N.graph.vertexSet := fun hm => hx ((hVmem x).2 hm)
      exact ⟨fun ht => absurd (M.terminals_subset ht) hx,
        fun ht => absurd (N.terminals_subset ht) hnot⟩
  let graphIso : Graph.Iso M.graph N.graph :=
    { vertexEquiv := eV, edgeEquiv := eE, vertex_mem_iff := hVmem, edge_mem_iff := hEmem,
      isLink_iff := hlink }
  exact ⟨{ graphIso := graphIso, terminal_iff := hterm }⟩

/-- A chosen multipole isomorphism extending an incidence bijection (see `nonempty_iso`). -/
noncomputable def toIso [Countable α] [Countable β] [Countable α'] [Countable β']
    (φ : IncBijection M N) (hVc : (M.graph.vertexSet)ᶜ.Infinite) (hVc' : (N.graph.vertexSet)ᶜ.Infinite)
    (hEc : (M.graph.edgeSet)ᶜ.Infinite) (hEc' : (N.graph.edgeSet)ᶜ.Infinite) : Iso M N :=
  Classical.choice (nonempty_iso φ hVc hVc' hEc hEc')

end IncBijection

end Multipole

end Graph
