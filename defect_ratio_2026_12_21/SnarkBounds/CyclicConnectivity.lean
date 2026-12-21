module

public import SnarkBounds.Boundary
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

/-- Cyclic edge-connectivity at least `k`: a thin wrapper over the library notion
`SimpleGraph.CyclicallyAtLeast`, kept under this name because `PaperStatements.lean` states
results with it. The cut predicate and shores are `SimpleGraph.IsCyclicCut` and
`SimpleGraph.cyclicShore`. -/
def CyclicallyAtLeast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) : Prop :=
  SimpleGraph.CyclicallyAtLeast G k

/-- Exact cyclic edge-connectivity: a thin wrapper over `SimpleGraph.CyclicallyExactly`. -/
def CyclicallyExactly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) : Prop :=
  SimpleGraph.CyclicallyExactly G k

def CyclicallyExactlyThree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  CyclicallyExactly G 3

/-- A shore on at most two vertices cannot contain a cycle in a simple
graph. -/
theorem not_cyclicShore_of_card_le_two
    {V : Type*}
    (G : SimpleGraph V) (X : Finset V) (hcard : X.card <= 2) :
    ¬ cyclicShore G X := by
  unfold cyclicShore
  push Not
  intro v p hp
  have hlen : p.length <= Fintype.card (X : Set V) := by
    have hnodup := hp.support_nodup.length_le_card
    simpa [Walk.length_support] using hnodup
  have hsubtype : Fintype.card (X : Set V) = X.card := Fintype.card_coe X
  rw [hsubtype] at hlen
  have hthree := hp.three_le_length
  omega

/-- An explicit cycle in the induced graph certifies that the shore is
cyclic.  This is the standard transfer needed by concrete cut witnesses. -/
lemma cyclicShore_of_induced_cycle {V : Type*}
    (G : SimpleGraph V) (X : Finset V)
    {v : (X : Set V)} (p : (G.induce (X : Set V)).Walk v v)
    (hp : p.IsCycle) : cyclicShore G X := by
  intro hacyclic
  exact hacyclic p hp

/-- Build `IsCyclicCut` from one explicit induced cycle on each shore.  The
cycle base vertices also discharge both nonemptiness obligations. -/
lemma isCyclicCut_of_induced_cycles
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V)
    {v : (X : Set V)} (p : (G.induce (X : Set V)).Walk v v) (hp : p.IsCycle)
    {w : ((Finset.univ \ X : Finset V) : Set V)}
    (q : (G.induce ((Finset.univ \ X : Finset V) : Set V)).Walk w w)
    (hq : q.IsCycle) : IsCyclicCut G X := by
  refine ⟨⟨v.1, v.2⟩, ⟨w.1, w.2⟩,
    cyclicShore_of_induced_cycle G X p hp, ?_⟩
  exact cyclicShore_of_induced_cycle G (Finset.univ \ X) q hq

/-- Assemble exact cyclic connectivity from the independent lower-bound and
explicit witness interfaces. -/
lemma cyclicallyExactly_of_lower_of_witness
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat)
    (hlower : CyclicallyAtLeast G k) (X : Finset V)
    (hcut : IsCyclicCut G X) (hcard : (SimpleGraph.edgeBoundary G X).card = k) :
    CyclicallyExactly G k :=
  ⟨hlower, X, hcut, hcard⟩

theorem cyclicallyExactlyThree_eq_cyclicallyExactly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    CyclicallyExactlyThree G ↔ CyclicallyExactly G 3 :=
  Iff.rfl

/-- The image of a finite vertex set under an equivalence. -/
def mapFinsetEquiv {V W : Type*}
    (e : V ≃ W) (X : Finset V) : Finset W :=
  X.map e.toEmbedding

@[simp] lemma mem_mapFinsetEquiv {V W : Type*}
    (e : V ≃ W) (X : Finset V) (w : W) :
    w ∈ mapFinsetEquiv e X ↔ e.symm w ∈ X := by
  simp [mapFinsetEquiv]

@[simp] lemma mapFinsetEquiv_compl {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (X : Finset V) :
    mapFinsetEquiv e (Finset.univ \ X) =
      Finset.univ \ mapFinsetEquiv e X := by
  ext w
  simp

/-- Restrict a graph isomorphism to corresponding induced shores. -/
def inducedIsoOfIso {V W : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (X : Finset V) :
    G.induce (X : Set V) ≃g G'.induce (mapFinsetEquiv e.toEquiv X : Set W) where
  toEquiv :=
    { toFun := fun x => ⟨e x.1, by
          apply (mem_mapFinsetEquiv e.toEquiv X (e x.1)).2
          change e.symm (e x.1) ∈ X
          rw [e.symm_apply_apply]
          exact x.2⟩
      invFun := fun w => ⟨e.symm w.1,
        (mem_mapFinsetEquiv e.toEquiv X w.1).1 w.2⟩
      left_inv := by intro x; ext; simp
      right_inv := by intro w; ext; simp }
  map_rel_iff' := by
    intro x y
    exact e.map_adj_iff

lemma isAcyclic_iff_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : G.IsAcyclic ↔ G'.IsAcyclic := by
  constructor
  · intro h v c hc
    exact h (c.map e.symm.toHom) (hc.map e.symm.injective)
  · intro h v c hc
    exact h (c.map e.toHom) (hc.map e.injective)

lemma cyclicShore_mapFinsetEquiv_iff {V W : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (X : Finset V) :
    cyclicShore G X ↔ cyclicShore G' (mapFinsetEquiv e.toEquiv X) := by
  unfold cyclicShore
  exact not_congr (isAcyclic_iff_of_iso (inducedIsoOfIso e X))

def sym2EmbeddingOfEquiv {V W : Type*} (e : V ≃ W) : Sym2 V ↪ Sym2 W where
  toFun := Sym2.map e
  inj' := by
    intro q r h
    induction q using Sym2.ind with
    | _ a b =>
      induction r using Sym2.ind with
      | _ c d =>
        simp only [Sym2.map_mk] at h
        rcases Sym2.eq_iff.mp h with h | h
        · exact Sym2.eq_iff.mpr (Or.inl ⟨e.injective h.1, e.injective h.2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨e.injective h.1, e.injective h.2⟩)

/-- Graph isomorphisms map a shore boundary bijectively to the image-shore
boundary. -/
lemma boundary_mapFinsetEquiv {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G')
    (X : Finset V) :
    (SimpleGraph.edgeBoundary G X).map (sym2EmbeddingOfEquiv e.toEquiv) =
      SimpleGraph.edgeBoundary G' (mapFinsetEquiv e.toEquiv X) := by
  ext q
  induction q using Sym2.ind with
  | _ w z =>
      let u := e.symm w
      let v := e.symm z
      have hpair : s(w, z) = Sym2.map e s(u, v) := by
        simp [u, v]
      rw [hpair]
      simp only [Finset.mem_map, sym2EmbeddingOfEquiv]
      constructor
      · rintro ⟨q, hq, hmap⟩
        have hqeq : q = s(u, v) :=
          (sym2EmbeddingOfEquiv e.toEquiv).injective hmap
        subst q
        rcases Finset.mem_filter.mp hq with ⟨hedge, x, hx, y, hy, hxy⟩
        apply Finset.mem_filter.mpr
        refine ⟨?_, e x, ?_, e y, ?_, ?_⟩
        · simpa only [SimpleGraph.mem_edgeFinset] using
            (e.map_mem_edgeSet_iff.mpr
              (by simpa only [SimpleGraph.mem_edgeFinset] using hedge))
        · apply (mem_mapFinsetEquiv e.toEquiv X (e x)).2
          change e.symm (e x) ∈ X
          rw [e.symm_apply_apply]
          exact hx
        · intro hmem
          have hymem := (mem_mapFinsetEquiv e.toEquiv X (e y)).1 hmem
          have heq : e.symm (e y) = y := RelIso.symm_apply_apply e y
          exact hy (heq ▸ hymem)
        · simp [hxy]
      · intro hright
        rcases Finset.mem_filter.mp hright with ⟨hedge, x, hx, y, hy, hxy⟩
        refine ⟨s(u, v), ?_, rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨?_, e.symm x, ?_, e.symm y, ?_, ?_⟩
        · simpa only [SimpleGraph.mem_edgeFinset] using
            (e.map_mem_edgeSet_iff.mp
              (by simpa only [SimpleGraph.mem_edgeFinset] using hedge))
        · exact (mem_mapFinsetEquiv e.toEquiv X x).mp hx
        · exact fun h => hy ((mem_mapFinsetEquiv e.toEquiv X y).mpr h)
        · apply (sym2EmbeddingOfEquiv e.toEquiv).injective
          change Sym2.map e s(u, v) =
            Sym2.map e s(e.symm x, e.symm y)
          simpa only [Sym2.map_mk, e.apply_symm_apply] using hxy

lemma boundary_card_mapFinsetEquiv {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G')
    (X : Finset V) :
    (SimpleGraph.edgeBoundary G' (mapFinsetEquiv e.toEquiv X)).card = (SimpleGraph.edgeBoundary G X).card := by
  rw [← boundary_mapFinsetEquiv e X, Finset.card_map]

lemma isCyclicCut_mapFinsetEquiv_iff {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G')
    (X : Finset V) :
    IsCyclicCut G X ↔ IsCyclicCut G' (mapFinsetEquiv e.toEquiv X) := by
  constructor
  · rintro ⟨hX, hXc, hcyc, hcycc⟩
    refine ⟨?_, ?_, (cyclicShore_mapFinsetEquiv_iff e X).mp hcyc, ?_⟩
    · obtain ⟨x, hx⟩ := hX
      refine ⟨e x, (mem_mapFinsetEquiv e.toEquiv X (e x)).2 ?_⟩
      change e.symm (e x) ∈ X
      rw [e.symm_apply_apply]
      exact hx
    · rw [← mapFinsetEquiv_compl e.toEquiv X]
      obtain ⟨x, hx⟩ := hXc
      refine ⟨e x,
        (mem_mapFinsetEquiv e.toEquiv (Finset.univ \ X) (e x)).2 ?_⟩
      change e.symm (e x) ∈ Finset.univ \ X
      rw [e.symm_apply_apply]
      exact hx
    · rw [← mapFinsetEquiv_compl e.toEquiv X]
      exact (cyclicShore_mapFinsetEquiv_iff e (Finset.univ \ X)).mp hcycc
  · rintro ⟨hXm, hXmc, hcyc, hcycc⟩
    refine ⟨?_, ?_, (cyclicShore_mapFinsetEquiv_iff e X).mpr hcyc, ?_⟩
    · obtain ⟨w, hw⟩ := hXm
      exact ⟨e.symm w, (mem_mapFinsetEquiv e.toEquiv X w).1 hw⟩
    · rw [← mapFinsetEquiv_compl e.toEquiv X] at hXmc
      obtain ⟨w, hw⟩ := hXmc
      exact ⟨e.symm w,
        (mem_mapFinsetEquiv e.toEquiv (Finset.univ \ X) w).1 hw⟩
    · rw [← mapFinsetEquiv_compl e.toEquiv X] at hcycc
      exact (cyclicShore_mapFinsetEquiv_iff e (Finset.univ \ X)).mpr hcycc

/-- Cyclic connectivity exactly `k` is invariant under graph isomorphism. -/
theorem cyclicallyExactly_of_iso {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G') {k : Nat}
    (h : CyclicallyExactly G k) : CyclicallyExactly G' k := by
  rcases h with ⟨hlower, X, hcut, hcard⟩
  constructor
  · intro Y hY
    let X' := mapFinsetEquiv e.symm.toEquiv Y
    have hX' : IsCyclicCut G X' :=
      (isCyclicCut_mapFinsetEquiv_iff e.symm Y).mp hY
    have hl := hlower X' hX'
    change k ≤ (SimpleGraph.edgeBoundary G (mapFinsetEquiv e.symm.toEquiv Y)).card at hl
    rw [boundary_card_mapFinsetEquiv e.symm Y] at hl
    exact hl
  · refine ⟨mapFinsetEquiv e.toEquiv X,
      (isCyclicCut_mapFinsetEquiv_iff e X).mp hcut, ?_⟩
    rw [boundary_card_mapFinsetEquiv e X, hcard]

theorem cyclicallyExactly_iff_of_iso {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G') {k : Nat} :
    CyclicallyExactly G k ↔ CyclicallyExactly G' k :=
  ⟨cyclicallyExactly_of_iso e, cyclicallyExactly_of_iso e.symm⟩

/-- Cyclic connectivity exactly three is invariant under graph isomorphism. -/
theorem cyclicallyExactlyThree_of_iso {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G')
    (h : CyclicallyExactlyThree G) : CyclicallyExactlyThree G' :=
  cyclicallyExactly_of_iso e h

theorem cyclicallyExactlyThree_iff_of_iso {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G') :
    CyclicallyExactlyThree G ↔ CyclicallyExactlyThree G' :=
  cyclicallyExactly_iff_of_iso e

end SnarkBounds
