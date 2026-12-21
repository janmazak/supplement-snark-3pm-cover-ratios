module

public import Cubic.Multigraph.Regular
public import Cubic.Multigraph.State
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# CNF encodings for edge factors

Variables name edges.  Each vertex gets the subset clauses for its exact
selected degree: negative clauses forbid `k + 1` selected incident edges,
and positive clauses require a selected edge in every incident subset of
size `degree - k + 1`.  This uses combinations local to each vertex rather
than enumerating assignments to all graph edges.
-/

namespace Cubic.Sat

/-- A CNF literal on an edge variable: the edge is selected (`pos`) or not selected (`neg`). -/
inductive Literal (E : Type*) where
  | pos (edge : E)
  | neg (edge : E)
  deriving DecidableEq

/-- A clause is a finite set of literals, read as a disjunction. -/
abbrev Clause (E : Type*) := Finset (Literal E)

/-- A CNF formula is a finite set of clauses, read as a conjunction. -/
abbrev CNF (E : Type*) := Finset (Clause E)

/-- A literal holds under a selection of edges. -/
def Literal.holds {E : Type*} (selected : E → Prop) : Literal E → Prop
  | .pos e => selected e
  | .neg e => ¬ selected e

/-- A clause is satisfied when some literal in it holds. -/
def Clause.Satisfies {E : Type*} (selected : E → Prop) (c : Clause E) : Prop :=
  ∃ l ∈ c, l.holds selected

/-- A CNF formula is satisfied when every clause in it is satisfied. -/
def CNF.Satisfies {E : Type*} (selected : E → Prop) (F : CNF E) : Prop :=
  ∀ c ∈ F, c.Satisfies selected

/-- Negative clauses forbidding `k + 1` selected edges among the `incident` edges, so at most
    `k` are selected. -/
def atMostClauses {E : Type*} [DecidableEq E] (incident : Finset E) (k : Nat) :
    CNF E :=
  (incident.powersetCard (k + 1)).image fun s => s.image Literal.neg

/-- Positive clauses requiring at least `k` selected edges among the `incident` edges. If `k`
    exceeds the number of incident edges, the formula is the unsatisfiable clause set `{∅}`. -/
def atLeastClauses {E : Type*} [DecidableEq E] (incident : Finset E) (k : Nat) :
    CNF E :=
  if k ≤ incident.card then
    (incident.powersetCard (incident.card - k + 1)).image fun s => s.image Literal.pos
  else {∅}

/-- The CNF forcing exactly `k` selected edges among the `incident` edges. -/
def exactDegreeCNF {E : Type*} [DecidableEq E] (incident : Finset E) (k : Nat) :
    CNF E := atMostClauses incident k ∪ atLeastClauses incident k

/-- The number of incident edges that are selected. -/
def selectedCount {E : Type*} (incident : Finset E)
    (selected : E → Prop) [DecidablePred selected] : Nat :=
  (incident.filter selected).card

/-- A finite edge system specifies the incident edge variables at each
vertex.  It is shared by ordinary simple graphs and multipoles. -/
structure FactorSystem (V E : Type*) [DecidableEq E] where
  incident : V → Finset E

/-- The CNF forcing exactly `k` selected edges at every vertex of a factor system. -/
def FactorCNF {V E : Type*} [Fintype V] [DecidableEq E]
    (I : FactorSystem V E) (k : Nat) : CNF E :=
  Finset.univ.biUnion fun v => exactDegreeCNF (I.incident v) k

/-- The CNF forcing at most `k` selected edges at every vertex of a factor system. -/
def AtMostFactorCNF {V E : Type*} [Fintype V] [DecidableEq E]
    (I : FactorSystem V E) (k : Nat) : CNF E :=
  Finset.univ.biUnion fun v => atMostClauses (I.incident v) k

/-- A selection is a `k`-factor state if each vertex has exactly `k` selected incident edges. -/
def IsFactorState {V E : Type*} [DecidableEq E]
    (I : FactorSystem V E) (selected : E → Prop) [DecidablePred selected]
    (k : Nat) : Prop :=
  ∀ v, selectedCount (I.incident v) selected = k

/-- A selection has at most `k` selected incident edges at every vertex. -/
def IsDegreeLEState {V E : Type*} [DecidableEq E]
    (I : FactorSystem V E) (selected : E → Prop) [DecidablePred selected]
    (k : Nat) : Prop :=
  ∀ v, selectedCount (I.incident v) selected ≤ k

/-- The at-most clauses hold exactly when the selected count is at most `k`. -/
theorem satisfies_atMostClauses_iff {E : Type*} [DecidableEq E]
    (incident : Finset E) (k : Nat) (selected : E → Prop)
    [DecidablePred selected] :
    CNF.Satisfies selected (atMostClauses incident k) ↔
      selectedCount incident selected ≤ k := by
  classical
  unfold CNF.Satisfies atMostClauses
  unfold Clause.Satisfies selectedCount
  constructor
  · intro h
    by_contra hgt
    have hex := Finset.exists_subset_card_eq (s := incident.filter selected)
      (n := k + 1) (by omega)
    obtain ⟨s, hs, hcard⟩ := hex
    have hsinc : s ⊆ incident := fun x hx => (Finset.mem_filter.mp (hs hx)).1
    have hmem : s ∈ incident.powersetCard (k + 1) := by
      rw [Finset.mem_powersetCard]
      exact ⟨hsinc, hcard⟩
    have hcl : s.image Literal.neg ∈
        (incident.powersetCard (k + 1)).image (fun s => s.image Literal.neg) :=
      Finset.mem_image.mpr ⟨s, hmem, rfl⟩
    obtain ⟨l, hl, hholds⟩ := h (s.image Literal.neg) hcl
    obtain ⟨e, he, hle⟩ := Finset.mem_image.mp hl
    cases hle
    have hselected : selected e := (Finset.mem_filter.mp (hs he)).2
    exact hholds hselected
  · intro hbound c hc
    obtain ⟨s, hs, hsc⟩ := Finset.mem_image.mp hc
    subst c
    obtain ⟨hsinc, hcard⟩ := Finset.mem_powersetCard.mp hs
    by_contra hnone
    have hall : ∀ e ∈ s, selected e := by
      intro e he
      by_contra hn
      exact hnone ⟨Literal.neg e, Finset.mem_image.mpr ⟨e, he, rfl⟩, hn⟩
    have hssub : s ⊆ incident.filter selected := by
      intro e he
      exact Finset.mem_filter.mpr ⟨hsinc he, hall e he⟩
    have hle := Finset.card_le_card hssub
    omega

/-- The at-least clauses hold exactly when the selected count is at least `k`. -/
theorem satisfies_atLeastClauses_iff {E : Type*} [DecidableEq E]
    (incident : Finset E) (k : Nat) (selected : E → Prop)
    [DecidablePred selected] :
    CNF.Satisfies selected (atLeastClauses incident k) ↔
      k ≤ selectedCount incident selected := by
  classical
  unfold CNF.Satisfies atLeastClauses
  unfold Clause.Satisfies selectedCount
  by_cases hk : k ≤ incident.card
  · simp only [ite_eq_left hk]
    constructor
    · intro h
      by_contra hlt
      have hcard : (incident.filter selected).card < k := by omega
      have hcomp : (incident \ incident.filter selected).card =
          incident.card - (incident.filter selected).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      have hex := Finset.exists_subset_card_eq
        (s := incident \ incident.filter selected)
        (n := incident.card - k + 1) (by omega)
      obtain ⟨s, hs, hscard⟩ := hex
      have hsinc : s ⊆ incident := fun e he => (Finset.mem_sdiff.mp (hs he)).1
      have hmem : s ∈ incident.powersetCard (incident.card - k + 1) := by
        rw [Finset.mem_powersetCard]
        exact ⟨hsinc, hscard⟩
      have hcl : s.image Literal.pos ∈
          (incident.powersetCard (incident.card - k + 1)).image (fun s => s.image Literal.pos) :=
        Finset.mem_image.mpr ⟨s, hmem, rfl⟩
      have hsat := h (s.image Literal.pos) hcl
      obtain ⟨l, hl, hholds⟩ := hsat
      obtain ⟨e, he, hle⟩ := Finset.mem_image.mp hl
      cases hle
      have hnot : ¬ selected e := by
        intro hsel
        have heincident : e ∈ incident := (Finset.mem_sdiff.mp (hs he)).1
        exact (Finset.mem_sdiff.mp (hs he)).2
          (Finset.mem_filter.mpr ⟨heincident, hsel⟩)
      exact hnot hholds
    · intro hbound c hc
      obtain ⟨s, hs, hsc⟩ := Finset.mem_image.mp hc
      subst c
      obtain ⟨hsinc, hcard⟩ := Finset.mem_powersetCard.mp hs
      by_contra hnone
      have hdisj : Disjoint s (incident.filter selected) := by
        rw [Finset.disjoint_left]
        intro e heS heSel
        exact hnone ⟨Literal.pos e, Finset.mem_image.mpr ⟨e, heS, rfl⟩,
          (Finset.mem_filter.mp heSel).2⟩
      have hcardS : s.card ≤ (incident \ incident.filter selected).card := by
        apply Finset.card_le_card
        intro e he
        refine Finset.mem_sdiff.mpr ⟨hsinc he, ?_⟩
        intro hsel
        exact (Finset.disjoint_left.mp hdisj) he hsel
      have hcomp : (incident \ incident.filter selected).card =
          incident.card - (incident.filter selected).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      omega
  · simp only [ite_eq_right hk]
    constructor
    · intro h
      have hempty := h ∅ (Finset.mem_singleton_self ∅)
      change ∃ l ∈ (∅ : Clause E), Literal.holds selected l at hempty
      simp at hempty
    · intro h
      change k ≤ (incident.filter selected).card at h
      have hle : selectedCount incident selected ≤ incident.card := by
        unfold selectedCount
        exact Finset.card_le_card (Finset.filter_subset _ _)
      change (incident.filter selected).card ≤ incident.card at hle
      omega

/-- The exact-degree CNF holds exactly when the selected count equals `k`. -/
theorem satisfies_exactDegreeCNF_iff {E : Type*} [DecidableEq E]
    (incident : Finset E) (k : Nat) (selected : E → Prop)
    [DecidablePred selected] :
    CNF.Satisfies selected (exactDegreeCNF incident k) ↔
      selectedCount incident selected = k := by
  have hunion : CNF.Satisfies selected
      (atMostClauses incident k ∪ atLeastClauses incident k) ↔
      CNF.Satisfies selected (atMostClauses incident k) ∧
        CNF.Satisfies selected (atLeastClauses incident k) := by
    constructor
    · intro h
      constructor
      · intro c hc
        exact h c (Finset.mem_union.mpr (Or.inl hc))
      · intro c hc
        exact h c (Finset.mem_union.mpr (Or.inr hc))
    · rintro ⟨ha, hb⟩ c hc
      rcases Finset.mem_union.mp hc with hc | hc
      · exact ha c hc
      · exact hb c hc
  change CNF.Satisfies selected
    (atMostClauses incident k ∪ atLeastClauses incident k) ↔ _
  rw [hunion, satisfies_atMostClauses_iff, satisfies_atLeastClauses_iff]
  omega

/-- The factor CNF holds exactly for `k`-factor states of the factor system. -/
theorem satisfies_FactorCNF_iff {V E : Type*} [Fintype V] [DecidableEq E]
    (I : FactorSystem V E) (k : Nat) (selected : E → Prop)
    [DecidablePred selected] :
    CNF.Satisfies selected (FactorCNF I k) ↔ IsFactorState I selected k := by
  classical
  change (∀ c ∈ Finset.univ.biUnion (fun v => exactDegreeCNF (I.incident v) k),
      Clause.Satisfies selected c) ↔
    ∀ v, selectedCount (I.incident v) selected = k
  constructor
  · intro h v
    apply (satisfies_exactDegreeCNF_iff _ _ _).mp
    intro c hc
    exact h c (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hc⟩)
  · intro h c hc
    obtain ⟨v, _, hcv⟩ := Finset.mem_biUnion.mp hc
    exact (satisfies_exactDegreeCNF_iff _ _ _).mpr (h v) c hcv

/-- The at-most factor CNF holds exactly for selections with degree at most `k` everywhere. -/
theorem satisfies_AtMostFactorCNF_iff {V E : Type*} [Fintype V] [DecidableEq E]
    (I : FactorSystem V E) (k : Nat) (selected : E → Prop)
    [DecidablePred selected] :
    CNF.Satisfies selected (AtMostFactorCNF I k) ↔ IsDegreeLEState I selected k := by
  classical
  change (∀ c ∈ Finset.univ.biUnion (fun v => atMostClauses (I.incident v) k),
      Clause.Satisfies selected c) ↔
    ∀ v, selectedCount (I.incident v) selected ≤ k
  constructor
  · intro h v
    apply (satisfies_atMostClauses_iff _ _ _).mp
    intro c hc
    exact h c (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hc⟩)
  · intro h c hc
    obtain ⟨v, _, hcv⟩ := Finset.mem_biUnion.mp hc
    exact (satisfies_atMostClauses_iff _ _ _).mpr (h v) c hcv

/-! ## Simple graph instances -/

/-- Edge variables of a finite simple graph are the elements of its finite
edge set, so non-edges never appear as SAT variables. -/
abbrev GraphEdgeVar {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] := {e : Sym2 V // e ∈ G.edgeFinset}

/-- The edge variables of a simple graph incident with a vertex. -/
def simpleGraphFactorIncident {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset (GraphEdgeVar G) :=
  Finset.univ.filter fun e => v ∈ e.1

/-- The factor system of a finite simple graph, with one incidence set per vertex. -/
def simpleGraphFactorSystem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    FactorSystem V (GraphEdgeVar G) :=
  ⟨simpleGraphFactorIncident G⟩

/-- The CNF forcing exactly `k` selected edges at every vertex of a finite simple graph. -/
def simpleGraphFactorCNF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) : CNF (GraphEdgeVar G) :=
  FactorCNF (simpleGraphFactorSystem G) k

/-- A selection of edges of a simple graph is a `k`-factor state. -/
def SimpleGraphIsKFactorState {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (selected : GraphEdgeVar G → Prop)
    [DecidablePred selected] (k : Nat) : Prop :=
  IsFactorState (simpleGraphFactorSystem G) selected k

/-- The simple-graph factor CNF holds exactly for `k`-factor states. -/
theorem satisfies_simpleGraphFactorCNF_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat)
    (selected : GraphEdgeVar G → Prop) [DecidablePred selected] :
    CNF.Satisfies selected (simpleGraphFactorCNF G k) ↔
      SimpleGraphIsKFactorState G selected k :=
  satisfies_FactorCNF_iff (simpleGraphFactorSystem G) k selected

/-- The CNF for a matching of a finite simple graph: at most one selected edge per vertex. -/
def simpleGraphMatchingCNF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : CNF (GraphEdgeVar G) :=
  AtMostFactorCNF (simpleGraphFactorSystem G) 1

/-- The matching CNF holds exactly when every vertex has selected degree at most one. -/
theorem satisfies_simpleGraphMatchingCNF_iff {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (selected : GraphEdgeVar G → Prop) [DecidablePred selected] :
    CNF.Satisfies selected (simpleGraphMatchingCNF G) ↔
      IsDegreeLEState (simpleGraphFactorSystem G) selected 1 :=
  satisfies_AtMostFactorCNF_iff (simpleGraphFactorSystem G) 1 selected

/-- CNF for a perfect matching (a spanning 1-factor) of a finite simple
graph. -/
def simpleGraphPerfectMatchingCNF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : CNF (GraphEdgeVar G) :=
  simpleGraphFactorCNF G 1

/-- CNF for a spanning 2-factor of a finite simple graph. -/
def simpleGraphTwoFactorCNF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : CNF (GraphEdgeVar G) :=
  simpleGraphFactorCNF G 2

/-- The perfect-matching CNF holds exactly for 1-factor states. -/
theorem satisfies_simpleGraphPerfectMatchingCNF_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (selected : GraphEdgeVar G → Prop) [DecidablePred selected] :
    CNF.Satisfies selected (simpleGraphPerfectMatchingCNF G) ↔
      SimpleGraphIsKFactorState G selected 1 := by
  exact satisfies_simpleGraphFactorCNF_iff G 1 selected

/-- The two-factor CNF holds exactly for 2-factor states. -/
theorem satisfies_simpleGraphTwoFactorCNF_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (selected : GraphEdgeVar G → Prop) [DecidablePred selected] :
    CNF.Satisfies selected (simpleGraphTwoFactorCNF G) ↔
      SimpleGraphIsKFactorState G selected 2 := by
  exact satisfies_simpleGraphFactorCNF_iff G 2 selected

/-- The selected-edge state induced by a spanning subgraph of degree `k`
has exact degree `k` at every vertex. This bridges the common graph predicate
`H ≤ G` with per-vertex selected-edge counts, for use with `FactorCNF`. -/
theorem simpleGraphFactorState_of_subgraph_degree
    {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (k : Nat) (hdegree : ∀ v, H.degree v = k) :
    SimpleGraphIsKFactorState G (fun e => e.1 ∈ H.edgeSet) k := by
  classical
  intro v
  let edgeVal : GraphEdgeVar G ↪ Sym2 V :=
    ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
  have hmap :
      ((simpleGraphFactorIncident G v).filter (fun e => e.1 ∈ H.edgeSet)).map edgeVal =
        H.incidenceFinset v := by
    ext e
    rw [Finset.mem_map]
    constructor
    · rintro ⟨e', he', rfl⟩
      rcases Finset.mem_filter.mp he' with ⟨hincident, hselected⟩
      have hincident' : v ∈ e'.1 := by
        simpa [simpleGraphFactorIncident] using hincident
      have hHedge : e'.1 ∈ H.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset]
        exact hselected
      rw [H.incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨hHedge, hincident'⟩
    · intro he
      rw [H.incidenceFinset_eq_filter] at he
      rcases Finset.mem_filter.mp he with ⟨hHedge, hincident⟩
      have hGedge : e ∈ G.edgeFinset :=
        Finset.mem_of_subset (SimpleGraph.edgeFinset_mono hHG) hHedge
      refine ⟨⟨e, hGedge⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · simpa [simpleGraphFactorIncident] using hincident
      · exact SimpleGraph.mem_edgeFinset.mp hHedge
  change ((simpleGraphFactorIncident G v).filter
    (fun e => e.1 ∈ H.edgeSet)).card = k
  rw [← Finset.card_map edgeVal, hmap, H.card_incidenceFinset_eq_degree, hdegree]

/-! ## Multipole instances

A multipole `M : Graph.Multipole α β` is encoded over its finite edge variables, the edges of its
graph, and constrained at its internal vertices. A selection of variables is read back as the edge
set `selectedEdgeSet M sel`, on which the `Graph.Multipole` state predicates are stated. Terminal
vertices are unconstrained, so only `M.internal` carries factor clauses. -/

section MultipoleSelection

variable {α β : Type*}

/-- Edge variables of a multipole: the edges of its graph, terminal edges included. -/
abbrev MultipoleEdgeVar (M : Graph.Multipole α β) := {e : β // e ∈ M.graph.edgeSet}

/-- The edge set of a selection of multipole edge variables. -/
def selectedEdgeSet (M : Graph.Multipole α β) (sel : MultipoleEdgeVar M → Prop) : Set β :=
  {e | ∃ he : e ∈ M.graph.edgeSet, sel ⟨e, he⟩}

/-- Membership in the selected edge set, unfolded. -/
theorem mem_selectedEdgeSet_iff (M : Graph.Multipole α β) (sel : MultipoleEdgeVar M → Prop)
    (e : β) : e ∈ selectedEdgeSet M sel ↔ ∃ he : e ∈ M.graph.edgeSet, sel ⟨e, he⟩ :=
  Iff.rfl

/-- A selected edge set consists of edges of the multipole. -/
theorem selectedEdgeSet_subset (M : Graph.Multipole α β) (sel : MultipoleEdgeVar M → Prop) :
    selectedEdgeSet M sel ⊆ M.graph.edgeSet := by
  intro e h
  obtain ⟨he, -⟩ := (mem_selectedEdgeSet_iff M sel e).mp h
  exact he

/-- A selected edge set of a multipole is finite when its edge support is. -/
theorem selectedEdgeSet_finite (M : Graph.Multipole α β) [Finite M.graph.edgeSet]
    (sel : MultipoleEdgeVar M → Prop) : (selectedEdgeSet M sel).Finite :=
  (Set.toFinite M.graph.edgeSet).subset (selectedEdgeSet_subset M sel)

/-- Selected incidences of a vertex in the multipole and in its edge subtype agree. -/
private def selectedIncidenceEquiv (M : Graph.Multipole α β) (sel : MultipoleEdgeVar M → Prop)
    (x : α) : {e : β // M.graph.Inc e x ∧ e ∈ selectedEdgeSet M sel} ≃
      {e : MultipoleEdgeVar M // M.graph.Inc e.1 x ∧ sel e} where
  toFun e := ⟨⟨e.1, ((mem_selectedEdgeSet_iff M sel e.1).mp e.2.2).choose⟩, e.2.1,
    ((mem_selectedEdgeSet_iff M sel e.1).mp e.2.2).choose_spec⟩
  invFun e := ⟨e.1.1, e.2.1, (mem_selectedEdgeSet_iff M sel _).mpr ⟨e.1.2, e.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In a loopless multipole no edge is a loop, so the loop part of the selected degree vanishes. -/
private theorem natCard_selected_loops_eq_zero (M : Graph.Multipole α β) [M.graph.Loopless]
    (S : Set β) (x : α) : Nat.card {e : β // M.graph.IsLoopAt e x ∧ e ∈ S} = 0 := by
  have : IsEmpty {e : β // M.graph.IsLoopAt e x ∧ e ∈ S} :=
    ⟨fun e => Graph.not_isLoopAt M.graph e.1 x e.2.1⟩
  exact Nat.card_of_isEmpty

end MultipoleSelection

section MultipoleCNF

open scoped Classical

variable {α β : Type*}

/-- The edge variables incident with an internal vertex `v`. The enumeration is over the edge support
`E(M.graph)`, so only edges of the multipole are variables; names absent from the graph are never
enumerated. -/
noncomputable def multipoleFactorIncident (M : Graph.Multipole α β) [Fintype M.graph.edgeSet]
    (v : M.internal) : Finset (MultipoleEdgeVar M) :=
  Finset.univ.filter fun e => M.graph.Inc e.1 v.1

/-- The factor system of a multipole, with one incidence set per internal vertex. -/
noncomputable def multipoleFactorSystem (M : Graph.Multipole α β) [Fintype M.graph.edgeSet] :
    FactorSystem M.internal (MultipoleEdgeVar M) :=
  ⟨multipoleFactorIncident M⟩

/-- The CNF forcing exactly `k` selected edges at every internal vertex of a multipole. -/
noncomputable def multipoleFactorCNF (M : Graph.Multipole α β) [Fintype M.internal]
    [Fintype M.graph.edgeSet] (k : Nat) : CNF (MultipoleEdgeVar M) :=
  FactorCNF (multipoleFactorSystem M) k

/-- The CNF for a matching of a multipole: at most one selected edge per internal vertex. -/
noncomputable def multipoleMatchingCNF (M : Graph.Multipole α β) [Fintype M.internal]
    [Fintype M.graph.edgeSet] : CNF (MultipoleEdgeVar M) :=
  AtMostFactorCNF (multipoleFactorSystem M) 1

/-- The CNF for a perfect matching of a multipole: exactly one selected edge per internal vertex. -/
noncomputable def multipolePerfectMatchingCNF (M : Graph.Multipole α β) [Fintype M.internal]
    [Fintype M.graph.edgeSet] : CNF (MultipoleEdgeVar M) :=
  multipoleFactorCNF M 1

/-- The CNF for a two-factor of a multipole: exactly two selected edges per internal vertex. -/
noncomputable def multipoleTwoFactorCNF (M : Graph.Multipole α β) [Fintype M.internal]
    [Fintype M.graph.edgeSet] : CNF (MultipoleEdgeVar M) :=
  multipoleFactorCNF M 2

/-- The multipole factor CNF holds exactly when every internal vertex has the required number of
selected incident edge variables. -/
theorem satisfies_multipoleFactorCNF_iff (M : Graph.Multipole α β) [Fintype M.internal]
    [Fintype M.graph.edgeSet] (k : Nat) (sel : MultipoleEdgeVar M → Prop) :
    CNF.Satisfies sel (multipoleFactorCNF M k) ↔
      IsFactorState (multipoleFactorSystem M) sel k :=
  satisfies_FactorCNF_iff (multipoleFactorSystem M) k sel

/-- For a loopless multipole, the selected incidences at an internal vertex are exactly its selected
degree, under the identification of selected edges with selected edge variables. Loops are excluded
because a selected loop is counted once among incident edge names but twice by `selectedDegree`. -/
theorem selectedMultipoleCount_eq_selectedDegree (M : Graph.Multipole α β) [M.graph.Loopless]
    [Fintype M.graph.edgeSet] (sel : MultipoleEdgeVar M → Prop) (v : M.internal) :
    selectedCount (multipoleFactorIncident M v) sel =
      M.selectedDegree (selectedEdgeSet M sel) v.1 := by
  have hcard : ((multipoleFactorIncident M v).filter sel).card =
      Nat.card {e : MultipoleEdgeVar M // M.graph.Inc e.1 v.1 ∧ sel e} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    unfold multipoleFactorIncident
    rw [Finset.filter_filter]
  unfold selectedCount Graph.Multipole.selectedDegree Graph.selectedDegree
  rw [hcard, ← Nat.card_congr (selectedIncidenceEquiv M sel v.1),
    natCard_selected_loops_eq_zero M _ v.1, add_zero]

/-- The multipole factor CNF holds exactly for `k`-degree states of a loopless multipole. -/
theorem satisfies_multipoleFactorCNF_iff_selectedDegree (M : Graph.Multipole α β)
    [M.graph.Loopless] [Fintype M.internal] [Fintype M.graph.edgeSet] (k : Nat)
    (sel : MultipoleEdgeVar M → Prop) :
    CNF.Satisfies sel (multipoleFactorCNF M k) ↔
      M.IsDegreeState k (selectedEdgeSet M sel) := by
  rw [satisfies_multipoleFactorCNF_iff]
  constructor
  · intro h
    refine ⟨selectedEdgeSet_subset M sel, selectedEdgeSet_finite M sel, fun x hx => ?_⟩
    have hv : selectedCount (multipoleFactorIncident M ⟨x, hx⟩) sel = k := h ⟨x, hx⟩
    rwa [selectedMultipoleCount_eq_selectedDegree] at hv
  · rintro ⟨-, -, hdeg⟩ v
    show selectedCount (multipoleFactorIncident M v) sel = k
    rw [selectedMultipoleCount_eq_selectedDegree]
    exact hdeg v.1 v.2

/-- The multipole matching CNF holds exactly for matching states of a loopless multipole. -/
theorem satisfies_multipoleMatchingCNF_iff_matchingState (M : Graph.Multipole α β)
    [M.graph.Loopless] [Fintype M.internal] [Fintype M.graph.edgeSet]
    (sel : MultipoleEdgeVar M → Prop) :
    CNF.Satisfies sel (multipoleMatchingCNF M) ↔
      M.IsMatchingState (selectedEdgeSet M sel) := by
  change CNF.Satisfies sel (AtMostFactorCNF (multipoleFactorSystem M) 1) ↔ _
  rw [satisfies_AtMostFactorCNF_iff]
  constructor
  · intro hle
    refine ⟨selectedEdgeSet_subset M sel, selectedEdgeSet_finite M sel, fun x hx => ?_⟩
    have hv : selectedCount (multipoleFactorIncident M ⟨x, hx⟩) sel ≤ 1 := hle ⟨x, hx⟩
    rwa [selectedMultipoleCount_eq_selectedDegree] at hv
  · rintro ⟨-, -, hmatch⟩ v
    show selectedCount (multipoleFactorIncident M v) sel ≤ 1
    rw [selectedMultipoleCount_eq_selectedDegree]
    exact hmatch v.1 v.2

/-- The multipole perfect-matching CNF holds exactly for perfect-matching states of a loopless
multipole. -/
theorem satisfies_multipolePerfectMatchingCNF_iff (M : Graph.Multipole α β) [M.graph.Loopless]
    [Fintype M.internal] [Fintype M.graph.edgeSet] (sel : MultipoleEdgeVar M → Prop) :
    CNF.Satisfies sel (multipolePerfectMatchingCNF M) ↔
      M.IsPerfectMatchingState (selectedEdgeSet M sel) :=
  satisfies_multipoleFactorCNF_iff_selectedDegree M 1 sel

/-- The multipole two-factor CNF holds exactly for two-factor states of a loopless multipole. -/
theorem satisfies_multipoleTwoFactorCNF_iff (M : Graph.Multipole α β) [M.graph.Loopless]
    [Fintype M.internal] [Fintype M.graph.edgeSet] (sel : MultipoleEdgeVar M → Prop) :
    CNF.Satisfies sel (multipoleTwoFactorCNF M) ↔
      M.IsFactorTwoState (selectedEdgeSet M sel) :=
  satisfies_multipoleFactorCNF_iff_selectedDegree M 2 sel

end MultipoleCNF

end Cubic.Sat
