module

public import SnarkBounds.PetersenExpansion
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

lemma perfectMatching_incident_exists_unique
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (N : Cubic.Matching.PerfectMatchingEdges H) (v : V) :
    ∃! e : SimpleGraph.incident H v, e.1 ∈ N.val := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp (N.property.2 v)
  have heFilter : e ∈ N.val.filter (fun q => v ∈ q) := by
    rw [he]
    simp
  have heGraph : e ∈ H.edgeFinset := N.property.1 (Finset.mem_filter.mp heFilter).1
  let ei : SimpleGraph.incident H v := ⟨e, by
    exact Finset.mem_filter.mpr ⟨heGraph, (Finset.mem_filter.mp heFilter).2⟩⟩
  refine ⟨ei, (Finset.mem_filter.mp heFilter).1, ?_⟩
  intro f hf
  apply Subtype.ext
  have hfFilter : f.1 ∈ N.val.filter (fun q => v ∈ q) :=
    Finset.mem_filter.mpr ⟨hf, (Finset.mem_filter.mp f.2).2⟩
  rw [he] at heFilter hfFilter
  have hfe : f.1 = e := Finset.mem_singleton.mp hfFilter
  exact hfe.trans rfl

noncomputable def perfectMatchingIncident
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (N : Cubic.Matching.PerfectMatchingEdges H) (v : V) : SimpleGraph.incident H v :=
  Classical.choose (perfectMatching_incident_exists_unique H N v)

lemma perfectMatchingIncident_mem
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (N : Cubic.Matching.PerfectMatchingEdges H) (v : V) :
    (perfectMatchingIncident H N v).1 ∈ N.val :=
  (Classical.choose_spec (perfectMatching_incident_exists_unique H N v)).1

lemma perfectMatchingIncident_unique
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (N : Cubic.Matching.PerfectMatchingEdges H) (v : V) (e : SimpleGraph.incident H v)
    (he : e.1 ∈ N.val) : e = perfectMatchingIncident H N v := by
  exact (Classical.choose_spec
    (perfectMatching_incident_exists_unique H N v)).2 e he

lemma base_mem_expansionEdge_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (wS : {x : V // x ∉ S})
    (e : {q : Sym2 V // q ∈ H.edgeFinset}) :
    PetersenExpansionVertex.base wS ∈ expansionEdge H S pi e ↔ wS.1 ∈ e.1 := by
  classical
  simp only [expansionEdge]
  let a := Classical.choose (sym2_exists e.1)
  let hb := Classical.choose_spec (sym2_exists e.1)
  let b := Classical.choose hb
  have hab : e.1 = s(a, b) := Classical.choose_spec hb
  have he : s(a, b) ∈ H.edgeFinset := by
    rw [← hab]
    exact e.2
  change PetersenExpansionVertex.base wS ∈
    s(attachAt H S pi b ⟨a, by rwa [Sym2.eq_swap]⟩,
      attachAt H S pi a ⟨b, he⟩) ↔ _
  rw [hab, Sym2.mem_iff, Sym2.mem_iff]
  by_cases ha : a ∈ S
  · by_cases hbmem : b ∈ S
    · simp [attachAt, ha, hbmem]
      exact ⟨fun h => wS.2 (by rw [h]; exact ha),
        fun h => wS.2 (by rw [h]; exact hbmem)⟩
    · simp [attachAt, ha, hbmem]
      constructor
      · intro h
        exact Or.inr (congrArg Subtype.val h)
      · rintro (h | h)
        · exact (wS.2 (by rw [h]; exact ha)).elim
        · apply Subtype.ext
          exact h
  · by_cases hbmem : b ∈ S
    · simp [attachAt, ha, hbmem]
      constructor
      · intro h
        exact Or.inl (congrArg Subtype.val h)
      · rintro (h | h)
        · apply Subtype.ext
          exact h
        · exact (wS.2 (by rw [h]; exact hbmem)).elim
    · simp [attachAt, ha, hbmem]
      constructor
      · rintro (h | h)
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
      · rintro (h | h)
        · left
          apply Subtype.ext
          exact h
        · right
          apply Subtype.ext
          exact h

lemma pole_mem_expansionEdge_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (u : Fin 9)
    (e : {q : Sym2 V // q ∈ H.edgeFinset}) :
    PetersenExpansionVertex.pole vS u ∈ expansionEdge H S pi e ↔
      ∃ hv : vS.1 ∈ e.1,
        u = poleTerminal (pi vS
          ⟨e.1, Finset.mem_filter.mpr ⟨e.2, hv⟩⟩) := by
  classical
  simp only [expansionEdge]
  let a := Classical.choose (sym2_exists e.1)
  let hb := Classical.choose_spec (sym2_exists e.1)
  let b := Classical.choose hb
  have hab : e.1 = s(a, b) := Classical.choose_spec hb
  have he : s(a, b) ∈ H.edgeFinset := by
    rw [← hab]
    exact e.2
  change PetersenExpansionVertex.pole vS u ∈
    s(attachAt H S pi b ⟨a, by rwa [Sym2.eq_swap]⟩,
      attachAt H S pi a ⟨b, he⟩) ↔ _
  rw [Sym2.mem_iff]
  constructor
  · intro h
    rcases h with h | h
    · by_cases ha : a ∈ S
      · rw [attachAt_of_mem H S pi ha] at h
        have hvS : vS = ⟨a, ha⟩ := (PetersenExpansionVertex.pole.inj h).1
        have hu := (PetersenExpansionVertex.pole.inj h).2
        subst vS
        have hv : a ∈ e.1 := by rw [hab]; simp
        let iE : SimpleGraph.incident H a :=
          ⟨e.1, Finset.mem_filter.mpr ⟨e.2, hv⟩⟩
        let iab : SimpleGraph.incident H a :=
          ⟨s(a, b), Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_left _ _⟩⟩
        change u = poleTerminal (pi ⟨a, ha⟩ iab) at hu
        have hi : iab = iE := by
          apply Subtype.ext
          exact hab.symm
        refine ⟨hv, ?_⟩
        change u = poleTerminal (pi ⟨a, ha⟩ iE)
        rw [← hi]
        exact hu
      · rw [attachAt_of_notMem H S pi ha] at h
        cases h
    · by_cases hbmem : b ∈ S
      · rw [attachAt_of_mem H S pi hbmem] at h
        have hvS : vS = ⟨b, hbmem⟩ := (PetersenExpansionVertex.pole.inj h).1
        have hu := (PetersenExpansionVertex.pole.inj h).2
        subst vS
        have hv : b ∈ e.1 := by rw [hab]; simp
        let iE : SimpleGraph.incident H b :=
          ⟨e.1, Finset.mem_filter.mpr ⟨e.2, hv⟩⟩
        let iba : SimpleGraph.incident H b :=
          ⟨s(b, a), Finset.mem_filter.mpr
            ⟨by rwa [Sym2.eq_swap], Sym2.mem_mk_left _ _⟩⟩
        change u = poleTerminal (pi ⟨b, hbmem⟩ iba) at hu
        have hi : iba = iE := by
          apply Subtype.ext
          exact (Sym2.eq_swap).trans hab.symm
        refine ⟨hv, ?_⟩
        change u = poleTerminal (pi ⟨b, hbmem⟩ iE)
        rw [← hi]
        exact hu
      · rw [attachAt_of_notMem H S pi hbmem] at h
        cases h
  · rintro ⟨hv, hu⟩
    have hv' : vS.1 ∈ s(a, b) := by
      rw [← hab]
      exact hv
    rw [Sym2.mem_iff] at hv'
    rcases hv' with hva | hvb
    · have ha : a ∈ S := hva ▸ vS.2
      left
      have hvSeq : vS = ⟨a, ha⟩ := Subtype.ext hva
      subst vS
      let iE : SimpleGraph.incident H a :=
        ⟨e.1, Finset.mem_filter.mpr ⟨e.2, by exact hv⟩⟩
      let iab : SimpleGraph.incident H a := incidentEdge H a b he
      have hi : iE = iab := by
        apply Subtype.ext
        exact hab
      have hu' : u = poleTerminal (pi ⟨a, ha⟩ iab) := by
        rw [← hi]
        exact hu
      simpa [attachAt, ha] using
        (congrArg (PetersenExpansionVertex.pole ⟨a, ha⟩) hu')
    · have hbmem : b ∈ S := hvb ▸ vS.2
      right
      have hvSeq : vS = ⟨b, hbmem⟩ := Subtype.ext hvb
      subst vS
      let iE : SimpleGraph.incident H b :=
        ⟨e.1, Finset.mem_filter.mpr ⟨e.2, by exact hv⟩⟩
      let iba : SimpleGraph.incident H b :=
        incidentEdge H b a (by rwa [Sym2.eq_swap])
      have hi : iE = iba := by
        apply Subtype.ext
        exact hab.trans Sym2.eq_swap
      have hu' : u = poleTerminal (pi ⟨b, hbmem⟩ iba) := by
        rw [← hi]
        exact hu
      simpa [attachAt, hbmem] using
        (congrArg (PetersenExpansionVertex.pole ⟨b, hbmem⟩) hu')

noncomputable def expansionMatchingTerminal
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) (vS : {x : V // x ∈ S}) : Fin 3 :=
  pi vS (perfectMatchingIncident H N vS.1)

noncomputable def expandedOuterMatchingEdges
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) : Finset (Sym2 (PetersenExpansionVertex S)) :=
  N.val.attach.image (fun e =>
    expansionEdge H S pi ⟨e.1, N.property.1 e.2⟩)

noncomputable def expandedInternalMatchingEdges
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) : Finset (Sym2 (PetersenExpansionVertex S)) :=
  Finset.univ.biUnion fun vS : {x : V // x ∈ S} =>
    (oneTerminalPoleMatching (expansionMatchingTerminal H S pi N vS)).edges.toFinset.image
      (poleEdgeEmbedding vS)

noncomputable def expandedPerfectMatchingEdges
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) : Finset (Sym2 (PetersenExpansionVertex S)) :=
  expandedOuterMatchingEdges H S pi N ∪ expandedInternalMatchingEdges H S pi N

lemma expandedOuterMatchingEdges_subset
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) :
    expandedOuterMatchingEdges H S pi N ⊆ (petersenExpansion H S pi).edgeFinset := by
  intro q hq
  obtain ⟨e, _he, rfl⟩ := Finset.mem_image.mp hq
  exact expansionEdge_mem H S pi ⟨e.1, N.property.1 e.2⟩

lemma expandedInternalMatchingEdges_subset
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) :
    expandedInternalMatchingEdges H S pi N ⊆ (petersenExpansion H S pi).edgeFinset := by
  intro q hq
  obtain ⟨vS, _hvS, hq⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
  apply poleEdgeEmbedding_mem H S pi vS e
  exact oneTerminalPoleMatching_edges_subset _ he

lemma expandedPerfectMatchingEdges_subset
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) :
    expandedPerfectMatchingEdges H S pi N ⊆ (petersenExpansion H S pi).edgeFinset := by
  exact Finset.union_subset
    (expandedOuterMatchingEdges_subset H S pi N)
    (expandedInternalMatchingEdges_subset H S pi N)

lemma base_not_mem_poleEdgeEmbedding
    {V : Type*} {S : Finset V} (wS : {x : V // x ∉ S})
    (vS : {x : V // x ∈ S}) (e : Sym2 (Fin 9)) :
    PetersenExpansionVertex.base wS ∉ poleEdgeEmbedding vS e := by
  induction e using Sym2.ind with
  | _ a b => simp [poleEdgeEmbedding, Sym2.mem_iff]

lemma pole_mem_poleEdgeEmbedding_iff
    {V : Type*} {S : Finset V} (vS : {x : V // x ∈ S}) (u : Fin 9)
    (wS : {x : V // x ∈ S}) (e : Sym2 (Fin 9)) :
    PetersenExpansionVertex.pole vS u ∈ poleEdgeEmbedding wS e ↔
      vS = wS ∧ u ∈ e := by
  induction e using Sym2.ind with
  | _ a b =>
      simp only [poleEdgeEmbedding, Sym2.map_mk, Sym2.mem_iff]
      constructor
      · rintro (h | h)
        · exact ⟨(PetersenExpansionVertex.pole.inj h).1,
            Or.inl (PetersenExpansionVertex.pole.inj h).2⟩
        · exact ⟨(PetersenExpansionVertex.pole.inj h).1,
            Or.inr (PetersenExpansionVertex.pole.inj h).2⟩
      · rintro ⟨rfl, h | h⟩
        · exact Or.inl (congrArg (PetersenExpansionVertex.pole vS) h)
        · exact Or.inr (congrArg (PetersenExpansionVertex.pole vS) h)

lemma expansionEdge_ne_poleEdgeEmbedding
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (e : {q : Sym2 V // q ∈ H.edgeFinset})
    (vS : {x : V // x ∈ S}) (f : Sym2 (Fin 9)) :
    expansionEdge H S pi e ≠ poleEdgeEmbedding vS f := by
  intro h
  have horigin := expansionEdge_origin H S pi e
  rw [h] at horigin
  induction f using Sym2.ind with
  | _ a b =>
      simp only [poleEdgeEmbedding, Sym2.map_mk,
        expansionOrigin] at horigin
      have hdiag : e.1 = s(vS.1, vS.1) := horigin.symm
      have hedge := e.2
      rw [hdiag, SimpleGraph.mem_edgeFinset] at hedge
      exact hedge.ne rfl

lemma expanded_matching_outer_internal_disjoint
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) :
    Disjoint (expandedOuterMatchingEdges H S pi N)
      (expandedInternalMatchingEdges H S pi N) := by
  rw [Finset.disjoint_left]
  intro q hqOuter hqInternal
  obtain ⟨e, _he, rfl⟩ := Finset.mem_image.mp hqOuter
  obtain ⟨vS, _hvS, hqInternal⟩ := Finset.mem_biUnion.mp hqInternal
  obtain ⟨f, _hf, hEq⟩ := Finset.mem_image.mp hqInternal
  exact expansionEdge_ne_poleEdgeEmbedding H S pi
    ⟨e.1, N.property.1 e.2⟩ vS f hEq.symm

lemma expandedOuterMatchingEdges_incident_base
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) (wS : {x : V // x ∉ S}) :
    ((expandedOuterMatchingEdges H S pi N).filter
      (fun q => PetersenExpansionVertex.base wS ∈ q)).card = 1 := by
  classical
  let i0 := perfectMatchingIncident H N wS.1
  let e0 : {q : Sym2 V // q ∈ H.edgeFinset} :=
    ⟨i0.1, (Finset.mem_filter.mp i0.2).1⟩
  let q0 := expansionEdge H S pi e0
  have hfilter : (expandedOuterMatchingEdges H S pi N).filter
      (fun q => PetersenExpansionVertex.base wS ∈ q) = {q0} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hwq⟩
      obtain ⟨e, _he, rfl⟩ := Finset.mem_image.mp hq
      have hw : wS.1 ∈ e.1 :=
        (base_mem_expansionEdge_iff H S pi wS
          ⟨e.1, N.property.1 e.2⟩).1 hwq
      let i : SimpleGraph.incident H wS.1 :=
        ⟨e.1, Finset.mem_filter.mpr ⟨N.property.1 e.2, hw⟩⟩
      have hi : i = i0 := perfectMatchingIncident_unique H N wS.1 i e.2
      apply congrArg (expansionEdge H S pi)
      apply Subtype.ext
      exact congrArg (fun z : SimpleGraph.incident H wS.1 => z.1) hi
    · intro hq
      subst q
      constructor
      · apply Finset.mem_image.mpr
        let eN : {q : Sym2 V // q ∈ N.val} :=
          ⟨i0.1, perfectMatchingIncident_mem H N wS.1⟩
        exact ⟨eN, Finset.mem_attach _ _, by
          apply congrArg (expansionEdge H S pi)
          rfl⟩
      · apply (base_mem_expansionEdge_iff H S pi wS e0).2
        exact (Finset.mem_filter.mp i0.2).2
  rw [hfilter, Finset.card_singleton]

lemma expandedInternalMatchingEdges_incident_base
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) (wS : {x : V // x ∉ S}) :
    ((expandedInternalMatchingEdges H S pi N).filter
      (fun q => PetersenExpansionVertex.base wS ∈ q)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hqInternal, hwq⟩ := Finset.mem_filter.mp hq
  obtain ⟨vS, _hvS, hqInternal⟩ := Finset.mem_biUnion.mp hqInternal
  obtain ⟨f, _hf, rfl⟩ := Finset.mem_image.mp hqInternal
  exact base_not_mem_poleEdgeEmbedding wS vS f hwq

lemma expandedPerfectMatchingEdges_incident_base
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) (wS : {x : V // x ∉ S}) :
    ((expandedPerfectMatchingEdges H S pi N).filter
      (fun q => PetersenExpansionVertex.base wS ∈ q)).card = 1 := by
  have hInt := expandedInternalMatchingEdges_incident_base H S pi N wS
  have hIntEmpty : (expandedInternalMatchingEdges H S pi N).filter
      (fun q => PetersenExpansionVertex.base wS ∈ q) = ∅ :=
    Finset.card_eq_zero.mp hInt
  rw [expandedPerfectMatchingEdges, Finset.filter_union, hIntEmpty,
    Finset.union_empty, expandedOuterMatchingEdges_incident_base]

lemma expandedInternalMatchingEdges_incident_pole
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) (vS : {x : V // x ∈ S}) (u : Fin 9) :
    ((expandedInternalMatchingEdges H S pi N).filter
      (fun q => PetersenExpansionVertex.pole vS u ∈ q)).card =
        if u = poleTerminal (expansionMatchingTerminal H S pi N vS) then 0 else 1 := by
  let L := (oneTerminalPoleMatching
    (expansionMatchingTerminal H S pi N vS)).edges.toFinset
  have hfilter : (expandedInternalMatchingEdges H S pi N).filter
      (fun q => PetersenExpansionVertex.pole vS u ∈ q) =
        (L.filter (fun e => u ∈ e)).image (poleEdgeEmbedding vS) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hq, hvq⟩
      obtain ⟨wS, _hwS, hq⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hvw, hue⟩ :=
        (pole_mem_poleEdgeEmbedding_iff vS u wS e).1 hvq
      subst wS
      exact ⟨e, ⟨he, hue⟩, rfl⟩
    · rintro ⟨e, ⟨heL, hue⟩, rfl⟩
      constructor
      · apply Finset.mem_biUnion.mpr
        refine ⟨vS, Finset.mem_univ _, ?_⟩
        exact Finset.mem_image.mpr ⟨e, heL, rfl⟩
      · exact (pole_mem_poleEdgeEmbedding_iff vS u vS e).2 ⟨rfl, hue⟩
  rw [hfilter, Finset.card_image_of_injective _ (poleEdgeEmbedding_injective vS)]
  exact oneTerminalPoleMatching_incidence
    (expansionMatchingTerminal H S pi N vS) u

lemma expandedOuterMatchingEdges_incident_pole
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) (vS : {x : V // x ∈ S}) (u : Fin 9) :
    ((expandedOuterMatchingEdges H S pi N).filter
      (fun q => PetersenExpansionVertex.pole vS u ∈ q)).card =
        if u = poleTerminal (expansionMatchingTerminal H S pi N vS) then 1 else 0 := by
  classical
  let i0 := perfectMatchingIncident H N vS.1
  let e0 : {q : Sym2 V // q ∈ H.edgeFinset} :=
    ⟨i0.1, (Finset.mem_filter.mp i0.2).1⟩
  let q0 := expansionEdge H S pi e0
  by_cases hsel : u = poleTerminal (expansionMatchingTerminal H S pi N vS)
  · rw [ite_eq_left hsel]
    have hfilter : (expandedOuterMatchingEdges H S pi N).filter
        (fun q => PetersenExpansionVertex.pole vS u ∈ q) = {q0} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hvq⟩
        obtain ⟨e, _he, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hv, _hu⟩ := (pole_mem_expansionEdge_iff H S pi vS u
          ⟨e.1, N.property.1 e.2⟩).1 hvq
        let i : SimpleGraph.incident H vS.1 :=
          ⟨e.1, Finset.mem_filter.mpr ⟨N.property.1 e.2, hv⟩⟩
        have hi : i = i0 := perfectMatchingIncident_unique H N vS.1 i e.2
        apply congrArg (expansionEdge H S pi)
        apply Subtype.ext
        exact congrArg (fun z : SimpleGraph.incident H vS.1 => z.1) hi
      · intro hq
        subst q
        constructor
        · apply Finset.mem_image.mpr
          let eN : {q : Sym2 V // q ∈ N.val} :=
            ⟨i0.1, perfectMatchingIncident_mem H N vS.1⟩
          exact ⟨eN, Finset.mem_attach _ _, by
            apply congrArg (expansionEdge H S pi)
            rfl⟩
        · apply (pole_mem_expansionEdge_iff H S pi vS u e0).2
          refine ⟨(Finset.mem_filter.mp i0.2).2, ?_⟩
          simpa [expansionMatchingTerminal, e0, i0] using hsel
    rw [hfilter, Finset.card_singleton]
  · rw [ite_eq_right hsel]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqOuter, hvq⟩ := Finset.mem_filter.mp hq
    obtain ⟨e, _he, rfl⟩ := Finset.mem_image.mp hqOuter
    obtain ⟨hv, hu⟩ := (pole_mem_expansionEdge_iff H S pi vS u
      ⟨e.1, N.property.1 e.2⟩).1 hvq
    let i : SimpleGraph.incident H vS.1 :=
      ⟨e.1, Finset.mem_filter.mpr ⟨N.property.1 e.2, hv⟩⟩
    have hi : i = i0 := perfectMatchingIncident_unique H N vS.1 i e.2
    apply hsel
    change u = poleTerminal (pi vS i) at hu
    rw [hi] at hu
    simpa [expansionMatchingTerminal, i0] using hu

lemma expandedPerfectMatchingEdges_incident_pole
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) (vS : {x : V // x ∈ S}) (u : Fin 9) :
    ((expandedPerfectMatchingEdges H S pi N).filter
      (fun q => PetersenExpansionVertex.pole vS u ∈ q)).card = 1 := by
  let p := fun q : Sym2 (PetersenExpansionVertex S) =>
    PetersenExpansionVertex.pole vS u ∈ q
  have hdisj := expanded_matching_outer_internal_disjoint H S pi N
  have hdisjFilter : Disjoint
      ((expandedOuterMatchingEdges H S pi N).filter p)
      ((expandedInternalMatchingEdges H S pi N).filter p) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [expandedPerfectMatchingEdges, Finset.filter_union,
    Finset.card_union_of_disjoint hdisjFilter,
    expandedOuterMatchingEdges_incident_pole,
    expandedInternalMatchingEdges_incident_pole]
  split <;> omega

noncomputable def expandPerfectMatching
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N : Cubic.Matching.PerfectMatchingEdges H) : Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi) :=
  ⟨expandedPerfectMatchingEdges H S pi N,
    expandedPerfectMatchingEdges_subset H S pi N,
    fun x => by
      cases x with
      | base wS => exact expandedPerfectMatchingEdges_incident_base H S pi N wS
      | pole vS u => exact expandedPerfectMatchingEdges_incident_pole H S pi N vS u⟩

lemma expansionMatchingTerminals_cover
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges H)
    (hcover : N0.val ∪ N1.val ∪ N2.val = H.edgeFinset)
    (vS : {x : V // x ∈ S}) :
    {expansionMatchingTerminal H S pi N0 vS,
      expansionMatchingTerminal H S pi N1 vS,
      expansionMatchingTerminal H S pi N2 vS} = Finset.univ := by
  ext j
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
  let e : SimpleGraph.incident H vS.1 := (pi vS).symm j
  have heGraph : e.1 ∈ H.edgeFinset := (Finset.mem_filter.mp e.2).1
  have heCover : e.1 ∈ N0.val ∪ N1.val ∪ N2.val := by
    rw [hcover]
    exact heGraph
  simp only [Finset.mem_union] at heCover
  rcases heCover with (he0 | he1) | he2
  · left
    change j = pi vS (perfectMatchingIncident H N0 vS.1)
    rw [← (pi vS).apply_symm_apply j]
    congr 1
    exact perfectMatchingIncident_unique H N0 vS.1 e he0
  · right; left
    change j = pi vS (perfectMatchingIncident H N1 vS.1)
    rw [← (pi vS).apply_symm_apply j]
    congr 1
    exact perfectMatchingIncident_unique H N1 vS.1 e he1
  · right; right
    change j = pi vS (perfectMatchingIncident H N2 vS.1)
    rw [← (pi vS).apply_symm_apply j]
    congr 1
    exact perfectMatchingIncident_unique H N2 vS.1 e he2

lemma oneTerminalPoleMatchings_cover_nine_of_univ
    (j0 j1 j2 : Fin 3)
    (h : ({j0, j1, j2} : Finset (Fin 3)) = Finset.univ) :
    ((oneTerminalPoleMatching j0).edges.toFinset ∪
      (oneTerminalPoleMatching j1).edges.toFinset ∪
      (oneTerminalPoleMatching j2).edges.toFinset).card = 9 := by
  calc
    _ = (Finset.univ.biUnion fun j : Fin 3 =>
        (oneTerminalPoleMatching j).edges.toFinset).card := by
      rw [← h]
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion,
        Finset.union_assoc]
    _ = 9 := by decide +kernel

noncomputable def allOuterExpansionEdges
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3) :
    Finset (Sym2 (PetersenExpansionVertex S)) :=
  H.edgeFinset.attach.image (expansionEdge H S pi)

lemma allOuterExpansionEdges_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3) :
    (allOuterExpansionEdges H S pi).card = H.edgeFinset.card := by
  rw [allOuterExpansionEdges,
    Finset.card_image_of_injective _ (expansionEdge_injective H S pi),
    Finset.card_attach]

lemma allOuterExpansionEdges_subset_three
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges H)
    (hcover : N0.val ∪ N1.val ∪ N2.val = H.edgeFinset) :
    allOuterExpansionEdges H S pi ⊆
      expandedOuterMatchingEdges H S pi N0 ∪
      expandedOuterMatchingEdges H S pi N1 ∪
      expandedOuterMatchingEdges H S pi N2 := by
  intro q hq
  obtain ⟨e, _he, rfl⟩ := Finset.mem_image.mp hq
  have heCover : e.1 ∈ N0.val ∪ N1.val ∪ N2.val := by
    rw [hcover]
    exact e.2
  simp only [Finset.mem_union] at heCover ⊢
  rcases heCover with (he0 | he1) | he2
  · left; left
    apply Finset.mem_image.mpr
    exact ⟨⟨e.1, he0⟩, Finset.mem_attach _ _, by
      apply congrArg (expansionEdge H S pi)
      rfl⟩
  · left; right
    apply Finset.mem_image.mpr
    exact ⟨⟨e.1, he1⟩, Finset.mem_attach _ _, by
      apply congrArg (expansionEdge H S pi)
      rfl⟩
  · right
    apply Finset.mem_image.mpr
    exact ⟨⟨e.1, he2⟩, Finset.mem_attach _ _, by
      apply congrArg (expansionEdge H S pi)
      rfl⟩

noncomputable def internalThreeFiber
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges H) (vS : {x : V // x ∈ S}) :
    Finset (Sym2 (PetersenExpansionVertex S)) :=
  ((oneTerminalPoleMatching
      (expansionMatchingTerminal H S pi N0 vS)).edges.toFinset ∪
    (oneTerminalPoleMatching
      (expansionMatchingTerminal H S pi N1 vS)).edges.toFinset ∪
    (oneTerminalPoleMatching
      (expansionMatchingTerminal H S pi N2 vS)).edges.toFinset).image
    (poleEdgeEmbedding vS)

noncomputable def allInternalThreeEdges
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges H) :
    Finset (Sym2 (PetersenExpansionVertex S)) :=
  Finset.univ.biUnion (internalThreeFiber H S pi N0 N1 N2)

lemma internalThreeFiber_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges H)
    (hcover : N0.val ∪ N1.val ∪ N2.val = H.edgeFinset)
    (vS : {x : V // x ∈ S}) :
    (internalThreeFiber H S pi N0 N1 N2 vS).card = 9 := by
  rw [internalThreeFiber,
    Finset.card_image_of_injective _ (poleEdgeEmbedding_injective vS)]
  exact oneTerminalPoleMatchings_cover_nine_of_univ _ _ _
    (expansionMatchingTerminals_cover H S pi N0 N1 N2 hcover vS)

lemma internalThreeFiber_disjoint
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges H)
    (vS wS : {x : V // x ∈ S}) (hvw : vS ≠ wS) :
    Disjoint (internalThreeFiber H S pi N0 N1 N2 vS)
      (internalThreeFiber H S pi N0 N1 N2 wS) := by
  rw [Finset.disjoint_left]
  intro q hqv hqw
  obtain ⟨ev, _hev, hveq⟩ := Finset.mem_image.mp hqv
  obtain ⟨ew, _hew, hweq⟩ := Finset.mem_image.mp hqw
  induction ev using Sym2.ind with
  | _ a b =>
      induction ew using Sym2.ind with
      | _ c d =>
          simp only [poleEdgeEmbedding, Sym2.map_mk] at hveq hweq
          have heq : s(PetersenExpansionVertex.pole vS a,
              PetersenExpansionVertex.pole vS b) =
              s(PetersenExpansionVertex.pole wS c,
                PetersenExpansionVertex.pole wS d) := hveq.trans hweq.symm
          rcases Sym2.eq_iff.mp heq with h | h
          · exact hvw (PetersenExpansionVertex.pole.inj h.1).1
          · exact hvw (PetersenExpansionVertex.pole.inj h.1).1

lemma allInternalThreeEdges_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges H)
    (hcover : N0.val ∪ N1.val ∪ N2.val = H.edgeFinset) :
    (allInternalThreeEdges H S pi N0 N1 N2).card = 9 * S.card := by
  rw [allInternalThreeEdges, Finset.card_biUnion]
  · have hsum : (∑ vS : {x : V // x ∈ S},
        (internalThreeFiber H S pi N0 N1 N2 vS).card) =
        ∑ _vS : {x : V // x ∈ S}, 9 := by
      apply Finset.sum_congr rfl
      intro vS _
      exact internalThreeFiber_card H S pi N0 N1 N2 hcover vS
    calc
      _ = ∑ _vS : {x : V // x ∈ S}, 9 := hsum
      _ = 9 * S.card := by
        simp [mul_comm]
  · intro vS _ wS _ hvw
    exact internalThreeFiber_disjoint H S pi N0 N1 N2 vS wS hvw

lemma allInternalThreeEdges_subset_three
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges H) :
    allInternalThreeEdges H S pi N0 N1 N2 ⊆
      expandedInternalMatchingEdges H S pi N0 ∪
      expandedInternalMatchingEdges H S pi N1 ∪
      expandedInternalMatchingEdges H S pi N2 := by
  intro q hq
  obtain ⟨vS, _hvS, hq⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_union] at he ⊢
  rcases he with (he0 | he1) | he2
  · left; left
    apply Finset.mem_biUnion.mpr
    exact ⟨vS, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, he0, rfl⟩⟩
  · left; right
    apply Finset.mem_biUnion.mpr
    exact ⟨vS, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, he1, rfl⟩⟩
  · right
    apply Finset.mem_biUnion.mpr
    exact ⟨vS, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, he2, rfl⟩⟩

lemma allOuterExpansionEdges_disjoint_allInternalThreeEdges
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges H) :
    Disjoint (allOuterExpansionEdges H S pi)
      (allInternalThreeEdges H S pi N0 N1 N2) := by
  rw [Finset.disjoint_left]
  intro q hqOuter hqInternal
  obtain ⟨e, _he, rfl⟩ := Finset.mem_image.mp hqOuter
  obtain ⟨vS, _hvS, hqInternal⟩ := Finset.mem_biUnion.mp hqInternal
  obtain ⟨f, _hf, hEq⟩ := Finset.mem_image.mp hqInternal
  exact expansionEdge_ne_poleEdgeEmbedding H S pi e vS f hEq.symm

noncomputable def threeExpansionCoverageCertificate
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges H) :
    Finset (Sym2 (PetersenExpansionVertex S)) :=
  allOuterExpansionEdges H S pi ∪ allInternalThreeEdges H S pi N0 N1 N2

lemma threeExpansionCoverageCertificate_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges H)
    (hcover : N0.val ∪ N1.val ∪ N2.val = H.edgeFinset) :
    (threeExpansionCoverageCertificate H S pi N0 N1 N2).card =
      H.edgeFinset.card + 9 * S.card := by
  rw [threeExpansionCoverageCertificate,
    Finset.card_union_of_disjoint
      (allOuterExpansionEdges_disjoint_allInternalThreeEdges H S pi N0 N1 N2),
    allOuterExpansionEdges_card,
    allInternalThreeEdges_card H S pi N0 N1 N2 hcover]

lemma threeExpansionCoverageCertificate_subset
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges H)
    (hcover : N0.val ∪ N1.val ∪ N2.val = H.edgeFinset) :
    threeExpansionCoverageCertificate H S pi N0 N1 N2 ⊆
      (expandPerfectMatching H S pi N0).val ∪
      (expandPerfectMatching H S pi N1).val ∪
      (expandPerfectMatching H S pi N2).val := by
  intro q hq
  rcases Finset.mem_union.mp hq with hqOuter | hqInternal
  · have h := allOuterExpansionEdges_subset_three
      H S pi N0 N1 N2 hcover hqOuter
    change q ∈
      (expandedOuterMatchingEdges H S pi N0 ∪
        expandedInternalMatchingEdges H S pi N0) ∪
      (expandedOuterMatchingEdges H S pi N1 ∪
        expandedInternalMatchingEdges H S pi N1) ∪
      (expandedOuterMatchingEdges H S pi N2 ∪
        expandedInternalMatchingEdges H S pi N2)
    simp only [Finset.mem_union] at h ⊢
    aesop
  · have h := allInternalThreeEdges_subset_three
      H S pi N0 N1 N2 hqInternal
    change q ∈
      (expandedOuterMatchingEdges H S pi N0 ∪
        expandedInternalMatchingEdges H S pi N0) ∪
      (expandedOuterMatchingEdges H S pi N1 ∪
        expandedInternalMatchingEdges H S pi N1) ∪
      (expandedOuterMatchingEdges H S pi N2 ∪
        expandedInternalMatchingEdges H S pi N2)
    simp only [Finset.mem_union] at h ⊢
    aesop

theorem petersenExpansion_lower_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hC : IsCubic H)
    (hCol : IsThreeEdgeColourable H)
    (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3) :
    ∃ _ : Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi),
      (9 * S.card + (Finset.univ \ S).card) *
        @maxCovered (PetersenExpansionVertex S) inferInstance inferInstance
          (petersenExpansion H S pi) inferInstance 3 ≥
        (7 * S.card + (Finset.univ \ S).card) *
          (petersenExpansion H S pi).edgeFinset.card := by
  obtain ⟨N0, N1, N2, hcover⟩ := hCol
  let M0 := expandPerfectMatching H S pi N0
  let M1 := expandPerfectMatching H S pi N1
  let M2 := expandPerfectMatching H S pi N2
  refine ⟨M0, ?_⟩
  let : Nonempty (Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi)) := ⟨M0⟩
  have hcertificate := threeExpansionCoverageCertificate_card
    H S pi N0 N1 N2 hcover
  have hsubset := threeExpansionCoverageCertificate_subset
    H S pi N0 N1 N2 hcover
  have hcovered : H.edgeFinset.card + 9 * S.card ≤
      covered3Card (petersenExpansion H S pi) M0 M1 M2 := by
    dsimp only [covered3Card]
    rw [← hcertificate]
    exact Finset.card_le_card hsubset
  have hmaximum : H.edgeFinset.card + 9 * S.card ≤
      maxCovered (petersenExpansion H S pi) 3 :=
    hcovered.trans (covered3Card_le_maxCovered_three (petersenExpansion H S pi) M0 M1 M2)
  have hVertices := Finset.card_add_card_compl S
  change S.card + (Finset.univ \ S).card = Fintype.card V at hVertices
  have hBaseEdges := cubic_edge_count H hC
  have hBaseScaled :
      2 * (H.edgeFinset.card + 9 * S.card) =
        3 * (7 * S.card + (Finset.univ \ S).card) := by
    omega
  have hExpandedEdges := petersenExpansion_size H hC S pi
  have hExpandedScaled :
      2 * (petersenExpansion H S pi).edgeFinset.card =
        3 * (9 * S.card + (Finset.univ \ S).card) := by
    omega
  have hscaleEquality :
      (9 * S.card + (Finset.univ \ S).card) *
          (H.edgeFinset.card + 9 * S.card) =
        (7 * S.card + (Finset.univ \ S).card) *
          (petersenExpansion H S pi).edgeFinset.card := by
    have htwice :
        2 * ((9 * S.card + (Finset.univ \ S).card) *
            (H.edgeFinset.card + 9 * S.card)) =
          2 * ((7 * S.card + (Finset.univ \ S).card) *
            (petersenExpansion H S pi).edgeFinset.card) := by
      calc
        _ = (9 * S.card + (Finset.univ \ S).card) *
            (2 * (H.edgeFinset.card + 9 * S.card)) := by ring
        _ = (9 * S.card + (Finset.univ \ S).card) *
            (3 * (7 * S.card + (Finset.univ \ S).card)) := by
              rw [hBaseScaled]
        _ = (7 * S.card + (Finset.univ \ S).card) *
            (3 * (9 * S.card + (Finset.univ \ S).card)) := by ring
        _ = (7 * S.card + (Finset.univ \ S).card) *
            (2 * (petersenExpansion H S pi).edgeFinset.card) := by
              rw [hExpandedScaled]
        _ = _ := by ring
    omega
  have hmul := Nat.mul_le_mul_left
    (9 * S.card + (Finset.univ \ S).card) hmaximum
  rwa [hscaleEquality] at hmul


def RepeatsTerminal (M0 M1 M2 : PoleMatching) : Prop :=
  ∃ t ∈ poleTerminals,
    (M0.terminals.contains t = true ∧ M1.terminals.contains t = true) ∨
    (M0.terminals.contains t = true ∧ M2.terminals.contains t = true) ∨
    (M1.terminals.contains t = true ∧ M2.terminals.contains t = true)

def repeatsTerminalBool (M0 M1 M2 : PoleMatching) : Bool :=
  poleTerminals.any fun t =>
    (M0.terminals.contains t && M1.terminals.contains t) ||
    (M0.terminals.contains t && M2.terminals.contains t) ||
    (M1.terminals.contains t && M2.terminals.contains t)

lemma repeatsTerminalBool_eq_true_iff (M0 M1 M2 : PoleMatching) :
    repeatsTerminalBool M0 M1 M2 = true ↔ RepeatsTerminal M0 M1 M2 := by
  simp [repeatsTerminalBool, RepeatsTerminal, Bool.or_eq_true,
    Bool.and_eq_true]
  aesop

theorem listed_pole_triple_three_uncovered_or_repeats :
    poleMatchingsList.all (fun M0 =>
      poleMatchingsList.all (fun M1 =>
        poleMatchingsList.all (fun M2 =>
          decide (3 ≤ uncoveredLinks M0 M1 M2) ||
            repeatsTerminalBool M0 M1 M2))) = true := by
  decide +kernel

lemma valid_pole_triple_three_uncovered_or_repeats
    (M0 M1 M2 : PoleMatching)
    (hM0 : isPoleMatchingValid M0 = true)
    (hM1 : isPoleMatchingValid M1 = true)
    (hM2 : isPoleMatchingValid M2 = true) :
    3 ≤ uncoveredLinks M0 M1 M2 ∨ RepeatsTerminal M0 M1 M2 := by
  obtain ⟨N0, hN0, hEq0⟩ := valid_pole_matching_universal_complete M0 hM0
  obtain ⟨N1, hN1, hEq1⟩ := valid_pole_matching_universal_complete M1 hM1
  obtain ⟨N2, hN2, hEq2⟩ := valid_pole_matching_universal_complete M2 hM2
  have hSet0 := (poleMatchingSetEq_eq_true_iff M0 N0).1 hEq0
  have hSet1 := (poleMatchingSetEq_eq_true_iff M1 N1).1 hEq1
  have hSet2 := (poleMatchingSetEq_eq_true_iff M2 N2).1 hEq2
  have h0 := List.all_eq_true.mp listed_pole_triple_three_uncovered_or_repeats N0 hN0
  have h1 := List.all_eq_true.mp h0 N1 hN1
  have h2 := List.all_eq_true.mp h1 N2 hN2
  have hListed : 3 ≤ uncoveredLinks N0 N1 N2 ∨ RepeatsTerminal N0 N1 N2 := by
    rw [Bool.or_eq_true, decide_eq_true_eq,
      repeatsTerminalBool_eq_true_iff] at h2
    exact h2
  rcases hListed with hlinks | ⟨t, ht, hrepeat⟩
  · left
    rwa [uncoveredLinks_congr_setEquivalent hSet0 hSet1 hSet2]
  · right
    refine ⟨t, ht, ?_⟩
    have ht0 := hSet0.terminals_contains_eq t
    have ht1 := hSet1.terminals_contains_eq t
    have ht2 := hSet2.terminals_contains_eq t
    rcases hrepeat with h01 | h02 | h12
    · exact Or.inl ⟨by rw [ht0]; exact h01.1, by rw [ht1]; exact h01.2⟩
    · exact Or.inr (Or.inl ⟨by rw [ht0]; exact h02.1, by rw [ht2]; exact h02.2⟩)
    · exact Or.inr (Or.inr ⟨by rw [ht1]; exact h12.1, by rw [ht2]; exact h12.2⟩)

lemma repeated_matching_edge_forces_uncovered_incident_edge
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hC : IsCubic G)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges G) (w : W) (e : Sym2 W)
    (heGraph : e ∈ G.edgeFinset) (hew : w ∈ e)
    (he0 : e ∈ M0.val) (he1 : e ∈ M1.val) :
    ∃ f ∈ SimpleGraph.incident G w, f ∉ M0.val ∪ M1.val ∪ M2.val := by
  classical
  by_contra hnone
  push Not at hnone
  have heIncident : e ∈ SimpleGraph.incident G w :=
    Finset.mem_filter.mpr ⟨heGraph, hew⟩
  have hnotSelected (M : Cubic.Matching.PerfectMatchingEdges G) (heM : e ∈ M.val) :
      ∀ f ∈ SimpleGraph.incident G w, f ≠ e → f ∉ M.val := by
    intro f hf hfe hfM
    let ei : SimpleGraph.incident G w := ⟨e, heIncident⟩
    let fi : SimpleGraph.incident G w := ⟨f, hf⟩
    have hei := perfectMatchingIncident_unique G M w ei heM
    have hfi := perfectMatchingIncident_unique G M w fi hfM
    exact hfe (congrArg Subtype.val (hfi.trans hei.symm))
  have hsubset : (SimpleGraph.incident G w).erase e ⊆
      M2.val.filter (fun q => w ∈ q) := by
    intro f hf
    have hfErase := Finset.mem_erase.mp hf
    have hf0 := hnotSelected M0 he0 f hfErase.2 hfErase.1
    have hf1 := hnotSelected M1 he1 f hfErase.2 hfErase.1
    have hfCover := hnone f hfErase.2
    simp only [Finset.mem_union] at hfCover
    have hf2 : f ∈ M2.val := by aesop
    exact Finset.mem_filter.mpr ⟨hf2, (Finset.mem_filter.mp hfErase.2).2⟩
  have hle := Finset.card_le_card hsubset
  rw [Finset.card_erase_of_mem heIncident, hC w, M2.property.2 w] at hle
  omega

noncomputable def poleOuterEdge
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (j : Fin 3) :
    Sym2 (PetersenExpansionVertex S) :=
  expansionEdge H S pi
    ⟨((pi vS).symm j).1, (Finset.mem_filter.mp ((pi vS).symm j).2).1⟩

lemma poleOuterEdge_mem_incident
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (j : Fin 3) :
    poleOuterEdge H S pi vS j ∈
      SimpleGraph.incident (petersenExpansion H S pi) (PetersenExpansionVertex.pole vS (poleTerminal j)) := by
  apply Finset.mem_filter.mpr
  constructor
  · exact expansionEdge_mem H S pi _
  · apply (pole_mem_expansionEdge_iff H S pi vS (poleTerminal j) _).2
    refine ⟨(Finset.mem_filter.mp ((pi vS).symm j).2).2, ?_⟩
    have hi :
        (⟨((pi vS).symm j).1,
          Finset.mem_filter.mpr ⟨
            (Finset.mem_filter.mp ((pi vS).symm j).2).1,
            (Finset.mem_filter.mp ((pi vS).symm j).2).2⟩⟩ :
            SimpleGraph.incident H vS.1) =
          (pi vS).symm j := by
      apply Subtype.ext
      rfl
    rw [hi]
    exact congrArg poleTerminal ((pi vS).apply_symm_apply j).symm

lemma poleOuterEdge_injective
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) :
    Function.Injective (poleOuterEdge H S pi vS) := by
  intro j k hjk
  apply (pi vS).symm.injective
  apply Subtype.ext
  have hedge := expansionEdge_injective H S pi (by
    simpa [poleOuterEdge] using hjk)
  exact congrArg
    (fun e : {q : Sym2 V // q ∈ H.edgeFinset} => e.1) hedge

noncomputable def poleInternalIncidentEdges
    {V : Type*} [DecidableEq V] {S : Finset V}
    (vS : {x : V // x ∈ S}) (u : Fin 9) :
    Finset (Sym2 (PetersenExpansionVertex S)) :=
  (poleEdges.toFinset.filter (fun e => u ∈ e)).image (poleEdgeEmbedding vS)

lemma poleEdges_subset_petersenThreePole :
    poleEdges.toFinset ⊆ petersenThreePole.edgeFinset := by
  decide +kernel

noncomputable def poleOuterIncidentEdges
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (u : Fin 9) :
    Finset (Sym2 (PetersenExpansionVertex S)) :=
  (Finset.univ.filter (fun j : Fin 3 => poleTerminal j = u)).image
    (poleOuterEdge H S pi vS)

lemma poleTerminal_index_finset (u : Fin 9) :
    (Finset.univ.filter (fun j : Fin 3 => poleTerminal j = u)) =
      if u = 0 then {0} else if u = 3 then {1} else if u = 4 then {2} else ∅ := by
  revert u
  decide +kernel

noncomputable def poleIncidentCandidates
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (u : Fin 9) :
    Finset (Sym2 (PetersenExpansionVertex S)) :=
  poleInternalIncidentEdges vS u ∪ poleOuterIncidentEdges H S pi vS u

lemma poleInternalIncidentEdges_subset_incident
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (u : Fin 9) :
    poleInternalIncidentEdges vS u ⊆
      SimpleGraph.incident (petersenExpansion H S pi) (.pole vS u) := by
  intro q hq
  rw [poleInternalIncidentEdges] at hq
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
  exact Finset.mem_filter.mpr ⟨
    poleEdgeEmbedding_mem H S pi vS e
      (poleEdges_subset_petersenThreePole (Finset.mem_filter.mp he).1),
    (pole_mem_poleEdgeEmbedding_iff vS u vS e).2
      ⟨rfl, (Finset.mem_filter.mp he).2⟩⟩

lemma poleOuterIncidentEdges_subset_incident
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (u : Fin 9) :
    poleOuterIncidentEdges H S pi vS u ⊆
      SimpleGraph.incident (petersenExpansion H S pi) (.pole vS u) := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
  have hju := (Finset.mem_filter.mp hj).2
  rw [← hju]
  exact poleOuterEdge_mem_incident H S pi vS j

lemma poleIncidentCandidates_subset_incident
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (u : Fin 9) :
    poleIncidentCandidates H S pi vS u ⊆
      SimpleGraph.incident (petersenExpansion H S pi) (.pole vS u) :=
  Finset.union_subset
    (poleInternalIncidentEdges_subset_incident H S pi vS u)
    (poleOuterIncidentEdges_subset_incident H S pi vS u)

lemma poleEdges_incident_card_add_terminal (u : Fin 9) :
    (poleEdges.toFinset.filter (fun e => u ∈ e)).card +
      (Finset.univ.filter (fun j : Fin 3 => poleTerminal j = u)).card = 3 := by
  revert u
  decide +kernel

lemma poleIncidentCandidates_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (u : Fin 9) :
    (poleIncidentCandidates H S pi vS u).card = 3 := by
  have hdisj : Disjoint (poleInternalIncidentEdges vS u)
      (poleOuterIncidentEdges H S pi vS u) := by
    rw [Finset.disjoint_left]
    intro q hqi hqo
    rw [poleInternalIncidentEdges] at hqi
    rw [poleOuterIncidentEdges] at hqo
    obtain ⟨e, _he, rfl⟩ := Finset.mem_image.mp hqi
    obtain ⟨j, _hj, hEq⟩ := Finset.mem_image.mp hqo
    exact expansionEdge_ne_poleEdgeEmbedding H S pi _ vS e
      (by simpa [poleOuterEdge] using hEq)
  rw [poleIncidentCandidates, Finset.card_union_of_disjoint hdisj,
    poleInternalIncidentEdges,
    Finset.card_image_of_injective _ (poleEdgeEmbedding_injective vS),
    poleOuterIncidentEdges,
    Finset.card_image_of_injective _ (poleOuterEdge_injective H S pi vS)]
  exact poleEdges_incident_card_add_terminal u

lemma poleIncidentCandidates_eq_incident
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hC : IsCubic H)
    (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (u : Fin 9) :
    poleIncidentCandidates H S pi vS u =
      SimpleGraph.incident (petersenExpansion H S pi) (.pole vS u) := by
  apply Finset.eq_of_subset_of_card_le
    (poleIncidentCandidates_subset_incident H S pi vS u)
  rw [poleIncidentCandidates_card H S pi vS u,
    petersenExpansion_cubic H hC S pi (.pole vS u)]

noncomputable def restrictPerfectMatchingToPole
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S})
    (M : Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi)) : PoleMatching where
  terminals := (List.finRange 3).filter (fun j =>
    poleOuterEdge H S pi vS j ∈ M.val) |>.map poleTerminal
  edges := poleEdges.filter (fun e =>
    poleEdgeEmbedding vS e ∈ M.val)

set_option maxHeartbeats 1000000 in
lemma restrictPerfectMatchingToPole_incidence
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hC : IsCubic H)
    (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S})
    (M : Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi)) (u : Fin 9) :
    ((restrictPerfectMatchingToPole H S pi vS M).edges.filter
        (fun e => poleEdgeContains e u)).length +
      (if (restrictPerfectMatchingToPole H S pi vS M).terminals.contains u
        then 1 else 0) = 1 := by
  classical
  let I := poleInternalIncidentEdges vS u
  let O := poleOuterIncidentEdges H S pi vS u
  let C := poleIncidentCandidates H S pi vS u
  have hselected : (C.filter (fun q => q ∈ M.val)).card = 1 := by
    dsimp [C]
    rw [poleIncidentCandidates_eq_incident H hC S pi vS u]
    have hEq : (SimpleGraph.incident (petersenExpansion H S pi) (.pole vS u)).filter
        (fun q => q ∈ M.val) =
        M.val.filter (fun q => PetersenExpansionVertex.pole vS u ∈ q) := by
      ext q
      simp only [Finset.mem_filter, SimpleGraph.incident]
      constructor
      · rintro ⟨⟨_hqGraph, hqu⟩, hqM⟩
        exact ⟨hqM, hqu⟩
      · rintro ⟨hqM, hqu⟩
        exact ⟨⟨M.property.1 hqM, hqu⟩, hqM⟩
    rw [hEq, M.property.2]
  have hCfilter : C.filter (fun q => q ∈ M.val) =
      I.filter (fun q => q ∈ M.val) ∪
        O.filter (fun q => q ∈ M.val) := by
    ext q
    simp only [C, poleIncidentCandidates, I, O, Finset.mem_filter,
      Finset.mem_union]
    tauto
  have hdisj : Disjoint I O := by
    rw [Finset.disjoint_left]
    intro q hqi hqo
    dsimp [I, poleInternalIncidentEdges] at hqi
    dsimp [O, poleOuterIncidentEdges] at hqo
    obtain ⟨e, _he, rfl⟩ := Finset.mem_image.mp hqi
    obtain ⟨j, _hj, hEq⟩ := Finset.mem_image.mp hqo
    exact expansionEdge_ne_poleEdgeEmbedding H S pi _ vS e
      (by simpa [poleOuterEdge] using hEq)
  have hdisjFilter : Disjoint (I.filter (fun q => q ∈ M.val))
      (O.filter (fun q => q ∈ M.val)) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum : (I.filter (fun q => q ∈ M.val)).card +
      (O.filter (fun q => q ∈ M.val)).card = 1 := by
    rw [← Finset.card_union_of_disjoint hdisjFilter, ← hCfilter]
    exact hselected
  have hinternal : (I.filter (fun q => q ∈ M.val)).card =
      ((restrictPerfectMatchingToPole H S pi vS M).edges.filter
        (fun e => poleEdgeContains e u)).length := by
    have himage : I.filter (fun q => q ∈ M.val) =
        ((poleEdges.toFinset.filter (fun e => u ∈ e)).filter
          (fun e => poleEdgeEmbedding vS e ∈ M.val)).image
            (poleEdgeEmbedding vS) := by
      ext q
      simp only [I, poleInternalIncidentEdges, Finset.mem_filter,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, heM⟩
        exact ⟨e, ⟨he, heM⟩, rfl⟩
      · rintro ⟨e, ⟨he, heM⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, heM⟩
    rw [himage, Finset.card_image_of_injective _
      (poleEdgeEmbedding_injective vS)]
    let L := (restrictPerfectMatchingToPole H S pi vS M).edges.filter
      (fun e => poleEdgeContains e u)
    have hnodupPole : poleEdges.Nodup := by decide +kernel
    have hnodup : L.Nodup := by
      dsimp [L, restrictPerfectMatchingToPole]
      exact (hnodupPole.filter _).filter _
    have hfinset : L.toFinset =
        (poleEdges.toFinset.filter (fun e => u ∈ e)).filter
          (fun e => poleEdgeEmbedding vS e ∈ M.val) := by
      ext e
      simp [L, restrictPerfectMatchingToPole, poleEdgeContains]
      tauto
    calc
      _ = L.toFinset.card := congrArg Finset.card hfinset.symm
      _ = L.length := List.toFinset_card_of_nodup hnodup
  have houter : (O.filter (fun q => q ∈ M.val)).card =
      if (restrictPerfectMatchingToPole H S pi vS M).terminals.contains u
        then 1 else 0 := by
    dsimp [O]
    rw [poleOuterIncidentEdges, poleTerminal_index_finset]
    fin_cases u <;>
      simp [restrictPerfectMatchingToPole, poleTerminal, List.finRange,
        Fin.exists_fin_succ, Finset.filter_singleton] <;>
      split <;> simp_all
  rw [← hinternal, ← houter]
  exact hsum

set_option maxHeartbeats 2000000 in
lemma restrictPerfectMatchingToPole_valid
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hC : IsCubic H)
    (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S})
    (M : Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi)) :
    isPoleMatchingValid (restrictPerfectMatchingToPole H S pi vS M) = true := by
  classical
  unfold isPoleMatchingValid
  simp only [Bool.and_eq_true]
  constructor
  · constructor
    · apply List.all_eq_true.mpr
      intro t ht
      simp only [restrictPerfectMatchingToPole, List.mem_map] at ht
      obtain ⟨j, _hj, rfl⟩ := ht
      fin_cases j <;> decide
    · apply List.all_eq_true.mpr
      intro e he
      simp only [restrictPerfectMatchingToPole, List.mem_filter] at he
      simpa using he.1
  · apply List.all_eq_true.mpr
    intro u hu
    rw [beq_iff_eq]
    exact restrictPerfectMatchingToPole_incidence H hC S pi vS M u



lemma restrictPerfectMatchingToPole_edges_contains
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S})
    (M : Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi))
    (e : Sym2 (Fin 9)) (he : e ∈ poleEdges) :
    (restrictPerfectMatchingToPole H S pi vS M).edges.contains e = true ↔
      poleEdgeEmbedding vS e ∈ M.val := by
  simp [restrictPerfectMatchingToPole, he]

lemma restrictPerfectMatchingToPole_terminal_witness
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S})
    (M : Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi))
    (t : Fin 9)
    (ht : (restrictPerfectMatchingToPole H S pi vS M).terminals.contains t = true) :
    ∃ j : Fin 3, poleTerminal j = t ∧ poleOuterEdge H S pi vS j ∈ M.val := by
  fin_cases t <;>
    simp [restrictPerfectMatchingToPole, List.finRange, poleTerminal,
      Fin.exists_fin_succ] at ht ⊢ <;>
    aesop

noncomputable def embeddedPoleUncoveredEdges
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S})
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi)) :
    Finset (Sym2 (PetersenExpansionVertex S)) :=
  (poleEdges.filter (fun e =>
    !(restrictPerfectMatchingToPole H S pi vS M0).edges.contains e &&
    !(restrictPerfectMatchingToPole H S pi vS M1).edges.contains e &&
    !(restrictPerfectMatchingToPole H S pi vS M2).edges.contains e)).toFinset.image
      (poleEdgeEmbedding vS)

lemma embeddedPoleUncoveredEdges_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S})
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi)) :
    (embeddedPoleUncoveredEdges H S pi vS M0 M1 M2).card =
      uncoveredLinks
        (restrictPerfectMatchingToPole H S pi vS M0)
        (restrictPerfectMatchingToPole H S pi vS M1)
        (restrictPerfectMatchingToPole H S pi vS M2) := by
  rw [embeddedPoleUncoveredEdges,
    Finset.card_image_of_injective _ (poleEdgeEmbedding_injective vS),
    List.toFinset_card_of_nodup]
  · rfl
  · exact (by decide +kernel : poleEdges.Nodup).filter _

lemma embeddedPoleUncoveredEdges_subset_global
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S})
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi)) :
    embeddedPoleUncoveredEdges H S pi vS M0 M1 M2 ⊆
      (petersenExpansion H S pi).edgeFinset \ (M0.val ∪ M1.val ∪ M2.val) := by
  intro q hq
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
  have heFilter := List.mem_filter.mp (List.mem_toFinset.mp he)
  have hePole : e ∈ poleEdges := heFilter.1
  have heNone := heFilter.2
  have he0 : poleEdgeEmbedding vS e ∉ M0.val := by
    intro h
    have hc := (restrictPerfectMatchingToPole_edges_contains
      H S pi vS M0 e hePole).2 h
    rw [hc] at heNone
    simp at heNone
  have he1 : poleEdgeEmbedding vS e ∉ M1.val := by
    intro h
    have hc := (restrictPerfectMatchingToPole_edges_contains
      H S pi vS M1 e hePole).2 h
    rw [hc] at heNone
    simp at heNone
  have he2 : poleEdgeEmbedding vS e ∉ M2.val := by
    intro h
    have hc := (restrictPerfectMatchingToPole_edges_contains
      H S pi vS M2 e hePole).2 h
    rw [hc] at heNone
    simp at heNone
  exact Finset.mem_sdiff.mpr ⟨
    poleEdgeEmbedding_mem H S pi vS e
      (poleEdges_subset_petersenThreePole (List.mem_toFinset.mpr hePole)), by
    simp [he0, he1, he2]⟩

lemma poleOuterEdge_other_endpoint
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (j : Fin 3) :
    ∃ w : PetersenExpansionVertex S,
      poleOuterEdge H S pi vS j = s(.pole vS (poleTerminal j), w) ∧
      ∀ u : Fin 9, w ≠ .pole vS u := by
  have hmem := (Finset.mem_filter.mp
    (poleOuterEdge_mem_incident H S pi vS j)).2
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hmem
  refine ⟨w, hw, ?_⟩
  intro u hwu
  subst w
  apply expansionEdge_ne_poleEdgeEmbedding H S pi _ vS
    s(poleTerminal j, u)
  simpa [poleOuterEdge, poleEdgeEmbedding] using hw

lemma endpoint_outside_pole_not_mem_embedded
    {V : Type*} {S : Finset V}
    (vS : {x : V // x ∈ S}) (w : PetersenExpansionVertex S)
    (hw : ∀ u : Fin 9, w ≠ .pole vS u)
    (e : Sym2 (Fin 9)) : w ∉ poleEdgeEmbedding vS e := by
  cases w with
  | base wS => exact base_not_mem_poleEdgeEmbedding wS vS e
  | pole wS u =>
      intro hmem
      have hEq := (pole_mem_poleEdgeEmbedding_iff wS u vS e).1 hmem
      exact hw u (congrArg (fun z => PetersenExpansionVertex.pole z u) hEq.1)

lemma petersenExpansion_three_uncovered_edges
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hC : IsCubic H)
    (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S})
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi)) :
    3 ≤ ((petersenExpansion H S pi).edgeFinset \
      (M0.val ∪ M1.val ∪ M2.val)).card := by
  classical
  let R0 := restrictPerfectMatchingToPole H S pi vS M0
  let R1 := restrictPerfectMatchingToPole H S pi vS M1
  let R2 := restrictPerfectMatchingToPole H S pi vS M2
  let L := embeddedPoleUncoveredEdges H S pi vS M0 M1 M2
  let D := (petersenExpansion H S pi).edgeFinset \
    (M0.val ∪ M1.val ∪ M2.val)
  change 3 ≤ D.card
  have hvalid0 : isPoleMatchingValid R0 = true :=
    restrictPerfectMatchingToPole_valid H hC S pi vS M0
  have hvalid1 : isPoleMatchingValid R1 = true :=
    restrictPerfectMatchingToPole_valid H hC S pi vS M1
  have hvalid2 : isPoleMatchingValid R2 = true :=
    restrictPerfectMatchingToPole_valid H hC S pi vS M2
  have hlocal := valid_pole_triple_three_uncovered_or_repeats
    R0 R1 R2 hvalid0 hvalid1 hvalid2
  have hLcard : L.card = uncoveredLinks R0 R1 R2 :=
    embeddedPoleUncoveredEdges_card H S pi vS M0 M1 M2
  have hLD : L ⊆ D :=
    embeddedPoleUncoveredEdges_subset_global H S pi vS M0 M1 M2
  rcases hlocal with hthree | ⟨t, _htPole, hrepeat⟩
  · exact hthree.trans (by
      rw [← hLcard]
      exact Finset.card_le_card hLD)
  · have htwo : 2 ≤ L.card := by
      rw [hLcard]
      exact (valid_pole_all_triples_bound R0 R1 R2
        hvalid0 hvalid1 hvalid2).2
    have forceOutside
        (A B C : Cubic.Matching.PerfectMatchingEdges (petersenExpansion H S pi))
        (RA RB : PoleMatching)
        (hRA : RA = restrictPerfectMatchingToPole H S pi vS A)
        (hRB : RB = restrictPerfectMatchingToPole H S pi vS B)
        (hunion : A.val ∪ B.val ∪ C.val = M0.val ∪ M1.val ∪ M2.val)
        (htA : RA.terminals.contains t = true)
        (htB : RB.terminals.contains t = true) :
        ∃ f ∈ D, f ∉ L := by
      subst RA
      subst RB
      obtain ⟨jA, hjA, heA⟩ :=
        restrictPerfectMatchingToPole_terminal_witness H S pi vS A t htA
      obtain ⟨jB, hjB, heB⟩ :=
        restrictPerfectMatchingToPole_terminal_witness H S pi vS B t htB
      have hj : jA = jB := poleTerminal_injective (hjA.trans hjB.symm)
      subst jB
      obtain ⟨w, hePair, hwOutside⟩ :=
        poleOuterEdge_other_endpoint H S pi vS jA
      let e := poleOuterEdge H S pi vS jA
      have heGraph : e ∈ (petersenExpansion H S pi).edgeFinset :=
        expansionEdge_mem H S pi _
      have hew : w ∈ e := by
        change w ∈ poleOuterEdge H S pi vS jA
        rw [hePair]
        simp
      obtain ⟨f, hfIncident, hfUncovered⟩ :=
        repeated_matching_edge_forces_uncovered_incident_edge
          (petersenExpansion H S pi) (petersenExpansion_cubic H hC S pi)
          A B C w e heGraph hew heA heB
      refine ⟨f, ?_, ?_⟩
      · apply Finset.mem_sdiff.mpr
        refine ⟨(Finset.mem_filter.mp hfIncident).1, ?_⟩
        rw [← hunion]
        exact hfUncovered
      · intro hfL
        obtain ⟨g, _hg, hfg⟩ := Finset.mem_image.mp hfL
        have hwf := (Finset.mem_filter.mp hfIncident).2
        rw [← hfg] at hwf
        exact endpoint_outside_pole_not_mem_embedded vS w hwOutside g hwf
    rcases hrepeat with h01 | h02 | h12
    · obtain ⟨f, hfD, hfL⟩ := forceOutside M0 M1 M2 R0 R1 rfl rfl rfl h01.1 h01.2
      have hins : insert f L ⊆ D := Finset.insert_subset hfD hLD
      have hcard := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hfL] at hcard
      omega
    · obtain ⟨f, hfD, hfL⟩ := forceOutside M0 M2 M1 R0 R2 rfl rfl (by
        ext q
        simp [Finset.union_left_comm, Finset.union_comm]) h02.1 h02.2
      have hins : insert f L ⊆ D := Finset.insert_subset hfD hLD
      have hcard := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hfL] at hcard
      omega
    · obtain ⟨f, hfD, hfL⟩ := forceOutside M1 M2 M0 R1 R2 rfl rfl (by
        ext q
        simp [Finset.union_left_comm, Finset.union_comm]) h12.1 h12.2
      have hins : insert f L ⊆ D := Finset.insert_subset hfD hLD
      have hcard := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hfL] at hcard
      omega


theorem petersenExpansion_single_copy_exact {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hC : IsCubic H) (hCol : IsThreeEdgeColourable H)
    (S : Finset V) (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (ha : S.card = 1) :
    CoverageRatioEq (petersenExpansion H S pi) (7 + (Finset.univ \ S).card) (9 + (Finset.univ \ S).card) := by
  dsimp [CoverageRatioEq]
  obtain ⟨M0, hLower⟩ := petersenExpansion_lower_bound H hC hCol S pi
  refine ⟨M0, ?_⟩
  let G := petersenExpansion H S pi
  let : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := ⟨M0⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let vS : {x : V // x ∈ S} := ⟨v, hv⟩
  have hall (A B C : Cubic.Matching.PerfectMatchingEdges G) :
      covered3Card G A B C + 3 ≤ G.edgeFinset.card := by
    have hD := petersenExpansion_three_uncovered_edges H hC S pi vS A B C
    change 3 ≤ (G.edgeFinset \ (A.val ∪ B.val ∪ C.val)).card at hD
    have hsubset : A.val ∪ B.val ∪ C.val ⊆ G.edgeFinset := by
      exact Finset.union_subset (Finset.union_subset A.property.1 B.property.1) C.property.1
    have hcard := Finset.card_sdiff_add_card G.edgeFinset
      (A.val ∪ B.val ∪ C.val)
    rw [Finset.union_eq_left.mpr hsubset] at hcard
    change (A.val ∪ B.val ∪ C.val).card + 3 ≤ G.edgeFinset.card
    omega
  have hEthree : 3 ≤ G.edgeFinset.card := by
    have := hall M0 M0 M0
    omega
  have hmaxLe : maxCovered G 3 ≤ G.edgeFinset.card - 3 := by
    apply maxCovered_three_le_of_all
    intro A B C
    exact Nat.le_sub_of_add_le (hall A B C)
  have hUpper : maxCovered G 3 + 3 ≤ G.edgeFinset.card := by
    omega
  rw [ha] at hLower
  have hSize := petersenExpansion_size H hC S pi
  rw [ha] at hSize
  simp only [Nat.mul_one] at hLower hSize
  change (9 + (Finset.univ \ S).card) * maxCovered G 3 =
    (7 + (Finset.univ \ S).card) * G.edgeFinset.card
  have hmul := Nat.mul_le_mul_left (9 + (Finset.univ \ S).card) hUpper
  have hUpperScaled :
      (9 + (Finset.univ \ S).card) * maxCovered G 3 ≤
        (7 + (Finset.univ \ S).card) * G.edgeFinset.card := by
    have hleft :
        (9 + (Finset.univ \ S).card) * (maxCovered G 3 + 3) =
          (9 + (Finset.univ \ S).card) * maxCovered G 3 +
            2 * G.edgeFinset.card := by
      dsimp [G] at hSize ⊢
      nlinarith
    have hright :
        (9 + (Finset.univ \ S).card) * G.edgeFinset.card =
          (7 + (Finset.univ \ S).card) * G.edgeFinset.card +
            2 * G.edgeFinset.card := by ring
    rw [hleft, hright] at hmul
    omega
  dsimp [G] at hUpperScaled ⊢
  exact Nat.le_antisymm hUpperScaled hLower

end SnarkBounds
