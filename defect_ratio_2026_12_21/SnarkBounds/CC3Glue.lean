module

public import SnarkBounds.ColumnWordGraph
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


/-!
# Local-to-global gluing for circular-word column graphs

This module provides the reusable gluing lemma required by
`lem:tbrrtransfer`.  Suppose each column of a circular word carries, for each
of three colours, a local matching that is locally perfect, and suppose the
seam bits agree across every column boundary in the sense that, for each
colour and rail lane, the right stub bit of one column equals the left stub
bit of its successor.  Then for every colour the union of the realized local
edge sets is a perfect matching of the circular-word graph.

The module also proves the corresponding counting identity: the covered-edge
cardinality of the three glued colours equals the sum over columns of the
executable charged local coverages.  This identity needs no hypothesis on the
local matchings at all.
-/

namespace SnarkBounds

set_option linter.unusedSectionVars false

open Finset

variable {n : Nat} [NeZero n] {W : Fin n -> ColumnKind}

/-! ### Realized local edges and the charged-column partition -/

theorem realizedLocalMatchingEdges_subset_chargedColumnEdges
    (W : Fin n -> ColumnKind) (i : Fin n) (m : LocalMatching) :
    realizedLocalMatchingEdges W i m ⊆ chargedColumnEdges W i := by
  unfold realizedLocalMatchingEdges chargedColumnEdges
  intro e he
  simp only [Finset.mem_union] at he ⊢
  rcases he with (he | he) | he
  · refine Or.inl ?_
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at he ⊢
    obtain ⟨a, ha, rfl⟩ := he
    exact ⟨a, ha.1, rfl⟩
  · by_cases h : bitAt m.boundaryMask 2 = 1
    · simp [h] at he ⊢
      exact Or.inr (Or.inl he)
    · simp [h] at he
  · by_cases h : bitAt m.boundaryMask 3 = 1
    · simp [h] at he ⊢
      exact Or.inr (Or.inr he)
    · simp [h] at he

omit [NeZero n] in
private theorem endpoint_of_link_mem
    (W : Fin n -> ColumnKind) (i : Fin n) (e' : LocalLink)
    (v : WordVertex W) (hv : v ∈ localLinkWordEdge W i e') :
    v.1 = i := by
  simp only [localLinkWordEdge, Sym2.mem_iff] at hv
  rcases hv with h | h <;> exact (Sigma.mk.inj_iff.mp h).1

private theorem endpoint_of_stub_mem
    (W : Fin n -> ColumnKind) (i : Fin n) (r : Fin 2)
    (v : WordVertex W) (hv : v ∈ localStubWordEdge W i (rightStubBit r)) :
    v.1 = i ∨ v.1 = finNextOf n i := by
  rw [localStubWordEdge_right] at hv
  simp only [Sym2.mem_iff] at hv
  rcases hv with h | h
  · exact Or.inl (Sigma.mk.inj_iff.mp h).1
  · exact Or.inr (Sigma.mk.inj_iff.mp h).1

/-- Characterization of membership in the realized local edge set. -/
theorem mem_realizedLocalMatchingEdges_iff
    (W : Fin n -> ColumnKind) (i : Fin n) (m : LocalMatching)
    (x : Sym2 (WordVertex W)) :
    x ∈ realizedLocalMatchingEdges W i m ↔
      (∃ e ∈ (localPoleOfColumn (W i)).links,
          localLinkWordEdge W i e = x ∧ bitAt m.linkMask e.index = 1) ∨
        (bitAt m.boundaryMask 2 = 1 ∧ localStubWordEdge W i (rightStubBit 0) = x) ∨
        (bitAt m.boundaryMask 3 = 1 ∧ localStubWordEdge W i (rightStubBit 1) = x) := by
  unfold realizedLocalMatchingEdges
  constructor
  · intro h
    rw [Finset.mem_union] at h
    rcases h with h | hC
    · rw [Finset.mem_union] at h
      rcases h with hA | hB
      · simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hA
        obtain ⟨e', ⟨he', hbit⟩, heq⟩ := hA
        exact Or.inl ⟨e', he', heq, by simpa using hbit⟩
      · by_cases h2 : bitAt m.boundaryMask 2 = 1
        · rw [ite_eq_left (by simpa using h2)] at hB
          exact Or.inr (Or.inl ⟨h2, (Finset.mem_singleton.mp hB).symm⟩)
        · rw [ite_eq_right (by simpa using h2)] at hB
          exact absurd hB (by simp)
    · by_cases h3 : bitAt m.boundaryMask 3 = 1
      · rw [ite_eq_left (by simpa using h3)] at hC
        exact Or.inr (Or.inr ⟨h3, (Finset.mem_singleton.mp hC).symm⟩)
      · rw [ite_eq_right (by simpa using h3)] at hC
        exact absurd hC (by simp)
  · rintro (⟨e', he', heq, hbit⟩ | ⟨h2, hx⟩ | ⟨h3, hx⟩)
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ?_)))
      exact List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨e', List.mem_filter.mpr ⟨he', by simpa using hbit⟩,
          heq⟩)
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
      rw [ite_eq_left (by simpa using h2), hx]
      exact Finset.mem_singleton.mpr rfl
    · refine Finset.mem_union.mpr (Or.inr ?_)
      rw [ite_eq_left (by simpa using h3), hx]
      exact Finset.mem_singleton.mpr rfl

/-- Endpoints of a realized local edge of column `i` lie in column `i` or in
its cyclic successor. -/
theorem realizedLocalMatchingEdges_endpoints
    (W : Fin n -> ColumnKind) (i : Fin n) (m : LocalMatching)
    (e : Sym2 (WordVertex W)) (he : e ∈ realizedLocalMatchingEdges W i m)
    (v : WordVertex W) (hv : v ∈ e) :
    v.1 = i ∨ v.1 = finNextOf n i := by
  rw [mem_realizedLocalMatchingEdges_iff] at he
  rcases he with ⟨e', _, rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inl (endpoint_of_link_mem W i _ v hv)
  · exact endpoint_of_stub_mem W i (0 : Fin 2) v hv
  · exact endpoint_of_stub_mem W i (1 : Fin 2) v hv

/-! ### The glued edge set -/

/-- The glued edge set of colour `k`: the union over all columns of the
realized local edge set of the colour's local matching. -/
def glueEdgeSet (W : Fin n -> ColumnKind)
    (m : Fin 3 -> Fin n -> LocalMatching) (k : Fin 3) :
    Finset (Sym2 (WordVertex W)) :=
  Finset.univ.biUnion fun i => realizedLocalMatchingEdges W i (m k i)

/-- Seam compatibility for one colour of local matchings: each outgoing rail
bit agrees with the corresponding incoming bit of the successor column. -/
def LocalMatchingSeamCompatible
    (m : Fin n -> LocalMatching) : Prop :=
  ∀ (i : Fin n) (r : Fin 2),
    bitAt (m i).boundaryMask (rightStubBit r).val =
      bitAt (m (finNextOf n i)).boundaryMask (leftStubBit r).val

/-- The predecessor form of seam compatibility, used at a vertex in column
`i` when its incoming rail edge is charged to the previous column. -/
theorem LocalMatchingSeamCompatible.prev
    (m : Fin n -> LocalMatching) (h : LocalMatchingSeamCompatible m)
    (i : Fin n) (r : Fin 2) :
    bitAt (m (finPrevOf n i)).boundaryMask (rightStubBit r).val =
      bitAt (m i).boundaryMask (leftStubBit r).val := by
  simpa only [finNextOf_finPrevOf] using h (finPrevOf n i) r

theorem glueEdgeSet_subset_edgeFinset
    (W : Fin n -> ColumnKind) (hn : 2 ≤ n)
    (m : Fin 3 -> Fin n -> LocalMatching) (k : Fin 3) :
    glueEdgeSet W m k ⊆ (circularWordGraph W).edgeFinset := by
  intro e he
  simp only [glueEdgeSet, Finset.mem_biUnion] at he
  obtain ⟨i, _, he⟩ := he
  exact chargedColumnEdges_subset_edgeFinset W hn i
    (realizedLocalMatchingEdges_subset_chargedColumnEdges W i (m k i) he)

/-! ### A reverse local-restriction criterion -/

/-- The edges of an arbitrary global edge set selected at one local vertex.
This is the edge-set analogue of `selectedLocalIncidenceEdgeList`, which is
specialized to an already constructed `PerfectMatching`. -/
def selectedEdgeSetLocalIncidenceEdgeList
    (W : Fin n -> ColumnKind)
    (S : Finset (Sym2 (WordVertex W))) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    List (Sym2 (WordVertex W)) :=
  (localIncidenceEdgeList W i v).filter (fun edge => edge ∈ S)

lemma restrictEdgeSetToColumn_link_bit
    (W : Fin n -> ColumnKind)
    (S : Finset (Sym2 (WordVertex W))) (i : Fin n)
    (e : LocalLink) (he : e ∈ (localPoleOfColumn (W i)).links) :
    bitAt (restrictEdgeSetToColumn W i S).linkMask e.index = 1 ↔
      localLinkWordEdge W i e ∈ S := by
  exact bitAt_restrictedLinkMask_of_mem W i S e he

lemma restrictEdgeSetToColumn_stub_bit
    (W : Fin n -> ColumnKind)
    (S : Finset (Sym2 (WordVertex W))) (i : Fin n)
    (s : LocalStub) (hs : s ∈ (localPoleOfColumn (W i)).stubs) :
    bitAt (restrictEdgeSetToColumn W i S).boundaryMask s.bit = 1 ↔
      localStubWordEdge W i (localStubFinBit s) ∈ S := by
  have hsBit := localStub_bit_lt_four (W i) s hs
  let bit : Fin 4 := ⟨s.bit, hsBit⟩
  have hbit := bitAt_restrictedBoundaryMask W i S bit
  have hfin : localStubFinBit s = bit :=
    localStubFinBit_of_mem (W i) s hs
  change bitAt (restrictedBoundaryMask W i S) s.bit = 1 ↔ _
  have hval : bit.val = s.bit := rfl
  rw [← hval, hbit, ← hfin]
  split_ifs with hm
  · simp [hm]
  · simp [hm]

lemma selectedEdgeSetLocalIncidenceEdgeList_length
    (W : Fin n -> ColumnKind)
    (S : Finset (Sym2 (WordVertex W))) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    (selectedEdgeSetLocalIncidenceEdgeList W S i v).length =
      ((localPoleOfColumn (W i)).links.filter
        (fun e => decide
          (bitAt (restrictEdgeSetToColumn W i S).linkMask e.index = 1 ∧
            (e.left = v.val ∨ e.right = v.val)))).length +
      ((localPoleOfColumn (W i)).stubs.filter
        (fun s => decide
          (bitAt (restrictEdgeSetToColumn W i S).boundaryMask s.bit = 1 ∧
            s.vertex = v.val))).length := by
  unfold selectedEdgeSetLocalIncidenceEdgeList localIncidenceEdgeList
  rw [List.filter_append, List.length_append]
  congr 1
  · rw [filter_map_length, List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro e he
    have hbit := restrictEdgeSetToColumn_link_bit W S i e he
    by_cases hinc : e.left = v.val ∨ e.right = v.val <;>
      by_cases hm : localLinkWordEdge W i e ∈ S
    · simp [hinc, hm, hbit.mpr hm]
    · simp [hinc, hm, (not_iff_not.mpr hbit).mpr hm]
    · simp [hinc, hm]
    · simp [hinc, hm]
  · rw [filter_map_length, List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro s hs
    have hbit := restrictEdgeSetToColumn_stub_bit W S i s hs
    by_cases hv : s.vertex = v.val <;>
      by_cases hm : localStubWordEdge W i (localStubFinBit s) ∈ S
    · simp [hv, hm, hbit.mpr hm]
    · simp [hv, hm, (not_iff_not.mpr hbit).mpr hm]
    · simp [hv, hm]
    · simp [hv, hm]

lemma selectedEdgeSetLocalIncidenceEdgeList_toFinset
    (W : Fin n -> ColumnKind)
    (S : Finset (Sym2 (WordVertex W))) (i : Fin n)
    (v : Fin (localPoleOfColumn (W i)).vertexCount) :
    (selectedEdgeSetLocalIncidenceEdgeList W S i v).toFinset =
      localIncidenceEdges W i v ∩ S := by
  dsimp [selectedEdgeSetLocalIncidenceEdgeList, localIncidenceEdges]
  ext e
  simp [List.mem_toFinset]

/-- An edge set is globally perfect if it is a graph edge set and every
column restriction is locally perfect.  This packages the incidence-list and
`Sym2` bookkeeping independently of any particular gluing construction. -/
theorem edgeSetIsPerfectMatching_of_local_restrictions
    (W : Fin n -> ColumnKind) (hn : 3 <= n)
    (S : Finset (Sym2 (WordVertex W)))
    (hS : S ⊆ (circularWordGraph W).edgeFinset)
    (hlocal : ∀ i : Fin n,
      IsLocalPerfectMatching (localPoleOfColumn (W i))
        (restrictEdgeSetToColumn W i S)) :
    Cubic.Matching.IsPerfectMatchingEdges (circularWordGraph W) S := by
  refine ⟨hS, ?_⟩
  rintro ⟨i, x⟩
  let v : Fin (localPoleOfColumn (W i)).vertexCount :=
    (localVertexEquiv (W i)).symm x
  have hx : localVertexEquiv (W i) v = x :=
    (localVertexEquiv (W i)).apply_symm_apply x
  have hsem := (isLocalPerfectMatching_iff_semantics
    (localPoleOfColumn (W i)) (restrictEdgeSetToColumn W i S)).1 (hlocal i)
  have hcount := hsem.2.2 v.val v.isLt
  have hlen := selectedEdgeSetLocalIncidenceEdgeList_length W S i v
  rw [← hlen] at hcount
  have hnodup : (selectedEdgeSetLocalIncidenceEdgeList W S i v).Nodup :=
    (localIncidenceEdgeList_nodup W hn i v).filter _
  rw [← List.toFinset_card_of_nodup hnodup] at hcount
  rw [selectedEdgeSetLocalIncidenceEdgeList_toFinset,
    localIncidenceEdges_eq_incident W (by omega) i v] at hcount
  have hinter :
      SimpleGraph.incident (circularWordGraph W) ⟨i, localVertexEquiv (W i) v⟩ ∩ S =
        S.filter (fun edge =>
          (⟨i, localVertexEquiv (W i) v⟩ : WordVertex W) ∈ edge) := by
    ext e
    simp only [Finset.mem_inter, SimpleGraph.incident, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hinc⟩, heS⟩
      exact ⟨heS, hinc⟩
    · rintro ⟨heS, hinc⟩
      exact ⟨⟨hS heS, hinc⟩, heS⟩
  rw [hinter] at hcount
  simpa only [hx] using hcount

/-- Restricting one glued colour to a charged column recovers exactly the
local realized edge set in that column. -/
theorem glueEdgeSet_inter_chargedColumnEdges
    (W : Fin n -> ColumnKind) (hn : 3 <= n)
    (m : Fin 3 -> Fin n -> LocalMatching) (k : Fin 3) (i : Fin n) :
    glueEdgeSet W m k ∩ chargedColumnEdges W i =
      realizedLocalMatchingEdges W i (m k i) := by
  ext e
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨he, hei⟩
    simp only [glueEdgeSet, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at he
    obtain ⟨j, hej⟩ := he
    have hej' : e ∈ chargedColumnEdges W j :=
      realizedLocalMatchingEdges_subset_chargedColumnEdges W j (m k j) hej
    have hji : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (chargedColumnEdges_disjoint W hn j i hne) hej' hei
    subst j
    exact hej
  · intro he
    constructor
    · simp only [glueEdgeSet, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      exact ⟨i, he⟩
    · exact realizedLocalMatchingEdges_subset_chargedColumnEdges W i
        (m k i) he

/-- The coverage of three glued colours is the sum of their executable
charged local coverages.  No local-perfectness or seam hypothesis is needed
for this counting identity. -/
theorem glueEdgeSet_covered3Card
    (W : Fin n -> ColumnKind) (hn : 3 <= n)
    (m : Fin 3 -> Fin n -> LocalMatching) :
    (glueEdgeSet W m 0 ∪ glueEdgeSet W m 1 ∪ glueEdgeSet W m 2).card =
      ∑ i : Fin n,
        localCoverageFinset (localPoleOfColumn (W i))
          (m 0 i) (m 1 i) (m 2 i) := by
  have hn2 : 2 <= n := by omega
  have hsubset : glueEdgeSet W m 0 ∪ glueEdgeSet W m 1 ∪
      glueEdgeSet W m 2 ⊆ (circularWordGraph W).edgeFinset := by
    intro e he
    simp only [Finset.mem_union] at he
    rcases he with (he | he) | he
    · exact glueEdgeSet_subset_edgeFinset W hn2 m 0 he
    · exact glueEdgeSet_subset_edgeFinset W hn2 m 1 he
    · exact glueEdgeSet_subset_edgeFinset W hn2 m 2 he
  rw [edgeSet_card_eq_sum_inter_chargedColumnEdges W hn _ hsubset]
  apply Finset.sum_congr rfl
  intro i _hi
  calc
    ((glueEdgeSet W m 0 ∪ glueEdgeSet W m 1 ∪ glueEdgeSet W m 2) ∩
        chargedColumnEdges W i).card =
        ((glueEdgeSet W m 0 ∩ chargedColumnEdges W i) ∪
          (glueEdgeSet W m 1 ∩ chargedColumnEdges W i) ∪
          (glueEdgeSet W m 2 ∩ chargedColumnEdges W i)).card := by
            congr 1
            ext e
            simp only [Finset.mem_inter, Finset.mem_union]
            tauto
    _ = (realizedLocalMatchingEdges W i (m 0 i) ∪
          realizedLocalMatchingEdges W i (m 1 i) ∪
          realizedLocalMatchingEdges W i (m 2 i)).card := by
            rw [glueEdgeSet_inter_chargedColumnEdges W hn m 0 i,
              glueEdgeSet_inter_chargedColumnEdges W hn m 1 i,
              glueEdgeSet_inter_chargedColumnEdges W hn m 2 i]
    _ = localCoverageFinset (localPoleOfColumn (W i))
          (m 0 i) (m 1 i) (m 2 i) :=
            (localCoverageFinset_eq_realized W hn2 i
              (m 0 i) (m 1 i) (m 2 i)).symm

/-- Membership of a persistent link edge is exactly its link-mask bit. -/
theorem realizedLocalMatchingEdges_link_mem_iff
    (W : Fin n -> ColumnKind) (hn : 2 <= n) (i : Fin n)
    (m : LocalMatching) (e : LocalLink)
    (he : e ∈ (localPoleOfColumn (W i)).links) :
    localLinkWordEdge W i e ∈ realizedLocalMatchingEdges W i m ↔
      bitAt m.linkMask e.index = 1 := by
  rw [mem_realizedLocalMatchingEdges_iff]
  constructor
  · rintro (⟨e', he', heq, hbit⟩ | ⟨h, heq⟩ | ⟨h, heq⟩)
    · have hee : e' = e :=
        localLinkWordEdge_injective_on_links W i e' he' e he heq
      subst hee
      exact hbit
    · exact absurd heq.symm
        (localLinkWordEdge_ne_localStubWordEdge W hn i e (rightStubBit 0))
    · exact absurd heq.symm
        (localLinkWordEdge_ne_localStubWordEdge W hn i e (rightStubBit 1))
  · intro hbit
    exact Or.inl ⟨e, he, rfl, hbit⟩

/-- Membership of a persistent outgoing rail edge is exactly its boundary
bit. -/
theorem realizedLocalMatchingEdges_rightStub_mem_iff
    (W : Fin n -> ColumnKind) (hn : 2 <= n) (i : Fin n)
    (m : LocalMatching) (r : Fin 2) :
    localStubWordEdge W i (rightStubBit r) ∈ realizedLocalMatchingEdges W i m ↔
      bitAt m.boundaryMask (rightStubBit r).val = 1 := by
  rw [mem_realizedLocalMatchingEdges_iff]
  constructor
  · rintro (⟨e', he', heq, hbit⟩ | ⟨h, heq⟩ | ⟨h, heq⟩)
    · exact absurd heq
        (localLinkWordEdge_ne_localStubWordEdge W hn i e' (rightStubBit r))
    · have hr : (0 : Fin 2) = r :=
        localStubWordEdge_right_injective W hn i heq
      subst hr
      exact h
    · have hr : (1 : Fin 2) = r :=
        localStubWordEdge_right_injective W hn i heq
      subst hr
      exact h
  · intro h
    fin_cases r
    · exact Or.inr (Or.inl ⟨h, rfl⟩)
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

lemma localLinkWordEdge_mem_chargedColumnEdges
    (W : Fin n -> ColumnKind) (i : Fin n) (e : LocalLink)
    (he : e ∈ (localPoleOfColumn (W i)).links) :
    localLinkWordEdge W i e ∈ chargedColumnEdges W i := by
  simp only [chargedColumnEdges, Finset.mem_union]
  exact Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))

lemma localStubWordEdge_right_mem_chargedColumnEdges
    (W : Fin n -> ColumnKind) (i : Fin n) (r : Fin 2) :
    localStubWordEdge W i (rightStubBit r) ∈ chargedColumnEdges W i := by
  simp only [chargedColumnEdges, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases r <;> simp [rightStubBit]

/-- A charged edge belongs to the glued set exactly when it belongs to the
realized edge set of the same column. -/
theorem glueEdgeSet_mem_charged_iff
    (W : Fin n -> ColumnKind) (hn : 3 <= n)
    (m : Fin 3 -> Fin n -> LocalMatching) (k : Fin 3) (i : Fin n)
    (x : Sym2 (WordVertex W)) (hx : x ∈ chargedColumnEdges W i) :
    x ∈ glueEdgeSet W m k ↔ x ∈ realizedLocalMatchingEdges W i (m k i) := by
  constructor
  · intro h
    simp only [glueEdgeSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    obtain ⟨j, hj⟩ := h
    have hinj := realizedLocalMatchingEdges_subset_chargedColumnEdges W j (m k j) hj
    have hji : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (chargedColumnEdges_disjoint W hn j i hne) hinj hx
    subst hji
    exact hj
  · intro h
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩

/-- The left stub of column `i` is the right stub of its cyclic predecessor. -/
lemma localStubWordEdge_left_eq_prev_right
    (W : Fin n -> ColumnKind) (i : Fin n) (r : Fin 2) :
    localStubWordEdge W i (leftStubBit r) =
      localStubWordEdge W (finPrevOf n i) (rightStubBit r) := by
  rw [localStubWordEdge_right_eq_next_left W (finPrevOf n i) r,
    finNextOf_finPrevOf]

theorem glueEdgeSet_restrict_link_bit
    (W : Fin n -> ColumnKind) (hn : 3 <= n)
    (m : Fin 3 -> Fin n -> LocalMatching) (k : Fin 3) (i : Fin n)
    (e : LocalLink) (he : e ∈ (localPoleOfColumn (W i)).links) :
    bitAt (restrictEdgeSetToColumn W i (glueEdgeSet W m k)).linkMask e.index = 1 ↔
      bitAt (m k i).linkMask e.index = 1 := by
  rw [restrictEdgeSetToColumn_link_bit W (glueEdgeSet W m k) i e he,
    glueEdgeSet_mem_charged_iff W hn m k i _
      (localLinkWordEdge_mem_chargedColumnEdges W i e he),
    realizedLocalMatchingEdges_link_mem_iff W (by have := NeZero.pos n; omega) i
      (m k i) e he]

theorem glueEdgeSet_restrict_stub_bit
    (W : Fin n -> ColumnKind) (hn : 3 <= n)
    (m : Fin 3 -> Fin n -> LocalMatching) (k : Fin 3) (i : Fin n)
    (hseam : LocalMatchingSeamCompatible (m k)) (s : LocalStub)
    (hs : s ∈ (localPoleOfColumn (W i)).stubs) :
    bitAt (restrictEdgeSetToColumn W i (glueEdgeSet W m k)).boundaryMask s.bit = 1 ↔
      bitAt (m k i).boundaryMask s.bit = 1 := by
  have hsBit := localStub_bit_lt_four (W i) s hs
  have key : ∀ bit : Fin 4,
      localStubWordEdge W i bit ∈ glueEdgeSet W m k ↔
        bitAt (m k i).boundaryMask bit.val = 1 := by
    intro bit
    fin_cases bit
    · show localStubWordEdge W i (0 : Fin 4) ∈ glueEdgeSet W m k ↔
        bitAt (m k i).boundaryMask (0 : Fin 4).val = 1
      have h0 : localStubWordEdge W i (0 : Fin 4) =
          localStubWordEdge W (finPrevOf n i) (rightStubBit (0 : Fin 2)) := by
        rw [show (0 : Fin 4) = leftStubBit (0 : Fin 2) from rfl,
          localStubWordEdge_left_eq_prev_right]
      rw [h0, glueEdgeSet_mem_charged_iff W hn m k (finPrevOf n i) _
        (localStubWordEdge_right_mem_chargedColumnEdges W (finPrevOf n i)
          (0 : Fin 2)),
        realizedLocalMatchingEdges_rightStub_mem_iff W
          (by have := NeZero.pos n; omega) (finPrevOf n i) (m k (finPrevOf n i))
          (0 : Fin 2)]
      have hseamEq := LocalMatchingSeamCompatible.prev (m k) hseam i (0 : Fin 2)
      constructor
      · intro h1; rw [hseamEq] at h1; exact h1
      · intro h2; rw [hseamEq]; exact h2
    · show localStubWordEdge W i (1 : Fin 4) ∈ glueEdgeSet W m k ↔
        bitAt (m k i).boundaryMask (1 : Fin 4).val = 1
      have h1 : localStubWordEdge W i (1 : Fin 4) =
          localStubWordEdge W (finPrevOf n i) (rightStubBit (1 : Fin 2)) := by
        rw [show (1 : Fin 4) = leftStubBit (1 : Fin 2) from rfl,
          localStubWordEdge_left_eq_prev_right]
      rw [h1, glueEdgeSet_mem_charged_iff W hn m k (finPrevOf n i) _
        (localStubWordEdge_right_mem_chargedColumnEdges W (finPrevOf n i)
          (1 : Fin 2)),
        realizedLocalMatchingEdges_rightStub_mem_iff W
          (by have := NeZero.pos n; omega) (finPrevOf n i) (m k (finPrevOf n i))
          (1 : Fin 2)]
      have hseamEq := LocalMatchingSeamCompatible.prev (m k) hseam i (1 : Fin 2)
      constructor
      · intro h1; rw [hseamEq] at h1; exact h1
      · intro h2; rw [hseamEq]; exact h2
    · show localStubWordEdge W i (2 : Fin 4) ∈ glueEdgeSet W m k ↔
        bitAt (m k i).boundaryMask (2 : Fin 4).val = 1
      have h2 : (2 : Fin 4) = rightStubBit (0 : Fin 2) := rfl
      rw [h2, glueEdgeSet_mem_charged_iff W hn m k i _
        (localStubWordEdge_right_mem_chargedColumnEdges W i (0 : Fin 2)),
        realizedLocalMatchingEdges_rightStub_mem_iff W
          (by have := NeZero.pos n; omega) i (m k i) (0 : Fin 2)]
    · show localStubWordEdge W i (3 : Fin 4) ∈ glueEdgeSet W m k ↔
        bitAt (m k i).boundaryMask (3 : Fin 4).val = 1
      have h3 : (3 : Fin 4) = rightStubBit (1 : Fin 2) := rfl
      rw [h3, glueEdgeSet_mem_charged_iff W hn m k i _
        (localStubWordEdge_right_mem_chargedColumnEdges W i (1 : Fin 2)),
        realizedLocalMatchingEdges_rightStub_mem_iff W
          (by have := NeZero.pos n; omega) i (m k i) (1 : Fin 2)]
  have hval : (localStubFinBit s).val = s.bit := by
    simp [localStubFinBit, Nat.mod_eq_of_lt hsBit]
  rw [restrictEdgeSetToColumn_stub_bit W (glueEdgeSet W m k) i s hs,
    key (localStubFinBit s), hval]

theorem glueEdgeSet_restrict_isLocalPerfectMatching
    (W : Fin n -> ColumnKind) (hn : 3 <= n)
    (m : Fin 3 -> Fin n -> LocalMatching)
    (hperfect : forall k i, IsLocalPerfectMatching
      (localPoleOfColumn (W i)) (m k i))
    (hseam : forall k, LocalMatchingSeamCompatible (m k))
    (k : Fin 3) (i : Fin n) :
    IsLocalPerfectMatching (localPoleOfColumn (W i))
      (restrictEdgeSetToColumn W i (glueEdgeSet W m k)) := by
  have hsem := (isLocalPerfectMatching_iff_semantics
    (localPoleOfColumn (W i)) (m k i)).mp (hperfect k i)
  rw [isLocalPerfectMatching_iff_semantics]
  obtain ⟨hpl, hps, hpc⟩ := hsem
  refine ⟨?_, ?_, ?_⟩
  · intro j hj hbit
    obtain ⟨e, he, _, hidx⟩ :=
      (bitAt_restrictedLinkMask W i (glueEdgeSet W m k) j).mp hbit
    exact ⟨e, he, hidx⟩
  · intro b hb hbit
    obtain ⟨s, hs, rfl⟩ :=
      restrictedBoundaryMask_bit_has_stub W i (glueEdgeSet W m k) b hbit
    exact ⟨s, hs, rfl⟩
  · intro v hv
    have hcongrL : ((localPoleOfColumn (W i)).links.filter
        (fun e => bitAt (restrictEdgeSetToColumn W i (glueEdgeSet W m k)).linkMask
          e.index = 1 ∧ (e.left = v ∨ e.right = v))).length =
      ((localPoleOfColumn (W i)).links.filter
        (fun e => bitAt (m k i).linkMask e.index = 1 ∧
          (e.left = v ∨ e.right = v))).length := by
      apply congrArg List.length
      apply List.filter_congr
      intro e he
      simp [glueEdgeSet_restrict_link_bit W hn m k i e he]
    have hcongrS : ((localPoleOfColumn (W i)).stubs.filter
        (fun s => bitAt (restrictEdgeSetToColumn W i (glueEdgeSet W m k)).boundaryMask
          s.bit = 1 ∧ s.vertex = v)).length =
      ((localPoleOfColumn (W i)).stubs.filter
        (fun s => bitAt (m k i).boundaryMask s.bit = 1 ∧
          s.vertex = v)).length := by
      apply congrArg List.length
      apply List.filter_congr
      intro s hs
      simp [glueEdgeSet_restrict_stub_bit W hn m k i (hseam k) s hs]
    rw [hcongrL, hcongrS]
    exact hpc v hv

/-! ### Small counting helpers -/

/-- The number of stubs of local vertex `u` selected by a boundary mask is the
sum of the four per-bit selection indicators. -/
theorem stubSel_length_eq_sum_bits (k : ColumnKind) (mask : Nat) (u : Nat)
    (hu : u < (localPoleOfColumn k).vertexCount) :
    ((localPoleOfColumn k).stubs.filter
        (fun s => bitAt mask s.bit = 1 ∧ s.vertex = u)).length =
      (((if bitAt mask 0 = 1 ∧
            localStubRel (localPoleOfColumn k) ⟨u, hu⟩ ⟨0, by omega⟩ then 1 else 0) +
          (if bitAt mask 1 = 1 ∧
            localStubRel (localPoleOfColumn k) ⟨u, hu⟩ ⟨1, by omega⟩ then 1 else 0)) +
        ((if bitAt mask 2 = 1 ∧
            localStubRel (localPoleOfColumn k) ⟨u, hu⟩ ⟨2, by omega⟩ then 1 else 0) +
          (if bitAt mask 3 = 1 ∧
            localStubRel (localPoleOfColumn k) ⟨u, hu⟩ ⟨3, by omega⟩ then 1 else 0))) := by
  cases k <;> cases u <;>
    simp [localPoleOfColumn, tPole, bPole, rPole, localStubRel,
      List.filter_cons] <;>
    split_ifs <;> simp

/-! ### Status

The remaining obligations of the gluing programme (tracked in
`LEAN_HANDOFF.md`) are:

DONE (this session): the local-restriction theorem is complete.  The mask-bit
lemmas `glueEdgeSet_restrict_link_bit` and `glueEdgeSet_restrict_stub_bit`
reduce every restricted bit of the glued set to the corresponding bit of
`m k i` (left stubs via `localStubWordEdge_left_eq_prev_right` and
`LocalMatchingSeamCompatible.prev`, links and right stubs via the charged
membership criterion `glueEdgeSet_mem_charged_iff` and
`glueEdgeSet_inter_chargedColumnEdges`).  Then
`glueEdgeSet_restrict_isLocalPerfectMatching` transfers the one-incidence
clause of `m k i` with two `List.filter_congr` steps, and the support clauses
follow from `bitAt_restrictedLinkMask` and
`restrictedBoundaryMask_bit_has_stub`.

The counting half, `glueEdgeSet_covered3Card`, and the local-restriction
theorem `glueEdgeSet_restrict_isLocalPerfectMatching` are complete. The
macro-pair adapter and both former matching obligations in
`CC3Transfer.lean` are also complete. The remaining cyclic-connectivity-3
work is structural and is listed in `LEAN_HANDOFF.md`.
-/

end SnarkBounds
