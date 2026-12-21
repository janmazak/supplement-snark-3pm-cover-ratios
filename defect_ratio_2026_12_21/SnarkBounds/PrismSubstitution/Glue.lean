module

public import SnarkBounds.PrismSubstitution.Model

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.PrismSubstitution

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {B : (i : I) → SimpleGraph (V i)}
variable [∀ i, DecidableRel (B i).Adj]
variable {d : (i : I) → V i} {G : SimpleGraph (PrismSubstitutionVertex V d)}
variable [Fintype (PrismSubstitutionVertex V d)] [DecidableEq (PrismSubstitutionVertex V d)]
variable [DecidableRel G.Adj]

/-- In each piece, choose the local matching that contains its edge of colour `c` at `d i`. -/
noncomputable def selectedIndex (D : PrismSubstitution B d G)
    (M : (i : I) → Fin 3 → Cubic.Matching.PerfectMatchingEdges (B i))
    (hcover : ∀ i c, ∃ j, (D.portEdge i c).val ∈ (M i j).val)
    (i : I) (c : Fin 3) : Fin 3 := Classical.choose (hcover i c)

omit [Fintype I] [DecidableEq I] [Fintype (PrismSubstitutionVertex V d)]
  [DecidableEq (PrismSubstitutionVertex V d)] [DecidableRel G.Adj] in
lemma selectedIndex_mem (D : PrismSubstitution B d G)
    (M : (i : I) → Fin 3 → Cubic.Matching.PerfectMatchingEdges (B i))
    (hcover : ∀ i c, ∃ j, (D.portEdge i c).val ∈ (M i j).val)
    (i : I) (c : Fin 3) :
    (D.portEdge i c).val ∈ (M i (D.selectedIndex M hcover i c)).val :=
  Classical.choose_spec (hcover i c)

omit [Fintype I] [DecidableEq I] [Fintype (PrismSubstitutionVertex V d)]
  [DecidableEq (PrismSubstitutionVertex V d)] [DecidableRel G.Adj] in
lemma portEdge_eq_of_mem_same_matching (D : PrismSubstitution B d G)
    (i : I) (N : Cubic.Matching.PerfectMatchingEdges (B i)) {c c' : Fin 3}
    (hc : (D.portEdge i c).val ∈ N.val) (hc' : (D.portEdge i c').val ∈ N.val) :
    D.portEdge i c = D.portEdge i c' := by
  classical
  let T := N.val.filter (fun e => d i ∈ e)
  have hcard : T.card = 1 := by
    simpa [T] using N.property.2 (d i)
  have he : (D.portEdge i c).val ∈ T := by
    exact Finset.mem_filter.mpr ⟨hc, (D.port i c).property⟩
  have he' : (D.portEdge i c').val ∈ T := by
    exact Finset.mem_filter.mpr ⟨hc', (D.port i c').property⟩
  obtain ⟨e, hT⟩ := Finset.card_eq_one.mp hcard
  rw [hT] at he he'
  have hval := (Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp he').symm
  exact Subtype.ext hval

omit [Fintype I] [DecidableEq I] [Fintype (PrismSubstitutionVertex V d)]
  [DecidableEq (PrismSubstitutionVertex V d)] [DecidableRel G.Adj] in
private lemma selectedIndex_injective (D : PrismSubstitution B d G)
    (M : (i : I) → Fin 3 → Cubic.Matching.PerfectMatchingEdges (B i))
    (hcover : ∀ i c, ∃ j, (D.portEdge i c).val ∈ (M i j).val)
    (i : I) : Function.Injective (D.selectedIndex M hcover i) := by
  intro c c' hsame
  have hport := portEdge_eq_of_mem_same_matching D i (M i (D.selectedIndex M hcover i c))
    (selectedIndex_mem D M hcover i c)
    (by simpa [hsame] using selectedIndex_mem D M hcover i c')
  have hpeq : D.portEdge i c = D.portEdge i c' := hport
  have hsub : D.port i c = D.port i c' := Subtype.ext hpeq
  exact (D.port i).injective hsub

noncomputable def selectedEquiv (D : PrismSubstitution B d G)
    (M : (i : I) → Fin 3 → Cubic.Matching.PerfectMatchingEdges (B i))
    (hcover : ∀ i c, ∃ j, (D.portEdge i c).val ∈ (M i j).val)
    (i : I) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective (D.selectedIndex M hcover i) <| by
    exact ⟨selectedIndex_injective D M hcover i,
      (Finite.injective_iff_surjective).mp (selectedIndex_injective D M hcover i)⟩

/-- The edges obtained by taking, in every piece, the matching whose `c`-port
is selected. -/
noncomputable def glueEdges (D : PrismSubstitution B d G)
    (M : (i : I) → Fin 3 → Cubic.Matching.PerfectMatchingEdges (B i))
    (hcover : ∀ i c, ∃ j, (D.portEdge i c).val ∈ (M i j).val)
    (c : Fin 3) : Finset (Sym2 (PrismSubstitutionVertex V d)) := by
  classical
  exact (Finset.univ.filter (fun f : Σ i, (B i).edgeSet =>
    f.2.val ∈ (M f.1 (D.selectedIndex M hcover f.1 c)).val)).image
      (fun f => (D.edgeCopy f).val)

omit [DecidableEq I] [Fintype (PrismSubstitutionVertex V d)]
  [DecidableRel G.Adj] in
lemma mem_glueEdges (D : PrismSubstitution B d G)
    (M : (i : I) → Fin 3 → Cubic.Matching.PerfectMatchingEdges (B i))
    (hcover : ∀ i c, ∃ j, (D.portEdge i c).val ∈ (M i j).val)
    (c : Fin 3) (i : I) (e : (B i).edgeSet) :
    D.copy i e ∈ D.glueEdges M hcover c ↔
      e.val ∈ (M i (D.selectedIndex M hcover i c)).val := by
  classical
  simp only [glueEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, hcopy⟩
    have hpair : f = ⟨i, e⟩ := D.edgeCopy.injective (Subtype.ext hcopy)
    subst f
    exact hf
  · intro he
    exact ⟨⟨i, e⟩, he, rfl⟩

noncomputable def glue (D : PrismSubstitution B d G)
    (M : (i : I) → Fin 3 → Cubic.Matching.PerfectMatchingEdges (B i))
    (hcover : ∀ i c, ∃ j, (D.portEdge i c).val ∈ (M i j).val)
    (c : Fin 3) : Cubic.Matching.PerfectMatchingEdges G := by
  classical
  refine ⟨D.glueEdges M hcover c, ?_⟩
  constructor
  · intro e he
    simp only [glueEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨f, _, hcopy⟩ := he
    rw [← hcopy]
    exact SimpleGraph.mem_edgeFinset.mpr (D.edgeCopy f).property
  · intro z
    cases z with
    | inr v =>
      let i := v.1
      let N := M i (D.selectedIndex M hcover i c)
      let localIncident := N.val.filter (fun e => v.2.1 ∈ e)
      obtain ⟨e₀, heq⟩ := Finset.card_eq_one.mp (N.property.2 v.2.1)
      have he₀mem : e₀ ∈ localIncident := by
        change e₀ ∈ N.val.filter (fun e => v.2.1 ∈ e)
        rw [heq]
        simp
      have he₀data := Finset.mem_filter.mp he₀mem
      let e : (B i).edgeSet := ⟨e₀,
        SimpleGraph.mem_edgeFinset.mp (N.property.1 he₀data.1)⟩
      have heinc : v.2.1 ∈ e.val := he₀data.2
      have hfilter : (D.glueEdges M hcover c).filter
          (fun edge => (Sum.inr v : PrismSubstitutionVertex V d) ∈ edge) =
          {D.copy i e} := by
        ext edge
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hedge, hz⟩
          simp only [glueEdges, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hedge
          obtain ⟨f, hselected, hcopy⟩ := hedge
          have hz' : (Sum.inr v : PrismSubstitutionVertex V d) ∈ (D.edgeCopy f).val := by
            simpa only [hcopy] using hz
          obtain ⟨e', hf, hv⟩ := (D.piece_inc i v.2 f).mp hz'
          subst f
          change e'.val ∈ N.val at hselected
          have he' : e'.val ∈ localIncident := Finset.mem_filter.mpr ⟨hselected, hv⟩
          change e'.val ∈ N.val.filter (fun e => v.2.1 ∈ e) at he'
          rw [heq] at he'
          have he'e : e' = e := Subtype.ext (Finset.mem_singleton.mp he')
          subst e'
          simpa [copy] using hcopy.symm
        · intro hedge
          subst edge
          have hselected : e.val ∈ N.val := he₀data.1
          have hmem : D.copy i e ∈ D.glueEdges M hcover c :=
            (D.mem_glueEdges M hcover c i e).2 hselected
          have hz' : (Sum.inr v : PrismSubstitutionVertex V d) ∈ (D.edgeCopy ⟨i, e⟩).val :=
            (D.piece_inc i v.2 ⟨i, e⟩).2 ⟨e, rfl, heinc⟩
          exact ⟨hmem, by simpa [copy] using hz'⟩
      rw [hfilter]
      simp
    | inl y =>
      let i := (D.join c).symm y
      let e := D.portEdge i c
      have hselected : e.val ∈ (M i (D.selectedIndex M hcover i c)).val :=
        D.selectedIndex_mem M hcover i c
      have hmem : D.copy i e ∈ D.glueEdges M hcover c :=
        (D.mem_glueEdges M hcover c i e).2 hselected
      have hincident : (Sum.inl y : PrismSubstitutionVertex V d) ∈ (D.copy i e) := by
        unfold copy
        apply (D.outer_inc y ⟨i, e⟩).2
        refine ⟨c, ?_⟩
        simp [i, e, portEdge]
      have hfilter : (D.glueEdges M hcover c).filter
          (fun edge => (Sum.inl y : PrismSubstitutionVertex V d) ∈ edge) =
          {D.copy i e} := by
        ext edge
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hedge, hz⟩
          simp only [glueEdges, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at hedge
          obtain ⟨f, hselected, hcopy⟩ := hedge
          have hz' : (Sum.inl y : PrismSubstitutionVertex V d) ∈ (D.edgeCopy f).val := by
            simpa only [hcopy] using hz
          obtain ⟨c', hf⟩ := (D.outer_inc y f).mp hz'
          subst f
          let i' := (D.join c').symm y
          have hmatchC : (D.portEdge i' c).val ∈ (M i' (D.selectedIndex M hcover i' c)).val :=
            D.selectedIndex_mem M hcover i' c
          have hmatchC' : (D.portEdge i' c').val ∈
              (M i' (D.selectedIndex M hcover i' c)).val := by
            simpa [i', portEdge] using hselected
          have hports := portEdge_eq_of_mem_same_matching D i'
            (M i' (D.selectedIndex M hcover i' c)) hmatchC hmatchC'
          have hcolors : c = c' := (D.port i').injective (Subtype.ext hports)
          subst c'
          have hi : i' = i := by simp [i', i]
          subst i'
          have hcopy' : D.copy i e = edge := by
            simpa [copy, e, portEdge] using hcopy
          exact hcopy'.symm
        · intro hedge
          subst edge
          exact ⟨hmem, hincident⟩
      rw [hfilter]
      simp

omit [DecidableEq I] in
/-- Every local matching appears in the three glued matchings, with its
port colour determining where it is used. -/
theorem mem_glue_union (D : PrismSubstitution B d G)
    (M : (i : I) → Fin 3 → Cubic.Matching.PerfectMatchingEdges (B i))
    (hcover : ∀ i c, ∃ j, (D.portEdge i c).val ∈ (M i j).val)
    (i : I) (e : (B i).edgeSet) :
    (∃ c, D.copy i e ∈ (D.glue M hcover c).val) ↔
      ∃ j, e.val ∈ (M i j).val := by
  constructor
  · rintro ⟨c, he⟩
    exact ⟨D.selectedIndex M hcover i c,
      (D.mem_glueEdges M hcover c i e).mp he⟩
  · rintro ⟨j, hj⟩
    refine ⟨(D.selectedEquiv M hcover i).symm j, ?_⟩
    change D.copy i e ∈ D.glueEdges M hcover _
    apply (D.mem_glueEdges M hcover _ i e).2
    have hindex : D.selectedIndex M hcover i ((D.selectedEquiv M hcover i).symm j) = j := by
      change (D.selectedEquiv M hcover i) ((D.selectedEquiv M hcover i).symm j) = j
      exact (D.selectedEquiv M hcover i).apply_symm_apply j
    rw [hindex]
    exact hj

end SnarkBounds.PrismSubstitution
