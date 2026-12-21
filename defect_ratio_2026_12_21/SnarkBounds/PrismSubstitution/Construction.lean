module

public import SnarkBounds.PrismSubstitution.Model

@[expose] public section

open Classical

namespace SnarkBounds

open SimpleGraph

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (B : (i : I) → SimpleGraph (V i)) [∀ i, DecidableRel (B i).Adj]
variable (d : (i : I) → V i)

def attachmentColor
    (port : (i : I) → Fin 3 ≃ {e : (B i).edgeSet // d i ∈ e.val})
    (i : I) (e : (B i).edgeSet) : Fin 3 :=
  if h : d i ∈ e.val then (port i).symm ⟨e, h⟩ else 0

def attachmentVertex (join : Fin 3 → I ≃ I)
    (i : I) (c : Fin 3) (v : V i) : PrismSubstitutionVertex V d := by
  classical
  by_cases hv : v = d i
  · exact Sum.inl (join c i)
  · exact Sum.inr ⟨i, ⟨v, hv⟩⟩

def attachmentImage (join : Fin 3 → I ≃ I)
    (port : (i : I) → Fin 3 ≃ {e : (B i).edgeSet // d i ∈ e.val})
    (f : Σ i, (B i).edgeSet) : Sym2 (PrismSubstitutionVertex V d) :=
  Sym2.map (attachmentVertex (d := d) join f.1
    (attachmentColor (B := B) (d := d) port f.1 f.2)) f.2.1

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] in
lemma attachmentVertex_injective (join : Fin 3 → I ≃ I) (i : I) (c : Fin 3) :
    Function.Injective (attachmentVertex (d := d) join i c) := by
  intro u v huv
  by_cases hu : u = d i <;> by_cases hv : v = d i
  · simp [attachmentVertex, hu, hv] at huv
    exact hu.trans hv.symm
  · simp [attachmentVertex, hu, hv] at huv
  · simp [attachmentVertex, hu, hv] at huv
  · simp [attachmentVertex, hu, hv] at huv
    exact huv

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] in
lemma attachmentVertex_eq_outer_iff (join : Fin 3 → I ≃ I)
    (i : I) (c : Fin 3) (v : V i) (y : I) :
    attachmentVertex (d := d) join i c v = Sum.inl y ↔ v = d i ∧ join c i = y := by
  constructor
  · intro h
    by_cases hv : v = d i
    · simp [attachmentVertex, hv] at h
      exact ⟨hv, h⟩
    · simp [attachmentVertex, hv] at h
  · rintro ⟨rfl, rfl⟩
    simp [attachmentVertex]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] in
lemma attachmentVertex_eq_inner (join : Fin 3 → I ≃ I)
    (i : I) (c : Fin 3) (v : V i) (j : I) (w : {w : V j // w ≠ d j})
    (h : attachmentVertex (d := d) join i c v = Sum.inr ⟨j, w⟩) : i = j := by
  by_cases hv : v = d i
  · simp [attachmentVertex, hv] at h
  · simp [attachmentVertex, hv] at h
    exact h.1

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, DecidableRel (B i).Adj] in
lemma attachmentImage_not_diag (join : Fin 3 → I ≃ I)
    (port : (i : I) → Fin 3 ≃ {e : (B i).edgeSet // d i ∈ e.val})
    (f : Σ i, (B i).edgeSet) : attachmentImage (B := B) (d := d) join port f ∉
      Sym2.diagSet := by
  obtain ⟨i, e⟩ := f
  obtain ⟨u, v, he⟩ := SimpleGraph.sym2_exists e.1
  have huv : u ≠ v := by
    intro h
    have hadj : (B i).Adj u v := by
      simpa [he, SimpleGraph.mem_edgeSet] using e.2
    exact hadj.ne h
  have hinj := attachmentVertex_injective (d := d) join i
    (attachmentColor (B := B) (d := d) port i e)
  rw [attachmentImage, he]
  simp only [Sym2.map_mk, Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
  exact fun h => huv (hinj h)

def restoreVertex (i : I) : PrismSubstitutionVertex V d → V i
  | Sum.inl _ => d i
  | Sum.inr ⟨j, v⟩ => if h : j = i then h ▸ v.1 else d i

omit [Fintype I] [∀ i, Fintype (V i)] in
lemma restore_attachmentVertex (join : Fin 3 → I ≃ I) (i : I) (c : Fin 3)
    (v : V i) : restoreVertex (d := d) i (attachmentVertex (d := d) join i c v) = v := by
  by_cases hv : v = d i <;> simp [attachmentVertex, restoreVertex, hv]

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableRel (B i).Adj] in
lemma attachmentImage_restore (join : Fin 3 → I ≃ I)
    (port : (i : I) → Fin 3 ≃ {e : (B i).edgeSet // d i ∈ e.val})
    (i : I) (e : (B i).edgeSet) :
    Sym2.map (restoreVertex (d := d) i) (attachmentImage (B := B) (d := d) join port ⟨i, e⟩) = e.1 := by
  rw [attachmentImage, Sym2.map_map]
  have hfun : restoreVertex (d := d) i ∘ attachmentVertex (d := d) join i
      (attachmentColor (B := B) (d := d) port i e) = id := by
    funext v
    exact restore_attachmentVertex (d := d) join i _ v
  rw [hfun, Sym2.map_id]
  rfl

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, DecidableRel (B i).Adj] in
lemma attachmentImage_inner_index (join : Fin 3 → I ≃ I)
    (port : (i : I) → Fin 3 ≃ {e : (B i).edgeSet // d i ∈ e.val})
    (f : Σ i, (B i).edgeSet) (i : I) (v : {v : V i // v ≠ d i})
    (h : (Sum.inr ⟨i, v⟩ : PrismSubstitutionVertex V d) ∈
      attachmentImage (B := B) (d := d) join port f) : f.1 = i := by
  obtain ⟨x, hx, hxv⟩ := Sym2.mem_map.mp h
  exact attachmentVertex_eq_inner (d := d) join f.1
    (attachmentColor (B := B) (d := d) port f.1 f.2) x i v hxv

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, DecidableRel (B i).Adj] in
lemma attachmentImage_exists_inner (join : Fin 3 → I ≃ I)
    (port : (i : I) → Fin 3 ≃ {e : (B i).edgeSet // d i ∈ e.val})
    (f : Σ i, (B i).edgeSet) :
    ∃ v : {v : V f.1 // v ≠ d f.1},
      (Sum.inr ⟨f.1, v⟩ : PrismSubstitutionVertex V d) ∈
        attachmentImage (B := B) (d := d) join port f := by
  obtain ⟨u, v, he⟩ := SimpleGraph.sym2_exists f.2.1
  have huv : u ≠ v := by
    intro h
    have hadj : (B f.1).Adj u v := by
      simpa [he, SimpleGraph.mem_edgeSet] using f.2.2
    exact hadj.ne h
  by_cases hu : u = d f.1
  · have hv : v ≠ d f.1 := by
      intro h
      exact huv (hu.trans h.symm)
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [attachmentImage, he, Sym2.map_mk]
    simp [attachmentVertex, hv, Sym2.mem_iff]
  · refine ⟨⟨u, hu⟩, ?_⟩
    rw [attachmentImage, he, Sym2.map_mk]
    simp [attachmentVertex, hu, Sym2.mem_iff]

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableRel (B i).Adj] in
lemma attachmentImage_injective (join : Fin 3 → I ≃ I)
    (port : (i : I) → Fin 3 ≃ {e : (B i).edgeSet // d i ∈ e.val}) :
    Function.Injective (attachmentImage (B := B) (d := d) join port) := by
  intro f g hfg
  obtain ⟨i, e⟩ := f
  obtain ⟨j, q⟩ := g
  obtain ⟨v, hv⟩ := attachmentImage_exists_inner (B := B) (d := d) join port ⟨i, e⟩
  have hv' : (Sum.inr ⟨i, v⟩ : PrismSubstitutionVertex V d) ∈
      attachmentImage (B := B) (d := d) join port ⟨j, q⟩ := by
    rw [← hfg]
    exact hv
  have hij : i = j := by
    have hleft := attachmentImage_inner_index (B := B) (d := d) join port ⟨i, e⟩ i v hv
    have hright := attachmentImage_inner_index (B := B) (d := d) join port ⟨j, q⟩ i v hv'
    exact hleft.trans hright.symm
  subst j
  have hedge := congrArg (Sym2.map (restoreVertex (d := d) i)) hfg
  rw [attachmentImage_restore (B := B) (d := d) join port i e,
    attachmentImage_restore (B := B) (d := d) join port i q] at hedge
  have heq : e = q := Subtype.ext hedge
  cases heq
  rfl

noncomputable def attachmentGraph (join : Fin 3 → I ≃ I)
    (port : (i : I) → Fin 3 ≃ {e : (B i).edgeSet // d i ∈ e.val}) :
    SimpleGraph (PrismSubstitutionVertex V d) := by
  classical
  exact SimpleGraph.fromEdgeSet (Set.range (attachmentImage (B := B) (d := d) join port))

noncomputable def attachmentEdgeEquiv (join : Fin 3 → I ≃ I)
    (port : (i : I) → Fin 3 ≃ {e : (B i).edgeSet // d i ∈ e.val})
    (hinj : Function.Injective (attachmentImage (B := B) (d := d) join port)) :
    (Σ i, (B i).edgeSet) ≃ (attachmentGraph (B := B) (d := d) join port).edgeSet := by
  classical
  let toEdges : (Σ i, (B i).edgeSet) →
      (attachmentGraph (B := B) (d := d) join port).edgeSet := fun f =>
    ⟨attachmentImage (B := B) (d := d) join port f, by
      rw [attachmentGraph, SimpleGraph.edgeSet_fromEdgeSet]
      exact (Set.mem_sdiff _).mpr ⟨Set.mem_range_self f,
        attachmentImage_not_diag (B := B) (d := d) join port f⟩⟩
  apply Equiv.ofBijective toEdges
  constructor
  · intro f g h
    apply hinj
    exact congrArg Subtype.val h
  · intro e
    have hmem : e.1 ∈ Set.range (attachmentImage (B := B) (d := d) join port) := by
      have h' : e.1 ∈ (attachmentGraph (B := B) (d := d) join port).edgeSet := e.2
      simp only [attachmentGraph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff] at h'
      exact h'.1
    obtain ⟨f, hf⟩ := hmem
    refine ⟨f, ?_⟩
    apply Subtype.ext
    exact hf

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]
  [∀ i, DecidableRel (B i).Adj] in
@[simp]
lemma attachmentEdgeEquiv_val (join : Fin 3 → I ≃ I)
    (port : (i : I) → Fin 3 ≃ {e : (B i).edgeSet // d i ∈ e.val})
    (hinj : Function.Injective (attachmentImage (B := B) (d := d) join port))
    (f : Σ i, (B i).edgeSet) :
    (attachmentEdgeEquiv (B := B) (d := d) join port hinj f).val =
      attachmentImage (B := B) (d := d) join port f := rfl

noncomputable def ofAttachments (join : Fin 3 → I ≃ I)
    (port : (i : I) → Fin 3 ≃ {e : (B i).edgeSet // d i ∈ e.val})
    (hinj : Function.Injective (attachmentImage (B := B) (d := d) join port)) :
    PrismSubstitution B d (attachmentGraph (B := B) (d := d) join port) where
  join := join
  port := port
  edgeCopy := attachmentEdgeEquiv (B := B) (d := d) join port hinj
  piece_inc := by
    intro i v f
    rw [attachmentEdgeEquiv_val]
    constructor
    · intro h
      obtain ⟨x, hx, hxeq⟩ := Sym2.mem_map.mp h
      obtain ⟨j, e⟩ := f
      have hji := attachmentVertex_eq_inner (d := d) join j
        (attachmentColor (B := B) (d := d) port j e) x i v hxeq
      subst i
      have hx' : x = v.val := by
        have hinner : attachmentVertex (d := d) join j
            (attachmentColor (B := B) (d := d) port j e) v.val =
            Sum.inr ⟨j, v⟩ := by
          simp [attachmentVertex, v.property]
        exact (attachmentVertex_injective (d := d) join j _)
          (hxeq.trans hinner.symm)
      refine ⟨e, rfl, ?_⟩
      simpa [hx'] using hx
    · rintro ⟨e, hfeq, hv⟩
      subst f
      apply Sym2.mem_map.mpr
      refine ⟨v.val, hv, ?_⟩
      simp [attachmentVertex, v.property]
  outer_inc := by
    intro y f
    rw [attachmentEdgeEquiv_val]
    constructor
    · intro h
      obtain ⟨x, hx, hxeq⟩ := Sym2.mem_map.mp h
      obtain ⟨i, e⟩ := f
      obtain ⟨hxd, hy⟩ := (attachmentVertex_eq_outer_iff (d := d) join i
        (attachmentColor (B := B) (d := d) port i e) x y).mp hxeq
      generalize hc : attachmentColor (B := B) (d := d) port i e = c at *
      have hindex : i = (join c).symm y := by
        calc
          i = (join c).symm ((join c) i) := by simp
          _ = (join c).symm y := congrArg (join c).symm hy
      have hport : (port i c).val = e := by
        have hde : d i ∈ e.1 := by simpa [hxd] using hx
        have hcolor : c = (port i).symm ⟨e, hde⟩ := by
          calc
            c = attachmentColor (B := B) (d := d) port i e := hc.symm
            _ = (port i).symm ⟨e, hde⟩ := by simp [attachmentColor, hde]
        have heq : port i c = ⟨e, hde⟩ := by
          rw [hcolor]
          exact Equiv.apply_symm_apply (port i) ⟨e, hde⟩
        exact congrArg Subtype.val heq
      refine ⟨c, ?_⟩
      calc
        (⟨i, e⟩ : Σ j, (B j).edgeSet) = ⟨i, (port i c).val⟩ :=
          congrArg (Sigma.mk i) hport.symm
        _ = ⟨(join c).symm y, (port ((join c).symm y) c).val⟩ :=
          congrArg (fun j => (⟨j, (port j c).val⟩ : Σ j, (B j).edgeSet)) hindex
    · rintro ⟨c, hf⟩
      subst f
      apply Sym2.mem_map.mpr
      let i := (join c).symm y
      let e := (port i c).val
      have he : d i ∈ e.1 := (port i c).property
      have hcol : attachmentColor (B := B) (d := d) port i e = c := by
        simp [attachmentColor, e, he]
      refine ⟨d i, he, ?_⟩
      rw [hcol]
      simp [attachmentVertex, i]

end SnarkBounds
