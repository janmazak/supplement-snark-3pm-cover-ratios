module

public import SnarkBounds.PrismSubstitution.Endpoints
public import SnarkBounds.PrismSubstitution.Host
public import SnarkBounds.BoundaryMembership

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.PrismSubstitution

variable {I : Type*} {V : I → Type*} {B : (i : I) → SimpleGraph (V i)}
  {d : (i : I) → V i} {G : SimpleGraph (PrismSubstitutionVertex V d)}

private def shore {W : Type*} [Fintype W] (side : W → Bool) : Finset W :=
  univ.filter fun x => side x = true

private theorem edge_crosses {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (side : W → Bool)
    (e : H.edgeSet) {u v : W} (he : e.val = s(u, v)) :
    e.val ∈ H.edgeBoundary (shore side) ↔ side u ≠ side v := by
  have hadj := e.property
  rw [he, SimpleGraph.mem_edgeSet] at hadj
  rw [he, pair_mem_boundary_iff_adj]
  cases hu : side u <;> cases hv : side v <;> simp [shore, hu, hv, hadj]

private theorem boundary_ge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.EdgeBoundaryAtLeast 3)
    (side : W → Bool) (u v : W) (h : side u ≠ side v) :
    3 ≤ (H.edgeBoundary (shore side)).card := by
  apply hH
  · cases hu : side u
    · exact ⟨v, by cases hv : side v <;> simp_all [shore]⟩
    · exact ⟨u, by simp [shore, hu]⟩
  · cases hu : side u
    · exact ⟨u, by simp [shore, hu]⟩
    · exact ⟨v, by cases hv : side v <;> simp_all [shore]⟩

private theorem majority (s : Fin 3 → Bool) :
    ∃ b : Bool, ((univ : Finset (Fin 3)).filter (fun c => s c ≠ b)).card ≤ 1 := by
  let S : Finset (Fin 3) := univ.filter fun c => s c = true
  by_cases h : S.card ≤ 1
  · refine ⟨false, ?_⟩
    have heq : (univ.filter fun c => s c ≠ false) = S := by
      ext c
      cases hs : s c <;> simp [S, hs]
    rwa [heq]
  · refine ⟨true, ?_⟩
    have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 3)))
      (fun c => s c = true)
    change S.card + ((univ : Finset (Fin 3)).filter (fun c => s c ≠ true)).card =
      (univ : Finset (Fin 3)).card at hc
    simp only [card_univ, Fintype.card_fin] at hc
    omega

section Transfer

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, DecidableRel (B i).Adj] [DecidableRel G.Adj]

private def pieceSide (side : PrismSubstitutionVertex V d → Bool)
    (i : I) (b : Bool) (v : V i) : Bool :=
  if hv : v ≠ d i then side (.inr ⟨i, ⟨v, hv⟩⟩) else b

private theorem link_crosses (D : PrismSubstitution B d G)
    (side : PrismSubstitutionVertex V d → Bool) (i : I) (b : Bool)
    (e : (B i).edgeSet) (he : d i ∉ e.val) :
    D.copy i e ∈ G.edgeBoundary (shore side) ↔
      e.val ∈ (B i).edgeBoundary (shore (pieceSide side i b)) := by
  obtain ⟨u, v, h⟩ := sym2_exists e.val
  have hu : u ≠ d i := by
    rintro rfl
    exact he (by simp [h])
  have hv : v ≠ d i := by
    rintro rfl
    exact he (by simp [h])
  change (D.edgeCopy ⟨i, e⟩).val ∈ _ ↔ _
  rw [edge_crosses G side (D.edgeCopy ⟨i, e⟩) (D.copy_link_eq_pair i ⟨u, hu⟩ ⟨v, hv⟩ e h),
    edge_crosses (B i) _ e h]
  simp [pieceSide, hu, hv]

omit [Fintype I] [DecidableEq I] [DecidableRel G.Adj] in
private theorem port_crosses (D : PrismSubstitution B d G)
    (side : PrismSubstitutionVertex V d → Bool) (i : I) (b : Bool) (c : Fin 3) :
    (D.portEdge i c).val ∈ (B i).edgeBoundary (shore (pieceSide side i b)) ↔
      b ≠ side (.inr ⟨i, D.innerEnd i c⟩) := by
  rw [edge_crosses (B i) _ (D.portEdge i c) (D.portEdge_eq_pair i c)]
  simp [pieceSide, (D.innerEnd i c).property]

omit [∀ i, DecidableRel (B i).Adj] in
private theorem join_crosses (D : PrismSubstitution B d G)
    (side : PrismSubstitutionVertex V d → Bool) (i : I) (c : Fin 3) :
    D.copy i (D.portEdge i c) ∈ G.edgeBoundary (shore side) ↔
      side (.inl (D.join c i)) ≠ side (.inr ⟨i, D.innerEnd i c⟩) :=
  edge_crosses G side (D.edgeCopy ⟨i, D.portEdge i c⟩) (D.copy_port_eq_pair i c)

private theorem exists_crossing_link (D : PrismSubstitution B d G)
    (hB : ∀ i, (B i).EdgeBoundaryAtLeast 3)
    (side : PrismSubstitutionVertex V d → Bool) (i : I) (b : Bool) (c : Fin 3)
    (hdiff : side (.inr ⟨i, D.innerEnd i c⟩) ≠ b)
    (hmajor : ((univ : Finset (Fin 3)).filter (fun j => side (.inr ⟨i, D.innerEnd i j⟩) ≠ b)).card ≤ 1) :
    ∃ e : (B i).edgeSet, d i ∉ e.val ∧ D.copy i e ∈ G.edgeBoundary (shore side) := by
  classical
  let K := (B i).edgeBoundary (shore (pieceSide side i b))
  have hK : 3 ≤ K.card := boundary_ge (B i) (hB i) _ (D.innerEnd i c).val (d i) (by
    simpa [pieceSide, (D.innerEnd i c).property] using hdiff)
  let P := (univ : Finset (Fin 3)).filter (fun j => side (.inr ⟨i, D.innerEnd i j⟩) ≠ b)
  by_contra! hn
  have hsub : K ⊆ P.image (fun j => (D.portEdge i j).val) := by
    intro e he
    have heB : e ∈ (B i).edgeSet := mem_edgeFinset.mp (Finset.mem_filter.mp he).1
    let f : (B i).edgeSet := ⟨e, heB⟩
    have hdeleted : d i ∈ f.val := by
      by_contra hnmem
      exact hn f hnmem ((link_crosses D side i b f hnmem).mpr he)
    obtain ⟨j, hj⟩ := (D.port i).surjective ⟨f, hdeleted⟩
    have hport : D.portEdge i j = f := congrArg Subtype.val hj
    have hportK : (D.portEdge i j).val ∈ K := by rwa [hport]
    have hne := (port_crosses D side i b j).mp hportK
    exact Finset.mem_image.mpr ⟨j, by simp [P, Ne.symm hne], congrArg Subtype.val hport⟩
  have hbound := (Finset.card_le_card hsub).trans (Finset.card_image_le (s := P))
  change P.card ≤ 1 at hmajor
  omega

set_option maxHeartbeats 800000 in
/-- A cut projecting to a nontrivial host cut contains at least as many edges.
If the projected host edge does not cross in the constructed graph, charge
it to a crossing link in its piece. A majority side for the three joining
ends ensures that at most one host edge per piece is charged this way. -/
private theorem projected_cut_le (D : PrismSubstitution B d G)
    (hB : ∀ i, (B i).EdgeBoundaryAtLeast 3)
    (side : PrismSubstitutionVertex V d → Bool) (b : I → Bool)
    (hmajor : ∀ i, ((univ : Finset (Fin 3)).filter
      (fun c => side (.inr ⟨i, D.innerEnd i c⟩) ≠ b i)).card ≤ 1) :
    (hostCut D.join (Sum.elim b (fun y => side (.inl y)))).card ≤
      (G.edgeBoundary (shore side)).card := by
  classical
  let host : I ⊕ I → Bool := Sum.elim b (fun y => side (.inl y))
  let H := hostCut D.join host
  let K := G.edgeBoundary (shore side)
  have hfake (i : I) (c : Fin 3) (hc : (i, c) ∈ H)
      (hn : D.copy i (D.portEdge i c) ∉ K) : side (.inr ⟨i, D.innerEnd i c⟩) ≠ b i := by
    have hcross : b i ≠ side (.inl (D.join c i)) := (Finset.mem_filter.mp hc).2
    have heq := not_not.mp (fun h => hn ((join_crosses D side i c).mpr h))
    exact (heq ▸ Ne.symm hcross)
  let lift (i : I) (c : Fin 3) (hc : (i, c) ∈ H) : (B i).edgeSet :=
    if h : D.copy i (D.portEdge i c) ∈ K then D.portEdge i c
    else Classical.choose (exists_crossing_link D hB side i (b i) c (hfake i c hc h) (hmajor i))
  have hlift (i : I) (c : Fin 3) (hc : (i, c) ∈ H) : D.copy i (lift i c hc) ∈ K := by
    dsimp [lift]
    split
    · assumption
    · exact (Classical.choose_spec (exists_crossing_link D hB side i (b i) c
        (hfake i c hc ‹_›) (hmajor i))).2
  have hdeleted (i : I) (c : Fin 3) (hc : (i, c) ∈ H) :
      d i ∈ (lift i c hc).val ↔ D.copy i (D.portEdge i c) ∈ K := by
    dsimp [lift]
    split
    · exact iff_of_true (D.port i c).property ‹_›
    · exact iff_of_false (Classical.choose_spec (exists_crossing_link D hB side i (b i) c
          (hfake i c hc ‹_›) (hmajor i))).1 ‹_›
  let liftEdge (p : H) : Sym2 (PrismSubstitutionVertex V d) :=
    D.copy p.val.1 (lift p.val.1 p.val.2 p.property)
  have hinj : Function.Injective liftEdge := by
    rintro ⟨⟨i, c⟩, hc⟩ ⟨⟨j, e⟩, he⟩ h
    have hSigma := D.copy_sigma_injective h
    have hij : i = j := congrArg Sigma.fst hSigma
    subst j
    have hl : lift i c hc = lift i e he := eq_of_heq (Sigma.mk.inj_iff.mp hSigma).2
    have hiff := (hdeleted i c hc).symm.trans ((congrArg (fun f => d i ∈ f.val) hl).to_iff.trans
      (hdeleted i e he))
    apply Subtype.ext
    have hce : c = e := by
      by_cases hcut : D.copy i (D.portEdge i c) ∈ K
      · have hcut' := hiff.mp hcut
        apply D.portEdge_injective i
        simpa [lift, hcut, hcut'] using hl
      · have hcut' := mt hiff.mpr hcut
        exact Finset.card_le_one_iff.mp (hmajor i)
          (by simp [hfake i c hc hcut]) (by simp [hfake i e he hcut'])
    simp [hce]
  have hsubset : (H.attach.image liftEdge) ⊆ K := by
    intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    exact hlift p.val.1 p.val.2 p.property
  have hc := Finset.card_le_card hsubset
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_attach] at hc

set_option maxHeartbeats 800000 in
/-- Vertex substitution preserves three-edge-connectivity for the coloured
host and its cubic pieces. A cut projecting to a constant host side has
all original edges of a cut in a single piece represented among its edges. -/
theorem edgeBoundaryAtLeast_three (D : PrismSubstitution B d G) [Nonempty I]
    (hHost : HostThreeEdgeConnected D.join) (hB : ∀ i, (B i).EdgeBoundaryAtLeast 3) :
    G.EdgeBoundaryAtLeast 3 := by
  classical
  intro X hX hXc
  let side (v : PrismSubstitutionVertex V d) := decide (v ∈ X)
  have hshore : shore side = X := by ext v; simp [shore, side]
  rw [← hshore]
  choose b hb using fun i => majority (fun c => side (.inr ⟨i, D.innerEnd i c⟩))
  let host : I ⊕ I → Bool := Sum.elim b (fun y => side (.inl y))
  by_cases hn : ∃ x y, host x ≠ host y
  · exact (hHost host hn).trans (projected_cut_le D hB side b hb)
  · push Not at hn
    let y : I := Classical.choice inferInstance
    let t := host (.inr y)
    have houter (j : I) : side (.inl j) = t := hn (.inr j) (.inr y)
    have hchosen (i : I) : b i = t := hn (.inl i) (.inr y)
    have hdiff : ∃ v, side v ≠ t := by
      cases ht : t
      · obtain ⟨v, hv⟩ := hX
        exact ⟨v, by simp [side, hv]⟩
      · obtain ⟨v, hv⟩ := hXc
        exact ⟨v, by simp [side, (Finset.mem_sdiff.mp hv).2]⟩
    obtain ⟨v, hv⟩ := hdiff
    cases v with
    | inl j => exact (hv (houter j)).elim
    | inr v =>
      obtain ⟨i, v⟩ := v
      let Ki := (B i).edgeBoundary (shore (pieceSide side i (b i)))
      have hKi : 3 ≤ Ki.card := boundary_ge (B i) (hB i) _ v.val (d i) (by
        simpa [pieceSide, v.property, hchosen i] using hv)
      let E : Finset ((B i).edgeSet) := univ.filter (fun e => e.val ∈ Ki)
      have hE : E.card = Ki.card := by
        have himage : E.image Subtype.val = Ki := by
          ext e
          simp only [Finset.mem_image, E, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨f, hf, he⟩ => he ▸ hf, fun he => ?_⟩
          exact ⟨⟨e, mem_edgeFinset.mp (Finset.mem_filter.mp he).1⟩, he, rfl⟩
        rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]
      have hsub : E.image (D.copy i) ⊆ G.edgeBoundary (shore side) := by
        intro e he
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
        have hfK : f.val ∈ Ki := (Finset.mem_filter.mp hf).2
        by_cases hd : d i ∈ f.val
        · obtain ⟨c, hc⟩ := (D.port i).surjective ⟨f, hd⟩
          have heq : D.portEdge i c = f := congrArg Subtype.val hc
          rw [← heq] at hfK ⊢
          apply (join_crosses D side i c).mpr
          simpa [hchosen i, houter] using (port_crosses D side i (b i) c).mp hfK
        · exact (link_crosses D side i (b i) f hd).mpr hfK
      have hcard := Finset.card_le_card hsub
      have hinj : Function.Injective (D.copy i) := fun _ _ h =>
        eq_of_heq (Sigma.mk.inj_iff.mp (D.copy_sigma_injective h)).2
      rw [Finset.card_image_of_injective _ hinj, hE] at hcard
      exact hKi.trans hcard

end Transfer

end SnarkBounds.PrismSubstitution
