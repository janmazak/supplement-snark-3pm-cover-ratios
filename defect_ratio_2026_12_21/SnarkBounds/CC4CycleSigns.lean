module

public import SnarkBounds.CC4OddLinks
public import SnarkBounds.CC4Alternating

@[expose] public section

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (F : PerfectMatchingEdges G)

/-- The two sign assignments on a single complementary cycle.
Only the values on the cycle matter. On an odd cycle, the two weights
at the marked vertex are both +1/2, so their sum cancels the link. -/
structure CC4CycleSteps : Prop where
  evenSigns : ∀ C : (twoFactorGraph (G.edgeFinset \ F.val)).ConnectedComponent,
    Even C.supp.ncard → ∃ w : Sym2 V → ℝ, ∀ v ∈ C.supp,
      (∑ e ∈ incident G v \ F.val, w e) = 0 ∧
        ∀ e ∈ incident G v \ F.val, |w e| = 1
  oddSigns : ∀ C : (twoFactorGraph (G.edgeFinset \ F.val)).ConnectedComponent,
    Odd C.supp.ncard → ∀ u ∈ C.supp, ∃ w : Sym2 V → ℝ, ∀ v ∈ C.supp,
      (∑ e ∈ incident G v \ F.val, w e) = (if v = u then 1 else 0) ∧
        ∀ e ∈ incident G v \ F.val, |w e| = 1 / 2

variable {S : Finset (Sym2 V)}

private theorem selected_odd (ok : CC4Selection G F S) (v : V)
    (hv : v ∈ cc4SelectedVertices G F S) : v ∉ cc4EvenVertices G F := by
  obtain ⟨e, he, u, hu, hc⟩ := (mem_filter.mp hv).2
  have hn := (mem_filter.mp (ok.1 he)).2.2 u hu
  simp only [cc4EvenVertices, mem_filter, mem_univ, true_and, hc] at hn ⊢
  exact hn

private theorem marked_unique (ok : CC4Selection G F S)
    (u v : V) (hu : ∃ e ∈ S, u ∈ e) (hv : ∃ e ∈ S, v ∈ e)
    (hc : (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk u =
      (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk v) : u = v := by
  obtain ⟨e, he, hue⟩ := hu
  obtain ⟨d, hd, hvd⟩ := hv
  obtain rfl := ok.2 e he d hd u hue v hvd hc
  have hn := (mem_filter.mp (ok.1 he)).2.1
  obtain ⟨a, b, rfl⟩ := sym2_exists e
  rcases Sym2.mem_iff.mp hue with rfl | rfl <;> rcases Sym2.mem_iff.mp hvd with rfl | rfl <;>
    first | rfl | exact (hn (Sym2.mk_isDiag_iff.mpr hc)).elim |
      exact (hn (Sym2.mk_isDiag_iff.mpr hc.symm)).elim

/-- Assemble the cycle signs independently, before assigning the link weights. -/
private theorem component_weights (steps : CC4CycleSteps G F) (ok : CC4Selection G F S)
    (C : (twoFactorGraph (G.edgeFinset \ F.val)).ConnectedComponent) :
    ∃ w : Sym2 V → ℝ, ∀ v ∈ C.supp,
      (∑ e ∈ incident G v \ F.val, w e) = (if ∃ e ∈ S, v ∈ e then 1 else 0) ∧
      ∀ e ∈ incident G v \ F.val, |w e| =
        if v ∈ cc4EvenVertices G F then 1 else
        if v ∈ cc4SelectedVertices G F S then 1 / 2 else 0 := by
  have heven (v) (hv : v ∈ C.supp) : v ∈ cc4EvenVertices G F ↔ Even C.supp.ncard := by
    simp [cc4EvenVertices, (C.mem_supp_iff v).mp hv]
  have hsel (v) (hv : v ∈ C.supp) :
      v ∈ cc4SelectedVertices G F S ↔ ∃ u ∈ C.supp, ∃ e ∈ S, u ∈ e := by
    constructor
    · intro h
      obtain ⟨e, he, u, hu, hc⟩ := (mem_filter.mp h).2
      exact ⟨u, hc.symm.trans hv, e, he, hu⟩
    · rintro ⟨u, hu, e, he, hue⟩
      exact mem_filter.mpr ⟨mem_univ _, e, he, u, hue,
        (C.mem_supp_iff v |>.mp hv).trans (C.mem_supp_iff u |>.mp hu).symm⟩
  rcases Nat.even_or_odd C.supp.ncard with h | h
  · obtain ⟨w, hw⟩ := steps.evenSigns C h
    refine ⟨w, fun v hv => ?_⟩
    have hn : ¬ ∃ e ∈ S, v ∈ e := fun hm =>
      selected_odd G F ok v ((hsel v hv).mpr ⟨v, hv, hm⟩) ((heven v hv).mpr h)
    simpa only [ite_eq_right hn, ite_eq_left ((heven v hv).mpr h)] using hw v hv
  have hn (v) (hv : v ∈ C.supp) : v ∉ cc4EvenVertices G F :=
    fun he => (Nat.not_even_iff_odd.mpr h) ((heven v hv).mp he)
  by_cases hm : ∃ u ∈ C.supp, ∃ e ∈ S, u ∈ e
  · obtain ⟨u, hu, hmu⟩ := hm
    obtain ⟨w, hw⟩ := steps.oddSigns C h u hu
    refine ⟨w, fun v hv => ?_⟩
    have hmark : (∃ e ∈ S, v ∈ e) ↔ v = u :=
      ⟨fun hmv => marked_unique G F ok v u hmv hmu
        ((C.mem_supp_iff v |>.mp hv).trans (C.mem_supp_iff u |>.mp hu).symm),
        fun h => h.symm ▸ hmu⟩
    have hs := (hsel v hv).mpr ⟨u, hu, hmu⟩
    simpa only [hmark, ite_eq_right (hn v hv), ite_eq_left hs] using hw v hv
  · refine ⟨fun _ => 0, fun v hv => ?_⟩
    have hnot : ¬ ∃ e ∈ S, v ∈ e := fun hmv => hm ⟨v, hv, hmv⟩
    have hs := mt (hsel v hv).mp hm
    simp [hnot, hn v hv, hs]

private theorem on_factor (e : Sym2 V) (he : e ∈ G.edgeFinset \ F.val) :
    let c := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk
    ∀ u ∈ e, ∀ v ∈ e, c u = c v := by
  obtain ⟨a, b, rfl⟩ := sym2_exists e
  rw [← cc4_factor_edges G F] at he
  have hadj : (twoFactorGraph (G.edgeFinset \ F.val)).Adj a b := mem_edgeFinset.mp he
  have hc := ConnectedComponent.sound hadj.reachable
  intro c u hu v hv
  rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
    first | rfl | exact hc | exact hc.symm

private theorem factor_size (hC : IsCubic G) (X : Finset V)
    (hclosed : ∀ u v, (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk u =
      (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk v → u ∈ X → v ∈ X) :
    (internalEdges (twoFactorGraph (G.edgeFinset \ F.val)) X).card = X.card := by
  let H := twoFactorGraph (G.edgeFinset \ F.val)
  have hempty : edgeBoundary H X = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hg, u, hu, v, hv, rfl⟩ := mem_filter.mp he
    exact hv (hclosed u v (ConnectedComponent.sound (mem_edgeFinset.mp hg).reachable) hu)
  have h := sum_degree_eq_two_mul_internal_add_boundary H X
  have hd : ∀ v, H.degree v = 2 := cc4_factor_degree G hC F
  simp only [hd, sum_const, smul_eq_mul, hempty, card_empty, add_zero] at h
  change (internalEdges H X).card = X.card
  omega

/-- The selected odd cycles and all even cycles give an admissible weighting. -/
theorem cc4_alternating_of_cycle_steps (hC : IsCubic G) (steps : CC4CycleSteps G F) :
    ∃ h : Sym2 V → ℝ, cc4Admissible G F.val h ∧
      ((cc4EvenVertices G F).card : ℝ) + (cc4OddLinks G F).card / 4 ≤
        ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2 := by
  let H := twoFactorGraph (G.edgeFinset \ F.val)
  let c := H.connectedComponentMk
  obtain ⟨S, ok, hcount⟩ := cc4_choose_links G F
  choose w hw using component_weights G F steps ok
  let h := fun e : Sym2 V => if e ∈ F.val then (if e ∈ S then (-1 : ℝ) else 0)
    else w (c e.out.1) e
  have val (v : V) (e) (he : e ∈ incident G v \ F.val) : h e = w (c v) e := by
    obtain ⟨hi, hn⟩ := mem_sdiff.mp he
    obtain ⟨hg, hv⟩ := mem_filter.mp hi
    have hc : c e.out.1 = c v := on_factor G F e (mem_sdiff.mpr ⟨hg, hn⟩) _ e.out_fst_mem v hv
    simp [h, hn, hc]
  have mag (v : V) (e) (he : e ∈ incident G v \ F.val) :
      |h e| = if v ∈ cc4EvenVertices G F then 1 else
        if v ∈ cc4SelectedVertices G F S then 1 / 2 else 0 := by
    rw [val v e he]
    exact (hw (c v) v rfl).2 e he
  refine ⟨h, cc4_admissible_from_weight_conditions G _ _ ?_ ?_ ?_ ?_, ?_⟩
  · intro v
    obtain ⟨a, ha⟩ := card_eq_one.mp (cc4_incident_matching G F v)
    have hmem : a ∈ incident G v ∩ F.val := ha.symm ▸ mem_singleton_self _
    obtain ⟨hai, haf⟩ := mem_inter.mp hmem
    have hm : (∃ e ∈ S, v ∈ e) ↔ a ∈ S := by
      refine ⟨?_, fun hs => ⟨a, hs, (mem_filter.mp hai).2⟩⟩
      rintro ⟨e, he, hv⟩
      have hf := (mem_filter.mp (mem_filter.mp (ok.1 he)).1).1
      have hi : e ∈ incident G v ∩ F.val :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨F.property.1 hf, hv⟩, hf⟩
      rw [ha, mem_singleton] at hi
      exact hi ▸ he
    have hsum := sum_congr rfl (val v)
    have hd : incident G v \ (incident G v ∩ F.val) = incident G v \ F.val := by
      ext e
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [← sum_sdiff (f := h) (inter_subset_left : incident G v ∩ F.val ⊆ incident G v),
      hd, hsum, (hw (c v) v rfl).1, ha,
      sum_singleton]
    simp only [hm]
    by_cases has : a ∈ S <;> simp [h, haf, has]
  · intro e he
    by_cases hf : e ∈ F.val
    · by_cases hs : e ∈ S <;> simp [h, hf, hs]
    rw [mag e.out.1 e (mem_sdiff.mpr ⟨mem_filter.mpr ⟨he, e.out_fst_mem⟩, hf⟩)]
    split_ifs <;> norm_num
  · intro e hf
    by_cases hs : e ∈ S <;> simp [h, hf, hs]
  · intro X h5 hsub e he
    have hn : e ∉ S := fun hs => (mem_filter.mp (mem_filter.mp (ok.1 hs)).1).2 X
      (mem_filter.mpr ⟨mem_univ _, h5, hsub⟩) he
    simp [h, hn, hsub he]
  · let A := cc4EvenVertices G F
    let B := cc4SelectedVertices G F S
    have hA : (internalEdges H A).card = A.card := by
      apply factor_size G F hC
      intro u v huv
      simp [A, cc4EvenVertices, huv]
    have hB : (internalEdges H B).card = B.card := by
      apply factor_size G F hC
      intro u v huv
      simp only [B, cc4SelectedVertices, mem_filter, mem_univ, huv, imp_self]
    have sub (X) : internalEdges H X ⊆ G.edgeFinset \ F.val := by
      have he : H.edgeFinset = G.edgeFinset \ F.val := cc4_factor_edges G F
      exact (filter_subset _ H.edgeFinset).trans he.subset
    have inc (X) (e) (he : e ∈ internalEdges H X) : e ∈ incident G e.out.1 \ F.val := by
      have hg := mem_sdiff.mp (sub X he)
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hg.1, e.out_fst_mem⟩, hg.2⟩
    have mem (X) (e) (he : e ∈ internalEdges H X) : e.out.1 ∈ X :=
      (mem_filter.mp he).2 _ e.out_fst_mem
    have hle : ((cc4OddLinks G F).card : ℝ) ≤ B.card := by exact_mod_cast hcount
    refine le_trans ?_ (cc4_alternating_square_lower_bound G F.val _ _ h (sub A) (sub B) ?_ ?_ ?_)
    · rw [hA, hB]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hle (by norm_num))
    · exact disjoint_left.mpr fun e ha hb => selected_odd G F ok _ (mem B e hb) (mem A e ha)
    · intro e he
      rw [mag _ e (inc A e he), ite_eq_left (mem A e he)]
    · intro e he
      have hb := mem B e he
      rw [mag _ e (inc B e he), ite_eq_right (selected_odd G F ok _ hb), ite_eq_left hb]

end SnarkBounds
