module

public import SnarkBounds.CC4Pentagons
public import SnarkBounds.CC4Discarded
public import SnarkBounds.CC4FactorDegree
public import SnarkBounds.CC4FiveShores
public import Cubic.Matching.ComponentCutParity
public import Cubic.Connectivity

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every new pentagon uses a discarded edge. For each endpoint of an
F-edge on the pentagon, count crossings of its complementary component.
If the edge is not a loop, parity forces the only other F-edge to cross
both components, so the two edges become parallel. -/
theorem cc4_pentagon_hits_discarded (hC : IsCubic G) (F M : PerfectMatchingEdges G)
    (D : Finset (Sym2 V))
    (hl : ∀ e ∈ F.val, (Sym2.map
      (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk e).IsDiag → e ∈ D)
    (hp : ∀ e ∈ F.val, ∀ e' ∈ F.val, e ≠ e' →
      Sym2.map (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk e =
      Sym2.map (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk e' →
      e ∈ D ∨ e' ∈ D)
    (X : Finset V) (hx : X.card = 5)
    (hb : edgeBoundary (twoFactorGraph (G.edgeFinset \ M.val)) X = ∅)
    (hne : (F.val ∩ internalEdges (twoFactorGraph (G.edgeFinset \ M.val)) X).Nonempty) :
    (internalEdges (twoFactorGraph (G.edgeFinset \ M.val)) X ∩ D).Nonempty := by
  let H := twoFactorGraph (G.edgeFinset \ M.val)
  let J := twoFactorGraph (G.edgeFinset \ F.val)
  let c := J.connectedComponentMk
  let K := internalEdges H X
  have hedge : H.edgeFinset ⊆ G.edgeFinset := by
    rw [show H.edgeFinset = _ from cc4_factor_edges G M]
    exact sdiff_subset
  have hsub : K ⊆ internalEdges G X := by
    intro e he
    obtain ⟨hg, hs⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hedge hg, hs⟩
  have htwo := cc4_five_vertices_hit_at_most_twice G F X hx K hsub
  obtain ⟨e, he⟩ := hne
  obtain ⟨a, b, rfl⟩ := sym2_exists e
  change s(a,b) ∈ F.val ∩ K at he
  obtain ⟨hef, hek⟩ := mem_inter.mp he
  obtain ⟨heh, hex⟩ := mem_filter.mp hek
  by_cases hab : c a = c b
  · exact ⟨_, mem_inter.mpr ⟨hek, hl _ hef (Sym2.mk_isDiag_iff.mpr hab)⟩⟩
  have cross (u v : V) (hu : u ∈ X) (huv : s(u,v) ∈ H.edgeFinset)
      (hd : c u ≠ c v) : 2 ≤ (F.val ∩ K).card ∧ ∀ e ∈ F.val ∩ K, c u ∈ Sym2.map c e := by
    let Y := X.filter (fun w => c w = c u)
    have hpos : (edgeBoundary H Y).Nonempty := by
      exact ⟨s(u,v), mem_filter.mpr ⟨huv, u, mem_filter.mpr ⟨hu, rfl⟩,
        v, fun hw => hd (mem_filter.mp hw).2.symm, rfl⟩⟩
    have hpar := even_boundary_of_degree_two H
      (fun w => by rw [show H.degree w = 2 from cc4_factor_degree G hC M w]; exact even_two) Y
    have hle : edgeBoundary H Y ⊆ F.val ∩ K := by
      intro e he
      obtain ⟨hg, x, hxY, y, hyY, rfl⟩ := mem_filter.mp he
      obtain ⟨hxX, hxU⟩ := mem_filter.mp hxY
      have hyX : y ∈ X := by
        by_contra hn
        have hbad : s(x,y) ∈ edgeBoundary H X :=
          mem_filter.mpr ⟨hg, x, hxX, y, hn, rfl⟩
        rw [hb] at hbad
        simp at hbad
      refine mem_inter.mpr ⟨?_, mem_filter.mpr ⟨hg, ?_⟩⟩
      · by_contra hn
        have heJ : s(x,y) ∈ J.edgeFinset := by
          rw [show J.edgeFinset = _ from cc4_factor_edges G F]
          exact mem_sdiff.mpr ⟨hedge hg, hn⟩
        have hxy : J.Adj x y := mem_edgeFinset.mp heJ
        exact hyY (mem_filter.mpr ⟨hyX, (ConnectedComponent.sound hxy.reachable).symm.trans hxU⟩)
      · intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    have heq : edgeBoundary H Y = F.val ∩ K := by
      apply eq_of_subset_of_card_le hle
      have := hpos.card_pos
      obtain ⟨k, hk⟩ := hpar
      omega
    rw [← heq]
    constructor
    · have := hpos.card_pos
      obtain ⟨k, hk⟩ := hpar
      omega
    intro e he
    obtain ⟨_, w, hw, y, _, rfl⟩ := mem_filter.mp he
    have hw' : c w = c u := (mem_filter.mp hw).2
    rw [← hw']
    exact Sym2.mem_mk_left _ _
  have ha := cross a b (hex a (Sym2.mem_mk_left _ _)) heh hab
  have hb' := cross b a (hex b (Sym2.mem_mk_right _ _)) (by rw [Sym2.eq_swap]; exact heh) (Ne.symm hab)
  have hother : ∃ f ∈ F.val ∩ K, s(a,b) ≠ f := by
    by_contra! h
    have hsub' : F.val ∩ K ⊆ {s(a,b)} :=
      fun f hf => mem_singleton.mpr (h f hf).symm
    have := card_le_card hsub'
    rw [card_singleton] at this
    have := ha.1
    omega
  obtain ⟨f, hf, hne⟩ := hother
  have heq : Sym2.map c s(a,b) = Sym2.map c f := by
    obtain ⟨x, y, rfl⟩ := sym2_exists f
    have hm : c a ∈ s(c x,c y) := ha.2 _ hf
    have hn : c b ∈ s(c x,c y) := hb'.2 _ hf
    change s(c a,c b) = s(c x,c y)
    rw [Sym2.mem_iff] at hm hn
    rw [Sym2.eq_iff]
    grind
  obtain ⟨hff, hfk⟩ := mem_inter.mp hf
  rcases hp _ hef _ hff hne heq with heD | hfD
  · exact ⟨_, mem_inter.mpr ⟨hek, heD⟩⟩
  · exact ⟨_, mem_inter.mpr ⟨hfk, hfD⟩⟩

/-- Edge sets of five-vertex components of the complementary two-factor. -/
noncomputable def cc4Pentagons (F : PerfectMatchingEdges G) : Finset (Finset (Sym2 V)) :=
  let H := twoFactorGraph (G.edgeFinset \ F.val)
  (univ.filter (fun C : H.ConnectedComponent => C.supp.ncard = 5)).image
    (fun C => internalEdges H C.supp.toFinset)

/-- Recognize a pentagon by a closed five-vertex set. A proper component
inside such a set would leave room for fewer than three other vertices. -/
theorem cc4_mem_pentagons (hC : IsCubic G) (F : PerfectMatchingEdges G)
    (K : Finset (Sym2 V)) :
    let H := twoFactorGraph (G.edgeFinset \ F.val)
    K ∈ cc4Pentagons G F ↔
      ∃ X : Finset V, X.card = 5 ∧ edgeBoundary H X = ∅ ∧ internalEdges H X = K := by
  let H := twoFactorGraph (G.edgeFinset \ F.val)
  have closed (C : H.ConnectedComponent) : edgeBoundary H C.supp.toFinset = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hg, a, ha, b, hb, rfl⟩ := mem_filter.mp he
    have hab : H.Adj a b := mem_edgeFinset.mp hg
    exact hb (Set.mem_toFinset.mpr ((C.mem_supp_congr_adj hab).mp (Set.mem_toFinset.mp ha)))
  have count (C : H.ConnectedComponent) : C.supp.ncard = C.supp.toFinset.card := by
    simpa using Set.ncard_eq_toFinset_card C.supp
  constructor
  · intro hk
    obtain ⟨C, hc, hK⟩ := mem_image.mp hk
    exact ⟨C.supp.toFinset, (count C).symm.trans (mem_filter.mp hc).2,
      closed C, hK⟩
  · rintro ⟨X, hx, hb, rfl⟩
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < X.card by omega)
    let C := H.connectedComponentMk v
    have hcut : edgeBoundary G X ⊆ F.val := by
      intro e he
      by_contra hn
      obtain ⟨hg, hcross⟩ := mem_filter.mp he
      have hh : e ∈ edgeBoundary H X := by
        refine mem_filter.mpr ⟨?_, hcross⟩
        rw [show H.edgeFinset = _ from cc4_factor_edges G F]
        exact mem_sdiff.mpr ⟨hg, hn⟩
      rw [hb] at hh
      simp at hh
    have hsub : C.supp.toFinset ⊆ X := by
      intro w hw
      have hw' := (C.mem_supp_iff w).mp (Set.mem_toFinset.mp hw)
      exact (cc4_cut_side_constant_on_two_factor_components G F X hcut w v hw').mpr hv
    have heq : X = C.supp.toFinset := by
      by_contra hn
      have hd := cc4_disjoint_five_shores H (cc4_factor_degree G hC F) X C.supp.toFinset
        hx ((card_le_card hsub).trans_eq hx) hb (closed C) hn
      exact Finset.disjoint_left.mp hd hv (Set.mem_toFinset.mpr ((C.mem_supp_iff v).mpr rfl))
    have hcard : C.supp.ncard = 5 := by
      rw [count C, ← heq, hx]
    exact mem_image.mpr ⟨C, mem_filter.mpr ⟨mem_univ _, hcard⟩, congrArg (internalEdges H) heq.symm⟩

private lemma cc4_five_degree_sum (hC : IsCubic G) (F : PerfectMatchingEdges G)
    (X : Finset V) (hx : X.card = 5) :
    let H := twoFactorGraph (G.edgeFinset \ F.val)
    10 = 2 * (internalEdges H X).card + (edgeBoundary H X).card := by
  have h := sum_degree_eq_two_mul_internal_add_boundary (twoFactorGraph (G.edgeFinset \ F.val)) X
  simpa [cc4_factor_degree G hC F, hx] using h

/-- A pentagon of G minus M that misses F is also a pentagon of G minus F.
Its five edges already use the full degree sum of the same five vertices. -/
private lemma cc4_old_pentagon (hC : IsCubic G) (F M : PerfectMatchingEdges G)
    (X : Finset V) (hx : X.card = 5)
    (hb : edgeBoundary (twoFactorGraph (G.edgeFinset \ M.val)) X = ∅)
    (hn : ¬ (F.val ∩ internalEdges (twoFactorGraph (G.edgeFinset \ M.val)) X).Nonempty) :
    internalEdges (twoFactorGraph (G.edgeFinset \ M.val)) X ∈ cc4Pentagons G F := by
  let H := twoFactorGraph (G.edgeFinset \ M.val)
  let J := twoFactorGraph (G.edgeFinset \ F.val)
  have hsub : internalEdges H X ⊆ internalEdges J X := by
    intro e he
    obtain ⟨hg, hs⟩ := mem_filter.mp he
    rw [show H.edgeFinset = _ from cc4_factor_edges G M] at hg
    refine mem_filter.mpr ⟨?_, hs⟩
    rw [show J.edgeFinset = _ from cc4_factor_edges G F]
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hg).1, fun h => hn ⟨e, mem_inter.mpr ⟨h, he⟩⟩⟩
  have hm := cc4_five_degree_sum G hC M X hx
  have hf := cc4_five_degree_sum G hC F X hx
  change 10 = 2 * (internalEdges H X).card + (edgeBoundary H X).card at hm
  change 10 = 2 * (internalEdges J X).card + (edgeBoundary J X).card at hf
  rw [hb, card_empty] at hm
  have := card_le_card hsub
  have hzero : (edgeBoundary J X).card = 0 := by omega
  exact (cc4_mem_pentagons G hC F _).mpr ⟨X, hx, card_eq_zero.mp hzero,
    (eq_of_subset_of_card_le hsub (by omega)).symm⟩

/-- Pentagon count in the proof of the large perturbation lemma. The only
choice of F required is that it minimize the number of complementary pentagons. -/
theorem cc4_pentagon_bound (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (F : PerfectMatchingEdges G)
    (hmin : ∀ M : PerfectMatchingEdges G, (cc4Pentagons G F).card ≤ (cc4Pentagons G M).card) :
    5 * (cc4Pentagons G F).card ≤ 4 * cc4DiscardCount G F := by
  obtain ⟨D, hsub, hcard, hl, hp⟩ := cc4_discarded_edges G F
  rw [← hcard]
  apply cc4_pentagons_of_discarded_edges G hC hc F _ D hsub
  · intro K hk
    obtain ⟨X, hx, hb, rfl⟩ := (cc4_mem_pentagons G hC F K).mp hk
    refine ⟨?_, ?_, X, hx, ?_⟩
    · intro e he
      have hg := (mem_filter.mp he).1
      rwa [cc4_factor_edges G F] at hg
    · have h := cc4_five_degree_sum G hC F X hx
      dsimp only at h
      rw [hb, card_empty] at h
      omega
    · intro e he
      obtain ⟨hg, hs⟩ := mem_filter.mp he
      rw [cc4_factor_edges G F] at hg
      exact mem_filter.mpr ⟨(mem_sdiff.mp hg).1, hs⟩
  intro M
  refine ⟨cc4Pentagons G M, hmin M, ?_, ?_⟩
  · intro L hL
    obtain ⟨X, hx, hb, rfl⟩ := (cc4_mem_pentagons G hC M L).mp hL
    constructor
    · apply Finset.disjoint_left.mpr
      intro e he
      have hg := (mem_filter.mp he).1
      rw [cc4_factor_edges G M] at hg
      exact (mem_sdiff.mp hg).2
    · intro hn
      apply cc4_pentagon_hits_discarded G hC F M D hl hp X hx hb
      by_contra hh
      exact hn (cc4_old_pentagon G hC F M X hx hb hh)
  · intro L hL K hK hn
    obtain ⟨X, hx, bx, rfl⟩ := (cc4_mem_pentagons G hC M L).mp hL
    obtain ⟨Y, hy, by', rfl⟩ := (cc4_mem_pentagons G hC M K).mp hK
    have hxy : X ≠ Y := fun heq => hn (heq ▸ rfl)
    have hd := cc4_disjoint_five_shores _ (cc4_factor_degree G hC M) X Y hx hy.le bx by' hxy
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨a, b, rfl⟩ := sym2_exists e
    exact Finset.disjoint_left.mp hd ((mem_filter.mp he).2 a (Sym2.mem_mk_left _ _))
      ((mem_filter.mp he').2 a (Sym2.mem_mk_left _ _))

end SnarkBounds
