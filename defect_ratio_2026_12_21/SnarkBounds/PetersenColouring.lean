module

public import SnarkBounds.PetersenGraph
public import SnarkBounds.Quelling
public import Cubic.Matching.External.Edmonds

@[expose] public section


namespace SnarkBounds

open SimpleGraph Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge finset of the Petersen graph. -/
def petersenEdgeFinset : Finset (Sym2 (Fin 10)) :=
  petersenEdgesList.toFinset

/-- Explicit bipartition witness subset A for each pair of distinct matchings (i, j). -/
def petersenPairBipartitionA : Fin 6 → Fin 6 → List (Fin 10)
  | 0, 1 => [1, 4, 5, 9]
  | 0, 2 => [0, 2, 5, 6]
  | 0, 3 => [1, 3, 5, 6]
  | 0, 4 => [0, 2, 6, 7]
  | 0, 5 => [0, 3, 7, 8]
  | 1, 0 => [1, 4, 5, 9]
  | 1, 2 => [0, 2, 6, 8]
  | 1, 3 => [0, 2, 3, 6]
  | 1, 4 => [0, 1, 3, 7]
  | 1, 5 => [1, 3, 5, 7]
  | 2, 0 => [0, 2, 5, 6]
  | 2, 1 => [0, 2, 6, 8]
  | 2, 3 => [0, 3, 7, 9]
  | 2, 4 => [1, 3, 4, 5]
  | 2, 5 => [1, 2, 4, 5]
  | 3, 0 => [1, 3, 5, 6]
  | 3, 1 => [0, 2, 3, 6]
  | 3, 2 => [0, 3, 7, 9]
  | 3, 4 => [1, 4, 5, 8]
  | 3, 5 => [0, 2, 4, 6]
  | 4, 0 => [0, 2, 6, 7]
  | 4, 1 => [0, 1, 3, 7]
  | 4, 2 => [1, 3, 4, 5]
  | 4, 3 => [1, 4, 5, 8]
  | 4, 5 => [0, 2, 6, 9]
  | 5, 0 => [0, 3, 7, 8]
  | 5, 1 => [1, 3, 5, 7]
  | 5, 2 => [1, 2, 4, 5]
  | 5, 3 => [0, 2, 4, 6]
  | 5, 4 => [0, 2, 6, 9]
  | _, _ => []

def petersenBipartitionFinset (i j : Fin 6) : Finset (Fin 10) :=
  (petersenPairBipartitionA i j).toFinset

lemma petersen_star_card (w : Fin 10) :
    (petersenEdgeFinset.filter (fun e => w ∈ e)).card = 3 := by
  fin_cases w <;> decide

lemma petersen_star_matching_card (w : Fin 10) (i : Fin 6) :
    ((petersenEdgeFinset.filter (fun e => w ∈ e)).filter
      (fun e => e ∈ petersenMatchings[i.val].toFinset)).card = 1 := by
  revert w i
  decide

/-- Standard Petersen-colouring interface. It assigns to each vertex of G a vertex
    of the Petersen graph and to each edge of G an edge of the Petersen graph such that
    endpoints are preserved and the star at every vertex v is mapped bijectively to
    the star at vertexMap v in P. -/
structure PetersenColouring (G : SimpleGraph V) [DecidableRel G.Adj] where
  vertexMap : V → Fin 10
  edgeMap : Sym2 V → Sym2 (Fin 10)
  map_edge : ∀ e ∈ G.edgeFinset, edgeMap e ∈ petersenEdgeFinset
  map_endpoints : ∀ u v : V, G.Adj u v → edgeMap s(u, v) = s(vertexMap u, vertexMap v)
  local_star : ∀ v : V,
    (G.edgeFinset.filter (fun e => v ∈ e)).image edgeMap =
      petersenEdgeFinset.filter (fun e => vertexMap v ∈ e)
  local_card : ∀ v : V, (G.edgeFinset.filter (fun e => v ∈ e)).card = 3

/-- Endpoint compatibility of any Petersen colouring. -/
theorem petersen_colouring_map_endpoints (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : PetersenColouring G) (u v : V) (h : G.Adj u v) :
    phi.edgeMap s(u, v) = s(phi.vertexMap u, phi.vertexMap v) :=
  phi.map_endpoints u v h

/-- Derived local injectivity on stars. -/
theorem petersen_colouring_local_inj (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : PetersenColouring G) (v : V) :
    Set.InjOn phi.edgeMap (G.edgeFinset.filter (fun e => v ∈ e)) := by
  have h_card_src : (G.edgeFinset.filter (fun e => v ∈ e)).card = 3 := phi.local_card v
  have h_card_tgt : (petersenEdgeFinset.filter (fun e => phi.vertexMap v ∈ e)).card = 3 :=
    petersen_star_card (phi.vertexMap v)
  have h_im := phi.local_star v
  have h_eq : ((G.edgeFinset.filter (fun e => v ∈ e)).image phi.edgeMap).card =
      (G.edgeFinset.filter (fun e => v ∈ e)).card := by
    rw [h_im, h_card_tgt, h_card_src]
  exact card_image_iff.mp h_eq

/-- Derived star-exact property: each matching covers each vertex star exactly once. -/
theorem petersen_colouring_star_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : PetersenColouring G) (v : V) (i : Fin 6) :
    (G.edgeFinset.filter (fun e => v ∈ e ∧ phi.edgeMap e ∈ petersenMatchings[i.val].toFinset)).card = 1 := by
  let S := G.edgeFinset.filter (fun e => v ∈ e)
  let P := petersenEdgeFinset.filter (fun e => phi.vertexMap v ∈ e)
  have h_inj : Set.InjOn phi.edgeMap S := petersen_colouring_local_inj G phi v
  have h_filt_im : (S.filter (fun e => phi.edgeMap e ∈ petersenMatchings[i.val].toFinset)).image phi.edgeMap =
      P.filter (fun e => e ∈ petersenMatchings[i.val].toFinset) := by
    ext e'
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨e, ⟨heS, heM⟩, rfl⟩
      have heP : phi.edgeMap e ∈ P := by
        simp only [P, mem_filter]
        refine ⟨phi.map_edge e (filter_subset _ _ heS), ?_⟩
        simp only [S, mem_filter] at heS
        have heG : e ∈ G.edgeFinset := heS.1
        obtain ⟨u, w, he_uw⟩ := sym2_exists e
        have hadj : G.Adj u w := by rw [he_uw, SimpleGraph.mem_edgeFinset] at heG; exact heG
        have h_endpoints := phi.map_endpoints u w hadj
        rw [he_uw] at heS ⊢
        simp only [Sym2.mem_iff] at heS ⊢
        rw [h_endpoints]
        simp only [Sym2.mem_iff]
        rcases heS.2 with rfl | rfl
        · left; rfl
        · right; rfl
      exact ⟨heP, heM⟩
    · rintro ⟨heP, heM⟩
      have heP_im : e' ∈ S.image phi.edgeMap := by
        rw [phi.local_star v]
        exact heP
      rcases mem_image.mp heP_im with ⟨e, heS, rfl⟩
      exact ⟨e, ⟨heS, heM⟩, rfl⟩
  have h_card_im : ((S.filter (fun e => phi.edgeMap e ∈ petersenMatchings[i.val].toFinset)).image phi.edgeMap).card =
      (P.filter (fun e => e ∈ petersenMatchings[i.val].toFinset)).card := by rw [h_filt_im]
  have h_inj_sub : Set.InjOn phi.edgeMap (S.filter (fun e => phi.edgeMap e ∈ petersenMatchings[i.val].toFinset)) :=
    h_inj.mono (filter_subset _ _)
  rw [card_image_of_injOn h_inj_sub] at h_card_im
  have h_P_card : (P.filter (fun e => e ∈ petersenMatchings[i.val].toFinset)).card = 1 :=
    petersen_star_matching_card (phi.vertexMap v) i
  rw [h_P_card] at h_card_im
  have h_S_eq : S.filter (fun e => phi.edgeMap e ∈ petersenMatchings[i.val].toFinset) =
      G.edgeFinset.filter (fun e => v ∈ e ∧ phi.edgeMap e ∈ petersenMatchings[i.val].toFinset) := by
    ext e
    simp only [S, mem_filter, and_assoc]
  rw [h_S_eq] at h_card_im
  exact h_card_im

/-- The pullback of the i-th Petersen perfect matching under phi. -/
def pullbackMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : PetersenColouring G) (i : Fin 6) : Cubic.Matching.PerfectMatchingEdges G :=
  ⟨G.edgeFinset.filter (fun e => phi.edgeMap e ∈ petersenMatchings[i.val].toFinset), by
    constructor
    · exact filter_subset _ _
    · intro v
      have h_f : (G.edgeFinset.filter (fun e => phi.edgeMap e ∈ petersenMatchings[i.val].toFinset)).filter (fun e => v ∈ e) =
          G.edgeFinset.filter (fun e => v ∈ e ∧ phi.edgeMap e ∈ petersenMatchings[i.val].toFinset) := by
        ext e
        simp only [mem_filter]
        tauto
      rw [h_f]
      exact petersen_colouring_star_exact G phi v i⟩

/-- Every edge in the Petersen graph belongs to exactly two matchings. -/
lemma petersen_edge_in_two_matchings (e : Sym2 (Fin 10)) (he : e ∈ petersenEdgeFinset) :
    ((Finset.univ : Finset (Fin 6)).filter (fun i => e ∈ petersenMatchings[i.val].toFinset)).card = 2 := by
  revert e he
  decide

/-- Derived two-cover lemma for any Petersen colouring. -/
theorem petersen_colouring_two_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : PetersenColouring G) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    ((Finset.univ : Finset (Fin 6)).filter (fun i => phi.edgeMap e ∈ petersenMatchings[i.val].toFinset)).card = 2 := by
  have heP := phi.map_edge e he
  exact petersen_edge_in_two_matchings (phi.edgeMap e) heP

/-- Derived pair-bipartition lemma for the Petersen graph. -/
lemma petersen_pair_bipartition (i j : Fin 6) (h_ne : j ≠ i) :
    ∀ e ∈ petersenEdgeFinset \ (petersenMatchings[i.val].toFinset ∪ petersenMatchings[j.val].toFinset),
      ∃ u ∈ petersenBipartitionFinset i j, ∃ v ∈ (Finset.univ \ petersenBipartitionFinset i j), e = s(u, v) := by
  revert i j h_ne
  decide

/-- Pullback pairs of distinct Petersen matchings are quelling partners. -/
theorem petersen_pullback_is_quelling (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : PetersenColouring G) (i j : Fin 6) (h_ne : j ≠ i) :
    IsQuellingPartner G (pullbackMatching G phi i) (pullbackMatching G phi j) := by
  let A_P := petersenBipartitionFinset i j
  let B_P := Finset.univ \ A_P
  have h_cross := petersen_pair_bipartition i j h_ne
  let A : Finset V := Finset.univ.filter (fun v => phi.vertexMap v ∈ A_P)
  let B : Finset V := Finset.univ.filter (fun v => phi.vertexMap v ∈ B_P)
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro v
    simp only [A, B, mem_filter, mem_univ, true_and, B_P, mem_sdiff]
    by_cases hv : phi.vertexMap v ∈ A_P
    · exact Or.inl hv
    · exact Or.inr hv
  · rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [A, mem_filter, mem_univ, true_and] at hvA
    simp only [B, mem_filter, mem_univ, true_and, B_P, mem_sdiff] at hvB
    exact hvB hvA
  · intro e heG he_not_i he_not_j
    have he_not : e ∉ (pullbackMatching G phi i).val ∧ e ∉ (pullbackMatching G phi j).val :=
      ⟨he_not_i, he_not_j⟩
    have heP_bnd : phi.edgeMap e ∈ petersenEdgeFinset \ (petersenMatchings[i.val].toFinset ∪ petersenMatchings[j.val].toFinset) := by
      simp only [mem_sdiff, mem_union, phi.map_edge e heG, true_and, not_or]
      constructor
      · intro h_in
        have : e ∈ (pullbackMatching G phi i).val := by
          simp only [pullbackMatching, mem_filter, heG, true_and]; exact h_in
        exact he_not.1 this
      · intro h_in
        have : e ∈ (pullbackMatching G phi j).val := by
          simp only [pullbackMatching, mem_filter, heG, true_and]; exact h_in
        exact he_not.2 this
    obtain ⟨u_p, hu_p, v_p, hv_p, heP_eq⟩ := h_cross (phi.edgeMap e) heP_bnd
    obtain ⟨u, v, he_uv⟩ := sym2_exists e
    have hadj : G.Adj u v := by
      have : e ∈ G.edgeFinset := heG
      rw [he_uv, SimpleGraph.mem_edgeFinset] at this
      exact this
    have h_map_uv : phi.edgeMap e = s(phi.vertexMap u, phi.vertexMap v) := by
      rw [he_uv, petersen_colouring_map_endpoints G phi u v hadj]
    rw [heP_eq, Sym2.eq_iff] at h_map_uv
    rcases h_map_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨u, ?_, v, ?_, he_uv⟩
      · simp only [A, mem_filter, mem_univ, true_and]; exact h1 ▸ hu_p
      · simp only [B, mem_filter, mem_univ, true_and]; exact h2 ▸ hv_p
    · refine ⟨v, ?_, u, ?_, by rw [he_uv, Sym2.eq_swap]⟩
      · simp only [A, mem_filter, mem_univ, true_and]; exact h1 ▸ hu_p
      · simp only [B, mem_filter, mem_univ, true_and]; exact h2 ▸ hv_p

/-- Discrete averaging lemma: In any finite set of 5 elements,
    some element is at least the average. -/
lemma exists_ge_avg_five {α : Type*} (s : Finset α) (hs : s.card = 5) (f : α → ℚ) :
    ∃ x ∈ s, 5 * f x ≥ ∑ y ∈ s, f y := by
  by_contra h_all
  push Not at h_all
  have h_sum : 5 * (∑ y ∈ s, f y) < 5 * (∑ y ∈ s, f y) := by
    calc 5 * (∑ y ∈ s, f y)
      _ = ∑ y ∈ s, 5 * f y := by rw [Finset.mul_sum]
      _ < ∑ _y ∈ s, (∑ y ∈ s, f y) := Finset.sum_lt_sum_of_nonempty (by rw [Finset.nonempty_iff_ne_empty]; intro h; rw [h] at hs; contradiction) h_all
      _ = s.card * (∑ y ∈ s, f y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 5 * (∑ y ∈ s, f y) := by rw [hs]; push_cast; rfl
  exact lt_irrefl _ h_sum

/-- The sum of pullback objectives over the 5 other matchings equals a(N_i) + 2*a(E \ N_i). -/
theorem petersen_pullback_objective_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : PetersenColouring G) (i : Fin 6) (a : Sym2 V → ℚ) :
    (∑ j ∈ Finset.univ.erase i, objective a G (pullbackMatching G phi j)) =
      (∑ e ∈ (pullbackMatching G phi i).val, a e) +
        2 * (∑ e ∈ G.edgeFinset \ (pullbackMatching G phi i).val, a e) := by
  dsimp [objective]
  have h_swap : (∑ j ∈ Finset.univ.erase i, ∑ e ∈ (pullbackMatching G phi j).val, a e) =
      ∑ j ∈ Finset.univ.erase i, ∑ e ∈ G.edgeFinset, (if phi.edgeMap e ∈ petersenMatchings[j.val].toFinset then a e else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    have h_filt : (∑ e ∈ (pullbackMatching G phi j).val, a e) =
        ∑ e ∈ G.edgeFinset, (if phi.edgeMap e ∈ petersenMatchings[j.val].toFinset then a e else 0) := by
      have : (pullbackMatching G phi j).val = G.edgeFinset.filter (fun e => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset) := rfl
      rw [this, Finset.sum_filter]
    rw [h_filt]
  have h_each_edge : ∀ e ∈ G.edgeFinset,
      (∑ j ∈ Finset.univ.erase i, (if phi.edgeMap e ∈ petersenMatchings[j.val].toFinset then a e else 0)) =
      (if phi.edgeMap e ∈ petersenMatchings[i.val].toFinset then a e else 2 * a e) := by
    intro e he
    have h_count_all : ((Finset.univ : Finset (Fin 6)).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset)).card = 2 :=
      petersen_colouring_two_cover G phi e he
    have h_mul : (∑ j ∈ Finset.univ.erase i, (if phi.edgeMap e ∈ petersenMatchings[j.val].toFinset then a e else 0)) =
        (((Finset.univ.erase i).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset)).card : ℚ) * a e := by
      have : (∑ j ∈ Finset.univ.erase i, (if phi.edgeMap e ∈ petersenMatchings[j.val].toFinset then a e else 0)) =
          (∑ j ∈ (Finset.univ.erase i).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset), (1 : ℚ) * a e) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro _ _; rw [one_mul]
      rw [this, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hi : phi.edgeMap e ∈ petersenMatchings[i.val].toFinset
    · rw [ite_eq_left hi]
      have h_erase : (Finset.univ.erase i).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset) =
          ((Finset.univ : Finset (Fin 6)).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset)).erase i := by
        ext j; simp only [mem_filter, mem_erase]; tauto
      have h_card_erase : ((Finset.univ.erase i).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset)).card = 1 := by
        rw [h_erase, card_erase_of_mem]
        · rw [h_count_all]
        · simp only [mem_filter, mem_univ, true_and]; exact hi
      rw [h_mul, h_card_erase]
      push_cast; ring
    · rw [ite_eq_right hi]
      have h_erase : (Finset.univ.erase i).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset) =
          (Finset.univ : Finset (Fin 6)).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset) := by
        ext j
        simp only [mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨_, hj⟩; exact hj
        · intro hj
          have : j ≠ i := by rintro rfl; exact hi hj
          exact ⟨⟨this, trivial⟩, hj⟩
      have h_card_erase : ((Finset.univ.erase i).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset)).card = 2 := by
        rw [h_erase]; exact h_count_all
      rw [h_mul, h_card_erase]
      push_cast; ring
  have h_sum_split : (∑ e ∈ G.edgeFinset, (if phi.edgeMap e ∈ petersenMatchings[i.val].toFinset then a e else 2 * a e)) =
      (∑ e ∈ (pullbackMatching G phi i).val, a e) + 2 * (∑ e ∈ G.edgeFinset \ (pullbackMatching G phi i).val, a e) := by
    have h_pm : (pullbackMatching G phi i).val = G.edgeFinset.filter (fun e => phi.edgeMap e ∈ petersenMatchings[i.val].toFinset) := rfl
    have h1 : (∑ x ∈ G.edgeFinset.filter (fun e => phi.edgeMap e ∈ petersenMatchings[i.val].toFinset),
        (if phi.edgeMap x ∈ petersenMatchings[i.val].toFinset then a x else 2 * a x)) =
        ∑ x ∈ (pullbackMatching G phi i).val, a x := by
      rw [h_pm]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      simp only [mem_filter] at hx
      rw [ite_eq_left hx.2]
    have h2 : (∑ x ∈ G.edgeFinset.filter (fun e => ¬(phi.edgeMap e ∈ petersenMatchings[i.val].toFinset)),
        (if phi.edgeMap x ∈ petersenMatchings[i.val].toFinset then a x else 2 * a x)) =
        2 * (∑ x ∈ G.edgeFinset \ (pullbackMatching G phi i).val, a x) := by
      have h_sdiff : G.edgeFinset.filter (fun e => ¬(phi.edgeMap e ∈ petersenMatchings[i.val].toFinset)) =
          G.edgeFinset \ (pullbackMatching G phi i).val := by
        ext x; simp only [mem_filter, mem_sdiff, h_pm]; tauto
      rw [h_sdiff, mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have h_not : ¬(phi.edgeMap x ∈ petersenMatchings[i.val].toFinset) := by
        rw [← h_sdiff] at hx; exact (mem_filter.mp hx).2
      rw [ite_eq_right h_not]
    have h_part : (∑ e ∈ G.edgeFinset, (if phi.edgeMap e ∈ petersenMatchings[i.val].toFinset then a e else 2 * a e)) =
        (∑ x ∈ G.edgeFinset.filter (fun e => phi.edgeMap e ∈ petersenMatchings[i.val].toFinset),
          (if phi.edgeMap x ∈ petersenMatchings[i.val].toFinset then a x else 2 * a x)) +
        (∑ x ∈ G.edgeFinset.filter (fun e => ¬(phi.edgeMap e ∈ petersenMatchings[i.val].toFinset)),
          (if phi.edgeMap x ∈ petersenMatchings[i.val].toFinset then a x else 2 * a x)) := by
      exact (sum_filter_add_sum_filter_not G.edgeFinset (fun e => phi.edgeMap e ∈ petersenMatchings[i.val].toFinset) _).symm
    rw [h_part, h1, h2]
  calc (∑ j ∈ Finset.univ.erase i, objective a G (pullbackMatching G phi j))
      = ∑ j ∈ Finset.univ.erase i, ∑ e ∈ (pullbackMatching G phi j).val, a e := rfl
    _ = ∑ j ∈ Finset.univ.erase i, ∑ e ∈ G.edgeFinset, (if phi.edgeMap e ∈ petersenMatchings[j.val].toFinset then a e else 0) := h_swap
    _ = ∑ e ∈ G.edgeFinset, ∑ j ∈ Finset.univ.erase i, (if phi.edgeMap e ∈ petersenMatchings[j.val].toFinset then a e else 0) := Finset.sum_comm
    _ = ∑ e ∈ G.edgeFinset, (if phi.edgeMap e ∈ petersenMatchings[i.val].toFinset then a e else 2 * a e) :=
        Finset.sum_congr rfl h_each_edge
    _ = (∑ e ∈ (pullbackMatching G phi i).val, a e) + 2 * (∑ e ∈ G.edgeFinset \ (pullbackMatching G phi i).val, a e) :=
        h_sum_split

/-- Internal companion theorem (exact rational Petersen-weighted quelling):
    For any Petersen colouring phi, index i, and rational objective a,
    there exists a quelling partner N_j (j ≠ i) achieving at least the average
    objective bound. This is retained in Lean but no longer stated in the
    journal draft; see `extended_results.md`. -/
theorem petersen_weighted_quelling_rational_exact
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : PetersenColouring G) (i : Fin 6)
    (a : Sym2 V → ℚ) :
    ∃ j : Fin 6,
      (j ≠ i) ∧
      (IsQuellingPartner G (pullbackMatching G phi i) (pullbackMatching G phi j)) ∧
      (5 * objective a G (pullbackMatching G phi j) ≥
        (∑ e ∈ (pullbackMatching G phi i).val, a e) +
          2 * (∑ e ∈ G.edgeFinset \ (pullbackMatching G phi i).val, a e)) := by
  have h_card : (Finset.univ.erase i : Finset (Fin 6)).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  have h_avg := exists_ge_avg_five (Finset.univ.erase i) h_card
    (fun j => objective a G (pullbackMatching G phi j))
  obtain ⟨j, hj, h_ge⟩ := h_avg
  have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
  have h_quell := petersen_pullback_is_quelling G phi i j hj_ne
  have h_sum := petersen_pullback_objective_sum G phi i a
  rw [h_sum] at h_ge
  refine ⟨j, hj_ne, h_quell, h_ge⟩

/-- The canonical quelling distribution assigning mass 1/5 to each index j ≠ i. -/
noncomputable def petersenQuellingDistribution
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : PetersenColouring G) (i : Fin 6) :
    QuellingDistribution G (pullbackMatching G phi i) where
  mass M :=
    open Classical in
    (1 / 5 : ℚ) * (((Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M)).card : ℚ)
  mass_nonneg M := by
    classical
    apply mul_nonneg (by norm_num)
    exact Nat.cast_nonneg _
  total_mass := by
    classical
    have h_split : (∑ M : Cubic.Matching.PerfectMatchingEdges G, (((Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M)).card : ℚ)) = 5 := by
      have h_fib : (∑ M : Cubic.Matching.PerfectMatchingEdges G, ((Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M)).card) =
          (Finset.univ.erase i : Finset (Fin 6)).card := by
        have h_card_fib := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ.erase i : Finset (Fin 6)))
          (t := (Finset.univ : Finset (Cubic.Matching.PerfectMatchingEdges G)))
          (f := fun j => pullbackMatching G phi j)
          (fun _ _ => Finset.mem_univ _)
        exact h_card_fib.symm
      have h_erase_card : (Finset.univ.erase i : Finset (Fin 6)).card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
        decide
      rw [← Nat.cast_sum, h_fib, h_erase_card]
      push_cast; rfl
    calc (∑ M : Cubic.Matching.PerfectMatchingEdges G, (1 / 5 : ℚ) * (((Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M)).card : ℚ))
      _ = (1 / 5 : ℚ) * ∑ M : Cubic.Matching.PerfectMatchingEdges G, (((Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M)).card : ℚ) := by
          rw [← Finset.mul_sum]
      _ = (1 / 5 : ℚ) * (5 : ℚ) := by rw [h_split]
      _ = 1 := by norm_num
  support_quelling M hM := by
    classical
    have h_pos : 0 < ((Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M)).card := by
      by_contra hc
      have hz : ((Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M)).card = 0 := by
        omega
      rw [hz] at hM
      simp only [Nat.cast_zero, mul_zero, lt_self_iff_false] at hM
    have h_nonempty : ((Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M)).Nonempty :=
      Finset.card_pos.mp h_pos
    obtain ⟨j, hj⟩ := h_nonempty
    simp only [Finset.mem_filter, Finset.mem_erase] at hj
    obtain ⟨⟨hj_ne, _⟩, hj_eq⟩ := hj
    have hq := petersen_pullback_is_quelling G phi i j hj_ne
    rw [hj_eq] at hq
    exact hq

/-- Vector membership in the quelling polytope for Petersen colouring pullbacks. -/
theorem petersen_in_quelling_polytope
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : PetersenColouring G) (i : Fin 6) :
    let N := fun j : Fin 6 => pullbackMatching G phi j
    let z := fun e : Sym2 V =>
      (1 / 5 : Rat) *
        ∑ j : Fin 6, if j = i then 0 else if e ∈ (N j).val then 1 else 0
    InQuellingPolytope G (N i) z := by
  intro N z
  classical
  refine ⟨petersenQuellingDistribution G phi i, ?_⟩
  intro e he
  dsimp [petersenQuellingDistribution, z, N]
  have h_univ_erase : (∑ j : Fin 6, if j = i then 0 else (if e ∈ (pullbackMatching G phi j).val then (1 : ℚ) else 0)) =
      ∑ j ∈ Finset.univ.erase i, (if e ∈ (pullbackMatching G phi j).val then (1 : ℚ) else 0) := by
    have h_sub : (Finset.univ.erase i : Finset (Fin 6)) ⊆ Finset.univ := subset_univ _
    have h_eq : (∑ j ∈ Finset.univ.erase i, if j = i then (0 : ℚ) else (if e ∈ (pullbackMatching G phi j).val then 1 else 0)) =
        ∑ j : Fin 6, if j = i then (0 : ℚ) else (if e ∈ (pullbackMatching G phi j).val then 1 else 0) := by
      refine Finset.sum_subset (f := fun j : Fin 6 => if j = i then (0 : ℚ) else (if e ∈ (pullbackMatching G phi j).val then 1 else 0)) h_sub ?_
      intro j' _ hj'_not
      have hj'_eq : j' = i := by
        by_contra h
        exact hj'_not (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j'⟩)
      subst hj'_eq
      rw [ite_eq_left rfl]
    rw [← h_eq]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [ite_eq_right hj_ne]
  rw [h_univ_erase]
  have h_sum_fib : (∑ M : Cubic.Matching.PerfectMatchingEdges G, (if e ∈ M.val then (1 / 5 : ℚ) * (((Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M)).card : ℚ) else 0)) =
      (1 / 5 : ℚ) * ∑ j ∈ Finset.univ.erase i, (if e ∈ (pullbackMatching G phi j).val then (1 : ℚ) else 0) := by
    have h_term : ∀ M : Cubic.Matching.PerfectMatchingEdges G,
        (if e ∈ M.val then (1 / 5 : ℚ) * (((Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M)).card : ℚ) else 0) =
        (1 / 5 : ℚ) * ∑ j ∈ (Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M), (if e ∈ (pullbackMatching G phi j).val then (1 : ℚ) else 0) := by
      intro M
      split_ifs with heM
      · have : ∀ j ∈ (Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M),
            (if e ∈ (pullbackMatching G phi j).val then (1 : ℚ) else 0) = 1 := by
          intro j hj
          simp only [mem_filter] at hj
          rw [hj.2, ite_eq_left heM]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      · have : ∀ j ∈ (Finset.univ.erase i).filter (fun j => pullbackMatching G phi j = M),
            (if e ∈ (pullbackMatching G phi j).val then (1 : ℚ) else 0) = 0 := by
          intro j hj
          simp only [mem_filter] at hj
          rw [hj.2, ite_eq_right heM]
        rw [Finset.sum_congr rfl this, Finset.sum_const_zero, mul_zero]
    simp_rw [h_term]
    rw [← Finset.mul_sum]
    congr 1
    have h_fib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.erase i) (t := (Finset.univ : Finset (Cubic.Matching.PerfectMatchingEdges G)))
      (g := fun j => pullbackMatching G phi j)
      (fun _ _ => Finset.mem_univ _)
      (fun j => if e ∈ (pullbackMatching G phi j).val then (1 : ℚ) else 0)
    exact h_fib
  exact h_sum_fib

/-- Derivation of the objective inequality in `thm:petersenweightedquelling`
    directly from polytope membership via `inQuellingPolytope_exists_quelling_partner_ge`. -/
theorem petersen_weighted_quelling_objective_from_polytope
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : PetersenColouring G) (i : Fin 6) (c : Sym2 V → ℚ) :
    ∃ M : Cubic.Matching.PerfectMatchingEdges G,
      IsQuellingPartner G (pullbackMatching G phi i) M ∧
      5 * objective c G M ≥
        (∑ e ∈ (pullbackMatching G phi i).val, c e) +
          2 * (∑ e ∈ G.edgeFinset \ (pullbackMatching G phi i).val, c e) := by
  classical
  let N := fun j : Fin 6 => pullbackMatching G phi j
  let z := fun e : Sym2 V =>
    (1 / 5 : Rat) *
      ∑ j : Fin 6, if j = i then 0 else if e ∈ (N j).val then 1 else 0
  have hz : InQuellingPolytope G (N i) z := petersen_in_quelling_polytope G phi i
  obtain ⟨M, hq, h_obj⟩ := inQuellingPolytope_exists_quelling_partner_ge G (N i) z hz c
  refine ⟨M, hq, ?_⟩
  have h_z_val : ∀ e ∈ G.edgeFinset, z e =
      (1 / 5 : ℚ) * (if e ∈ (N i).val then 1 else 2) := by
    intro e he
    dsimp [z, N]
    have h_erase : (∑ j : Fin 6, if j = i then (0 : ℚ) else if e ∈ (pullbackMatching G phi j).val then 1 else 0) =
        ∑ j ∈ Finset.univ.erase i, (if phi.edgeMap e ∈ petersenMatchings[j.val].toFinset then (1 : ℚ) else 0) := by
      have h_sub : (Finset.univ.erase i : Finset (Fin 6)) ⊆ Finset.univ := subset_univ _
      have h_eq : (∑ j ∈ Finset.univ.erase i, if j = i then (0 : ℚ) else (if e ∈ (pullbackMatching G phi j).val then 1 else 0)) =
          ∑ j : Fin 6, if j = i then (0 : ℚ) else (if e ∈ (pullbackMatching G phi j).val then 1 else 0) := by
        refine Finset.sum_subset (f := fun j : Fin 6 => if j = i then (0 : ℚ) else (if e ∈ (pullbackMatching G phi j).val then (1 : ℚ) else 0)) h_sub ?_
        intro j' _ hj'_not
        have hj'_eq : j' = i := by
          by_contra h
          exact hj'_not (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j'⟩)
        subst hj'_eq
        rw [ite_eq_left rfl]
      rw [← h_eq]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [ite_eq_right hj_ne]
      dsimp [pullbackMatching]
      simp only [mem_filter, he, true_and]
    rw [h_erase]
    have h_count_all : ((Finset.univ : Finset (Fin 6)).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset)).card = 2 :=
      petersen_colouring_two_cover G phi e he
    have h_sum_ones : (∑ j ∈ Finset.univ.erase i, (if phi.edgeMap e ∈ petersenMatchings[j.val].toFinset then (1 : ℚ) else 0)) =
        (((Finset.univ.erase i).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset)).card : ℚ) := by
      have : (∑ j ∈ Finset.univ.erase i, (if phi.edgeMap e ∈ petersenMatchings[j.val].toFinset then (1 : ℚ) else 0)) =
          (∑ j ∈ (Finset.univ.erase i).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset), (1 : ℚ)) := by
        rw [Finset.sum_filter]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h_sum_ones]
    by_cases hi : phi.edgeMap e ∈ petersenMatchings[i.val].toFinset
    · have h_mem : e ∈ (N i).val := by
        simp only [N, pullbackMatching, mem_filter, he, true_and]; exact hi
      rw [ite_eq_left h_mem]
      have h_erase_filt : (Finset.univ.erase i).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset) =
          ((Finset.univ : Finset (Fin 6)).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset)).erase i := by
        ext j; simp only [mem_filter, mem_erase]; tauto
      have h_card1 : ((Finset.univ.erase i).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset)).card = 1 := by
        rw [h_erase_filt, card_erase_of_mem]
        · rw [h_count_all]
        · simp only [mem_filter, mem_univ, true_and]; exact hi
      rw [h_card1]; push_cast; rfl
    · have h_not_mem : ¬ (e ∈ (N i).val) := by
        intro hc
        simp only [N, pullbackMatching, mem_filter] at hc
        exact hi hc.2
      rw [ite_eq_right h_not_mem]
      have h_erase_filt : (Finset.univ.erase i).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset) =
          (Finset.univ : Finset (Fin 6)).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset) := by
        ext j; simp only [mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨_, hj⟩; exact hj
        · intro hj; have : j ≠ i := by rintro rfl; exact hi hj
          exact ⟨⟨this, trivial⟩, hj⟩
      have h_card2 : ((Finset.univ.erase i).filter (fun j => phi.edgeMap e ∈ petersenMatchings[j.val].toFinset)).card = 2 := by
        rw [h_erase_filt]; exact h_count_all
      rw [h_card2]; push_cast; rfl
  have h_inner : (∑ e ∈ G.edgeFinset, c e * z e) =
      (1 / 5 : ℚ) * ((∑ e ∈ (N i).val, c e) + 2 * (∑ e ∈ G.edgeFinset \ (N i).val, c e)) := by
    have h_sub : (N i).val ⊆ G.edgeFinset := (N i).property.1
    have h_split : (∑ e ∈ G.edgeFinset, c e * z e) =
        (∑ e ∈ (N i).val, c e * z e) + (∑ e ∈ G.edgeFinset \ (N i).val, c e * z e) := by
      have h_union : G.edgeFinset = (N i).val ∪ (G.edgeFinset \ (N i).val) := (Finset.union_sdiff_of_subset h_sub).symm
      nth_rw 1 [h_union]
      rw [Finset.sum_union Finset.disjoint_sdiff]
    rw [h_split]
    have h1 : (∑ e ∈ (N i).val, c e * z e) = (1 / 5 : ℚ) * (∑ e ∈ (N i).val, c e) := by
      have : (∑ e ∈ (N i).val, c e * z e) = ∑ e ∈ (N i).val, (1 / 5 : ℚ) * c e := by
        refine Finset.sum_congr rfl (fun e he => ?_)
        have heG : e ∈ G.edgeFinset := (N i).property.1 he
        rw [h_z_val e heG, ite_eq_left he]
        ring
      rw [this, ← Finset.mul_sum]
    have h2 : (∑ e ∈ G.edgeFinset \ (N i).val, c e * z e) = (2 / 5 : ℚ) * (∑ e ∈ G.edgeFinset \ (N i).val, c e) := by
      have : (∑ e ∈ G.edgeFinset \ (N i).val, c e * z e) = ∑ e ∈ G.edgeFinset \ (N i).val, (2 / 5 : ℚ) * c e := by
        refine Finset.sum_congr rfl (fun e he => ?_)
        simp only [mem_sdiff] at he
        rw [h_z_val e he.1, ite_eq_right he.2]
        ring
      rw [this, ← Finset.mul_sum]
    rw [h1, h2]
    ring
  rw [h_inner] at h_obj
  linarith

end SnarkBounds
