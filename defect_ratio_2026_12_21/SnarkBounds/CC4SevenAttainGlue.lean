module

public import SnarkBounds.FourPoleClosureIncidence
public import Cubic.Matching.External.Edmonds

@[expose] public section


/-!
# Glued attaining triples on circular four-pole words

Generic construction (no `cc4` data).  Given, for every letter `L` and member
`k ∈ Fin 3`, a set `A L k` of internal edges of the pole `Q L`, the three sets of
the word `W` are

* `M_k = (⋃_i A(W i) k, transported to position i) ∪ J`, where `J` is the set of all
  junction edges, for `k = 0` only;

so member `0` takes every junction edge and its internal part must miss every
terminal.  If each vertex `(i, z)` satisfies the local degree condition `hdeg` and the
three local unions have cardinality `c L`, then `M_0, M_1, M_2` are perfect matchings
of `fourPoleCircularGraph Q W` and `|M_0 ∪ M_1 ∪ M_2| = ∑_i (c (W i) + 2)`.

The vertex-count proofs use the position-local decomposition: the internal edges at
position `i` contain only vertices of position `i`, and a junction edge contains
vertices of two consecutive positions.
-/

namespace SnarkBounds.CC4SevenAttainGlue

open SimpleGraph Finset

universe u v

variable {Letter : Type v} (Q : Letter → FourPole.{u}) {n : Nat} [NeZero n] (W : Fin n → Letter)

/-- Member `k` of the local family, transported to position `i` of the word. -/
def attainInt (A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)) (k : Fin 3) (i : Fin n) :
    Finset (Sym2 (FourPoleWordVertex Q W)) :=
  (A (W i) k).image (Sym2.map (fourPoleVertexEmbedding Q W i))

/-- Member `k` of the glued word: internal parts over all positions, together with
all junction edges when `k = 0`. -/
def attainMatch (A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)) (k : Fin 3) :
    Finset (Sym2 (FourPoleWordVertex Q W)) :=
  Finset.univ.biUnion (fun i => attainInt Q W A k i) ∪
    (if k = 0 then fourPoleJunctionEdges Q W else ∅)

variable {Q W}

theorem exists_mem_sym2 {α : Type*} (e : Sym2 α) : ∃ w, w ∈ e := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

omit [NeZero n] in
theorem mem_attainInt {A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)} {k : Fin 3}
    {i : Fin n} {e : Sym2 (FourPoleWordVertex Q W)} :
    e ∈ attainInt Q W A k i ↔ ∃ f ∈ A (W i) k, Sym2.map (fourPoleVertexEmbedding Q W i) f = e := by
  unfold attainInt
  rw [Finset.mem_image]

omit [NeZero n] in
theorem attainInt_fst {A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)} {k : Fin 3}
    {i : Fin n} {e : Sym2 (FourPoleWordVertex Q W)} (he : e ∈ attainInt Q W A k i) :
    ∀ w ∈ e, (w : FourPoleWordVertex Q W).1 = i := by
  obtain ⟨f, _, rfl⟩ := mem_attainInt.1 he
  induction f using Sym2.ind with
  | _ a b =>
    intro w hw
    rw [Sym2.map_mk, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> rfl

theorem attainInt_sub {A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)}
    (hsub : ∀ L k, A L k ⊆ (Q L).graph.edgeFinset) (k : Fin 3) (i : Fin n) :
    attainInt Q W A k i ⊆ (fourPoleCircularGraph Q W).edgeFinset := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := mem_attainInt.1 he
  apply fourPoleInternalEdges_subset_edgeFinset Q W i
  unfold fourPoleInternalEdges
  exact Finset.mem_image.2 ⟨f, hsub _ _ hf, rfl⟩

theorem junction_fst {i : Fin n} {e : Sym2 (FourPoleWordVertex Q W)}
    (he : e ∈ fourPoleJunction Q W i) :
    (∃ w ∈ e, (w : FourPoleWordVertex Q W).1 = i) ∧
      (∃ w ∈ e, (w : FourPoleWordVertex Q W).1 = finNext n i) := by
  unfold fourPoleJunction at he
  obtain ⟨lane, _, rfl⟩ := Finset.mem_image.1 he
  exact ⟨⟨_, Sym2.mem_mk_left _ _, rfl⟩, ⟨_, Sym2.mem_mk_right _ _, rfl⟩⟩

/-- Junction edges are the image of the two lanes; they are pairwise distinct. -/
theorem junction_inj (hWF : ∀ L, (Q L).IsWellFormed) (hn2 : 2 ≤ n) (i : Fin n) :
    Function.Injective (fun lane : Fin 2 =>
      s((⟨i, (Q (W i)).right lane⟩ : FourPoleWordVertex Q W),
        (⟨finNext n i, (Q (W (finNext n i))).left lane⟩ : FourPoleWordVertex Q W))) := by
  intro a b h
  have h' := h
  simp only at h'
  rw [Sym2.eq_iff] at h'
  rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
  · obtain ⟨_, h2⟩ := PSigma.mk.inj_iff.1 h1
    exact (hWF (W i)).2.1 (eq_of_heq h2)
  · obtain ⟨h3, _⟩ := PSigma.mk.inj_iff.1 h1
    exact absurd h3.symm (fourPoleClosure_finNext_ne_self hn2 i)

theorem junction_card (hWF : ∀ L, (Q L).IsWellFormed) (hn2 : 2 ≤ n) (i : Fin n) :
    (fourPoleJunction Q W i).card = 2 := by
  unfold fourPoleJunction
  rw [Finset.card_image_of_injective _ (junction_inj hWF hn2 i)]
  simp

theorem junction_disjoint (hWF : ∀ L, (Q L).IsWellFormed) {i j : Fin n}
    (hij : i ≠ j) : Disjoint (fourPoleJunction Q W i) (fourPoleJunction Q W j) := by
  rw [Finset.disjoint_left]
  intro e he he'
  unfold fourPoleJunction at he he'
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨b, _, hb⟩ := Finset.mem_image.1 he'
  have hb' : s(_, _) = s(_, _) := hb
  rw [Sym2.eq_iff] at hb'
  rcases hb' with ⟨h1, _⟩ | ⟨h1, _⟩
  · obtain ⟨h2, _⟩ := PSigma.mk.inj_iff.1 h1
    exact hij h2.symm
  · obtain ⟨h2, h3⟩ := PSigma.mk.inj_iff.1 h1
    subst h2
    have h4 := eq_of_heq h3
    exact (hWF (W (finNext n i))).2.2.1 a b h4.symm

/-! ## Local families and disjointness -/

/-- A family of edge sets is local when every edge of position `i` has all its
endpoints at position `i`. -/
def IsLocalFamily (Y : Fin n → Finset (Sym2 (FourPoleWordVertex Q W))) : Prop :=
  ∀ i, ∀ e ∈ Y i, ∀ w ∈ e, (w : FourPoleWordVertex Q W).1 = i

omit [NeZero n] in
theorem localFamily_pairwise {Y : Fin n → Finset (Sym2 (FourPoleWordVertex Q W))}
    (hY : IsLocalFamily Y) : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint Y := by
  intro i _ j _ hij
  refine Finset.disjoint_left.2 (fun e he he' => ?_)
  obtain ⟨w, hw⟩ := exists_mem_sym2 e
  exact hij ((hY i e he w hw).symm.trans (hY j e he' w hw))

theorem localFamily_disjoint_junction (hn2 : 2 ≤ n)
    {Y : Fin n → Finset (Sym2 (FourPoleWordVertex Q W))} (hY : IsLocalFamily Y) :
    Disjoint (Finset.univ.biUnion Y) (fourPoleJunctionEdges Q W) := by
  refine Finset.disjoint_left.2 (fun e he he' => ?_)
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 he
  unfold fourPoleJunctionEdges at he'
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 he'
  obtain ⟨⟨w1, hw1, hw1j⟩, ⟨w2, hw2, hw2j⟩⟩ := junction_fst hj
  have e1 : (w1 : FourPoleWordVertex Q W).1 = i := hY i e hi w1 hw1
  have e2 : (w2 : FourPoleWordVertex Q W).1 = i := hY i e hi w2 hw2
  have hij : i = j := e1.symm.trans hw1j
  have h2 : i = finNext n j := e2.symm.trans hw2j
  exact fourPoleClosure_finNext_ne_self hn2 j (h2.symm.trans hij)

theorem junction_union_disjoint_internal (hn2 : 2 ≤ n) (k : Fin 3)
    (A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)) :
    Disjoint (Finset.univ.biUnion (fun i => attainInt Q W A k i)) (fourPoleJunctionEdges Q W) :=
  localFamily_disjoint_junction hn2 (fun _ _ he w hw => attainInt_fst he w hw)

theorem junction_pairwise (hWF : ∀ L, (Q L).IsWellFormed) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (fun i => fourPoleJunction Q W i) := by
  intro i _ j _ hij
  exact junction_disjoint hWF hij

theorem fourPoleJunctionEdges_card (hWF : ∀ L, (Q L).IsWellFormed) (hn2 : 2 ≤ n) :
    (fourPoleJunctionEdges Q W).card = ∑ _i : Fin n, 2 := by
  unfold fourPoleJunctionEdges
  rw [Finset.card_biUnion (junction_pairwise hWF)]
  exact Finset.sum_congr rfl (fun i _ => junction_card hWF hn2 i)

omit [NeZero n] in
theorem attainInt_card (A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)) (i : Fin n) :
    (attainInt Q W A 0 i ∪ attainInt Q W A 1 i ∪ attainInt Q W A 2 i).card =
      (A (W i) 0 ∪ A (W i) 1 ∪ A (W i) 2).card := by
  unfold attainInt
  rw [← Finset.image_union, ← Finset.image_union]
  exact Finset.card_image_of_injective _
    (fourPoleClosure_sym2_map_injective (fourPoleVertexEmbedding Q W i).injective)

/-- The three members together cover the disjoint union of the local triples and the
junction edges. -/
theorem attainMatch_union_eq (A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)) :
    attainMatch Q W A 0 ∪ attainMatch Q W A 1 ∪ attainMatch Q W A 2 =
      Finset.univ.biUnion (fun i => attainInt Q W A 0 i ∪ attainInt Q W A 1 i ∪ attainInt Q W A 2 i)
        ∪ fourPoleJunctionEdges Q W := by
  ext e
  simp only [attainMatch, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    exists_or, ite_true, show ((1 : Fin 3) = 0) = False from by decide,
    show ((2 : Fin 3) = 0) = False from by decide, ite_false, Finset.notMem_empty, or_false]
  tauto

/-- Covered count of the glued triple: `∑_i (c (W i) + 2)`, the `2` being the two
junction edges of position `i`. -/
theorem attain_covered_card (hWF : ∀ L, (Q L).IsWellFormed) (hn2 : 2 ≤ n)
    (A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)) (c : Letter → Nat)
    (hcov : ∀ L, (A L 0 ∪ A L 1 ∪ A L 2).card = c L) :
    (attainMatch Q W A 0 ∪ attainMatch Q W A 1 ∪ attainMatch Q W A 2).card =
      ∑ i : Fin n, (c (W i) + 2) := by
  have hY : IsLocalFamily
      (fun i => attainInt Q W A 0 i ∪ attainInt Q W A 1 i ∪ attainInt Q W A 2 i) := by
    intro i e he w hw
    rcases Finset.mem_union.1 he with h | h
    · rcases Finset.mem_union.1 h with h' | h'
      · exact attainInt_fst h' w hw
      · exact attainInt_fst h' w hw
    · exact attainInt_fst h w hw
  rw [attainMatch_union_eq, Finset.card_union_of_disjoint
    (localFamily_disjoint_junction hn2 hY), Finset.card_biUnion (localFamily_pairwise hY),
    fourPoleJunctionEdges_card hWF hn2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [attainInt_card, hcov]

/-! ## Vertex counts -/

omit [NeZero n] in
theorem mem_map_embed_iff (p : Fin n) (z : (Q (W p)).Vertex) (f : Sym2 (Q (W p)).Vertex) :
    (⟨p, z⟩ : FourPoleWordVertex Q W) ∈ Sym2.map (fourPoleVertexEmbedding Q W p) f ↔ z ∈ f := by
  induction f using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk, Sym2.mem_iff, Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · obtain ⟨_, h2⟩ := PSigma.mk.inj_iff.1 h
        exact Or.inl (eq_of_heq h2)
      · obtain ⟨_, h2⟩ := PSigma.mk.inj_iff.1 h
        exact Or.inr (eq_of_heq h2)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl

omit [NeZero n] in
/-- Internal part at the own position: the count is the local count. -/
theorem attainInt_filter_self (A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)) (k : Fin 3) (p : Fin n) (z : (Q (W p)).Vertex) :
    ((attainInt Q W A k p).filter (fun e => (⟨p, z⟩ : FourPoleWordVertex Q W) ∈ e)).card =
      ((A (W p) k).filter (fun f => z ∈ f)).card := by
  unfold attainInt
  rw [Finset.filter_image]
  have hinj := fourPoleClosure_sym2_map_injective (fourPoleVertexEmbedding Q W p).injective
  rw [Finset.card_image_of_injective _ hinj]
  congr 1
  apply Finset.filter_congr
  intro f _
  exact mem_map_embed_iff p z f

omit [NeZero n] in
theorem attainInt_filter_other (A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex))
    (k : Fin 3) {i p : Fin n} (hip : i ≠ p) (z : (Q (W p)).Vertex) :
    ((attainInt Q W A k i).filter (fun e => (⟨p, z⟩ : FourPoleWordVertex Q W) ∈ e)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hmem
  have := attainInt_fst he _ hmem
  exact hip this.symm

/-- Junction count of one position at a vertex `(p, z)`. -/
theorem junction_filter_card (hWF : ∀ L, (Q L).IsWellFormed) (hn2 : 2 ≤ n) (i p : Fin n)
    (z : (Q (W p)).Vertex) :
    ((fourPoleJunction Q W i).filter (fun e => (⟨p, z⟩ : FourPoleWordVertex Q W) ∈ e)).card =
      (if i = p then ((Finset.univ : Finset (Fin 2)).filter
          (fun l => (Q (W p)).right l = z)).card else 0) +
      (if finNext n i = p then ((Finset.univ : Finset (Fin 2)).filter
          (fun l => (Q (W p)).left l = z)).card else 0) := by
  unfold fourPoleJunction
  rw [Finset.filter_image, Finset.card_image_of_injective _ (junction_inj hWF hn2 i)]
  have hne : finNext n i ≠ i := fourPoleClosure_finNext_ne_self hn2 i
  by_cases hip : i = p
  · subst hip
    have hne' : ¬ (i = finNext n i) := fun h => hne h.symm
    rw [ite_eq_left rfl, ite_eq_right (fun h => hne h), add_zero]
    congr 1
    apply Finset.filter_congr
    intro l _
    simp [Sym2.mem_iff, hne', eq_comm]
  · rw [ite_eq_right hip, zero_add]
    by_cases hf : finNext n i = p
    · rw [ite_eq_left hf]
      subst hf
      congr 1
      apply Finset.filter_congr
      intro l _
      have hne'' : ¬ (i = finNext n i) := fun h => hne h.symm
      simp [Sym2.mem_iff, hne'', eq_comm]
    · rw [ite_eq_right hf]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _ hmem
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h | h
      · exact hip (PSigma.mk.inj_iff.1 h).1.symm
      · exact hf (PSigma.mk.inj_iff.1 h).1.symm

theorem sum_junction_filter (hWF : ∀ L, (Q L).IsWellFormed) (hn2 : 2 ≤ n) (p : Fin n)
    (z : (Q (W p)).Vertex) :
    ∑ i : Fin n, ((fourPoleJunction Q W i).filter
        (fun e => (⟨p, z⟩ : FourPoleWordVertex Q W) ∈ e)).card =
      ((Finset.univ : Finset (Fin 2)).filter (fun l => (Q (W p)).right l = z)).card +
      ((Finset.univ : Finset (Fin 2)).filter (fun l => (Q (W p)).left l = z)).card := by
  simp only [junction_filter_card hWF hn2, Finset.sum_add_distrib]
  congr 1
  · simp
  · rw [Finset.sum_eq_single (fourPoleClosure_finPrev n p)]
    · simp [fourPoleClosure_finNext_finPrev n p]
    · intro b _ hb
      have hfn : finNext n b ≠ p := by
        intro h
        apply hb
        rw [← fourPoleClosure_finPrev_finNext n b, h]
      simp [hfn]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem attainMatch_sub {A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)}
    (hsub : ∀ L k, A L k ⊆ (Q L).graph.edgeFinset) (hn2 : 2 ≤ n) (k : Fin 3) :
    attainMatch Q W A k ⊆ (fourPoleCircularGraph Q W).edgeFinset := by
  intro e he
  unfold attainMatch at he
  rcases Finset.mem_union.1 he with h | h
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h
    exact attainInt_sub hsub k i hi
  · split_ifs at h with hk
    · unfold fourPoleJunctionEdges at h
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h
      exact fourPoleJunction_subset_edgeFinset Q W hn2 i hi
    · simp at h

/-- Vertex counts of the glued members: every vertex lies in exactly one edge. -/
theorem attainMatch_vertex_card (hWF : ∀ L, (Q L).IsWellFormed) (hn2 : 2 ≤ n)
    (A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex))
    (hdeg : ∀ (L : Letter) (k : Fin 3) (z : (Q L).Vertex),
      ((A L k).filter (fun e => z ∈ e)).card +
        (if k = 0 then ((Finset.univ : Finset (Fin 2)).filter (fun l => (Q L).right l = z)).card +
          ((Finset.univ : Finset (Fin 2)).filter (fun l => (Q L).left l = z)).card else 0) = 1)
    (k : Fin 3) (p : Fin n) (z : (Q (W p)).Vertex) :
    ((attainMatch Q W A k).filter (fun e => (⟨p, z⟩ : FourPoleWordVertex Q W) ∈ e)).card = 1 := by
  have hY : IsLocalFamily (fun i => attainInt Q W A k i) := fun i e he w hw =>
    attainInt_fst he w hw
  have hpairI : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => (attainInt Q W A k i).filter (fun e => (⟨p, z⟩ : FourPoleWordVertex Q W) ∈ e)) :=
    fun i _ j _ hij => Finset.disjoint_filter_filter (localFamily_pairwise hY (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) hij)
  have hpairJ : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => (fourPoleJunction Q W i).filter (fun e => (⟨p, z⟩ : FourPoleWordVertex Q W) ∈ e)) :=
    fun i _ j _ hij => Finset.disjoint_filter_filter (junction_disjoint hWF hij)
  have hdisj : Disjoint
      ((Finset.univ.biUnion (fun i => attainInt Q W A k i)).filter
        (fun e => (⟨p, z⟩ : FourPoleWordVertex Q W) ∈ e))
      ((if k = 0 then fourPoleJunctionEdges Q W else ∅).filter
        (fun e => (⟨p, z⟩ : FourPoleWordVertex Q W) ∈ e)) := by
    split_ifs
    · exact Finset.disjoint_filter_filter (localFamily_disjoint_junction hn2 hY)
    · simp
  have hJ : ((if k = 0 then fourPoleJunctionEdges Q W else ∅).filter
      (fun e => (⟨p, z⟩ : FourPoleWordVertex Q W) ∈ e)).card =
      (if k = 0 then ((Finset.univ : Finset (Fin 2)).filter (fun l => (Q (W p)).right l = z)).card +
        ((Finset.univ : Finset (Fin 2)).filter (fun l => (Q (W p)).left l = z)).card else 0) := by
    split_ifs with hk
    · unfold fourPoleJunctionEdges
      rw [Finset.filter_biUnion, Finset.card_biUnion hpairJ]
      exact sum_junction_filter hWF hn2 p z
    · simp
  unfold attainMatch
  rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj, Finset.filter_biUnion,
    Finset.card_biUnion hpairI, Finset.sum_eq_single p
      (fun i _ hip => attainInt_filter_other A k hip z)
      (fun h => absurd (Finset.mem_univ p) h),
    attainInt_filter_self A k p z, hJ]
  exact hdeg (W p) k z

theorem attainMatch_isPerfectMatching (hWF : ∀ L, (Q L).IsWellFormed) (hn2 : 2 ≤ n)
    {A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)}
    (hsub : ∀ L k, A L k ⊆ (Q L).graph.edgeFinset)
    (hdeg : ∀ (L : Letter) (k : Fin 3) (z : (Q L).Vertex),
      ((A L k).filter (fun e => z ∈ e)).card +
        (if k = 0 then ((Finset.univ : Finset (Fin 2)).filter (fun l => (Q L).right l = z)).card +
          ((Finset.univ : Finset (Fin 2)).filter (fun l => (Q L).left l = z)).card else 0) = 1)
    (k : Fin 3) :
    Cubic.Matching.IsPerfectMatchingEdges (fourPoleCircularGraph Q W) (attainMatch Q W A k) := by
  refine ⟨attainMatch_sub hsub hn2 k, ?_⟩
  rintro ⟨p, z⟩
  exact attainMatch_vertex_card hWF hn2 A hdeg k p z

/-- The glued triple: three perfect matchings covering `∑_i (c (W i) + 2)` edges. -/
theorem attain_exists (hWF : ∀ L, (Q L).IsWellFormed) (hn2 : 2 ≤ n)
    {A : (L : Letter) → Fin 3 → Finset (Sym2 (Q L).Vertex)} (c : Letter → Nat)
    (hsub : ∀ L k, A L k ⊆ (Q L).graph.edgeFinset)
    (hdeg : ∀ (L : Letter) (k : Fin 3) (z : (Q L).Vertex),
      ((A L k).filter (fun e => z ∈ e)).card +
        (if k = 0 then ((Finset.univ : Finset (Fin 2)).filter (fun l => (Q L).right l = z)).card +
          ((Finset.univ : Finset (Fin 2)).filter (fun l => (Q L).left l = z)).card else 0) = 1)
    (hcov : ∀ L, (A L 0 ∪ A L 1 ∪ A L 2).card = c L) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (fourPoleCircularGraph Q W),
      covered3Card (fourPoleCircularGraph Q W) M1 M2 M3 = ∑ i : Fin n, (c (W i) + 2) := by
  refine ⟨⟨_, attainMatch_isPerfectMatching hWF hn2 hsub hdeg 0⟩,
    ⟨_, attainMatch_isPerfectMatching hWF hn2 hsub hdeg 1⟩,
    ⟨_, attainMatch_isPerfectMatching hWF hn2 hsub hdeg 2⟩, ?_⟩
  unfold covered3Card
  exact attain_covered_card hWF hn2 A c hcov

end SnarkBounds.CC4SevenAttainGlue
