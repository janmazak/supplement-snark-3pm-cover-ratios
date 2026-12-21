module

public import SnarkBounds.DefectRatio.CC6Blocks
public import SnarkBounds.DefectRatio.CC6WordEdges
public import SnarkBounds.MatchingFamilies
public import SnarkBounds.GraphProperties
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Colouring defect and coverage ratio of `cc6WordGraph W` (`lem:sumdefect`)

Formalizes Lemma `lem:sumdefect` of `defect_ratio.tex`:
for every nonempty word `W : Fin k -> CC6Letter` (`k >= 1`) with `a = cc6CountP W`
and `b = cc6CountN W`,
- `ColouringDefectEq (cc6WordGraph W) (3 * a)` (`df(G(W)) = 3 a`);
- `(cc6WordGraph W).edgeFinset.card = 177 * a + 87 * b`;
- `CoverageRatioEq (cc6WordGraph W) (59 * a + 29 * b - a) (59 * a + 29 * b)`, including `a = 0`.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

/-! ## 1. Graph-only edge maps and edge partition are in `CC6WordEdges`. -/

/-! ## 2. Pullback of matchings and lower bound on uncovered edges -/

/-- Lane equality for junction edges in possibly different block positions. -/
theorem cc6JunctionEdge_lane_eq {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    {i i' : Fin k} {j1 j2 : Fin 3} (h : cc6WordJunctionEdge W i j1 = cc6WordJunctionEdge W i' j2) :
    j1 = j2 := by
  have h' : ((i, j1) : Fin k × Fin 3) = (i', j2) := cc6JunctionEdge_injective W h
  exact congrArg Prod.snd h'

/-- The block index of an internal edge containing `⟨i, v⟩`. -/
private theorem cc6_internal_fst {k : Nat} [NeZero k] (W : Fin k → CC6Letter) {i0 i : Fin k}
    (e0 : Sym2 (Fin (cc6PoleSize (W i0)))) (v : Fin (cc6PoleSize (W i)))
    (h : (⟨i, v⟩ : CC6WordVertex W) ∈ cc6InternalEdge W i0 e0) : i = i0 := by
  induction e0 using Sym2.ind with | _ a b =>
  simp only [cc6InternalEdge, cc6Vert, Sym2.map_mk, Sym2.mem_iff] at h
  rcases h with h | h <;> exact congrArg Sigma.fst h

/-- Membership of `⟨i, v⟩` in an internal edge of its own block. -/
private theorem cc6_mem_internal_iff {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (i : Fin k)
    (e0 : Sym2 (Fin (cc6PoleSize (W i)))) (v : Fin (cc6PoleSize (W i))) :
    (⟨i, v⟩ : CC6WordVertex W) ∈ cc6InternalEdge W i e0 ↔ v ∈ e0 := by
  induction e0 using Sym2.ind with | _ a b =>
  simp [cc6InternalEdge, cc6Vert, Sym2.map_mk, Sym2.mem_iff]

/-- Transport of a left end-vertex along equal block indices. -/
private theorem cc6_vert_left_eq {k : Nat} [NeZero k] (W : Fin k → CC6Letter) {i j : Fin k}
    (h : i = j) (lane : Fin 3) :
    (⟨i, cc6Left (W i) lane⟩ : CC6WordVertex W) = ⟨j, cc6Left (W j) lane⟩ := by
  subst h; rfl

private theorem cc6_heq_left {k : Nat} [NeZero k] (W : Fin k → CC6Letter) {i j : Fin k}
    (h : i = j) (lane : Fin 3) (v : Fin (cc6PoleSize (W i)))
    (hv : HEq v (cc6Left (W j) lane)) : v = cc6Left (W i) lane := by
  subst h; exact heq_iff_eq.mp hv

private theorem cc6_heq_right {k : Nat} [NeZero k] (W : Fin k → CC6Letter) {i j : Fin k}
    (h : i = j) (lane : Fin 3) (v : Fin (cc6PoleSize (W i)))
    (hv : HEq v (cc6Right (W j) lane)) : v = cc6Right (W i) lane := by
  subst h; exact heq_iff_eq.mp hv

/-- The left end-vertex of block `i` lies on the junction edge from block `i - 1`. -/
private theorem cc6_junction_mem_left {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (i : Fin k)
    (lane : Fin 3) :
    (⟨i, cc6Left (W i) lane⟩ : CC6WordVertex W) ∈ cc6WordJunctionEdge W (i - 1) lane := by
  unfold cc6WordJunctionEdge
  rw [Sym2.mem_iff]
  exact Or.inr (cc6_vert_left_eq W (sub_add_cancel i 1).symm lane)

/-- The right end-vertex of block `i` lies on the junction edge from block `i`. -/
private theorem cc6_junction_mem_right {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (i : Fin k)
    (lane : Fin 3) :
    (⟨i, cc6Right (W i) lane⟩ : CC6WordVertex W) ∈ cc6WordJunctionEdge W i lane :=
  Sym2.mem_mk_left _ _


/-- Left junction embedding of block `i`: lane `j` gives the edge `cc6WordJunctionEdge W (i - 1) j`. -/
def cc6LeftEmb {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (i : Fin k) :
    Fin 3 ↪ Sym2 (CC6WordVertex W) :=
  ⟨fun j => cc6WordJunctionEdge W (i - 1) j, fun _ _ h => cc6JunctionEdge_lane_eq W h⟩

/-- Right junction embedding of block `i`: lane `j` gives the edge `cc6WordJunctionEdge W i j`. -/
def cc6RightEmb {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (i : Fin k) :
    Fin 3 ↪ Sym2 (CC6WordVertex W) :=
  ⟨fun j => cc6WordJunctionEdge W i j, fun _ _ h => cc6JunctionEdge_lane_eq W h⟩

/-- Internal edges of `F` in block `i` through the pole vertex `v`. -/
def cc6IntPart {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (F : Finset (Sym2 (CC6WordVertex W)))
    (i : Fin k) (v : Fin (cc6PoleSize (W i))) : Finset (Sym2 (Fin (cc6PoleSize (W i)))) :=
  ((cc6PoleGraph (W i)).edgeFinset.filter fun e0 => cc6InternalEdge W i e0 ∈ F).filter
    fun e0 => v ∈ e0

/-- Left lanes `j` of block `i` whose junction edge lies in `F` and ends at `v`. -/
def cc6LeftPart {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (F : Finset (Sym2 (CC6WordVertex W)))
    (i : Fin k) (v : Fin (cc6PoleSize (W i))) : Finset (Fin 3) :=
  (Finset.univ : Finset (Fin 3)).filter fun j =>
    cc6WordJunctionEdge W (i - 1) j ∈ F ∧ cc6Left (W i) j = v

/-- Right lanes `j` of block `i` whose junction edge lies in `F` and starts at `v`. -/
def cc6RightPart {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (F : Finset (Sym2 (CC6WordVertex W)))
    (i : Fin k) (v : Fin (cc6PoleSize (W i))) : Finset (Fin 3) :=
  (Finset.univ : Finset (Fin 3)).filter fun j =>
    cc6WordJunctionEdge W i j ∈ F ∧ cc6Right (W i) j = v

private theorem cc6_intPart_mem {k : Nat} [NeZero k] {W : Fin k → CC6Letter}
    {F : Finset (Sym2 (CC6WordVertex W))} {i : Fin k} {v : Fin (cc6PoleSize (W i))}
    {e0 : Sym2 (Fin (cc6PoleSize (W i)))} (h : e0 ∈ cc6IntPart W F i v) :
    e0 ∈ (cc6PoleGraph (W i)).edgeFinset ∧ cc6InternalEdge W i e0 ∈ F ∧ v ∈ e0 := by
  unfold cc6IntPart at h
  simp only [Finset.mem_filter] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem cc6_leftPart_mem {k : Nat} [NeZero k] {W : Fin k → CC6Letter}
    {F : Finset (Sym2 (CC6WordVertex W))} {i : Fin k} {v : Fin (cc6PoleSize (W i))} {j : Fin 3}
    (h : j ∈ cc6LeftPart W F i v) : cc6WordJunctionEdge W (i - 1) j ∈ F ∧ cc6Left (W i) j = v := by
  unfold cc6LeftPart at h
  exact (Finset.mem_filter.mp h).2

private theorem cc6_rightPart_mem {k : Nat} [NeZero k] {W : Fin k → CC6Letter}
    {F : Finset (Sym2 (CC6WordVertex W))} {i : Fin k} {v : Fin (cc6PoleSize (W i))} {j : Fin 3}
    (h : j ∈ cc6RightPart W F i v) : cc6WordJunctionEdge W i j ∈ F ∧ cc6Right (W i) j = v := by
  unfold cc6RightPart at h
  exact (Finset.mem_filter.mp h).2

/-- Internal and left parts are disjoint as edge sets. -/
private theorem cc6_disj_int_left {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (F : Finset (Sym2 (CC6WordVertex W))) (i : Fin k) (v : Fin (cc6PoleSize (W i))) :
    Disjoint ((cc6IntPart W F i v).map (cc6InternalEmb W i))
      ((cc6LeftPart W F i v).map (cc6LeftEmb W i)) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp h1
  obtain ⟨j, _, heq⟩ := Finset.mem_map.mp h2
  exact cc6Internal_ne_junction W i (i - 1) (cc6_intPart_mem he0).1 j heq.symm

/-- The union of internal and left parts is disjoint from the right part. -/
private theorem cc6_disj_union {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (F : Finset (Sym2 (CC6WordVertex W))) (i : Fin k) (v : Fin (cc6PoleSize (W i))) :
    Disjoint ((cc6IntPart W F i v).map (cc6InternalEmb W i) ∪
        (cc6LeftPart W F i v).map (cc6LeftEmb W i))
      ((cc6RightPart W F i v).map (cc6RightEmb W i)) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨j2, hj2, rfl⟩ := Finset.mem_map.mp h2
  rcases Finset.mem_union.mp h1 with hA | hB
  · obtain ⟨e0, he0, heq⟩ := Finset.mem_map.mp hA
    exact cc6Internal_ne_junction W i i (cc6_intPart_mem he0).1 j2 heq
  · obtain ⟨j1, hj1, heq⟩ := Finset.mem_map.mp hB
    have hj : j1 = j2 := cc6JunctionEdge_lane_eq W
      (heq : cc6WordJunctionEdge W (i - 1) j1 = cc6WordJunctionEdge W i j2)
    subst j2
    exact cc6Right_ne_left (W i) j1 j1
      ((cc6_rightPart_mem hj2).2.trans (cc6_leftPart_mem hj1).2.symm)

/-- Incidence split at `⟨i, v⟩`: every edge of `F` through `⟨i, v⟩` is an internal edge of block
`i` through `v`, or a left junction edge with left end `v`, or a right junction edge with right end `v`. -/
private theorem cc6_incidence_hSet {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (F : Finset (Sym2 (CC6WordVertex W))) (hF : F ⊆ (cc6WordGraph W).edgeFinset)
    (i : Fin k) (v : Fin (cc6PoleSize (W i))) :
    F.filter (fun e => (⟨i, v⟩ : CC6WordVertex W) ∈ e) =
      ((cc6IntPart W F i v).map (cc6InternalEmb W i) ∪
        (cc6LeftPart W F i v).map (cc6LeftEmb W i)) ∪
      (cc6RightPart W F i v).map (cc6RightEmb W i) := by
  ext e
  constructor
  · intro he
    obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
    rcases (cc6_edge_mem_iff W e).mp (hF heF) with ⟨i0, e0, he0G, rfl⟩ | ⟨i0, lane, rfl⟩
    · have hi0 := cc6_internal_fst W e0 v hve
      subst i0
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e0, ?_, rfl⟩))
      unfold cc6IntPart
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he0G, heF⟩,
        (cc6_mem_internal_iff W i e0 v).mp hve⟩
    · simp only [cc6WordJunctionEdge, Sym2.mem_iff] at hve
      rcases hve with h | h
      · obtain ⟨hi, hv⟩ := Sigma.mk.inj_iff.mp h
        have hvR := cc6_heq_right W hi lane v hv
        refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨lane, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact heF, hvR.symm⟩
        · show cc6WordJunctionEdge W i lane = cc6WordJunctionEdge W i0 lane
          rw [hi]
      · obtain ⟨hi, hv⟩ := Sigma.mk.inj_iff.mp h
        have hvL := cc6_heq_left W hi lane v hv
        refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨lane, ?_, ?_⟩))
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [hi, add_sub_cancel_right]; exact heF, hvL.symm⟩
        · show cc6WordJunctionEdge W (i - 1) lane = cc6WordJunctionEdge W i0 lane
          rw [hi, add_sub_cancel_right]
  · intro he
    rcases Finset.mem_union.mp he with hAB | hC
    · rcases Finset.mem_union.mp hAB with hA | hB
      · obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp hA
        obtain ⟨_, heF, hv0⟩ := cc6_intPart_mem he0
        exact Finset.mem_filter.mpr ⟨heF, (cc6_mem_internal_iff W i e0 v).mpr hv0⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hB
        obtain ⟨hjF, hvj⟩ := cc6_leftPart_mem hj
        refine Finset.mem_filter.mpr ⟨hjF, ?_⟩
        rw [← hvj]
        exact cc6_junction_mem_left W i j
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hC
      obtain ⟨hjF, hvj⟩ := cc6_rightPart_mem hj
      refine Finset.mem_filter.mpr ⟨hjF, ?_⟩
      rw [← hvj]
      exact cc6_junction_mem_right W i j

/-- Cardinality of the incidence split at `⟨i, v⟩`. -/
theorem cc6_incidence_card {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (F : Finset (Sym2 (CC6WordVertex W))) (hF : F ⊆ (cc6WordGraph W).edgeFinset)
    (i : Fin k) (v : Fin (cc6PoleSize (W i))) :
    (F.filter fun e => (⟨i, v⟩ : CC6WordVertex W) ∈ e).card =
      (cc6IntPart W F i v).card + (cc6LeftPart W F i v).card + (cc6RightPart W F i v).card := by
  rw [cc6_incidence_hSet W F hF i v, Finset.card_union_of_disjoint (cc6_disj_union W F i v),
    Finset.card_union_of_disjoint (cc6_disj_int_left W F i v), Finset.card_map, Finset.card_map,
    Finset.card_map]

/-- Pull a global perfect matching `M` of `cc6WordGraph W` back to an `OpenBlockPM` on block `i`. -/
def pullOpenBlockPM {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (M : Cubic.Matching.PerfectMatchingEdges (cc6WordGraph W)) (i : Fin k) :
    OpenBlockPM (W i) where
  intern := (cc6PoleGraph (W i)).edgeFinset.filter fun e0 => cc6InternalEdge W i e0 ∈ M.val
  intern_sub := Finset.filter_subset _ _
  leftD j := decide (cc6WordJunctionEdge W (i - 1) j ∈ M.val)
  rightD j := decide (cc6WordJunctionEdge W i j ∈ M.val)
  deg_one v := by
    have h := cc6_incidence_card W M.val (fun e he => M.property.1 he) i v
    have hm1 := M.property.2 ⟨i, v⟩
    have hL : (cc6LeftPart W M.val i v).card = ∑ j : Fin 3,
        if decide (cc6WordJunctionEdge W (i - 1) j ∈ M.val) = true ∧ cc6Left (W i) j = v then 1 else 0 := by
      unfold cc6LeftPart
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun j _ => by simp only [decide_eq_true_eq]
    have hR : (cc6RightPart W M.val i v).card = ∑ j : Fin 3,
        if decide (cc6WordJunctionEdge W i j ∈ M.val) = true ∧ cc6Right (W i) j = v then 1 else 0 := by
      unfold cc6RightPart
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun j _ => by simp only [decide_eq_true_eq]
    rw [h, hL, hR] at hm1
    exact hm1

private lemma cast_openBlock_bound (L : CC6Letter) (a b c : OpenBlockPM L) :
    (if L = .P then 3 else 0) + boundaryH a.leftD b.leftD c.leftD ≤
      openBlockUncov L a b c + boundaryH a.rightD b.rightD c.rightD := by
  cases L
  · simpa using p6_blocks_bound a b c
  · simpa using n6_blocks_bound a b c

/-- Uncovered edges of block `i` for three perfect matchings: internal edges of the block and
outgoing junction edges from block `i` that lie in none of the matchings. -/
def cc6BlockUncovEdges {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc6WordGraph W)) (i : Fin k) :
    Finset (Sym2 (CC6WordVertex W)) :=
  (((cc6PoleGraph (W i)).edgeFinset.filter fun e0 =>
      cc6InternalEdge W i e0 ∉ M0.val ∧ cc6InternalEdge W i e0 ∉ M1.val ∧
        cc6InternalEdge W i e0 ∉ M2.val).map (cc6InternalEmb W i)) ∪
  (((Finset.univ : Finset (Fin 3)).filter fun lane =>
      cc6WordJunctionEdge W i lane ∉ M0.val ∧ cc6WordJunctionEdge W i lane ∉ M1.val ∧
        cc6WordJunctionEdge W i lane ∉ M2.val).map
    ⟨fun lane => cc6WordJunctionEdge W i lane, fun _ _ h => cc6JunctionEdge_lane_eq W h⟩)

private theorem cc6_blockUncov_disjoint {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc6WordGraph W)) (i : Fin k) :
    Disjoint
      (((cc6PoleGraph (W i)).edgeFinset.filter fun e0 =>
        cc6InternalEdge W i e0 ∉ M0.val ∧ cc6InternalEdge W i e0 ∉ M1.val ∧
          cc6InternalEdge W i e0 ∉ M2.val).map (cc6InternalEmb W i))
      (((Finset.univ : Finset (Fin 3)).filter fun lane =>
        cc6WordJunctionEdge W i lane ∉ M0.val ∧ cc6WordJunctionEdge W i lane ∉ M1.val ∧
          cc6WordJunctionEdge W i lane ∉ M2.val).map
        ⟨fun lane => cc6WordJunctionEdge W i lane, fun _ _ h => cc6JunctionEdge_lane_eq W h⟩) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp h1
  obtain ⟨lane, _, heq⟩ := Finset.mem_map.mp h2
  exact cc6Internal_ne_junction W i i (Finset.mem_filter.mp he0).1 lane heq.symm

/-- Blocks have pairwise disjoint uncovered-edge sets. -/
private theorem cc6_blockUncov_pairwise {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc6WordGraph W)) :
    ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (cc6BlockUncovEdges W M0 M1 M2) := by
  intro i1 _ i2 _ hne
  show Disjoint (cc6BlockUncovEdges W M0 M1 M2 i1) (cc6BlockUncovEdges W M0 M1 M2 i2)
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [cc6BlockUncovEdges, Finset.mem_union, Finset.mem_map, Finset.mem_filter] at h1 h2
  rcases h1 with ⟨e1, he1, rfl⟩ | ⟨l1, _, rfl⟩
  · rcases h2 with ⟨e2, _, heq⟩ | ⟨l2, _, heq⟩
    · exact hne (cc6Internal_inj_block W heq).symm
    · exact cc6Internal_ne_junction W i1 i2 he1.1 l2 heq.symm
  · rcases h2 with ⟨e2, he2, heq⟩ | ⟨l2, _, heq⟩
    · exact cc6Internal_ne_junction W i2 i1 he2.1 l1 heq
    · have hp : ((i2, l2) : Fin k × Fin 3) = (i1, l1) := cc6JunctionEdge_injective W heq
      exact hne (congrArg Prod.fst hp).symm

/-- Exact partition: the uncovered edges are the disjoint union of the block sets. -/
private theorem cc6_uncov_eq_biUnion {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc6WordGraph W)) :
    (cc6WordGraph W).edgeFinset \ (M0.val ∪ M1.val ∪ M2.val) =
      Finset.univ.biUnion (cc6BlockUncovEdges W M0 M1 M2) := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨heG, hnot⟩
    have hn0 : e ∉ M0.val := fun h => hnot (Or.inl (Or.inl h))
    have hn1 : e ∉ M1.val := fun h => hnot (Or.inl (Or.inr h))
    have hn2 : e ∉ M2.val := fun h => hnot (Or.inr h)
    rcases (cc6_edge_mem_iff W e).mp heG with ⟨i, e0, he0, rfl⟩ | ⟨i, lane, rfl⟩
    · refine ⟨i, ?_⟩
      unfold cc6BlockUncovEdges
      exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨e0, Finset.mem_filter.mpr ⟨he0, hn0, hn1, hn2⟩, rfl⟩)
    · refine ⟨i, ?_⟩
      unfold cc6BlockUncovEdges
      exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨lane, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0, hn1, hn2⟩, rfl⟩)
  · rintro ⟨i, hi⟩
    unfold cc6BlockUncovEdges at hi
    rcases Finset.mem_union.mp hi with hA | hB
    · obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨he0E, hn0, hn1, hn2⟩ := Finset.mem_filter.mp he0
      refine ⟨cc6InternalEdge_mem_edgeFinset W i he0E, ?_⟩
      rintro ((h | h) | h)
      · exact hn0 h
      · exact hn1 h
      · exact hn2 h
    · obtain ⟨lane, hl, rfl⟩ := Finset.mem_map.mp hB
      obtain ⟨_, hn0, hn1, hn2⟩ := Finset.mem_filter.mp hl
      refine ⟨cc6JunctionEdge_mem_edgeFinset W i lane, ?_⟩
      rintro ((h | h) | h)
      · exact hn0 h
      · exact hn1 h
      · exact hn2 h

/-- Block-by-block count of uncovered edges in terms of the pulled open-block matchings. -/
private theorem cc6_blockUncov_card {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc6WordGraph W)) (i : Fin k) :
    (cc6BlockUncovEdges W M0 M1 M2 i).card =
      openBlockUncov (W i) (pullOpenBlockPM W M0 i) (pullOpenBlockPM W M1 i)
        (pullOpenBlockPM W M2 i) := by
  unfold cc6BlockUncovEdges openBlockUncov
  rw [Finset.card_union_of_disjoint (cc6_blockUncov_disjoint W M0 M1 M2 i), Finset.card_map,
    Finset.card_map]
  congr 1
  · congr 1
    apply Finset.filter_congr
    intro e he
    simp only [pullOpenBlockPM, Finset.mem_filter, he, true_and]
  · rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => by simp [pullOpenBlockPM]

/-- Exact uncovered-edge count as the sum of the block counts. -/
theorem cc6_uncov_sum {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc6WordGraph W)) :
    ((cc6WordGraph W).edgeFinset \ (M0.val ∪ M1.val ∪ M2.val)).card =
      ∑ i : Fin k, openBlockUncov (W i) (pullOpenBlockPM W M0 i) (pullOpenBlockPM W M1 i)
        (pullOpenBlockPM W M2 i) := by
  rw [cc6_uncov_eq_biUnion W M0 M1 M2, Finset.card_biUnion (cc6_blockUncov_pairwise W M0 M1 M2)]
  exact Finset.sum_congr rfl fun i _ => cc6_blockUncov_card W M0 M1 M2 i

/-- Lower bound: any 3 perfect matchings of `G(W)` leave at least `3 * cc6CountP W` edges uncovered. -/
theorem cc6_uncov_ge {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc6WordGraph W)) :
    3 * cc6CountP W ≤ ((cc6WordGraph W).edgeFinset \ (M0.val ∪ M1.val ∪ M2.val)).card := by
  rw [cc6_uncov_sum W M0 M1 M2]
  have hshift : ∑ i : Fin k, boundaryH (pullOpenBlockPM W M0 i).leftD (pullOpenBlockPM W M1 i).leftD
      (pullOpenBlockPM W M2 i).leftD =
      ∑ i : Fin k, boundaryH (pullOpenBlockPM W M0 i).rightD (pullOpenBlockPM W M1 i).rightD
        (pullOpenBlockPM W M2 i).rightD := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin k)) _ _ ?_
    intro i
    have hL : ∀ M, (pullOpenBlockPM W M i).leftD = (pullOpenBlockPM W M (i - 1)).rightD := by
      intro M; funext j; rfl
    simp only [hL]
    rfl
  have hsum_bd := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    cast_openBlock_bound (W i) (pullOpenBlockPM W M0 i) (pullOpenBlockPM W M1 i)
      (pullOpenBlockPM W M2 i))
  simp only [Finset.sum_add_distrib] at hsum_bd
  have hcntP : ∑ i : Fin k, (if W i = .P then 3 else 0) = 3 * cc6CountP W := by
    unfold cc6CountP
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hcntP, hshift] at hsum_bd
  omega

theorem cc6_maxCovered_three_le {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    @maxCovered (CC6WordVertex W) inferInstance inferInstance (cc6WordGraph W) inferInstance 3 ≤
      (cc6WordGraph W).edgeFinset.card - 3 * cc6CountP W := by
  classical
  unfold maxCovered
  refine Finset.sup_le fun F _ => ?_
  rw [coveredBy_three_eq_card_union]
  have hsub : (F 0).val ∪ (F 1).val ∪ (F 2).val ⊆ (cc6WordGraph W).edgeFinset :=
    Finset.union_subset (Finset.union_subset (F 0).property.1 (F 1).property.1) (F 2).property.1
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hge := cc6_uncov_ge W (F 0) (F 1) (F 2)
  omega

/-! ## 3. Attaining 3-matching construction (`[4, 2, 4]`, defect `3 * a`) -/

/-- The `c`-th witness `OpenBlockPM` for block type `L`. -/
def cc6LayerOpenPM : (L : CC6Letter) → Fin 3 → OpenBlockPM L
  | .P, 0 => p6Wit0
  | .P, 1 => p6Wit1
  | .P, 2 => p6Wit2
  | .N, 0 => n6Wit0
  | .N, 1 => n6Wit1
  | .N, 2 => n6Wit2

/-- The shared connector boundary mask for layer `c : Fin 3` (`[4, 2, 4]`). -/
def cc6LayerSigma : Fin 3 → Fin 3 → Bool
  | 0 => sigma0
  | 1 => sigma1
  | 2 => sigma2

private lemma cc6LayerOpenPM_leftD (L : CC6Letter) (c : Fin 3) :
    (cc6LayerOpenPM L c).leftD = cc6LayerSigma c := by
  cases L <;> fin_cases c <;> rfl

private lemma cc6LayerOpenPM_rightD (L : CC6Letter) (c : Fin 3) :
    (cc6LayerOpenPM L c).rightD = cc6LayerSigma c := by
  cases L <;> fin_cases c <;> rfl

/-- Edge finset of the `c`-th global witness matching on `cc6WordGraph W`. -/
def cc6AttainEdges {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (c : Fin 3) :
    Finset (Sym2 (CC6WordVertex W)) :=
  (Finset.univ.biUnion fun i : Fin k => (cc6LayerOpenPM (W i) c).intern.map (cc6InternalEmb W i)) ∪
  (((Finset.univ : Finset (Fin k × Fin 3)).filter fun p => cc6LayerSigma c p.2 = true).map
    (cc6JunctionEmb W))

/-- Every edge of the `c`-th witness matching is an edge of `cc6WordGraph W`. -/
theorem cc6AttainEdges_subset {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (c : Fin 3) :
    cc6AttainEdges W c ⊆ (cc6WordGraph W).edgeFinset := by
  intro e he
  simp only [cc6AttainEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_map, Finset.mem_filter] at he
  rcases he with ⟨i, e0, he0, rfl⟩ | ⟨⟨i, lane⟩, _, rfl⟩
  · exact cc6InternalEdge_mem_edgeFinset W i ((cc6LayerOpenPM (W i) c).intern_sub he0)
  · exact cc6JunctionEdge_mem_edgeFinset W i lane

/-- Internal edge of block `i` lies in the `c`-th witness iff its pole edge lies in the layer. -/
private theorem cc6_internal_mem_attain_iff {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (c : Fin 3) (i : Fin k) (e0 : Sym2 (Fin (cc6PoleSize (W i))))
    (he0 : e0 ∈ (cc6PoleGraph (W i)).edgeFinset) :
    cc6InternalEdge W i e0 ∈ cc6AttainEdges W c ↔ e0 ∈ (cc6LayerOpenPM (W i) c).intern := by
  constructor
  · intro h
    simp only [cc6AttainEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, Finset.mem_filter] at h
    rcases h with ⟨i', e', he', heq⟩ | ⟨⟨i', lane⟩, _, heq⟩
    · have hi : i' = i := cc6Internal_inj_block W heq
      subst hi
      have hee : e' = e0 := (cc6InternalEmb W i').injective (show
        cc6InternalEmb W i' e' = cc6InternalEmb W i' e0 from heq)
      rw [← hee]
      exact he'
    · exact absurd heq.symm (cc6Internal_ne_junction W i i' he0 lane)
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_map.mpr ⟨e0, h, rfl⟩⟩)

/-- A junction edge lies in the `c`-th witness iff its lane has `P`-sigma `1`. -/
private theorem cc6_junction_mem_attain_iff {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (c : Fin 3) (j : Fin k) (lane : Fin 3) :
    cc6WordJunctionEdge W j lane ∈ cc6AttainEdges W c ↔ cc6LayerSigma c lane = true := by
  constructor
  · intro h
    simp only [cc6AttainEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, Finset.mem_filter] at h
    rcases h with ⟨i', e', he', heq⟩ | ⟨⟨i', lane'⟩, hs, heq⟩
    · exact absurd heq (cc6Internal_ne_junction W i' j
        ((cc6LayerOpenPM (W i') c).intern_sub he') lane)
    · have hp : ((i', lane') : Fin k × Fin 3) = (j, lane) := cc6JunctionEdge_injective W heq
      have hl : lane' = lane := congrArg Prod.snd hp
      rw [← hl]
      exact hs
  · intro h
    exact Finset.mem_union_right _ (Finset.mem_map.mpr
      ⟨(j, lane), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)

/-- Global witness perfect matching `c : Fin 3` on `cc6WordGraph W`. -/
def cc6AttainPM {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (c : Fin 3) :
    Cubic.Matching.PerfectMatchingEdges (cc6WordGraph W) :=
  ⟨cc6AttainEdges W c, by
    refine ⟨cc6AttainEdges_subset W c, ?_⟩
    rintro ⟨i, v⟩
    rw [cc6_incidence_card W _ (cc6AttainEdges_subset W c) i v]
    have hI : cc6IntPart W (cc6AttainEdges W c) i v =
        (cc6LayerOpenPM (W i) c).intern.filter fun e0 => v ∈ e0 := by
      unfold cc6IntPart
      ext e0
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨he, hA⟩, hv⟩
        exact ⟨(cc6_internal_mem_attain_iff W c i e0 he).mp hA, hv⟩
      · rintro ⟨hI, hv⟩
        have he := (cc6LayerOpenPM (W i) c).intern_sub hI
        exact ⟨⟨he, (cc6_internal_mem_attain_iff W c i e0 he).mpr hI⟩, hv⟩
    have hL : cc6LeftPart W (cc6AttainEdges W c) i v =
        (Finset.univ : Finset (Fin 3)).filter fun j =>
          (cc6LayerOpenPM (W i) c).leftD j = true ∧ cc6Left (W i) j = v := by
      unfold cc6LeftPart
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cc6_junction_mem_attain_iff,
        cc6LayerOpenPM_leftD]
    have hR : cc6RightPart W (cc6AttainEdges W c) i v =
        (Finset.univ : Finset (Fin 3)).filter fun j =>
          (cc6LayerOpenPM (W i) c).rightD j = true ∧ cc6Right (W i) j = v := by
      unfold cc6RightPart
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cc6_junction_mem_attain_iff,
        cc6LayerOpenPM_rightD]
    rw [hI, hL, hR]
    simpa only [Finset.card_filter] using (cc6LayerOpenPM (W i) c).deg_one v⟩

private lemma pull_cc6AttainPM_uncov {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (i : Fin k) :
    openBlockUncov (W i)
      (pullOpenBlockPM W (cc6AttainPM W 0) i)
      (pullOpenBlockPM W (cc6AttainPM W 1) i)
      (pullOpenBlockPM W (cc6AttainPM W 2) i) =
      if W i = .P then 3 else 0 := by
  have heq : ∀ c : Fin 3,
      (pullOpenBlockPM W (cc6AttainPM W c) i).intern = (cc6LayerOpenPM (W i) c).intern ∧
      (pullOpenBlockPM W (cc6AttainPM W c) i).rightD = (cc6LayerOpenPM (W i) c).rightD := by
    intro c
    constructor
    · ext e0
      simp only [pullOpenBlockPM, cc6AttainPM, cc6AttainEdges, Finset.mem_filter, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, cc6JunctionEmb,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨he0, ⟨i0, e1, he1, heq⟩ | ⟨⟨i0, lane⟩, _, heq⟩⟩
        · have hi0 : i0 = i := cc6Internal_inj_block W heq
          subst i0
          have heq' : e1 = e0 := (cc6InternalEmb W i).injective heq
          rwa [← heq']
        · exact absurd heq.symm (cc6Internal_ne_junction W i i0 he0 lane)
      · intro he0
        exact ⟨(cc6LayerOpenPM (W i) c).intern_sub he0, Or.inl ⟨i, e0, he0, rfl⟩⟩
    · funext j
      rw [cc6LayerOpenPM_rightD]
      simp only [pullOpenBlockPM, cc6AttainPM, cc6AttainEdges, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, cc6JunctionEmb,
        Finset.mem_filter, Function.Embedding.coeFn_mk]
      cases hsig : cc6LayerSigma c j
      · simp only [decide_eq_false_iff_not]
        rintro (⟨i0, e0, he0, heq⟩ | ⟨⟨i0, lane⟩, hs, heq⟩)
        · exact cc6Internal_ne_junction W i0 i ((cc6LayerOpenPM (W i0) c).intern_sub he0) j heq
        · have hp : ((i0, lane) : Fin k × Fin 3) = (i, j) := cc6JunctionEdge_injective W heq
          have hj : lane = j := congrArg Prod.snd hp
          subst hj; rw [hsig] at hs; cases hs
      · simp only [decide_eq_true_eq]
        exact Or.inr ⟨(i, j), hsig, rfl⟩
  have hcov_sub (a b c : OpenBlockPM (W i)) (h0 : a.intern = (cc6LayerOpenPM (W i) 0).intern)
      (h1 : b.intern = (cc6LayerOpenPM (W i) 1).intern)
      (h2 : c.intern = (cc6LayerOpenPM (W i) 2).intern)
      (r0 : a.rightD = (cc6LayerOpenPM (W i) 0).rightD)
      (r1 : b.rightD = (cc6LayerOpenPM (W i) 1).rightD)
      (r2 : c.rightD = (cc6LayerOpenPM (W i) 2).rightD) :
      openBlockUncov (W i) a b c =
        openBlockUncov (W i) (cc6LayerOpenPM (W i) 0) (cc6LayerOpenPM (W i) 1) (cc6LayerOpenPM (W i) 2) := by
    unfold openBlockUncov; rw [h0, h1, h2, r0, r1, r2]
  rw [hcov_sub _ _ _ (heq 0).1 (heq 1).1 (heq 2).1 (heq 0).2 (heq 1).2 (heq 2).2]
  cases hWi : W i <;> simp [cc6LayerOpenPM, p6Wit_uncov_eq_three, n6Wit_uncov_eq_zero]

/-- Exact colouring defect `df(G(W)) = 3 * cc6CountP W` (`lem:sumdefect`). -/
theorem cc6_defect {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    ColouringDefectEq (cc6WordGraph W) (3 * cc6CountP W) := by
  refine ⟨cc6AttainPM W 0, le_antisymm (cc6_maxCovered_three_le W) ?_⟩
  have huncov : ((cc6WordGraph W).edgeFinset \
      ((cc6AttainPM W 0).val ∪ (cc6AttainPM W 1).val ∪ (cc6AttainPM W 2).val)).card =
      3 * cc6CountP W := by
    rw [cc6_uncov_sum W (cc6AttainPM W 0) (cc6AttainPM W 1) (cc6AttainPM W 2),
      Finset.sum_congr rfl fun i _ => pull_cc6AttainPM_uncov W i]
    unfold cc6CountP
    rw [Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hsub : (cc6AttainPM W 0).val ∪ (cc6AttainPM W 1).val ∪ (cc6AttainPM W 2).val ⊆
      (cc6WordGraph W).edgeFinset :=
    Finset.union_subset (Finset.union_subset (cc6AttainPM W 0).property.1
      (cc6AttainPM W 1).property.1) (cc6AttainPM W 2).property.1
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hcov : (cc6WordGraph W).edgeFinset.card - 3 * cc6CountP W =
      covered3Card (cc6WordGraph W) (cc6AttainPM W 0) (cc6AttainPM W 1) (cc6AttainPM W 2) := by
    unfold covered3Card; omega
  rw [hcov]
  exact covered3Card_le_maxCovered_three (cc6WordGraph W) (cc6AttainPM W 0) (cc6AttainPM W 1) (cc6AttainPM W 2)

/-- Coverage ratio `m_3(G(W)) = (59 * a + 29 * b - a) / (59 * a + 29 * b)`
for every nonempty word, including words with no `P` blocks. -/
theorem cc6_coverage_ratio_all {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    CoverageRatioEq (cc6WordGraph W)
      (59 * cc6CountP W + 29 * cc6CountN W - cc6CountP W)
      (59 * cc6CountP W + 29 * cc6CountN W) := by
  obtain ⟨M0, hmax⟩ := cc6_defect W
  refine ⟨M0, ?_⟩
  have hedge := cc6_edgeFinset_card W
  rw [hmax, hedge]
  have e1 : 177 * cc6CountP W + 87 * cc6CountN W - 3 * cc6CountP W =
      174 * cc6CountP W + 87 * cc6CountN W := by omega
  have e2 : 59 * cc6CountP W + 29 * cc6CountN W - cc6CountP W =
      58 * cc6CountP W + 29 * cc6CountN W := by omega
  rw [e1, e2]
  ring

/-- Positive-`P` wrapper for callers that also need the ratio to be below one. -/
theorem cc6_coverage_ratio {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (_ha : 1 ≤ cc6CountP W) :
    CoverageRatioEq (cc6WordGraph W)
      (59 * cc6CountP W + 29 * cc6CountN W - cc6CountP W)
      (59 * cc6CountP W + 29 * cc6CountN W) :=
  cc6_coverage_ratio_all W

end SnarkBounds.DefectRatio
