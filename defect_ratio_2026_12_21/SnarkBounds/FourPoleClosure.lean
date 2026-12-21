module

public import SnarkBounds.FourPoleClosureGirth
public import Cubic.Basic

@[expose] public section


/-! Small-cut and distance-controlled closure. The incidence, edge-pair and
girth proofs are compiled separately to bound elaboration memory. -/

namespace SnarkBounds
open SimpleGraph Finset
universe u v

lemma sym2_map_injective_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e1 e2 h
  induction e1 using Sym2.ind with
  | _ a b =>
    induction e2 using Sym2.ind with
    | _ c d =>
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
      rw [Sym2.eq_iff]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨hf h1, hf h2⟩
      · right; exact ⟨hf h1, hf h2⟩

lemma fin_step_iter (n : Nat) [NeZero n] (s0 : Fin n) :
    ∀ k : Nat, ((finNext n)^[k] s0).val = (s0.val + k) % n
  | 0 => by simp [Nat.mod_eq_of_lt s0.isLt]
  | k + 1 => by
    rw [Function.iterate_succ', Function.comp_apply]
    dsimp [finNext]
    rw [fin_step_iter n s0 k]
    have hn_pos : 0 < n := NeZero.pos n
    have : ((s0.val + k) % n + 1) % n = (s0.val + (k + 1)) % n := by
      by_cases hn1 : n = 1
      · subst n; simp
      · have : 1 < n := by omega
        have h1 : 1 % n = 1 := Nat.mod_eq_of_lt this
        have h_sum : ((s0.val + k) % n + 1) % n = ((s0.val + k) % n + 1 % n) % n := by
          congr 1; rw [h1]
        rw [h_sum, ← Nat.add_mod (s0.val + k) 1 n]
        congr 1
    exact this

/-- The full vertex fiber over one word position. -/
def fourPolePositionFiber
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) (i : Fin n) :
    Finset (FourPoleWordVertex Q W) :=
  Finset.univ.filter (fun z => z.1 = i)

/-- Local shore restricted to the fiber at position `i`. -/
def fourPoleLocalShore {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) (X : Finset (FourPoleWordVertex Q W)) (i : Fin n) :
    Finset (Q (W i)).Vertex :=
  Finset.univ.filter (fun v => (⟨i, v⟩ : FourPoleWordVertex Q W) ∈ X)

lemma mem_fourPoleLocalShore_iff {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) (X : Finset (FourPoleWordVertex Q W)) (i : Fin n)
    (v : (Q (W i)).Vertex) :
    v ∈ fourPoleLocalShore Q W X i ↔ (⟨i, v⟩ : FourPoleWordVertex Q W) ∈ X := by
  simp [fourPoleLocalShore]

lemma fourPoleLocalShore_compl {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) (X : Finset (FourPoleWordVertex Q W)) (i : Fin n) :
    fourPoleLocalShore Q W (Finset.univ \ X) i = Finset.univ \ fourPoleLocalShore Q W X i := by
  ext v
  simp [fourPoleLocalShore]

/-- Positions at which a shore splits the corresponding pole fiber. -/
def fourPoleSplitPositions
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter)
    (X : Finset (FourPoleWordVertex Q W)) : Finset (Fin n) :=
  Finset.univ.filter (fun i =>
    (fourPolePositionFiber Q W i ∩ X).Nonempty ∧
      (fourPolePositionFiber Q W i \ X).Nonempty)

lemma mem_fourPoleSplitPositions_iff {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) (X : Finset (FourPoleWordVertex Q W)) (i : Fin n) :
    i ∈ fourPoleSplitPositions Q W X ↔
      (fourPoleLocalShore Q W X i).Nonempty ∧
      (Finset.univ \ fourPoleLocalShore Q W X i).Nonempty := by
  simp only [fourPoleSplitPositions, Finset.mem_filter, Finset.mem_univ, true_and,
    fourPolePositionFiber, Finset.Nonempty, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨⟨i1, v1⟩, hi1, hx1⟩, ⟨⟨i2, v2⟩, hi2, hx2⟩⟩
    dsimp at hi1 hi2
    subst hi1 hi2
    refine ⟨⟨v1, (mem_fourPoleLocalShore_iff Q W X i2 v1).mpr hx1⟩,
            ⟨v2, fun h => hx2 ((mem_fourPoleLocalShore_iff Q W X i2 v2).mp h)⟩⟩
  · rintro ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩
    refine ⟨⟨⟨i, v1⟩, rfl, (mem_fourPoleLocalShore_iff Q W X i v1).mp hv1⟩,
            ⟨⟨i, v2⟩, rfl, fun h => hv2 ((mem_fourPoleLocalShore_iff Q W X i v2).mpr h)⟩⟩

lemma fourPoleSplitPositions_compl {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) (X : Finset (FourPoleWordVertex Q W)) :
    fourPoleSplitPositions Q W (Finset.univ \ X) = fourPoleSplitPositions Q W X := by
  ext i
  rw [mem_fourPoleSplitPositions_iff, mem_fourPoleSplitPositions_iff,
      fourPoleLocalShore_compl]
  have hsdiff : Finset.univ \ (Finset.univ \ fourPoleLocalShore Q W X i) = fourPoleLocalShore Q W X i :=
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
  rw [hsdiff]
  tauto

lemma fourPoleInternalBoundary_subset {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (X : Finset (FourPoleWordVertex Q W)) (i : Fin n) :
    (SimpleGraph.edgeBoundary (Q (W i)).graph (fourPoleLocalShore Q W X i)).image
      (fun e => Sym2.map (fourPoleVertexEmbedding Q W i) e) ⊆
      SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X ∩ fourPoleInternalEdges Q W i := by
  intro e he
  simp only [Finset.mem_image] at he
  obtain ⟨e0, he0, rfl⟩ := he
  simp only [SimpleGraph.edgeBoundary, Finset.mem_filter] at he0
  obtain ⟨he0_edge, u, hu, v, hv, he0_uv⟩ := he0
  rw [mem_fourPoleLocalShore_iff] at hu
  have hv_not : (⟨i, v⟩ : FourPoleWordVertex Q W) ∉ X := fun h => hv ((mem_fourPoleLocalShore_iff Q W X i v).mpr h)
  simp only [Finset.mem_inter, SimpleGraph.edgeBoundary, Finset.mem_filter, fourPoleInternalEdges]
  refine ⟨⟨?_, ⟨i, u⟩, hu, ⟨i, v⟩, hv_not, ?_⟩, ?_⟩
  · apply fourPoleInternalEdges_subset_edgeFinset Q W i
    simp only [fourPoleInternalEdges, Finset.mem_image]
    exact ⟨e0, he0_edge, rfl⟩
  · rw [he0_uv, Sym2.map_mk]
    rfl
  · exact Finset.mem_image.mpr ⟨e0, he0_edge, rfl⟩

lemma fourPoleInternalBoundary_card_le {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (X : Finset (FourPoleWordVertex Q W)) (i : Fin n) :
    (SimpleGraph.edgeBoundary (Q (W i)).graph (fourPoleLocalShore Q W X i)).card ≤
      (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X ∩ fourPoleInternalEdges Q W i).card := by
  have hinj : Function.Injective (Sym2.map (fourPoleVertexEmbedding Q W i)) :=
    sym2_map_injective_of_injective (fourPoleVertexEmbedding Q W i).injective
  rw [← Finset.card_image_of_injective _ hinj]
  exact Finset.card_le_card (fourPoleInternalBoundary_subset Q W X i)

lemma card_boundary_localShore_ge_two {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) (X : Finset (FourPoleWordVertex Q W)) (i : Fin n)
    (hsplit : i ∈ fourPoleSplitPositions Q W X)
    (hconn : (Q (W i)).graph.Connected)
    (hbridge : SimpleGraph.HasNoBridge (Q (W i)).graph) :
    2 ≤ (SimpleGraph.edgeBoundary (Q (W i)).graph (fourPoleLocalShore Q W X i)).card := by
  rw [mem_fourPoleSplitPositions_iff] at hsplit
  have hX_nonempty : (fourPoleLocalShore Q W X i).Nonempty := hsplit.1
  have hXc_nonempty : (Finset.univ \ fourPoleLocalShore Q W X i).Nonempty := hsplit.2
  obtain ⟨u, hu⟩ := hX_nonempty
  obtain ⟨w, hw⟩ := hXc_nonempty
  have hw_not : w ∉ fourPoleLocalShore Q W X i := (Finset.mem_sdiff.mp hw).2
  obtain ⟨p⟩ := hconn.preconnected u w
  obtain ⟨e, he_p, he_bnd⟩ := exists_boundary_edge_of_walk p hu hw_not
  have hbnd_nonempty : (SimpleGraph.edgeBoundary (Q (W i)).graph (fourPoleLocalShore Q W X i)).Nonempty := ⟨e, he_bnd⟩
  have hpos : 0 < (SimpleGraph.edgeBoundary (Q (W i)).graph (fourPoleLocalShore Q W X i)).card :=
    Finset.card_pos.mpr hbnd_nonempty
  have hno1 : (SimpleGraph.edgeBoundary (Q (W i)).graph (fourPoleLocalShore Q W X i)).card ≠ 1 :=
    hasNoOneBoundary_of_hasNoBridge (Q (W i)).graph hbridge (fourPoleLocalShore Q W X i)
  omega

lemma fourPoleInternalEdges_disjoint {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) (i j : Fin n) (hij : i ≠ j) :
    Disjoint (fourPoleInternalEdges Q W i) (fourPoleInternalEdges Q W j) := by
  rw [Finset.disjoint_left]
  intro e he_i he_j
  simp only [fourPoleInternalEdges, Finset.mem_image] at he_i he_j
  obtain ⟨e1, _, rfl⟩ := he_i
  obtain ⟨e2, _, he2⟩ := he_j
  induction e1 using Sym2.ind with
  | _ u1 v1 =>
    induction e2 using Sym2.ind with
    | _ u2 v2 =>
      rw [Sym2.map_mk, Sym2.map_mk] at he2
      rcases Sym2.eq_iff.mp he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : ((fourPoleVertexEmbedding Q W i) u1).1 = ((fourPoleVertexEmbedding Q W j) u2).1 :=
          congrArg (fun z => z.1) h1.symm
        exact hij this
      · have : ((fourPoleVertexEmbedding Q W i) u1).1 = ((fourPoleVertexEmbedding Q W j) v2).1 :=
          congrArg (fun z => z.1) h1.symm
        exact hij this

lemma fourPoleInternal_junction_disjoint {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (i j : Fin n) :
    Disjoint (fourPoleInternalEdges Q W i) (fourPoleJunction Q W j) := by
  rw [Finset.disjoint_left]
  intro e he_int he_junc
  simp only [fourPoleInternalEdges, Finset.mem_image] at he_int
  obtain ⟨e0, _, rfl⟩ := he_int
  simp only [fourPoleJunction, Finset.mem_image] at he_junc
  obtain ⟨lane, _, he2⟩ := he_junc
  induction e0 using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk] at he2
    rcases Sym2.eq_iff.mp he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h_pos1 : j = i := congrArg (fun z : FourPoleWordVertex Q W => z.1) h1
      have h_pos2 : finNext n j = i := congrArg (fun z : FourPoleWordVertex Q W => z.1) h2
      subst h_pos1
      exact fourPoleClosure_finNext_ne_self hn2 j h_pos2
    · have h_pos1 : j = i := congrArg (fun z : FourPoleWordVertex Q W => z.1) h1
      have h_pos2 : finNext n j = i := congrArg (fun z : FourPoleWordVertex Q W => z.1) h2
      subst h_pos1
      exact fourPoleClosure_finNext_ne_self hn2 j h_pos2

/-- A cut of size below four can split at most one pole fiber.  Charge the
two rail junctions adjacent to every split position and use disjointness of
nonadjacent junctions. -/
theorem fourPoleSmallBoundary_splitPositions_card_le_one
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (_hn2 : 2 <= n)
    (hadmissible : ∀ i, CutAdmissibleFourPole (Q (W i)))
    (X : Finset (FourPoleWordVertex Q W))
    (hsmall : (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X).card < 4) :
    (fourPoleSplitPositions Q W X).card <= 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
  have h2i : 2 ≤ (SimpleGraph.edgeBoundary (Q (W i)).graph (fourPoleLocalShore Q W X i)).card :=
    card_boundary_localShore_ge_two Q W X i hi (hadmissible i).2.2.1 (hadmissible i).2.2.2.2.1
  have h2j : 2 ≤ (SimpleGraph.edgeBoundary (Q (W j)).graph (fourPoleLocalShore Q W X j)).card :=
    card_boundary_localShore_ge_two Q W X j hj (hadmissible j).2.2.1 (hadmissible j).2.2.2.2.1
  have hle_i := (fourPoleInternalBoundary_card_le Q W X i).trans' h2i
  have hle_j := (fourPoleInternalBoundary_card_le Q W X j).trans' h2j
  have hdisj : Disjoint (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X ∩ fourPoleInternalEdges Q W i)
                        (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X ∩ fourPoleInternalEdges Q W j) := by
    apply Disjoint.mono (Finset.inter_subset_right) (Finset.inter_subset_right)
    exact fourPoleInternalEdges_disjoint Q W i j hij
  have hsum := Finset.card_union_of_disjoint hdisj
  have hsub : (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X ∩ fourPoleInternalEdges Q W i) ∪
              (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X ∩ fourPoleInternalEdges Q W j) ⊆
              SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X := by
    apply Finset.union_subset <;> exact Finset.inter_subset_left
  have hcard_le := Finset.card_le_card hsub
  rw [hsum] at hcard_le
  omega

lemma fourPoleJunction_disjoint {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter)
    (hwell : ∀ i, (Q (W i)).IsWellFormed)
    (i j : Fin n) (hij : i ≠ j) :
    Disjoint (fourPoleJunction Q W i) (fourPoleJunction Q W j) := by
  rw [Finset.disjoint_left]
  intro e he_i he_j
  simp only [fourPoleJunction, Finset.mem_image] at he_i he_j
  obtain ⟨lane1, _, rfl⟩ := he_i
  obtain ⟨lane2, _, he2⟩ := he_j
  rcases Sym2.eq_iff.mp he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h_pos1 : (⟨i, (Q (W i)).right lane1⟩ : FourPoleWordVertex Q W).1 =
                  (⟨j, (Q (W j)).right lane2⟩ : FourPoleWordVertex Q W).1 :=
      congrArg (fun z => z.1) h1.symm
    exact hij h_pos1
  · have ⟨hj_eq, hterm_heq⟩ := PSigma.ext_iff.mp h1
    dsimp at hj_eq hterm_heq
    subst hj_eq
    have hterm_eq : (Q (W (finNext n i))).right lane2 = (Q (W (finNext n i))).left lane1 :=
      eq_of_heq hterm_heq
    exact (hwell (finNext n i)).2.2.1 lane1 lane2 hterm_eq.symm

lemma fourPoleJunction_card {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hwell : ∀ i, (Q (W i)).IsWellFormed) (i : Fin n) :
    (fourPoleJunction Q W i).card = 2 := by
  simp only [fourPoleJunction]
  rw [Finset.card_image_of_injective]
  · exact Fintype.card_fin 2
  · intro l1 l2 h
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ⟨_, heq1⟩ := PSigma.ext_iff.mp h1
      dsimp at heq1
      have hl_eq : (Q (W i)).right l1 = (Q (W i)).right l2 := eq_of_heq heq1
      exact (hwell i).2.1 hl_eq
    · have h_pos : (⟨i, (Q (W i)).right l1⟩ : FourPoleWordVertex Q W).1 =
                   (⟨finNext n i, (Q (W (finNext n i))).left l2⟩ : FourPoleWordVertex Q W).1 :=
        congrArg (fun z => z.1) h1
      dsimp at h_pos
      have : finNext n i ≠ i := fourPoleClosure_finNext_ne_self hn2 i
      exact False.elim (this h_pos.symm)

lemma exists_step_transition_of_nonempty_sdiff {n : Nat} [NeZero n]
    (S : Finset (Fin n)) (hS_nonempty : S.Nonempty) (hSc_nonempty : (Finset.univ \ S).Nonempty) :
    (∃ a ∈ S, finNext n a ∉ S) ∧ (∃ b ∉ S, finNext n b ∈ S) := by
  have h_trans1 : ∃ a ∈ S, finNext n a ∉ S := by
    by_contra h_not
    push Not at h_not
    obtain ⟨s0, hs0⟩ := hS_nonempty
    have h_all : ∀ k : Nat, ((finNext n)^[k] s0) ∈ S := by
      intro k
      induction k with
      | zero => exact hs0
      | succ k ih =>
        rw [Function.iterate_succ', Function.comp_apply]
        exact h_not _ ih
    obtain ⟨w, hw⟩ := hSc_nonempty
    have hw_not : w ∉ S := (Finset.mem_sdiff.mp hw).2
    have h_reach : ∃ k : Nat, (finNext n)^[k] s0 = w := by
      let dist := (w.val + n - s0.val) % n
      use dist
      ext
      rw [fin_step_iter n s0 dist]
      dsimp [dist]
      have hs0_lt := s0.isLt
      have hw_lt := w.isLt
      have hn_pos : 0 < n := NeZero.pos n
      by_cases hle : s0.val ≤ w.val
      · have : (w.val + n - s0.val) % n = w.val - s0.val := by
          have h1 : w.val + n - s0.val = (w.val - s0.val) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, Nat.mod_eq_of_lt (by omega : s0.val + (w.val - s0.val) < n)]
        omega
      · have : (w.val + n - s0.val) % n = w.val + n - s0.val := by
          apply Nat.mod_eq_of_lt; omega
        rw [this]
        have : s0.val + (w.val + n - s0.val) = w.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hw_lt]
    obtain ⟨k, rfl⟩ := h_reach
    exact hw_not (h_all k)
  have h_trans2 : ∃ b ∉ S, finNext n b ∈ S := by
    by_contra h_not
    push Not at h_not
    obtain ⟨w0, hw0⟩ := hSc_nonempty
    have hw0_not : w0 ∉ S := (Finset.mem_sdiff.mp hw0).2
    have h_all : ∀ k : Nat, ((finNext n)^[k] w0) ∉ S := by
      intro k
      induction k with
      | zero => exact hw0_not
      | succ k ih =>
        rw [Function.iterate_succ', Function.comp_apply]
        exact h_not _ ih
    obtain ⟨s, hs⟩ := hS_nonempty
    have h_reach : ∃ k : Nat, (finNext n)^[k] w0 = s := by
      let dist := (s.val + n - w0.val) % n
      use dist
      ext
      rw [fin_step_iter n w0 dist]
      dsimp [dist]
      have hw0_lt := w0.isLt
      have hs_lt := s.isLt
      have hn_pos : 0 < n := NeZero.pos n
      by_cases hle : w0.val ≤ s.val
      · have : (s.val + n - w0.val) % n = s.val - w0.val := by
          have h1 : s.val + n - w0.val = (s.val - w0.val) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, Nat.mod_eq_of_lt (by omega : w0.val + (s.val - w0.val) < n)]
        omega
      · have : (s.val + n - w0.val) % n = s.val + n - w0.val := by
          apply Nat.mod_eq_of_lt; omega
        rw [this]
        have : w0.val + (s.val + n - w0.val) = s.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
    obtain ⟨k, rfl⟩ := h_reach
    exact (h_all k) hs
  exact ⟨h_trans1, h_trans2⟩

/-- If no pole fiber is split, a boundary below four cannot have cycles on
both sides: the shore is a union of whole consecutive fibers. -/
theorem fourPoleNoSplit_not_cyclicCut
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hadmissible : ∀ i, CutAdmissibleFourPole (Q (W i)))
    (X : Finset (FourPoleWordVertex Q W))
    (hsmall : (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X).card < 4)
    (hnosplit : (fourPoleSplitPositions Q W X).card = 0) :
    ¬ SimpleGraph.IsCyclicCut (fourPoleCircularGraph Q W) X := by
  intro hcut
  have hX_nonempty : X.Nonempty := hcut.1
  have hXc_nonempty : (Finset.univ \ X).Nonempty := hcut.2.1
  have hnosplit_set : fourPoleSplitPositions Q W X = ∅ := Finset.card_eq_zero.mp hnosplit
  have h_fiber_all_or_none (i : Fin n) :
      (∀ v : (Q (W i)).Vertex, (⟨i, v⟩ : FourPoleWordVertex Q W) ∈ X) ∨
      (∀ v : (Q (W i)).Vertex, (⟨i, v⟩ : FourPoleWordVertex Q W) ∉ X) := by
    have h_not_split : i ∉ fourPoleSplitPositions Q W X := by rw [hnosplit_set]; exact Finset.notMem_empty i
    rw [mem_fourPoleSplitPositions_iff] at h_not_split
    push Not at h_not_split
    by_cases h_empty : (fourPoleLocalShore Q W X i).Nonempty
    · have h_all := h_not_split h_empty
      have h_univ : fourPoleLocalShore Q W X i = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro v
        by_contra hv
        have : (Finset.univ \ fourPoleLocalShore Q W X i).Nonempty := by
          refine ⟨v, ?_⟩
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ v, hv⟩
        rw [h_all] at this
        exact Finset.not_nonempty_empty this
      left
      intro v
      have : v ∈ fourPoleLocalShore Q W X i := by rw [h_univ]; exact Finset.mem_univ v
      exact (mem_fourPoleLocalShore_iff Q W X i v).mp this
    · right
      intro v
      by_contra hv
      have : (fourPoleLocalShore Q W X i).Nonempty := ⟨v, (mem_fourPoleLocalShore_iff Q W X i v).mpr hv⟩
      exact h_empty this
  let S : Finset (Fin n) := Finset.univ.filter (fun i => ∀ v : (Q (W i)).Vertex, (⟨i, v⟩ : FourPoleWordVertex Q W) ∈ X)
  have hS_nonempty : S.Nonempty := by
    obtain ⟨⟨i, v⟩, hv⟩ := hX_nonempty
    refine ⟨i, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    rcases h_fiber_all_or_none i with h_all | h_none
    · exact h_all
    · exact False.elim (h_none v hv)
  have hSc_nonempty : (Finset.univ \ S).Nonempty := by
    obtain ⟨⟨i, v⟩, hv⟩ := hXc_nonempty
    have hv_not : (⟨i, v⟩ : FourPoleWordVertex Q W) ∉ X := (Finset.mem_sdiff.mp hv).2
    refine ⟨i, ?_⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, not_forall, S]
    exact ⟨v, hv_not⟩
  obtain ⟨⟨a, ha_S, ha_next⟩, ⟨b, hb_Sc, hb_next⟩⟩ :=
    exists_step_transition_of_nonempty_sdiff S hS_nonempty hSc_nonempty
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at ha_S hb_next
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, S] at ha_next hb_Sc
  have hab_ne : a ≠ b := by
    rintro rfl
    obtain ⟨v, hv⟩ := hb_Sc
    exact hv (ha_S v)
  have hjunc_a_sub : fourPoleJunction Q W a ⊆ SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X := by
    intro e he
    have he_edge := fourPoleJunction_subset_edgeFinset Q W hn2 a he
    simp only [fourPoleJunction, Finset.mem_image] at he
    obtain ⟨lane, _, rfl⟩ := he
    simp only [SimpleGraph.edgeBoundary, Finset.mem_filter]
    refine ⟨he_edge, ⟨a, (Q (W a)).right lane⟩, ha_S _,
            ⟨finNext n a, (Q (W (finNext n a))).left lane⟩, ?_, rfl⟩
    rcases h_fiber_all_or_none (finNext n a) with h_all | h_none
    · obtain ⟨v, hv⟩ := ha_next; exact False.elim (hv (h_all v))
    · exact h_none _
  have hjunc_b_sub : fourPoleJunction Q W b ⊆ SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X := by
    intro e he
    have he_edge := fourPoleJunction_subset_edgeFinset Q W hn2 b he
    simp only [fourPoleJunction, Finset.mem_image] at he
    obtain ⟨lane, _, rfl⟩ := he
    simp only [SimpleGraph.edgeBoundary, Finset.mem_filter]
    refine ⟨he_edge, ⟨finNext n b, (Q (W (finNext n b))).left lane⟩, hb_next _,
            ⟨b, (Q (W b)).right lane⟩, ?_, Sym2.eq_swap⟩
    rcases h_fiber_all_or_none b with h_all | h_none
    · exfalso; obtain ⟨v, hv⟩ := hb_Sc; exact hv (h_all v)
    · exact h_none _
  have hdisj := fourPoleJunction_disjoint Q W (fun i => (hadmissible i).1) a b hab_ne
  have hjunc_a_card : (fourPoleJunction Q W a).card = 2 :=
    fourPoleJunction_card Q W hn2 (fun i => (hadmissible i).1) a
  have hjunc_b_card : (fourPoleJunction Q W b).card = 2 :=
    fourPoleJunction_card Q W hn2 (fun i => (hadmissible i).1) b
  have hunion_sub : fourPoleJunction Q W a ∪ fourPoleJunction Q W b ⊆
                    SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X :=
    Finset.union_subset hjunc_a_sub hjunc_b_sub
  have hcard_le := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj, hjunc_a_card, hjunc_b_card] at hcard_le
  omega

def fourPoleRightJunctionBoundary {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (X : Finset (FourPoleWordVertex Q W)) (i : Fin n) :
    Finset (Sym2 (FourPoleWordVertex Q W)) :=
  (Finset.univ.filter (fun lane => (Q (W i)).right lane ∈ fourPoleLocalShore Q W X i)).image
    (fun lane => s(⟨i, (Q (W i)).right lane⟩, ⟨finNext n i, (Q (W (finNext n i))).left lane⟩))

def fourPoleLeftJunctionBoundary {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (X : Finset (FourPoleWordVertex Q W)) (i : Fin n) :
    Finset (Sym2 (FourPoleWordVertex Q W)) :=
  (Finset.univ.filter (fun lane => (Q (W i)).left lane ∈ fourPoleLocalShore Q W X i)).image
    (fun lane => s(⟨fourPoleClosure_finPrev n i, (Q (W (fourPoleClosure_finPrev n i))).right lane⟩, ⟨i, (Q (W i)).left lane⟩))

lemma fourPoleRightJunctionBoundary_subset {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (X : Finset (FourPoleWordVertex Q W)) (i : Fin n)
    (h_empty_next : ∀ v, (⟨finNext n i, v⟩ : FourPoleWordVertex Q W) ∉ X) :
    fourPoleRightJunctionBoundary Q W X i ⊆
      SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X ∩ fourPoleJunction Q W i := by
  intro e he
  simp only [fourPoleRightJunctionBoundary, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨lane, hlane, rfl⟩ := he
  rw [mem_fourPoleLocalShore_iff] at hlane
  have he_junc : s(⟨i, (Q (W i)).right lane⟩, ⟨finNext n i, (Q (W (finNext n i))).left lane⟩) ∈ fourPoleJunction Q W i := by
    simp only [fourPoleJunction, Finset.mem_image]
    exact ⟨lane, Finset.mem_univ _, rfl⟩
  have he_edge := fourPoleJunction_subset_edgeFinset Q W hn2 i he_junc
  simp only [Finset.mem_inter, SimpleGraph.edgeBoundary, Finset.mem_filter]
  refine ⟨⟨he_edge, ⟨i, (Q (W i)).right lane⟩, hlane,
          ⟨finNext n i, (Q (W (finNext n i))).left lane⟩, h_empty_next _, rfl⟩, he_junc⟩

lemma fourPoleLeftJunctionBoundary_subset {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (X : Finset (FourPoleWordVertex Q W)) (i : Fin n)
    (h_empty_prev : ∀ v, (⟨fourPoleClosure_finPrev n i, v⟩ : FourPoleWordVertex Q W) ∉ X) :
    fourPoleLeftJunctionBoundary Q W X i ⊆
      SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X ∩ fourPoleJunction Q W (fourPoleClosure_finPrev n i) := by
  intro e he
  simp only [fourPoleLeftJunctionBoundary, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨lane, hlane, rfl⟩ := he
  rw [mem_fourPoleLocalShore_iff] at hlane
  have he_junc : s(⟨fourPoleClosure_finPrev n i, (Q (W (fourPoleClosure_finPrev n i))).right lane⟩, ⟨i, (Q (W i)).left lane⟩) ∈ fourPoleJunction Q W (fourPoleClosure_finPrev n i) := by
    simp only [fourPoleJunction, Finset.mem_image]
    refine ⟨lane, Finset.mem_univ _, ?_⟩
    congr 1
    have : finNext n (fourPoleClosure_finPrev n i) = i := fourPoleClosure_finNext_finPrev n i
    revert this
    generalize finNext n (fourPoleClosure_finPrev n i) = i'
    rintro rfl
    rfl
  have he_edge := fourPoleJunction_subset_edgeFinset Q W hn2 (fourPoleClosure_finPrev n i) he_junc
  simp only [Finset.mem_inter, SimpleGraph.edgeBoundary, Finset.mem_filter]
  refine ⟨⟨he_edge, ⟨i, (Q (W i)).left lane⟩, hlane,
          ⟨fourPoleClosure_finPrev n i, (Q (W (fourPoleClosure_finPrev n i))).right lane⟩, h_empty_prev _, Sym2.eq_swap⟩, he_junc⟩

lemma fourPoleRightJunctionBoundary_card {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n) (i : Fin n)
    (hwell : (Q (W i)).IsWellFormed) (X : Finset (FourPoleWordVertex Q W)) :
    (fourPoleRightJunctionBoundary Q W X i).card =
      (fourPoleLocalShore Q W X i ∩ (Finset.univ.image (Q (W i)).right)).card := by
  dsimp [fourPoleRightJunctionBoundary]
  rw [Finset.card_image_of_injective]
  · have : (fourPoleLocalShore Q W X i ∩ Finset.univ.image (Q (W i)).right) =
           (Finset.univ.filter (fun lane => (Q (W i)).right lane ∈ fourPoleLocalShore Q W X i)).image (Q (W i)).right := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨hv, lane, rfl⟩
        exact ⟨lane, hv, rfl⟩
      · rintro ⟨lane, hlane, rfl⟩
        exact ⟨hlane, lane, rfl⟩
    rw [this, Finset.card_image_of_injective _ hwell.2.1]
  · intro l1 l2 h
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ⟨_, heq1⟩ := PSigma.ext_iff.mp h1
      dsimp at heq1
      have hl_eq : (Q (W i)).right l1 = (Q (W i)).right l2 := eq_of_heq heq1
      exact hwell.2.1 hl_eq
    · have h_pos : (⟨i, (Q (W i)).right l1⟩ : FourPoleWordVertex Q W).1 =
                   (⟨finNext n i, (Q (W (finNext n i))).left l2⟩ : FourPoleWordVertex Q W).1 :=
        congrArg (fun z => z.1) h1
      dsimp at h_pos
      have : finNext n i ≠ i := fourPoleClosure_finNext_ne_self hn2 i
      exact False.elim (this h_pos.symm)

lemma fourPoleLeftJunctionBoundary_card {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n) (i : Fin n)
    (hwell : (Q (W i)).IsWellFormed) (X : Finset (FourPoleWordVertex Q W)) :
    (fourPoleLeftJunctionBoundary Q W X i).card =
      (fourPoleLocalShore Q W X i ∩ (Finset.univ.image (Q (W i)).left)).card := by
  dsimp [fourPoleLeftJunctionBoundary]
  rw [Finset.card_image_of_injective]
  · have : (fourPoleLocalShore Q W X i ∩ Finset.univ.image (Q (W i)).left) =
           (Finset.univ.filter (fun lane => (Q (W i)).left lane ∈ fourPoleLocalShore Q W X i)).image (Q (W i)).left := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨hv, lane, rfl⟩
        exact ⟨lane, hv, rfl⟩
      · rintro ⟨lane, hlane, rfl⟩
        exact ⟨hlane, lane, rfl⟩
    rw [this, Finset.card_image_of_injective _ hwell.1]
  · intro l1 l2 h
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ⟨_, heq1⟩ := PSigma.ext_iff.mp h2
      dsimp at heq1
      have hl_eq : (Q (W i)).left l1 = (Q (W i)).left l2 := eq_of_heq heq1
      exact hwell.1 hl_eq
    · have h_pos : (⟨i, (Q (W i)).left l1⟩ : FourPoleWordVertex Q W).1 =
                   (⟨fourPoleClosure_finPrev n i, (Q (W (fourPoleClosure_finPrev n i))).right l2⟩ : FourPoleWordVertex Q W).1 :=
        congrArg (fun z => z.1) h2
      dsimp at h_pos
      have : fourPoleClosure_finPrev n i ≠ i := fourPoleClosure_finPrev_ne_self hn2 i
      exact False.elim (this h_pos.symm)

lemma terminal_inter_card_eq_left_add_right (Q : FourPole)
    (hwell : Q.IsWellFormed) (Y : Finset Q.Vertex) :
    (Y ∩ Q.terminals).card =
      (Y ∩ (Finset.univ.image Q.left)).card + (Y ∩ (Finset.univ.image Q.right)).card := by
  dsimp [FourPole.terminals]
  have hdisj : Disjoint (Y ∩ (Finset.univ.image Q.left)) (Y ∩ (Finset.univ.image Q.right)) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
    obtain ⟨-, l1, rfl⟩ := hx1
    obtain ⟨-, l2, heq⟩ := hx2
    exact hwell.2.2.1 l1 l2 heq.symm
  have heq : Y ∩ (Finset.univ.image Q.left ∪ Finset.univ.image Q.right) =
             (Y ∩ Finset.univ.image Q.left) ∪ (Y ∩ Finset.univ.image Q.right) := by
    ext x; simp; tauto
  rw [heq, Finset.card_union_of_disjoint hdisj]

theorem fourPoleOneSplit_single_fiber_not_cyclicShore
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hadmissible : ∀ i, CutAdmissibleFourPole (Q (W i)))
    (X : Finset (FourPoleWordVertex Q W))
    (i0 : Fin n)
    (h_single : ∀ j, j ≠ i0 -> ∀ v, (⟨j, v⟩ : FourPoleWordVertex Q W) ∉ X)
    (hsplit : i0 ∈ fourPoleSplitPositions Q W X)
    (hsmall : (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X).card < 4) :
    ¬ SimpleGraph.cyclicShore (fourPoleCircularGraph Q W) X := by
  let Q0 := Q (W i0)
  let X0 := fourPoleLocalShore Q W X i0
  have hwell := (hadmissible i0).1
  have h2 := card_boundary_localShore_ge_two Q W X i0 hsplit (hadmissible i0).2.2.1 (hadmissible i0).2.2.2.2.1
  have h_empty_next : ∀ v, (⟨finNext n i0, v⟩ : FourPoleWordVertex Q W) ∉ X :=
    h_single (finNext n i0) (fourPoleClosure_finNext_ne_self hn2 i0)
  have h_empty_prev : ∀ v, (⟨fourPoleClosure_finPrev n i0, v⟩ : FourPoleWordVertex Q W) ∉ X :=
    h_single (fourPoleClosure_finPrev n i0) (fourPoleClosure_finPrev_ne_self hn2 i0)
  have hsub_int := fourPoleInternalBoundary_subset Q W X i0
  have hsub_R := fourPoleRightJunctionBoundary_subset Q W hn2 X i0 h_empty_next
  have hsub_L := fourPoleLeftJunctionBoundary_subset Q W hn2 X i0 h_empty_prev
  have hdisj_RL : Disjoint (fourPoleJunction Q W i0) (fourPoleJunction Q W (fourPoleClosure_finPrev n i0)) :=
    fourPoleJunction_disjoint Q W (fun i => (hadmissible i).1) i0 (fourPoleClosure_finPrev n i0) (fourPoleClosure_finPrev_ne_self hn2 i0).symm
  have hdisj_int_R : Disjoint (fourPoleInternalEdges Q W i0) (fourPoleJunction Q W i0) :=
    fourPoleInternal_junction_disjoint Q W hn2 i0 i0
  have hdisj_int_L : Disjoint (fourPoleInternalEdges Q W i0) (fourPoleJunction Q W (fourPoleClosure_finPrev n i0)) :=
    fourPoleInternal_junction_disjoint Q W hn2 i0 (fourPoleClosure_finPrev n i0)
  have hE_int : (SimpleGraph.edgeBoundary Q0.graph X0).image (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e) ⊆ SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X :=
    hsub_int.trans Finset.inter_subset_left
  have hE_R : fourPoleRightJunctionBoundary Q W X i0 ⊆ SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X :=
    hsub_R.trans Finset.inter_subset_left
  have hE_L : fourPoleLeftJunctionBoundary Q W X i0 ⊆ SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X :=
    hsub_L.trans Finset.inter_subset_left
  have hcard_int : ((SimpleGraph.edgeBoundary Q0.graph X0).image (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e)).card =
                   (SimpleGraph.edgeBoundary Q0.graph X0).card := by
    apply Finset.card_image_of_injective
    exact sym2_map_injective_of_injective (fourPoleVertexEmbedding Q W i0).injective
  have hcard_R := fourPoleRightJunctionBoundary_card Q W hn2 i0 hwell X
  have hcard_L := fourPoleLeftJunctionBoundary_card Q W hn2 i0 hwell X
  have hdisj1 : Disjoint ((SimpleGraph.edgeBoundary Q0.graph X0).image (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e))
                        (fourPoleRightJunctionBoundary Q W X i0) := by
    apply Disjoint.mono (hsub_int.trans Finset.inter_subset_right) (hsub_R.trans Finset.inter_subset_right)
    exact hdisj_int_R
  have hdisj2 : Disjoint ((SimpleGraph.edgeBoundary Q0.graph X0).image (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e))
                        (fourPoleLeftJunctionBoundary Q W X i0) := by
    apply Disjoint.mono (hsub_int.trans Finset.inter_subset_right) (hsub_L.trans Finset.inter_subset_right)
    exact hdisj_int_L
  have hdisj3 : Disjoint (fourPoleRightJunctionBoundary Q W X i0) (fourPoleLeftJunctionBoundary Q W X i0) := by
    apply Disjoint.mono (hsub_R.trans Finset.inter_subset_right) (hsub_L.trans Finset.inter_subset_right)
    exact hdisj_RL
  have hdisj_union : Disjoint ((SimpleGraph.edgeBoundary Q0.graph X0).image (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e))
                              (fourPoleRightJunctionBoundary Q W X i0 ∪ fourPoleLeftJunctionBoundary Q W X i0) :=
    Finset.disjoint_union_right.mpr ⟨hdisj1, hdisj2⟩
  have hunion_all : ((SimpleGraph.edgeBoundary Q0.graph X0).image (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e)) ∪
                    (fourPoleRightJunctionBoundary Q W X i0 ∪ fourPoleLeftJunctionBoundary Q W X i0) ⊆
                    SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X := by
    apply Finset.union_subset hE_int
    apply Finset.union_subset hE_R hE_L
  have hbound_le := Finset.card_le_card hunion_all
  rw [Finset.card_union_of_disjoint hdisj_union, Finset.card_union_of_disjoint hdisj3,
      hcard_int, hcard_R, hcard_L] at hbound_le
  have hLR : (X0 ∩ Finset.univ.image Q0.right).card + (X0 ∩ Finset.univ.image Q0.left).card = (X0 ∩ Q0.terminals).card := by
    rw [add_comm, ← terminal_inter_card_eq_left_add_right Q0 hwell X0]
  rw [hLR] at hbound_le
  have hbnd_val : (SimpleGraph.edgeBoundary Q0.graph X0).card = 2 ∨ (SimpleGraph.edgeBoundary Q0.graph X0).card = 3 := by
    have : (SimpleGraph.edgeBoundary Q0.graph X0).card = (SimpleGraph.edgeBoundary (Q (W i0)).graph (fourPoleLocalShore Q W X i0)).card := rfl
    omega
  have hX0_card1 : X0.card = 1 := by
    rcases hbnd_val with h2_eq | h3_eq
    · have hterm_le1 : (X0 ∩ Q0.terminals).card ≤ 1 := by omega
      have h2cut := (hadmissible i0).2.2.2.2.2.1 X0 h2_eq
      rcases h2cut with ⟨z, hz_term, hz_eq | hz_eq⟩ | h2split
      · rw [hz_eq, Finset.card_singleton]
      · have : (X0 ∩ Q0.terminals).card = Q0.terminals.card - 1 := by
          have hsub : Q0.terminals \ {z} = X0 ∩ Q0.terminals := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_inter]
            constructor
            · rintro ⟨hxT, hxz⟩; refine ⟨?_, hxT⟩
              by_contra hxX
              have : x ∈ Finset.univ \ X0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxX⟩
              rw [hz_eq, Finset.mem_singleton] at this
              exact hxz this
            · rintro ⟨hxX, hxT⟩; refine ⟨hxT, ?_⟩
              rintro rfl
              have : x ∈ Finset.univ \ X0 := by rw [hz_eq]; exact Finset.mem_singleton_self x
              exact (Finset.mem_sdiff.mp this).2 hxX
          rw [← hsub, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hz_term), Finset.card_singleton]
        have h4terms : Q0.terminals.card = 4 := by
          dsimp [FourPole.terminals, Q0]
          have hL : (Finset.univ.image (Q (W i0)).left).card = 2 := by
            rw [Finset.card_image_of_injective _ hwell.1]
            exact Fintype.card_fin 2
          have hR : (Finset.univ.image (Q (W i0)).right).card = 2 := by
            rw [Finset.card_image_of_injective _ hwell.2.1]
            exact Fintype.card_fin 2
          have hd : Disjoint (Finset.univ.image (Q (W i0)).left) (Finset.univ.image (Q (W i0)).right) := by
            rw [Finset.disjoint_left]
            rintro v hv1 hv2
            simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv1 hv2
            obtain ⟨l1, rfl⟩ := hv1
            obtain ⟨l2, heq⟩ := hv2
            exact hwell.2.2.1 l1 l2 heq.symm
          rw [Finset.card_union_of_disjoint hd, hL, hR]
        rw [h4terms] at this
        omega
      · dsimp [FourPole.CutSplitsTerminalsTwoTwo] at h2split
        rw [h2split] at hbound_le
        omega
    · have hterm_zero : (X0 ∩ Q0.terminals).card = 0 := by omega
      have hterm_sub : Q0.terminals ⊆ Finset.univ \ X0 := by
        intro t ht
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ t, ?_⟩
        intro htX
        have : t ∈ X0 ∩ Q0.terminals := Finset.mem_inter.mpr ⟨htX, ht⟩
        rw [Finset.card_eq_zero.mp hterm_zero] at this
        exact Finset.notMem_empty t this
      have h3cut := (hadmissible i0).2.2.2.2.2.2 X0 h3_eq (Or.inr hterm_sub)
      dsimp [FourPole.CutIsolatesNonterminalOppositeAllTerminals] at h3cut
      rcases h3cut with ⟨hT_sub, z, _, _⟩ | ⟨_, z, _, hz_eq⟩
      · obtain ⟨t, ht⟩ : Q0.terminals.Nonempty := ⟨Q0.left 0, by simp [FourPole.terminals]⟩
        have htX : t ∈ X0 := hT_sub ht
        have htXc : t ∈ Finset.univ \ X0 := hterm_sub ht
        have ht_not : t ∉ X0 := (Finset.mem_sdiff.mp htXc).2
        exact False.elim (ht_not htX)
      · rw [hz_eq, Finset.card_singleton]
  have hX_card : X.card = 1 := by
    have hX_eq : X = X0.image (fourPoleVertexEmbedding Q W i0) := by
      ext ⟨j, v⟩
      simp only [Finset.mem_image]
      constructor
      · intro hmem
        by_cases hj : j = i0
        · subst hj; refine ⟨v, (mem_fourPoleLocalShore_iff Q W X j v).mpr hmem, rfl⟩
        · exact False.elim (h_single j hj v hmem)
      · rintro ⟨v0, hv0, heq⟩
        have ⟨hj_eq, hv_heq⟩ := PSigma.ext_iff.mp heq
        dsimp at hj_eq hv_heq
        subst hj_eq
        have hv_eq : v0 = v := eq_of_heq hv_heq
        subst hv_eq
        exact (mem_fourPoleLocalShore_iff Q W X i0 v0).mp hv0
    rw [hX_eq, Finset.card_image_of_injective _ (fourPoleVertexEmbedding Q W i0).injective, hX0_card1]
  apply not_cyclicShore_of_card_le_two (fourPoleCircularGraph Q W) X
  omega

lemma fourPole_all_unsplit_same {n : Nat} [NeZero n] (hn2 : 2 <= n) (i0 : Fin n)
    (S : Finset (Fin n))
    (h_no_trans : ∀ k, k ≠ i0 → finNext n k ≠ i0 → (k ∈ S ↔ finNext n k ∈ S)) :
    (∀ j, j ≠ i0 → j ∈ S) ∨ (∀ j, j ≠ i0 → j ∉ S) := by
  let s (m : Nat) : Fin n := (finNext n)^[m + 1] i0
  have hs_succ (m : Nat) : finNext n (s m) = s (m + 1) := by
    dsimp [s]
    have h1 := congr_fun (Function.iterate_succ' (finNext n) m) (finNext n i0)
    have h2 := congr_fun (Function.iterate_succ (finNext n) m) (finNext n i0)
    dsimp at h1 h2
    rw [← h1, h2]
  have hs_val (m : Nat) : (s m).val = (i0.val + (m + 1)) % n := fin_step_iter n i0 (m + 1)
  have hs_ne_i0 : ∀ m : Nat, m + 1 < n → s m ≠ i0 := by
    intro m hm heq
    have hval := hs_val m
    have heq_val := congrArg Fin.val heq
    rw [hval] at heq_val
    have hi := i0.isLt
    by_cases hle : i0.val + (m + 1) < n
    · rw [Nat.mod_eq_of_lt hle] at heq_val
      omega
    · have : (i0.val + (m + 1)) % n = i0.val + (m + 1) - n := by
        have h1 : i0.val + (m + 1) < n + n := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at heq_val
      omega
  have h_iter : ∀ m : Nat, m < n - 1 → (s m ∈ S ↔ s 0 ∈ S) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm_prev : m < n - 1 := by omega
      have ih_res := ih hm_prev
      have h1 : s m ≠ i0 := hs_ne_i0 m (by omega)
      have h2 : finNext n (s m) ≠ i0 := by rw [hs_succ]; exact hs_ne_i0 (m + 1) (by omega)
      have hstep := h_no_trans (s m) h1 h2
      rw [hs_succ] at hstep
      rw [← hstep, ih_res]
  have h_surj : ∀ j : Fin n, j ≠ i0 → ∃ m < n - 1, s m = j := by
    intro j hj
    have hi_lt := i0.isLt
    have hj_lt := j.isLt
    have hne : j.val ≠ i0.val := fun h => hj (Fin.ext h)
    by_cases hle : i0.val < j.val
    · let m := j.val - i0.val - 1
      use m
      refine ⟨by omega, ?_⟩
      ext
      have : (s m).val = j.val := by
        rw [hs_val m]
        have : m + 1 = j.val - i0.val := by omega
        rw [this]
        have : i0.val + (j.val - i0.val) = j.val := by omega
        rw [this, Nat.mod_eq_of_lt hj_lt]
      exact this
    · have hgt : j.val < i0.val := by omega
      let m := j.val + n - i0.val - 1
      use m
      refine ⟨by omega, ?_⟩
      ext
      have : (s m).val = j.val := by
        rw [hs_val m]
        have : m + 1 = j.val + n - i0.val := by omega
        rw [this]
        have : i0.val + (j.val + n - i0.val) = j.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
      exact this
  by_cases hs0 : s 0 ∈ S
  · left
    intro j hj
    obtain ⟨m, hm, rfl⟩ := h_surj j hj
    exact (h_iter m hm).mpr hs0
  · right
    intro j hj
    obtain ⟨m, hm, rfl⟩ := h_surj j hj
    exact fun hjS => hs0 ((h_iter m hm).mp hjS)

/-- If exactly one pole fiber is split, the local two- and three-cut fields
of `CutAdmissibleFourPole` force one induced shore to be acyclic. -/
theorem fourPoleOneSplit_not_cyclicCut
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hadmissible : ∀ i, CutAdmissibleFourPole (Q (W i)))
    (X : Finset (FourPoleWordVertex Q W))
    (hsmall : (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X).card < 4)
    (honesplit : (fourPoleSplitPositions Q W X).card = 1) :
    ¬ SimpleGraph.IsCyclicCut (fourPoleCircularGraph Q W) X := by
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp honesplit
  have hsplit_i0 : i0 ∈ fourPoleSplitPositions Q W X := by rw [hi0]; exact Finset.mem_singleton_self i0
  have h_fiber_all_or_none (j : Fin n) (hj : j ≠ i0) :
      (∀ v : (Q (W j)).Vertex, (⟨j, v⟩ : FourPoleWordVertex Q W) ∈ X) ∨
      (∀ v : (Q (W j)).Vertex, (⟨j, v⟩ : FourPoleWordVertex Q W) ∉ X) := by
    have h_not_split : j ∉ fourPoleSplitPositions Q W X := by
      rw [hi0, Finset.mem_singleton]; exact hj
    rw [mem_fourPoleSplitPositions_iff] at h_not_split
    push Not at h_not_split
    by_cases h_empty : (fourPoleLocalShore Q W X j).Nonempty
    · have h_all := h_not_split h_empty
      have h_univ : fourPoleLocalShore Q W X j = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro v
        by_contra hv
        have : (Finset.univ \ fourPoleLocalShore Q W X j).Nonempty := by
          refine ⟨v, ?_⟩
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ v, hv⟩
        rw [h_all] at this
        exact Finset.not_nonempty_empty this
      left
      intro v
      have : v ∈ fourPoleLocalShore Q W X j := by rw [h_univ]; exact Finset.mem_univ v
      exact (mem_fourPoleLocalShore_iff Q W X j v).mp this
    · right
      intro v
      by_contra hv
      have : (fourPoleLocalShore Q W X j).Nonempty := ⟨v, (mem_fourPoleLocalShore_iff Q W X j v).mpr hv⟩
      exact h_empty this
  let S : Finset (Fin n) := Finset.univ.filter (fun j => ∀ v : (Q (W j)).Vertex, (⟨j, v⟩ : FourPoleWordVertex Q W) ∈ X)
  have h_no_trans (k : Fin n) (hk : k ≠ i0) (hnext : finNext n k ≠ i0) :
      (k ∈ S ↔ finNext n k ∈ S) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · intro hkS
      rcases h_fiber_all_or_none (finNext n k) hnext with h1 | h2
      · exact h1

      · exfalso
        have hjunc_sub : fourPoleJunction Q W k ⊆ SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X := by
          intro e he
          have he_edge := fourPoleJunction_subset_edgeFinset Q W hn2 k he
          simp only [fourPoleJunction, Finset.mem_image] at he
          obtain ⟨lane, _, rfl⟩ := he
          simp only [SimpleGraph.edgeBoundary, Finset.mem_filter]
          refine ⟨he_edge, ⟨k, (Q (W k)).right lane⟩, hkS _,
                  ⟨finNext n k, (Q (W (finNext n k))).left lane⟩, h2 _, rfl⟩
        have hjunc_card : (fourPoleJunction Q W k).card = 2 :=
          fourPoleJunction_card Q W hn2 (fun i => (hadmissible i).1) k
        have h2i0 := card_boundary_localShore_ge_two Q W X i0 hsplit_i0 (hadmissible i0).2.2.1 (hadmissible i0).2.2.2.2.1
        have hint_sub := fourPoleInternalBoundary_subset Q W X i0
        have hint_card : ((SimpleGraph.edgeBoundary (Q (W i0)).graph (fourPoleLocalShore Q W X i0)).image
                           (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e)).card =
                         (SimpleGraph.edgeBoundary (Q (W i0)).graph (fourPoleLocalShore Q W X i0)).card := by
          apply Finset.card_image_of_injective
          exact sym2_map_injective_of_injective (fourPoleVertexEmbedding Q W i0).injective
        have hdisj : Disjoint (fourPoleJunction Q W k)
                              ((SimpleGraph.edgeBoundary (Q (W i0)).graph (fourPoleLocalShore Q W X i0)).image
                                (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e)) := by
          apply Disjoint.symm
          apply Disjoint.mono (hint_sub.trans Finset.inter_subset_right) (subset_refl _)
          exact fourPoleInternal_junction_disjoint Q W hn2 i0 k
        have hunion_sub : (fourPoleJunction Q W k) ∪
                          ((SimpleGraph.edgeBoundary (Q (W i0)).graph (fourPoleLocalShore Q W X i0)).image
                            (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e)) ⊆
                          SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X := by
          apply Finset.union_subset hjunc_sub (hint_sub.trans Finset.inter_subset_left)
        have hcard_le := Finset.card_le_card hunion_sub
        rw [Finset.card_union_of_disjoint hdisj, hjunc_card, hint_card] at hcard_le
        omega
    · intro hnextS
      rcases h_fiber_all_or_none k hk with h1 | h2
      · exact h1
      · exfalso
        have hjunc_sub : fourPoleJunction Q W k ⊆ SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X := by
          intro e he
          have he_edge := fourPoleJunction_subset_edgeFinset Q W hn2 k he
          simp only [fourPoleJunction, Finset.mem_image] at he
          obtain ⟨lane, _, rfl⟩ := he
          simp only [SimpleGraph.edgeBoundary, Finset.mem_filter]
          refine ⟨he_edge, ⟨finNext n k, (Q (W (finNext n k))).left lane⟩, hnextS _,
                  ⟨k, (Q (W k)).right lane⟩, h2 _, Sym2.eq_swap⟩
        have hjunc_card : (fourPoleJunction Q W k).card = 2 :=
          fourPoleJunction_card Q W hn2 (fun i => (hadmissible i).1) k
        have h2i0 := card_boundary_localShore_ge_two Q W X i0 hsplit_i0 (hadmissible i0).2.2.1 (hadmissible i0).2.2.2.2.1
        have hint_sub := fourPoleInternalBoundary_subset Q W X i0
        have hint_card : ((SimpleGraph.edgeBoundary (Q (W i0)).graph (fourPoleLocalShore Q W X i0)).image
                           (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e)).card =
                         (SimpleGraph.edgeBoundary (Q (W i0)).graph (fourPoleLocalShore Q W X i0)).card := by
          apply Finset.card_image_of_injective
          exact sym2_map_injective_of_injective (fourPoleVertexEmbedding Q W i0).injective
        have hdisj : Disjoint (fourPoleJunction Q W k)
                              ((SimpleGraph.edgeBoundary (Q (W i0)).graph (fourPoleLocalShore Q W X i0)).image
                                (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e)) := by
          apply Disjoint.symm
          apply Disjoint.mono (hint_sub.trans Finset.inter_subset_right) (subset_refl _)
          exact fourPoleInternal_junction_disjoint Q W hn2 i0 k
        have hunion_sub : (fourPoleJunction Q W k) ∪
                          ((SimpleGraph.edgeBoundary (Q (W i0)).graph (fourPoleLocalShore Q W X i0)).image
                            (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e)) ⊆
                          SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X := by
          apply Finset.union_subset hjunc_sub (hint_sub.trans Finset.inter_subset_left)
        have hcard_le := Finset.card_le_card hunion_sub
        rw [Finset.card_union_of_disjoint hdisj, hjunc_card, hint_card] at hcard_le
        omega
  rcases fourPole_all_unsplit_same hn2 i0 S h_no_trans with h_all_full | h_all_empty
  · intro hcut
    have hsmall_compl : (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) (Finset.univ \ X)).card < 4 := by
      rw [boundary_compl]; exact hsmall
    have hsplit_compl : i0 ∈ fourPoleSplitPositions Q W (Finset.univ \ X) := by
      rw [fourPoleSplitPositions_compl]; exact hsplit_i0
    have h_all_empty_compl : ∀ j, j ≠ i0 → ∀ v, (⟨j, v⟩ : FourPoleWordVertex Q W) ∉ (Finset.univ \ X) := by
      intro j hj v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      have hjS := h_all_full j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hjS
      exact hjS v
    have hnot := fourPoleOneSplit_single_fiber_not_cyclicShore Q W hn2 hadmissible (Finset.univ \ X) i0
      h_all_empty_compl hsplit_compl hsmall_compl
    exact hnot hcut.2.2.2
  · intro hcut
    have h_all_empty_X : ∀ j, j ≠ i0 → ∀ v, (⟨j, v⟩ : FourPoleWordVertex Q W) ∉ X := by
      intro j hj v
      have hj_not_S := h_all_empty j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj_not_S
      rcases h_fiber_all_or_none j hj with h1 | h2
      · exact False.elim (hj_not_S h1)
      · exact h2 v
    have hnot := fourPoleOneSplit_single_fiber_not_cyclicShore Q W hn2 hadmissible X i0
      h_all_empty_X hsplit_i0 hsmall
    exact hnot hcut.2.2.1

theorem fourPole_distanceControlledClosure_cyclicallyAtLeastFour
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hadmissible : ∀ i, CutAdmissibleFourPole (Q (W i)))
    (_htwo : FourPoleTwoJunctionCycleCondition Q W) :
    SimpleGraph.CyclicallyAtLeast (fourPoleCircularGraph Q W) 4 := by
  intro X hcut
  by_contra hnot
  have hsmall : (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) X).card < 4 := by omega
  have hle := fourPoleSmallBoundary_splitPositions_card_le_one
    Q W hn2 hadmissible X hsmall
  by_cases hzero : (fourPoleSplitPositions Q W X).card = 0
  · exact fourPoleNoSplit_not_cyclicCut Q W hn2 hadmissible X hsmall hzero hcut
  · have hone : (fourPoleSplitPositions Q W X).card = 1 := by omega
    exact fourPoleOneSplit_not_cyclicCut Q W hn2 hadmissible X hsmall hone hcut

/-- The genuinely global part of `lem:distance-closure`.  Cubicity is not an
obligation here: it follows mechanically from the local admissibility fields
through `fourPoleCircularGraph_cubic`. -/
theorem fourPole_distanceControlledClosure_girth_connectivity
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hadmissible : ∀ i, CutAdmissibleFourPole (Q (W i)))
    (htwo : FourPoleTwoJunctionCycleCondition Q W) :
    5 <= (fourPoleCircularGraph Q W).girth ∧
      SimpleGraph.CyclicallyAtLeast (fourPoleCircularGraph Q W) 4 :=
  ⟨fourPole_distanceControlledClosure_girth_lower Q W hn2 hadmissible htwo,
    fourPole_distanceControlledClosure_cyclicallyAtLeastFour
      Q W hn2 hadmissible htwo⟩

/-- `lem:distance-closure`: the circular composition is cubic, has girth at
least five, and is cyclically four-connected. -/
theorem fourPole_distanceControlledClosure
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hadmissible : ∀ i, CutAdmissibleFourPole (Q (W i)))
    (htwo : FourPoleTwoJunctionCycleCondition Q W) :
    IsCubic (fourPoleCircularGraph Q W) ∧
      5 <= (fourPoleCircularGraph Q W).girth ∧
      SimpleGraph.CyclicallyAtLeast (fourPoleCircularGraph Q W) 4 := by
  have hglobal :=
    fourPole_distanceControlledClosure_girth_connectivity Q W hn2 hadmissible htwo
  exact ⟨fourPoleCircularGraph_cubic Q W hn2
      (fun i => (hadmissible i).1) (fun i => (hadmissible i).2.1),
    hglobal.1, hglobal.2⟩

end SnarkBounds
