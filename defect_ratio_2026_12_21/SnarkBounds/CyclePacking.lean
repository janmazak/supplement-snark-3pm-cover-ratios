module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching
public import SnarkBounds.EdmondsAxiom
public import SnarkBounds.Arithmetic
public import SnarkBounds.KKNPair
public import SnarkBounds.NoCyclicFive
public import Cubic.Matching.External.Edmonds

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The symmetric difference of two matchings. -/
def matchingSymmDiff (G : SimpleGraph V) [DecidableRel G.Adj] (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) : Finset (Sym2 V) :=
  (M1.val \ M2.val) ∪ (M2.val \ M1.val)

/-- The set of vertices incident to at least one edge in the symmetric difference. -/
def symmDiffSupport (G : SimpleGraph V) [DecidableRel G.Adj] (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ matchingSymmDiff G M1 M2, v ∈ e)

/-- The set of vertices incident to a common matching edge. -/
def commonEdgeSupport (G : SimpleGraph V) [DecidableRel G.Adj] (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ M1.val ∩ M2.val, v ∈ e)

lemma commonEdgeSupport_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    (commonEdgeSupport G M1 M2).card = 2 * (M1.val ∩ M2.val).card := by
  classical
  let Q := M1.val ∩ M2.val
  have h_sum : (commonEdgeSupport G M1 M2).card = ∑ v ∈ commonEdgeSupport G M1 M2, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one]
  have h_sum_filter : (∑ v ∈ commonEdgeSupport G M1 M2, (1 : ℕ)) =
      ∑ v ∈ Finset.univ, (if ∃ e ∈ Q, v ∈ e then 1 else 0) := by
    dsimp [commonEdgeSupport, Q]
    rw [← Finset.sum_filter]
  have h_unique : ∀ v ∈ Finset.univ, (if ∃ e ∈ Q, v ∈ e then (1 : ℕ) else 0) =
      (Q.filter (fun e => v ∈ e)).card := by
    intro v _
    by_cases h : ∃ e ∈ Q, v ∈ e
    · obtain ⟨e, heQ, hve⟩ := h
      have h1 : Q.filter (fun e => v ∈ e) = {e} := by
        ext e'
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨he'Q, hve'⟩
          have he'M1 : e' ∈ M1.val := (mem_inter.mp he'Q).1
          have heM1 : e ∈ M1.val := (mem_inter.mp heQ).1
          have h_filt1 : e' ∈ M1.val.filter (fun x => v ∈ x) := mem_filter.mpr ⟨he'M1, hve'⟩
          have h_filt2 : e ∈ M1.val.filter (fun x => v ∈ x) := mem_filter.mpr ⟨heM1, hve⟩
          obtain ⟨e0, he0⟩ : ∃ e0, M1.val.filter (fun x => v ∈ x) = {e0} := by
            have := M1.property.2 v; rw [card_eq_one] at this; exact this
          rw [he0, mem_singleton] at h_filt1 h_filt2
          rw [h_filt1, h_filt2]
        · rintro rfl; exact ⟨heQ, hve⟩
      rw [ite_eq_left ⟨e, heQ, hve⟩, h1, card_singleton]
    · have h0 : Q.filter (fun e => v ∈ e) = ∅ := by
        ext e; simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨heQ, hve⟩; exact h ⟨e, heQ, hve⟩
      rw [ite_eq_right h, h0, card_empty]
  rw [h_sum, h_sum_filter]
  have h_rew : (∑ v ∈ Finset.univ, (if ∃ e ∈ Q, v ∈ e then (1 : ℕ) else 0)) =
      ∑ v ∈ Finset.univ, (Q.filter (fun e => v ∈ e)).card :=
    Finset.sum_congr rfl h_unique
  rw [h_rew]
  have h_card_sum : (∑ v ∈ Finset.univ, (Q.filter (fun e => v ∈ e)).card) =
      ∑ v ∈ Finset.univ, ∑ e ∈ Q, (if v ∈ e then 1 else 0) := by
    apply Finset.sum_congr rfl; intro v _
    exact filter_card_eq_sum_ite Q (fun e => v ∈ e)
  rw [h_card_sum, Finset.sum_comm]
  have h_edge_verts : ∀ e ∈ Q, (∑ v ∈ Finset.univ, (if v ∈ e then 1 else 0)) = 2 := by
    intro e he
    have heG : e ∈ G.edgeFinset := M1.property.1 (mem_inter.mp he).1
    rw [SimpleGraph.mem_edgeFinset] at heG
    induction e using Sym2.ind with
    | h x y =>
      have hxy : x ≠ y := by intro h_eq; subst h_eq; exact heG.ne rfl
      have h_filt : (Finset.univ.filter (fun v => v ∈ s(x, y))) = ({x, y} : Finset V) := by
        ext v; simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff, mem_insert, mem_singleton]
      have h_sum_boole : (∑ v ∈ Finset.univ, (if v ∈ s(x, y) then 1 else 0)) = ({x, y} : Finset V).card := by
        rw [← filter_card_eq_sum_ite Finset.univ (fun v => v ∈ s(x, y)), h_filt]
      rw [h_sum_boole, card_pair hxy]
  rw [Finset.sum_congr rfl h_edge_verts, Finset.sum_const, smul_eq_mul, mul_comm]

lemma symmDiffSupport_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    symmDiffSupport G M1 M2 = Finset.univ \ commonEdgeSupport G M1 M2 := by
  classical
  ext v
  simp only [symmDiffSupport, commonEdgeSupport, mem_filter, mem_univ, true_and, mem_sdiff]
  obtain ⟨e1, he1⟩ : ∃ e1, (M1.val.filter (fun e => v ∈ e)) = {e1} := by
    have := M1.property.2 v; rw [card_eq_one] at this; exact this
  obtain ⟨e2, he2⟩ : ∃ e2, (M2.val.filter (fun e => v ∈ e)) = {e2} := by
    have := M2.property.2 v; rw [card_eq_one] at this; exact this
  have he1_in : e1 ∈ M1.val ∧ v ∈ e1 := by
    have : e1 ∈ {e1} := mem_singleton_self e1; rw [← he1] at this; exact mem_filter.mp this
  have he2_in : e2 ∈ M2.val ∧ v ∈ e2 := by
    have : e2 ∈ {e2} := mem_singleton_self e2; rw [← he2] at this; exact mem_filter.mp this
  by_cases he12 : e1 = e2
  · -- Coinciding: in commonEdgeSupport, not in symmDiffSupport
    constructor
    · rintro ⟨e, he_sd, hve⟩ ⟨e_com, he_com, hve_com⟩
      dsimp [matchingSymmDiff] at he_sd
      rcases mem_union.mp he_sd with he_sd1 | he_sd2
      · have heM1 : e ∈ M1.val := (mem_sdiff.mp he_sd1).1
        have : e ∈ M1.val.filter (fun x => v ∈ x) := mem_filter.mpr ⟨heM1, hve⟩
        rw [he1, mem_singleton] at this
        have heM2 : e ∉ M2.val := (mem_sdiff.mp he_sd1).2
        subst this
        rw [he12] at heM2
        exact heM2 he2_in.1
      · have heM2 : e ∈ M2.val := (mem_sdiff.mp he_sd2).1
        have : e ∈ M2.val.filter (fun x => v ∈ x) := mem_filter.mpr ⟨heM2, hve⟩
        rw [he2, mem_singleton] at this
        have heM1 : e ∉ M1.val := (mem_sdiff.mp he_sd2).2
        subst this
        rw [← he12] at heM1
        exact heM1 he1_in.1
    · intro h_not
      have h_com : ∃ e ∈ M1.val ∩ M2.val, v ∈ e := by
        refine ⟨e1, mem_inter.mpr ⟨he1_in.1, ?_⟩, he1_in.2⟩
        rw [he12]; exact he2_in.1
      exact False.elim (h_not h_com)
  · -- Differing: in symmDiffSupport, not in commonEdgeSupport
    constructor
    · intro _ h_com
      obtain ⟨e, heQ, hve⟩ := h_com
      have heM1 : e ∈ M1.val := (mem_inter.mp heQ).1
      have heM2 : e ∈ M2.val := (mem_inter.mp heQ).2
      have h_f1 : e ∈ M1.val.filter (fun x => v ∈ x) := mem_filter.mpr ⟨heM1, hve⟩
      have h_f2 : e ∈ M2.val.filter (fun x => v ∈ x) := mem_filter.mpr ⟨heM2, hve⟩
      rw [he1, mem_singleton] at h_f1
      rw [he2, mem_singleton] at h_f2
      subst h_f1
      subst h_f2
      exact he12 rfl
    · intro _
      have he1_not2 : e1 ∉ M2.val := by
        intro h
        have : e1 ∈ M2.val.filter (fun x => v ∈ x) := mem_filter.mpr ⟨h, he1_in.2⟩
        rw [he2, mem_singleton] at this
        exact he12 this
      refine ⟨e1, ?_, he1_in.2⟩
      dsimp [matchingSymmDiff]
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨he1_in.1, he1_not2⟩))

lemma symmDiffSupport_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    (symmDiffSupport G M1 M2).card = Fintype.card V - 2 * (M1.val ∩ M2.val).card := by
  have h_compl := symmDiffSupport_compl G M1 M2
  rw [h_compl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    commonEdgeSupport_card G M1 M2]

/-- Target F headline theorem: Near-spanning even cycle packing covering at least 6/7 of vertices. -/
theorem near_spanning_cycle_packing (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (hFive : FiveBoundaryMatchingBound G) :
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
      7 * (symmDiffSupport G M1 M2).card ≥ 6 * Fintype.card V := by
  classical
  obtain ⟨M1, M2, h_KKN, _, _, _⟩ := noCyclicFive_pair G hC hOdd hFive
  refine ⟨M1, M2, ?_⟩
  have h_edge : 2 * G.edgeFinset.card = 3 * Fintype.card V := cubic_edge_count G hC
  have h_union : matchingUnionCard G M1 M2 + matchingInterCard G M1 M2 = Fintype.card V :=
    union_inter_card G M1 M2
  have h_S : (symmDiffSupport G M1 M2).card = Fintype.card V - 2 * matchingInterCard G M1 M2 := by
    rw [symmDiffSupport_card G M1 M2]
    rfl
  exact even_cycle_packing_arithmetic (Fintype.card V) G.edgeFinset.card (matchingUnionCard G M1 M2)
    (matchingInterCard G M1 M2) (symmDiffSupport G M1 M2).card h_edge h_union h_KKN h_S

end SnarkBounds
