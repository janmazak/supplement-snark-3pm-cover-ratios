module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Tauto
public import SnarkBounds.Basic
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- Number of edges in M that cross the boundary of X. -/
def crossingCard (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) (X : Finset V) : ℕ :=
  (M ∩ SimpleGraph.edgeBoundary G X).card


/-- Modular structural interface: every odd vertex set has boundary size at least 3. -/
def OddBoundaryGeThree (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ X : Finset V, Odd X.card → 3 ≤ (SimpleGraph.edgeBoundary G X).card

/-- Every nontrivial shore has edge boundary of size at least `k`. -/
def EdgeBoundaryAtLeast (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) : Prop :=
  ∀ X : Finset V, X.Nonempty -> (Finset.univ \ X).Nonempty ->
    k ≤ (SimpleGraph.edgeBoundary G X).card

/-- Deleting a finite edge set removes exactly those edges from every vertex
shore boundary. This is the set-level transfer used when a multipole cut is
translated back to its cubic completion. -/
lemma boundary_deleteEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) [DecidableRel (G.deleteEdges F).Adj]
    (X : Finset V) :
    SimpleGraph.edgeBoundary (G.deleteEdges F) X = SimpleGraph.edgeBoundary G X \ F := by
  classical
  unfold SimpleGraph.edgeBoundary
  rw [SimpleGraph.edgeFinset_deleteEdges]
  ext e
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto

/-- Restoring a finite set of deleted edges enlarges a shore boundary by at
most the number of restored edges. -/
lemma boundary_card_le_deleteEdges_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) [DecidableRel (G.deleteEdges F).Adj]
    (X : Finset V) :
    (SimpleGraph.edgeBoundary G X).card ≤ (SimpleGraph.edgeBoundary (G.deleteEdges F) X).card + F.card := by
  rw [boundary_deleteEdges G F X]
  exact Finset.card_le_card_sdiff_add_card

lemma boundary_compl (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    SimpleGraph.edgeBoundary G (Finset.univ \ X) = SimpleGraph.edgeBoundary G X := by
  classical
  ext e
  simp only [SimpleGraph.edgeBoundary, mem_filter, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨he, u, hu_not, w, hw_not_not, rfl⟩
    have hw : w ∈ X := by
      by_contra h
      exact hw_not_not (by simpa using h)
    exact ⟨he, w, hw, u, hu_not, by rw [Sym2.eq_swap]⟩
  · rintro ⟨he, u, hu, w, hw, rfl⟩
    have hu_not_not : ¬(u ∉ X) := fun h => h hu
    exact ⟨he, w, hw, u, hu_not_not, by rw [Sym2.eq_swap]⟩

lemma odd_card_compl (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (X : Finset V) :
    Odd (Finset.univ \ X).card ↔ Odd X.card := by
  have h_tot := even_card_of_cubic G hC
  have h_sub : (Finset.univ \ X).card = Fintype.card V - X.card := by
    rw [card_sdiff, inter_univ, card_univ]
  have h_le : X.card ≤ Fintype.card V := by
    rw [← card_univ]
    exact card_le_card (subset_univ X)
  rcases h_tot with ⟨k, hk⟩
  constructor
  · rintro ⟨a, ha⟩
    have : X.card = 2 * k - (Finset.univ \ X).card := by omega
    use k - 1 - a
    omega
  · rintro ⟨a, ha⟩
    have : (Finset.univ \ X).card = 2 * k - X.card := by omega
    use k - 1 - a
    omega

lemma edge_endpoints_in_set (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (he : e ∈ G.edgeFinset) (X : Finset V) :
    (∑ v ∈ X, (if v ∈ e then 1 else 0)) =
      (if e ∈ SimpleGraph.internalEdges G X then 2 else if e ∈ SimpleGraph.edgeBoundary G X then 1 else 0) := by
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | h x y =>
    have hxy : x ≠ y := by
      intro h_eq
      subst h_eq
      exact he.ne rfl
    have h_filt : (X.filter (fun v => v ∈ s(x, y))) = ({x, y} : Finset V) ∩ X := by
      ext v
      simp only [mem_filter, mem_inter, mem_insert, mem_singleton, Sym2.mem_iff]
      tauto
    have h_sum_boole : (∑ v ∈ X, (if v ∈ s(x, y) then 1 else 0)) = (({x, y} : Finset V) ∩ X).card := by
      rw [← filter_card_eq_sum_ite X (fun v => v ∈ s(x, y)), h_filt]
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    · -- both in X: internal
      have h_int : s(x, y) ∈ SimpleGraph.internalEdges G X := by
        simp only [SimpleGraph.internalEdges, mem_filter, SimpleGraph.mem_edgeFinset, he, true_and]
        intro u hu
        simp only [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl <;> assumption
      have h_card : (({x, y} : Finset V) ∩ X) = {x, y} := by
        ext v
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hx⟩
          · exact ⟨Or.inr rfl, hy⟩
      rw [ite_eq_left h_int, h_sum_boole, h_card, card_pair hxy]
    · -- x in X, y not in X: boundary
      have h_not_int : s(x, y) ∉ SimpleGraph.internalEdges G X := by
        intro h
        simp only [SimpleGraph.internalEdges, mem_filter] at h
        have := h.2 y (by simp)
        exact hy this
      have h_bnd : s(x, y) ∈ SimpleGraph.edgeBoundary G X := by
        simp only [SimpleGraph.edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset, he, true_and]
        exact ⟨x, hx, y, hy, rfl⟩
      have h_card : (({x, y} : Finset V) ∩ X) = {x} := by
        ext v
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hvX⟩
          · exact rfl
          · contradiction
        · rintro rfl
          exact ⟨Or.inl rfl, hx⟩
      rw [ite_eq_right h_not_int, ite_eq_left h_bnd, h_sum_boole, h_card, card_singleton]
    · -- x not in X, y in X: boundary
      have h_not_int : s(x, y) ∉ SimpleGraph.internalEdges G X := by
        intro h
        simp only [SimpleGraph.internalEdges, mem_filter] at h
        have := h.2 x (by simp)
        exact hx this
      have h_bnd : s(x, y) ∈ SimpleGraph.edgeBoundary G X := by
        simp only [SimpleGraph.edgeBoundary, mem_filter, SimpleGraph.mem_edgeFinset, he, true_and]
        exact ⟨y, hy, x, hx, by rw [Sym2.eq_swap]⟩
      have h_card : (({x, y} : Finset V) ∩ X) = {y} := by
        ext v
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hvX⟩
          · contradiction
          · exact rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hy⟩
      rw [ite_eq_right h_not_int, ite_eq_left h_bnd, h_sum_boole, h_card, card_singleton]
    · -- neither in X
      have h_not_int : s(x, y) ∉ SimpleGraph.internalEdges G X := by
        intro h
        simp only [SimpleGraph.internalEdges, mem_filter] at h
        have := h.2 x (by simp)
        exact hx this
      have h_not_bnd : s(x, y) ∉ SimpleGraph.edgeBoundary G X := by
        intro h
        simp only [SimpleGraph.edgeBoundary, mem_filter] at h
        rcases h.2 with ⟨u, hu, w, hw, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx hu
        · exact hy hu
      have h_card : (({x, y} : Finset V) ∩ X) = ∅ := by
        ext v
        simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hv⟩ <;> contradiction
      rw [ite_eq_right h_not_int, ite_eq_right h_not_bnd, h_sum_boole, h_card, card_empty]

lemma disjoint_internal_boundary (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Disjoint (SimpleGraph.internalEdges G X) (SimpleGraph.edgeBoundary G X) := by
  classical
  rw [Finset.disjoint_left]
  intro e he_int he_bnd
  simp only [SimpleGraph.internalEdges, mem_filter] at he_int
  simp only [SimpleGraph.edgeBoundary, mem_filter] at he_bnd
  rcases he_bnd.2 with ⟨u, hu, w, hw, rfl⟩
  have hw_in := he_int.2 w (by simp)
  exact hw hw_in

lemma matching_crossing_parity (G : SimpleGraph V) [DecidableRel G.Adj] (M : Cubic.Matching.PerfectMatchingEdges G)
    (X : Finset V) :
    crossingCard G M.val X % 2 = X.card % 2 := by
  classical
  have h_sum : ∑ v ∈ X, (M.val.filter (fun e => v ∈ e)).card = X.card := by
    have hM := M.property.2
    have h_each : ∀ v ∈ X, (M.val.filter (fun e => v ∈ e)).card = 1 := fun v _ => hM v
    rw [Finset.sum_congr rfl h_each, Finset.sum_const, smul_eq_mul, mul_one]
  have h_rew : (∑ v ∈ X, (M.val.filter (fun e => v ∈ e)).card) =
      ∑ v ∈ X, ∑ e ∈ M.val, (if v ∈ e then 1 else 0) := by
    exact Finset.sum_congr rfl (fun v _ => filter_card_eq_sum_ite M.val (fun e => v ∈ e))
  have h_comm : (∑ v ∈ X, ∑ e ∈ M.val, (if v ∈ e then 1 else 0)) =
      ∑ e ∈ M.val, ∑ v ∈ X, (if v ∈ e then 1 else 0) := Finset.sum_comm
  have h_each_edge : ∀ e ∈ M.val, (∑ v ∈ X, (if v ∈ e then 1 else 0)) =
      (if e ∈ SimpleGraph.internalEdges G X then 2 else if e ∈ SimpleGraph.edgeBoundary G X then 1 else 0) := by
    intro e he
    exact edge_endpoints_in_set G e (M.property.1 he) X
  have h_eq : X.card = ∑ e ∈ M.val,
      (if e ∈ SimpleGraph.internalEdges G X then 2 else if e ∈ SimpleGraph.edgeBoundary G X then 1 else 0) := by
    rw [← h_sum, h_rew, h_comm]
    exact Finset.sum_congr rfl h_each_edge
  have h_split : (∑ e ∈ M.val, (if e ∈ SimpleGraph.internalEdges G X then 2 else if e ∈ SimpleGraph.edgeBoundary G X then 1 else 0)) =
      2 * (M.val ∩ SimpleGraph.internalEdges G X).card + crossingCard G M.val X := by
    dsimp [crossingCard]
    have h_disj := disjoint_internal_boundary G X
    have h_sum1 : ∑ e ∈ M.val, (if e ∈ SimpleGraph.internalEdges G X then 2 else if e ∈ SimpleGraph.edgeBoundary G X then 1 else 0) =
        (∑ e ∈ M.val ∩ SimpleGraph.internalEdges G X, 2) + (∑ e ∈ M.val ∩ SimpleGraph.edgeBoundary G X, 1) +
        (∑ e ∈ M.val \ (SimpleGraph.internalEdges G X ∪ SimpleGraph.edgeBoundary G X), 0) := by
      have h_part : M.val = (M.val ∩ SimpleGraph.internalEdges G X) ∪ (M.val ∩ SimpleGraph.edgeBoundary G X) ∪
          (M.val \ (SimpleGraph.internalEdges G X ∪ SimpleGraph.edgeBoundary G X)) := by
        ext e
        simp only [mem_union, mem_inter, mem_sdiff]
        tauto
      nth_rw 1 [h_part]
      rw [Finset.sum_union, Finset.sum_union]
      · congr 1
        · congr 1
          · apply Finset.sum_congr rfl
            intro e he
            simp only [mem_inter] at he
            rw [ite_eq_left he.2]
          · apply Finset.sum_congr rfl
            intro e he
            simp only [mem_inter] at he
            have h_not_int : e ∉ SimpleGraph.internalEdges G X := fun h =>
              (Finset.disjoint_left.mp h_disj) h he.2
            rw [ite_eq_right h_not_int, ite_eq_left he.2]
        · apply Finset.sum_congr rfl
          intro e he
          simp only [mem_sdiff, mem_union, not_or] at he
          rw [ite_eq_right he.2.1, ite_eq_right he.2.2]
      · rw [Finset.disjoint_left]
        intro e he1 he2
        have he1_int : e ∈ SimpleGraph.internalEdges G X := (mem_inter.mp he1).2
        have he2_bnd : e ∈ SimpleGraph.edgeBoundary G X := (mem_inter.mp he2).2
        exact (Finset.disjoint_left.mp h_disj) he1_int he2_bnd
      · rw [Finset.disjoint_left]
        intro e he1 he2
        have he2_not : e ∉ SimpleGraph.internalEdges G X ∪ SimpleGraph.edgeBoundary G X := (mem_sdiff.mp he2).2
        rw [mem_union, not_or] at he2_not
        rw [mem_union] at he1
        rcases he1 with he1 | he1
        · exact he2_not.1 (mem_of_mem_inter_right he1)
        · exact he2_not.2 (mem_of_mem_inter_right he1)
    rw [h_sum1, Finset.sum_const, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
      smul_eq_mul, mul_one, mul_comm]
  have h_all : X.card = 2 * (M.val ∩ SimpleGraph.internalEdges G X).card + crossingCard G M.val X := by
    rw [h_eq, h_split]
  have h_mod : X.card % 2 = crossingCard G M.val X % 2 := by
    have : (2 * (M.val ∩ SimpleGraph.internalEdges G X).card + crossingCard G M.val X) % 2 =
        crossingCard G M.val X % 2 := by
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    rw [h_all, this]
  exact h_mod.symm

lemma odd_crossingCard_of_odd (G : SimpleGraph V) [DecidableRel G.Adj] (M : Cubic.Matching.PerfectMatchingEdges G)
    (X : Finset V) (hX : Odd X.card) : Odd (crossingCard G M.val X) := by
  have h_mod := matching_crossing_parity G M X
  rcases hX with ⟨k, hk⟩
  have : X.card % 2 = 1 := by rw [hk]; omega
  have : crossingCard G M.val X % 2 = 1 := by rw [h_mod, this]
  exact Nat.odd_iff.mpr this

lemma crossingCard_pos_of_odd (G : SimpleGraph V) [DecidableRel G.Adj] (M : Cubic.Matching.PerfectMatchingEdges G)
    (X : Finset V) (hX : Odd X.card) : 1 ≤ crossingCard G M.val X := by
  have h_odd := odd_crossingCard_of_odd G M X hX
  rcases h_odd with ⟨k, hk⟩
  omega

lemma cubic_degree_sum (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (X : Finset V) :
    3 * X.card = 2 * (SimpleGraph.internalEdges G X).card + (SimpleGraph.edgeBoundary G X).card := by
  classical
  have h_sum : ∑ v ∈ X, (G.edgeFinset.filter (fun e => v ∈ e)).card = 3 * X.card := by
    have h_each : ∀ v ∈ X, (G.edgeFinset.filter (fun e => v ∈ e)).card = 3 := fun v _ => hC v
    rw [Finset.sum_congr rfl h_each, Finset.sum_const, smul_eq_mul, mul_comm]
  have h_rew : (∑ v ∈ X, (G.edgeFinset.filter (fun e => v ∈ e)).card) =
      ∑ v ∈ X, ∑ e ∈ G.edgeFinset, (if v ∈ e then 1 else 0) := by
    exact Finset.sum_congr rfl (fun v _ => filter_card_eq_sum_ite G.edgeFinset (fun e => v ∈ e))
  have h_comm : (∑ v ∈ X, ∑ e ∈ G.edgeFinset, (if v ∈ e then 1 else 0)) =
      ∑ e ∈ G.edgeFinset, ∑ v ∈ X, (if v ∈ e then 1 else 0) := Finset.sum_comm
  have h_each_edge : ∀ e ∈ G.edgeFinset, (∑ v ∈ X, (if v ∈ e then 1 else 0)) =
      (if e ∈ SimpleGraph.internalEdges G X then 2 else if e ∈ SimpleGraph.edgeBoundary G X then 1 else 0) := by
    intro e he
    exact edge_endpoints_in_set G e he X
  have h_eq : 3 * X.card = ∑ e ∈ G.edgeFinset,
      (if e ∈ SimpleGraph.internalEdges G X then 2 else if e ∈ SimpleGraph.edgeBoundary G X then 1 else 0) := by
    rw [← h_sum, h_rew, h_comm]
    exact Finset.sum_congr rfl h_each_edge
  have h_split : (∑ e ∈ G.edgeFinset, (if e ∈ SimpleGraph.internalEdges G X then 2 else if e ∈ SimpleGraph.edgeBoundary G X then 1 else 0)) =
      2 * (SimpleGraph.internalEdges G X).card + (SimpleGraph.edgeBoundary G X).card := by
    have h_disj := disjoint_internal_boundary G X
    have h_sum1 : ∑ e ∈ G.edgeFinset, (if e ∈ SimpleGraph.internalEdges G X then 2 else if e ∈ SimpleGraph.edgeBoundary G X then 1 else 0) =
        (∑ e ∈ SimpleGraph.internalEdges G X, 2) + (∑ e ∈ SimpleGraph.edgeBoundary G X, 1) +
        (∑ e ∈ G.edgeFinset \ (SimpleGraph.internalEdges G X ∪ SimpleGraph.edgeBoundary G X), 0) := by
      have h_part : G.edgeFinset = (SimpleGraph.internalEdges G X) ∪ (SimpleGraph.edgeBoundary G X) ∪
          (G.edgeFinset \ (SimpleGraph.internalEdges G X ∪ SimpleGraph.edgeBoundary G X)) := by
        ext e
        simp only [mem_union, mem_sdiff]
        constructor
        · intro he; by_cases h : e ∈ SimpleGraph.internalEdges G X; exact Or.inl (Or.inl h); by_cases h' : e ∈ SimpleGraph.edgeBoundary G X; exact Or.inl (Or.inr h'); exact Or.inr ⟨he, not_or.mpr ⟨h, h'⟩⟩
        · rintro ((he | he) | ⟨he, _⟩)
          · exact (mem_filter.mp he).1
          · exact (mem_filter.mp he).1
          · exact he
      nth_rw 1 [h_part]
      rw [Finset.sum_union, Finset.sum_union]
      · congr 1
        · congr 1
          · apply Finset.sum_congr rfl
            intro e he
            rw [ite_eq_left he]
          · apply Finset.sum_congr rfl
            intro e he
            have h_not_int : e ∉ SimpleGraph.internalEdges G X := fun h =>
              (Finset.disjoint_left.mp h_disj) h he
            rw [ite_eq_right h_not_int, ite_eq_left he]
        · apply Finset.sum_congr rfl
          intro e he
          simp only [mem_sdiff, mem_union, not_or] at he
          rw [ite_eq_right he.2.1, ite_eq_right he.2.2]
      · rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.disjoint_left.mp h_disj) he1 he2
      · rw [Finset.disjoint_left]
        intro e he1 he2
        have he2_not : e ∉ SimpleGraph.internalEdges G X ∪ SimpleGraph.edgeBoundary G X := (mem_sdiff.mp he2).2
        rw [mem_union, not_or] at he2_not
        rw [mem_union] at he1
        rcases he1 with he1 | he1
        · exact he2_not.1 he1
        · exact he2_not.2 he1
    rw [h_sum1, Finset.sum_const, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
      smul_eq_mul, mul_one, mul_comm]
  rw [h_eq, h_split]

lemma cubic_boundary_parity (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (X : Finset V) :
    (SimpleGraph.edgeBoundary G X).card % 2 = X.card % 2 := by
  have h_all := cubic_degree_sum G hC X
  have h_mod : (3 * X.card) % 2 = (SimpleGraph.edgeBoundary G X).card % 2 := by
    have : (2 * (SimpleGraph.internalEdges G X).card + (SimpleGraph.edgeBoundary G X).card) % 2 =
        (SimpleGraph.edgeBoundary G X).card % 2 := by
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    rw [h_all, this]
  have h3_mod : (3 * X.card) % 2 = X.card % 2 := by
    rw [Nat.mul_mod, show 3 % 2 = 1 from rfl, one_mul, Nat.mod_mod]
  rw [← h_mod, h3_mod]

lemma odd_boundary_of_odd (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G)
    (X : Finset V) (hX : Odd X.card) : Odd (SimpleGraph.edgeBoundary G X).card := by
  have h_mod := cubic_boundary_parity G hC X
  rcases hX with ⟨k, hk⟩
  have : X.card % 2 = 1 := by rw [hk]; omega
  have : (SimpleGraph.edgeBoundary G X).card % 2 = 1 := by rw [h_mod, this]
  exact Nat.odd_iff.mpr this

/-- The canonical finite set of odd k-boundaries fully contained in matching M. -/
def fullOddCutsContained
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Cubic.Matching.PerfectMatchingEdges G) (k : ℕ) : Finset (Finset (Sym2 V)) :=
  ((Finset.univ : Finset (Finset V)).filter
    (fun X => Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = k ∧ SimpleGraph.edgeBoundary G X ⊆ M.val)).image ((SimpleGraph.edgeBoundary G))

/-- Soundness and completeness: a cut K is in fullOddCutsContained iff it is an odd k-boundary contained in M. -/
lemma mem_fullOddCutsContained_iff
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Cubic.Matching.PerfectMatchingEdges G) (k : ℕ) (K : Finset (Sym2 V)) :
    K ∈ fullOddCutsContained G M k ↔
      ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = k ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M.val := by
  simp only [fullOddCutsContained, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨X, ⟨hX_odd, hX_k, hX_sub⟩, rfl⟩
    exact ⟨X, hX_odd, hX_k, rfl, hX_sub⟩
  · rintro ⟨X, hX_odd, hX_k, rfl, hX_sub⟩
    exact ⟨X, ⟨hX_odd, hX_k, hX_sub⟩, rfl⟩

end SnarkBounds
