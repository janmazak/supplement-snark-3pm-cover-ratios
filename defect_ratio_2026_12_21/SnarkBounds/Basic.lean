module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma sym2_exists {α : Type*} (q : Sym2 α) : ∃ u v : α, q = s(u, v) := by
  induction q using Sym2.ind with
  | h u v => exact ⟨u, v, rfl⟩


/-- A graph is cubic if every vertex has incident degree 3. -/
def IsCubic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, (SimpleGraph.incident G v).card = 3

/-- A finite set of edges is a matching of G if every vertex is incident to at most one edge. -/
def EdgeSetIsMatching (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ v : V, (M.filter (fun e => v ∈ e)).card ≤ 1



/-- Cardinality of the union of two perfect matchings. -/
def matchingUnionCard (G : SimpleGraph V) [DecidableRel G.Adj] (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) : ℕ :=
  (M1.val ∪ M2.val).card

/-- Cardinality of the intersection of two perfect matchings. -/
def matchingInterCard (G : SimpleGraph V) [DecidableRel G.Adj] (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) : ℕ :=
  (M1.val ∩ M2.val).card

/-- Cardinality of the union of three perfect matchings. -/
def covered3Card (G : SimpleGraph V) [DecidableRel G.Adj] (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G) : ℕ :=
  (M1.val ∪ M2.val ∪ M3.val).card

lemma filter_card_eq_sum_ite {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  have h := (Finset.sum_filter (s := s) (f := fun _ => 1) (p := p))
  have h_card : (s.filter p).card = ∑ a ∈ s.filter p, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one]
  rw [h_card, h]

lemma matching_card_eq (G : SimpleGraph V) [DecidableRel G.Adj] (M : Cubic.Matching.PerfectMatchingEdges G) :
    2 * M.val.card = Fintype.card V := by
  classical
  have h1 : ∑ v : V, (M.val.filter (fun e => v ∈ e)).card = Fintype.card V := by
    have hM := M.property.2
    have h_each : ∀ v : V, (M.val.filter (fun e => v ∈ e)).card = 1 := fun v => hM v
    rw [Finset.sum_congr rfl (fun v _ => h_each v), Finset.sum_const, card_univ, smul_eq_mul, mul_one]
  have h2 : ∑ v : V, (M.val.filter (fun e => v ∈ e)).card = 2 * M.val.card := by
    have h_rew : (∑ v : V, (M.val.filter (fun e => v ∈ e)).card) =
        ∑ v : V, ∑ e ∈ M.val, (if v ∈ e then 1 else 0) := by
      exact Finset.sum_congr rfl (fun v _ => filter_card_eq_sum_ite M.val (fun e => v ∈ e))
    rw [h_rew, Finset.sum_comm]
    have h_each : ∀ e ∈ M.val, (∑ v : V, (if v ∈ e then 1 else 0)) = 2 := by
      intro e he
      have he_edge := M.property.1 he
      rw [SimpleGraph.mem_edgeFinset] at he_edge
      induction e using Sym2.ind with
      | h x y =>
        have hxy : x ≠ y := by
          intro h_eq
          subst h_eq
          exact he_edge.ne rfl
        have h_set : (Finset.univ.filter (fun v : V => v ∈ s(x, y))) = {x, y} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Sym2.mem_iff]
        rw [← filter_card_eq_sum_ite Finset.univ, h_set, Finset.card_pair hxy]
    have h_sum : (∑ x ∈ M.val, ∑ v : V, (if v ∈ x then 1 else 0)) = ∑ x ∈ M.val, 2 :=
      Finset.sum_congr rfl h_each
    rw [h_sum, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

lemma even_card_of_perfectMatching (G : SimpleGraph V) [DecidableRel G.Adj] (M : Cubic.Matching.PerfectMatchingEdges G) :
    Even (Fintype.card V) := by
  use M.val.card
  rw [← matching_card_eq G M, two_mul]

lemma union_inter_card (G : SimpleGraph V) [DecidableRel G.Adj] (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    matchingUnionCard G M1 M2 + matchingInterCard G M1 M2 = Fintype.card V := by
  have h_card := Finset.card_union_add_card_inter M1.val M2.val
  have h1 := matching_card_eq G M1
  have h2 := matching_card_eq G M2
  dsimp [matchingUnionCard, matchingInterCard]
  omega

lemma cubic_edge_count (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) :
    2 * G.edgeFinset.card = 3 * Fintype.card V := by
  classical
  have h_sum : ∑ v : V, (SimpleGraph.incident G v).card = 3 * Fintype.card V := by
    have h_each : ∀ v : V, (SimpleGraph.incident G v).card = 3 := fun v => hC v
    rw [Finset.sum_congr rfl (fun v _ => h_each v), Finset.sum_const, card_univ, smul_eq_mul, mul_comm]
  have h_double : ∑ v : V, (SimpleGraph.incident G v).card = 2 * G.edgeFinset.card := by
    have h_rew : (∑ v : V, (SimpleGraph.incident G v).card) =
        ∑ v : V, ∑ e ∈ G.edgeFinset, (if v ∈ e then 1 else 0) := by
      exact Finset.sum_congr rfl (fun v _ => filter_card_eq_sum_ite G.edgeFinset (fun e => v ∈ e))
    rw [h_rew, Finset.sum_comm]
    have h_each : ∀ e ∈ G.edgeFinset, (∑ v : V, (if v ∈ e then 1 else 0)) = 2 := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | h x y =>
        have hxy : x ≠ y := by
          intro h_eq
          subst h_eq
          exact he.ne rfl
        have h_set : (Finset.univ.filter (fun v : V => v ∈ s(x, y))) = {x, y} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Sym2.mem_iff]
        rw [← filter_card_eq_sum_ite Finset.univ, h_set, Finset.card_pair hxy]
    have h_sum2 : (∑ x ∈ G.edgeFinset, ∑ v : V, (if v ∈ x then 1 else 0)) = ∑ x ∈ G.edgeFinset, 2 :=
      Finset.sum_congr rfl h_each
    rw [h_sum2, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

lemma even_card_of_cubic (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) :
    Even (Fintype.card V) := by
  have h := cubic_edge_count G hC
  have h_mod : (3 * Fintype.card V) % 2 = 0 := by
    rw [← h]
    exact Nat.mul_mod_right 2 G.edgeFinset.card
  have h_vmod : Fintype.card V % 2 = 0 := by
    omega
  exact Nat.even_iff.mpr h_vmod

/-- Each neighbour of `v` determines exactly one incident edge, so the
incident-edge finset at `v` has the cardinality of the neighbour finset. -/
lemma incident_card_eq_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (SimpleGraph.incident G v).card = (G.neighborFinset v).card := by
  classical
  refine (Finset.card_bij (fun (w : V) (_ : w ∈ G.neighborFinset v) => s(v, w)) ?_ ?_ ?_).symm
  · intro w hw
    have hadj : G.Adj v w :=
      (SimpleGraph.mem_neighborFinset (G := G) (v := v) w).mp hw
    simp only [SimpleGraph.incident, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
    exact ⟨hadj, Or.inl trivial⟩
  · intro w1 hw1 w2 hw2 heq
    have hadj1 : G.Adj v w1 :=
      (SimpleGraph.mem_neighborFinset (G := G) (v := v) w1).mp hw1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd h2.symm hadj1.ne
  · intro e he
    simp only [SimpleGraph.incident, Finset.mem_filter] at he
    obtain ⟨a, b, rfl⟩ := sym2_exists e
    obtain ⟨hedge, hmem⟩ := he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hedge
    rw [Sym2.mem_iff] at hmem
    rcases hmem with h | h
    · subst h
      exact ⟨b, (SimpleGraph.mem_neighborFinset (G := G) (v := v) b).mpr hedge, rfl⟩
    · subst h
      exact ⟨a, (SimpleGraph.mem_neighborFinset (G := G) (v := v) a).mpr hedge.symm,
        Sym2.eq_swap⟩

end SnarkBounds
