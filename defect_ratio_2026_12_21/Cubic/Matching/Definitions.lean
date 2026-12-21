module

public import Cubic.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

/-!
# Matching and factor carriers for finite cubic graphs

These are the small carrier predicates used by the extracted matching
packets.  Degree is Mathlib's finite-neighbour cardinality.  Cubicity itself
is the canonical `SimpleGraph.IsCubic` predicate from `Cubic.Basic`.
-/

namespace Cubic.Matching

variable {V : Type*} [Fintype V]

/-- The degree of `v` in `G`, as the cardinality of its neighbourhood. -/
noncomputable def degree (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

/-- A matching carried on the full vertex type, with isolated vertices
outside `S`. -/
def MatchingOn (G M : SimpleGraph V) (S : Set V) : Prop :=
  M ≤ G ∧ (∀ v ∈ S, degree M v = 1) ∧ (∀ v ∉ S, degree M v = 0)

/-- A perfect matching on the full finite vertex type. -/
def PerfectMatching (G M : SimpleGraph V) : Prop :=
  M ≤ G ∧ ∀ v, degree M v = 1

/-- A spanning 2-factor represented by a simple graph on the same vertices. -/
def TwoFactor (G F : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∀ v, degree F v = 2

/-! The native Mathlib spelling is available when the factor graph carries its
locally-finite instance.  The degree-based predicate above is retained only
as the compatibility carrier used by the extracted packets. -/

abbrev NativeTwoFactor (G F : SimpleGraph V) [F.LocallyFinite] : Prop :=
  F ≤ G ∧ F.IsRegularOfDegree 2

omit [Fintype V] in
private theorem degree_eq_mathlib_degree (F : SimpleGraph V) [F.LocallyFinite]
    (v : V) : degree F v = F.degree v := by
  unfold degree
  have h' := SimpleGraph.card_neighborSet_eq_degree F v
  rw [Set.fintypeCard_eq_ncard] at h'
  exact h'

omit [Fintype V] in
/-- The degree-based `TwoFactor` predicate agrees with the Mathlib-native `NativeTwoFactor` for locally finite `F`. -/
theorem twoFactor_iff_native (G F : SimpleGraph V) [F.LocallyFinite] :
    TwoFactor G F ↔ NativeTwoFactor G F := by
  unfold TwoFactor NativeTwoFactor
  constructor
  · rintro ⟨h, hf⟩
    exact ⟨h, by
      intro v
      rw [← degree_eq_mathlib_degree]
      exact hf v⟩
  · rintro ⟨h, hf⟩
    exact ⟨h, by
      intro v
      rw [degree_eq_mathlib_degree]
      exact hf v⟩

/-- A patch has cubic proper vertices and degree-one formal leaves. -/
structure Patch (n b : ℕ) where
  graph : SimpleGraph (Fin n ⊕ Fin b)
  proper_degree : ∀ v, degree graph (.inl v) = 3
  leaf_degree : ∀ v, degree graph (.inr v) = 1
  no_leaf_edge : ∀ u v, ¬graph.Adj (.inr u) (.inr v)

end Cubic.Matching
