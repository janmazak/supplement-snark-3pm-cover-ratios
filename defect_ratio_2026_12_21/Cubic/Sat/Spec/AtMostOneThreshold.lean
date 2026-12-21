module

public import Cubic.Sat.Spec.AtMostOne

@[expose] public section

/-!
# Threshold-selected at-most-one constraints

The threshold selects pairwise clauses for short lists and the sequential counter for longer
lists. Counter blocks for a list of groups are placed consecutively, in the order of the groups.
-/

namespace Cubic.Sat.Spec

/-- The default threshold for choosing pairwise clauses or a sequential counter. -/
def atMostOnePairwiseThreshold : Nat := 8

/-- Pairwise clauses for a short list, and sequential-counter clauses otherwise. -/
def thresholdAtMostOneClauses (thr : Nat) (xs : List Nat) (base : Nat) :
    List (Std.Sat.CNF.Clause Nat) :=
  if xs.length ≤ thr then atMostOnePairwiseClauses xs else atMostOneSinzClauses xs base

/-- Number of counter variables used by `thresholdAtMostOneClauses`. -/
def thresholdAtMostOneAuxiliaryVariableCount (thr : Nat) (xs : List Nat) : Nat :=
  if xs.length ≤ thr then 0 else xs.length - 1

/-- The at-least-one clause followed by the threshold-selected at-most-one clauses. -/
def thresholdExactlyOneClauses (thr : Nat) (xs : List Nat) (base : Nat) :
    List (Std.Sat.CNF.Clause Nat) :=
  atLeastOneClause xs :: thresholdAtMostOneClauses thr xs base

theorem atMostOneSinzGroupClauses_snoc (s : Nat) (x : List Nat) (hx : x.length - 1 = s) :
    ∀ (L : List (List Nat)) (base : Nat), (∀ y ∈ L, y.length - 1 = s) →
      atMostOneSinzGroupClauses base (L ++ [x]) =
        atMostOneSinzGroupClauses base L ++ atMostOneSinzClauses x (base + L.length * s)
  | [], base, _ => by
    simp [atMostOneSinzGroupClauses]
  | y :: L, base, h => by
    have hy : y.length - 1 = s := h y (List.mem_cons_self ..)
    have ih := atMostOneSinzGroupClauses_snoc s x hx L (base + (y.length - 1))
      (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have e : base + (y.length - 1) + L.length * s = base + (L.length + 1) * s := by
      rw [hy, Nat.add_mul, Nat.one_mul]
      generalize L.length * s = t
      omega
    simp only [List.cons_append, atMostOneSinzGroupClauses, List.length_cons]
    rw [ih, e, hy]
    simp [List.append_assoc]

/-- Layout of a range of equal-sized counter groups, with group `i` starting at `base + i * s`. -/
theorem atMostOneSinzGroupClauses_eq_flatMapRange (s : Nat) (f : Nat → List Nat) (hf : ∀ i, (f i).length - 1 = s)
    (base : Nat) : ∀ n : Nat,
      atMostOneSinzGroupClauses base ((List.range n).map f) =
        (List.range n).flatMap fun i : Nat => atMostOneSinzClauses (f i) (base + i * s)
  | 0 => by simp [atMostOneSinzGroupClauses]
  | n + 1 => by
    have hL : ∀ y ∈ (List.range n).map f, y.length - 1 = s := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact hf i
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
      atMostOneSinzGroupClauses_snoc s (f n) (hf n) _ base hL, atMostOneSinzGroupClauses_eq_flatMapRange s f hf base n]
    simp

/-- The clauses of group `v` occur in the layout of all groups indexed below `n`. -/
theorem atMostOneSinzGroupClauses_mem_of_groupIndex (s : Nat) (f : Nat → List Nat)
    (hf : ∀ i, (f i).length - 1 = s) (base n v : Nat) (hv : v < n)
    {c : Std.Sat.CNF.Clause Nat}
    (hc : c ∈ atMostOneSinzClauses (f v) (base + v * s)) :
    c ∈ atMostOneSinzGroupClauses base ((List.range n).map f) := by
  rw [atMostOneSinzGroupClauses_eq_flatMapRange s f hf base n]
  exact List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, hc⟩

end Cubic.Sat.Spec
