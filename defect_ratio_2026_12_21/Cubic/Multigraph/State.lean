module
public import Cubic.Multigraph.Degree
@[expose] public section

/-!
# Selected-degree states on multipoles

These predicates constrain selected edge ends at internal vertices. Terminal
vertices remain unconstrained, so a dangling terminal edge may be selected or
unselected independently of its terminal end.

`IsLocalDegreeState P S` is the primitive: a finite selected set inside the edge set whose selected
degree at every internal vertex satisfies `P : ℕ → Prop`. The named states are its instances:
`IsDegreeState k` (`P = (· = k)`), `IsMatchingState` (`P = (· ≤ 1)`), `IsPerfectMatchingState` and
`IsFactorTwoState` (degrees one and two), and `IsPathCycleState` (`P d` means `d = 0 ∨ d = 2`).
Their transport laws along isomorphisms and incidence bijections are stated once for `P`
(`Multipole.Iso.isLocalDegreeState_image_iff`, `IncBijection.isLocalDegreeState_preimage_iff`).
-/

namespace Graph

namespace Multipole

variable {α β : Type*} (M : Multipole α β)

/-- Selected degree in the underlying graph of a multipole. -/
noncomputable def selectedDegree (S : Set β) (x : α) : ℕ :=
  M.graph.selectedDegree S x

/-- A finite selected edge set whose selected degree at every internal vertex satisfies `P`. -/
def IsLocalDegreeState (P : ℕ → Prop) (S : Set β) : Prop :=
  S ⊆ E(M.graph) ∧ S.Finite ∧ ∀ x ∈ M.internal, P (M.selectedDegree S x)

/-- A finite selected edge set with selected degree `k` at every internal vertex. -/
abbrev IsDegreeState (k : ℕ) (S : Set β) : Prop :=
  M.IsLocalDegreeState (· = k) S

/-- A matching state has selected degree at most one internally. -/
abbrev IsMatchingState (S : Set β) : Prop :=
  M.IsLocalDegreeState (· ≤ 1) S

/-- A perfect-matching state is a degree-one state. -/
abbrev IsPerfectMatchingState (S : Set β) : Prop := M.IsDegreeState 1 S

/-- A two-factor state is a degree-two state. -/
abbrev IsFactorTwoState (S : Set β) : Prop := M.IsDegreeState 2 S

/-- A path-cycle state has selected degree zero or two internally. -/
abbrev IsPathCycleState (S : Set β) : Prop :=
  M.IsLocalDegreeState (fun d => d = 0 ∨ d = 2) S

@[simp] theorem selectedDegree_eq_graph (S : Set β) (x : α) :
    M.selectedDegree S x = M.graph.selectedDegree S x := rfl

theorem IsPerfectMatchingState.isMatchingState {S : Set β}
    (h : M.IsPerfectMatchingState S) : M.IsMatchingState S :=
  ⟨h.1, h.2.1, fun x hx => (h.2.2 x hx).le⟩

theorem IsFactorTwoState.isPathCycleState {S : Set β}
    (h : M.IsFactorTwoState S) : M.IsPathCycleState S :=
  ⟨h.1, h.2.1, fun x hx => Or.inr (h.2.2 x hx)⟩

end Multipole

end Graph
