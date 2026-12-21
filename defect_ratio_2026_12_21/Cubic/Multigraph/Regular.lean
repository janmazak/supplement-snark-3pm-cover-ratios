module
public import Cubic.Multigraph.State
@[expose] public section

/-! Degree-parametric regularity of multipoles. A multipole is `d`-regular when its edge set is
finite and every internal vertex has degree `d`; cubic multipoles are the case `d = 3`. This file
imports `Cubic.Multigraph.State`, so importers of regularity also see
`Graph.Multipole.selectedDegree` and the selected degree states (`IsDegreeState`,
`IsMatchingState`, ...). -/

namespace Graph.Multipole

variable {α β : Type*} (M : Multipole α β)

/-- The multipole has finite edge set and degree `d` at every internal vertex.
Loops contribute two to `degree`, as in the underlying graph API. -/
def IsRegularOfDegree (d : ℕ) : Prop :=
  E(M.graph).Finite ∧ ∀ x ∈ M.internal, M.graph.degree x = d

/-- A cubic multipole: the degree-three instance of `IsRegularOfDegree`. -/
abbrev IsCubic : Prop := M.IsRegularOfDegree 3

end Graph.Multipole
