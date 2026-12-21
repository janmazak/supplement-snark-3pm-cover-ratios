module

public import Cubic.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Edmonds' perfect matching polytope theorem (external input)

The single external trust item of the perfect-matching-polytope development. Perfect matchings are
represented by their edge sets, and fractional perfect matchings take rational values, so the
statement is the rational decomposition of the polytope. The derived balanced and full-support
distributions are proved in `Cubic.Matching.PolytopeConsequences`.
-/

namespace Cubic.Matching

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite edge set `M` is a perfect matching of `G`: its edges lie in `G` and every vertex
lies on exactly one of them. -/
def IsPerfectMatchingEdges (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ v : V, (M.filter (fun e => v ∈ e)).card = 1

/-- The perfect matchings of `G`, as edge sets. -/
def PerfectMatchingEdges (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {M : Finset (Sym2 V) // IsPerfectMatchingEdges G M}

noncomputable instance instFintypePerfectMatchingEdges (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype (PerfectMatchingEdges G) := by
  classical
  exact Subtype.fintype (fun M => IsPerfectMatchingEdges G M)

/-- A rational fractional perfect matching: values in `[0,1]` on the edges of `G`, zero off them,
`w(δ(v)) = 1` at every vertex, and `w(δ(S)) ≥ 1` for every odd `S ⊆ V`. -/
def IsFractionalPerfectMatching (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℚ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ w e ∧ w e ≤ 1) ∧ (∀ e ∉ G.edgeFinset, w e = 0) ∧
    (∀ v : V, ∑ e ∈ incident G v, w e = 1) ∧
    (∀ X : Finset V, Odd X.card → 1 ≤ ∑ e ∈ edgeBoundary G X, w e)

/-- A rational probability distribution on the perfect matchings of `G`, whose edge marginals
are `w` on the edges of `G`. -/
structure RationalPMDistribution (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℚ) where
  mass : PerfectMatchingEdges G → ℚ
  mass_nonneg : ∀ M, 0 ≤ mass M
  total_mass : ∑ M, mass M = 1
  edge_marginal : ∀ e ∈ G.edgeFinset, ∑ M, (if e ∈ M.1 then mass M else 0) = w e

namespace External

/-- **Edmonds' perfect matching polytope theorem**, rational decomposition form (external, not
proved in the library).

Every rational `w` on the edges of a finite simple graph with `w ≥ 0`, `w(δ(v)) = 1` at each
vertex and `w(δ(S)) ≥ 1` for each odd `S ⊆ V` is a convex combination with rational coefficients
of incidence vectors of perfect matchings: `w` is the edge-marginal vector of a rational
probability distribution on the perfect matchings of `G`.

Source: J. Edmonds, "Maximum matching and a polyhedron with 0,1-vertices", J. Res. Nat. Bur.
Standards Sect. B 69B (1965) 125–130; stated as Theorem 1.1 (the "if" direction, for `x ∈ ℚ^E`) in
M. H. de Carvalho, C. L. Lucchesi, U. S. R. Murty, "The perfect matching polytope and solid
bricks", J. Combin. Theory Ser. B 92 (2004) 319–324. This is the single external axiom of the
perfect-matching-polytope development. -/
axiom edmonds_rational_decomposition (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (hw : IsFractionalPerfectMatching G w) :
    RationalPMDistribution G w

end External

end Cubic.Matching
