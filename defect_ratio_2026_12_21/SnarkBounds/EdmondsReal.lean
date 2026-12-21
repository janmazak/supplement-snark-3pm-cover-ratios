module

public import Cubic.Basic
public import Cubic.Matching.External.Edmonds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Edmonds' perfect matching polytope theorem, real form (local external input)

This file is the real-valued analogue of `Cubic.Matching.External.edmonds_rational_decomposition`
(`Cubic/Matching/External/Edmonds.lean`). The definitions `IsRealFractionalPerfectMatching`
and `RealPMDistribution` mirror `IsFractionalPerfectMatching` and `RationalPMDistribution` clause by
clause, with `ℚ` replaced by `ℝ`. The single axiom `External.edmonds_real_decomposition` is the local
cited input for the real form of Edmonds' theorem.

The sanity lemmas at the end show that the real hypotheses are implied by the rational ones after
casting, and that the rational distribution cast to `ℝ` is a real distribution. They use no axiom.
-/

namespace Cubic.Matching

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A real fractional perfect matching. This is `IsFractionalPerfectMatching` over `ℝ`, with the same
clauses in the same order: values in `[0,1]` on the edges of `G`, zero off the edges of `G`,
`x(δ(v)) = 1` at every vertex, and `x(δ(S)) ≥ 1` for every odd `S ⊆ V`. These are exactly the
constraints of the perfect matching polytope of `G` (Edmonds): nonnegativity, vertex sums and odd
cuts. The clause `x e ≤ 1` is implied by nonnegativity and the vertex sums and is kept for
parity with the rational definition. -/
def IsRealFractionalPerfectMatching (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧ (∀ e ∉ G.edgeFinset, x e = 0) ∧
    (∀ v : V, ∑ e ∈ incident G v, x e = 1) ∧
    (∀ X : Finset V, Odd X.card → 1 ≤ ∑ e ∈ edgeBoundary G X, x e)

/-- A real probability distribution on the perfect matchings of `G`, whose edge marginals are `x`
on the edges of `G`. This mirrors `RationalPMDistribution` with `ℝ` in place of `ℚ`. -/
structure RealPMDistribution (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ) where
  mass : PerfectMatchingEdges G → ℝ
  mass_nonneg : ∀ M, 0 ≤ mass M
  total_mass : ∑ M, mass M = 1
  edge_marginal : ∀ e ∈ G.edgeFinset, ∑ M, (if e ∈ M.1 then mass M else 0) = x e

namespace External

/-- **Edmonds' perfect matching polytope theorem**, real decomposition form (external, not proved in
the library). This is the real form of `Cubic.Matching.External.edmonds_rational_decomposition`.

Every real `x` on the edges of a finite simple graph with `x ≥ 0`, `x(δ(v)) = 1` at each vertex and
`x(δ(S)) ≥ 1` for each odd `S ⊆ V` lies in the perfect matching polytope of `G`, which is the convex
hull of the incidence vectors of the perfect matchings of `G`. Hence `x` is the edge-marginal vector
of a probability distribution on the perfect matchings of `G`, with real masses.

The hypotheses are the full description of the polytope and no clause may be dropped, otherwise the
axiom is false. The real statement is not derived from the rational axiom in this file.

Source: J. Edmonds, "Maximum matching and a polyhedron with 0,1-vertices", J. Res. Nat. Bur.
Standards Sect. B 69B (1965) 125--130; stated for rational `x` as Theorem 1.1 (the "if" direction)
in M. H. de Carvalho, C. L. Lucchesi, U. S. R. Murty, "The perfect matching polytope and solid
bricks", J. Combin. Theory Ser. B 92 (2004) 319--324. Local stopgap: this is the real form of the
local axiom `edmonds_rational_decomposition`, to be replaced by a proof of Edmonds' theorem. -/
axiom edmonds_real_decomposition (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) (hx : IsRealFractionalPerfectMatching G x) :
    RealPMDistribution G x

end External

/-- A rational fractional perfect matching, cast to `ℝ`, is a real fractional perfect matching. -/
theorem isRealFractionalPerfectMatching_of_rat (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (hw : IsFractionalPerfectMatching G w) :
    IsRealFractionalPerfectMatching G (fun e => (w e : ℝ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, b⟩ := h1 e he
    refine ⟨?_, ?_⟩
    · show (0 : ℝ) ≤ (w e : ℝ)
      exact Rat.cast_nonneg.mpr a
    · show (w e : ℝ) ≤ 1
      have hb : (w e : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr b
      rw [Rat.cast_one] at hb
      exact hb
  · intro e he
    show (w e : ℝ) = 0
    rw [h2 e he, Rat.cast_zero]
  · intro v
    show ∑ e ∈ incident G v, (w e : ℝ) = 1
    have h := congrArg (fun q : ℚ => (q : ℝ)) (h3 v)
    rw [Rat.cast_sum] at h
    simpa using h
  · intro X hX
    show 1 ≤ ∑ e ∈ edgeBoundary G X, (w e : ℝ)
    have h : ((1 : ℚ) : ℝ) ≤ ((∑ e ∈ edgeBoundary G X, w e : ℚ) : ℝ) := Rat.cast_le.mpr (h4 X hX)
    rw [Rat.cast_one, Rat.cast_sum] at h
    exact h

/-- A rational distribution on the perfect matchings, cast to `ℝ`, is a real distribution with the
cast marginals. -/
noncomputable def realPMDistribution_of_rat (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (D : RationalPMDistribution G w) :
    RealPMDistribution G (fun e => (w e : ℝ)) where
  mass := fun M => (D.mass M : ℝ)
  mass_nonneg := fun M => Rat.cast_nonneg.mpr (D.mass_nonneg M)
  total_mass := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) D.total_mass
    rw [Rat.cast_sum, Rat.cast_one] at h
    exact h
  edge_marginal := fun e he => by
    show ∑ M, (if e ∈ M.1 then (D.mass M : ℝ) else 0) = ((w e : ℚ) : ℝ)
    calc ∑ M, (if e ∈ M.1 then (D.mass M : ℝ) else 0)
        = ((∑ M, (if e ∈ M.1 then D.mass M else 0) : ℚ) : ℝ) := by
          rw [Rat.cast_sum]
          apply Finset.sum_congr rfl
          intro M _
          split_ifs <;> simp
      _ = ((w e : ℚ) : ℝ) := by rw [D.edge_marginal e he]

/-- Consistency check: the real axiom, applied to the cast of a rational fractional perfect matching,
gives a real distribution, and the rational distribution cast to `ℝ` is one as well. -/
theorem edmonds_real_of_rat (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℚ) (hw : IsFractionalPerfectMatching G w) :
    Nonempty (RealPMDistribution G (fun e => (w e : ℝ))) :=
  ⟨External.edmonds_real_decomposition G _ (isRealFractionalPerfectMatching_of_rat G w hw)⟩

end Cubic.Matching
