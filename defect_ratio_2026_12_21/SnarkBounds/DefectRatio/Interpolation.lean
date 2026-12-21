module

public import SnarkBounds.GraphProperties
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# General interpolation lemma (`lem:interpolation`)

Formalizes `lem:interpolation` of `defect_ratio.tex`:
given positive integers `alpha`, `beta`, `delta` and a class `G` of cubic graphs
such that for all integers `a >= 1` and `b >= 0` there exist infinitely many
graphs in `G` with `m_3 = 1 - delta * a / (alpha * a + beta * b)`, every
rational in `[1 - delta / alpha, 1)` is realized as `m_3` by infinitely many
graphs in `G`.

Both the pure rational/parameter core and the graph-class form (using unbounded
vertex cardinality for infinitely many pairwise non-isomorphic realizations)
are provided, reusing `CoverageRatioEq` from `SnarkBounds.GraphProperties`.
-/

namespace SnarkBounds.DefectRatio

open SimpleGraph

/-- Arithmetic core of `lem:interpolation`: for positive `alpha, beta, delta`,
and integers `p, q` with `0 < q`, `p < q`, and `1 - delta / alpha <= p / q`
(written without subtraction as `alpha * q <= alpha * p + delta * q`), the
witnesses `a = beta * (q - p)` and `b = alpha * p + delta * q - alpha * q`
satisfy `1 <= a`, `0 <= b`, and the scaled ratio identity. -/
theorem interpolation_params (alpha beta delta p q : Nat)
    (_halpha : 0 < alpha) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hq : 0 < q) (hpq : p < q) (hlo : alpha * q ≤ alpha * p + delta * q) :
    let a := beta * (q - p)
    let b := alpha * p + delta * q - alpha * q
    1 ≤ a ∧
      delta * a ≤ alpha * a + beta * b ∧
      alpha * a + beta * b = beta * delta * q ∧
      (alpha * a + beta * b) - delta * a = beta * delta * p ∧
      (1 : Rat) - (delta * a : Rat) / (alpha * a + beta * b : Rat) = (p : Rat) / (q : Rat) := by
  dsimp only
  have ha : 1 ≤ beta * (q - p) := Nat.mul_pos hbeta (Nat.sub_pos_of_lt hpq)
  have hden : alpha * (beta * (q - p)) + beta * (alpha * p + delta * q - alpha * q) =
      beta * delta * q := by
    zify [Nat.le_of_lt hpq, hlo]
    ring
  have hprod : delta * (beta * (q - p)) ≤ beta * delta * q := by
    have h1 : delta * (beta * (q - p)) = beta * delta * (q - p) := by ring
    rw [h1]
    exact Nat.mul_le_mul_left (beta * delta) (Nat.sub_le q p)
  have hnum_le : delta * (beta * (q - p)) ≤
      alpha * (beta * (q - p)) + beta * (alpha * p + delta * q - alpha * q) := by
    rw [hden]
    exact hprod
  have hnum : alpha * (beta * (q - p)) + beta * (alpha * p + delta * q - alpha * q) -
      delta * (beta * (q - p)) = beta * delta * p := by
    rw [hden]
    zify [hprod, Nat.le_of_lt hpq]
    ring
  refine ⟨ha, hnum_le, hden, hnum, ?_⟩
  have hq0 : (q : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hbd0 : (beta : Rat) * (delta : Rat) ≠ 0 := by positivity
  have hdenQ : (alpha : Rat) * ((beta : Rat) * ((q : Rat) - (p : Rat))) +
      (beta : Rat) * ((alpha * p + delta * q - alpha * q : Nat) : Rat) =
      (beta : Rat) * (delta : Rat) * (q : Rat) := by
    have h1 : ((beta * (q - p) : Nat) : Rat) = (beta : Rat) * ((q : Rat) - (p : Rat)) := by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hpq)]
    rw [← h1]
    exact_mod_cast hden
  rw [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hpq), hdenQ]
  field_simp [hq0, hbd0]
  ring

/-- A graph class predicate on finite simple graphs. -/
abbrev CubicGraphClass :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop

/-- A graph class realizes `m_3(G) = num / den` infinitely often (by graphs of
unbounded order). -/
def RealizesRatioInfinitelyOften (C : CubicGraphClass) (num den : Nat) : Prop :=
  ∀ N : Nat, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    N < Fintype.card V ∧ IsCubic G ∧ C G ∧ CoverageRatioEq G num den

/-- `lem:interpolation` of `defect_ratio.tex`: if for all `a >= 1`
and `b >= 0`, infinitely many graphs `G` in `C` satisfy
`m_3(G) = 1 - delta * a / (alpha * a + beta * b)`, then every rational `p / q`
in `[1 - delta / alpha, 1)` is realized as `m_3(G)` by infinitely many graphs
in `C`. -/
theorem interpolation_lemma (C : CubicGraphClass) (alpha beta delta : Nat)
    (halpha : 0 < alpha) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hreal : ∀ a b : Nat, 1 ≤ a →
      RealizesRatioInfinitelyOften C ((alpha * a + beta * b) - delta * a) (alpha * a + beta * b)) :
    ∀ p q : Nat, 0 < q → p < q → alpha * q ≤ alpha * p + delta * q →
      RealizesRatioInfinitelyOften C p q := by
  intro p q hq hpq hlo N
  let a := beta * (q - p)
  let b := alpha * p + delta * q - alpha * q
  obtain ⟨ha, _, hden, hnum, _⟩ :=
    interpolation_params alpha beta delta p q halpha hbeta hdelta hq hpq hlo
  obtain ⟨V, instF, instD, G, instA, hN, hcub, hC, M0, hcov⟩ := hreal a b ha N
  refine ⟨V, instF, instD, G, instA, hN, hcub, hC, M0, ?_⟩
  dsimp only [a, b] at hcov
  rw [hnum, hden] at hcov
  have hbd : 0 < beta * delta := Nat.mul_pos hbeta hdelta
  have hmul : (beta * delta) * (q * maxCovered G 3) = (beta * delta) * (p * G.edgeFinset.card) := by
    calc
      (beta * delta) * (q * maxCovered G 3) = (beta * delta * q) * maxCovered G 3 := by ring
      _ = (beta * delta * p) * G.edgeFinset.card := hcov
      _ = (beta * delta) * (p * G.edgeFinset.card) := by ring
  exact Nat.eq_of_mul_eq_mul_left hbd hmul

end SnarkBounds.DefectRatio
