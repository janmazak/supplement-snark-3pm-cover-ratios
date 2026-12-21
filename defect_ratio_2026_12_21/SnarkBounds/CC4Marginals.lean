module

public import SnarkBounds.CC4UniformGain
public import SnarkBounds.RandomPerfectMatchingReal

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The admissibility conditions on the perturbation in Section 3. -/
def cc4Admissible (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (h : Sym2 V → ℝ) : Prop :=
  (∀ v, ∑ e ∈ SimpleGraph.incident G v, h e = 0) ∧
  (∀ e ∈ G.edgeFinset, |h e| ≤ 1) ∧
  (∑ e ∈ F, h e ≤ 0) ∧
  (∀ X : Finset V, SimpleGraph.edgeBoundary G X ⊆ F →
    ∑ e ∈ SimpleGraph.edgeBoundary G X, h e ≤ 0) ∧
  (∀ X : Finset V, (SimpleGraph.edgeBoundary G X).card = 5 →
    SimpleGraph.edgeBoundary G X ⊆ F →
    ∑ e ∈ SimpleGraph.edgeBoundary G X, h e = 0)

noncomputable def cc4X2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (h : Sym2 V → ℝ) : Sym2 V → ℝ :=
  fun e => if e ∈ G.edgeFinset then
    ((1 : ℝ) + (if e ∉ F then 1 else 0)) / 5 + (2 / 35 : ℝ) * h e
  else 0

noncomputable def cc4X3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (F M : Finset (Sym2 V)) (h : Sym2 V → ℝ) : Sym2 V → ℝ :=
  fun e => if e ∈ G.edgeFinset then
    ((1 : ℝ) + (3 / 2 : ℝ) * (if e ∉ F then 1 else 0) +
      (1 / 2 : ℝ) * (if e ∉ M then 1 else 0)) / 7 - (1 / 35 : ℝ) * h e
  else 0

/-- Every edge weight in the second marginal is nonnegative. -/
theorem cc4X2_nonneg_on_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (h : Sym2 V → ℝ)
    (hh : ∀ e ∈ G.edgeFinset, |h e| ≤ 1) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    0 ≤ cc4X2 G F h e := by
  simp only [cc4X2, he, ↓reduceIte]
  have hlow : -(1 : ℝ) ≤ h e := (abs_le.mp (hh e he)).1
  by_cases hef : e ∈ F <;> simp [hef] <;> linarith

/-- Every edge weight in the third marginal is positive under the admissible bound. -/
theorem cc4X3_pos_on_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (F M : Finset (Sym2 V)) (h : Sym2 V → ℝ)
    (hh : ∀ e ∈ G.edgeFinset, |h e| ≤ 1) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    0 < cc4X3 G F M h e := by
  simp only [cc4X3, he, ↓reduceIte]
  have hu := (abs_le.mp (hh e he)).2
  by_cases hf : e ∈ F <;> by_cases hm : e ∈ M <;>
    simp [hf, hm] <;> norm_num <;> linarith

/-- The probability product for an edge missed by the first matching. -/
lemma cc4_uncovered_product (a : ℝ) :
    (1 - ((1 + 1) / 5 + (2 / 35) * a)) * (4 / 7 + (1 / 35) * a) =
      12 / 35 - (19 / 1225) * a - (2 / 35) * (1 / 35) * a ^ 2 := by
  ring

end SnarkBounds
