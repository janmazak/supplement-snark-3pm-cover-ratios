module

public import SnarkBounds.Arithmetic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching

@[expose] public section


/-!
# Optimality of the four-class coefficient `4/9`

Paper: the remark after the proof of `thm:commonseven` in `an earlier extended-results draft`.

The four membership classes of a pair of matchings `M1, M2` (uncovered, only `M1`,
only `M2`, both) receive weights `α, β, 1-α-β, 1-2α`. The two vertex equations force
this form (`four_class_vertex_form`, and `fourClassWeight_vertex_sum` for the graph).
For an odd cut `K` with signature `(a,b) = (|K ∩ M1|, |K ∩ M2|)` the cut weight is
`α|K| + (β-α)a + (1-2α-β)b` (`fourClassWeight_cut`), independent of the overlap.

A `5`-cut with signature `(5,1)` must reach weight at least one, which gives
`α/2 ≤ β`; a `5`-cut with signature `(3,5)` gives `4α + β ≤ 2`. Hence `α ≤ 4/9`
(`four_class_alpha_le_four_ninths`), with the certificate
`α - 4/9 = (2/9)(4α + β - 2) + (2/9)(α/2 - β)`. The point `α = 4/9, β = 2/9` makes
both inequalities equalities (`four_class_point_tight`).
-/

open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The four-class weight vector: `α` on uncovered edges, `β` on edges of `M1` only,
`1 - α - β` on edges of `M2` only, `1 - 2α` on edges of both matchings. Pairs that are
not edges of `G` get weight zero. -/
def fourClassWeight (G : SimpleGraph V) [DecidableRel G.Adj] (M1 M2 : Finset (Sym2 V))
    (α β : ℚ) (e : Sym2 V) : ℚ :=
  if e ∈ M1 ∧ e ∈ M2 then 1 - 2 * α
  else if e ∈ M1 then β
  else if e ∈ M2 then 1 - α - β
  else if e ∈ G.edgeFinset then α
  else 0

/-- The two vertex equations force the class weights: with uncovered weight `a` and
`M1`-only weight `b`, the `M2`-only weight `c` and the both-class weight `d` are
`1 - a - b` and `1 - 2a`. A vertex where the matching edges coincide gives `d + 2a = 1`;
one where they differ gives `b + c + a = 1`. -/
theorem four_class_vertex_form (a b c d : ℚ)
    (h_coincide : d + 2 * a = 1) (h_differ : b + c + a = 1) :
    c = 1 - a - b ∧ d = 1 - 2 * a := by
  constructor <;> linarith

/-- Cut sum of the four-class vector over a set of edges of `G`: the overlap cancels. -/
theorem fourClassWeight_sum (G : SimpleGraph V) [DecidableRel G.Adj] (M1 M2 : Finset (Sym2 V))
    (α β : ℚ) (B : Finset (Sym2 V)) (hB : B ⊆ G.edgeFinset) :
    ∑ e ∈ B, fourClassWeight G M1 M2 α β e =
      α * (B.card : ℚ) + (β - α) * ((B.filter (· ∈ M1)).card : ℚ) +
        (1 - 2 * α - β) * ((B.filter (· ∈ M2)).card : ℚ) := by
  have hpt : ∀ e ∈ B, fourClassWeight G M1 M2 α β e =
      α + (β - α) * (if e ∈ M1 then 1 else 0) + (1 - 2 * α - β) * (if e ∈ M2 then 1 else 0) := by
    intro e he
    have heG : e ∈ G.edgeFinset := hB he
    unfold fourClassWeight
    by_cases h1 : e ∈ M1 <;> by_cases h2 : e ∈ M2
    all_goals simp [h1, h2, heG]
    all_goals ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole,
    Finset.sum_boole]
  ring

/-- Cut weight of the four-class vector on the boundary of `X`:
`z(K) = α|K| + (β-α)|K ∩ M1| + (1-2α-β)|K ∩ M2|`. -/
theorem fourClassWeight_cut (G : SimpleGraph V) [DecidableRel G.Adj] (M1 M2 : Finset (Sym2 V))
    (α β : ℚ) (X : Finset V) :
    ∑ e ∈ SimpleGraph.edgeBoundary G X, fourClassWeight G M1 M2 α β e =
      α * ((SimpleGraph.edgeBoundary G X).card : ℚ) +
        (β - α) * (crossingCard G M1 X : ℚ) + (1 - 2 * α - β) * (crossingCard G M2 X : ℚ) := by
  rw [fourClassWeight_sum G M1 M2 α β (SimpleGraph.edgeBoundary G X)
    (fun e he => (Finset.mem_filter.mp he).1)]
  unfold crossingCard
  rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_comm M1,
    Finset.inter_comm M2]

/-- Graph-level vertex equation: at every vertex of a cubic graph, the four-class weights
of the incident edges sum to one, for any two perfect matchings. -/
theorem fourClassWeight_vertex_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) (α β : ℚ) (v : V) :
    ∑ e ∈ SimpleGraph.incident G v, fourClassWeight G M1.val M2.val α β e = 1 := by
  have hsub : SimpleGraph.incident G v ⊆ G.edgeFinset := fun e he => (Finset.mem_filter.mp he).1
  rw [fourClassWeight_sum G M1.val M2.val α β _ hsub]
  have hfilt : ∀ M : Cubic.Matching.PerfectMatchingEdges G,
      ((SimpleGraph.incident G v).filter (· ∈ M.val)).card = 1 := by
    intro M
    have h : (SimpleGraph.incident G v).filter (· ∈ M.val) = M.val.filter (fun e => v ∈ e) := by
      ext e
      simp only [SimpleGraph.incident, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, hv⟩, hm⟩
        exact ⟨hm, hv⟩
      · rintro ⟨hm, hv⟩
        exact ⟨⟨M.property.1 hm, hv⟩, hm⟩
    rw [h, M.property.2 v]
  have h3 : (SimpleGraph.incident G v).card = 3 := hC v
  rw [hfilt M1, hfilt M2, h3]
  push_cast
  ring

/-- Tight three-cut: if `M1` and `M2` each meet a `3`-cut once, the four-class cut weight
is one for every `α, β`; no constraint on the coefficients arises. -/
theorem four_class_tight_three_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Finset (Sym2 V)) (α β : ℚ) (X : Finset V)
    (h3 : (SimpleGraph.edgeBoundary G X).card = 3)
    (ha : crossingCard G M1 X = 1) (hb : crossingCard G M2 X = 1) :
    ∑ e ∈ SimpleGraph.edgeBoundary G X, fourClassWeight G M1 M2 α β e = 1 := by
  rw [fourClassWeight_cut, h3, ha, hb]
  push_cast
  ring

/-- Tight `(5,1)`-cut: a `5`-cut with `|K ∩ M1| = 5` and `|K ∩ M2| = 1` of four-class
weight at least one forces `α/2 ≤ β`. -/
theorem four_class_five_one_constraint (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Finset (Sym2 V)) (α β : ℚ) (X : Finset V)
    (h5 : (SimpleGraph.edgeBoundary G X).card = 5)
    (ha : crossingCard G M1 X = 5) (hb : crossingCard G M2 X = 1)
    (hw : 1 ≤ ∑ e ∈ SimpleGraph.edgeBoundary G X, fourClassWeight G M1 M2 α β e) :
    α / 2 ≤ β := by
  rw [fourClassWeight_cut, h5, ha, hb] at hw
  push_cast at hw
  linarith

/-- Admissible `(3,5)`-signature: a `5`-cut with `|K ∩ M1| = 3` and `|K ∩ M2| = 5` of
four-class weight at least one forces `4α + β ≤ 2`. -/
theorem four_class_three_five_constraint (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Finset (Sym2 V)) (α β : ℚ) (X : Finset V)
    (h5 : (SimpleGraph.edgeBoundary G X).card = 5)
    (ha : crossingCard G M1 X = 3) (hb : crossingCard G M2 X = 5)
    (hw : 1 ≤ ∑ e ∈ SimpleGraph.edgeBoundary G X, fourClassWeight G M1 M2 α β e) :
    4 * α + β ≤ 2 := by
  rw [fourClassWeight_cut, h5, ha, hb] at hw
  push_cast at hw
  linarith

/-- Paper statement (remark after `thm:commonseven`): if the four-class weighting gives
weight at least one to a `5`-cut with signature `(5,1)` and to a `5`-cut with signature
`(3,5)`, then the uncovered-class coefficient satisfies `α ≤ 4/9`. Oddness of the shores
is not needed here: the cut inequalities are taken as hypotheses (see the fractional
corollary below for the odd-cut form). -/
theorem four_class_alpha_le_four_ninths (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Finset (Sym2 V)) (α β : ℚ)
    (X51 X35 : Finset V)
    (h51k : (SimpleGraph.edgeBoundary G X51).card = 5)
    (h51a : crossingCard G M1 X51 = 5) (h51b : crossingCard G M2 X51 = 1)
    (h51w : 1 ≤ ∑ e ∈ SimpleGraph.edgeBoundary G X51, fourClassWeight G M1 M2 α β e)
    (h35k : (SimpleGraph.edgeBoundary G X35).card = 5)
    (h35a : crossingCard G M1 X35 = 3) (h35b : crossingCard G M2 X35 = 5)
    (h35w : 1 ≤ ∑ e ∈ SimpleGraph.edgeBoundary G X35, fourClassWeight G M1 M2 α β e) :
    α ≤ 4 / 9 := by
  have hb := four_class_five_one_constraint G M1 M2 α β X51 h51k h51a h51b h51w
  have h5 := four_class_three_five_constraint G M1 M2 α β X35 h35k h35a h35b h35w
  exact four_class_alpha_optimal α β hb h5

/-- The same bound for any fractional perfect matching of the four-class form: the odd-cut
inequalities `w(∂X) ≥ 1` of `Cubic.Matching.IsFractionalPerfectMatching` are the two cut
hypotheses. -/
theorem four_class_alpha_le_four_ninths_of_fractional (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Finset (Sym2 V)) (α β : ℚ)
    (hfrac : Cubic.Matching.IsFractionalPerfectMatching G (fourClassWeight G M1 M2 α β))
    (X51 X35 : Finset V)
    (h51o : Odd X51.card) (h51k : (SimpleGraph.edgeBoundary G X51).card = 5)
    (h51a : crossingCard G M1 X51 = 5) (h51b : crossingCard G M2 X51 = 1)
    (h35o : Odd X35.card) (h35k : (SimpleGraph.edgeBoundary G X35).card = 5)
    (h35a : crossingCard G M1 X35 = 3) (h35b : crossingCard G M2 X35 = 5) :
    α ≤ 4 / 9 :=
  four_class_alpha_le_four_ninths G M1 M2 α β X51 X35 h51k h51a h51b
    (hfrac.2.2.2 X51 h51o) h35k h35a h35b (hfrac.2.2.2 X35 h35o)

/-- The paper's point `α = 4/9`, `β = 2/9` makes both cut constraints equalities. -/
theorem four_class_point_tight :
    4 * (4 / 9 : ℚ) + 2 / 9 = 2 ∧ (4 / 9 : ℚ) / 2 = 2 / 9 := by
  norm_num

end SnarkBounds
