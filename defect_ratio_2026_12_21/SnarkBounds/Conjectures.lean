module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.MatchingFamilies
public import SnarkBounds.StructuralBoundary
public import SnarkBounds.Quelling
public import SnarkBounds.Optimization
public import SnarkBounds.VertexExpansion
public import SnarkBounds.CycleCertificate
public import SnarkBounds.HalfRemainder
public import SnarkBounds.BridgelessPerfectMatching
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


namespace SnarkBounds

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting one matching from a 5-matching family yields a 4-matching family. -/
def deleteMatching5 (G : SimpleGraph V) [DecidableRel G.Adj] (F : MatchingFamily G 5) (j : Fin 5) : MatchingFamily G 4 :=
  fun i => F (Fin.succAbove j i)

/-- Problem `Common-seven-cut selection` in `an earlier extended-results draft`.
    The selected pair retains the KKN union bound, both tight 3-cut conditions,
    and the asymmetric tight 5-cut condition used by `thm:commonseven`. -/
def CommonSevenSelectionConjecture (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → SimpleGraph.HasNoBridge G →
    SimpleGraph.CyclicallyAtLeast G 3 →
      ∃ (M1 M2 : Cubic.Matching.PerfectMatchingEdges G),
        5 * (M1.val ∪ M2.val).card ≥ 3 * G.edgeFinset.card ∧
        (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 →
          crossingCard G M1.val X = 1) ∧
        (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M2.val X = 1) ∧
        (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 →
          SimpleGraph.edgeBoundary G X ⊆ M1.val → crossingCard G M2.val X = 1) ∧
        ∀ X : Finset V, SimpleGraph.IsCyclicCut G X → (SimpleGraph.edgeBoundary G X).card = 7 →
          ¬(SimpleGraph.edgeBoundary G X ⊆ M1.val ∩ M2.val)

/-- Problem `prob:ninecutselection` in `an earlier extended-results draft`.
    This fixes the `13/21` pair from the `r=3` hierarchy proof and all cut
    conditions used to establish feasibility of its depth vector. -/
def NineCutSelectionConjecture (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → SimpleGraph.HasNoBridge G → SimpleGraph.CyclicallyAtLeast G 6 →
    ∃ (M1 M2 : Cubic.Matching.PerfectMatchingEdges G),
      21 * (M1.val ∪ M2.val).card ≥ 13 * G.edgeFinset.card ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 →
        crossingCard G M1.val X = 1 ∧ crossingCard G M2.val X = 1) ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 →
        crossingCard G M1.val X ≤ 3 ∧ crossingCard G M2.val X ≤ 3) ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 7 →
        crossingCard G M1.val X ≤ 5 ∧ crossingCard G M2.val X ≤ 5) ∧
      ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 9 →
        ¬(SimpleGraph.edgeBoundary G X ⊆ M1.val ∩ M2.val)

/-- A 2-factor is a 2-regular spanning subgraph. -/
def IsTwoFactor (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ v : V, (G.edgeFinset.filter (fun e => v ∈ e ∧ e ∈ F)).card = 2

/-- Oddness of a 2-factor is the number of its odd components. -/
def twoFactorGraph (F : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (F : Set (Sym2 V))

instance twoFactorGraphDecidableAdj (F : Finset (Sym2 V)) :
    DecidableRel (twoFactorGraph F).Adj := by
  intro u v
  simp only [twoFactorGraph, SimpleGraph.fromEdgeSet_adj]
  infer_instance

/-- The number of odd connected components of the specified 2-factor. -/
noncomputable def oddComponentCount (F : Finset (Sym2 V)) : Nat :=
  ((Finset.univ : Finset (twoFactorGraph F).ConnectedComponent).filter
    (fun C => Odd C.supp.ncard)).card

/-- A graph has oddness at most `k` when an actual spanning 2-factor has at
    most `k` odd connected components. -/
def OddnessAtMost (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), IsTwoFactor G F ∧ oddComponentCount F ≤ k

/-- Colouring defect df(G) = |E(G)| - maxCovered G 3. -/
noncomputable def colouringDefect (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card - maxCovered G 3

/-- Problem `Defect versus oddness at connectivity six` in
    `an earlier extended-results draft`. The constant is existential and uniform; no
    numerical coefficient is asserted by the paper. The perfect matching needed for the defect is
    obtained from Petersen's theorem (`nonempty_perfectMatching_of_connected`).
    Scope: the Lean statement is restricted to connected graphs (`hconn`), although the paper's
    statement has no connectedness assumption. The restriction is because the shared Petersen
    perfect-matching theorem uses the cut-based bridgeless predicate. The general case follows
    componentwise (`maxCovered` is additive over components), but this reduction is not formalized. -/
def DefectVsOddnessCC6Conjecture : Prop :=
  ∃ C : Nat, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hb : SimpleGraph.HasNoBridge G) (hconn : G.Connected),
      SimpleGraph.CyclicallyAtLeast G 6 →
      let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := nonempty_perfectMatching_of_connected G hC hb hconn
      ∀ k : Nat, OddnessAtMost G k → colouringDefect G ≤ C * k

/-- The former universal one-third weighted-quelling target.
    The unrestricted claim is disproved by the 20-vertex example in
    `coveringBy3PM/quelling_bounds/quelling_bounds.tex`
    (`prop:h20-one-third-counterexample`). That counterexample is not yet
    formalized here. This definition retains the original target: for any
    prescribed 1-factor F, a quelling distribution has all off-F marginals
    at least 1/3. The cyclic-connectivity-four version remains open. -/
def UniversalOneThirdWeightedQuellingConjecture (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → SimpleGraph.HasNoBridge G →
    ∀ (F : Cubic.Matching.PerfectMatchingEdges G),
      ∃ z : Sym2 V → ℚ,
        InQuellingPolytope G F z ∧
        ∀ e ∈ G.edgeFinset \ F.val, z e ≥ 1 / 3

/-- The cyclic-connectivity-4 target vector from the problem
    `Fractional weighted quelling` in `an earlier extended-results draft`. -/
def fractionalWeightedTarget (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Cubic.Matching.PerfectMatchingEdges G) (e : Sym2 V) : Rat :=
  if e ∈ F.val then 1 / 5 else 2 / 5

/-- Problem `Fractional weighted quelling` in `an earlier extended-results draft`.
    The matching is existential and the target vector is explicit. -/
def FractionalWeightedQuellingConjecture (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → SimpleGraph.HasNoBridge G → SimpleGraph.CyclicallyAtLeast G 4 →
    ∃ F : Cubic.Matching.PerfectMatchingEdges G,
      InQuellingPolytope G F (fractionalWeightedTarget G F)

/-- Problem `prob:universal-half-remainder` in `an earlier extended-results draft`.
The fractional-perfect-matching clause is the paper's equivalent formulation
of the exclusion of every oriented odd cyclic-cut obstruction. -/
def UniversalHalfRemainderSelectionConjecture
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → SimpleGraph.HasNoBridge G →
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
      5 * (M1.val ∪ M2.val).card ≥ 3 * G.edgeFinset.card ∧
      IsQuellingPartner G M1 M2 ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 →
        crossingCard G M1.val X = 1 ∧ crossingCard G M2.val X = 1) ∧
      Cubic.Matching.IsFractionalPerfectMatching G (halfRemainderVector G M1 M2)

/-- Problem `Cycle coalescence` in `an earlier extended-results draft`, in its stated
    one-component form. The matchings retain the hierarchy coverage bound. -/
def CycleCoalescenceConjecture (G : SimpleGraph V) [DecidableRel G.Adj] (r : Nat) : Prop :=
  2 ≤ r → IsCubic G → SimpleGraph.HasNoBridge G → CyclicOddCutAtLeast G r →
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
      (2 * r + 1) * (symmDiffSupport G M1 M2).card ≥
        2 * r * Fintype.card V ∧
      (symmDiffGraph G M1 M2).Connected

/-- Open Conjecture: Five-Cover Depth.
    Every 5-cover of a bridgeless cubic graph has a 4-matching subfamily with large coverage. -/
def FiveCoverDepthConjecture (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → SimpleGraph.HasNoBridge G →
    ∀ (F : MatchingFamily G 5),
      coveredBy G 5 F = G.edgeFinset.card →
        ∃ (j : Fin 5),
          7 * (coveredBy G 4 (deleteMatching5 G F j)) ≥ 6 * G.edgeFinset.card

/-- Open Conjecture: Defect Spectrum Density.
    The defect spectrum m3(G) is dense in [4/5, 1). -/
def DefectSpectrumDenseConjecture : Prop :=
  ∀ (p q : ℕ) (_ : q > 0) (_ : 4 * q ≤ 5 * p) (_ : p < q),
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsCubic G ∧ SimpleGraph.HasNoBridge G ∧
      (∃ (_ : Nonempty (Cubic.Matching.PerfectMatchingEdges G)), q * maxCovered G 3 = p * G.edgeFinset.card)

/-- Open Conjecture: Defect Spectrum Lower Bound.
    Every connected cubic bridgeless graph satisfies `5 * m3(G) >= 4 |E(G)|`, so `4/5` is a lower
    bound for the defect ratio. The endpoint `4/5` is the infimum over 2-connected cubic graphs
    because the Petersen graph attains it (`SnarkBounds.petersen_maxCovered_three`, proved in
    `PetersenAttainment.lean`; not part of this conjecture).
    Scope: the Lean statement is restricted to connected graphs (`hconn`), although the paper's
    statement has no connectedness assumption. The restriction is because the shared Petersen
    perfect-matching theorem uses the cut-based bridgeless predicate. The general case follows
    componentwise (`maxCovered` is additive over components), but this reduction is not formalized. -/
def DefectSpectrumLowerBoundConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hb : SimpleGraph.HasNoBridge G) (hconn : G.Connected),
    let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := nonempty_perfectMatching_of_connected G hC hb hconn
    5 * maxCovered G 3 ≥ 4 * G.edgeFinset.card

/-- Consequence: Four-cover averaging implies 3-matching coverage at least 5/6. -/
theorem four_cover_averaging_consequence (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 4) (h_cov : familyUnion G 4 F = G.edgeFinset) :
    haveI : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := ⟨F 0⟩
    6 * maxCovered G 3 ≥ 5 * G.edgeFinset.card := by
  have : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := ⟨F 0⟩
  exact esperet_mazzuoccolo_four_cover G hC F h_cov

end SnarkBounds
