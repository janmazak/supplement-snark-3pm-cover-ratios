module

public import SnarkBounds.VertexExpansion
public import SnarkBounds.CC3Transfer
public import SnarkBounds.PetersenExpansionCoverage
public import SnarkBounds.TransferTBRRReflection
public import SnarkBounds.IntervalDilution
public import SnarkBounds.FourPoleWords
public import SnarkBounds.CC4NPoleFacts
public import SnarkBounds.CC4SevenEighths
public import SnarkBounds.CC5Dilution
public import SnarkBounds.CC5DilutionCyclicFive
public import SnarkBounds.CC5Attaining
public import SnarkBounds.CC6PairedInterval
public import SnarkBounds.Hierarchy
public import SnarkBounds.HigherConnectivity
public import SnarkBounds.CycleCertificate
public import SnarkBounds.NoCyclicFive
public import SnarkBounds.FewLongOdd
public import SnarkBounds.NineCutCount
public import SnarkBounds.PetersenColouring
public import SnarkBounds.Quelling
public import SnarkBounds.MultigraphCuts
public import SnarkBounds.CC5Construction
public import SnarkBounds.MatchingFamilies
public import SnarkBounds.CoverDepth
public import SnarkBounds.CutAvoidance
public import SnarkBounds.UncolourabilityMeasures
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic
public import SnarkBounds.FourClassOptimal

@[expose] public section


/-!
# Fixed paper-statement interfaces

This module fixes the propositions that the unfinished paper proofs must
establish. Each declaration cites the corresponding environment in
the extended-results manuscript. A declaration ending in `Statement` is a
specification, not a proved theorem. Its purpose is to prevent a later proof
from silently weakening or redesigning the paper claim.
-/

namespace SnarkBounds

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `lem:tbrrtransfer` in `an earlier extended-results draft`.

The final conjunct is the graph-level conclusion of the TeX proof paragraph
beginning "The eight perfect matchings of A are enumerated directly". Its proof
must restrict global matchings to blocks, sum charged coverage, telescope the
state corrections, and glue the common diagonal local triples for equality. -/
def TBRRTransferStatement : Prop :=
  (∀ s t : Fin 64,
    optionIntLe (d_TB s t)
      (24 + tbrrStateCorrection t - tbrrStateCorrection s)) ∧
  (∀ s t : Fin 64,
    optionIntLe (d_RR s t)
      (6 + tbrrStateCorrection t - tbrrStateCorrection s)) ∧
  (∃ s : Fin 64, d_TB s s = some 24 ∧ d_RR s s = some 6) ∧
  ∀ a c r : Nat, 0 < a + c → 0 < r →
    ∀ hN : 0 < macroColumnCount a c r,
      4 ≤ macroColumnCount a c r →
      MaxCoveredThreeEq (macroWordGraph a c r hN) (r * (24 * a + 6 * c))

/-- `thm:cc3interval` in `an earlier extended-results draft`, specialized to the explicit
`(TB)^(r*a)(RR)^(r*c)` family used in its proof. This fixes the TeX parameter
choice, exact ratio, cubicity, cyclic connectivity exactly three, and strict
growth of order with the scale. -/
def CC3IntervalStatement : Prop :=
  ∀ p q : Nat, 0 < q → 4 * q ≤ 5 * p → p < q →
    let a := q - p
    let c := 5 * p - 4 * q
    0 < a ∧
    ∀ r : Nat, (if c = 0 then 2 ≤ r else 0 < r) →
      ∀ hN : 0 < macroColumnCount a c r,
      let G := macroWordGraph a c r hN
      IsCubic G ∧ CyclicallyExactlyThree G ∧ CoverageRatioEq G p q ∧
      ∀ r' : Nat, r < r' →
        Fintype.card (WordVertex (macroWord a c r)) <
          Fintype.card (WordVertex (macroWord a c r'))

/-- `thm:cc4-transfer` for the letters `Q` and `N` of the `[7/8,1)` construction
(`CC4SevenEighths.lean`). For every circular word over `{Q,N}` with `n >= 2`
letters, `a` of them `Q` and `b` of them `N`: `|E| = 48a+12b`, `d_3 = 6a`, and
`m_3 = (42a+12b)/(48a+12b)`. -/
def CC4SevenTransferStatement : Prop :=
  ∀ (n : Nat) [NeZero n], 2 ≤ n → ∀ W : Fin n → CC4SevenLetter,
    let G := fourPoleCircularGraph cc4SevenPole W
    G.edgeFinset.card = 48 * cc4SevenQCount W + 12 * cc4SevenNCount W ∧
      ColouringDefectEq G (6 * cc4SevenQCount W) ∧
      CoverageRatioEq G (42 * cc4SevenQCount W + 12 * cc4SevenNCount W)
        (48 * cc4SevenQCount W + 12 * cc4SevenNCount W)

/-- `thm:cc4-interval`: every rational `p/q` in `[7/8,1)` occurs as `m_3` of the
explicit family `Q^(t x) N^(t y)` with `x = 12(q-p)`, `y = 48p-42q`, for all
`t >= 3`; the graphs are cubic, cyclically exactly four-connected, of girth five,
and their order grows strictly with `t`. Supersedes the removed `[82/93,1)` statement. -/
def CC4SevenIntervalStatement : Prop :=
  ∀ p q : Nat, 0 < q → 7 * q ≤ 8 * p → p < q →
    let x := dilutionActiveCount cc4SevenDilutionData p q
    let y := dilutionNeutralCount cc4SevenDilutionData p q
    0 < x ∧ ∀ t : Nat, 3 ≤ t →
      let G := cc4SevenFamilyGraph x y t
      IsCubic G ∧ CyclicallyExactly G 4 ∧ G.girth = 5 ∧ CoverageRatioEq G p q ∧
        ∀ t' : Nat, t < t' →
          Fintype.card (CC4SevenFamilyVertex x y t) <
            Fintype.card (CC4SevenFamilyVertex x y t')

/-- `cor:c4endpoint`: the word `QQ` gives a cubic, cyclically exactly
four-connected graph of girth five on `64` vertices with `m_3 = 7/8`. Such a
graph is not the Petersen graph (order `10`), so `c_4 <= 7/8`. -/
def CC4SevenEndpointStatement : Prop :=
  let W : Fin 2 → CC4SevenLetter := fun _ => .Q
  let G := fourPoleCircularGraph cc4SevenPole W
  IsCubic G ∧ CyclicallyExactly G 4 ∧ G.girth = 5 ∧
    Fintype.card (FourPoleWordVertex cc4SevenPole W) = 64 ∧
    CoverageRatioEq G 7 8

/-- `thm:cc5interval`: the explicit `D^(4*t*x)N^(2*t*y)` family. -/
def CC5IntervalStatement : Prop :=
  ∀ p q : Nat, 0 < q -> 139 * q <= 150 * p -> p < q ->
    let x := dilutionActiveCount cc5DilutionData p q
    let y := dilutionNeutralCount cc5DilutionData p q
    0 < x ∧ ∃ T : Nat, ∀ t : Nat, T ≤ t ->
      let G := cc5DilutionGraph x y t
      IsCubic G ∧ CyclicallyExactly G 5 ∧ G.girth = 5 ∧
        CoverageRatioEq G p q ∧
        ∀ t' : Nat, t < t' ->
          Fintype.card (CC5DilutionVertex x y t) <
            Fintype.card (CC5DilutionVertex x y t')

/-- Premise `lem:cc6pairedgluing` (tex:1379) for the paired family `H_{k,l}`
(`CC6PairedInterval.lean`), with the finite paired blocks of `lem:cc6pairedblocks`
(tex:1334) folded in. Block certificates are not yet a Lean type, so the premise is
stated at graph level: for every `k >= 1` and `l >= 0` with `0 < l` or `k` odd, the
block schedule (`k` active blocks with half exchanges as needed, then `l` neutral
blocks) glues to three perfect matchings of `H_{k,l}` whose uncovered edges number
`6k`. -/
def CC6PairedGluingPremise : Prop :=
  ∀ (k l : Nat) (hk : 0 < k), cc6PairedParameterCondition k l →
    ∃ M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc6PairedH k l hk),
      ((cc6PairedH k l hk).edgeFinset \ ((M0.1 ∪ M1.1) ∪ M2.1)).card = 6 * k

/-- Premise `prop:cc6pairedattainment` (tex:1398): for `k >= 1` and `l >= 1` or `k`
odd, `df(H_{k,l}) = 6k` and `m_3(H_{k,l}) = (98k+19l)/(99k+19l)`. -/
def CC6PairedAttainingPremise : Prop :=
  ∀ (k l : Nat) (hk : 0 < k), cc6PairedParameterCondition k l →
    ColouringDefectEq (cc6PairedH k l hk) (6 * k) ∧
      CoverageRatioEq (cc6PairedH k l hk) (98 * k + 19 * l) (99 * k + 19 * l)

/-- Cyclic six-connectivity and girth six of every `H_{k,l}` with `k >= 1`, `l >= 0` (the
cyclic-six/girth-six hypothesis of `thm:cc6pairedinterval`). Proved unconditionally
(`cc6PairedConnectivityPremise_proved`, `CC6PairedIntervalFinal.lean`); it is no longer an
antecedent of `CC6PairedIntervalStatement`. -/
def CC6PairedConnectivityPremise : Prop :=
  ∀ (k l : Nat) (hk : 0 < k),
    CyclicallyAtLeast (cc6PairedH k l hk) 6 ∧ (cc6PairedH k l hk).girth = 6

/-- `thm:cc6pairedinterval` in `an earlier extended-results draft`. The statement assumes only the gluing
lemma (`CC6PairedGluingPremise`, tex:1379). The cyclic-six/girth-six hypothesis
(`CC6PairedConnectivityPremise`) is proved and not assumed. The attainment proposition
(`CC6PairedAttainingPremise`, tex:1398) is not an antecedent: the conclusion does not use it. The lower
bound `df >= 6k` is proved (`cc6PairedLowerBoundPremise_proved`, for `k + l >= 2`, which holds for all
interval parameters); no resistance bound is assumed.
For every rational `p/q` in `[98/99,1)` (`98q <= 99p`, `p < q`) and every `t >= 1`, the graph
`H_{k,l}` with `(k,l) = cc6PairedParams p q t` is cubic, cyclically 6-connected of girth 6 and has
`m_3 = p/q`; its order grows strictly with `t`. Not proved as stated; the conclusion is proved from
the gluing input in `CC6PairedIntervalFinal.lean` (`cc6_paired_interval`). -/
def CC6PairedIntervalStatement : Prop :=
  CC6PairedGluingPremise →
    ∀ p q : Nat, 0 < q → 98 * q ≤ 99 * p → p < q →
      ∀ t : Nat, 0 < t → ∀ hk : 0 < (cc6PairedParams p q t).1,
        let G := cc6PairedH (cc6PairedParams p q t).1 (cc6PairedParams p q t).2 hk
        IsCubic G ∧ CyclicallyAtLeast G 6 ∧ G.girth = 6 ∧ CoverageRatioEq G p q ∧
          ∀ t' : Nat, t < t' → ∀ hk' : 0 < (cc6PairedParams p q t').1,
            Fintype.card (cc6PairedVertex (cc6PairedParams p q t).1
                (cc6PairedParams p q t).2 hk) <
              Fintype.card (cc6PairedVertex (cc6PairedParams p q t').1
                (cc6PairedParams p q t').2 hk')

/-- `cor:cc3endpoint` in `an earlier extended-results draft`.

The girth clause is the conclusion of the TeX proof paragraph that rules out
surviving ladder 4-cycles and retains a Petersen 5-cycle. -/
def CC3EndpointStatement : Prop :=
  ∀ n : Nat, 2 ≤ n → ∀ hn : 0 < n,
    let G := alternatingWordGraph n hn
    IsSnark G ∧ CyclicallyExactlyThree G ∧
      Fintype.card (WordVertex (alternatingWord n)) = 20 * n ∧
      G.edgeFinset.card = 30 * n ∧ G.girth = 5 ∧
      MaxCoveredThreeEq G (24 * n) ∧ CoverageRatioEq G 4 5

/-- `thm:cc6lower` in `an earlier extended-results draft`.

This statement returns the selected matchings because the corollaries and the
seven- and nine-cut arguments use them. `CyclicOddCutAtLeast G r` encodes "every
cyclic odd cut other than a 3-cut has size at least `2*r+1`". -/
def OddCyclicCutHierarchyStatement
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Nat) : Prop :=
  2 ≤ r → IsCubic G → SimpleGraph.HasNoBridge G → CyclicOddCutAtLeast G r →
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      3 * (2 * r + 1) * (M1.val ∪ M2.val).card ≥
        (4 * r + 1) * G.edgeFinset.card ∧
      (12 * r * r + 24 * r + 9) * (M1.val ∪ M2.val ∪ M3.val).card ≥
        (10 * r * r + 18 * r + 5) * G.edgeFinset.card

/-- `cor:cyclicconnectivitylower` in `an earlier extended-results draft`.

This is the clean paper-facing consequence of the odd cyclic-cut hierarchy.
It has no matching-selection hypothesis: the matchings are conclusions. -/
def CyclicConnectivityLowerBoundStatement
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Nat) : Prop :=
  4 ≤ c → IsCubic G → SimpleGraph.HasNoBridge G → CyclicallyAtLeast G c →
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      (12 * (c / 2) ^ 2 + 24 * (c / 2) + 9) *
          covered3Card G M1 M2 M3 ≥
        (10 * (c / 2) ^ 2 + 18 * (c / 2) + 5) *
          G.edgeFinset.card

/-- `cor:evencyclepacking` in `an earlier extended-results draft`, stated for matchings
selected under the hierarchy hypotheses. The `EvenCyclePacking` certificate
fixes the componentwise even-circuit conclusion. -/
def NearSpanningEvenCyclePackingStatement
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Nat) : Prop :=
  2 ≤ r → IsCubic G → SimpleGraph.HasNoBridge G → CyclicOddCutAtLeast G r →
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
      ∃ C : EvenCyclePacking G,
        C.support = symmDiffSupport G M1 M2 ∧
        (2 * r + 1) * C.support.card ≥ 2 * r * Fintype.card V

/-- `thm:commonseven` in `an earlier extended-results draft`. This fixes all properties of
the Kaiser--Kral--Norine pair before the conditional seven-cut implication. -/
def CommonSevenCriterionStatement
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → SimpleGraph.HasNoBridge G →
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
      5 * (M1.val ∪ M2.val).card ≥ 3 * G.edgeFinset.card ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 →
        crossingCard G M1.val X = 1) ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 →
        crossingCard G M2.val X = 1) ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 →
        SimpleGraph.edgeBoundary G X ⊆ M1.val → crossingCard G M2.val X = 1) ∧
      ((∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 7 →
          ¬(SimpleGraph.edgeBoundary G X ⊆ M1.val ∩ M2.val)) →
        ∃ M3 : Cubic.Matching.PerfectMatchingEdges G,
          9 * (M1.val ∪ M2.val ∪ M3.val).card ≥ 7 * G.edgeFinset.card)

/-- `thm:fewseven` in `an earlier extended-results draft`. The exact finset
`fullOddCutsContained` counts distinct boundaries, automatically identifying
complementary shores with the same edge boundary. -/
def FewFullSevenCutsStatement
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → SimpleGraph.HasNoBridge G →
    ∀ M1 : Cubic.Matching.PerfectMatchingEdges G,
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 →
        crossingCard G M1.val X = 1) →
      let b := (fullOddCutsContained G M1 7).card
      b ≤ 14 →
        ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
          27 * (15 - b) * (M1.val ∪ M2.val ∪ M3.val).card ≥
            (315 - 22 * b) * G.edgeFinset.card

/-- `thm:ninecutcount` in `an earlier extended-results draft`: for a cyclically 6-edge-connected
bridgeless cubic graph and a perfect matching `M1` with `b = b_9(M1) <= 27`. -/
def NineCutCountStatement
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → SimpleGraph.HasNoBridge G → CyclicallyAtLeast G 6 →
    ∀ M1 : Cubic.Matching.PerfectMatchingEdges G,
      let b := (fullOddCutsContained G M1 9).card
      b ≤ 27 →
        ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
          (308 - 11 * b) * (M1.val ∪ M2.val ∪ M3.val).card ≥
            (244 - 9 * b) * G.edgeFinset.card

/-- Paper target `thm:ninecutcount` in `an earlier extended-results draft`. -/
theorem nine_cut_count_statement (G : SimpleGraph V) [DecidableRel G.Adj] :
    NineCutCountStatement G := by
  intro hC hB hConn M1 b hb
  exact cyclically_six_nine_cut_count G hC hB hConn M1 hb

/-- Internal companion result removed from the journal draft: the primary
conclusion is membership of the explicit marginal vector in the quelling
polytope; the objective inequality must be derived from that membership.
See the relocation inventory in `extended_results.md`. -/
def PetersenWeightedQuellingStatement
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ phi : PetersenColouring G, ∀ i : Fin 6,
    let N := fun j : Fin 6 => pullbackMatching G phi j
    let z := fun e : Sym2 V =>
      (1 / 5 : Rat) *
        ∑ j : Fin 6, if j = i then 0 else if e ∈ (N j).val then 1 else 0
    InQuellingPolytope G (N i) z

/-- `prop:crossingninecuts` in `an earlier extended-results draft`, on the multigraph
quotient used in the TeX proof. -/
def TwoFullNineCutsStatement
    {W E : Type*} [Fintype W] [Fintype E] [DecidableEq W]
    (ends : E → Sym2 W) (J : Finset E) : Prop :=
  MultigraphNontrivialCutsGeSix ends →
  ∀ A B : Finset W,
    multigraphCut ends A ⊆ J → multigraphCut ends B ⊆ J →
    (multigraphCut ends A).card = 9 → (multigraphCut ends B).card = 9 →
    multigraphCut ends A ≠ multigraphCut ends B →
      12 ≤ J.card ∧
      ((A \ B).Nonempty ∧ (B \ A).Nonempty ∧ (A ∩ B).Nonempty ∧
        (Finset.univ \ (A ∪ B)).Nonempty →
        (multigraphInterEdges ends (A \ B) (B \ A)).card ≤ 3 ∧
        (multigraphInterEdges ends (A ∩ B) (Finset.univ \ (A ∪ B))).card ≤ 3)

/-- Proof of `TwoFullNineCutsStatement`, assembled in `MultigraphCuts.lean`
from the exact submodularity identity and the crossing/nested case analysis
of `prop:crossingninecuts`.  The nested case realizes the `x, y, z` middle-cut
equations on the three regions `P`, `Q \ P`, and the complement of `Q`; the
degenerate disjoint or covering configurations are handled through the same
submodularity identity plus cut distinctness. -/
theorem two_full_nine_cuts_statement
    {W E : Type*} [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
    (ends : E → Sym2 W) (J : Finset E) :
    TwoFullNineCutsStatement ends J := by
  intro hmin A B hJ1 hJ2 hA9 hB9 hdist
  exact two_full_nine_cuts_proof ends J A B hmin hJ1 hJ2 hA9 hB9 hdist

/-- `thm:k3_base` in `an earlier extended-results draft`.

For any 3-edge-connected 3-edge-colourable cubic graph H and vertex subset S with
a = |S| and b = |V(H) \ S|, the Petersen-vertex expansion G(H, a, b):
(a) is cyclically 3-connected and has edge count (27*a + 3*b) / 2;
(b) satisfies m3(G) >= (7*a + b) / (9*a + b);
(c) satisfies m3(G) = (7 + b) / (9 + b) when a = 1. -/
def PetersenVertexExpansionStatement : Prop :=
  ∀ (V_H : Type) [Fintype V_H] [DecidableEq V_H]
    (H : SimpleGraph V_H) [DecidableRel H.Adj],
    IsCubic H → EdgeBoundaryAtLeast H 3 → IsThreeEdgeColourable H →
    ∀ (S : Finset V_H) (pi : (v : {x : V_H // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3),
      let a := S.card
      let b := (Finset.univ \ S).card
      let G := petersenExpansion H S pi
      (IsCubic G ∧ CyclicallyAtLeast G 3 ∧
        2 * G.edgeFinset.card = 27 * a + 3 * b) ∧
      ((0 < a → CyclicallyExactlyThree G) ∧
       (∃ _ : Cubic.Matching.PerfectMatchingEdges G,
         (9 * a + b) * @maxCovered (PetersenExpansionVertex S) inferInstance inferInstance G inferInstance 3 ≥
           (7 * a + b) * G.edgeFinset.card)) ∧
       (a = 1 → CoverageRatioEq G (7 + b) (9 + b))

/-- `thm:cc5fourperiodic` in the cyclic-connectivity-5 section of
`an earlier extended-results draft`.

For every `n >= 2`, the lift `F_n = cc5Lift n` is cyclically 5-edge-connected
cubic of girth 5 with `|V| = 200*n`, `|E| = 300*n`, `df = 22*n`,
`m_3 = 139/150` (`covered = 278*n`). -/
def CC5FourPeriodicUpperBoundStatement : Prop :=
  ∀ n : Nat, 2 ≤ n →
    let G := cc5Lift n
    IsCubic G ∧
      CyclicallyExactly G 5 ∧
      Fintype.card (CC5Vertex n) = 200 * n ∧
      G.edgeFinset.card = 300 * n ∧
      G.girth = 5 ∧
      MaxCoveredThreeEq G (278 * n) ∧
      CoverageRatioEq G 139 150

/-- Paper target `lem:tbrrtransfer` in `an earlier extended-results draft`.
Its local tables are reflected, but the graph-to-table transfer is unfinished. -/
theorem tbrr_transfer_statement : TBRRTransferStatement := by
  refine ⟨tbrr_transfer_tb_bound, tbrr_transfer_rr_bound, ⟨⟨9, by decide⟩, ?_, ?_⟩, ?_⟩
  · exact tbrr_tight_states_tb_exact ⟨9, by decide⟩ (by decide)
  · exact tbrr_tight_states_rr_exact ⟨9, by decide⟩ (by decide)
  · intro a c r hac hr hN h4
    exact macroWordGraph_maxCovered_three a c r hac hr hN h4

/-- Paper target `thm:cc3interval` in `an earlier extended-results draft`.
This wrapper remains conditional on the unfinished graph lemmas in
`VertexExpansion.lean`. -/
theorem cc3_interval : CC3IntervalStatement := by
  intro p q hq hp_ge hp_lt
  have ha : 0 < q - p := by omega
  refine ⟨ha, ?_⟩
  intro r hr hN
  have hr_pos : 0 < r := by
    by_cases hc : 5 * p - 4 * q = 0
    · simp [hc] at hr; omega
    · simp [hc] at hr; exact hr
  have h4 : 4 ≤ macroColumnCount (q - p) (5 * p - 4 * q) r := by
    dsimp [macroColumnCount]
    by_cases hc : 5 * p - 4 * q = 0
    · simp [hc] at hr
      nlinarith
    · have hc_pos : 0 < 5 * p - 4 * q := Nat.pos_of_ne_zero hc
      nlinarith
  have hCubic := macroWordGraph_cubic (q - p) (5 * p - 4 * q) r hN h4
  have hCC3 := macroWordGraph_cyclicallyExactlyThree
    (q - p) (5 * p - 4 * q) r ha hr_pos hN h4
  refine ⟨hCubic, hCC3, ?_, ?_⟩
  · obtain ⟨M0, hM0⟩ := (tbrr_transfer_statement.2.2.2 (q - p) (5 * p - 4 * q) r
      (by omega) hr_pos hN h4)
    refine ⟨M0, ?_⟩
    have hE := macroWord_size_of_cubic (q - p) (5 * p - 4 * q) r hN hCubic
    rw [hM0, hE]
    have hchoice := cc3_scaled_parameter_choice p q r hq hp_ge hp_lt hr_pos
    dsimp at hchoice
    have h1 : r * (24 * (q - p) + 6 * (5 * p - 4 * q)) = 24 * r * (q - p) + 6 * r * (5 * p - 4 * q) := by ring
    rw [h1, hchoice.2.1]
    calc q * (6 * r * p)
        = p * (6 * r * q) := by ring
      _ = p * (30 * r * (q - p) + 6 * r * (5 * p - 4 * q)) := by rw [hchoice.1]
  · intro r' hrr'
    have hscale : 20 * r * (q - p) + 4 * r * (5 * p - 4 * q) <
        20 * r' * (q - p) + 4 * r' * (5 * p - 4 * q) := by
      nlinarith
    rw [macroWord_vertex_card, macroWord_vertex_card]
    exact hscale

/-- Paper target `cor:cc3endpoint` in `an earlier extended-results draft`.
This wrapper remains conditional on the unfinished graph lemmas in
`VertexExpansion.lean`. -/
theorem cc3_endpoint : CC3EndpointStatement := by
  intro n hn hn_pos
  have hCubic := alternatingWordGraph_cubic n hn_pos
  have hSnark := alternatingWordGraph_snark n hn hn_pos
  have hCC3 := alternatingWordGraph_cyclicallyExactlyThree n hn hn_pos
  have hV := alternatingWord_vertex_card n
  have hE := alternatingWord_size_of_cubic n hn_pos hCubic
  have hGirth := alternatingWordGraph_girth n hn_pos
  have hCov := alternatingWordGraph_maxCovered_three n hn hn_pos
  have hRatio : CoverageRatioEq (alternatingWordGraph n hn_pos) 4 5 := by
    obtain ⟨M0, hM0⟩ := hCov
    refine ⟨M0, ?_⟩
    rw [hM0, hE]
    omega
  exact ⟨hSnark, hCC3, hV, hE, hGirth, hCov, hRatio⟩

/-- Transport of the wrapper `CyclicallyExactly` along an equality of graphs; the decidability
instances may differ, which blocks `rw`. -/
private theorem cyclicallyExactly_of_graph_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) {k : Nat}
    (hk : SimpleGraph.CyclicallyExactly G k) : SimpleGraph.CyclicallyExactly H k := by
  subst h
  convert hk

/-- Family conclusions for `Q^(t x) N^(t y)` with `t >= 3`, conditional on the
open obligations. The arithmetic hypotheses `42x+12y = 72p` and `48x+12y = 72q`
are those of `lem:rational-dilution` for the reduced data `(48,6;12)`. -/
theorem cc4Seven_family_of_open (hQ : CC4SevenOpenQCutAdmissible)
    (hExact : CC4SevenOpenExactFour) (hLower : CC4SevenOpenUncoveredLower)
    (hAttain : CC4SevenOpenAttained) (p q x y : Nat) (hx : 0 < x)
    (hA : 42 * x + 12 * y = 72 * p) (hB : 48 * x + 12 * y = 72 * q)
    (t : Nat) (ht : 3 ≤ t) :
    IsCubic (cc4SevenFamilyGraph x y t) ∧
      CyclicallyExactly (cc4SevenFamilyGraph x y t) 4 ∧
      (cc4SevenFamilyGraph x y t).girth = 5 ∧
      CoverageRatioEq (cc4SevenFamilyGraph x y t) p q := by
  have hlen : 0 < cc4SevenWordLength x y t := by
    unfold cc4SevenWordLength
    have := Nat.mul_pos (by omega : 0 < t) hx
    omega
  have hG := cc4SevenFamilyGraph_eq x y t hlen
  have : NeZero (cc4SevenWordLength x y t) := ⟨Nat.ne_of_gt hlen⟩
  have hn : 2 ≤ cc4SevenWordLength x y t := by
    unfold cc4SevenWordLength
    have h3 : 3 * 1 ≤ t * x := Nat.mul_le_mul ht (by omega)
    omega
  have hcore := cc4Seven_transfer_core hQ hLower hAttain hn (cc4SevenWord x y t)
  have hclos := cc4Seven_closure hQ hn (cc4SevenWord x y t)
  have hex := hExact _ hn (cc4SevenWord x y t)
  rw [cc4SevenQCount_word, cc4SevenNCount_word] at hcore
  obtain ⟨_, _, hcov⟩ := hcore
  have hA' : 42 * (t * x) + 12 * (t * y) = (72 * t) * p := by
    have e : 42 * (t * x) + 12 * (t * y) = t * (42 * x + 12 * y) := by ring
    rw [e, hA]
    ring
  have hB' : 48 * (t * x) + 12 * (t * y) = (72 * t) * q := by
    have e : 48 * (t * x) + 12 * (t * y) = t * (48 * x + 12 * y) := by ring
    rw [e, hB]
    ring
  rw [hA', hB'] at hcov
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hclos.1 using 2
  · exact cyclicallyExactly_of_graph_eq hG.symm hex.1
  · rw [hG]
    exact hex.2
  · have hcov' : CoverageRatioEq (cc4SevenFamilyGraph x y t) ((72 * t) * p) ((72 * t) * q) := by
      convert hcov using 2
    exact coverageRatioEq_of_scaled _ p q (72 * t) (by omega) hcov'

/-- `thm:cc4-transfer` for the `[7/8,1)` letters, conditional on the open
obligations `CC4SevenOpen*` (see `CC4SevenEighths.lean`). -/
theorem cc4Seven_transfer_of_open (hQ : CC4SevenOpenQCutAdmissible)
    (hLower : CC4SevenOpenUncoveredLower) (hAttain : CC4SevenOpenAttained) :
    CC4SevenTransferStatement := by
  intro n _ hn W
  exact cc4Seven_transfer_core hQ hLower hAttain hn W

/-- `thm:cc4-interval`, conditional on the open obligations `CC4SevenOpen*`. -/
theorem cc4Seven_interval_of_open (hQ : CC4SevenOpenQCutAdmissible)
    (hExact : CC4SevenOpenExactFour) (hLower : CC4SevenOpenUncoveredLower)
    (hAttain : CC4SevenOpenAttained) : CC4SevenIntervalStatement := by
  intro p q hq hlower hpq
  dsimp only
  simp only [cc4Seven_dilutionActiveCount, cc4Seven_dilutionNeutralCount]
  have hx : 0 < 12 * (q - p) := by omega
  refine ⟨hx, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := cc4Seven_family_of_open hQ hExact hLower hAttain p q
    (12 * (q - p)) (48 * p - 42 * q) hx (by omega) (by omega) t ht
  refine ⟨h1, h2, h3, h4, fun t' htt' => ?_⟩
  rw [cc4SevenFamily_vertex_card, cc4SevenFamily_vertex_card]
  have hK : 0 < 32 * (12 * (q - p)) + 8 * (48 * p - 42 * q) := by omega
  exact Nat.mul_lt_mul_of_pos_right htt' hK

/-- `cor:c4endpoint`, conditional on the open obligations `CC4SevenOpen*`. -/
theorem cc4Seven_endpoint_of_open (hQ : CC4SevenOpenQCutAdmissible)
    (hExact : CC4SevenOpenExactFour) (hLower : CC4SevenOpenUncoveredLower)
    (hAttain : CC4SevenOpenAttained) : CC4SevenEndpointStatement := by
  have hn : 2 ≤ 2 := le_rfl
  have hcore := cc4Seven_transfer_core hQ hLower hAttain (n := 2) hn
    (fun _ : Fin 2 => CC4SevenLetter.Q)
  have hclos := cc4Seven_closure hQ (n := 2) hn (fun _ : Fin 2 => CC4SevenLetter.Q)
  have hex := hExact 2 hn (fun _ : Fin 2 => CC4SevenLetter.Q)
  have hQc : cc4SevenQCount (fun _ : Fin 2 => CC4SevenLetter.Q) = 2 := by decide
  have hNc : cc4SevenNCount (fun _ : Fin 2 => CC4SevenLetter.Q) = 0 := by decide
  refine ⟨hclos.1, hex.1, hex.2, ?_, ?_⟩
  · rw [cc4SevenWordVertex_card, hQc, hNc]
  · obtain ⟨_, _, hcov⟩ := hcore
    rw [hQc, hNc] at hcov
    obtain ⟨M0, hM0⟩ := hcov
    exact ⟨M0, by norm_num at hM0 ⊢; omega⟩

/-- Paper target `thm:cc5interval`. Proved from the `cc5DilutionGraph` lemmas;
the proof uses only the standard axioms. -/
theorem cc5_interval : CC5IntervalStatement := by
  intro p q hq hlower hpq
  dsimp only
  have hx : 0 < dilutionActiveCount cc5DilutionData p q := by
    dsimp only [dilutionActiveCount, cc5_dilutionActiveCount]
    exact Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hpq)
  refine ⟨hx, 2, fun t htT => ?_⟩
  have ht : 0 < t := by omega
  -- `t >= 2` and `x >= 1` give `8 <= 4*t*x` (needed by the cut-shore lemma)
  have hbig : 8 ≤ 4 * t * dilutionActiveCount cc5DilutionData p q +
      2 * t * dilutionNeutralCount cc5DilutionData p q := by
    have hm : 2 * 1 ≤ t * dilutionActiveCount cc5DilutionData p q :=
      Nat.mul_le_mul htT (by omega)
    nlinarith [hm, Nat.zero_le (t * dilutionNeutralCount cc5DilutionData p q)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  . exact cc5DilutionGraph_cubic _ _ t hx ht
  . exact cc5DilutionGraph_cyclicallyExactly _ _ t hx ht hbig
  . exact cc5DilutionGraph_girth _ _ t hx ht
  . exact cc5DilutionGraph_coverageRatio p q t ht hpq hlower
  . intro t' htt'
    exact cc5DilutionGraph_vertex_card_strictMono _ _ t t' hx htt'

/-- Paper target `thm:k3_base` in `an earlier extended-results draft`.
Assembled from the `petersenExpansion_*` lemmas; the finite coverage parts are
checked by `decide +kernel` (`\leanproved`). -/
theorem petersen_vertex_expansion : PetersenVertexExpansionStatement := by
  intro V_H _ _ H _ hC hConn hCol S pi
  refine ⟨⟨petersenExpansion_cubic H hC S pi, petersenExpansion_cc3 H hConn S pi,
    petersenExpansion_size H hC S pi⟩, ⟨?_, ?_⟩, ?_⟩
  · intro ha
    exact petersenExpansion_cc3_exact H hC hConn S pi ha
  · exact petersenExpansion_lower_bound H hC hCol S pi
  · intro ha
    exact petersenExpansion_single_copy_exact H hC hCol S pi ha

/-- Proved paper theorem: Theorem thm:cc6lower in an earlier extended-results draft. -/
theorem odd_cyclic_cut_hierarchy
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Nat) :
    OddCyclicCutHierarchyStatement G r := by
  intro hr hC hB hCyc
  have hH := hierarchyBoundaryCondition_of_cyclicOddCutAtLeast G r hr hC hCyc
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  obtain ⟨M1, hM1_3⟩ := kkn_first_matching G hC hOdd
  obtain ⟨M2, M3, h_pair, h_triple⟩ :=
    hierarchy_three_matchings G r hr hC hOdd hH M1 hM1_3
  refine ⟨M1, M2, M3, ?_, ?_⟩
  · simpa [matchingUnionCard] using h_pair
  · simpa [covered3Card, pow_two, Nat.mul_assoc] using h_triple

/-- Proved paper corollary: Corollary `cor:cyclicconnectivitylower` in
`an earlier extended-results draft`. -/
theorem cyclic_connectivity_lower_bound_statement
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Nat) :
    CyclicConnectivityLowerBoundStatement G c := by
  intro hc hC hB hConn
  exact cyclic_connectivity_lower_bound G c hc hC hB hConn

/-- Proved paper corollary: Corollary cor:evencyclepacking in an earlier extended-results draft. -/
theorem near_spanning_even_cycle_packing
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Nat) :
    NearSpanningEvenCyclePackingStatement G r := by
  intro hr hC hB hCyc
  have hH := hierarchyBoundaryCondition_of_cyclicOddCutAtLeast G r hr hC hCyc
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  obtain ⟨M1, hM1_3⟩ := kkn_first_matching G hC hOdd
  obtain ⟨M2, h_pair, _, _⟩ := hierarchy_two_matchings G r hr hC hOdd hH M1 hM1_3
  let C := evenCyclePackingOfMatchings G M1 M2
  refine ⟨M1, M2, C, rfl, ?_⟩
  exact hierarchy_cycle_packing G r hC M1 M2 h_pair

/-- Proved internal companion theorem; see the relocation inventory in
`extended_results.md`. -/
theorem petersen_weighted_quelling :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      PetersenWeightedQuellingStatement G := by
  intro V _ _ G _ phi i
  exact petersen_in_quelling_polytope G phi i

/-- Proved paper theorem: Theorem thm:commonseven in an earlier extended-results draft. -/
theorem common_seven_criterion :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      CommonSevenCriterionStatement G := by
  intro V _ _ G _ hC hB
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  obtain ⟨M1, M2, h_KKN, hM1_3, hM2_3, hM2_5⟩ := kkn_pair G hC hOdd
  refine ⟨M1, M2, h_KKN, hM1_3, hM2_3, hM2_5, ?_⟩
  intro h_no7
  obtain ⟨M3, hM3⟩ := commonSeven_sevenNinths G hC hOdd M1 M2 h_KKN hM1_3 hM2_3 hM2_5 h_no7
  exact ⟨M3, hM3⟩

/-- Proved paper theorem: Theorem thm:fewseven in an earlier extended-results draft. -/
theorem few_full_seven_cuts :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      FewFullSevenCutsStatement G := by
  intro V _ _ G _ hC hB M1 h3_1 b hb
  have h_cov := few_seven_canonical_bound G hC hB M1 h3_1 hb
  obtain ⟨M2, M3, hM23⟩ := h_cov
  exact ⟨M2, M3, hM23⟩

/-! ### Easy paper-facing wrappers for completed lower bounds -/

/-- `cor:order68` in `an earlier extended-results draft`: every bridgeless cubic graph of
order at most 68 satisfies `m_3(G) >= 7/9`. -/
def Order68SevenNinthsStatement (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → SimpleGraph.HasNoBridge G → Fintype.card V ≤ 68 →
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      9 * covered3Card G M1 M2 M3 ≥ 7 * G.edgeFinset.card

/-- Paper target `cor:order68` in `an earlier extended-results draft`. -/
theorem order_68_seven_ninths_statement (G : SimpleGraph V) [DecidableRel G.Adj] :
    Order68SevenNinthsStatement G := by
  intro hC hB hn
  exact order_68_bridgeless_seven_ninths G hC hB hn

/-- `thm:smallcc6` in `an earlier extended-results draft`: a cyclically 6-connected
bridgeless cubic graph of order at most 124 satisfies `m_3(G) >= 61/77`. -/
def CyclicallySixOrder124Statement (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  CyclicallyAtLeast G 6 → IsCubic G → SimpleGraph.HasNoBridge G → Fintype.card V ≤ 124 →
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      77 * covered3Card G M1 M2 M3 ≥ 61 * G.edgeFinset.card

/-- Paper target `thm:smallcc6` in `an earlier extended-results draft`. -/
theorem cyclically_six_order_124_statement (G : SimpleGraph V) [DecidableRel G.Adj] :
    CyclicallySixOrder124Statement G := by
  intro hConn hC hB hOrder
  exact cyclically_six_order_124_sixty_one_seventy_sevenths G hC hB hConn hOrder

/-- `cor:oddnessdensity` in `an earlier extended-results draft`: under the hypotheses of the
odd cyclic-cut hierarchy, the actual `gamma_2`, flow-resistance, and oddness
obey the displayed density bounds. -/
def OddnessDensityStatement (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)] (r : Nat) : Prop :=
  2 ≤ r → IsCubic G → SimpleGraph.HasNoBridge G → CyclicOddCutAtLeast G r →
    2 * (2 * r + 1) * gammaTwo G ≤ Fintype.card V ∧
      2 * (2 * r + 1) * flowResistance G ≤ Fintype.card V ∧
      (2 * r + 1) * oddness G ≤ Fintype.card V

/-- Paper target `cor:oddnessdensity` in `an earlier extended-results draft`. -/
theorem oddness_density_statement (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)] (r : Nat) :
    OddnessDensityStatement G r := by
  intro hr hC hB hCyc
  have hGamma := oddCyclicCutAtLeast_gammaTwo_bound G r hr hC hB hCyc
  exact ⟨hGamma,
    (Nat.mul_le_mul_left (2 * (2 * r + 1)) (flowResistance_le_gammaTwo G hC)).trans hGamma,
    oddCyclicCutAtLeast_oddness_bound G r hr hC hB hCyc⟩

/-- `lem:neartightavoidance` in `an earlier extended-results draft`: near-tight odd-cut
avoidance with a cost bound for rational perfect-matching distributions. -/
def NearTightCutAvoidanceStatement (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (w : Sym2 V → ℚ) (D : Cubic.Matching.RationalPMDistribution G w) (cuts : Finset (Finset (Sym2 V))),
    (∀ K ∈ cuts, K ⊆ G.edgeFinset) → ∀ s : Finset (Sym2 V) → ℚ,
    (∀ K ∈ cuts, s K > 1) →
    (∀ K ∈ cuts, ∀ M : Cubic.Matching.PerfectMatchingEdges G, ((M.val ∩ K).card : ℚ) ≥ 1) →
    ∀ Theta : ℚ, Theta = ∑ K ∈ cuts, ((∑ e ∈ K, w e) - 1) / (s K - 1) → Theta < 1 →
    ∀ c : Sym2 V → ℚ, (∀ e ∈ G.edgeFinset, 0 ≤ c e) →
    ∃ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M > 0 ∧
      (∀ K ∈ cuts, ((M.val ∩ K).card : ℚ) < s K) ∧
      (1 - Theta) * (∑ e ∈ M.val, c e) ≤ ∑ e ∈ G.edgeFinset, c e * w e

/-- Paper target `lem:neartightavoidance` in `an earlier extended-results draft`. -/
theorem near_tight_cut_avoidance_statement :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      NearTightCutAvoidanceStatement G := by
  intro V _ _ G _
  unfold NearTightCutAvoidanceStatement
  intro w D cuts h_cuts_sub s hs h_cuts_ge1 Theta hTheta hTheta_lt c hc_nonneg
  exact near_tight_cut_avoidance G w D cuts h_cuts_sub s hs h_cuts_ge1 Theta
    hTheta hTheta_lt c hc_nonneg

/-- `prop:fourcoverfivesixths` in `an earlier extended-results draft`: a four-cover of a
cubic graph has no edge in three of the matchings, yields a Fan-Raspaud
triple, some three of the four cover at least `5/6` of the edges, and
`m_3(G) >= 5/6`. -/
def FourCoverFiveSixthsStatement (G : SimpleGraph V) [DecidableRel G.Adj]
    : Prop :=
  IsCubic G → ∀ F : MatchingFamily G 4, familyUnion G 4 F = G.edgeFinset →
    (∀ e : Sym2 V, edgeDepth G 4 F e ≤ 2) ∧
    (∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G, M1.val ∩ M2.val ∩ M3.val = ∅) ∧
    (∃ j : Fin 4, 6 * coveredBy G 3 (deleteMatching G F j) ≥ 5 * G.edgeFinset.card) ∧
    6 * maxCovered G 3 ≥ 5 * G.edgeFinset.card

/-- Paper target `prop:fourcoverfivesixths` in `an earlier extended-results draft`. -/
theorem four_cover_five_sixths_statement (G : SimpleGraph V) [DecidableRel G.Adj]
    :
    FourCoverFiveSixthsStatement G := by
  intro hC F h_cov
  have hDepth : ∀ e : Sym2 V, edgeDepth G 4 F e ≤ 2 :=
    edgeDepth_le_two_of_four_cover G hC F h_cov
  refine ⟨hDepth, ?_, ?_, ?_⟩
  · refine ⟨F 0, F 1, F 2, ?_⟩
    ext e
    simp only [mem_inter]
    refine ⟨fun h => ?_, ?_⟩
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have h2e : edgeDepth G 4 F e ≤ 2 := hDepth e
    have hdepth : 3 ≤ edgeDepth G 4 F e := by
      dsimp [edgeDepth]
      have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆
          Finset.univ.filter (fun j : Fin 4 => e ∈ (F j).val) := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h0
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h1
        exact Finset.mem_singleton.mp hj ▸ h2
      have hcard := card_le_card hsub
      simp at hcard
      exact hcard
    exact absurd hdepth (by omega)
    · intro h
      have hempty : False := by simp at h
      exact hempty.elim
  · exact four_cover_triple_coverage_exact G hC F h_cov
  · exact esperet_mazzuoccolo_four_cover G hC F h_cov

/-- The displayed five-cover depth inequality `eq:fivecover` in
`an earlier extended-results draft`: `m_3(G) >= 4/5 - rho/15` in natural-number form. -/
def FiveCoverDepthBoundStatement (G : SimpleGraph V) [DecidableRel G.Adj]
    : Prop :=
  IsCubic G → ∀ F : MatchingFamily G 5, familyUnion G 5 F = G.edgeFinset →
    15 * Fintype.card V * maxCovered G 3 ≥
      (12 * Fintype.card V - countTypeRVertices G F) * G.edgeFinset.card

/-- Paper target: the displayed five-cover depth inequality in
`an earlier extended-results draft`. -/
theorem five_cover_depth_bound_statement (G : SimpleGraph V) [DecidableRel G.Adj]
    :
    FiveCoverDepthBoundStatement G := by
  intro hC F h_cov
  exact five_cover_depth_bound_exact G hC F h_cov

/-- `prop:overlaptwelve` in `an earlier extended-results draft`: the two-matching gateway to
`7/9`. -/
def TwoMatchingGatewayStatement (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → SimpleGraph.HasNoBridge G → ∀ M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
    (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 →
      crossingCard G M1.val X = 1) →
    (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 →
      crossingCard G M2.val X = 1) →
    (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 → SimpleGraph.edgeBoundary G X ⊆ M1.val →
      crossingCard G M2.val X = 1) →
    12 * matchingInterCard G M1 M2 ≤ Fintype.card V →
    ∃ M3 : Cubic.Matching.PerfectMatchingEdges G,
      9 * covered3Card G M1 M2 M3 ≥ 7 * G.edgeFinset.card

/-- Paper target `prop:overlaptwelve` in `an earlier extended-results draft`. -/
theorem two_matching_gateway_statement (G : SimpleGraph V) [DecidableRel G.Adj] :
    TwoMatchingGatewayStatement G := by
  intro hC hB M1 M2 hM1_3 hM2_3 hM2_5 h_overlap
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  exact two_matching_gateway_seven_ninths G hC hOdd M1 M2 hM1_3 hM2_3 hM2_5 h_overlap

/-- `prop:fivecoverreplacement` in `an earlier extended-results draft`: the replacement
identity (R5) and the minimality inequality (O5) for five-covers. -/
def FiveCoverReplacementStatement (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → ∀ F : MatchingFamily G 5, familyUnion G 5 F = G.edgeFinset →
    ∀ i : Fin 5, ∀ N : Cubic.Matching.PerfectMatchingEdges G, fiveCoverUnique G F i ⊆ N.val →
      familyUnion G 5 (Function.update F i N) = G.edgeFinset ∧
        ((depthEdgeSet G 5 (Function.update F i N) 3).card +
            (fiveCoverDeepIn G F i).card =
          (depthEdgeSet G 5 F 3).card +
            (N.val ∩ (fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i)).card) ∧
        ((depthEdgeSet G 5 (Function.update F i N) 3).card ≥
            (depthEdgeSet G 5 F 3).card →
          (N.val ∩ (fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i)).card ≥
            (fiveCoverDeepIn G F i).card)

/-- Paper target `prop:fivecoverreplacement` in `an earlier extended-results draft`. -/
theorem five_cover_replacement_statement (G : SimpleGraph V) [DecidableRel G.Adj] :
    FiveCoverReplacementStatement G := by
  intro hC F h_cov i N hN
  refine ⟨familyUnion_update_of_unique_subset G F h_cov i N hN,
    five_cover_replacement_identity G hC F h_cov i N hN, fun hmin => ?_⟩
  have h_id := five_cover_replacement_identity G hC F h_cov i N hN
  omega


/-- Remark after `thm:commonseven` in `an earlier extended-results draft`: the four membership-class
weights `α, β, 1-α-β, 1-2α` on a pair of matchings `M1, M2`. If this weighting gives weight
at least one to a `5`-cut with signature `(5,1)` and to a `5`-cut with signature `(3,5)`,
then `α ≤ 4/9`. -/
def FourClassAlphaStatement (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (M1 M2 : Finset (Sym2 V)) (α β : ℚ) (X51 X35 : Finset V),
    (SimpleGraph.edgeBoundary G X51).card = 5 → crossingCard G M1 X51 = 5 →
    crossingCard G M2 X51 = 1 →
    1 ≤ ∑ e ∈ SimpleGraph.edgeBoundary G X51, fourClassWeight G M1 M2 α β e →
    (SimpleGraph.edgeBoundary G X35).card = 5 → crossingCard G M1 X35 = 3 →
    crossingCard G M2 X35 = 5 →
    1 ≤ ∑ e ∈ SimpleGraph.edgeBoundary G X35, fourClassWeight G M1 M2 α β e →
    α ≤ 4 / 9

/-- Proved paper remark: the four-class coefficient is at most `4/9`
(`four_class_alpha_le_four_ninths`). -/
theorem four_class_alpha_statement :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      FourClassAlphaStatement G := by
  intro V _ _ G _
  exact fun M1 M2 α β X51 X35 h51k h51a h51b h51w h35k h35a h35b h35w =>
    four_class_alpha_le_four_ninths G M1 M2 α β X51 X35 h51k h51a h51b h51w
      h35k h35a h35b h35w

end SnarkBounds
