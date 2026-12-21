module

public import SnarkBounds.Hierarchy
public import SnarkBounds.MatchingFamilies
public import SnarkBounds.HigherConnectivity
public import SnarkBounds.Conjectures
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


namespace SnarkBounds

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Work Package 4: Cycle packing, uncolourability measures, oddness, and resistance (cor:oddnessdensity).

/-- The finite set of all intersection sizes of pairs of perfect matchings. -/
noncomputable def matchingIntersectionCards
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset ℕ :=
  (Finset.univ : Finset (Cubic.Matching.PerfectMatchingEdges G × Cubic.Matching.PerfectMatchingEdges G)).image
    (fun p => matchingInterCard G p.1 p.2)

lemma matchingIntersectionCards_nonempty
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)] :
    (matchingIntersectionCards G).Nonempty := by
  classical
  obtain ⟨M⟩ := (inferInstance : Nonempty (Cubic.Matching.PerfectMatchingEdges G))
  refine ⟨matchingInterCard G M M, ?_⟩
  simp [matchingIntersectionCards]

/-- `gammaTwo G` is the actual minimum intersection size of two perfect
matchings of `G`. -/
noncomputable def gammaTwo
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)] : ℕ :=
  (matchingIntersectionCards G).min' (matchingIntersectionCards_nonempty G)

theorem gammaTwo_le_matchingInterCard
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)] (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    gammaTwo G ≤ matchingInterCard G M1 M2 := by
  classical
  apply Finset.min'_le
  simp [matchingIntersectionCards]

theorem gammaTwo_attained
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)] :
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
      matchingInterCard G M1 M2 = gammaTwo G := by
  classical
  have hmem := Finset.min'_mem (matchingIntersectionCards G)
    (matchingIntersectionCards_nonempty G)
  simp only [matchingIntersectionCards, Finset.mem_image, Finset.mem_univ,
    true_and] at hmem
  obtain ⟨p, hp⟩ := hmem
  exact ⟨p.1, p.2, by simpa [gammaTwo, matchingIntersectionCards] using hp⟩

/-- The complement of a perfect matching in a cubic graph is an actual
spanning 2-factor. -/
theorem complement_perfectMatching_isTwoFactor
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (M : Cubic.Matching.PerfectMatchingEdges G) :
    IsTwoFactor G (G.edgeFinset \ M.val) := by
  classical
  refine ⟨Finset.sdiff_subset, ?_⟩
  intro v
  have hFilter :
      G.edgeFinset.filter
          (fun e => v ∈ e ∧ e ∈ G.edgeFinset \ M.val) =
        SimpleGraph.incident G v \ M.val := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff, SimpleGraph.incident]
    constructor
    · rintro ⟨heG, hv, _heG, heM⟩
      exact ⟨⟨heG, hv⟩, heM⟩
    · rintro ⟨⟨heG, hv⟩, heM⟩
      exact ⟨heG, hv, heG, heM⟩
  rw [hFilter]
  have hIncident : (SimpleGraph.incident G v).card = 3 := hC v
  have hMatching : (SimpleGraph.incident G v ∩ M.val).card = 1 := by
    have hM := M.property.2 v
    rw [show SimpleGraph.incident G v ∩ M.val =
        M.val.filter (fun e => v ∈ e) by
      ext e
      simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.incident]
      constructor
      · rintro ⟨⟨_heG, hv⟩, heM⟩
        exact ⟨heM, hv⟩
      · rintro ⟨heM, hv⟩
        exact ⟨⟨M.property.1 heM, hv⟩, heM⟩]
    exact hM
  have hCard := Finset.card_sdiff_add_card_inter (SimpleGraph.incident G v) M.val
  rw [hIncident, hMatching] at hCard
  omega

/-- Vertices incident with an edge common to two perfect matchings. -/
def matchingIntersectionEndpoints
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) : Finset V :=
  Finset.univ.filter (fun v =>
    ∃ e ∈ M1.val ∩ M2.val, v ∈ e)

/-- Common edges form a matching, so their endpoint set has twice as many
vertices as edges. -/
theorem matchingIntersectionEndpoints_card
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    (matchingIntersectionEndpoints G M1 M2).card =
      2 * matchingInterCard G M1 M2 := by
  classical
  let I := M1.val ∩ M2.val
  have hEach : ∀ v : V,
      (I.filter (fun e => v ∈ e)).card =
        if v ∈ matchingIntersectionEndpoints G M1 M2 then 1 else 0 := by
    intro v
    by_cases hv : v ∈ matchingIntersectionEndpoints G M1 M2
    · rw [ite_eq_left hv]
      simp only [matchingIntersectionEndpoints, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv
      obtain ⟨e, heI, hve⟩ := hv
      have hPos : 0 < (I.filter (fun e => v ∈ e)).card := by
        exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heI, hve⟩⟩
      have hSub : I.filter (fun e => v ∈ e) ⊆
          M1.val.filter (fun e => v ∈ e) := by
        intro f hf
        have hf' := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hf'.1).1, hf'.2⟩
      have hLe : (I.filter (fun e => v ∈ e)).card ≤ 1 := by
        have := Finset.card_le_card hSub
        rw [M1.property.2 v] at this
        exact this
      omega
    · rw [ite_eq_right hv]
      apply Finset.card_eq_zero.mpr
      by_contra hNonempty
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hNonempty
      apply hv
      have he' := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, he'.1, he'.2⟩⟩
  have hDouble :
      (∑ v : V, (I.filter (fun e => v ∈ e)).card) = 2 * I.card := by
    have hRewrite :
        (∑ v : V, (I.filter (fun e => v ∈ e)).card) =
          ∑ v : V, ∑ e ∈ I, if v ∈ e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _hv
      exact filter_card_eq_sum_ite I (fun e => v ∈ e)
    rw [hRewrite, Finset.sum_comm]
    have hEdge : ∀ e ∈ I,
        (∑ v : V, if v ∈ e then 1 else 0) = 2 := by
      intro e he
      have heG : e ∈ G.edgeFinset :=
        M1.property.1 (Finset.mem_inter.mp he).1
      rw [SimpleGraph.mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | h x y =>
        have hxy : x ≠ y := by
          intro hEq
          subst y
          exact heG.ne rfl
        rw [← filter_card_eq_sum_ite Finset.univ,
          show Finset.univ.filter (fun v : V => v ∈ s(x, y)) = {x, y} by
            ext v
            simp [Sym2.mem_iff],
          Finset.card_pair hxy]
    calc
      (∑ x ∈ I, ∑ v : V, if v ∈ x then 1 else 0) =
          ∑ x ∈ I, 2 := Finset.sum_congr rfl hEdge
      _ = 2 * I.card := by simp [mul_comm]
  calc
    (matchingIntersectionEndpoints G M1 M2).card =
        ∑ v : V, if v ∈ matchingIntersectionEndpoints G M1 M2 then 1 else 0 := by
          rw [← filter_card_eq_sum_ite Finset.univ,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ v : V, (I.filter (fun e => v ∈ e)).card := by
          apply Finset.sum_congr rfl
          intro v _hv
          rw [hEach]
    _ = 2 * I.card := hDouble
    _ = 2 * matchingInterCard G M1 M2 := by
          rfl

/-- Every odd component of the complementary 2-factor of `M1` supplies a
distinct endpoint of an edge in `M1 ∩ M2`. -/
theorem oddComponentCount_complement_le_two_intersection
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    oddComponentCount (G.edgeFinset \ M1.val) ≤
      2 * matchingInterCard G M1 M2 := by
  classical
  let F := G.edgeFinset \ M1.val
  let H := twoFactorGraph F
  let O : Finset H.ConnectedComponent :=
    Finset.univ.filter (fun C => Odd C.supp.ncard)
  let W := matchingIntersectionEndpoints G M1 M2
  let OddC := {C : H.ConnectedComponent // C ∈ O}
  let CommonV := {v : V // v ∈ W}
  have hSelect : ∀ C : OddC,
      ∃ v : V, v ∈ W ∧ v ∈ C.val.supp := by
    intro C
    have hOdd : Odd C.val.supp.ncard := by
      exact (Finset.mem_filter.mp C.property).2
    let X : Finset V := C.val.supp.toFinset
    have hOddX : Odd X.card := by
      have hCard : C.val.supp.ncard = X.card := by
        simpa [X] using Set.ncard_eq_toFinset_card C.val.supp
      rw [← hCard]
      exact hOdd
    have hCrossPos := crossingCard_pos_of_odd G M2 X hOddX
    obtain ⟨e, he⟩ := Finset.card_pos.mp hCrossPos
    have heM2 : e ∈ M2.val := (Finset.mem_inter.mp he).1
    have heBoundary : e ∈ SimpleGraph.edgeBoundary G X := (Finset.mem_inter.mp he).2
    simp only [SimpleGraph.edgeBoundary, Finset.mem_filter] at heBoundary
    obtain ⟨heG, u, huX, w, hwX, heEq⟩ := heBoundary
    subst e
    have heM1 : s(u, w) ∈ M1.val := by
      by_cases heM1 : s(u, w) ∈ M1.val
      · exact heM1
      · exfalso
        have heF : s(u, w) ∈ F := by
          exact Finset.mem_sdiff.mpr ⟨heG, heM1⟩
        have huw : u ≠ w := by
          rw [SimpleGraph.mem_edgeFinset] at heG
          exact heG.ne
        have hAdj : H.Adj u w := by
          change s(u, w) ∈ (F : Set (Sym2 V)) ∧ u ≠ w
          exact ⟨heF, huw⟩
        have huSupp : u ∈ C.val.supp := by
          simpa [X] using huX
        have hwSupp : w ∈ C.val.supp :=
          (C.val.mem_supp_congr_adj hAdj).mp huSupp
        exact hwX (by simpa [X] using hwSupp)
    refine ⟨u, ?_, by simpa [X] using huX⟩
    simp only [W, matchingIntersectionEndpoints, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨s(u, w), Finset.mem_inter.mpr ⟨heM1, heM2⟩, by simp⟩
  choose selected hSelectedW hSelectedSupp using hSelect
  let f : OddC → CommonV := fun C => ⟨selected C, hSelectedW C⟩
  have hfInjective : Function.Injective f := by
    intro C D hEq
    have hVertex : selected C = selected D := congrArg Subtype.val hEq
    apply Subtype.ext
    apply SimpleGraph.ConnectedComponent.eq_of_common_vertex
      (hSelectedSupp C)
    simpa [hVertex] using hSelectedSupp D
  have hCard := Fintype.card_le_of_injective f hfInjective
  have hOW : O.card ≤ W.card := by
    simpa [OddC, CommonV] using hCard
  rw [matchingIntersectionEndpoints_card G M1 M2] at hOW
  simpa [oddComponentCount, F, H, O] using hOW

/-- Oddness as the minimum number of odd connected components among actual
spanning 2-factors.  It is zero when no spanning 2-factor exists. -/
noncomputable def oddness
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {k : ℕ | ∃ F : Finset (Sym2 V),
    IsTwoFactor G F ∧ oddComponentCount F = k}

theorem oddness_le_oddComponentCount
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (hF : IsTwoFactor G F) :
    oddness G ≤ oddComponentCount F := by
  apply Nat.sInf_le
  exact ⟨F, hF, rfl⟩

theorem oddness_attained
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hExists : ∃ F : Finset (Sym2 V), IsTwoFactor G F) :
    ∃ F : Finset (Sym2 V),
      IsTwoFactor G F ∧ oddComponentCount F = oddness G := by
  have hNonempty :
      {k : ℕ | ∃ F : Finset (Sym2 V),
        IsTwoFactor G F ∧ oddComponentCount F = k}.Nonempty := by
    obtain ⟨F, hF⟩ := hExists
    exact ⟨oddComponentCount F, F, hF, rfl⟩
  simpa [oddness] using Nat.sInf_mem hNonempty

/-- The standard relation `omega(G) ≤ 2 gammaTwo(G)`, proved here using an
actual complementary 2-factor and its connected components. -/
theorem oddness_le_two_gammaTwo
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)] (hC : IsCubic G) :
    oddness G ≤ 2 * gammaTwo G := by
  obtain ⟨M1, M2, hAttain⟩ := gammaTwo_attained G
  have hFactor := complement_perfectMatching_isTwoFactor G hC M1
  calc
    oddness G ≤ oddComponentCount (G.edgeFinset \ M1.val) :=
      oddness_le_oddComponentCount G _ hFactor
    _ ≤ 2 * matchingInterCard G M1 M2 :=
      oddComponentCount_complement_le_two_intersection G M1 M2
    _ = 2 * gammaTwo G := by rw [hAttain]

/-- An edge set is a binary circulation when it is contained in the graph and
has even incidence at every vertex.  This is the conservation law for a flow
with values in `ZMod 2`. -/
def IsBinaryCirculation
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) : Prop :=
  S ⊆ G.edgeFinset ∧
    ∀ v : V, Even (S.filter (fun e => v ∈ e)).card

/-- A flow over the Klein four group, represented by its two binary
coordinates.  Orientation signs are immaterial because every element has
order two. -/
structure FourFlow
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  first : Finset (Sym2 V)
  second : Finset (Sym2 V)
  first_conservation : IsBinaryCirculation G first
  second_conservation : IsBinaryCirculation G second

/-- The support of a Klein-four flow consists of the edges on which at least
one coordinate is nonzero. -/
def FourFlow.support
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (phi : FourFlow G) : Finset (Sym2 V) :=
  phi.first ∪ phi.second

/-- Edges on which a four-flow is zero. -/
def FourFlow.unsupported
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : FourFlow G) : Finset (Sym2 V) :=
  G.edgeFinset \ phi.support

/-- Flow resistance is the minimum number of unsupported edges of an actual
Klein-four flow. -/
noncomputable def flowResistance
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {k : ℕ | ∃ phi : FourFlow G, (phi.unsupported G).card = k}

theorem flowResistance_le_unsupported_card
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (phi : FourFlow G) :
    flowResistance G ≤ (phi.unsupported G).card := by
  apply Nat.sInf_le
  exact ⟨phi, rfl⟩

/-- The complementary 2-factor of a perfect matching is a binary
circulation. -/
theorem complement_perfectMatching_isBinaryCirculation
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (M : Cubic.Matching.PerfectMatchingEdges G) :
    IsBinaryCirculation G (G.edgeFinset \ M.val) := by
  have hFactor := complement_perfectMatching_isTwoFactor G hC M
  refine ⟨hFactor.1, ?_⟩
  intro v
  have hDegree := hFactor.2 v
  have hFilter :
      (G.edgeFinset \ M.val).filter (fun e => v ∈ e) =
        G.edgeFinset.filter
          (fun e => v ∈ e ∧ e ∈ G.edgeFinset \ M.val) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨heG, heM⟩, hve⟩
      exact ⟨heG, hve, heG, heM⟩
    · rintro ⟨heG, hve, _heG, heM⟩
      exact ⟨⟨heG, heM⟩, hve⟩
  rw [hFilter, hDegree]
  exact even_two

/-- The Klein-four flow obtained from two perfect matchings uses the two
complementary 2-factors as its coordinates. -/
def matchingPairFourFlow
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) : FourFlow G where
  first := G.edgeFinset \ M1.val
  second := G.edgeFinset \ M2.val
  first_conservation := complement_perfectMatching_isBinaryCirculation G hC M1
  second_conservation := complement_perfectMatching_isBinaryCirculation G hC M2

/-- The unsupported edges of the flow from a matching pair are exactly the
edges common to the two matchings. -/
theorem matchingPairFourFlow_unsupported
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    (matchingPairFourFlow G hC M1 M2).unsupported G =
      M1.val ∩ M2.val := by
  ext e
  simp only [FourFlow.unsupported, FourFlow.support, matchingPairFourFlow,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
  constructor
  · rintro ⟨heG, hNot⟩
    have hFirst : ¬(e ∈ G.edgeFinset ∧ e ∉ M1.val) :=
      fun he => hNot (Or.inl he)
    have hSecond : ¬(e ∈ G.edgeFinset ∧ e ∉ M2.val) :=
      fun he => hNot (Or.inr he)
    have heM1 : e ∈ M1.val := by
      by_cases heM1 : e ∈ M1.val
      · exact heM1
      · exfalso
        exact hFirst ⟨heG, heM1⟩
    have heM2 : e ∈ M2.val := by
      by_cases heM2 : e ∈ M2.val
      · exact heM2
      · exfalso
        exact hSecond ⟨heG, heM2⟩
    exact ⟨heM1, heM2⟩
  · rintro ⟨heM1, heM2⟩
    have heG := M1.property.1 heM1
    refine ⟨heG, ?_⟩
    intro heUnion
    rcases heUnion with heFirst | heSecond
    · exact heFirst.2 heM1
    · exact heSecond.2 heM2

/-- The standard relation `flowResistance(G) ≤ gammaTwo(G)`, witnessed by
the actual Klein-four flow constructed from an attaining matching pair. -/
theorem flowResistance_le_gammaTwo
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)] (hC : IsCubic G) :
    flowResistance G ≤ gammaTwo G := by
  obtain ⟨M1, M2, hAttain⟩ := gammaTwo_attained G
  have hFlow := flowResistance_le_unsupported_card G
    (matchingPairFourFlow G hC M1 M2)
  rw [matchingPairFourFlow_unsupported G hC M1 M2] at hFlow
  change (M1.val ∩ M2.val).card = gammaTwo G at hAttain
  exact hFlow.trans_eq hAttain

/-- The hierarchy-selected pair has intersection density at most
`1 / (2 * (2*r+1))`, expressed integrally. -/
theorem higher_even_connectivity_gammaTwo_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)]
    (hr : 2 ≤ r) (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hConn : SimpleGraph.CyclicallyAtLeast G (2 * r)) :
    2 * (2 * r + 1) * gammaTwo G ≤ Fintype.card V := by
  obtain ⟨M1, M2, _M3, hPair, _hTriple⟩ :=
    higher_even_connectivity_matching_bounds G r hr hC hB hConn
  have hSelected :
      2 * (2 * r + 1) * matchingInterCard G M1 M2 ≤
        Fintype.card V := by
    exact hierarchy_intersection_arithmetic r (Fintype.card V)
      G.edgeFinset.card (matchingUnionCard G M1 M2)
      (matchingInterCard G M1 M2) (cubic_edge_count G hC)
      (union_inter_card G M1 M2) hPair
  have hMin := gammaTwo_le_matchingInterCard G M1 M2
  exact (Nat.mul_le_mul_left (2 * (2 * r + 1)) hMin).trans hSelected

/-- The same actual `gammaTwo` density conclusion under the paper's weaker
odd cyclic-cut hypothesis. -/
theorem oddCyclicCutAtLeast_gammaTwo_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)]
    (hr : 2 ≤ r) (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hCyc : CyclicOddCutAtLeast G r) :
    2 * (2 * r + 1) * gammaTwo G ≤ Fintype.card V := by
  have hH := hierarchyBoundaryCondition_of_cyclicOddCutAtLeast G r hr hC hCyc
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  obtain ⟨M1, hM1Three⟩ := kkn_first_matching G hC hOdd
  obtain ⟨M2, hPair, _hM2Three, _hLong⟩ :=
    hierarchy_two_matchings G r hr hC hOdd hH M1 hM1Three
  have hSelected :
      2 * (2 * r + 1) * matchingInterCard G M1 M2 ≤
        Fintype.card V := by
    exact hierarchy_intersection_arithmetic r (Fintype.card V)
      G.edgeFinset.card (matchingUnionCard G M1 M2)
      (matchingInterCard G M1 M2) (cubic_edge_count G hC)
      (union_inter_card G M1 M2) hPair
  have hMin := gammaTwo_le_matchingInterCard G M1 M2
  exact (Nat.mul_le_mul_left (2 * (2 * r + 1)) hMin).trans hSelected

/-- Actual oddness density under the paper's odd cyclic-cut hierarchy. -/
theorem oddCyclicCutAtLeast_oddness_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)]
    (hr : 2 ≤ r) (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hCyc : CyclicOddCutAtLeast G r) :
    (2 * r + 1) * oddness G ≤ Fintype.card V := by
  calc
    (2 * r + 1) * oddness G ≤
        (2 * r + 1) * (2 * gammaTwo G) :=
      Nat.mul_le_mul_left _ (oddness_le_two_gammaTwo G hC)
    _ = 2 * (2 * r + 1) * gammaTwo G := by ring
    _ ≤ Fintype.card V :=
      oddCyclicCutAtLeast_gammaTwo_bound G r hr hC hB hCyc

/-- Actual `gammaTwo`, flow-resistance, and oddness densities for cyclic
connectivity `2*r`. -/
theorem higher_even_connectivity_uncolourability_densities
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)]
    (hr : 2 ≤ r) (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hConn : SimpleGraph.CyclicallyAtLeast G (2 * r)) :
    2 * (2 * r + 1) * gammaTwo G ≤ Fintype.card V ∧
      2 * (2 * r + 1) * flowResistance G ≤ Fintype.card V ∧
      (2 * r + 1) * oddness G ≤ Fintype.card V := by
  have hGamma := higher_even_connectivity_gammaTwo_bound G r hr hC hB hConn
  refine ⟨hGamma, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left (2 * (2 * r + 1))
      (flowResistance_le_gammaTwo G hC)).trans hGamma
  · calc
      (2 * r + 1) * oddness G ≤
          (2 * r + 1) * (2 * gammaTwo G) :=
        Nat.mul_le_mul_left _ (oddness_le_two_gammaTwo G hC)
      _ = 2 * (2 * r + 1) * gammaTwo G := by ring
      _ ≤ Fintype.card V := hGamma

/-- Actual density bounds for every cyclic-connectivity threshold `c >= 4`,
including odd `c`; hierarchy level `c / 2` is used. -/
theorem arbitrary_high_connectivity_uncolourability_densities
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Nat)
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)]
    (hc : 4 ≤ c) (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hConn : SimpleGraph.CyclicallyAtLeast G c) :
    2 * (2 * (c / 2) + 1) * gammaTwo G ≤ Fintype.card V ∧
      2 * (2 * (c / 2) + 1) * flowResistance G ≤ Fintype.card V ∧
      (2 * (c / 2) + 1) * oddness G ≤ Fintype.card V := by
  have hr : 2 ≤ c / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hEven : 2 * (c / 2) ≤ c := Nat.mul_div_le c 2
  exact higher_even_connectivity_uncolourability_densities G (c / 2) hr hC hB
    (fun X hCut => hEven.trans (hConn X hCut))

/-- Theorem 4.1 (Gamma2 bound from odd-cut hierarchy):
    If two matchings satisfy the hierarchy bound 2 * (2*r + 1) * |M1 ∪ M2| >= (4*r + 1) * |V|,
    then their intersection satisfies 2 * (2*r + 1) * (M1 ∩ M2) <= |V|. -/
theorem gamma2_hierarchy_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) (r : ℕ)
    (h_union : 2 * (2 * r + 1) * matchingUnionCard G M1 M2 ≥ (4 * r + 1) * Fintype.card V) :
    2 * (2 * r + 1) * matchingInterCard G M1 M2 ≤ Fintype.card V := by
  have h_sum : matchingUnionCard G M1 M2 + matchingInterCard G M1 M2 = Fintype.card V :=
    union_inter_card G M1 M2
  have h_mul : 2 * (2 * r + 1) * (matchingUnionCard G M1 M2 + matchingInterCard G M1 M2) =
      2 * (2 * r + 1) * Fintype.card V := by rw [h_sum]
  have h_distrib : 2 * (2 * r + 1) * matchingUnionCard G M1 M2 + 2 * (2 * r + 1) * matchingInterCard G M1 M2 =
      2 * (2 * r + 1) * Fintype.card V := by
    calc 2 * (2 * r + 1) * matchingUnionCard G M1 M2 + 2 * (2 * r + 1) * matchingInterCard G M1 M2
      _ = 2 * (2 * r + 1) * (matchingUnionCard G M1 M2 + matchingInterCard G M1 M2) := by ring
      _ = 2 * (2 * r + 1) * Fintype.card V := h_mul
  have h_sub : (4 * r + 2) - (4 * r + 1) = 1 := by omega
  have h_diff : (4 * r + 2) * Fintype.card V - (4 * r + 1) * Fintype.card V = Fintype.card V := by
    rw [← Nat.sub_mul, h_sub, one_mul]
  have h_lhs : 2 * (2 * r + 1) * Fintype.card V = (4 * r + 2) * Fintype.card V := by ring
  rw [h_lhs] at h_distrib
  have : 2 * (2 * r + 1) * matchingInterCard G M1 M2 = (4 * r + 2) * Fintype.card V - 2 * (2 * r + 1) * matchingUnionCard G M1 M2 := by
    omega
  rw [this]
  have h_le : (4 * r + 2) * Fintype.card V - 2 * (2 * r + 1) * matchingUnionCard G M1 M2 ≤
      (4 * r + 2) * Fintype.card V - (4 * r + 1) * Fintype.card V := by
    omega
  rw [h_diff] at h_le
  exact h_le

omit [DecidableEq V] in
/-- Arithmetic core of the oddness density bound (`cor:oddnessdensity`; the graph-level
statement is `oddness_density_statement`): if omega <= 2 * q and 2 * (2r+1) * q <= |V|,
then (2*r + 1) * omega <= |V|. No graph is involved. -/
theorem oddness_density_bound
    (omega_G q : ℕ) (r : ℕ)
    (h_oddness_le : omega_G ≤ 2 * q)
    (h_q_bound : 2 * (2 * r + 1) * q ≤ Fintype.card V) :
    (2 * r + 1) * omega_G ≤ Fintype.card V := by
  calc (2 * r + 1) * omega_G
    _ ≤ (2 * r + 1) * (2 * q) := Nat.mul_le_mul_left _ h_oddness_le
    _ = 2 * (2 * r + 1) * q := by ring
    _ ≤ Fintype.card V := h_q_bound

omit [DecidableEq V] in
/-- Relations between uncolourability invariants from standard literature:
    flowResistance <= gamma2, resistance <= oddness, and oddness <= 2 * gamma2. -/
theorem uncolourability_chain_bound
    (flow_res res oddness_G gamma2_G : ℕ)
    (h_flow : flow_res ≤ gamma2_G)
    (h_res : res ≤ oddness_G)
    (h_odd : oddness_G ≤ 2 * gamma2_G)
    (r : ℕ) (h_density : (2 * r + 1) * gamma2_G * 2 ≤ Fintype.card V) :
    (2 * r + 1) * oddness_G ≤ Fintype.card V ∧
    (2 * r + 1) * res ≤ Fintype.card V ∧
    (2 * r + 1) * flow_res * 2 ≤ Fintype.card V := by
  refine ⟨?_, ?_, ?_⟩
  · calc (2 * r + 1) * oddness_G
      _ ≤ (2 * r + 1) * (2 * gamma2_G) := Nat.mul_le_mul_left _ h_odd
      _ = (2 * r + 1) * gamma2_G * 2 := by ring
      _ ≤ Fintype.card V := h_density
  · calc (2 * r + 1) * res
      _ ≤ (2 * r + 1) * oddness_G := Nat.mul_le_mul_left _ h_res
      _ ≤ (2 * r + 1) * (2 * gamma2_G) := Nat.mul_le_mul_left _ h_odd
      _ = (2 * r + 1) * gamma2_G * 2 := by ring
      _ ≤ Fintype.card V := h_density
  · calc (2 * r + 1) * flow_res * 2
      _ ≤ (2 * r + 1) * gamma2_G * 2 := by
        have := Nat.mul_le_mul_left (2 * r + 1) h_flow
        exact Nat.mul_le_mul_right 2 this
      _ ≤ Fintype.card V := h_density

end SnarkBounds
