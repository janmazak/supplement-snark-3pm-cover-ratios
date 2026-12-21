module

public import SnarkBounds.Basic
public import Cubic.Matching.External.Edmonds

@[expose] public section


/-!
# Checkable certificates for three perfect matchings

The raw edge sets are kept separate from their proof of validity.  Once the
validity proof is available, the conversion to `PerfectMatching` values and
the covered-cardinality theorem are generic.  Construction-specific modules
therefore only have to define edge sets and verify their local incidence.
-/

namespace SnarkBounds

/-- Edges not covered by a specified triple of perfect matchings. -/
def uncovered3Edges
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G) : Finset (Sym2 V) :=
  G.edgeFinset \ (M1.val ∪ M2.val ∪ M3.val)

def uncovered3Card
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G) : Nat :=
  (uncovered3Edges G M1 M2 M3).card

theorem covered3Card_add_uncovered3Card
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G) :
    covered3Card G M1 M2 M3 + uncovered3Card G M1 M2 M3 =
      G.edgeFinset.card := by
  have hsubset : M1.val ∪ M2.val ∪ M3.val ⊆ G.edgeFinset :=
    Finset.union_subset (Finset.union_subset M1.property.1 M2.property.1)
      M3.property.1
  dsimp [covered3Card, uncovered3Card, uncovered3Edges]
  have h := Finset.card_sdiff_add_card_eq_card hsubset
  omega

/-- Convert the uncovered-edge lower bound naturally emitted by a transfer
certificate into the corresponding covered-edge upper bound. -/
theorem covered3Card_le_edge_card_sub_of_uncovered3Card_ge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G) (d : Nat)
    (h : d <= uncovered3Card G M1 M2 M3) :
    covered3Card G M1 M2 M3 <= G.edgeFinset.card - d := by
  have hsum := covered3Card_add_uncovered3Card G M1 M2 M3
  omega

/-- A disjoint charged-edge partition converts the global number of
uncovered edges into a sum of local uncovered-edge charges.  Transfer
arguments for the CC4, CC5, and CC6 families should use this lemma after
proving their construction-specific partition, rather than repeating the
finite-set bookkeeping. -/
theorem uncovered3Card_eq_sum_charged
    {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G)
    (charged : I -> Finset (Sym2 V))
    (hcover : G.edgeFinset = Finset.univ.biUnion charged)
    (hdisjoint : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint charged) :
    uncovered3Card G M1 M2 M3 =
      ∑ i : I, (charged i \ (M1.val ∪ M2.val ∪ M3.val)).card := by
  let U := M1.val ∪ M2.val ∪ M3.val
  have hparts : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint
      (fun i => charged i \ U) :=
    hdisjoint.mono (fun i => Finset.sdiff_subset)
  have hunion : G.edgeFinset \ U = Finset.univ.biUnion
      (fun i => charged i \ U) := by
    ext e
    constructor
    · intro he
      have heGraph := (Finset.mem_sdiff.mp he).1
      have heU := (Finset.mem_sdiff.mp he).2
      rw [hcover] at heGraph
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at heGraph
      obtain ⟨i, hi⟩ := heGraph
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_sdiff]
      exact ⟨i, hi, heU⟩
    · intro he
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_sdiff] at he
      obtain ⟨i, hi, heU⟩ := he
      apply Finset.mem_sdiff.mpr
      constructor
      · rw [hcover]
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hi⟩
      · exact heU
  dsimp [uncovered3Card, uncovered3Edges]
  change (G.edgeFinset \ U).card = _
  rw [hunion, Finset.card_biUnion hparts]

/-- Data carried by one block after restricting a triple of global
matchings.  `edgeSet` uses global edge identities, so block states can be
unioned without a second decoding layer; `boundarySignature` is the finite
dangling mask used by executable transition tables. -/
structure MatchingBlockState
    (V : Type*) [DecidableEq V] (terminalCount : Nat) where
  edgeSet : Fin 3 -> Finset (Sym2 V)
  boundarySignature : Fin 3 -> Finset (Fin terminalCount)

/-- Edges charged to a block and missed by all three restricted matchings. -/
def MatchingBlockState.chargedUncovered
    {V : Type*} [DecidableEq V] {terminalCount : Nat}
    (S : MatchingBlockState V terminalCount) (charged : Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  charged \ (S.edgeSet 0 ∪ S.edgeSet 1 ∪ S.edgeSet 2)

/-- Decode one colour of a circular family of block states by taking the
union of its globally identified local edges. -/
def decodeMatchingBlockStates
    {V I : Type*} [DecidableEq V] [Fintype I] {terminalCount : Nat}
    (states : I -> MatchingBlockState V terminalCount) (j : Fin 3) :
    Finset (Sym2 V) :=
  Finset.univ.biUnion (fun i => (states i).edgeSet j)

/-- Pointwise equality of a semantic restriction with the charged global
uncovered set is enough to use `uncovered3Card_eq_sum_charged`. -/
theorem uncovered3Card_eq_sum_restrictedBlockCharges
    {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G)
    {terminalCount : Nat} (states : I -> MatchingBlockState V terminalCount)
    (charged : I -> Finset (Sym2 V))
    (hcover : G.edgeFinset = Finset.univ.biUnion charged)
    (hdisjoint : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint charged)
    (hrestrict : ∀ i,
      (states i).chargedUncovered (charged i) =
        charged i \ (M1.val ∪ M2.val ∪ M3.val)) :
    uncovered3Card G M1 M2 M3 =
      ∑ i : I, ((states i).chargedUncovered (charged i)).card := by
  rw [uncovered3Card_eq_sum_charged G M1 M2 M3 charged hcover hdisjoint]
  apply Finset.sum_congr rfl
  intro i _
  rw [hrestrict i]

/-- Three raw edge finsets together with the cardinality claimed for their
union.  This structure stores data only; soundness is the separate predicate
`MatchingTripleCertificate.IsValid`. -/
structure MatchingTripleCertificate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  first : Finset (Sym2 V)
  second : Finset (Sym2 V)
  third : Finset (Sym2 V)
  covered : Nat

def MatchingTripleCertificate.IsValid
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : MatchingTripleCertificate G) : Prop :=
  Cubic.Matching.IsPerfectMatchingEdges G C.first ∧
    Cubic.Matching.IsPerfectMatchingEdges G C.second ∧
    Cubic.Matching.IsPerfectMatchingEdges G C.third ∧
    (C.first ∪ C.second ∪ C.third).card = C.covered

namespace MatchingTripleCertificate

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Select one of the three raw edge sets before any validity proof is
available.  This lets construction modules state one indexed local-incidence
lemma instead of three nearly identical lemmas. -/
def edgeSet (C : MatchingTripleCertificate G) : Fin 3 → Finset (Sym2 V)
  | 0 => C.first
  | 1 => C.second
  | 2 => C.third

@[simp] theorem edgeSet_zero (C : MatchingTripleCertificate G) :
    C.edgeSet 0 = C.first := rfl

@[simp] theorem edgeSet_one (C : MatchingTripleCertificate G) :
    C.edgeSet 1 = C.second := rfl

@[simp] theorem edgeSet_two (C : MatchingTripleCertificate G) :
    C.edgeSet 2 = C.third := rfl

/-- Assemble certificate validity from one indexed perfect-matching proof and
the independent union-cardinality calculation. -/
theorem isValid_of_edgeSet
    (C : MatchingTripleCertificate G)
    (hmatching : ∀ j : Fin 3, Cubic.Matching.IsPerfectMatchingEdges G (C.edgeSet j))
    (hcovered : (C.first ∪ C.second ∪ C.third).card = C.covered) :
    C.IsValid :=
  ⟨hmatching 0, hmatching 1, hmatching 2, hcovered⟩

/-- The first certified raw edge set as an actual perfect matching. -/
def firstPerfectMatching (C : MatchingTripleCertificate G) (hC : C.IsValid) :
    Cubic.Matching.PerfectMatchingEdges G :=
  ⟨C.first, hC.1⟩

/-- The second certified raw edge set as an actual perfect matching. -/
def secondPerfectMatching (C : MatchingTripleCertificate G) (hC : C.IsValid) :
    Cubic.Matching.PerfectMatchingEdges G :=
  ⟨C.second, hC.2.1⟩

/-- The third certified raw edge set as an actual perfect matching. -/
def thirdPerfectMatching (C : MatchingTripleCertificate G) (hC : C.IsValid) :
    Cubic.Matching.PerfectMatchingEdges G :=
  ⟨C.third, hC.2.2.1⟩

/-- Select one of the three certified matchings by a `Fin 3` index. -/
def perfectMatching (C : MatchingTripleCertificate G) (hC : C.IsValid) :
    Fin 3 → Cubic.Matching.PerfectMatchingEdges G
  | 0 => C.firstPerfectMatching hC
  | 1 => C.secondPerfectMatching hC
  | 2 => C.thirdPerfectMatching hC

@[simp] theorem firstPerfectMatching_val
    (C : MatchingTripleCertificate G) (hC : C.IsValid) :
    (C.firstPerfectMatching hC).val = C.first := rfl

@[simp] theorem secondPerfectMatching_val
    (C : MatchingTripleCertificate G) (hC : C.IsValid) :
    (C.secondPerfectMatching hC).val = C.second := rfl

@[simp] theorem thirdPerfectMatching_val
    (C : MatchingTripleCertificate G) (hC : C.IsValid) :
    (C.thirdPerfectMatching hC).val = C.third := rfl

/-- Validity discharges the coverage calculation after conversion to the
three `PerfectMatching` subtypes. -/
theorem covered3Card_perfectMatchings
    (C : MatchingTripleCertificate G) (hC : C.IsValid) :
    covered3Card G (C.firstPerfectMatching hC) (C.secondPerfectMatching hC)
      (C.thirdPerfectMatching hC) = C.covered := by
  exact hC.2.2.2

end MatchingTripleCertificate

end SnarkBounds
