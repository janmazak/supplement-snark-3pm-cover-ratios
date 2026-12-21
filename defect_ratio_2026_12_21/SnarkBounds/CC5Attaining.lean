module

public import SnarkBounds.CC5AttainingTables
public import SnarkBounds.CC5DilutionGeneralLower
public import Cubic.Matching.External.Edmonds

@[expose] public section


/-!
# CC5 attaining interface (upper module)

This module holds the tracked attaining-matching interface for the CC5
dilution: the three raw edge sets, the triple certificate, validity, the
perfect matchings, and the coverage assemblies through
`cc5DilutionGraph_coverageRatio`.

It lives ABOVE `CC5Dilution` (imports it) because its proofs come from the
precompiled leaf `SnarkBounds.CC5AttainingTables`, which itself needs the
CC5 construction definitions: importing the leaf back into `CC5Dilution`
would be a Lean import cycle. The two `OfTables` backing theorems have
signatures identical to the tracked ones, so the tracked statements below
are direct applications. Written ASCII-only.
-/

namespace SnarkBounds

open SimpleGraph Finset

/-- Three raw matching edge sets decoded from the active and neutral tight
paths.  Defining this data is separate from proving its validity. -/
noncomputable def cc5DilutionAttainingEdgeSet
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) (j : Fin 3) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  cc5DilutionAttainingEdgeSetOfTables x y t hx ht j

noncomputable def cc5DilutionAttainingCertificate
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    MatchingTripleCertificate (cc5DilutionGraph x y t) where
  first := cc5DilutionAttainingEdgeSet x y t hx ht 0
  second := cc5DilutionAttainingEdgeSet x y t hx ht 1
  third := cc5DilutionAttainingEdgeSet x y t hx ht 2
  covered := dilutionCoverage cc5DilutionData x y t

theorem cc5DilutionAttainingEdgeSet_isPerfectMatching
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) (j : Fin 3) :
    Cubic.Matching.IsPerfectMatchingEdges (cc5DilutionGraph x y t) (cc5DilutionAttainingEdgeSet x y t hx ht j) :=
  cc5DilutionAttainingEdgeSetOfTables_isPerfectMatching x y t hx ht j

theorem cc5DilutionAttainingEdgeSet_covered
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (cc5DilutionAttainingEdgeSet x y t hx ht 0 ∪
      cc5DilutionAttainingEdgeSet x y t hx ht 1 ∪
      cc5DilutionAttainingEdgeSet x y t hx ht 2).card =
        dilutionCoverage cc5DilutionData x y t :=
  cc5DilutionAttainingEdgeSetOfTables_covered x y t hx ht

theorem cc5DilutionAttainingCertificate_valid
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (cc5DilutionAttainingCertificate x y t hx ht).IsValid := by
  apply MatchingTripleCertificate.isValid_of_edgeSet
  · intro j
    have h := cc5DilutionAttainingEdgeSet_isPerfectMatching x y t hx ht j
    fin_cases j <;>
      simpa [MatchingTripleCertificate.edgeSet,
        cc5DilutionAttainingCertificate] using
        h
  · exact cc5DilutionAttainingEdgeSet_covered x y t hx ht

noncomputable def cc5DilutionAttainingMatching
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) (j : Fin 3) :
    Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t) :=
  (cc5DilutionAttainingCertificate x y t hx ht).perfectMatching
    (cc5DilutionAttainingCertificate_valid x y t hx ht) j

theorem cc5DilutionGraph_attaining_matchings
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t),
      covered3Card (cc5DilutionGraph x y t) M1 M2 M3 =
        dilutionCoverage cc5DilutionData x y t := by
  refine ⟨cc5DilutionAttainingMatching x y t hx ht 0,
    cc5DilutionAttainingMatching x y t hx ht 1,
    cc5DilutionAttainingMatching x y t hx ht 2, ?_⟩
  simpa [cc5DilutionAttainingMatching,
    MatchingTripleCertificate.perfectMatching,
    cc5DilutionAttainingCertificate] using
    (MatchingTripleCertificate.covered3Card_perfectMatchings
      (cc5DilutionAttainingCertificate x y t hx ht)
      (cc5DilutionAttainingCertificate_valid x y t hx ht))

theorem cc5DilutionGraph_maxCovered_three
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    MaxCoveredThreeEq (cc5DilutionGraph x y t)
      (dilutionCoverage cc5DilutionData x y t) := by
  obtain ⟨M0, M1, M2, hattain⟩ :=
    cc5DilutionGraph_attaining_matchings x y t hx ht
  let : Nonempty (Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) := ⟨M0⟩
  refine ⟨M0, Nat.le_antisymm ?_ ?_⟩
  · exact maxCovered_three_le_of_all (cc5DilutionGraph x y t)
      (dilutionCoverage cc5DilutionData x y t)
      (cc5DilutionGraph_defect_lower x y t hx ht)
  · apply maxCovered_three_ge_of_witness (cc5DilutionGraph x y t)
      (dilutionCoverage cc5DilutionData x y t) M0 M1 M2
    exact Nat.le_of_eq hattain.symm

theorem cc5DilutionGraph_coverageRatio
    (p q t : Nat) (ht : 0 < t) (hpq : p < q)
    (hlower : 139 * q <= 150 * p) :
    CoverageRatioEq
      (cc5DilutionGraph (dilutionActiveCount cc5DilutionData p q)
        (dilutionNeutralCount cc5DilutionData p q) t) p q := by
  let x := dilutionActiveCount cc5DilutionData p q
  let y := dilutionNeutralCount cc5DilutionData p q
  have hx : 0 < x := dilutionActiveCount_pos cc5DilutionData p q hpq
  obtain ⟨M0, hmax⟩ := cc5DilutionGraph_maxCovered_three x y t hx ht
  refine ⟨M0, ?_⟩
  rw [hmax, cc5DilutionGraph_edge_card x y t hx ht]
  exact neutralDilution_ratio_arithmetic cc5DilutionData p q t ht hpq hlower

theorem cc5_dilution_exact (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    MaxCoveredThreeEq (cc5DilutionGraph x y t)
      (dilutionCoverage cc5DilutionData x y t) :=
  cc5DilutionGraph_maxCovered_three x y t hx ht

end SnarkBounds
