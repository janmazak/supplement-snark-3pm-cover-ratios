module

public import Cubic.Petersen.ThreePole.Matching

@[expose] public section


/-!
Thin re-export (D4 dedup). The Petersen three-pole matching layer that this file used to
carry (identical statements and definitions) is the graphlib module
`Cubic/Petersen/ThreePole/Matching.lean` (with `Cubic/Petersen/ThreePole/Basic.lean`).
The names are exported below under their old `SnarkBounds` names so that existing importers
(`PetersenThreePole`, `ColumnWordGraph`, `PetersenExpansionCoverage`, ...) keep compiling.
Nothing is declared here.
-/

namespace SnarkBounds

export Cubic.Petersen.ThreePole (
  poleEdges poleTerminals PoleMatching poleM1 poleM2 poleM3 poleM4 poleM5 poleM6 poleM7 poleM8
  poleMatchingsList poleEdgeContains isPoleMatchingValid pole_matchings_valid
  pole_matchings_terminal_counts uncoveredLinks uncoveredTerminals pole_all_512_triples_bound
  pole_distinct_terminal_triples_cover_nine pole_triple_attains_nine
  pole_triple_attains_two_uncovered poleMatchingSetEq sublistsLen candidates3T3E
  canonicalPoleCandidates canonicalizePoleMatching mem_canonicalizePoleMatching_terminals
  mem_canonicalizePoleMatching_edges isPoleMatchingValid_eq_true_iff
  valid_pole_matching_edges_nodup valid_canonicalize_edges_perm_raw
  valid_pole_matching_setEq_canonicalize canonicalizePoleMatching_valid poleIncidenceSum
  pole_edge_has_two_incident_vertices pole_incidence_sum_cons
  pole_incidence_sum_eq_twice_length canonical_terminal_indicator_sum
  valid_canonical_pole_size_equation valid_canonical_pole_size_patterns
  valid_pole_matching_distinct_terminal_edge_counts sublistsLen_perm_list_sublistsLen
  mem_sublistsLen_iff valid_canonicalize_mem_candidates canonical_pole_candidate_list_complete
  canonical_pole_candidate_count_exact PoleMatchingSetEquivalent poleMatchingSetEq_eq_true_iff
  pole_listed_seteq_only_when_equal listed_pole_matching_eq_of_setEquivalent
  valid_pole_matching_universal_complete valid_pole_matching_exists_unique_listed_state
  uncoveredLinks_congr_setEquivalent uncoveredTerminals_congr_setEquivalent
  valid_pole_triple_induction valid_pole_all_triples_bound)

end SnarkBounds
