# Manuscript and Lean correspondence

The table maps manuscript labels to declarations in this supplement. Lean
paths in the table are relative to [SnarkBounds/](SnarkBounds/).
[Build and check instructions](README.md) are in the README.

Axiom terms: "standard" means the declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`. "cited" means it additionally depends on
`Cubic.Matching.External.edmonds_rational_decomposition` or its real-valued
counterpart `Cubic.Matching.External.edmonds_real_decomposition`, as indicated below.

Rows follow the order of the theorem-like environments in the manuscript.

| Label | Lean declaration(s) (file) | Status and caveat |
| --- | --- | --- |
| `thm:cc6lower` | `weighted_odd_cut_bound` (`WeightedOddCutBound.lean`), general `r`; `weighted_odd_cut_given_first` (same file) | Cited. The decomposition premise is explicit in `weighted_odd_cut_given_first` (standard); the cited axiom enters through `uncovered_given_first_matching_12_35`. |
| `thm:cc4-uniform-gain` | `cc4_coverage_ratio`, `cc4_uniform_gain`, `cc4_uniform_gain_statement` (`CC4Assembly.lean`) | Proved using the cited real Edmonds decomposition. The ratio theorem assumes a nonempty vertex type. The multiplied inequality also holds for the empty graph. |
| `thm:main` | `thm_main_realizes` (`DefectRatio/MainTheorem.lean`, non-module) | Proved, girth included in each class. Standard axioms. |
| `lem:forest-side` | `sum_edgeBoundary_ge_one_of_acyclic` (`OddCutPolytope.lean`) | Standard. Any linearly ordered field. |
| Observation after `lem:forest-side` | `odd_cut_ge_one_of_cyclicallyAtLeast` (any ordered field) and `isFractionalPerfectMatching_of_cyclicallyAtLeast` (rationals), `OddCutPolytope.lean` | Standard. |
| `lem:matching-averaging` | `random_pm_exists_real`, `random_pm_value_ge_average_real`, `exists_pm_average_ge_real`, `random_pm_odd_cut_once_real` (`RandomPerfectMatchingReal.lean`) | Cited: real x, from the local real-valued Edmonds axiom `edmonds_real_decomposition` (`EdmondsReal.lean`), the real counterpart of the local rational Edmonds axiom; stopgap until Edmonds is proved. Items (b) value bound and (c) use standard axioms only. |
| `prop:three-random` | `three_matchings_cover_27_35` (`WeightedOddCutBound.lean`) | Cited. |
| `lem:cc4-singleton` | `cc4_cut_singleton_side` (`CC4UniformGain.lean`) | Standard. Covers all cuts of size less than four with both sides nonempty. |
| `lem:large-perturbation` | `cc4_large_perturbation` (`CC4Assembly.lean`) | The $n/164$ bound for each minimizing perfect matching uses the cited real Edmonds decomposition through the pentagon bound. |
| `lem:region-tree` | `cc4_split_node` (`CC4SplitBlocks.lean`), `cc4_region_tree` (`CC4Assembly.lean`) | Standard. The tree exists for a nonempty graph. |
| `lem:region-count` | `cc4_region_count` (`CC4Incidence.lean`), `cc4_region_count_of_steps` (`CC4RegionEstimates.lean`) | Standard. For every tree of regions with at least two nodes. The statement adds two to the node count and puts the size of Q on the right. |
| `lem:five-cut-regions` | `cc4_region_bound` (`CC4Assembly.lean`), `cc4_sum_region_bounds` (`CC4RegionCounting.lean`) | Standard. Uses the count outside Q and handles the case of at most one region separately. |
| `lem:pentagon-bound` | `cc4_select_pentagon_matching`, `cc4_pentagon_bound` (`CC4Pentagons.lean`, `CC4PentagonBound.lean`) | The selection from a given distribution uses standard axioms. The bound $5p \le 4\lvert D\rvert$ for $p$ pentagons uses the cited real Edmonds axiom. |
| `lem:quotient-bound` | `cc4_saturated_bound`, `cc4_quotient_bound` (`CC4Squares.lean`, `CC4Quotient.lean`) | Standard. Counting incidences of saturated edges gives $S(h)\ge \lvert D\rvert/2$. |
| `lem:alternating-weighting` | `cc4_alternating_weighting` (`CC4CycleSupport.lean`) | Standard. Includes both sign assignments, pairing, admissibility and the square-sum bound. |
| `lem:composition-cuts` | `smallCut_cyclicallyAtLeast` (`SmallCuts.lean`) | Standard. Caveat: the bridgeless block condition is `IsBridgeless` of the block's link graph. |
| `lem:interpolation` | `interpolation_lemma` (`DefectRatio/Interpolation.lean`) | Standard. Natural-number subtraction is truncated; the statement is faithful when `delta <= alpha`. |
| `lem:cc3-additivity` | `colouringDefect_eq_sum` (`PrismSubstitution/Additivity.lean`) | Standard. |
| `thm:cc3-interpolation` | `cc3_interpolation` (`PrismSubstitution/Interval.lean`) | Cited. Through the 27/35 bound. |
| `thm:cc3interval` | `cc3_petersen_interval_girth_five` (`PrismSubstitution/CC3GirthFive.lean`) | Standard. The colourable filler is the Heawood graph (`PrismSubstitution/HeawoodSeed.lean`), as in the paper. |
| `lem:cc4cost` | `cc4_cost_and_attainment` (`CC4PaperCostReplay.lean`; the bulk is `cc4_cost_and_attainment_of_rows` in `CC4PaperCost.lean`) | Standard. Covers every labelling of Q and verifies both common-boundary labellings. The 208 matchings of Q are checked by the finite search. Reviewed against the paper: the graph6 records decode to the Lean edge lists. Caveat: Lean uses a slightly stronger admissibility predicate. |
| `lem:cc4sumdefect` | `cc4Seven_transfer`, `cc4Seven_paperInterval` (`CC4SevenAssembly.lean`) | Standard. The transfer proves exact defect `6a` for circular words with at least two blocks; the interval theorem packages the resulting family and endpoint. |
| `lem:four-pole-boundary` | `fourPole_boundary_of_subgraph` (`CC4PoleBoundary.lean`) | Standard. The general proof needs only an injective homomorphism of the links into the original graph, the cubic degree conditions and four distinct end-vertices. |
| `lem:closure` | `SnarkBounds.DefectRatio.fourPole_paperAdmissibleClosure` (`DefectRatio/AdmissibleClosure.lean`), `q_lemma15`, `n_lemma15` (`CC4PaperAdmissibility.lean`) | Standard. Lean verifies the boundary bounds and connector paths for both blocks and uses a slightly stronger admissibility predicate. The graph6 records decode to the Lean edge lists. |
| `thm:cc4-interval` | `cc4Seven_paperInterval` (`CC4SevenAssembly.lean`), with `cc4Seven_interval`, `cc4Seven_transfer` and `cc4Seven_endpoint` (same file) | Standard. Covers cubic, girth 5, `CyclicallyExactly 4`, `df = 6a` for words of length at least 2, plus the interval `[7/8, 1)`. |
| `lem:cc5potential` | `p_potential_bound` (`DefectRatio/CC5Potential.lean`), `c_potential_bound` (`DefectRatio/CC5PoleC.lean`) | Standard. |
| `lem:cc5defect` | `cc5_maxCovered_three_le` (lower bound), `cc5_defect_general` (`DefectRatio/CC5DefectGeneral.lean`, any nonempty `w`) | Proved. Standard. |
| `lem:cc5cyclic` | `cc5_girth_five`, `cc5_cyclicallyExactly_five`, `cc5_cyclicallyAtLeast_five` (`DefectRatio/CC5Cyclic.lean`) | Standard. The proof reduces the cut cases to lemmas and handles n=4 directly by `cc5_four_contra`. |
| `thm:cc5interval` | `cc5_paperTheorem`, `cc5_paperTheorem_all`, `cc5_coverage_ratio_repL` (`DefectRatio/CC5Paper.lean`), `cc5_interval_realizes` (`DefectRatio/CC5Interval.lean`) | Proved. Standard. |
| `lem:cc6blocks` | `p6_blocks_bound`, `n6_blocks_bound` (`DefectRatio/CC6BlockBounds.lean`), witness declarations (`DefectRatio/CC6Blocks.lean`) | Standard. The lower bounds are certified by finite unit and Petersen C-odd-factor enumeration; the attaining common-boundary witnesses are separately checked. No LRAT proof is used for this lemma. |
| `lem:sumdefect` | `cc6_defect` (`DefectRatio/CC6Defect.lean`) | Standard. Proves `df(G(W)) = 3a` by summing block bounds and cancelling connector imbalance around the circular word. |
| `lem:cc6cut` | `CC6CutBounds.lean` (`cc6_strip1/strip2/closure1/closure2_template_bound`) | Proved. 12 CaDiCaL LRAT refutations replayed by the local chunked LRAT checker, tied to the cut statement by Int-row slice bridges (`CC6CutLRAT/`). Standard axioms. |
| `lem:cc6cyclic` | `CC6Final.lean` (`cc6_cyclic`) | Proved: cubic, girth 6, cyclically exactly 6. Standard axioms. |
| `thm:cc6interval` | `CC6Final.lean` (`cc6_paperInterval_final`) | Proved: every rational in [58/59,1) realized infinitely often with girth 6 and cyclic connectivity 6. Standard axioms. |
