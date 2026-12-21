# Supplement to the three-perfect-matching coverage paper

This directory contains the Lean proofs and build inputs for the manuscript
`defect_ratio.tex`, plus short independent computation replays. Copy the
whole directory to run it separately. The sole direct Lean package
dependency is the pinned Mathlib 4.35.0 release. All required graph
definitions, theorems, and proofs are copied into the local `Cubic/`
module tree.

## Build and check

Install Elan, Git, Make, and gzip. Elan selects Lean 4.35.0 from
`lean-toolchain`. Run these commands from this directory.

```sh
make setup
make build
make check
```

`make setup` fetches the pinned dependencies and downloads the Mathlib cache.
The first setup requires network access. `make build` elaborates the Lean
sources and checks the supplied certificates. `make check` also prints the
axiom dependencies of the selected paper results. Lake keeps completed
build outputs in `.lake/` and can reuse them when restarted.

Allow tens of gigabytes of free disk space for the dependencies and compiled
proofs. The source and certificate files occupy about 144 MiB. The generated
cyclic-connectivity-six proofs account for most of the build size. Make sets
`LEAN_NUM_THREADS=1` by default to limit concurrent work. The original
project used a 16 GiB per-process budget when checking the main theorem.
The Lean replay reads the 12 CNFs and their compressed LRAT chunks from
`certificates/cc6-cuts/`. A SAT solver is unnecessary for certificate replay.

## Lean results

The table gives entry points under `SnarkBounds/`. `Checks.lean` supplies
qualified names for the main declarations. [PAPER_STATUS.md](PAPER_STATUS.md)
records the detailed correspondence to manuscript labels.

| Manuscript result | Lean entry points |
| --- | --- |
| Weighted odd-cut lower bound and the 27/35 bound | `WeightedOddCutBound.lean` |
| Uniform gain of 1/150675 at cyclic connectivity at least four | `CC4Assembly.lean` |
| Main realization theorem, including the girth of each family | `DefectRatio/MainTheorem.lean` |
| Cyclic connectivity three, interpolation and the 4/5 endpoint | `PrismSubstitution/Interval.lean`, `PrismSubstitution/CC3GirthFive.lean` |
| Cyclic connectivity four, Q and neutral pole checks and the 7/8 endpoint | `CC4PaperCostReplay.lean`, `CC4PaperAdmissibility.lean`, `CC4PoleBoundary.lean`, `CC4SevenAssembly.lean` |
| Cyclic connectivity five, local bounds, defect, cuts and the 25/27 endpoint | `DefectRatio/CC5Potential.lean`, `DefectRatio/CC5PoleC.lean`, `DefectRatio/CC5DefectGeneral.lean`, `DefectRatio/CC5Cyclic.lean`, `DefectRatio/CC5Interval.lean` |
| Cyclic connectivity six, block bounds, defect, short cuts and the 58/59 endpoint | `DefectRatio/CC6BlockBounds.lean`, `DefectRatio/CC6Blocks.lean`, `DefectRatio/CC6Defect.lean`, `DefectRatio/CC6CutBounds.lean`, `DefectRatio/CC6Final.lean` |

The main realization theorem and its four endpoints use Lean's standard
axioms (`propext`, `Classical.choice`, and `Quot.sound`). The weighted
lower bound and general cyclic-connectivity-three interpolation also use the
rational Edmonds perfect matching polytope decomposition, and the uniform
gain uses its real-valued version. Both are explicitly declared as cited
axioms.

## Optional computation replays

Install NetworkX in a Python 3 environment (`python -m pip install networkx`)
and run `make replay`. Set
`PYTHON` to the environment's interpreter if needed. The scripts use only
inputs supplied here.

| Directory | Checks |
| --- | --- |
| `replay/cc4/` | Labelled construction of Q, enumeration of its 208 perfect matchings and the minimum assigned-edge excess of six. Common-boundary witnesses for Q and the neutral four-pole. The G32 and one-block closure witnesses supply additional matching triples. The SAT replay also checks that G32 has cyclic connectivity four. |
| `replay/cc5/` | Boundary condition, local charging inequalities, and attaining triples for the actual 27-vertex five-pole and neutral pentagon. |
| `replay/cc6/` | Unit inequality, Petersen C-odd factor enumeration, and matching witnesses for the 118- and 58-vertex blocks with common boundary state and costs three and zero. These finite checks support Lemma `lem:cc6blocks`; its Lean proof uses finite enumeration. The LRAT certificates are for the cut bounds in Lemma `lem:cc6cut`. |

Three further checks use Python-SAT and are part of `make sat-replay`.
`replay/cc5/check_short_words.py` checks girth 5 and cyclic connectivity 5
for every word of length 6 and 8. `replay/cc6/check_blocks_sat.py` checks
the lower bounds of Lemma `lem:cc6blocks` directly on the two blocks, and
`replay/cc6/check_cuts_direct.py` checks Lemma `lem:cc6cut` directly,
without the Lean certificates. Both cyclic-connectivity-six checks build
the blocks from the description in the paper.

## Smallest defect-positive examples

The constructors in `replay/families/` check order, cubicity, connectedness
and girth, and reproduce the labelled graph6 records embedded in the
matching witnesses. Run
`python3 -B replay/families/build_examples.py --output examples`
to write the four graph6 files.

| Family member | Vertices | Edges | Girth | Cyclic connectivity | Defect | Coverage ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Four Petersen pieces on the square prism | 40 | 60 | 5 | 3 | 12 | 4/5 |
| One Q and one neutral four-pole | 40 | 60 | 5 | 4 | 6 | 9/10 |
| Twelve copies of the 27-vertex five-pole | 324 | 486 | 5 | 5 | 36 | 25/27 |
| One 118-vertex block with its connectors joined | 118 | 177 | 6 | 6 | 3 | 58/59 |

## Point controls: the flower snarks

The supplement also includes the graph6 records and three-matching witnesses
for the flower snarks `J5` and `J7` in `replay/point_graphs/`. They give the two
flower-snark point bounds in the paper. The witness files certify defect at most 3. `make sat-replay` checks
that no triple has defect at most 2, and independently checks connectedness,
cubicity, girth (5 for `J5`, 6 for `J7`) and cyclic connectivity (5 for
`J5`, 6 for `J7`) using the same Python-SAT cut replay as the family
examples. Thus the exact ratios are 9/10 for `J5` and 13/14 for `J7`.

Install Python-SAT (`python -m pip install python-sat`) and run
`make sat-replay` for the cyclic-connectivity comparisons on all four
family graphs and the whole-graph defect comparisons at orders 40, 40 and
118, together with the point controls above.
This uses CaDiCaL through Python-SAT. The cut comparison exhibits a
cycle-separating cut of the claimed size and excludes smaller cuts whose
two shores each have at least that many vertices. This covers all smaller
cycle-separating cuts by the verified girth. The defect comparison checks a
matching triple at the claimed defect and solves a second formula at
one below it.

At order 324, the whole-graph SAT check found a matching triple at 36 and
timed out after 45 seconds at 35. The defect lower bound also has a
decomposed replay through `make replay`. The exhaustive five-pole check
verifies the local charge inequality `charge >= 6 + right - left` for
every triple, with the same connector order used by the constructor.
The signed terms cancel around the ring and the twelve charges count
each uncovered edge twice. This gives a lower bound of 36 for the
constructed graph. The packaged matching triple gives equality.

Earlier comparison runs with an independent graph program agreed on all four
cyclic-connectivity checks and on defect checks at orders 40, 40 and 118. Its
bounded incremental SAT run at order 324 timed out after 45 seconds. The
replay scripts included here are standalone and do not require that program.

The original independent invariant runs, SAT proof generation and C++ cut
calculation cited in the paper are separate from these Python replays.
The Lean proofs check the paper's bounds and the supplied certificates.

## Source provenance and verification

`SOURCE_MANIFEST.tsv` lists only files copied from other source trees and
records their historical origin and SHA-256. It is not a complete inventory
of this supplement: locally written build files, documentation, replay code,
and glue proofs are intentionally not listed. The copied SnarkBounds sources
and certificate inputs were taken from the working Lean formalization at
source revision `84facf38aa37f5f73e4e5f01b09defe622d8f31a`, including
working-tree changes. The copied `Cubic/` sources originated in LeanGraphs
at revision `792a6eae577fdd12b762daf5a368417e7658b040`. The historical
origins are provenance only; no source checkout is needed to build this
directory. The Q reconstruction and common-boundary replays use local inputs.

The packaged Python replays passed with Python 3.13.13, NetworkX 3.6.1
and Python-SAT 1.9.dev5. On 2026-12-22 a clean build of the packaged sources
(`lake build --wfail`) passed with the pinned dependency cache, followed by
the axiom audit in `Checks.lean` and a `leanchecker` replay of all 1425
project modules. The build writes about 19 GB.

The cc6 `Slice*` and `Length` modules differ from the working formalization:
they use `CC6CutLRAT/Blocks.lean` to skip whole blocks of generated CNF rows,
which keeps kernel memory low. The theorem statements are unchanged.
