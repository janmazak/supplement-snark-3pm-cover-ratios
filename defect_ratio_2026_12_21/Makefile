LAKE ?= lake
LEAN_NUM_THREADS ?= 1
export LEAN_NUM_THREADS

.PHONY: build setup check

build:
	$(LAKE) build --wfail

setup:
	$(LAKE) exe cache get

check: build
	$(LAKE) env lean -j1 -DwarningAsError=true Checks.lean

PYTHON ?= python3
.PHONY: replay sat-replay

replay:
	$(PYTHON) -B replay/cc4/verify_q_definition.py
	$(PYTHON) -B replay/cc4/verify_common_boundary.py
	$(PYTHON) -B replay/cc4/verify_local_excess.py replay/cc4/G32.g6
	$(PYTHON) -B replay/cc4/verify_witnesses.py replay/cc4/G32_witness.json 5 replay/cc4/Q_one_block_witness.json 6
	$(PYTHON) -B replay/cc5/verify_d27_interval.py
	$(PYTHON) -B replay/cc6/verify_unit.py
	$(PYTHON) -B replay/cc6/verify_petersen_factors.py
	$(PYTHON) -B replay/cc6/verify_blocks.py
	$(PYTHON) -B replay/families/build_examples.py
	$(PYTHON) -B replay/cc4/verify_witnesses.py replay/families/cc3.json 12 replay/families/cc4.json 6 replay/families/cc5.json 36 replay/families/cc6.json 3

sat-replay: replay
	$(PYTHON) -B replay/point_graphs/check_geometry.py
	$(PYTHON) -B replay/point_graphs/check_defect.py
	$(PYTHON) -B replay/cc4/verify_witnesses.py replay/point_graphs/J5_witness.json 3 replay/point_graphs/J7_witness.json 3
	$(PYTHON) -B replay/families/check_cuts.py cc3
	$(PYTHON) -B replay/families/check_cuts.py cc4
	$(PYTHON) -B replay/families/check_cuts.py cc5
	$(PYTHON) -B replay/families/check_cuts.py cc6
	$(PYTHON) -B replay/families/check_defect.py cc3
	$(PYTHON) -B replay/families/check_defect.py cc4
	$(PYTHON) -B replay/families/check_defect.py cc6
	$(PYTHON) -B replay/cc5/check_short_words.py
	$(PYTHON) -B replay/cc6/check_blocks_sat.py
	$(PYTHON) -B replay/cc6/check_cuts_direct.py
