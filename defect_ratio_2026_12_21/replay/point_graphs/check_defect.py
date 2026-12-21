#!/usr/bin/env python3
"""Replay exact defect-three checks for the supplied J5 and J7 graph6 records."""

from pathlib import Path
import sys

import networkx as nx
from networkx.readwrite import graph6

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "families"))
from check_defect import solve


HERE = Path(__file__).resolve().parent

for name in ("J5", "J7"):
    graph = graph6.from_graph6_bytes((HERE / f"{name}.g6").read_bytes().strip())
    result = solve(graph, 3)
    if result is None or len(result[1]) != 3:
        raise ValueError(f"{name}: expected an attaining triple at defect 3")
    if solve(graph, 2) is not None:
        raise ValueError(f"{name}: found a triple with defect at most 2")
    print(f"{name}: exact defect 3 (SAT at 3, UNSAT at 2)")
