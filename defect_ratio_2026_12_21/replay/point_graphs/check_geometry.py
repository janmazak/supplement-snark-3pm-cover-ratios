#!/usr/bin/env python3
"""Check the geometry of the flower snarks and the cubic completion G32."""

from pathlib import Path
import sys

import networkx as nx
from networkx.readwrite import graph6

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "families"))
from check_cuts import shore_at_most


HERE = Path(__file__).resolve().parent

for path, expected_girth, expected_cc in (
    (HERE / "J5.g6", 5, 5),
    (HERE / "J7.g6", 6, 6),
    (HERE.parent / "cc4/G32.g6", 5, 4),
):
    name = path.stem
    graph = graph6.from_graph6_bytes(path.read_bytes().strip())
    if not nx.is_connected(graph) or set(dict(graph.degree()).values()) != {3}:
        raise ValueError(f"{name}: expected a connected cubic graph")
    girth = nx.girth(graph)
    if girth != expected_girth:
        raise ValueError(f"{name}: expected girth {expected_girth}, got {girth}")
    if girth < expected_cc:
        raise ValueError(f"{name}: girth is too small to certify the cut equivalence")
    witness = shore_at_most(graph, expected_cc, expected_cc)
    if witness is None:
        raise ValueError(f"{name}: no cycle-separating {expected_cc}-cut witness")
    other = set(graph) - witness
    if (nx.cut_size(graph, witness) != expected_cc or nx.is_forest(graph.subgraph(witness))
            or nx.is_forest(graph.subgraph(other))):
        raise ValueError(f"{name}: invalid cycle-separating cut witness")
    if shore_at_most(graph, expected_cc, expected_cc - 1) is not None:
        raise ValueError(f"{name}: smaller cycle-separating cut exists")
    print(f"{name}: connected cubic, girth {girth}, cyclic connectivity {expected_cc}")
