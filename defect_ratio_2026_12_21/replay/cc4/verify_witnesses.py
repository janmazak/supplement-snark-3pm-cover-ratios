#!/usr/bin/env python3
"""Independently check the serialized three-perfect-matching witnesses."""

import json
import sys

from networkx.readwrite import graph6


def check(path, expected_defect):
    with open(path, encoding="ascii") as source:
        data = json.load(source)
    G = graph6.from_graph6_bytes(data["input_graph6"].encode("ascii"))
    assert data["defect_bound"] == expected_defect
    assert data["defect"] == expected_defect
    edges = {tuple(sorted(edge)) for edge in G.edges()}

    matchings = [
        {tuple(sorted(edge)) for edge in matching}
        for matching in data["perfect_matchings"]
    ]
    assert len(matchings) == 3
    for matching in matchings:
        assert len(matching) == len(G) // 2
        assert matching <= edges
        degree = dict.fromkeys(G.nodes(), 0)
        for u, v in matching:
            degree[u] += 1
            degree[v] += 1
        assert set(degree.values()) == {1}

    uncovered = {tuple(sorted(edge)) for edge in data["uncovered_edges"]}
    assert len(uncovered) == expected_defect
    assert uncovered == edges - set.union(*matchings)
    print(f"PASS {path}: 3 perfect matchings, defect {len(uncovered)}")


if len(sys.argv) < 3 or (len(sys.argv) - 1) % 2:
    raise SystemExit("usage: verify_witnesses.py WITNESS.json DEFECT [WITNESS.json DEFECT ...]")

for i in range(1, len(sys.argv), 2):
    check(sys.argv[i], int(sys.argv[i + 1]))
