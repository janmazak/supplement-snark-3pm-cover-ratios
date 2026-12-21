#!/usr/bin/env python3
"""Replay an exact three-perfect-matching defect comparison using Python-SAT."""

import argparse
from itertools import combinations
import json
from pathlib import Path

import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from build_examples import EXAMPLES, graph6_record


def solve(graph, bound):
    """Use the matching, coverage and defect clauses of ba-graph's cover encoding."""
    edges = sorted(tuple(sorted(edge)) for edge in graph.edges())
    variables = IDPool()
    layer = [[variables.id((edge, i)) for edge in edges] for i in range(3)]
    defect = [variables.id(edge) for edge in edges]
    incident = {v: [] for v in graph}
    for index, (u, v) in enumerate(edges):
        incident[u].append(index)
        incident[v].append(index)

    clauses = []
    for row in layer:
        for indices in incident.values():
            choices = [row[index] for index in indices]
            clauses.append(choices)
            clauses.extend([-a, -b] for a, b in combinations(choices, 2))
    for index, missing in enumerate(defect):
        choices = [row[index] for row in layer]
        clauses.append([missing, *choices])

    # The layer names can be permuted so their chosen edges at one vertex
    # are in nondecreasing order. This also handles repeated edges.
    indices = incident[min(graph)]
    for left, right in zip(layer, layer[1:]):
        clauses.extend([-left[j], -right[i]] for i, j in combinations(indices, 2))
    clauses.extend(CardEnc.atmost(defect, bound=bound, vpool=variables).clauses)
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        model = set(solver.get_model())

    matchings = [{edge for edge, literal in zip(edges, row) if literal in model}
                 for row in layer]
    for matching in matchings:
        degree = dict.fromkeys(graph, 0)
        for u, v in matching:
            degree[u] += 1
            degree[v] += 1
        if set(degree.values()) != {1}:
            raise ValueError("solver model does not give a perfect matching")
    uncovered = set(edges) - set.union(*matchings)
    if len(uncovered) > bound:
        raise ValueError("solver model exceeds the uncovered-edge bound")
    return matchings, uncovered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", choices=EXAMPLES)
    parser.add_argument("--witness", type=Path, help="write the attaining matching triple")
    args = parser.parse_args()
    construct, (_, _, _, exact) = EXAMPLES[args.example]
    graph = nx.convert_node_labels_to_integers(construct(), ordering="sorted")
    result = solve(graph, exact)
    if result is None or len(result[1]) != exact:
        raise ValueError(f"{args.example}: expected defect {exact}, got {result}")
    print(f"{args.example}: attaining triple at defect {exact}", flush=True)
    if args.witness:
        matchings, uncovered = result
        graph6 = graph6_record(graph)
        data = {
            "input_graph6": graph6.decode("ascii").strip(),
            "defect_bound": exact,
            "defect": exact,
            "perfect_matchings": [sorted(matching) for matching in matchings],
            "uncovered_edges": sorted(uncovered),
        }
        args.witness.write_text(json.dumps(data, separators=(",", ":")) + "\n",
                                encoding="ascii")
    if solve(graph, exact - 1) is not None:
        raise ValueError(f"{args.example}: found a triple below the expected defect {exact}")
    print(f"{args.example}: UNSAT at defect {exact - 1}")


if __name__ == "__main__":
    main()
