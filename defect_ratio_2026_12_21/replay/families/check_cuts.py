#!/usr/bin/env python3
"""Check exact cyclic connectivity of a family example by bounded cut SAT."""

import argparse

import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from build_examples import EXAMPLES


def shore_at_most(graph, size, bound):
    """Find a cut of cost at most bound whose shores both have size at least size."""
    variables = IDPool()
    shore = {v: variables.id(("shore", v)) for v in graph}
    edges = [variables.id(("crosses", u, v)) for u, v in graph.edges()]
    clauses = [[shore[min(graph)]]]
    for (u, v), crosses in zip(graph.edges(), edges):
        x, y = shore[u], shore[v]
        clauses.extend([[-x, y, crosses], [x, -y, crosses]])
    for sign in (-1, 1):
        outside = [sign * variable for variable in shore.values()]
        clauses.extend(CardEnc.atmost(outside, bound=len(graph) - size,
                                      vpool=variables).clauses)
    clauses.extend(CardEnc.atmost(edges, bound=bound, vpool=variables).clauses)
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        model = set(solver.get_model())
    return {v for v, variable in shore.items() if variable in model}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", choices=EXAMPLES)
    args = parser.parse_args()
    construct, (_, girth, expected, _) = EXAMPLES[args.example]
    graph = construct()
    if not nx.is_connected(graph) or set(dict(graph.degree()).values()) != {3}:
        raise ValueError("the cut equivalence requires a connected cubic graph")
    if nx.girth(graph) != girth or girth < expected:
        raise ValueError("the cut equivalence requires girth at least the claimed connectivity")
    side = shore_at_most(graph, expected, expected)
    if side is None:
        raise ValueError(f"{args.example}: no cut witness")
    other = set(graph) - side
    if (nx.cut_size(graph, side) != expected
            or nx.is_forest(graph.subgraph(side)) or nx.is_forest(graph.subgraph(other))):
        raise ValueError(f"{args.example}: invalid cycle-separating cut witness")
    print(f"{args.example}: cycle-separating cut of size {expected}", flush=True)

    # In a cubic graph a forest shore S has boundary at least |S| + 2.
    # Girth >= expected also makes every cyclic shore large enough for this query.
    if shore_at_most(graph, expected, expected - 1) is not None:
        raise ValueError(f"{args.example}: smaller cycle-separating cut exists")
    print(f"{args.example}: UNSAT for cuts below {expected}")


if __name__ == "__main__":
    main()
