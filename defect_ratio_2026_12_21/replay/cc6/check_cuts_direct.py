#!/usr/bin/env python3
"""Direct SAT replay of Lemma lem:cc6cut, independent of the Lean certificates."""

from itertools import combinations, product
from pathlib import Path

import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from blocks import blocks, compose


def bad_shore(graph, dangling, complement_at_least, bound=5):
    """Is there S with |S| >= 6, |V - S| >= complement_at_least and boundary <= bound?"""
    variables = IDPool()
    shore = {v: variables.id(("shore", v)) for v in graph}
    crossing = [variables.id(("end", i)) for i in range(len(dangling))]
    clauses = [[-shore[v], c] for v, c in zip(dangling, crossing)]
    for u, v in graph.edges():
        c = variables.id(("edge", u, v))
        crossing.append(c)
        clauses.extend([[-shore[u], shore[v], c], [shore[u], -shore[v], c]])
    for literals, limit in (([-x for x in shore.values()], len(graph) - 6),
                            (list(shore.values()), len(graph) - complement_at_least),
                            (crossing, bound)):
        clauses.extend(CardEnc.atmost(literals, bound=limit, vpool=variables).clauses)
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        return solver.solve()


def check_block(letter, graph, dangling):
    left, right = dangling[:3], dangling[3:]
    if nx.has_bridges(graph) or nx.girth(graph) != 6:
        raise ValueError(f"{letter}: bridge or girth")
    if any(nx.shortest_path_length(graph, u, v) < 3
           for u, v in combinations(dangling, 2)):
        raise ValueError(f"{letter}: end-vertices too close")
    if any(nx.shortest_path_length(graph, u, v) < 6 for u, v in zip(left, right)):
        raise ValueError(f"{letter}: corresponding end-vertices too close")
    flow = nx.DiGraph()
    flow.add_edges_from(((u, v) for u, v in graph.to_directed().edges()), capacity=1)
    flow.add_edges_from((("source", v) for v in left), capacity=1)
    flow.add_edges_from(((v, "sink") for v in right), capacity=1)
    if nx.maximum_flow_value(flow, "source", "sink") != 3:
        raise ValueError(f"{letter}: fewer than three disjoint paths")


def main():
    for letter, (graph, dangling) in blocks().items():
        check_block(letter, graph, dangling)
    # The built closures are the graphs used by the common-boundary witnesses.
    witnesses = Path(__file__).with_name("witnesses")
    for letter in "PN":
        stored = nx.read_graph6(witnesses / f"{letter}_closed.g6")
        if not nx.is_isomorphic(compose(letter, True)[0], stored):
            raise ValueError(f"{letter}: closure differs from the stored graph")
    # Positive control: the six edges around a copy of A form such a cut.
    if not bad_shore(compose("P", True)[0], [], 6, bound=6):
        raise ValueError("control: no cut of size 6 found")
    print("blocks: bridgeless, girth 6, distances and three disjoint paths", flush=True)

    for length in (1, 2):
        for word in map("".join, product("PN", repeat=length)):
            graph, dangling = compose(word, False)
            if bad_shore(graph, dangling, 0):
                raise ValueError(f"strip {word}: small boundary")
            graph, dangling = compose(word, True)
            if bad_shore(graph, dangling, 6):
                raise ValueError(f"closure {word}: small cut")
            print(f"{word}: strip and closure pass", flush=True)


if __name__ == "__main__":
    main()
