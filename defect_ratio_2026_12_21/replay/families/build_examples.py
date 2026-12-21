#!/usr/bin/env python3
"""Construct four small defect-positive members of the paper's families."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

import networkx as nx

REPLAY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPLAY / "cc5"))
from verify_d27_interval import ACTIVE, ACTIVE_PORTS


def petersen_prism():
    prism = nx.circular_ladder_graph(4)
    colors = nx.bipartite.color(prism)
    side = sorted(v for v in prism if colors[v] == colors[0])
    graph = prism.subgraph(set(prism) - set(side)).copy()
    petersen = nx.petersen_graph()
    ends = sorted(petersen[0])
    for i, vertex in enumerate(side):
        offset = 8 + 9 * i
        graph.add_edges_from((offset + u - 1, offset + v - 1)
                             for u, v in petersen.edges() if u != 0 and v != 0)
        graph.add_edges_from((offset + u - 1, v)
                             for u, v in zip(ends, sorted(prism[vertex])))
    return graph


def qn_ring():
    q = nx.read_graph6(REPLAY / "cc4/G32.g6")
    q.remove_edges_from([(2, 9), (20, 30)])
    # Label the eight vertices as in the neutral-pole matching certificate.
    neutral = [(2, 3), (2, 7), (3, 4), (3, 8), (4, 9),
               (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)]
    q.add_edges_from((u + 30, v + 30) for u, v in neutral)
    q.add_edges_from([(20, 34), (30, 35), (32, 2), (36, 9)])
    return q


def five_pole_ring():
    # This is the circular composition of twelve copies of the five-pole.
    graph = nx.Graph()
    incoming = tuple(ACTIVE_PORTS[i] for i in (0, 2))
    outgoing = tuple(ACTIVE_PORTS[i] for i in (1, 3))
    singleton = ACTIVE_PORTS[4]
    for i in range(12):
        offset = 27 * i
        next_offset = 27 * ((i + 1) % 12)
        graph.add_edges_from((offset + u, offset + v) for u, v in ACTIVE)
        graph.add_edges_from((offset + u, next_offset + v)
                             for u, v in zip(outgoing, incoming))
    graph.add_edges_from((27 * i + singleton, 27 * (i + 6) + singleton)
                         for i in range(6))
    return graph


def six_pole_closure():
    # The common-boundary replay checks this closure against the open block.
    return nx.read_graph6(REPLAY / "cc6/witnesses/P_closed.g6")


EXAMPLES = {
    # Word or construction with (order, girth, cyclic connectivity, defect).
    "cc3": (petersen_prism, (40, 5, 3, 12)),
    "cc4": (qn_ring, (40, 5, 4, 6)),
    "cc5": (five_pole_ring, (324, 5, 5, 36)),
    "cc6": (six_pole_closure, (118, 6, 6, 3)),
}


def graph6_record(graph):
    # NetworkX preserves node insertion order when it renumbers a graph.
    ordered = nx.Graph()
    ordered.add_nodes_from(sorted(graph))
    ordered.add_edges_from(graph.edges())
    return nx.to_graph6_bytes(ordered, header=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="directory for graph6 records")
    args = parser.parse_args()
    for name, (construct, (order, girth, cc, defect)) in EXAMPLES.items():
        graph = construct()
        if (len(graph) != order or not nx.is_connected(graph)
                or set(dict(graph.degree()).values()) != {3} or nx.girth(graph) != girth):
            raise ValueError(f"{name}: order, connectivity, cubicity or girth failed")
        record = graph6_record(graph)
        witness_file = Path(__file__).with_name(f"{name}.json")
        witness = json.loads(witness_file.read_text(encoding="ascii"))
        if record.decode("ascii").strip() != witness["input_graph6"]:
            raise ValueError(f"{name}: matching witness refers to a different labelled graph")
        if args.output is not None:
            args.output.mkdir(parents=True, exist_ok=True)
            (args.output / f"{name}.g6").write_bytes(record)
        edges = graph.number_of_edges()
        ratio = Fraction(edges - defect, edges)
        print(f"{name}: order={order}, {edges} edges, cubic, girth={girth}; "
              f"expected cc={cc}, df={defect}, m3={ratio}")


if __name__ == "__main__":
    main()
