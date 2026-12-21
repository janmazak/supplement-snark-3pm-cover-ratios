#!/usr/bin/env python3
"""Girth and cyclic connectivity of D(W) for all words over {P, C} of length 6 and 8."""

from itertools import product
from pathlib import Path
import sys

import networkx as nx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "families"))
from check_cuts import shore_at_most

# graph6 record and end-vertices (l1, l2, r1, r2, s) of P as printed in the paper.
P_G6 = b"Z?HOc_@?@?`??H?CG?S?G?GCG??C?K?A???@G_??G?G_??C??G@O??G??G?W"
P_PORTS = (9, 23, 18, 10, 16)
# The pentagon C, with the end-vertices in the order of the paper's figure.
C_EDGES = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0))
C_PORTS = (0, 1, 2, 4, 3)


def composition(word):
    pieces = {"P": (27, tuple(nx.from_graph6_bytes(P_G6).edges()), P_PORTS),
              "C": (5, C_EDGES, C_PORTS)}
    graph, ports, offset = nx.Graph(), [], 0
    for letter in word:
        order, edges, ends = pieces[letter]
        graph.add_edges_from((offset + u, offset + v) for u, v in edges)
        ports.append(tuple(offset + v for v in ends))
        offset += order
    length = len(word)
    for i in range(length):
        here, after = ports[i], ports[(i + 1) % length]
        graph.add_edges_from([(here[2], after[0]), (here[3], after[1])])
    graph.add_edges_from((ports[i][4], ports[i + length // 2][4])
                         for i in range(length // 2))
    return graph


def main():
    for length in (6, 8):
        for letters in product("PC", repeat=length):
            word = "".join(letters)
            graph = composition(word)
            if set(dict(graph.degree()).values()) != {3} or not nx.is_connected(graph):
                raise ValueError(f"{word}: not a connected cubic graph")
            if nx.girth(graph) != 5:
                raise ValueError(f"{word}: girth is not 5")
            # With girth 5 every shore containing a cycle has at least 5 vertices.
            if shore_at_most(graph, 5, 4) is not None:
                raise ValueError(f"{word}: cycle-separating cut below 5")
            side = shore_at_most(graph, 5, 5)
            if side is None or nx.is_forest(graph.subgraph(side)) \
                    or nx.is_forest(graph.subgraph(set(graph) - side)):
                raise ValueError(f"{word}: no cycle-separating cut of size 5")
        print(f"all {2 ** length} words of length {length}: girth 5, "
              "cyclic connectivity 5", flush=True)


if __name__ == "__main__":
    main()
