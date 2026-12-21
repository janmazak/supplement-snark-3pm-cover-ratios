#!/usr/bin/env python3
"""Bounded labelled-edge check for the proposed structural definition of Q."""

import json
from pathlib import Path

import networkx as nx
from networkx.readwrite import graph6

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "q_definition.json"
G6_FILE = ROOT / "G32.g6"

cert = json.loads(CERT.read_text())
g6 = cert["graph6_base"]
file_g6 = G6_FILE.read_text().strip()
assert g6 == file_g6
G = graph6.from_graph6_bytes(g6.encode("ascii"))
canonical = graph6.to_graph6_bytes(G, header=True).decode("ascii").strip()
assert canonical.startswith(">>graph6<<") and canonical[len(">>graph6<<"):] == g6
assert set(G) == set(range(32))
assert G.number_of_edges() == 48
assert set(dict(G.degree()).values()) == {3}

# Maps from the standard labels of Petersen - {0,1} into the three copies.
maps = [
    {2: 12, 3: 14, 4: 0, 5: 16, 6: 15, 7: 13, 8: 17, 9: 3},
    {2: 20, 3: 1, 4: 11, 5: 22, 6: 19, 7: 23, 8: 18, 9: 21},
    {2: 30, 3: 6, 4: 8, 5: 28, 6: 27, 7: 31, 8: 26, 9: 29},
]
P = nx.petersen_graph()
P.remove_nodes_from([0, 1])
for mapping in maps:
    image_edges = {tuple(sorted((mapping[u], mapping[v]))) for u, v in P.edges()}
    induced_edges = {
        tuple(sorted(e))
        for e in G.subgraph(mapping.values()).edges()
    }
    assert image_edges == induced_edges

# Ordered connector images and their exact external attachments.
assert (maps[0][4], maps[0][5]) == (0, 16)
assert (maps[0][2], maps[0][6]) == (12, 15)
assert (maps[1][4], maps[1][5]) == (11, 22)
assert (maps[1][2], maps[1][6]) == (20, 19)
assert (maps[2][4], maps[2][5]) == (8, 28)
assert (maps[2][2], maps[2][6]) == (30, 27)

tree_and_join_edges = {
    (2, 4), (2, 24), (4, 5), (4, 10), (2, 9), (24, 7), (24, 25),
    (0, 10), (5, 16), (12, 25), (7, 15),
    (10, 11), (5, 22), (9, 19), (20, 30),
    (25, 8), (7, 28), (9, 27),
}
tree_and_join_edges = {tuple(sorted(e)) for e in tree_and_join_edges}
internal_edges = set().union(*(
    {tuple(sorted(e)) for e in G.subgraph(m.values()).edges()} for m in maps
))
assert internal_edges.isdisjoint(tree_and_join_edges)
assert internal_edges | tree_and_join_edges == {
    tuple(sorted(e)) for e in G.edges()
}

deleted = {tuple(sorted(e)) for e in cert["deleted_edges_Q"]}
assert deleted == {(2, 9), (20, 30)}
Q = G.copy()
Q.remove_edges_from(deleted)
assert Q.number_of_edges() == 46
assert cert["Q"] == {"L": [2, 9], "R": [20, 30]}
assert not Q.has_edge(2, 9) and not Q.has_edge(20, 30)

print("PASS: graph6 round trip, all 48 labelled edges, three ordered N copies, and Q deletions")
