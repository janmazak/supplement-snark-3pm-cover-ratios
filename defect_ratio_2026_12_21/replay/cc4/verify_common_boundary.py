"""Replay the Q and neutral four-pole common-boundary witnesses."""

from pathlib import Path

import networkx as nx

G = nx.from_graph6_bytes(Path(__file__).with_name("G32.g6").read_bytes().strip())
deleted = {tuple(sorted(e)) for e in ((2, 9), (20, 30))}
q_links = sorted(tuple(sorted(e)) for e in G.edges() if tuple(sorted(e)) not in deleted)
q_ports = [2, 9, 20, 30]

def check(vertices, links, ports, link_masks, terminal_masks, charged_ports):
    for layer, (link_mask, terminal_mask) in enumerate(zip(link_masks, terminal_masks)):
        degree = dict.fromkeys(vertices, 0)
        for i, (u, v) in enumerate(links):
            if link_mask >> i & 1:
                degree[u] += 1
                degree[v] += 1
        for i, v in enumerate(ports):
            if terminal_mask >> i & 1:
                degree[v] += 1
        assert set(degree.values()) == {1}, (layer, degree)
    uncovered = [e for i, e in enumerate(links)
                 if not any(mask >> i & 1 for mask in link_masks)]
    uncovered += [ports[i] for i in charged_ports
                  if not any(mask >> i & 1 for mask in terminal_masks)]
    return uncovered

q_uncovered = check(list(G.nodes()), q_links, q_ports,
                    [0x11a2a8086809, 0x121c4495124a, 0x2625114245a4],
                    [0xf, 0, 0], [2, 3])
assert q_uncovered == [(1,18), (6,26), (8,29), (11,21), (22,23), (28,31)]

n_links = [(2,3),(2,7),(3,4),(3,8),(4,9),(5,7),(5,8),(6,8),(6,9),(7,9)]
n_uncovered = check(list(range(2,10)), n_links, [4,5,2,6],
                    [0x208, 0xb1, 0x146], [0xf, 0, 0], [2, 3])
assert not n_uncovered
print("PASS Q and N4 common-boundary witnesses")
