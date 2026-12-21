#!/usr/bin/env python3
"""Check the local excess bound for the 4-pole Q.

Q is G32 minus the links 2-9 and 20-30; the vertices 2, 9 carry the left
dangling edges and 20, 30 the right ones. For three perfect matchings of Q,
the excess of an edge contained in m of them is max(m - 1, 0). The script
enumerates all perfect matchings of the multipole and minimises the total
excess over all triples, for the links together with the right dangling
edges (the assigned edges of Q). The paper uses that this minimum is 6.

Usage: verify_local_excess.py G32.g6
"""
import sys
from itertools import combinations_with_replacement

import networkx as nx


def perfect_matchings(n, links, terminals):
    """Yield (link bitmask, dangling-edge bitmask) for every perfect matching."""
    adj = [[] for _ in range(n)]
    for i, (a, b) in enumerate(links):
        adj[a].append((b, i))
        adj[b].append((a, i))
    dang = {t: j for j, t in enumerate(terminals)}
    out = []

    def rec(covered, lm, dm):
        v = 0
        while v < n and (covered >> v) & 1:
            v += 1
        if v == n:
            out.append((lm, dm))
            return
        if v in dang:
            rec(covered | (1 << v), lm, dm | (1 << dang[v]))
        for w, i in adj[v]:
            if not (covered >> w) & 1:
                rec(covered | (1 << v) | (1 << w), lm | (1 << i), dm)

    rec(0, 0, 0)
    return out


def main(path):
    g = nx.from_graph6_bytes(open(path, "rb").read().strip())
    removed = {frozenset((2, 9)), frozenset((20, 30))}
    links = [tuple(e) for e in g.edges() if frozenset(e) not in removed]
    terminals = [2, 9, 20, 30]                      # left, left, right, right
    assert g.number_of_nodes() == 32 and len(links) == 46
    pms = perfect_matchings(32, links, terminals)
    right = 0b1100
    # combine links and right dangling edges into one mask of assigned edges
    masks = [lm | ((dm & right) << 44) for lm, dm in pms]
    best = None
    for a, b, c in combinations_with_replacement(masks, 3):
        ab = a & b
        # excess = (#edges in >= 2 matchings) + (#edges in all 3)
        ex = bin(ab | (a & c) | (b & c)).count("1") + bin(ab & c).count("1")
        if best is None or ex < best:
            best = ex
    print("perfect matchings of Q:", len(pms))
    print("minimum excess on the 48 assigned edges:", best)
    return 0 if (len(pms) == 208 and best == 6) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
