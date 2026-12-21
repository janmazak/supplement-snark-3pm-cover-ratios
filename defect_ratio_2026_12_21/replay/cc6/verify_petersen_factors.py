#!/usr/bin/env python3
"""Check the projected bound on the Petersen graph used for cyclic connectivity six.

P has the outer cycle 0..4, the inner cycle 5,7,9,6,8 and the spokes i-(i+5).
C is the cycle 1,2,3,8,5,0. A C-odd factor is an edge set in which every
vertex has odd degree and every vertex off C has degree one. For three C-odd
factors and a vertex u of C, with entering cycle edge, third edge f and
leaving cycle edge, let k be the number of factors containing the leaving
edge and call u proper if each of the three edges lies in exactly one
factor. The script checks that

    sum over u in C of max(|k - 1|, [u not proper])
      + #{edges among 4-9, 6-9, 7-9 in no factor}  >=  3

for every triple, with equality for some triple.
"""
import sys
from itertools import product

EDGES = [(i, (i + 1) % 5) for i in range(5)] + [(5, 7), (7, 9), (9, 6), (6, 8), (8, 5)] \
    + [(i, i + 5) for i in range(5)]
CYCLE = [1, 2, 3, 8, 5, 0]


def main():
    idx = {frozenset(e): i for i, e in enumerate(EDGES)}
    on_c = set(CYCLE)
    factors = []
    for mask in range(1 << 15):
        deg = [0] * 10
        for i, (a, b) in enumerate(EDGES):
            if (mask >> i) & 1:
                deg[a] += 1
                deg[b] += 1
        if all(d % 2 for d in deg) and all(deg[v] == 1 for v in range(10) if v not in on_c):
            factors.append(mask)
    r = len(CYCLE)
    cyc = [idx[frozenset((CYCLE[i], CYCLE[(i + 1) % r]))] for i in range(r)]
    third = [next(i for i, e in enumerate(EDGES) if CYCLE[j] in e and i not in cyc) for j in range(r)]
    far = [idx[frozenset(e)] for e in ((4, 9), (6, 9), (7, 9))]
    best = None
    for tr in product(factors, repeat=3):
        cost = sum(1 for i in far if not any((m >> i) & 1 for m in tr))
        for j in range(r):
            mult = [sum((m >> i) & 1 for m in tr) for i in (cyc[j - 1], third[j], cyc[j])]
            proper = mult == [1, 1, 1]
            cost += max(abs(mult[2] - 1), 0 if proper else 1)
        if best is None or cost < best:
            best = cost
    matchings = sum(1 for m in factors if bin(m).count("1") == 5)
    print("C-odd factors:", len(factors), "of which perfect matchings:", matchings)
    print("minimum cost over all triples:", best)
    return 0 if (len(factors) == 24 and best == 3) else 1


if __name__ == "__main__":
    sys.exit(main())
