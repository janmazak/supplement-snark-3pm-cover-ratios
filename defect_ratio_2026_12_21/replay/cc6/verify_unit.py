#!/usr/bin/env python3
"""Check the unit inequality used for cyclic connectivity six.

The flower snark J5 has the cycles 0..9 and 10..14 and the vertices 15+i
joined to i, 5+i, 10+i. Y = J5 - {1, 10}; its left end-vertices are
(11, 14, 15) and its right end-vertices (0, 2, 16). The unit Z consists of
Y and a new vertex X joined to 15. Its dangling edges are, in order,
  entering connector: at 11, at 14, at X;   base edge f: at X;
  leaving connector:  at 0, at 2, at 16.

For three perfect matchings (a labelling) of Z let s, t be the labellings
of the entering and leaving connectors, let c count the uncovered edges
among the 25 links, the three leaving dangling edges and f, let k be the
number of matchings using an odd number of leaving dangling edges, and call
the unit proper if one matching is odd on the entering connector only,
another uses f and is odd on neither connector, and the third is odd on the
leaving connector only. With h(u) = 1 when the three labels of u are
singletons and at least two agree, and h(u) = 0 otherwise, the script checks

    c + h(t) - h(s) >= max(|k - 1|, [not proper])

for all triples of perfect matchings with c <= 2, and that equality
0 occurs. When c >= 3 the left side is at least 2, which bounds the
right side.
"""
import sys
from itertools import combinations_with_replacement


def build():
    edges = [(i, (i + 1) % 10) for i in range(10)]
    edges += [(10 + i, 10 + (i + 1) % 5) for i in range(5)]
    for i in range(5):
        edges += [(15 + i, i), (15 + i, 5 + i), (15 + i, 10 + i)]
    X = 20
    links = [e for e in edges if 1 not in e and 10 not in e] + [(X, 15)]
    dangling = [11, 14, X, X, 0, 2, 16]          # positions 0..6 as in the docstring
    return links, dangling, X


def perfect_matchings(links, dangling):
    verts = sorted({v for e in links for v in e})
    adj = {v: [] for v in verts}
    for i, (a, b) in enumerate(links):
        adj[a].append((b, i))
        adj[b].append((a, i))
    dang = {v: [] for v in verts}
    for j, v in enumerate(dangling):
        dang[v].append(j)
    out = []

    def rec(covered, lm, dm):
        rest = [v for v in verts if v not in covered]
        if not rest:
            out.append((lm, dm))
            return
        v = rest[0]
        for j in dang[v]:
            rec(covered | {v}, lm, dm | (1 << j))
        for w, i in adj[v]:
            if w not in covered:
                rec(covered | {v, w}, lm | (1 << i), dm)

    rec(frozenset(), 0, 0)
    return out


def h(labels):
    return 1 if all(len(a) == 1 for a in labels) and len(set(labels)) < 3 else 0


def main():
    links, dangling, _ = build()
    assert len(links) == 25
    pms = perfect_matchings(links, dangling)
    worst = None
    zero = False
    checked = [0, 0, 0]
    for tr in combinations_with_replacement(pms, 3):
        union = tr[0][0] | tr[1][0] | tr[2][0]
        ports_used = tr[0][1] | tr[1][1] | tr[2][1]
        c = 25 - bin(union).count("1") + 4 - bin(ports_used >> 3).count("1")
        if c >= 3:
            continue
        checked[c] += 1
        lab = [frozenset(j for j in range(3) if (tr[j][1] >> p) & 1) for p in range(7)]
        s, f, t = tuple(lab[0:3]), lab[3], tuple(lab[4:7])
        odd_in = [sum(1 for a in s if j in a) % 2 for j in range(3)]
        odd_out = [sum(1 for a in t if j in a) % 2 for j in range(3)]
        on_f = [1 if j in f else 0 for j in range(3)]
        for j in range(3):                       # parity relation used in the paper
            assert odd_in[j] + on_f[j] + odd_out[j] in (1, 3)
        k = sum(odd_out)
        proper = sorted(zip(odd_in, on_f, odd_out)) == [(0, 0, 1), (0, 1, 0), (1, 0, 0)]
        slack = c + h(t) - h(s) - max(abs(k - 1), 0 if proper else 1)
        if worst is None or slack < worst:
            worst = slack
        if c == 0 and proper and k == 1 and h(t) == h(s):
            zero = True
    print("perfect matchings of the unit:", len(pms))
    print("checked triples at costs 0, 1, 2:", *checked)
    print("minimum slack of the unit inequality:", worst)
    print("a proper labelling with cost zero exists:", zero)
    return 0 if (len(pms) == 165 and worst == 0 and zero) else 1


if __name__ == "__main__":
    sys.exit(main())
