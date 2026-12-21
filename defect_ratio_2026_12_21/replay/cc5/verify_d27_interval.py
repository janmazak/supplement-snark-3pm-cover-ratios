#!/usr/bin/env python3
"""Independent bounded check of the two 5-poles for the 25/27 interval."""

from collections import Counter
from itertools import combinations, combinations_with_replacement

# Sorted internal edges of g28_132. The order indexes the witness masks.
ACTIVE = (
    (0, 7), (0, 15), (0, 19), (1, 5), (1, 14), (1, 25), (2, 4), (2, 10),
    (2, 21), (3, 5), (3, 6), (3, 7), (4, 11), (4, 17), (5, 22), (6, 18),
    (6, 21), (7, 8), (8, 12), (8, 16), (9, 10), (9, 13), (11, 12),
    (11, 15), (12, 14), (13, 19), (13, 26), (14, 24), (15, 16), (17, 18),
    (17, 22), (19, 20), (20, 23), (20, 25), (21, 22), (23, 24), (24, 26),
    (25, 26),
)
# The matching-mask coordinate order. The connectors use coordinates 0,2
# and 1,3, respectively; coordinate 4 is the singleton.
ACTIVE_PORTS = (9, 18, 23, 10, 16)
ACTIVE_MATCHING = ((1, 2, 28), (43822438548, 73074763041, 157443818570))
PENTAGON = ((0, 1), (0, 4), (1, 2), (2, 3), (3, 4))
PENTAGON_MATCHING = ((1, 14, 16), (20, 2, 9))


def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def check_active_geometry():
    proper = tuple(range(27))
    degrees = Counter(u for edge in ACTIVE for u in edge)
    degrees.update(ACTIVE_PORTS)
    if degrees != dict.fromkeys(proper, 3) or len(set(ACTIVE)) != 38:
        raise ValueError("bad active pole degrees or repeated edges")
    if any(u >= v for u, v in ACTIVE):
        raise ValueError("bad active pole edge order")
    if (9, 23) in ACTIVE or (10, 18) in ACTIVE:
        raise ValueError("adjacent owners on an active double connector")
    cycle = (0, 7, 8, 16, 15)
    if any(tuple(sorted(e)) not in ACTIVE for e in zip(cycle, cycle[1:] + cycle[:1])):
        raise ValueError("pentagon witness is invalid")

    adjacency = [0] * 27
    for u, v in ACTIVE:
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u
    boundary_trials = 0
    for size in range(5):
        for deleted in combinations(ACTIVE, size):
            boundary_trials += 1
            kept = adjacency.copy()
            for u, v in deleted:
                kept[u] ^= 1 << v
                kept[v] ^= 1 << u
            unseen = (1 << 27) - 1
            components = 0
            while unseen:
                pending = unseen & -unseen
                component = 0
                while pending:
                    vertex = pending & -pending
                    pending ^= vertex
                    unseen ^= vertex
                    component |= vertex
                    pending |= kept[vertex.bit_length() - 1] & unseen
                components += 1
                if unseen or components > 1:
                    order = component.bit_count()
                    twice_edges = sum((adjacency[v] & component).bit_count() for v in indices(component))
                    if twice_edges >= 2 * order and 3 * order - twice_edges < 5:
                        raise ValueError(f"too small cyclic boundary: {tuple(indices(component))}")
            if size == 0 and components != 1:
                raise ValueError("active pole is disconnected")
    return boundary_trials


def perfect_matchings(n, links, terminals):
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


def partial_matchings(edges, ports, order):
    matchings = {}
    for internal, boundary in perfect_matchings(order, edges, ports):
        if boundary.bit_count() % 2 != 1:
            raise ValueError("even boundary trace in an odd-order pole")
        matchings.setdefault(boundary, []).append(internal)
    return matchings


def words(key):
    return tuple(sum((mask >> port & 1) << j for j, mask in enumerate(key))
                 for port in range(5))


def height(a, b):
    return int(a == 0 and b.bit_count() == 2) - int(b == 0 and a.bit_count() == 2)


def charge(edge_count, key, internal):
    a, b, c = internal
    x, y, z = key
    return 2 * (edge_count - (a | b | c).bit_count()) + 5 - (x | y | z).bit_count()


def check_profiles():
    active_matchings = partial_matchings(ACTIVE, ACTIVE_PORTS, 27)
    records = sorted((boundary, mask) for boundary, layer in active_matchings.items() for mask in layer)
    minima = {}
    trials = 0
    for (x, a), (y, b), (z, c) in combinations_with_replacement(records, 3):
        trials += 1
        key = (x, y, z)
        q = charge(38, key, (a, b, c))
        if q < minima.get(key, 82):
            minima[key] = q
    table = {}
    for key, q in minima.items():
        p0, p1, p2, p3, _ = words(key)
        incoming = (p0.bit_count(), p2.bit_count())
        outgoing = (p1.bit_count(), p3.bit_count())
        if q < 5 or (q == 5 and incoming != (0, 2) and outgoing != (2, 0)):
            raise ValueError(f"shortfall without a compensating neighbour: {key}")
        if q < 8 and (incoming == (2, 0) or outgoing == (0, 2)):
            raise ValueError(f"too little charge at a receiving connector: {key}")
        left, right = height(p0, p2), height(p1, p3)
        if q < 6 + right - left:
            raise ValueError(f"active pole violates the potential: {key}")
        table[left, right] = min(q, table.get((left, right), 82))
    expected = ((10, 8, 10), (5, 6, 8), (10, 5, 10))
    if tuple(tuple(table[i, j] for j in (-1, 0, 1)) for i in (-1, 0, 1)) != expected:
        raise ValueError("incorrect charge table")
    if (len(records), len(minima), trials) != (192, 816, 1198144):
        raise ValueError("incomplete matching or triple enumeration")

    pentagon_matchings = partial_matchings(PENTAGON, tuple(range(5)), 5)
    for witness, matchings, edge_count, expected_charge, role, expected_words in (
        (ACTIVE_MATCHING, active_matchings, 38, 6, (0, 2, 1, 3, 4), (1, 4, 2, 4, 4)),
        (PENTAGON_MATCHING, pentagon_matchings, 5, 0, (0, 1, 2, 4, 3), (1, 2, 2, 4, 2)),
    ):
        key, internal = witness
        if not all(mask in matchings[boundary] for boundary, mask in zip(key, internal)):
            raise ValueError("bad attaining partial matching")
        if charge(edge_count, key, internal) != expected_charge:
            raise ValueError("bad attaining charge")
        port_words = words(key)
        if tuple(port_words[i] for i in role) != expected_words:
            raise ValueError("bad attaining connector words")
    return trials


if __name__ == "__main__":
    print(f"Boundary condition and pentagon verified over {check_active_geometry()} deletions.")
    print(f"Verified the block bounds over {check_profiles()} triples and both attaining states.")
