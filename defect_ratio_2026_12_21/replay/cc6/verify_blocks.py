#!/usr/bin/env python3
"""Check saved local edge-mask witnesses and their closed-template transport."""
from collections import Counter
import hashlib
import json
from pathlib import Path

import networkx as nx

ROOT = Path(__file__).resolve().parent


def verify(path, components):
    data = json.loads(path.read_text())
    records = data['variables']
    edges = {tuple(sorted(x['edge'])): x for x in records}
    assert len(edges) == len(records)
    costs = []
    for offset, internal_n, template in components:
        end = offset + internal_n + 6
        local = {e: x for e, x in edges.items()
                 if offset <= e[0] < end and offset <= e[1] < end}
        degree = Counter()
        layer_degree = Counter()
        neighbors = {}
        masks = {}
        internal_edges = set()
        uncovered = excess = 0
        for (a, b), x in local.items():
            assert a != b and 0 <= x['layer_mask'] <= 7
            degree[a] += 1
            degree[b] += 1
            for c in range(3):
                if x['layer_mask'] & (1 << c):
                    layer_degree[a, c] += 1
                    layer_degree[b, c] += 1
            terminal = b if b >= offset + internal_n else None
            if terminal is None:
                internal_edges.add((a - offset, b - offset))
            else:
                assert a < offset + internal_n
                neighbors[terminal] = a - offset
                masks[terminal] = x['layer_mask']
            charged = terminal is None or terminal >= offset + internal_n + 3
            assert x['charged'] == charged
            if charged:
                uncovered += x['layer_mask'] == 0
                excess += max(0, x['layer_mask'].bit_count() - 1)
        assert set(degree) == set(range(offset, end))
        for v in range(offset, end):
            internal = v < offset + internal_n
            assert degree[v] == (3 if internal else 1)
            for c in range(3):
                assert layer_degree[v, c] == 1 if internal else layer_degree[v, c] <= 1
        left = [offset + internal_n + i for i in range(3)]
        right = [offset + internal_n + 3 + i for i in range(3)]
        closed_edges = set(internal_edges)
        for l, r in zip(left, right):
            edge = tuple(sorted((neighbors[l], neighbors[r])))
            assert edge[0] != edge[1] and edge not in closed_edges
            closed_edges.add(edge)
        graph = nx.from_graph6_bytes(template.read_bytes().strip())
        assert set(tuple(sorted(e)) for e in graph.edges()) == closed_edges
        costs.append(dict(uncovered=uncovered, positive_excess=excess,
                          left=[masks[t] for t in left], right=[masks[t] for t in right]))
    assert sum((n * 3 + 6) // 2 for _, n, _ in components) == len(records)
    assert sum(x['uncovered'] for x in costs) == data['charged_uncovered']
    assert sum(x['positive_excess'] for x in costs) == data['charged_positive_excess']
    return dict(sha256=hashlib.sha256(path.read_bytes()).hexdigest(), components=costs)


out = ROOT / 'witnesses'
common = verify(out / 'common_boundary.json', [(0, 118, out / 'P_closed.g6'),
                                     (124, 58, out / 'N_closed.g6')])
assert [x['uncovered'] for x in common['components']] == [3, 0]
assert all(x['left'] == x['right'] == [4, 2, 4] for x in common['components'])
print(json.dumps(common, sort_keys=True))
