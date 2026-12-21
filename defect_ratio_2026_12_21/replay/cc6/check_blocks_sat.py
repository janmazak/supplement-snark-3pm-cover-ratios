#!/usr/bin/env python3
"""Direct SAT replay of the lower bounds in Lemma lem:cc6blocks."""

from itertools import combinations, product

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from blocks import blocks

# Lopsided: three singleton labels, at least two of them equal.
LOPSIDED = [t for t in product(range(3), repeat=3) if len(set(t)) < 3]


def labelling_exists(block, left_lopsided, right_lopsided, bound):
    """Is there a 3-PM-labelling with at most bound uncovered assigned edges?"""
    graph, dangling = block
    variables = IDPool()
    edges = [("edge", u, v) for u, v in graph.edges()]
    ends = [("end", i) for i in range(6)]
    label = {e: [variables.id((e, k)) for k in range(3)] for e in edges + ends}
    clauses = []
    for v in graph:
        incident = [e for e in edges if v in e[1:]]
        incident += [ends[i] for i, w in enumerate(dangling) if w == v]
        for k in range(3):
            choices = [label[e][k] for e in incident]
            clauses.append(choices)
            clauses.extend([-a, -b] for a, b in combinations(choices, 2))

    for side, wanted in ((0, left_lopsided), (3, right_lopsided)):
        selectors = []
        for pattern in LOPSIDED:
            selector = variables.id((side, pattern))
            selectors.append(selector)
            literals = [label[ends[side + j]][k] * (1 if pattern[j] == k else -1)
                        for j in range(3) for k in range(3)]
            clauses.extend([-selector, x] for x in literals)
            clauses.append([selector] + [-x for x in literals])
        if wanted:
            clauses.append(selectors)
        else:
            clauses.extend([-s] for s in selectors)

    # Assigned edges are the edges of the block and the right dangling edges.
    missed = []
    for e in edges + ends[3:]:
        missed.append(variables.id(("missed", e)))
        clauses.append([missed[-1], *label[e]])
    clauses.extend(CardEnc.atmost(missed, bound=bound, vpool=variables).clauses)
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        return solver.solve()


def main():
    pieces = blocks()
    claims = [("P", False, True, 2), ("P", True, False, 4), ("P", False, False, 3),
              ("P", True, True, 3), ("N", True, False, 1)]
    for letter, left, right, minimum in claims:
        if labelling_exists(pieces[letter], left, right, minimum - 1):
            raise ValueError(f"{letter} lopsided=({left},{right}): below {minimum}")
        attained = labelling_exists(pieces[letter], left, right, minimum)
        print(f"{letter}6 left lopsided={left} right lopsided={right}: at least "
              f"{minimum} uncovered (value attained: {attained})", flush=True)


if __name__ == "__main__":
    main()
