"""The blocks P6 and N6, built from the description in the paper.

A strip is (graph, dangling): a graph on the vertices and a list of the
end-vertices of its dangling edges, three for the left connector and then
three for the right connector.
"""

import networkx as nx

# The flower snark J5 with the labels of the paper's figure.
J5_EDGES = ([(c, (c + 1) % 10) for c in range(10)]
            + [(10 + c, 10 + (c + 1) % 5) for c in range(5)]
            + [(15 + c, w) for c in range(5) for w in (10 + c, c, 5 + c)])
# A = J5 - {1, 10}: end-vertices (l1, l2, l3) and (r1, r2, r3).
A_LEFT = (11, 14, 15)
A_RIGHT = (0, 2, 16)


def block(base, cycle):
    """Superpose A along the cycle of the base graph and open it at u0."""
    length = len(cycle)
    used = {frozenset((cycle[i], cycle[(i + 1) % length])) for i in range(length)}
    graph = nx.Graph()
    graph.add_nodes_from(("b", v) for v in base)
    graph.add_edges_from((("b", u), ("b", v)) for u, v in base.edges()
                         if frozenset((u, v)) not in used)
    for i in range(length):
        graph.add_edges_from((("a", i, u), ("a", i, v)) for u, v in J5_EDGES
                             if not {u, v} & {1, 10})
    for i in range(length):
        graph.add_edge(("b", cycle[i]), ("a", i, A_LEFT[2]))
        if i > 0:
            graph.add_edges_from((("a", i - 1, A_RIGHT[j]), ("a", i, A_LEFT[j]))
                                 for j in (0, 1))
            graph.add_edge(("a", i - 1, A_RIGHT[2]), ("b", cycle[i]))
    left = [("a", 0, A_LEFT[0]), ("a", 0, A_LEFT[1]), ("b", cycle[0])]
    right = [("a", length - 1, A_RIGHT[j]) for j in range(3)]
    graph = nx.convert_node_labels_to_integers(graph, label_attribute="name")
    index = {data["name"]: v for v, data in graph.nodes(data=True)}
    return graph, [index[v] for v in left + right]


def blocks():
    petersen = nx.petersen_graph()
    rest = petersen.subgraph(set(petersen) - {0} - set(petersen[0]))
    hexagon = [u for u, _ in nx.find_cycle(rest)]
    return {"P": block(petersen, hexagon), "N": block(nx.complete_graph(4), [0, 1, 2])}


def compose(word, closed):
    """Join the blocks of the word; close the circle if closed is true."""
    pieces = blocks()
    graph, ends = nx.Graph(), []
    for letter in word:
        part, dangling = pieces[letter]
        offset = len(graph)
        graph.add_nodes_from(offset + v for v in part)
        graph.add_edges_from((offset + u, offset + v) for u, v in part.edges())
        ends.append([offset + v for v in dangling])
    for i in range(len(word) - 1):
        graph.add_edges_from(zip(ends[i][3:], ends[i + 1][:3]))
    if closed:
        graph.add_edges_from(zip(ends[-1][3:], ends[0][:3]))
        return graph, []
    return graph, ends[0][:3] + ends[-1][3:]
