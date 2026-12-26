"""Exact test of Theorem 6.3 of arXiv:2612.29742 for all graphs, not only unicyclic ones.
Needs networkx and numpy. Compares the definition (average over all labellings) with the formula for
every graph with at most 7 vertices and some graphs with 8 vertices, including graphs with two
disjoint 4-cycles. Runs in about a minute."""
import itertools
import random
from fractions import Fraction as Q
from math import factorial

import networkx as nx
import numpy as np
from networkx.generators.atlas import graph_atlas_g

t = [Q(0)] * 10  # coefficients of tanh x
for k in range(9):
    t[k + 1] = (Q(int(k == 0)) - sum(t[i] * t[k - i] for i in range(k + 1))) / (k + 1)


def from_definition(g, chunk=5040):
    """Coefficients of w1^(n-2k) w2^k in the average of det(w1 I + s B), by Newton's identities."""
    g = nx.convert_node_labels_to_integers(g)
    n = len(g)
    A = np.zeros((n, n), dtype=np.int64)
    for a, b in g.edges():
        A[a, b] = A[b, a] = 1
    total = [0] * (n // 2 + 1)
    P = np.array(list(itertools.permutations(range(n))), dtype=np.int64).reshape(-1, n)
    for lab in np.array_split(P, max(1, len(P) // chunk)):
        B = A * np.sign(lab[:, None, :] - lab[:, :, None])
        S = B @ B
        # e_k of -(eigenvalues of B^2), each counted once: det(I + yB) = exp(-sum y^2k tr B^2k / 2k)
        e, power, traces = [np.ones(len(lab), dtype=np.int64)], S, []
        for k in range(1, n // 2 + 1):
            traces.append(np.trace(power, axis1=1, axis2=2))
            power = power @ S
            num = -sum(traces[j - 1] * e[k - j] for j in range(1, k + 1))
            assert (num % (2 * k) == 0).all()
            e.append(num // (2 * k))
        for k in range(n // 2 + 1):
            total[k] += int(e[k].sum())
    return [Q(x, factorial(n)) for x in total]


def matching(g):
    edges = list(g.edges())
    if not edges:
        return [1]
    a, b = edges[0]
    h = g.copy(); h.remove_edge(a, b); p = matching(h)
    h = g.copy(); h.remove_nodes_from((a, b)); q = [0] + matching(h)
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))]


def formula(g):
    n = len(g)
    cycles = [frozenset(c) for c in nx.simple_cycles(g) if len(c) % 2 == 0]
    r = [Q(0)] * (n // 2 + 1)

    # list the families of disjoint cycles one cycle at a time
    def families(i, used, weight):
        h = g.copy(); h.remove_nodes_from(used)
        for k, x in enumerate(matching(h)):
            r[k + len(used) // 2] += weight * x
        for j in range(i, len(cycles)):
            if not cycles[j] & used:
                families(j + 1, used | cycles[j], weight * 2 * t[len(cycles[j]) - 1])

    families(0, frozenset(), Q(1))
    return r


count = 0
for g in graph_atlas_g():
    if len(g):
        assert from_definition(g) == formula(g), g.edges()
        count += 1
print(f"Theorem 6.3 holds for all {count} graphs with 1 to 7 vertices")
two = nx.disjoint_union(nx.cycle_graph(4), nx.cycle_graph(4))
special = [two, nx.cycle_graph(8), nx.hypercube_graph(3), nx.complete_bipartite_graph(4, 4), nx.wheel_graph(8)]
random.seed(1)
for _ in range(15):
    h = two.copy()
    h.add_edges_from(random.sample(list(nx.non_edges(h)), random.randint(1, 7)))
    special.append(h)
assert all(from_definition(g) == formula(g) for g in special)
print(f"Theorem 6.3 holds for {len(special)} graphs with 8 vertices")
