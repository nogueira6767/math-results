"""Exact checks for README.md. Needs networkx. Runs in about a minute."""
import itertools
from fractions import Fraction as Q

import networkx as nx

# coefficients t_N of tanh x, from tanh' = 1 - tanh^2
t = [Q(0)] * 24
for k in range(23):
    t[k + 1] = (Q(int(k == 0)) - sum(t[i] * t[k - i] for i in range(k + 1))) / (k + 1)


def pfaffian(B, S):
    if not S:
        return 1
    return sum((-1) ** (i - 1) * B[S[0]][S[i]] * pfaffian(B, S[1:i] + S[i + 1:])
               for i in range(1, len(S)) if B[S[0]][S[i]])


def average_from_definition(g):
    """Coefficients of w1^(n-2k) w2^k in the average of det(w1 I + s B) over all labellings."""
    V, n, count = list(g), len(g), 0
    total = [0] * (n // 2 + 1)
    for lab in itertools.permutations(range(n)):
        B = [[0] * n for _ in V]
        for a, b in g.edges():
            i, j = V.index(a), V.index(b)
            B[i][j] = 1 if lab[i] < lab[j] else -1
            B[j][i] = -B[i][j]
        for k in range(n // 2 + 1):
            total[k] += sum(pfaffian(B, S) ** 2 for S in itertools.combinations(range(n), 2 * k))
        count += 1
    return [Q(x, count) for x in total]


def matching(g):
    n = g.number_of_nodes()
    if g.number_of_edges() == 0:
        return [1] + [0] * (n // 2)
    e = max(g.edges(), key=lambda e: g.degree(e[0]) + g.degree(e[1]))
    h = g.copy(); h.remove_edge(*e); a = matching(h)
    h = g.copy(); h.remove_nodes_from(e); b = [0] + matching(h)
    get = lambda p, i: p[i] if i < len(p) else 0
    return [get(a, i) + get(b, i) for i in range(n // 2 + 1)]


def average(g):
    """Theorem 6.3 of the paper, for graphs with at most one cycle."""
    r, cycles = [Q(x) for x in matching(g)], nx.cycle_basis(g)
    assert len(cycles) <= 1
    if cycles and len(cycles[0]) % 2 == 0:
        L = len(cycles[0]); h = g.copy(); h.remove_nodes_from(cycles[0])
        for i, x in enumerate(matching(h)):
            r[i + L // 2] += 2 * t[L - 1] * x
    return r


def unicyclic(n):
    for T in nx.nonisomorphic_trees(n):
        for a, b in itertools.combinations(range(n), 2):
            if not T.has_edge(a, b):
                g = T.copy(); g.add_edge(a, b)
                yield g


for n in (3, 4, 5):
    graphs = list(unicyclic(n))
    assert all(average_from_definition(g) == average(g) for g in graphs)
    print(f"n={n}: definition agrees with Theorem 6.3 on {len(graphs)} graphs")
assert average_from_definition(nx.cycle_graph(6)) == average(nx.cycle_graph(6))
print("C6: definition agrees with Theorem 6.3")

s = {g: 2 + 2 * t[g - 1] for g in range(4, 24, 2)}
assert all(1 < v < 3 and v != 2 for v in s.values())
for n in (4, 6, 8):
    count = 0
    for g in unicyclic(n):
        c, d = average(g)[n // 2], []
        for v in g:
            h = g.copy(); h.remove_node(v); d.append(average(h)[(n - 2) // 2])
        if min(k for _, k in g.degree()) == 2:
            assert c == s[n] and set(d) == {n // 2}
        else:
            assert min(d) == c
        count += 1
    print(f"n={n}: Remark 6.10 formula holds for all {count} graphs (some repeated)")
print("all checks passed")
