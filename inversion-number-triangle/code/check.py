"""Checks for the theorem inv(tri^k(D)) = k. Needs only Python 3; runs in under a minute.

Vertices of tri^k(TT_1) are labelled -k..k. The arc between a < b points from a to b, except for
the k pairs {-j, j}, where it points from j to -j. So -k is the vertex "v" of the last step, and
k is the vertex "u".
"""
import itertools
import random


def arc(a, b):
    """True if the arc between a and b points from a to b."""
    return (a < b) != (a == -b)


def acyclic(vs, points):
    """A tournament has no cycle exactly when its out-degrees are 0, 1, 2, ..."""
    return sorted(sum(points(a, b) for b in vs if b != a) for a in vs) == list(range(len(vs)))


def direct(k):
    """The inversion number from the definition: the fewest sets whose inversion removes all cycles."""
    V = range(-k, k + 1)
    sets = [frozenset(v for i, v in enumerate(V) if m >> i & 1) for m in range(1 << len(V))]
    sets = [X for X in sets if len(X) >= 2]
    for size in range(k + 1):
        for family in itertools.combinations(sets, size):
            if acyclic(V, lambda a, b: arc(a, b) != (sum(a in X and b in X for X in family) % 2 == 1)):
                return size


def one_case(k, order, diag):
    """For an order and a diagonal, do the step of the proof. Return the case and if the claim holds."""
    pos = {x: i for i, x in enumerate(order)}

    def M(a, b):
        return diag[a] if a == b else int(arc(a, b) != (pos[a] < pos[b]))

    def fits(N, vs):  # does N record the disagreement with some order of vs?
        return acyclic(vs, lambda a, b: arc(a, b) != bool(N(a, b)))

    inner = range(-k + 1, k)
    core = range(-k + 2, k - 1)
    for c in (k, -k):
        if diag[c]:
            return "case 1", fits(lambda a, b: (M(a, b) + M(a, c) * M(c, b)) % 2, inner)
    if pos[-k] < pos[k]:
        return "case 2", fits(lambda a, b: (M(a, b) + M(a, k) * M(k, b) + M(a, -k) * M(-k, b)) % 2, inner)
    w = -(k - 1)
    c = k if pos[k] < pos[w] else -k
    return "case 3", M(c, w) == 1 and fits(
        lambda a, b: (M(a, b) + M(a, w) * M(c, b) + M(a, c) * M(w, b) + M(w, w) * M(a, c) * M(c, b)) % 2, core)


for k in range(4):  # k = 3 takes most of the time
    value = direct(k)
    print("inversion number from the definition: k =", k, "gives", value)
    assert value == k

for k in (2, 3):
    count = {}
    for order in itertools.permutations(range(-k, k + 1)):
        for bits in itertools.product((0, 1), repeat=3):
            diag = dict.fromkeys(range(-k, k + 1), 0)
            diag[k], diag[-k], diag[-(k - 1)] = bits
            case, good = one_case(k, order, diag)
            assert good
            count[case] = count.get(case, 0) + 1
    print("steps of the proof, all orders: k =", k, count)

random.seed(1)
for k in (5, 8):
    count = {}
    for _ in range(20000):
        order = random.sample(range(-k, k + 1), 2 * k + 1)
        case, good = one_case(k, order, {v: int(random.random() < 0.3) for v in order})
        assert good
        count[case] = count.get(case, 0) + 1
    print("steps of the proof, random orders: k =", k, count)
print("all checks passed")
