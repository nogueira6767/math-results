"""Integer constraint matrix of the Step 2 program, in the original units (h_a, f(a,b,s)).

Row = (name, {var: int coeff}, rhs), meaning  coeff.x >= rhs  (GE rows)  or  coeff.x = rhs  (EQ rows).
All variables are >= 0.  Names are what the certificate stores.
"""
from math import comb

def variables(m, r):
    V = [('h', a) for a in range(m + 1)]
    for a in range(m + 1):
        for s in range(2, m - a + 1):          # target column a+s <= m
            for b in range(s - 1, r + 1):      # target row b-s+1 >= 0
                V.append(('f', a, b, s))
    return V

def program(m, r, g, use_c4=True):
    V = variables(m, r)
    idx = {v: j for j, v in enumerate(V)}
    GE, EQ = [], []

    def dimZ(S, a, b, mult, row):              # row += mult * dim Z_S(a,b)
        row[('h', a)] = row.get(('h', a), 0) + mult * comb(r, b)
        for s in range(2, S + 1):
            v = ('f', a, b, s)
            if v in idx: row[v] = row.get(v, 0) - mult

    def dimB(S, a, b, mult, row):              # row += mult * dim B_S(a,b)
        for s in range(2, S + 1):
            v = ('f', a - s, b + s - 1, s)
            if v in idx: row[v] = row.get(v, 0) + mult

    Smax = max(m, r + 1)
    # (C1)
    for a in range(m + 1):
        for b in range(r + 1):
            row = {}
            dimZ(Smax, a, b, 1, row); dimB(Smax, a, b, -1, row)
            GE.append((f'C1:{a}:{b}', row, 0))
    # (C2)
    EQ.append(('h0', {('h', 0): 1}, 1)); EQ.append(('hm', {('h', m): 1}, 1))
    EQ.append(('h1', {('h', 1): 1}, g)); EQ.append(('hm1', {('h', m - 1): 1}, g))
    for a in range(m + 1):
        if a < m - a: EQ.append((f'sym:{a}', {('h', a): 1, ('h', m - a): -1}, 0))
    EQ.append(('euler', {('h', a): (-1) ** a for a in range(m + 1)}, 0))
    for a in range(1, m): GE.append((f'dix:{a}', {('h', a): 1}, 2))
    for a in range(m + 1): GE.append((f'hcap:{a}', {('h', a): -1}, -comb(m, a)))
    GE.append(('h2cap', {('h', 2): -1}, -(comb(m, 2) - (m - g))))
    # (C3)
    GE.append(('h2r', {('h', 2): 1}, r))
    for b in range(1, r + 1):
        for s in range(2, m + 1):
            if ('f', 0, b, s) in idx:
                EQ.append((f'f0:{b}:{s}', {('f', 0, b, s): 1}, comb(r, b) if s == 2 else 0))
    # (C4); S beyond the last possible differential only repeats rows
    if use_c4:
        for a in range(m + 1):
            for S in range(2, min(m - a, r + 1) + 1):
                for b in range(1, r + 1):
                    row = {}
                    dimZ(S, a, b - 1, r - b + 1, row); dimZ(S, a, b, -b, row)
                    row = {v: c for v, c in row.items() if c}
                    GE.append((f'Z:{a}:{S}:{b}', row, 0))
            for S in range(2, min(a, r + 1) + 1):
                for b in range(1, r + 1):
                    row = {}
                    dimB(S, a, b - 1, r - b + 1, row); dimB(S, a, b, -b, row)
                    if row: GE.append((f'B:{a}:{S}:{b}', row, 0))
    cost = {v: (2 ** r if v[0] == 'h' else -2) for v in V}
    return V, idx, GE, EQ, cost
