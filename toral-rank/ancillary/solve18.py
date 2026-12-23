"""dim L = 18: Step 2 program plus rank duality, positivity for Q and L, and branching on integral h_a."""
import os; os.environ['OMP_NUM_THREADS'] = '1'
import sys, json, time
from math import comb, floor
from fractions import Fraction
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import build, solve
OPT = solve.OPT

def program18(m, r, g, box=()):
    V, idx, GE, EQ, cost = build.program(m, r, g); n = m + r
    c1 = {nm: row for nm, row, _ in GE if nm.startswith('C1:')}      # dim E_infinity^{a,b}
    # (i) rank duality
    for v in V:
        if v[0] == 'f':
            _, a, b, s = v; w = ('f', m - a - s, r - b + s - 1, s)
            assert w in idx
            if v < w: EQ.append((f'dual:{a}:{b}:{s}', {v: 1, w: -1}, 0))
    # (ii) positivity for Q
    for p in range(m): GE.append((f'posQ:{p}', {('h', q): (-1) ** (p - q) for q in range(p + 1)}, 1))
    # (iii) Betti numbers of L
    betti = []
    for p in range(n + 1):
        t = {}
        for a in range(max(0, p - r), min(m, p) + 1):
            for v, c in c1[f'C1:{a}:{p-a}'].items(): t[v] = t.get(v, 0) + c
        betti.append({v: c for v, c in t.items() if c})
    EQ.append(('b1', betti[1], g)); EQ.append(('bn1', betti[n - 1], g))
    for p in range(1, n): GE.append((f'bp:{p}', betti[p], 2))
    for p in range(n):
        t = {}
        for q in range(p + 1):
            for v, c in betti[q].items(): t[v] = t.get(v, 0) + (-1) ** (p - q) * c
        GE.append((f'posL:{p}', {v: c for v, c in t.items() if c}, 1))
    # (iv) branching box
    for a, lo, hi in box:
        if lo > 0: GE.append((f'lo:{a}', {('h', a): 1}, lo))
        if hi < comb(m, a): GE.append((f'hi:{a}', {('h', a): -1}, -hi))
    return V, idx, GE, EQ, cost

def leaf(m, r, g, box):
    P = program18(m, r, g, box); V, idx, GE, EQ, cost = P
    cs, (A, Ra, ba), (E, Re, be) = solve.matrices(m, r, V, idx, GE, EQ)
    c = np.array([cost[v] / 2 ** r for v in V]) * cs
    res = linprog(c, A_ub=-A, b_ub=-ba, A_eq=E, b_eq=be, method='highs-ds', options=OPT)
    if res.status == 0:
        lam, mu = -res.ineqlin.marginals * Ra * 2.0 ** r, res.eqlin.marginals * Re * 2.0 ** r
        best = None
        for k in (32, 40, 48, 60):
            D = 2 ** k
            yge = [max(0, round(Fraction(float(y)) * D)) for y in lam]; yeq = [round(Fraction(float(y)) * D) for y in mu]
            tot = solve.exact_bound(m, r, P, D, yge, yeq, False)
            if best is None or Fraction(tot, D) > Fraction(best['bound_num'], best['D']): best = pack(P, D, yge, yeq, 'bound', tot)
            if Fraction(tot, D) >= Fraction(res.fun * 2 ** r) - Fraction(1, 10 ** 5): break
        return best, res.fun * 2 ** r, [res.x[a] for a in range(m + 1)]
    nA, nE, nV = A.shape[0], E.shape[0], A.shape[1]
    A1 = sp.hstack([A, np.ones((nA, 1)), sp.csr_matrix((nA, 2 * nE))]).tocsr()
    E1 = sp.hstack([E, sp.csr_matrix((nE, 1)), sp.eye(nE), -sp.eye(nE)]).tocsr()
    r1 = linprog(np.concatenate([np.zeros(nV), np.ones(1 + 2 * nE)]), A_ub=-A1, b_ub=-ba, A_eq=E1, b_eq=be, method='highs-ds', options=OPT)
    if r1.status == 0 and r1.fun > 1e-9:
        lam, mu = -r1.ineqlin.marginals * Ra, r1.eqlin.marginals * Re
        for k in (40, 60, 80, 100):
            D = 2 ** k
            yge = [max(0, round(Fraction(float(y)) * D)) for y in lam]; yeq = [round(Fraction(float(y)) * D) for y in mu]
            tot = solve.exact_bound(m, r, P, D, yge, yeq, True)
            if tot > 0: return pack(P, D, yge, yeq, 'infeasible', tot), None, None
    raise RuntimeError(f'no certificate {(m, r, g, box)} status {res.status} {r1.status} {r1.fun}')

def pack(P, D, yge, yeq, kind, tot):
    V, idx, GE, EQ, cost = P
    return dict(kind=kind, D=D, bound_num=tot, rows=[[nm, y] for R, ys in ((GE, yge), (EQ, yeq)) for (nm, _, _), y in zip(R, ys) if y])

def tree(m, r, g, box, stats, depth=0):
    """box: {a: (lo, hi)} for 1 <= a <= m/2.  Returns nested {'split': a, 'at': k, 'le': .., 'ge': ..} or a leaf."""
    cert, val, h = leaf(m, r, g, [(a, lo, hi) for a, (lo, hi) in sorted(box.items())])
    stats['lps'] += 1
    if depth == 0: stats['root'] = val
    if cert['kind'] == 'infeasible' or cert['bound_num'] > cert['D'] * (2 ** r - 2): stats['leaves'] += 1; return cert
    frac = [(abs(h[a] - round(h[a])), a) for a in range(2, m // 2 + 1)]
    q, a = max(frac)
    if q < 1e-6 or stats['lps'] > 3000:
        stats['failed'].append(([round(x, 6) for x in h], val)); stats['leaves'] += 1; return cert
    k = floor(h[a]); lo, hi = box.get(a, (0, comb(m, a)))
    return {'split': a, 'at': k, 'le': tree(m, r, g, {**box, a: (lo, k)}, stats, depth + 1),
            'ge': tree(m, r, g, {**box, a: (k + 1, hi)}, stats, depth + 1)}

if __name__ == '__main__':
    for m, r in ((12, 6), (11, 7), (10, 8)):
        out = []
        for g in range(2, m):
            t = time.time(); st = dict(lps=0, leaves=0, failed=[]); T = tree(m, r, g, {}, st)
            out.append(dict(m=m, r=r, g=g, tree=T))
            print(m, r, g, 'root LP', st['root'] if st['root'] is None else round(st['root'], 4), 'target >', 2 ** r - 2, 'LPs', st['lps'], 'leaves', st['leaves'],
                  'FAILED ' + str(st['failed'][:3]) if st['failed'] else 'ok', f'{time.time()-t:.1f}s', flush=True)
        json.dump(out, open(f'certs18/x{m}_{r}.json', 'w'), separators=(',', ':'))
