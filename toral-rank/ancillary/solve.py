import os; os.environ['OMP_NUM_THREADS'] = '1'
import sys, json, time
from math import comb, sqrt
from fractions import Fraction
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
from build import program

def upper(v, m, r):
    if v[0] == 'h': return comb(m, v[1])
    _, a, b, s = v
    return min(comb(m, a) * comb(r, b), comb(m, a + s) * comb(r, b - s + 1))

def matrices(m, r, V, idx, GE, EQ):
    cs = np.array([1.0 if v[0] == 'h' else sqrt(comb(r, v[2]) * comb(r, v[2] - v[3] + 1)) for v in V])
    def mat(rows):
        I, J, X, R, rhs = [], [], [], [], []
        for i, (_, row, b) in enumerate(rows):
            sc = 1.0 / max(abs(c) * cs[idx[v]] for v, c in row.items())
            R.append(sc); rhs.append(b * sc)
            for v, c in row.items(): I.append(i); J.append(idx[v]); X.append(c * cs[idx[v]] * sc)
        return sp.csr_matrix((X, (I, J)), shape=(len(rows), len(V))), np.array(R), np.array(rhs)
    return cs, mat(GE), mat(EQ)

OPT = dict(primal_feasibility_tolerance=1e-9, dual_feasibility_tolerance=1e-10)

def lp(m, r, g, use_c4=True, method='highs-ds'):
    P = program(m, r, g, use_c4); V, idx, GE, EQ, cost = P
    cs, (A, Ra, ba), (E, Re, be) = matrices(m, r, V, idx, GE, EQ)
    c = np.array([cost[v] / 2 ** r for v in V]) * cs
    res = linprog(c, A_ub=-A, b_ub=-ba, A_eq=E, b_eq=be, method=method, options=OPT)
    return P, res, cs, Ra, Re, (A, ba, E, be)

def exact_bound(m, r, P, D, yge, yeq, farkas):
    """D*cost.x >= return value, on the feasible region (cost = 0 for farkas); pure integers."""
    V, idx, GE, EQ, cost = P
    red = [0 if farkas else D * cost[v] for v in V]
    tot = 0
    for rows, ys in ((GE, yge), (EQ, yeq)):
        for (nm, row, b), y in zip(rows, ys):
            if y:
                tot += b * y
                for v, c in row.items(): red[idx[v]] -= c * y
    for v, q in zip(V, red):
        if q < 0: tot += q * upper(v, m, r)
    return tot

def pack(m, r, g, P, D, yge, yeq, kind, tot):
    V, idx, GE, EQ, cost = P
    rows = [[nm, y] for R, ys in ((GE, yge), (EQ, yeq)) for (nm, _, _), y in zip(R, ys) if y]
    return dict(m=m, r=r, g=g, kind=kind, D=D, bound_num=tot, rows=rows)

def certify(m, r, g):
    cap = comb(m, 2) - (m - g)
    if r > cap:                                   # h_2 >= r contradicts h_2 <= cap
        P = program(m, r, g, use_c4=False); V, idx, GE, EQ, cost = P
        yge = [1 if nm in ('h2r', 'h2cap') else 0 for nm, _, _ in GE]; yeq = [0] * len(EQ)
        tot = exact_bound(m, r, P, 1, yge, yeq, True)
        assert tot > 0
        return pack(m, r, g, P, 1, yge, yeq, 'infeasible', tot), None, 'trivial'
    P, res, cs, Ra, Re, M = lp(m, r, g)
    if res.status == 0:
        lam, mu = -res.ineqlin.marginals * Ra * 2.0 ** r, res.eqlin.marginals * Re * 2.0 ** r
        best = None
        for k in (24, 32, 40, 48, 60):
            D = 2 ** k
            yge = [max(0, round(Fraction(float(y)) * D)) for y in lam]
            yeq = [round(Fraction(float(y)) * D) for y in mu]
            tot = exact_bound(m, r, P, D, yge, yeq, False)
            q = Fraction(tot, D * 2 ** r)
            if best is None or q > best[0]: best = (q, D, yge, yeq, tot)
            if q >= Fraction(res.fun) - Fraction(1, 10 ** 6): break
        q, D, yge, yeq, tot = best
        return pack(m, r, g, P, D, yge, yeq, 'bound', tot), res.fun, 'opt'
    # phase one: min t + sum(p+q)
    A, ba, E, be = M
    nA, nE, nV = A.shape[0], E.shape[0], A.shape[1]
    A1 = sp.hstack([A, np.ones((nA, 1)), sp.csr_matrix((nA, 2 * nE))]).tocsr()
    E1 = sp.hstack([E, sp.csr_matrix((nE, 1)), sp.eye(nE), -sp.eye(nE)]).tocsr()
    c1 = np.concatenate([np.zeros(nV), np.ones(1 + 2 * nE)])
    r1 = linprog(c1, A_ub=-A1, b_ub=-ba, A_eq=E1, b_eq=be, method='highs-ds', options=OPT)
    if r1.status != 0 or r1.fun < 1e-9: return None, None, f'solver status {res.status}, phase1 {r1.status} {r1.fun}'
    lam, mu = -r1.ineqlin.marginals * Ra, r1.eqlin.marginals * Re
    for k in (40, 60, 80, 100):
        D = 2 ** k
        yge = [max(0, round(Fraction(float(y)) * D)) for y in lam]
        yeq = [round(Fraction(float(y)) * D) for y in mu]
        tot = exact_bound(m, r, P, D, yge, yeq, True)
        if tot > 0: return pack(m, r, g, P, D, yge, yeq, 'infeasible', tot), r1.fun, 'farkas'
    return None, r1.fun, 'farkas rounding failed'

def main(cases, tag):
    t0 = time.time(); out = []; bad = []
    for m, r, g in cases:
        t = time.time(); c, val, note = certify(m, r, g)
        if c is None: bad.append((m, r, g, note)); print('UNCERTIFIED', m, r, g, note, flush=True); continue
        if c['kind'] == 'bound':
            q = c['bound_num'] / (c['D'] * 2 ** r)
            ok = c['bound_num'] >= c['D'] * 2 ** r
            print(m, r, g, f'lp={val:.7f} cert={q:.7f}', 'ok' if ok else 'BELOW', f'{time.time()-t:.2f}s', flush=True)
            if not ok: bad.append((m, r, g, q))
        else: print(m, r, g, 'infeasible', note, f'{time.time()-t:.2f}s', flush=True)
        out.append(c)
    json.dump(out, open(f'certs/{tag}.json', 'w'), separators=(',', ':'))
    print('DONE', tag, 'cases', len(cases), 'bad', bad, f'{time.time()-t0:.1f}s', flush=True)

if __name__ == '__main__':
    for tag in sys.argv[1:]:
        if tag.startswith('m'):
            m = int(tag[1:]); cases = [(m, r, g) for r in range(1, comb(m, 2)) for g in range(2, m)]
        else:
            m, r = map(int, tag[1:].split('_')); cases = [(m, r, g) for g in range(2, m)]
        main(cases, tag)
