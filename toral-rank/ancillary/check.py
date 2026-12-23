"""Standalone certificate checker.  Standard library only, no solver, imports nothing from this folder.

Usage: python3 check.py certs/*.json

A certificate gives integer multipliers y (over a common denominator D) on named constraints of the
Step 2 program for (m, r, g).  Constraint rows are rebuilt here from their names.  For any feasible x >= 0
    D*cost.x  =  y.(A x) + sum_v red_v x_v  >=  y.b + sum_{red_v<0} red_v * U_v ,
where red = D*cost - A^T y and U_v is an upper bound of x_v implied by (C1), (C2) and f >= 0:
    h_a <= C(m,a),  f(a,b,s) <= min( h_a C(r,b), h_{a+s} C(r,b-s+1) ).
kind = 'bound':      the right side must be >= D * 2^r.
kind = 'infeasible': the same with cost = 0; a positive right side is a contradiction, so no x exists.
"""
import sys, json
from fractions import Fraction
from math import comb

class Row:
    """linear form  sum coeff*var  with sense and right side"""
    def __init__(s, sense, rhs): s.sense, s.rhs, s.c = sense, rhs, {}
    def h(s, a, k): s.c['h', a] = s.c.get(('h', a), 0) + k
    def f(s, m, r, a, b, t, k):            # rank of d_t leaving (a,b); zero when source or target is off the board
        if a < 0 or b < 0 or b > r or a + t > m or b - t + 1 < 0: return
        s.c['f', a, b, t] = s.c.get(('f', a, b, t), 0) + k

def row(name, m, r, g):
    p = name.split(':'); k = p[0]; n = [int(x) for x in p[1:]]
    if k == 'C1':
        a, b = n; assert 0 <= a <= m and 0 <= b <= r
        R = Row('>=', 0); R.h(a, comb(r, b))
        for t in range(2, m + r + 2): R.f(m, r, a, b, t, -1); R.f(m, r, a - t, b + t - 1, t, -1)
        return R
    if k in ('Z', 'B'):                    # (r-b+1) w_{b-1} - b w_b >= 0
        a, S, b = n; assert 0 <= a <= m and S >= 2 and 1 <= b <= r
        R = Row('>=', 0)
        for bb, w in ((b - 1, r - b + 1), (b, -b)):
            if k == 'Z': R.h(a, w * comb(r, bb))
            for t in range(2, S + 1):
                if k == 'Z': R.f(m, r, a, bb, t, -w)
                else: R.f(m, r, a - t, bb + t - 1, t, w)
        return R
    if k == 'h0' or k == 'hm':
        R = Row('=', 1); R.h(0 if k == 'h0' else m, 1); return R
    if k == 'h1' or k == 'hm1':
        R = Row('=', g); R.h(1 if k == 'h1' else m - 1, 1); return R
    if k == 'sym':
        a, = n; assert 0 <= a <= m; R = Row('=', 0); R.h(a, 1); R.h(m - a, -1); return R
    if k == 'euler':
        R = Row('=', 0)
        for a in range(m + 1): R.h(a, 1 if a % 2 == 0 else -1)
        return R
    if k == 'dix':
        a, = n; assert 0 < a < m; R = Row('>=', 2); R.h(a, 1); return R
    if k == 'hcap':
        a, = n; assert 0 <= a <= m; R = Row('>=', -comb(m, a)); R.h(a, -1); return R
    if k == 'h2cap':
        R = Row('>=', (m - g) - m * (m - 1) // 2); R.h(2, -1); return R
    if k == 'h2r':
        R = Row('>=', r); R.h(2, 1); return R
    if k == 'f0':
        b, t = n; assert 1 <= b <= r and 2 <= t <= m and b - t + 1 >= 0
        R = Row('=', comb(r, b) if t == 2 else 0); R.f(m, r, 0, b, t, 1); return R
    raise ValueError('unknown constraint ' + name)

def verify(c):
    """returns the exact Fraction bound/2^r, or None for a verified infeasible program; raises on failure"""
    m, r, g, D, kind = c['m'], c['r'], c['g'], c['D'], c['kind']
    assert all(type(x) is int for x in (m, r, g, D)) and D > 0 and m >= 3 and r >= 1 and 2 <= g <= m - 1
    assert kind in ('bound', 'infeasible')
    red = {}
    if kind == 'bound':
        for a in range(m + 1): red['h', a] = D << r
        for a in range(m + 1):
            for t in range(2, m - a + 1):
                for b in range(t - 1, r + 1): red['f', a, b, t] = -2 * D
    tot = 0
    for name, y in c['rows']:
        assert type(y) is int
        R = row(name, m, r, g)
        if R.sense == '>=': assert y >= 0, 'negative multiplier on an inequality'
        tot += y * R.rhs
        for v, k in R.c.items(): red[v] = red.get(v, 0) - y * k
    for v, q in red.items():
        if q < 0:
            U = comb(m, v[1]) if v[0] == 'h' else \
                min(comb(m, v[1]) * comb(r, v[2]), comb(m, v[1] + v[3]) * comb(r, v[2] - v[3] + 1))
            tot += q * U
    assert tot == c['bound_num'], 'stored bound differs from recomputed bound'
    if kind == 'bound':
        assert tot >= D << r, f'bound below 2^r for {(m, r, g)}'
        return Fraction(tot, D << r)
    assert tot > 0, f'not a contradiction for {(m, r, g)}'
    return None

def main(files):
    done = {}
    for fn in files:
        for c in json.load(open(fn)):
            key = (c['m'], c['r'], c['g'])
            try: done[key] = verify(c)
            except AssertionError as e: print('REJECTED', key, e)
    need = [(m, r, g) for m in range(3, 10) for r in range(1, comb(m, 2)) for g in range(2, m)]
    need += [(m, r, g) for m, r in ((10, 5), (10, 6), (11, 6), (10, 7)) for g in range(2, m)]
    missing = [k for k in need if k not in done]
    print('cases required', len(need), ' verified', len(need) - len(missing), ' NOT CERTIFIED:', missing or 'none')
    groups = [(f'm={m}', [k for k in need if k[0] == m]) for m in range(3, 10)]
    groups += [(f'(m,r)=({m},{r})', [k for k in need if k[:2] == (m, r)]) for m, r in ((10, 5), (10, 6), (11, 6), (10, 7))]
    print(f"{'group':14} {'cases':>5} {'bound':>5} {'infeas':>6}  min ratio (floor)  at (r,g)   bound   2^r")
    for name, ks in groups:
        ks = [k for k in ks if k in done]
        v = [(done[k], k) for k in ks if done[k] is not None]
        if not v: continue
        q, k = min(v)
        ties = [x[1][1:] for x in v if x[0] - q < Fraction(1, 10 ** 5)]
        print(f"{name:14} {len(ks):5} {len(v):5} {len(ks)-len(v):6}  {int(q*10**6)/10**6:<17}  {' '.join(map(str, ties))}  {float(q*2**k[1]):.4f}  {2**k[1]}")
    return not missing

if __name__ == '__main__':
    sys.exit(0 if main(sys.argv[1:]) else 1)
