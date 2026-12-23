"""Standalone checker for the dim L = 18 certificates.  Standard library only, no solver, no local imports.

Usage: python3 -I check18.py certs18/*.json

Each entry (m, r, g) holds a tree.  A node {'split': a, 'at': k, 'le': T1, 'ge': T2} stands for the integer
dichotomy h_a <= k or h_a >= k+1.  A leaf holds integer multipliers over a common denominator D.  Rows are rebuilt from
their names; 'lo:a' and 'hi:a' take their right sides from the path in the tree, never from the certificate.
Leaf 'bound':      dim H*(L) >= bound_num/D must exceed 2^r - 2 (then dim H*(L) >= 2^r, since it is even).
Leaf 'infeasible': the multipliers give 0 >= positive number.
Independently of the tree, the leaf boxes are checked to be disjoint and to fill the whole box of integer h_a.
"""
import sys, json
from fractions import Fraction
from math import comb

class Prog:
    def __init__(P, m, r, g): P.m, P.r, P.g, P.n = m, r, g, m + r
    def rk(P, a, b, s):                              # is d_s : (a,b) -> (a+s, b-s+1) on the board
        return s >= 2 and 0 <= a and a + s <= P.m and b <= P.r and b - s + 1 >= 0
    def einf(P, a, b, w, out):                       # out += w * dim E_infinity^{a,b}
        if not (0 <= a <= P.m and 0 <= b <= P.r): return
        out['h', a] = out.get(('h', a), 0) + w * comb(P.r, b)
        for s in range(2, P.n + 2):
            if P.rk(a, b, s): out['f', a, b, s] = out.get(('f', a, b, s), 0) - w
            if P.rk(a - s, b + s - 1, s): out['f', a - s, b + s - 1, s] = out.get(('f', a - s, b + s - 1, s), 0) - w
    def betti(P, p, w, out):
        for a in range(P.m + 1): P.einf(a, p - a, w, out)
    def filt(P, kind, a, S, b, w, out):              # out += w * dim Z_S(a,b) or w * dim B_S(a,b)
        if kind == 'Z': out['h', a] = out.get(('h', a), 0) + w * comb(P.r, b)
        for s in range(2, S + 1):
            v, sg = ((a, b, s), -1) if kind == 'Z' else ((a - s, b + s - 1, s), 1)
            if P.rk(*v): out[('f',) + v] = out.get(('f',) + v, 0) + sg * w
    def row(P, name, box):
        """returns (is_equality, coefficients, right side); inequality means coefficients.x >= right side"""
        m, r, g, n = P.m, P.r, P.g, P.n
        k, *t = name.split(':'); t = [int(x) for x in t]; o = {}
        if k == 'C1':
            a, b = t; assert 0 <= a <= m and 0 <= b <= r; P.einf(a, b, 1, o); return False, o, 0
        if k in ('Z', 'B'):
            a, S, b = t; assert 0 <= a <= m and S >= 2 and 1 <= b <= r
            P.filt(k, a, S, b - 1, r - b + 1, o); P.filt(k, a, S, b, -b, o); return False, o, 0
        if k == 'f0':
            b, s = t; assert b >= 1 and P.rk(0, b, s); return True, {('f', 0, b, s): 1}, comb(r, b) if s == 2 else 0
        if k == 'dual':
            a, b, s = t; w = (m - a - s, r - b + s - 1, s); assert P.rk(a, b, s) and P.rk(*w) and w != (a, b, s)
            return True, {('f', a, b, s): 1, ('f',) + w: -1}, 0
        if k == 'posQ':
            p, = t; assert 0 <= p < m; return False, {('h', q): 1 if (p - q) % 2 == 0 else -1 for q in range(p + 1)}, 1
        if k == 'posL':
            p, = t; assert 0 <= p < n
            for q in range(p + 1): P.betti(q, 1 if (p - q) % 2 == 0 else -1, o)
            return False, o, 1
        if k == 'bp': p, = t; assert 0 < p < n; P.betti(p, 1, o); return False, o, 2
        if k == 'dix': a, = t; assert 0 < a < m; return False, {('h', a): 1}, 2
        if k == 'hcap': a, = t; assert 0 <= a <= m; return False, {('h', a): -1}, -comb(m, a)
        if k == 'lo': a, = t; assert 0 <= a <= m; return False, {('h', a): 1}, box[a][0]
        if k == 'hi': a, = t; assert 0 <= a <= m; return False, {('h', a): -1}, -box[a][1]
        if k == 'sym': a, = t; assert 0 <= a <= m and 2 * a != m; return True, {('h', a): 1, ('h', m - a): -1}, 0
        assert not t, name
        if k == 'b1': P.betti(1, 1, o); return True, o, g
        if k == 'bn1': P.betti(n - 1, 1, o); return True, o, g
        if k == 'h0': return True, {('h', 0): 1}, 1
        if k == 'hm': return True, {('h', m): 1}, 1
        if k == 'h1': return True, {('h', 1): 1}, g
        if k == 'hm1': return True, {('h', m - 1): 1}, g
        if k == 'euler': return True, {('h', a): 1 - 2 * (a % 2) for a in range(m + 1)}, 0
        if k == 'h2cap': return False, {('h', 2): -1}, -(comb(m, 2) - (m - g))
        if k == 'h2r': return False, {('h', 2): 1}, r
        raise AssertionError('unknown constraint ' + name)

def leaf(P, c, box):
    m, r = P.m, P.r; D = c['D']; assert type(D) is int and D > 0 and c['kind'] in ('bound', 'infeasible')
    red = {}
    if c['kind'] == 'bound':
        for a in range(m + 1):
            red['h', a] = D * 2 ** r
            for b in range(r + 1):
                for s in range(2, m + 1):
                    if P.rk(a, b, s): red['f', a, b, s] = -2 * D
    tot = 0
    for name, y in c['rows']:
        eq, o, rhs = P.row(name, box); assert type(y) is int and (eq or y >= 0), 'bad multiplier'
        tot += y * rhs
        for v, k in o.items(): red[v] = red.get(v, 0) - y * k
    for v, q in red.items():
        if q < 0:
            tot += q * (comb(m, v[1]) if v[0] == 'h' else
                        min(comb(m, v[1]) * comb(r, v[2]), comb(m, v[1] + v[3]) * comb(r, v[2] - v[3] + 1)))
    assert tot == c['bound_num'], 'stored bound differs from recomputed bound'
    if c['kind'] == 'infeasible': assert tot > 0, 'not a contradiction'; return None
    assert tot > D * (2 ** r - 2), f'leaf bound {tot / D} is not above 2^r - 2'
    return Fraction(tot, D)

def walk(P, T, box, out):
    if 'split' in T:
        a, k = T['split'], T['at']; assert type(a) is int and 0 <= a <= P.m and type(k) is int and set(T) == {'split', 'at', 'le', 'ge'}
        lo, hi = box[a]
        walk(P, T['le'], {**box, a: (lo, min(hi, k))}, out); walk(P, T['ge'], {**box, a: (max(lo, k + 1), hi)}, out)
    else: out.append((leaf(P, T, box), box))

def cover(P, leaves):
    root = {a: (0, comb(P.m, a)) for a in range(P.m + 1)}
    def vol(b):
        v = 1
        for lo, hi in b.values(): v *= max(0, hi - lo + 1)
        return v
    for i, (_, x) in enumerate(leaves):
        assert all(root[a][0] <= x[a][0] and x[a][1] <= root[a][1] for a in root)
        for _, y in leaves[:i]: assert any(x[a][1] < y[a][0] or y[a][1] < x[a][0] for a in root), 'leaf boxes overlap'
    assert sum(vol(b) for _, b in leaves) == vol(root), 'leaf boxes do not fill the integer box'

def main(files):
    done = {}
    for fn in files:
        for e in json.load(open(fn)):
            key = m, r, g = e['m'], e['r'], e['g']
            try:
                assert m >= 3 and r >= 1 and 2 <= g <= m - 1
                P = Prog(m, r, g); out = []; walk(P, e['tree'], {a: (0, comb(m, a)) for a in range(m + 1)}, out); cover(P, out); done[key] = out
            except AssertionError as x: print('REJECTED', key, x)
    ok = True
    for m, r in ((12, 6), (11, 7), (10, 8)):
        gs = [g for g in range(2, m) if (m, r, g) in done]; miss = [g for g in range(2, m) if g not in gs]; ok &= not miss
        if not gs: print(f'(m,r)=({m},{r}) nothing verified'); continue
        q, g = min((x[0], g) for g in gs for x in done[m, r, g] if x[0] is not None)
        print(f'(m,r)=({m},{r}): g verified {len(gs)} of {m-2}, NOT CERTIFIED {miss or "none"}; leaves {sum(len(done[m,r,g]) for g in gs)}; '
              f'min exact bound {int(q*10**6)/10**6} at g={g} (needs > {2**r-2}); so dim H* >= {2*(-((-q)//2))} >= {2**r}')
        for g in gs:
            if len(done[m, r, g]) > 1:
                for q, b in done[m, r, g]:
                    print(f'   ({m},{r},{g}) leaf', {f'h{a}': b[a] for a in b if b[a] != (0, comb(m, a))}, 'infeasible' if q is None else int(q * 10**6) / 10**6)
    return ok
if __name__ == '__main__': sys.exit(0 if main(sys.argv[1:]) else 1)
