"""m = 10, h_2 = r (Lemma 9 reduction): certify dim H* >= 2^r at every leaf, escalating the constraint set only when needed.
tier 0: (C1)-(C4), h_2 = r, no branching      h2low: r < C(g,2)-(m-g), so no Q exists
tier 0b: tier 0 with branching                1b: + Dixmier for L, branching
tier 2b: + alternating-sum positivity for L, branching      3b: everything incl. rank duality and positivity for Q"""
import sys, json, time
from math import comb, floor
import solve18
full = solve18.program18
EXTRA = {'dual', 'posQ', 'posL', 'b1', 'bn1', 'bp'}
def make(allowed):
    bad = EXTRA - set(allowed)
    def prog(m, r, g, box=()):
        V, idx, GE, EQ, cost = full(m, r, g, box)
        f = lambda R: [x for x in R if x[0].split(':')[0] not in bad]
        return V, idx, f(GE), f(EQ) + [('h2eq', {('h', 2): 1}, r)], cost
    return prog
def tree(m, r, g, box, st, cap):
    cert, val, h = solve18.leaf(m, r, g, [(a, lo, hi) for a, (lo, hi) in sorted(box.items())]); st['lps'] += 1
    if not box: st['root'] = None if val is None else val / 2 ** r
    if cert['kind'] == 'infeasible' or cert['bound_num'] >= cert['D'] * 2 ** r: st['leaves'] += 1; return cert
    q, a = max((abs(h[a] - round(h[a])), a) for a in range(3, m // 2 + 1))
    if cap <= 1 or q < 1e-6 or st['lps'] >= cap:
        st['failed'].append(([round(float(x), 5) for x in h], val / 2 ** r)); return cert
    k = floor(h[a]); lo, hi = box.get(a, (0, comb(m, a)))
    L = tree(m, r, g, {**box, a: (lo, k)}, st, cap)
    if st['failed']: return cert
    return {'split': a, 'at': k, 'le': L, 'ge': tree(m, r, g, {**box, a: (k + 1, hi)}, st, cap)}
def case(m, r, g):
    notes = []
    for tier, allowed, cap in (('0', (), 1), ('h2low', None, 0), ('0b', (), 400), ('1b', ('bp',), 400), ('2b', ('posL',), 400), ('3b', EXTRA, 2000)):
        if tier == 'h2low':
            if r < comb(g, 2) - (m - g):
                return dict(kind='infeasible', D=1, bound_num=comb(g, 2) - (m - g) - r, rows=[['h2low', 1], ['h2eq', -1]]), 'h2low', notes, None
            continue
        solve18.program18 = make(allowed); st = dict(lps=0, leaves=0, failed=[], root=None)
        T = tree(m, r, g, {}, st, cap); notes.append((tier, st['root'], st['lps'], st['failed'][:1]))
        if not st['failed']: return T, tier, notes, st
    return None, 'UNCERTIFIED', notes, st
if __name__ == '__main__':
    m = 10; t0 = time.time(); out = []
    for r in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        for g in range(2, m):
            T, tier, notes, st = case(m, r, g)
            if T is not None: out.append(dict(m=m, r=r, g=g, tree=T))
            if tier != '0' or r % 6 == 0: print(r, g, 'tier', tier, 'leaves', st and st['leaves'], [(a, b if b is None else round(b, 4), c) for a, b, c, d in notes], notes[-1][3] if tier == 'UNCERTIFIED' else '', f'{time.time()-t0:.0f}s', flush=True)
        json.dump(out, open(f'certs10/x{m}_r{sys.argv[1]}_{sys.argv[2]}.json', 'w'), separators=(',', ':'))
    print('done', len(out), f'{time.time()-t0:.0f}s')
