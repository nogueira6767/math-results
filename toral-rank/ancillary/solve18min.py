"""same targets using only (C1)-(C4), Dixmier for L (b_p(L) >= 2, 0<p<n) and integrality of h: no rank duality, no positivity"""
import json, time, solve18
full = solve18.program18
def reduced(m, r, g, box=()):
    V, idx, GE, EQ, cost = full(m, r, g, box); bad = {'dual', 'posQ', 'posL', 'b1', 'bn1'}
    f = lambda R: [x for x in R if x[0].split(':')[0] not in bad]
    return V, idx, f(GE), f(EQ), cost
solve18.program18 = reduced
for m, r in ((12, 6), (11, 7), (10, 8)):
    out = []
    for g in range(2, m):
        st = dict(lps=0, leaves=0, failed=[]); T = solve18.tree(m, r, g, {}, st); out.append(dict(m=m, r=r, g=g, tree=T))
        print(m, r, g, st, flush=True)
    json.dump(out, open(f'certs18min/x{m}_{r}.json', 'w'), separators=(',', ':'))
