def pf(n): return [p for p in range(2,n+1) if n%p==0 and all(p%k for k in range(2,p))]
def ok(n,d):
    phi=[(y+1 if y<d else 0 if y==d else y) for y in range(n)]
    inv=[0]*n
    for y,x in enumerate(phi): inv[x]=y
    P=pf(n)
    for p in P:
        for q in P:
            g=[(x+n//p)%n for x in range(n)]; h=[phi[(inv[x]+n//q)%n] for x in range(n)]
            # words from 0
            W=[None]*n; W[0]=(None,None); o=[0]
            for x in o:
                for f in (g,h):
                    if W[f[x]] is None: W[f[x]]=(f,x); o.append(f[x])
            if len(o)<n: return (p,q,'trans')
            for j in range(1,n):
                v=[None]*n; v[0]=j
                for x in o[1:]: f,y=W[x]; v[x]=f[v[y]]
                if all(v[g[x]]==g[v[x]] and v[h[x]]==h[v[x]] for x in range(n)): return (p,q,'cent',j)
    return None
for n in range(9,320,2):
    if len(pf(n))==1 and pf(n)[0]==n: continue
    r=ok(n,(n-1)//2)
    if r: print(n,r)
print('done')
print([d for d in range(1,15) if ok(15,d) is None],[d for d in range(1,9) if ok(9,d) is None])
