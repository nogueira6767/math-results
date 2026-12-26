# random finite completely regular semigroups, built two ways; girth and knit degree by definition
import random, sys, time
from collections import Counter, deque
def closure(gens,mul,lim):
    S=set(gens); todo=list(gens)
    while todo:
        x=todo.pop()
        for g in gens:
            y=mul(x,g)
            if y not in S:
                S.add(y); todo.append(y)
                if len(S)>lim: return None
    return list(S)
def analyse(T):
    n=len(T); R=range(n)
    V=[x for x in R if any(T[x][y]!=T[y][x] for y in R)]
    adj={x:[y for y in V if y!=x and T[x][y]==T[y][x]] for x in V}
    g=None
    for r in V:                       # girth by BFS
        d={r:0};par={r:None};q=deque([r])
        while q:
            x=q.popleft()
            for y in adj[x]:
                if y not in d: d[y]=d[x]+1;par[y]=x;q.append(y)
                elif par[x]!=y:
                    c=d[x]+d[y]+1
                    if g is None or c<g: g=c
    k=None
    for a in V:
        for b in V:
            if a!=b and T[a][a]==T[b][a] and T[a][b]==T[b][b]:
                ok={x for x in V if T[a][x]==T[b][x]}
                d={a:0};q=deque([a])
                while q:
                    x=q.popleft()
                    for y in adj[x]:
                        if y in ok and y not in d: d[y]=d[x]+1;q.append(y)
                if b in d and (k is None or d[b]<k): k=d[b]
    return g,k
def cr(T):   # x in x^2 S and S x^2 (completely regular, finite)
    n=len(T)
    for x in range(n):
        y=T[x][x];c=0
        while y!=x and c<=n: y=T[y][x];c+=1
        if y!=x: return False
    return True
random.seed(11); t0=time.time(); G=Counter();K=Counter();tot=0;seen=set()
def groupelt(n):   # random transformation in a maximal subgroup: permutes its image
    r=random.randint(1,n); im=random.sample(range(n),r); p=im[:]
    if random.random()<.6: pass
    else: random.shuffle(p)
    m=dict(zip(im,p)); f=[m[x] if x in m else random.choice(p) for x in range(n)]
    return tuple(f)
mul=lambda x,y:tuple(y[i] for i in x)
while time.time()-t0<200:
    n=random.randint(3,9); gens=[groupelt(n) for _ in range(random.randint(2,5))]
    S=closure(gens,mul,60)
    if not S or len(S)<4: continue
    S.sort(); key=tuple(S)
    if key in seen: continue
    seen.add(key)
    ix={x:i for i,x in enumerate(S)}; T=[[ix[mul(x,y)] for y in S] for x in S]
    if not cr(T): continue
    if all(T[x][y]==T[y][x] for x in range(len(S)) for y in range(x)): continue
    g,k=analyse(T); tot+=1; G[g]+=1; K[k]+=1
    assert g is None or g==3 or g%2==0,(gens,g)
    assert k not in (1,3),(gens,k)
print(tot,"girths",dict(G),"knit",dict(K))
