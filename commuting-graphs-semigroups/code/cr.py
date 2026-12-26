# random completely regular subsemigroups of T_n (+ direct tests): girth and knit degree of commuting graph
import random,sys,collections
def comp(f,g): return tuple(g[x] for x in f)   # f then g
def gen(gs,cap):
    S=set(gs);Q=list(gs)
    while Q:
        x=Q.pop()
        for g in gs:
            for y in (comp(x,g),):
                if y not in S:
                    S.add(y);Q.append(y)
                    if len(S)>cap: return None
    return list(S)
def is_cr(x): return len(set(x))==len(set(x[i] for i in x))  # rank x = rank x^2
def analyse(S):
    n=len(S);com=[[comp(a,b)==comp(b,a) for b in S] for a in S]
    V=[i for i in range(n) if not all(com[i])]
    if not V: return None
    adj={i:[j for j in V if j!=i and com[i][j]] for i in V}
    # girth
    g=99
    for r in V:
        d={r:0};par={r:-1};Q=collections.deque([r])
        while Q:
            u=Q.popleft()
            if 2*d[u]>=g: break
            for w in adj[u]:
                if w not in d: d[w]=d[u]+1;par[w]=u;Q.append(w)
                elif par[u]!=w: g=min(g,d[u]+d[w]+1)
    # knit
    kd=99
    for a in V:
        for b in V:
            if a==b or comp(S[a],S[a])!=comp(S[b],S[a]) or comp(S[a],S[b])!=comp(S[b],S[b]): continue
            ok={i for i in V if comp(S[a],S[i])==comp(S[b],S[i])}
            d={a:0};Q=collections.deque([a])
            while Q:
                u=Q.popleft()
                for w in adj[u]:
                    if w in ok and w not in d: d[w]=d[u]+1;Q.append(w)
            if b in d: kd=min(kd,d[b])
    return g,kd
if __name__=="__main__":
    random.seed(int(sys.argv[1]));res=collections.Counter();seen=set()
    import time;t0=time.time()
    while time.time()-t0<float(sys.argv[2]):
        n=random.randint(3,8);k=random.randint(2,5)
        gs=[]
        base=random.random()
        while len(gs)<k:
            r=random.randint(1,n);im=random.sample(range(n),r)
            x=[random.choice(im) for _ in range(n)]
            if base<.6:   # idempotent
                for i in im: x[i]=i
            elif base<.9 : # element with bijection on image
                p=im[:];random.shuffle(p)
                for i,j in zip(im,p): x[i]=j
            x=tuple(x)
            if is_cr(x): gs.append(x)
        S=gen(gs,70)
        if S is None or not all(is_cr(x) for x in S): continue
        # remove some: also test ideals-free; key
        key=frozenset(S)
        if key in seen: continue
        seen.add(key)
        r=analyse(S)
        if r: res[r]+=1
    print(len(seen));G=collections.Counter();K=collections.Counter()
    for (g,k),c in res.items(): G[g]+=c;K[k]+=c
    print("girth",sorted(G.items()),"knit",sorted(K.items()))
