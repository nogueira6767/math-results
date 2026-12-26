from formulas import *
import itertools
def hA(A,h,n):
    S={0}
    for _ in range(h): S={(x+a)%n for x in S for a in A}
    return S
# generic max over subsets, literal, for small n
def maxsize(n,ok,start=None):
    for m in range(n,0,-1):
        for A in combinations(range(n),m):
            if ok(A): return m
    return 0
def signed_exact(A,h,n): return {x for x,w in signed_upto(A,h,n) if w==h}
for n in range(1,15):
    g=maxsize(n,lambda A:0 not in A and 0 not in hA(A,2,n) and not set(A)&hA(A,2,n))
    if g!=vg(2,n,4): print("G55 BAD",n,g,vg(2,n,4))
    q=maxsize(n,lambda A:0 not in signed_exact(A,3,n))
    if q!=vg(3,n,3): print("F22 BAD",n,q)
    for s in (1,2,3,4):
        e=maxsize(n,lambda A:len({x for x,_ in signed_upto(A,s,n)})<n)
        if e!=vpm(n,s): print("E41 differs",n,s,e,vpm(n,s))
    for h in (3,4,5):
        e=maxsize(n,lambda A:0 not in hA(A,h,n))
        if e!=vg(h,n,h): print("F5 BAD",n,h,e,vg(h,n,h))
print("n<=14 G55,F22,E41,F5 done",flush=True)
print("E44 formula check", all(vpm(n,s)==n//3 for n in range(3,600,6) for s in range(3,40)))
# E6 on several groups
for t in [(2,2),(2,4),(2,2,2),(2,6),(2,8),(4,4),(2,2,4),(2,2,2,2),(6,),(10,),(12,),(3,6)]:
    G=list(itertools.product(*[range(x) for x in t]));N=len(G);ix={g:i for i,g in enumerate(G)}
    T=[[ix[tuple((a+b)%x for a,b,x in zip(g,k,t))] for k in G] for g in G]
    bad=0;cnt=0
    for h in (3,4):
      for A in combinations(range(N),N//2):
        S=set(A)
        for _ in range(h-1):
            S={T[x][a] for x in S for a in A}
            if len(S)==N: break
        if len(S)<N:
            cnt+=1
            sA=set(A)
            def sub(X): return ix[(0,)*len(t)] in X and all(T[x][y] in X for x in X for y in X)
            if not(sub(sA) or sub(set(range(N))-sA)): bad+=1
    print("E6",t,"exceptions",cnt,"bad",bad,flush=True)
def dissoc(A,n):
    S={0}
    for a in A:
        T={(x+a)%n for x in S}
        if T&S: return False
        S|=T
    return True
fam=[{frozenset([1])}]
for j in range(1,5):
    fam.append({frozenset([2**j]+[a+e*2**j for a,e in zip(sorted(A),E)]) for A in fam[-1] for E in product((0,1),repeat=j)})
for k in range(1,6):
    d={frozenset(A) for A in combinations(range(2**k),k) if dissoc(A,2**k)}
    print("F183 k",k,len(d),d==fam[k-1],all(2**(k-1) in A for A in d))
# F190: literal dimension
def dim(A,n):
    r=0
    def rec(i,S,c):
        nonlocal r
        r=max(r,c)
        for j in range(i,len(A)):
            T={(x+A[j])%n for x in S}
            if not T&S: rec(j+1,S|T,c+1)
    rec(0,{0},0); return r
for m in (13,14,15,16):
    print("F190 dim(Z17,%d)="%m,min(dim(A,17) for A in combinations(range(17),m)),"floor log2",m.bit_length()-1)
for n in range(2,17):
    for m in range(1,n+1):
        x=min(dim(A,n) for A in combinations(range(n),m))
        if x!=m.bit_length()-1: print("F190 fails",n,m,x)
from sympy import totient
for k in range(4,60 if False else 40):
    n=2**k+1; assert totient(n)>=4*k
print("phi ok k<40")
