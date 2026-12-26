# independent recheck of Theorem A (referee code; shares nothing with algebra/code)
import itertools, math, random
from fractions import Fraction as Fr
from math import comb, factorial as f
from collections import Counter
def pr(n): return [p for p in range(2,n+1) if n%p==0 and all(p%d for d in range(2,int(p**.5)+1))]
def comm(g,h):
    """number of partial injections commuting with permutations g,h, via orbits: returns True iff only 0 and 1"""
    n=len(g); seen={0}; todo=[0]; word={0:()}
    while todo:
        x=todo.pop()
        for k,s in enumerate((g,h)):
            if s[x] not in seen: seen.add(s[x]); word[s[x]]=word[x]+(k,); todo.append(s[x])
    if len(seen)<n: return False
    for y in range(1,n):          # c is determined by 0->y : c(w.0)=w.y
        c=[0]*n
        for x in range(n):
            z=y
            for k in word[x]: z=(g,h)[k][z]
            c[x]=z
        if all(c[s[x]]==s[c[x]] for s in (g,h) for x in range(n)): return False
    return True
def powers(cyc):
    n=len(cyc); assert sorted(cyc)==list(range(n))
    pos={v:i for i,v in enumerate(cyc)}
    return [[cyc[(pos[x]+k)%n] for x in range(n)] for k in range(1,n)]
def dist5(b):   # all exponents i,j, no reduction to primes
    n=len(b); A=powers(list(range(n))); B=powers(b)
    return all(comm(g,h) for g in A for h in B)
b15=[0,13,3,4,5,9,14,6,11,12,2,1,8,10,7]
b21=[0,18,5,1,11,9,15,3,17,4,12,16,20,19,7,6,8,2,14,10,13]
print("n=15",dist5(b15),"n=21",dist5(b21),"control beta=alpha",dist5(list(range(15))),dist5([0,2,1]+list(range(3,15))))
# class sizes and centraliser counts from the exponential formula, by recursion
def N(p,n): return f(n)//(f(n//p)*p**(n//p))
def A(p,r,n):
    m=n//r; a=[1]+[0]*m
    for k in range(1,m+1):
        a[k]=(p-1)*a[k-1] if r==p else 0
        if k>=p: a[k]+=f(k-1)//f(k-p)*r**(p-1)*a[k-p]
    return a[m]
# brute force n=9 (p=r=3), n=6
for n in (6,9):
    for p in pr(n):
        cl=set()
        def rec(rest,g):
            if not rest: cl.add(tuple(g)); return
            x=rest[0]
            for t in itertools.permutations(rest[1:],p-1):
                c=(x,)+t; h=g[:]
                for i in range(p): h[c[i]]=c[(i+1)%p]
                rec([y for y in rest if y not in c],h)
        rec(list(range(n)),[0]*n)
        assert len(cl)==N(p,n)
        for r in pr(n):
            c=[x-x%r+(x+1)%r for x in range(n)]
            assert sum(all(g[c[x]]==c[g[x]] for x in range(n)) for g in cl)==A(p,r,n),(n,p,r)
print("formulas ok n=6,9")
worst=0
for n in range(15,700,2):
    P=pr(n)
    if P==[n]: continue
    s1=s2=Fr(0)
    for p in P:
        for q in P:
            L=math.lcm(p,q)
            t=sum(Fr(comb(n//p,k//p)*comb(n//q,k//q),comb(n,k)) for k in range(L,n//2+1,L))
            bd=2*n/(3*(n-1)*(n-2))+6/n if p==q==3 else 12.5/n**2 if p==q else (n/30)*(15/n)**7
            assert t==0 or float(t)<=bd,(n,p,q)
            s1+=t
            for r in P:
                e=Fr(N(r,n)*A(p,r,n)*A(q,r,n),N(p,n)*N(q,n)); s2+=e
                if e: assert math.log(e.numerator)-math.log(e.denominator)<=math.log(1.55*n)+2*n**(1/3)-2*n/9*math.log(n/math.e),(n,p,q,r)
    tot=float(s1+s2)
    if n<46: print(n,round(tot,5))
    if n>=33: worst=max(worst,tot)
print("max exact union bound 33<=n<700:",worst)
def paper(n):
    w=math.log(n,3); return [2*n/(3*(n-1)*(n-2)),6/n,12.5*w/n**2,w*w*(n/30)*(15/n)**7 if n>=45 else 0,w**3*1.55*n*math.exp(2*n**(1/3))*(n/math.e)**(-2*n/9)]
for n in (33,45): print(n,[round(x,4) for x in paper(n)],sum(paper(n)))
assert all(b<=a+1e-15 for n in range(45,3000) for a,b in zip(paper(n),paper(n+1)))
L5=lambda n:3*math.log(math.log(n,3))+math.log(1.55*n)+2*n**(1/3)-2*n/9*math.log(n/math.e)   # logs: the plain value underflows to 0
print("first n with plain value not decreasing:",next((n for n in range(33,3000) if paper(n+1)[4]>=paper(n)[4]),None),"values",[paper(n)[4] for n in (700,1000)])
assert all(L5(n+1)<L5(n) for n in range(33,20000)); print("fifth term decreasing (logs) 33..20000")
# frequency of failure at n=15,21 against the bound
random.seed(5)
for n in (15,21):
    bad=0
    for _ in range(1000):
        s=list(range(1,n)); random.shuffle(s); s=[0]+s; a=powers(list(range(n))); b=powers(s)
        bad+=not all(comm(a[n//p-1],b[n//q-1]) for p in pr(n) for q in pr(n))
    print("fail rate",n,bad/1000)
