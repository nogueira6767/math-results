from formulas import *
A=(0,1,11,21)
print("n=22 literal:",sorted({x for x,_ in signed_upto(A,2,22)}),"u=",u(22,4,2),"corr",corr(22,4,2))
def rho_lit(n,m,s):
    return min(len({x for x,_ in signed_upto(A,s,n)}) for A in combinations(range(n),m))
bad=0;c=0
for n in range(1,12):
    for m in range(1,n+1):
        for s in (1,2,3):
            r=rho_lit(n,m,s);c+=1
            if s>=2 and r!=corr(n,m,s): bad+=1;print("LIT BAD",n,m,s,r,corr(n,m,s))
            if s==1 and r!=u(n,m,1): print("s=1: conjecture fails n,m,true,u=",n,m,r,u(n,m,1))
print("literal cases",c,"bad",bad)
# symmetric reduction, bitmask
def rot(x,k,n,F): return ((x<<k)|(x>>(n-k)))&F
def add(X,S,n,F):
    r=0
    for k in S: r|=rot(X,k,n,F)
    return r
bad=0;c=0;fails={}
for n in range(2,31):
    F=(1<<n)-1
    best={}
    half=[k for k in range(1,n//2+1)]
    for mask in range(1<<len(half)):
        S=[0]
        for i,k in enumerate(half):
            if mask>>i&1:
                S.append(k)
                if 2*k!=n:S.append(n-k)
        t=len(S);X=sum(1<<k for k in S)
        for s in range(2,7):
            X=add(X,S,n,F);z=bin(X).count("1")
            if z<best.get((s,t),99): best[s,t]=z
    for s in range(2,7):
        cur=99
        for m in range(n,0,-1):
            cur=min(cur,best.get((s,m),99));c+=1
            if cur!=corr(n,m,s): bad+=1;print("SYM BAD",n,m,s,cur,corr(n,m,s))
            if cur!=u(n,m,s): fails.setdefault(n,[]).append((m,s,cur,u(n,m,s)))
print("sym cases",c,"bad",bad);print("conjecture failures",{k:x[:8] for k,x in fails.items()})
print("formula failures n<22, any s>=2:",[(n,m,s) for n in range(1,22) for m in range(1,n+1) for s in range(2,60) if u(n,m,s)!=corr(n,m,s)])
