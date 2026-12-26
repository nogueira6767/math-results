# Regime II (0<=u=ns<=4, n>=2000). Rigorous ball arithmetic.
from flint import arb,acb,ctx,arb_series
import sys
ctx.prec=64
def ball(lo,hi): return arb((lo+hi)/2,(hi-lo)/2)   # floats exactly representable dyadics
# h(y)=log(sinh(y/2)/(y/2)); h''=sum_{j>=1} B_{2j}(2j-1)/(2j)! y^{2j-2}, |B_2j|/(2j)! = 2 zeta(2j)/(2pi)^{2j}
J=60
bern=[None]+[ (arb.bernoulli(2*j) if hasattr(arb,'bernoulli') else None) for j in range(1,J)]
def coefs():
    from flint import fmpq
    import sympy
    b=[];f=1
    for j in range(1,J):
        q=sympy.bernoulli(2*j)/sympy.factorial(2*j);b.append(arb(fmpq(int(q.p),int(q.q))))
    return b
Bc=coefs()
def H2(y):
    a=abs(y).upper()
    if bool(arb(a)<4.5):
        s=acb(0);y2=y*y
        for j in range(59,0,-1): s=s*y2+Bc[j-1]*(2*j-1)
        # tail j>=60: sum 2zeta (2j-1) (a/2pi)^{2j-2}/(2pi)^2
        r=(arb(a)/(2*arb.pi()));t=arb(2.2)*(r**118)*119/(1-r*r)**2/(2*arb.pi())**2
        t=t.upper();return s+acb(arb(0,t),arb(0,t))
    sh=(y/2).sinh();return 1/(y*y)-1/(4*sh*sh)
def H3(y):
    a=abs(y).upper()
    if bool(arb(a)<4.5):
        s=acb(0);y2=y*y
        for j in range(59,1,-1): s=s*y2+Bc[j-1]*(2*j-1)*(2*j-2)
        s=s*y
        r=(arb(a)/(2*arb.pi()));t=arb(2.2)*(r**117)*119*118/(1-r*r)**3/(2*arb.pi())**3
        t=t.upper();return s+acb(arb(0,t),arb(0,t))
    sh=(y/2).sinh();return -2/(y*y*y)+(y/2).cosh()/(4*sh*sh*sh)
def integ(f,a,b): return acb.integral(lambda y,_:f(y),a,b,rel_tol=arb(2)**-20,abs_tol=arb(2)**-20)
def gl(f,a,b,N):  # rigorous: composite boxes for interval parameters
    s=acb(0);h=(b-a)/N
    for i in range(N):
        y=acb(ball(a+i*h,a+(i+1)*h));s+=f(y)*h
    return s
def K(w):  return integ(lambda y:y*y*H2(y*w),1,2)-integ(lambda y:y*y*H2(y*w),0,1)
def K3(w): return integ(lambda y:y**3*H3(y*w),1,2)-integ(lambda y:y**3*H3(y*w),0,1)
if __name__=="__main__":
    print(K(acb(0)),"expect 1/6");print(K(acb(4,2.5)),K3(acb(4,0)),K3(acb(1,0)),K3(acb(0,1)))
    import time;t=time.time();print(K(acb(ball(3.9375,4.0),ball(2.4375,2.5))),time.time()-t)
