from regime2 import *
from regime1 import I2
import math,sys
pi=arb.pi();n=arb(2000)
def up(x): return float(x.upper())*(1+1e-12)+1e-15 if float(x.upper())>0 else float(x.upper())*(1-1e-12)+1e-15
def lo(x): return -up(-x)
D=32               # cell size 1/32 in u and tau
TM=80              # tau up to 2.5
# Lipschitz constant for K on coarse boxes 1/8 x 1/8 : sup |K3|
def K3box(u0,u1,t0,t1):
    w=acb(ball(u0,u1),ball(t0,t1));
    v=gl(lambda y:y**3*H3(y*w),1.0,2.0,128)-gl(lambda y:y**3*H3(y*w),0.0,1.0,128)
    return up(abs(v))
lip={}
mx=0
for i in range(32):
    for j in range(20):
        lip[i,j]=K3box(i/8,(i+1)/8,j/8,(j+1)/8)
    mx=max(mx,max(lip[i,j] for j in range(5)))
print("sup|K3| all",max(lip.values()),"tau<=.625:",mx,flush=True)
# Fine evaluation of K at cell centres
Klo=[[0]*TM for _ in range(4*D)];Khi=[[0]*TM for _ in range(4*D)]
rad=math.sqrt(2)/(2*D)*(1+1e-12)
for i in range(4*D):
    for j in range(TM):
        v=K(acb((i+.5)/D,(j+.5)/D)).real;L=lip[i*8//D,j*8//D]
        # the segment from centre to any point of the cell stays in the cell, hence in the coarse box
        Klo[i][j]=lo(v)-L*rad;Khi[i][j]=up(v)+L*rad
# sums-vs-integral constant for F''' : |F'''(s-i th)| <= n^4( |K3| + (var+2sup)/n ), b(y)=y^3 h'''(yw), y in[0,2]
def bsup():
    B=0;V=0
    for i in range(32):
        for j in range(5):
            w=acb(ball(i/8,(i+1)/8),ball(j/8,(j+1)/8));tv=0;sb=0
            N=400
            for k in range(N):
                y=acb(ball(2*k/N,2*(k+1)/N));sb=max(sb,up(abs(y**3*H3(y*w))))
                # b' = 3y^2 h''' + y^3 w h''''  ; h'''' by Cauchy estimate-free closed form below
                tv+=up(abs(3*y*y*H3(y*w)+y**3*w*H4(y*w)))*2/N
            B=max(B,sb);V=max(V,tv)
    return B,V
def H4(y):
    a=abs(y).upper()
    if bool(arb(a)<4.5):
        s=acb(0);y2=y*y
        for j in range(59,1,-1): s=s*y2+Bc[j-1]*(2*j-1)*(2*j-2)*(2*j-3)
        r=(arb(a)/(2*pi));t=(arb(2.2)*(r**116)*119*118*117/(1-r*r)**4/(2*pi)**4).upper()
        return s+acb(arb(0,t),arb(0,t))
    sh=(y/2).sinh();ch=(y/2).cosh();return 6/y**4+1/(8*sh*sh)-3*ch*ch/(8*sh**4)
B,V=bsup();print("sup b",B,"tv b'",V,flush=True)
# A = sup a(2)/t^2 : a(y)/t^2 = y^2 int_0^1 (1-rho) Re h''(y(u+i rho t)) d rho <= y^2/2 sup Re h''
A=0
for i in range(32):
    for j in range(20):
        w=acb(ball(i/8,(i+1)/8),ball(j/8,(j+1)/8));A=max(A,up(abs(H2(2*w))))
A=2*A;print("a(2)<=A t^2, A=",A,flush=True)
worst=9;c3all=0
for i in range(4*D):
    # c3 for this u-cell, tau<=.625
    c3=max(lip[i*8//D,j] for j in range(5))+(V+3*B)/2000
    c3a=arb(c3)
    t1=(3*pi/(c3a*n)).root(3)          # n c3 t1^3/6 = pi/2
    assert t1<0.625
    # upper bound of 2E/t^2 for t<=t1 : sup of Re K on tau<=t1 ; plus 4A/n
    vb=arb(max(Khi[i][j] for j in range(20)))+4*arb(A)/n
    # lower bound of E/t^2 for t in [t1,2.5]
    P=0.0;dP=0.0;al=9
    for j in range(TM):
        P0=P;d0=dP;k=Klo[i][j];h=1/D
        P=P0+d0*h+k*h*h/2;dP=d0+k*h
        t_hi=(j+1)/D
        if bool(arb(t_hi)>t1):
            # on the cell, P concave/convex quadratic with P'>=0 -> P>=P0
            m=P0-max(0,-d0)*h-max(0,-k)*h*h/2;assert m>0;al=min(al,m*(1-1e-10)/(t_hi*t_hi))
    J=next(j for j in range(TM) if bool(arb((j+1)/D)>t1))  # cells 0..J cover (0,t1(2000)]
    small=min(Klo[i][j] for j in range(J+1))/2*(1-1e-10)   # E/t^2=int_0^1(1-r)Re K(u+irt)dr >= min Re K/2 there
    slack=min(slack,small/al) if i else small/al
    al=arb(al)-2*arb(A)/n
    assert al>0
    # tau units: t=tau/sqrt n
    T1=t1*n.sqrt();N=300;h=T1/N;mn=arb(0)
    for q in range(N):
        l=h*q;r=h*(q+1);v=(-vb*r*r/2).exp()*(c3a*r**3/(6*n.sqrt())).cos()*l*l*(1-arb(1)/(12*n*n));v=v.lower()
        if v>0:mn+=v*h
    rem=I2(T1,al)
    # far: theta in [2.5/n,pi]: |C(z)|/C(x) <= (2n+1)*4.3 sqrt n exp(-(W-R)), W>= n tanh(2)/4-1/4, R<=1/(4 sin(1.25/n))
    W=n*arb(2).tanh()/4-arb("0.25");R=1/(4*(arb("1.25")/n).sin())
    far=2*n**3*n*n.sqrt()*2*pi*(2*n+1)*arb("4.3")*n.sqrt()*(R-W).exp()
    ratio=float(((rem+far)/mn).upper());worst=min(worst,1-ratio)
    if i%16==0:print("u",i/D,"c3",round(c3,4),"t1",t1.str(4),"vbar",vb.str(4),"alpha",al.str(4),"main",mn.str(4),"rem",rem.str(4),"far",far.str(3),"ratio",round(ratio,4),flush=True)
    assert ratio<1
print("min margin 1-ratio =",worst)

print("ALPHA PATCH: min over u-cells of (inf_{t<=t1} E/t^2 bound)/alpha =",slack,"(>=1 means alpha valid on all of (0,2.5])")
assert slack>=1
