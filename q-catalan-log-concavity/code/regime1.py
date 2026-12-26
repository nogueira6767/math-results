# Regime I inequality, rigorous ball arithmetic (Arb). Everything in units: integral over theta = (1/(2M^3)) * M^{-3/2} * [tau-integrals]
from flint import arb,acb,ctx
ctx.prec=80
pi=arb.pi()
def I2(a,c): # int_a^inf tau^2 exp(-c tau^2)
    return a*(-c*a*a).exp()/(2*c)+pi.sqrt()/(4*c*c.sqrt())*(a*c.sqrt()).erfc()
def main(M,N=4000):
    # int_0^{tau1} exp(-pi^2/6 tau^2) cos(pi^2 tau^3/(6 sqrt M)) tau^2 (1-tau^2/(12M^3)) dtau, tau1=(3/pi)^{1/3} M^{1/6}; lower Riemann sum by balls
    t1=((3/pi).log()/3+M.log()/6).exp();h=t1/N;s=arb(0)
    A=pi*pi/6
    for i in range(N):
        lo=h*i;hi=h*(i+1)
        v=(-A*hi*hi).exp()*(A*hi**3/M.sqrt()).cos()*lo*lo*(1-hi*hi/(12*M**3))
        v=v.lower()
        if v>0:s+=v*h
    return t1,s
def run(M0,umin,Phi,cases):
    M=arb(M0);t1,mn=main(M);sq=M*M.sqrt()
    # near: t in [t1/.., tb]: exponent >= M t^2 (1.32/(1+tb^2)-Phi)
    tb=arb(cases[0]);c=arb("1.32")/(1+tb*tb)-Phi
    near=(1+tb*tb).sqrt()*I2(t1,c)
    num=4/(arb(umin).exp()-1)
    def ex(t):  # lower bound of exponent/M at t, valid & increasing afterwards
        a=Phi*t*t
        return arb("1.32")*t*t/(1+t*t)-(a if a<num else num)
    rem=near
    for x,y in zip(cases,cases[1:]):
        x=arb(x);y=arb(y);rem+=sq*(-M*ex(x)).exp()*(1+y*y).sqrt()*(y**3-x**3)/3
        assert M*ex(x)>1.5
    far=2*M**3*sq*2*pi*(1+pi*pi*M*M).sqrt()*(-M*(arb("0.95")-num)).exp()
    print("M0",M0,"main",mn.str(5),"near",near.str(5),"rem total",rem.str(5),"far",far.str(5),"OK",bool(mn>rem+far))
Phi=lambda u:(-arb(u)).exp()*(u*u+2*u+2)/(1-(-arb(u)).exp())**2
if __name__=="__main__":
  run("34.8",10,Phi(10),["0.5","0.6","0.8","1","1.5","2","3","6"])
  run("200",4,Phi(4),["0.3","0.35","0.4","0.5","0.7","1","2","6"])
