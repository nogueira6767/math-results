# written from the book statements only
from math import gcd
from itertools import combinations, combinations_with_replacement as cwr, product
import sys
def D(n): return [d for d in range(1,n+1) if n%d==0]
def v(k):
    c=0
    while k%2==0: k//=2; c+=1
    return c
def vg(g,n,h): return max(((d-1-gcd(d,g))//h+1)*(n//d) for d in D(n))
def vpm(n,h): return max((2*((d-2)//(2*h))+1)*(n//d) for d in D(n))
def signed_upto(A,s,n):  # [0,s]±A by definition: all integer coefficient vectors of weight<=s
    cur={(0,0)}
    for a in A:
        cur={((x+l*a)%n,w+abs(l)) for x,w in cur for l in range(-(s-w),s-w+1)}
    return cur
def f(d,m,s): return (s*(-(-m//d))-s+1)*d
def u(n,m,s):
    return min(f(d,m,s) if v(n)>=v(d*(-(-m//d))) else f(d,m+d,s) for d in D(n))
def corr(n,m,s):
    b=[]
    for d in D(n):
        S=-(-m//d)
        if v(n)>=v(d*S): b.append((s*S-s+1)*d)
        elif (n//d)%2: b.append((s*S+1)*d)
        else: b.append(s*S*d)
    return min(b)
