// exact coefficients of C_n(q) for all n<=nmax via C_{n+1}=C_n (1+q^{n+1})(1-q^{2n+1})/(1-q^{n+2})
// checks: LC at every 1<=k<=N/2 (N=n(n-1)), monotonicity on 1<=k<=N/2, palindromy near the centre
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
int main(int c,char**v){int nm=atoi(v[1]);long H=(long)nm*(nm-1)/2+8;vector<mpz_class> a(H+1);a[0]=1; // C_1=1
 vector<double> d(H+1);vector<long> e(H+1);int minLC=0;long exact=0;
 for(int n=1;n<=nm;n++){ // a = C_n
  long N=(long)n*(n-1),h=N/2;long top=min(H,h+1);
  for(long k=0;k<=top;k++)d[k]=mpz_get_d_2exp(&e[k],a[k].get_mpz_t());
  long lastLC=-1,lastU=-1;for(long k=1;k<=h;k++){
   bool ok; // truncated mantissas: a in [d,d(1+2^-52))*2^e
   if(d[k-1]>0&&d[k+1]>0&&d[k]>0){double L=ldexp(d[k]*d[k],(int)(2*e[k]-e[k-1]-e[k+1])),R=d[k-1]*d[k+1]*(1+1e-14);if(L>R)ok=true;else{exact++;ok=a[k]*a[k]>=a[k-1]*a[k+1];}}
   else ok=a[k]*a[k]>=a[k-1]*a[k+1];
   if(!ok)lastLC=k;
   if(k>=2){bool u;if(e[k]!=e[k-1])u=e[k]>e[k-1]||false;else if(d[k]!=d[k-1])u=d[k]>d[k-1];else u=a[k]>=a[k-1];if(a[k]==0||a[k-1]==0)u=a[k]>=a[k-1];if(!u)lastU=k;}}
  for(long i=1;i<=6&&i<=h;i++)if(h+i<=H&&a[h+i]!=a[h-i]){printf("PALINDROME FAIL n=%d\n",n);return 1;}
  if(n<=25||n%50==0||lastU>=0||lastLC>71){printf("n=%d N/2=%ld lastLCfail=%ld lastUfail=%ld exactchecks=%ld\n",n,h,lastLC,lastU,exact);fflush(stdout);}
  if(n==nm)break;
  for(long k=H;k>=n+1;k--)a[k]+=a[k-n-1];
  for(long k=H;k>=2*n+1;k--)a[k]-=a[k-2*n-1];
  for(long k=n+2;k<=H;k++)a[k]+=a[k-n-2];
 }
 puts("DONE");}
