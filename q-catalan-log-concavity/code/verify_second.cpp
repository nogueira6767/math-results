// Independent exact check: C_n(q), half range, sum checked against Catalan number; log-concavity decided on 128-bit leading parts, exact on ties
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std; typedef unsigned __int128 U;
int main(int c,char**v){int nm=atoi(v[1]);long H=(long)nm*(nm-1)/2+2;vector<mpz_class>a(H+1);a[0]=1;long ex=0;
 vector<unsigned long> m(H+2);vector<long> e(H+2);mpz_class t;
 for(int n=1;n<=nm;n++){long h=(long)n*(n-1)/2;long lc=-1,un=-1;
  mpz_class S=0;for(long k=0;k<h;k++)S+=a[k];S=2*S+a[h];mpz_class B;mpz_bin_uiui(B.get_mpz_t(),2*n,n);B/=(n+1);
  if(n>1&&S!=B){printf("SUM FAIL %d\n",n);return 1;}
  if(h+1<=H&&n>1&&a[h+1]!=a[h-1]){printf("PAL FAIL %d\n",n);return 1;}
  for(long k=0;k<=h+1&&k<=H;k++){long b=a[k]==0?0:mpz_sizeinbase(a[k].get_mpz_t(),2);e[k]=b-62;if(b>62){mpz_tdiv_q_2exp(t.get_mpz_t(),a[k].get_mpz_t(),b-62);m[k]=t.get_ui();}else m[k]=a[k].get_ui()<<(62-b);}
  for(long k=1;k<=h;k++){bool ok;bool done=false;
   if(m[k-1]&&m[k]&&m[k+1]){U l=(U)m[k]*m[k],r=(U)(m[k-1]+1)*(m[k+1]+1);long d=2*e[k]-e[k-1]-e[k+1];
     if(d>=0&&d<3){ if((l<<d)>=r){ok=true;done=true;} } }   // l<2^124, shift<=2 safe
     if(!done&&m[k]&&m[k-1]&&m[k+1]){long d=2*e[k]-e[k-1]-e[k+1];U l=(U)m[k]*m[k],r=(U)(m[k-1]+1)*(m[k+1]+1);if(d<0&&d>-4&&l>=(r<<-d)){ok=true;done=true;}}
   if(!done){ex++;ok=a[k]*a[k]>=a[k-1]*a[k+1];}
   if(!ok)lc=k; if(k>=2&&a[k]<a[k-1])un=k;}
  if(n<=30||n%100==0||(n>20&&lc>71)||un>=0){printf("n=%d lc=%ld un=%ld exact=%ld\n",n,lc,un,ex);fflush(stdout);}
  if(n==nm)break; long N1=n+1; // multiply (1-q^{2n+2})(1-q^{2n+1}) / ((1-q^{n+1})(1-q^{n+2})), divisions first
  long T=min(H,(long)(n+1)*n/2+2);
  for(long k=N1;k<=H;k++)a[k]+=a[k-N1];
  for(long k=N1+1;k<=H;k++)a[k]+=a[k-N1-1];
  for(long k=H;k>=2*n+2;k--)a[k]-=a[k-2*n-2];
  for(long k=H;k>=2*n+1;k--)a[k]-=a[k-2*n-1];}
 puts("DONE");}
