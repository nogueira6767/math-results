// independent F.5 check: for each (h,d) is there B, |B|=vh+1, 0 notin hB ? DFS on j-fold sumsets.
#include <cstdio>
#include <vector>
#include <numeric>
#include <cstdlib>
typedef unsigned long long U; int d,h,need; U F; long nodes;
U rot(U x,int k){return k?((x<<k)|(x>>(d-k)))&F:x;}
int vg(int g){int r=0;for(int c=1;c<=d;c++)if(d%c==0){int a=c-1-std::gcd(c,g);int q=(a>=0?a/h:-1)+1;if(q*(d/c)>r)r=q*(d/c);}return r;}
// S[j]= sums of exactly j elements (j<=h)
bool rec(int i,int c,const std::vector<U>&S){ nodes++; if(c>=need)return true; if(c+d-i<need)return false;
 // x forbidden if j*x + s =0 for s in S[h-j], j>=1
 std::vector<int> ok; for(int x=i;x<d;x++){bool b=false;for(int j=1;j<=h&&!b;j++){int t=(int)((d-(long)j*x%d)%d);if(S[h-j]>>t&1)b=true;}if(!b)ok.push_back(x);}
 for(size_t a=0;a<ok.size();a++){ if(c+(int)(ok.size()-a)<need)return false; int x=ok[a];
  std::vector<U>T(h+1);T[0]=1;for(int j=1;j<=h;j++)T[j]=S[j]|rot(T[j-1],x); if(rec(x+1,c+1,T))return true;}
 return false;}
int main(int c,char**v){int N=atoi(v[1]);int gap=0,bad=0,low=0;for(d=1;d<=N;d++){F=(d==64)?~0ULL:(1ULL<<d)-1;for(h=3;h<=N;h++){int a=vg(h),b=vg(1);std::vector<U>S(h+1,0);S[0]=1;
 if(d<=24||a<b){need=a;if(a>0&&!rec(0,0,S)){low++;printf("LOW %d %d\n",d,h);} need=a+1;gap+=a<b;if(rec(0,0,S)){bad++;printf("BAD n=%d h=%d v=%d\n",d,h,a);}}}fflush(stdout);}
 printf("n<=%d 3<=h<=n_max gap cases %d low %d bad %d nodes %ld\n",N,gap,low,bad,nodes);}
