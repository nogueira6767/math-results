// Reads graphs in graph6 format (from nauty geng) on standard input. For every graph with
// d(x)+d(y) >= n+1 on nonadjacent pairs, and minimal with that property, it tests every nonempty
// even S. Usage: geng -c -q 8 | ./search 1
#include <bits/stdc++.h>
using namespace std; int n; unsigned a[16]; unsigned S,ALL; long long cnt; 
// stack of vertices needing expansion; used mask
bool ext(unsigned used,int*st,int sp){
  if(!sp) return used==ALL;
  int left=__builtin_popcount(ALL&~used);
  // each unused nothing-left check
  int v=st[sp-1]; unsigned c=a[v]&~used;
  if(S>>v&1){
    int sv=st[sp-1];
    // two children
    for(unsigned x=c;x;x&=x-1){int i=__builtin_ctz(x);for(unsigned y=x&(x-1);y;y&=y-1){int j=__builtin_ctz(y);
      int s2[16];memcpy(s2,st,sizeof(int)*(sp-1));s2[sp-1]=i;s2[sp]=j; if(ext(used|1u<<i|1u<<j,s2,sp+1))return true;}}
    (void)sv; int s2[16];memcpy(s2,st,sizeof(int)*(sp-1)); return ext(used,s2,sp-1);
  } else { if(!left) return false;
    for(unsigned x=c;x;x&=x-1){int i=__builtin_ctz(x);int s2[16];memcpy(s2,st,sizeof(int)*(sp-1));s2[sp-1]=i;if(ext(used|1u<<i,s2,sp))return true;}
    return false;}
}
bool ok(){ // root any leaf r in S
  for(unsigned x=S;x;x&=x-1){int r=__builtin_ctz(x);
    for(unsigned y=a[r];y;y&=y-1){int c=__builtin_ctz(y);int st[16]={c};if(ext(1u<<r|1u<<c,st,1))return true;}}
  return false;}
int main(int argc,char**argv){string s;long long tot=0,bad=0;int def=argc>1?atoi(argv[1]):1;
 while(getline(cin,s)){n=s[0]-63;ALL=(1u<<n)-1;memset(a,0,sizeof a);int k=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)a[i]|=1u<<j,a[j]|=1u<<i;
  bool o=true;for(int i=0;i<n&&o;i++)for(int j=i+1;j<n;j++)if(!(a[i]>>j&1)&&__builtin_popcount(a[i])+__builtin_popcount(a[j])<n+def){o=false;break;}
  if(!o)continue;tot++;
  // minimality: skip if some edge removal keeps condition
  bool mn=true;for(int i=0;i<n&&mn;i++)for(int j=i+1;j<n&&mn;j++)if(a[i]>>j&1){a[i]^=1u<<j;a[j]^=1u<<i;bool g=true;
    for(int p=0;p<n&&g;p++)for(int q=p+1;q<n;q++)if((p==i||p==j||q==i||q==j)&&!(a[p]>>q&1)&&__builtin_popcount(a[p])+__builtin_popcount(a[q])<n+def){g=false;break;}
    a[i]^=1u<<j;a[j]^=1u<<i; if(g)mn=false;}
  if(!mn)continue;cnt++;
  for(S=1;S<=ALL;S++)if(!(__builtin_popcount(S)&1)&&!ok()){bad++;printf("BAD %s S=%x\n",s.c_str(),S);fflush(stdout);break;}
 }
 printf("n=%d ore=%lld minimal=%lld bad=%lld\n",n,tot,cnt,bad);}
