// For R=Z/n, dimension m, C = union of the M_m queen lines through 0 in R^m.
// For every u notin C (up to signed coordinate permutations), count queen directions w with
// (u + R w) ∩ C = ∅. Report the minimum and compare with D_m = 2*3^(m-3)+M_{m-3}.
// Membership test in C: all nonzero entries equal +-c for a common c (direct definition:
// u = t*w, w in {-1,0,1}^m). Also directly double-checked by explicit pencil set for small n.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
int n,m;
bool inC(const int*u){int c=-1;for(int i=0;i<m;i++){if(u[i]==0)continue;if(c<0)c=u[i];else if(u[i]!=c&&u[i]!=(n-c)%n)return false;}return true;}
int main(int argc,char**argv){
  n=atoi(argv[1]);m=atoi(argv[2]);
  // explicit pencil as a set (for validation of inC)
  vector<vector<int>> dirs;int tot=1;for(int i=0;i<m;i++)tot*=3;
  for(int c=0;c<tot;c++){vector<int>w(m);int x=c;for(int i=0;i<m;i++){w[i]=x%3-1;x/=3;}
    int f=0;for(int i=0;i<m;i++)if(w[i]){f=w[i];break;} if(f==1)dirs.push_back(w);}
  long long N=1;for(int i=0;i<m;i++)N*=n;
  vector<char> pencil(N,0);
  auto idx=[&](const int*u){long long r=0;for(int i=m-1;i>=0;i--)r=r*n+u[i];return r;};
  for(auto&w:dirs)for(int t=0;t<n;t++){int u[8];for(int i=0;i<m;i++)u[i]=((t*w[i])%n+n)%n;pencil[idx(u)]=1;}
  // validate inC on all points
  long long bad=0;{int u[8]={0};for(long long k=0;k<N;k++){long long x=k;for(int i=0;i<m;i++){u[i]=x%n;x/=n;} if(inC(u)!=(bool)pencil[k])bad++;}}
  // enumerate canonical u: coordinates in [0,(n-1)/2] sorted nondecreasing (signed perms act)
  int h=(n-1)/2;int u[8];for(int i=0;i<m;i++)u[i]=0;
  int minc=1<<30;long long cnt=0;int arg[8];
  vector<int> hist(dirs.size()+1,0);
  while(true){
    if(!pencil[idx(u)]){
      cnt++;int c=0;
      for(auto&w:dirs){bool hit=false;for(int t=1;t<n&&!hit;t++){int v[8];for(int i=0;i<m;i++)v[i]=((u[i]+t*w[i])%n+n)%n;if(pencil[idx(v)])hit=true;}if(!hit)c++;}
      hist[c]++;
      if(c<minc){minc=c;for(int i=0;i<m;i++)arg[i]=u[i];}
    }
    int i=m-1;while(i>=0&&u[i]==h)i--; if(i<0)break; u[i]++;for(int j=i+1;j<m;j++)u[j]=u[i];
  }
  int M3=1;for(int i=0;i<m-3;i++)M3*=3;int Dm=2*M3+(M3-1)/2;
  printf("n=%d m=%d pencil-test mismatches=%lld canonical u notin C=%lld min avoiding dirs=%d (D_m=%d) at u=(",n,m,bad,cnt,minc,Dm);
  for(int i=0;i<m;i++)printf("%d%s",arg[i],i+1<m?",":")");
  printf(" histogram(min..):");int shown=0;for(size_t k=0;k<hist.size()&&shown<5;k++)if(hist[k]){printf(" %zu:%d",k,hist[k]);shown++;}
  printf("\n");
}
