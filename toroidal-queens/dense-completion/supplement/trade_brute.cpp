// Brute-force all 4-vs-4 disjoint planar trades over Z/n (directions: x, y, x+y, x-y lines),
// with A containing (0,0) (translation). For each trade, test whether A and B are "squares":
// centered set (4p - sum) closed under J(u,v)=(-v,u). Independent of Wave 3 code.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <array>
using namespace std;
int n;
static inline int md(long v){v%=n;if(v<0)v+=n;return (int)v;}
bool isSquare(const int*x,const int*y){
  int sx=0,sy=0;for(int i=0;i<4;i++){sx+=x[i];sy+=y[i];}
  int cx[4],cy[4];for(int i=0;i<4;i++){cx[i]=md(4L*x[i]-sx);cy[i]=md(4L*y[i]-sy);}
  for(int i=0;i<4;i++){int jx=md(-cy[i]),jy=cx[i];bool f=false;for(int k=0;k<4;k++)if(cx[k]==jx&&cy[k]==jy)f=true;if(!f)return false;}
  return true;
}
int main(int argc,char**argv){
  n=atoi(argv[1]);
  int perms[24][4];int np=0;int p[4]={0,1,2,3};
  do{bool der=true;for(int i=0;i<4;i++)if(p[i]==i)der=false;if(der){for(int i=0;i<4;i++)perms[np][i]=p[i];np++;}}while(next_permutation(p,p+4));
  long long trades=0,nonsqA=0,nonsqB=0,Aconsidered=0;
  int x[4],y[4];x[0]=0;y[0]=0;
  for(x[1]=1;x[1]<n;x[1]++)for(x[2]=1;x[2]<n;x[2]++){if(x[2]==x[1])continue;for(x[3]=1;x[3]<n;x[3]++){if(x[3]==x[1]||x[3]==x[2])continue;
  for(y[1]=1;y[1]<n;y[1]++){
    for(y[2]=1;y[2]<n;y[2]++){if(y[2]==y[1])continue;
      for(y[3]=1;y[3]<n;y[3]++){if(y[3]==y[1]||y[3]==y[2])continue;
        int s[4],d[4];for(int i=0;i<4;i++){s[i]=md(x[i]+y[i]);d[i]=md(x[i]-y[i]);}
        bool ok=true;for(int i=0;i<4&&ok;i++)for(int j=i+1;j<4;j++)if(s[i]==s[j]||d[i]==d[j]){ok=false;break;}
        if(!ok)continue;
        Aconsidered++;
        int ss[4],sd[4];for(int i=0;i<4;i++){ss[i]=s[i];sd[i]=d[i];}sort(ss,ss+4);sort(sd,sd+4);
        for(int q=0;q<np;q++){
          int e[4],t[4],u[4];for(int i=0;i<4;i++){e[i]=y[perms[q][i]];t[i]=md(x[i]+e[i]);u[i]=md(x[i]-e[i]);}
          sort(t,t+4);sort(u,u+4);
          bool tr=true;for(int i=0;i<4;i++)if(t[i]!=ss[i]||u[i]!=sd[i]){tr=false;break;}
          if(!tr)continue;
          trades++;
          if(!isSquare(x,y))nonsqA++;
          if(!isSquare(x,e))nonsqB++;
        }
      }}}}}
  printf("n=%d A-sets(with (0,0), all 16 lines distinct)=%lld trades(ordered A,B)=%lld nonsquare A=%lld nonsquare B=%lld\n",n,Aconsidered,trades,nonsqA,nonsqB);
}
