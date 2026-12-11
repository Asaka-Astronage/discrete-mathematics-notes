// Enumerate compatible full layers by individual row masks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <fstream>
using namespace std;
constexpr int n=17,full=(1<<n)-1;
using Layer=array<int,n>;
int md(int k){return (k%n+n)%n;}
int rot(int k,int a){return ((unsigned(k)<<a)&full)|(k>>(n-a));}
void enumerate(const Layer& allowed,int i,int cols,int up,int down,Layer &q,vector<Layer>& out){
 if(i==n){out.push_back(q);return;}
 int opts=allowed[i]&~(cols|up|down);
 while(opts){int b=opts&-opts;opts-=b;q[i]=__builtin_ctz(b);
 enumerate(allowed,i+1,cols|b,rot(up|b,1),rot(down|b,n-1),q,out);}
}
Layer permitted(const Layer &p,int g){
 Layer a;a.fill(full);
 for(int y=0;y<n;y++)for(int e=-1;e<=1;e++)for(int f=-1;f<=1;f++)
  a[md(y+e*g)]&=~(1<<md(p[y]+f*g));
 return a;
}
bool fits(const Layer& a,const Layer& q){for(int i=0;i<n;i++)if(!(a[i]&(1<<q[i])))return false;return true;}
using Dom=array<vector<Layer>,n>;
long long nodes=0,found=0;
bool search(const Dom& dom,array<bool,n> used,array<Layer,n>& picked){
 int x=-1;for(int t=0;t<n;t++)if(!used[t]&&(x<0||dom[t].size()<dom[x].size()))x=t;
 if(x<0){found++;return true;}
 used[x]=true;
 for(auto &q:dom[x]){
  nodes++;Dom next;bool ok=true;
  for(int t=0;t<n&&ok;t++)if(!used[t]){
   auto mask=permitted(q,t-x);for(auto &r:dom[t])if(fits(mask,r))next[t].push_back(r);
   ok=!next[t].empty();
  }
  picked[x]=q;if(ok&&search(next,used,picked))return true;
 }
 return false;
}
long long six=0;
void partial(const Dom& dom,int start,int used){
 if(used==6){six++;return;}
 for(int x=start;x<=n-(6-used);x++)for(const Layer &q:dom[x]){
  Dom next;int live=0;
  for(int t=x+1;t<n;t++){
   auto mask=permitted(q,t-x);for(auto &r:dom[t])if(fits(mask,r))next[t].push_back(r);
   live+=!next[t].empty();
  }
  if(live>=5-used)partial(next,x+1,used+1);
 }
}
int main(){
 Layer mask,q;vector<Layer> normalized; mask.fill(full);mask[0]=1;
 enumerate(mask,0,0,0,0,q,normalized);
 set<Layer> seen;int classes=0,rejected=0;array<Layer,n> picked;
 for(auto &p:normalized){
  bool affine=true;for(int y=0;y<n;y++)affine&=p[y]==md(y*p[1]);
  if(affine||seen.count(p))continue;
  classes++;
  for(int swap=0;swap<2;swap++)for(int u=1;u<n;u++)for(int sign:{1,-1})for(int off=0;off<n;off++){
   for(int y=0;y<n;y++){int a=md(u*(y-off)),b=md(sign*u*(p[y]-p[off]));
    q[swap?b:a]=swap?a:b;}
   seen.insert(q);
  }
  Dom dom;bool ok=true;
  for(int g=1;g<n;g++){auto allowed=permitted(p,g);enumerate(allowed,0,0,0,0,q,dom[g]);ok=ok&&!dom[g].empty();}
  array<bool,n> used{};used[0]=true;picked[0]=p;
  partial(dom,1,1);if(!ok)rejected++;
  if(ok&&search(dom,used,picked)){
   ofstream file("witnesses/nonaffine17.json");file<<"[";for(int x=0;x<n;x++)for(int y=0;y<n;y++){
    if(x||y)file<<",";file<<"["<<x<<","<<y<<","<<picked[x][y]<<"]";}file<<"]\n";break;
  }
 }
 cout<<"normalized "<<normalized.size()<<" nonlinear covered "<<seen.size()<<" classes "<<classes<<" immediate "<<rejected<<" nodes "<<nodes<<" six "<<six<<" nonlinear solution "<<found<<"\n";
}
