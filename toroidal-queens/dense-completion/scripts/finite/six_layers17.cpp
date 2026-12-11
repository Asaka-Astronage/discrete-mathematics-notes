// Independent check of the side-17 "finite layer fact" with NO symmetry reduction on anchors.
// Layer at x=g is a full planar toroidal queen permutation r: Z17->Z17 (r, r+id, r-id bijective).
// Layers r1 at g1 and r2 at g2 (delta=g2-g1 != 0) are compatible iff for all y and j,k in {-1,0,1}:
//   r2(y) != r1(y - j*delta) + k*delta   (no physical queen line joins two queens).
// Mode "six": for every normalized anchor q (q(0)=0) at x=0, count 5-sets of partners at distinct
//   positions in 1..16 pairwise compatible and compatible with the anchor.
// Mode "full": count complete 17-layer solutions with layer 0 = q (all normalized anchors).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <array>
using namespace std;
const int N=17;

#include <array>
static inline int md(int v){v%=N;if(v<0)v+=N;return v;}
vector<array<int,N>> table;
void genAll(int y,int used,int us,int ud,array<int,N>&r,vector<array<int,N>>&out,const int*forb){
  if(y==N){out.push_back(r);return;}
  for(int z=0;z<N;z++){
    if(used>>z&1)continue; int s=md(z+y),d=md(z-y);
    if(us>>s&1||ud>>d&1)continue; if(forb&&(forb[y]>>z&1))continue;
    r[y]=z;genAll(y+1,used|1<<z,us|1<<s,ud|1<<d,r,out,forb);
  }
}
bool compat(const array<int,N>&r1,const array<int,N>&r2,int delta){
  for(int y=0;y<N;y++)for(int j=-1;j<=1;j++){int b=r1[md(y-j*delta)];for(int k=-1;k<=1;k++)if(r2[y]==md(b+k*delta))return false;}
  return true;
}
long long found;long long limit;
int target;
void rec(int depth,int lastg,vector<vector<array<int,N>>>&lists,vector<int>&pos,vector<array<int,N>>&chosen){
  if(depth==target){found++;return;}
  if(found>=limit)return;
  for(int g=lastg+1;g<N;g++){
    if(16-g+1 < target-depth) break;
    for(auto&r:lists[g]){
      vector<vector<array<int,N>>> nl(N);
      for(int h=g+1;h<N;h++)for(auto&s:lists[h])if(compat(r,s,h-g))nl[h].push_back(s);
      pos.push_back(g);chosen.push_back(r);
      rec(depth+1,g,nl,pos,chosen);
      pos.pop_back();chosen.pop_back();
      if(found>=limit)return;
    }
    if(target==16) break; // full mode: every position must be used in order
  }
}
int main(int argc,char**argv){
  if(argc!=2 || (string(argv[1])!="six" && string(argv[1])!="full")) return 2;
  string mode=argv[1];
  array<int,N> r;genAll(0,0,0,0,r,table,nullptr);
  printf("full planar permutations: %zu\n",table.size());
  vector<array<int,N>> anchors;for(auto&q:table)if(q[0]==0)anchors.push_back(q);
  int nlin=0;
  auto isLinear=[&](const array<int,N>&q){for(int y=0;y<N;y++)if(q[y]!=md(q[1]*y))return false;return true;};
  for(auto&q:anchors)nlin+=isLinear(q);
  printf("normalized anchors: %zu linear: %d nonlinear: %zu\n",anchors.size(),nlin,anchors.size()-nlin);
  target=(mode=="six")?5:16;limit=(mode=="six")?1000000000LL:1000000000LL;
  long long totLin=0,totNon=0;long long candNon=0,candLin=0;int anchorsWithAnyPartner=0;
  for(auto&q:anchors){
    bool lin=isLinear(q);
    vector<vector<array<int,N>>> lists(N);
    long long cs=0;
    for(int g=1;g<N;g++){
      int forb[N];for(int y=0;y<N;y++){forb[y]=0;for(int j=-1;j<=1;j++)for(int k=-1;k<=1;k++)forb[y]|=1<<md(q[md(y-j*g)]+k*g);}
      array<int,N> rr;genAll(0,0,0,0,rr,lists[g],forb);cs+=lists[g].size();
      // cross-check generator against direct compat on a few
      for(auto&s:lists[g]) if(!compat(q,s,g)){printf("BUG compat mismatch\n");return 1;}
    }
    if(cs)anchorsWithAnyPartner++;
    found=0;vector<int>pos;vector<array<int,N>>ch;
    rec(0,0,lists,pos,ch);
    if(lin){totLin+=found;candLin+=cs;}else{totNon+=found;candNon+=cs;}
  }
  printf("mode=%s: nonlinear anchors total partner-candidates %lld, %s found with nonlinear anchor: %lld\n",mode.c_str(),candNon,mode=="six"?"5-partner sets":"full solutions",totNon);
  printf("mode=%s: linear anchors (positive control) partner-candidates %lld, found: %lld\n",mode.c_str(),candLin,totLin);
  printf("anchors with at least one partner at some gap: %d\n",anchorsWithAnyPartner);
  return !(totNon == 0 && totLin == (mode == "six" ? 6782208 : 120));
}
