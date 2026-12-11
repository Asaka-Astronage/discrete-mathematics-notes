// Structured brute force of the last step of the d=4,h=14 endpoint (Theorem B), prime n.
// Input structure (from equality in (2), see the higher-dimensional endpoint in Section 4 of the paper): heavy box {0,a}^3
// plus 6 exceptional labels, two per coordinate i, with component i outside {0,a} and the
// other two components in {0,a}. After the a=+-b step and dilation, a=1.
// We do NOT use the final c in {0,a} argument: we brute-force all exceptional choices and test
// the nine forms (x_i and x_i +- x_j): thin (count 1..4) totals <= 2. Expect: no survivor.
// Also run a version WITHOUT the a=+-b normalization for n=7 (a1=1, a2,a3 free) as a check.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
using namespace std;
int n;
int forms[9][3]={{1,0,0},{0,1,0},{0,0,1},{1,1,0},{1,-1,0},{1,0,1},{1,0,-1},{0,1,1},{0,1,-1}};
long long survivors=0,tested=0;
bool ok(const vector<array<int,3>>&L){
  // distinct
  for(size_t i=0;i<L.size();i++)for(size_t j=i+1;j<L.size();j++)if(L[i]==L[j])return false;
  for(int f=0;f<9;f++){int cnt[64]={0};for(auto&l:L){int v=((forms[f][0]*l[0]+forms[f][1]*l[1]+forms[f][2]*l[2])%n+n)%n;cnt[v]++;}
    int thin=0;for(int c=0;c<n;c++)if(cnt[c]>=1&&cnt[c]<=4)thin+=cnt[c]; if(thin>2)return false;}
  return true;
}
int main(int argc,char**argv){
  n=atoi(argv[1]);int free_a=argc>2;
  int a1=1;
  for(int a2=1;a2<n;a2++)for(int a3=1;a3<n;a3++){
    if(!free_a&&(a2!=1||a3!=1))continue;
    int A[3]={a1,a2,a3};
    vector<array<int,3>> box;for(int m=0;m<8;m++)box.push_back({(m&1)?A[0]:0,(m&2)?A[1]:0,(m&4)?A[2]:0});
    vector<vector<array<int,3>>> opt(3);
    for(int i=0;i<3;i++)for(int c=0;c<n;c++){if(c==0||c==A[i])continue;for(int m=0;m<4;m++){array<int,3>l;int k=0;for(int j=0;j<3;j++){if(j==i)l[j]=c;else{l[j]=((m>>k)&1)?A[j]:0;k++;}}opt[i].push_back(l);}}
    size_t O=opt[0].size();
    for(size_t p=0;p<O;p++)for(size_t q=p+1;q<O;q++)
    for(size_t r=0;r<O;r++)for(size_t s=r+1;s<O;s++)
    for(size_t t=0;t<O;t++)for(size_t u=t+1;u<O;u++){
      vector<array<int,3>>L=box;L.push_back(opt[0][p]);L.push_back(opt[0][q]);L.push_back(opt[1][r]);L.push_back(opt[1][s]);L.push_back(opt[2][t]);L.push_back(opt[2][u]);
      tested++; if(ok(L))survivors++;
    }
  }
  printf("n=%d %s: configurations tested %lld, survivors %lld\n",n,free_a?"(a1=1, a2,a3 free)":"(a1=a2=a3=1)",tested,survivors);
}
