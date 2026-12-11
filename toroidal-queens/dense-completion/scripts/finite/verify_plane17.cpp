// Direct physical blockers, unnormalized six-level subsets, and row-pair counts.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <vector>
using namespace std;
constexpr int n=17;
int md(int k){return (k%n+n)%n;}
bool attacks(int x,int y,int z){
 int length=0;
 for(int d:{x,y,z}){d=md(d);d=min(d,n-d);if(d&&length&&d!=length)return false;if(d)length=d;}
 return length!=0;
}
int main(){
 int slopes=0,maxcommon=0,maxsum=0;vector<int> sets;
 for(int s=0;s<(1<<n);s++)if(__builtin_popcount(unsigned(s))==6)sets.push_back(s);
 for(int a=0;a<n;a++)for(int b=0;b<n;b++){
  bool valid=true;for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(attacks(x,y,a*x+b*y))valid=false;
  if(!valid)continue;slopes++;
  array<bitset<n*n>,n> blockers;
  array<array<int,n>,n> forbidden{};
  for(int t=1;t<n;t++)for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(attacks(x,y,a*x+b*y-t)){
   blockers[t].set(n*x+y);
   for(int i=0;i<n;i++)forbidden[t][i]|=1<<md(x+i);
  }
  for(int mask:sets){
   int sum=0;for(int t=1;t<n;t++){
    int count=0;for(int i=0;i<n;i++)if(!(mask&forbidden[t][i]))count++;
    sum+=count*count;
   }maxsum=max(maxsum,sum);
  }
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int t=1;t<n;t++){
   if((!i&&!j&&t==1)||attacks(i,j,a*i+b*j+t-1))continue;
   int k=0;for(int x=0;x<n;x++)for(int y=0;y<n;y++)
    if(blockers[1][x*n+y]&&blockers[t][md(x-i)*n+md(y-j)])k++;
   maxcommon=max(maxcommon,k);
  }
 }
 cout<<"slopes "<<slopes<<" raw six-subsets "<<sets.size()<<" max squared sum "<<maxsum<<" max common blockers "<<maxcommon<<"\n";
}
