// Iterated independent-set search with minimum-conflict insertions and perturbations.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
int main(int argc,char**argv){
    int n; cin>>n;
    vector<vector<int>> adj(n);
    for(auto &row:adj){int k;cin>>k;row.resize(k);for(int &x:row)cin>>x;}
    mt19937 gen(atoi(argv[2]));
    vector<int> chosen(n),conf(n),best,available(n),tabu(n);
    int size=0;
    auto flip=[&](int v,int add){
        chosen[v]=(add==1); size+=add;
        for(int u:adj[v]) conf[u]+=add;
    };
    for(int t=0;t<atoi(argv[1]);++t){
        if(t%400==0 && t){
            for(int i=0;i<n;i++)if(chosen[i])flip(i,-1);
            for(int u:best)if(gen()%100<75)flip(u,1);
        }
        int minimum=n+2,k=0;
        for(int i=0;i<n;i++)if(!chosen[i]){
            int cost=conf[i]+(tabu[i]>t ? 2:0);
            if(cost<minimum){k=0;minimum=cost;}
            if(cost==minimum)available[k++]=i;
        }
        if(!k)break;
        int v=available[gen()%k];
        for(int u:adj[v]) if(chosen[u]){flip(u,-1);tabu[u]=t+3+gen()%12;}
        flip(v,1);
        if(size>(int)best.size()){
            best.clear();for(int i=0;i<n;i++)if(chosen[i])best.push_back(i);
        }
    }
    for(int u:best)cout<<u<<" ";
}
