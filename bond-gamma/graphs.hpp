#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <vector>

// Columns of the strict upper triangle, in order 01, 02, 12, 03, ...
using Code = uint64_t;
using Mask = unsigned;
inline int size_of(Mask s) { return __builtin_popcount(s); }
inline int first(Mask s) { return __builtin_ctz(s); }
inline Mask low(Mask s) { return s & -s; }
inline Code edge(int a, int b) {
    if (a > b) std::swap(a,b);
    return Code(1) << (b*(b-1)/2+a);
}
struct Graph {
    int n;
    std::array<Mask,12> adj{};
    explicit Graph(int order, Code code): n(order) {
        if(n<1 || n>11) throw std::invalid_argument("order out of range");
        for(int b=1;b<n;b++) for(int a=0;a<b;a++) if(code & edge(a,b)) {
            adj[a] |= 1u<<b;
            adj[b] |= 1u<<a;
        }
    }
    Mask all() const { return (1u<<n)-1; }
    Mask component(Mask s) const {
        Mask reached=low(s), todo=reached;
        while(todo) {
            int v=first(todo); todo ^= 1u<<v;
            Mask fresh=adj[v]&s&~reached; todo |= fresh; reached |= fresh;
        }
        return reached;
    }

    // Ordered equitable refinement followed by individualization. True/false
    // twins may be interchanged while fixing every other vertex.
    Code label(std::array<Mask,12> cells, int count) const {
        for(int i=0;i<count;i++) {
            bool split=false;
            for(int j=0;j<count;j++) {
                Mask cell=cells[j];
                if(!(cell & (cell-1))) continue;
                std::array<Mask,12> buckets{};
                for(Mask m=cell;m;m-=low(m))
                    buckets[size_of(adj[first(m)] & cells[i])] |= low(m);
                std::array<Mask,12> parts{}; int len=0;
                for(int k=0;k<=n;k++) if(buckets[k]) parts[len++]=buckets[k];
                if(len<2) continue;
                for(int k=count-1;k>j;k--) cells[k+len-1]=cells[k];
                for(int k=0;k<len;k++) cells[j+k]=parts[k];
                count+=len-1; split=true; break;
            }
            if(split) i=-1; // restart for this new ordered partition
        }
        int target=-1;
        for(int i=0;i<count;i++) if(size_of(cells[i])>1 &&
                (target<0 || size_of(cells[i])<size_of(cells[target]))) target=i;
        if(target<0) {
            Code result=0;
            for(int b=1;b<n;b++) for(int a=0;a<b;a++)
                if(adj[first(cells[b])] & cells[a]) result |= edge(a,b);
            return result;
        }
        Code best=~Code(0); Mask seen=0, group=cells[target];
        for(Mask m=group;m;m-=low(m)) {
            Mask v=low(m); bool twin=false;
            for(Mask z=seen;z;z-=low(z)) if(
                !((adj[first(v)] ^ adj[first(z)]) & ~(v|low(z)))) {twin=true;break;}
            if(twin) continue;
            seen |= v;
            auto child=cells;
            for(int k=count;k>target+1;k--) child[k]=child[k-1];
            child[target]=v; child[target+1]=group^v;
            best=std::min(best,label(child,count+1));
        }
        return best;
    }
    Code canonical() const {
        std::array<Mask,12> cells{}; cells[0]=all(); return label(cells,1);
    }
};
