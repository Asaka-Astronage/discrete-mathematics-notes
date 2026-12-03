// Independent enumeration: normalized seeds first, with no target data file.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using Mask = std::uint64_t;
constexpr int p=211;
constexpr Mask all=(Mask{1}<<35)-1;
std::array<Mask,p> differenceClass{};
std::unordered_set<Mask> pairs;
std::uint64_t seeds=0, matches=0;
std::array<int,7> points{0,1};

void listSeeds(int size, Mask used) {
    if (size==7) {
        ++seeds;
        matches += pairs.count(all ^ used);
        return;
    }
    for (int x=points[size-1]+1; x<=p-(7-size); ++x) {
        Mask next=used;
        bool ok=true;
        for (int i=0; i<size; ++i) {
            Mask bit=differenceClass[x-points[i]];
            if (next & bit) { ok=false; break; }
            next |= bit;
        }
        if (ok) {
            points[size]=x;
            listSeeds(size+1,next);
        }
    }
}

int main() {
    auto start=std::chrono::steady_clock::now();
    // Construct the quotient from the least of the six residues.
    std::unordered_map<int,int> index;
    for (int d=1; d<p; ++d) {
        int least=p;
        for (int t : {1,14,196}) {
            int r=d*t%p;
            least=std::min({least,r,p-r});
        }
        auto it=index.emplace(least, index.size()).first;
        differenceClass[d]=Mask{1}<<it->second;
    }
    if (index.size()!=35) return 2;
    std::set<Mask> rows;
    for (int a=1; a<p; ++a) for (int b=a+1; b<p; ++b) {
        std::array<int,7> row{0,a,14*a%p,196*a%p,b,14*b%p,196*b%p};
        std::set<int> diff;
        Mask covered=0;
        for (int x: row) for (int y: row) if (x!=y) {
            int d=(x-y+p)%p;
            diff.insert(d);
            covered |= differenceClass[d];
        }
        if (diff.size()==42) rows.insert(covered);
    }
    for(auto a: rows) for(auto b: rows) if (a<b && !(a&b)) pairs.insert(a|b);
    // Every five-row cover splits into two pairs and one row.
    std::uint64_t five=0;
    for (auto a: rows) for(auto b: pairs)
        if (!(a&b)) five+=pairs.count(all ^ (a|b));
    listSeeds(2, differenceClass[1]);
    std::cout << "rows " << rows.size() << " pair_unions " << pairs.size()
              << " five_fixed_splits " << five << " seeds " << seeds
              << " mixed_matches " << matches << " seconds "
              << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << '\n';
}
