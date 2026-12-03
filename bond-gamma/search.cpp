// Exact evaluation via a rooted rearrangement of the source's (3.1).
#include "graphs.hpp"
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <unordered_map>
using Int = int64_t;
constexpr int degree_slots=7; // supports n<=11, including auxiliary degree floor(n/2)
using Poly=std::array<Int,degree_slots>;
const Poly one={1};
Poly product(const Poly& a,const Poly& b) {
    Poly p{};
    for(int i=0;i<degree_slots;i++) if(a[i])
        for(int j=0;i+j<degree_slots;j++) if(b[j]) p[i+j]+=a[i]*b[j];
    return p;
}
void add_product(Poly& dest,const Poly& a,const Poly& b,int sign,int shift=0) {
    for(int i=0;i+shift<degree_slots;i++) if(a[i])
        for(int j=0;i+j+shift<degree_slots;j++) if(b[j])
            dest[i+j+shift]+=sign*a[i]*b[j];
}
struct Values {
    Poly gamma{}, component_product{};
    int singles=0;
    bool connected=false;
};
struct FastInduced {
    using ByteMap=std::array<Code,256>;
    int chunks;
    std::vector<ByteMap> table;
    explicit FastInduced(int n): chunks((n*(n-1)/2+7)/8),table((1<<n)*chunks) {
        for(Mask mask=0;mask<(1u<<n);mask++) {
            std::array<Code,56> moved{};
            int ib=0;
            for(int b=0;b<n;b++) if(mask & (1u<<b)) {
                int ia=0;
                for(int a=0;a<b;a++) if(mask & (1u<<a))
                    moved[b*(b-1)/2+a]=edge(ia++,ib);
                ib++;
            }
            for(int k=0;k<chunks;k++) {
                auto& tab=table[mask*chunks+k];
                for(Mask x=1;x<256;x++) tab[x]=tab[x-low(x)] | moved[8*k+first(x)];
            }
        }
    }
    Code get(Code g, Mask s) const {
        Code sub=0;
        for(int k=0;k<chunks;k++,g>>=8) sub |= table[s*chunks+k][g&255];
        return sub;
    }
};
struct Solver {
    std::vector<FastInduced> induce;
    std::array<std::unordered_map<Code,Values>,12> cache;
    std::array<Poly,12> h{};
    std::unordered_map<Code,Values> nine_classes;
    explicit Solver(int n) {
        for(int i=0;i<=n;i++) induce.emplace_back(i);
        h[0]=h[1]=one;
        for(int i=2;i<=n;i++) {
            h[i]=h[i-1];
            for(int j=1;j<degree_slots;j++) h[i][j]-=h[i-2][j-1];
        }
    }
    Values value(int n, Code g) {
        if(n==1) return {one,one,1,true};
        auto& table=cache[n];
        auto it=table.find(g);
        if(it!=table.end()) return it->second;
        Graph graph(n,g);
        const bool use_classes=(n==9 && induce.size()>10);
        Code key=0;
        if(use_classes) {
            key=graph.canonical();
            auto known=nine_classes.find(key);
            if(known!=nine_classes.end()) {
                if(table.size()>=500000) table.clear();
                table.emplace(g,known->second);
                return known->second;
            }
        }
        Mask all=graph.all(), comp=graph.component(all);
        Values value;
        if(comp!=all) {
            auto a=subgraph(n,g,comp), b=subgraph(n,g,all^comp);
            value.singles=a.singles+b.singles;
            value.component_product=product(a.component_product,b.component_product);
        } else {
            value.connected=true;
            // Root at vertex zero. Each nonempty complement omits that root.
            for(Mask rest=2;rest<all;rest+=2) {
                auto block=subgraph(n,g,all^rest);
                if(!block.connected) continue;
                auto other=subgraph(n,g,rest);
                auto weight=product(block.gamma,other.component_product);
                int i=other.singles, sign=(i%2 ? 1 : -1);
                add_product(value.gamma,weight,h[i],sign);
                if(i) add_product(value.component_product,weight,h[i-1],-sign,1);
            }
        }
        // Erasure is safe: recursive values are copied, never held by reference.
        if(use_classes) nine_classes.emplace(key,value);
        if(n<=8 || use_classes) {
            if(table.size()>=500000) table.clear();
            table.emplace(g,value);
        }
        return value;
    }
    Values subgraph(int n,Code g,Mask s) {
        return value(size_of(s),induce[n].get(g,s));
    }
};
void write_vector(std::ostream& out,const Poly& p,int n) {
    for(int j=0;j<=(n-1)/2;j++) out<<'\t'<<p[j];
}
void nonnegative(const Poly& vec,int n, Code g, Code h) {
    for(int j=0;j<=(n-1)/2;j++) if(vec[j]<0) {
        std::cerr<<"CANDIDATE n="<<n<<" G="<<g<<" H="<<h<<" j="<<j<<" value="<<vec[j]<<'\n';
        throw std::runtime_error("negative coefficient");
    }
}
int main(int argc,char** argv) {
    if(argc!=3) return 1;
    std::string mode=argv[1]; int n=std::stoi(argv[2]);
    if(n<1 || n>11) return 1;
    if(mode=="values" || mode=="stdin") {
        Solver solver(n);
        std::ifstream input; std::ofstream output;
        if(mode=="values") {
            input.open("connected"+std::to_string(n)+".txt");
            output.open("gamma"+std::to_string(n)+".tsv");
            if(!input || !output) throw std::runtime_error("files");
        }
        std::istream& in=mode=="values"?static_cast<std::istream&>(input):std::cin;
        std::ostream& out=mode=="values"?static_cast<std::ostream&>(output):std::cout;
        int count=0; Code g;
        while(in>>g) {
            auto v=solver.value(n,g);
            if(!v.connected) throw std::runtime_error("expected connected graph");
            nonnegative(v.gamma,n,g,0);
            out<<g; write_vector(out,v.gamma,n); out<<'\n'; ++count;
        }
        std::cerr<<"n="<<n<<" values="<<count<<'\n';
    } else if(mode=="edges") {
        std::unordered_map<Code,Poly> rows;
        std::ifstream in("gamma"+std::to_string(n)+".tsv"); Code g;
        if(!in) throw std::runtime_error("missing values");
        while(in>>g) {
            Poly v{};
            for(int j=0;j<=(n-1)/2;j++) if(!(in>>v[j])) throw std::runtime_error("row");
            rows.emplace(g,v);
        }
        uint64_t count=0, bridges=0;
        Poly minima; minima.fill(std::numeric_limits<Int>::max());
        for(auto& row:rows) for(int b=1;b<n;b++) for(int a=0;a<b;a++) {
            Code e=edge(a,b);
            if(!(e & row.first)) continue;
            Graph smaller(n,row.first^e);
            if(smaller.component(smaller.all())!=smaller.all()) {bridges++;continue;}
            auto& lower=rows.at(smaller.canonical());
            Poly delta{};
            for(int j=0;j<=(n-1)/2;j++) {
                delta[j]=row.second[j]-lower[j];
                minima[j]=std::min(minima[j],delta[j]);
            }
            nonnegative(delta,n,row.first,row.first^e); count++;
        }
        std::cout<<"n="<<n<<" graphs="<<rows.size()<<" nonbridges="<<count<<" bridges="<<bridges;
        if(count) {std::cout<<" coordinate_min";write_vector(std::cout,minima,n);}
        std::cout<<std::endl;
    } else return 1;
}
