#include "graphs.hpp"
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <string>

int main(int argc, char** argv) {
    if(argc!=2 && argc!=3) return 1;
    int last=std::stoi(argv[1]); if(last<1 || last>10) return 1;
    const int known[]={0,1,1,2,6,21,112,853,11117,261080,11716571};
    std::vector<Code> parents{0};
    int start=1;
    if(argc==3) {
        start=std::stoi(argv[2]);
        if(start<2 || start>last) return 1;
        std::ifstream in("connected"+std::to_string(start-1)+".txt");
        parents.clear(); Code p;
        while(in>>p) parents.push_back(p);
        if(int(parents.size())!=known[start-1]) throw std::runtime_error("parents");
    }
    for(int n=start;n<=last;n++) {
        if(n>1) {
            std::unordered_set<Code> classes;
            for(Code parent:parents) {
                for(Mask neighbors=1;neighbors<(1u<<(n-1));neighbors++) {
                    Code g=parent | (Code(neighbors)<<((n-1)*(n-2)/2));
                    Graph graph(n,g);
                    // A canonical construction can remove a minimum-degree
                    // vertex among those with connected deletion.
                    bool skip=false;
                    for(int v=0;v<n-1;v++) if(size_of(graph.adj[v])<size_of(neighbors)) {
                        Mask rest=graph.all()^(1u<<v);
                        if(graph.component(rest)==rest) {skip=true;break;}
                    }
                    if(!skip) classes.insert(graph.canonical());
                }
            }
            parents.assign(classes.begin(),classes.end());
            std::sort(parents.begin(),parents.end());
        }
        if(int(parents.size())!=known[n]) throw std::runtime_error("class count");
        std::ofstream out("connected"+std::to_string(n)+".txt");
        for(Code g:parents) out<<g<<'\n';
        if(!out) throw std::runtime_error("write");
        std::cout<<n<<" "<<parents.size()<<std::endl;
    }
}
