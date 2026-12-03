// Search normalized seeds. Each pair of seed points must occupy its own
// group of six directed differences across the three scaled copies.
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using Mask = std::uint64_t;
constexpr int prime = 211;
Mask edge[prime][prime];
std::array<int,7> seed{0,1};
std::array<std::uint64_t,8> nodes{};
std::uint64_t trials = 0;
bool extend(int depth, Mask left, const std::vector<int>& candidates, size_t begin) {
    ++nodes[depth];
    if (depth == 7) return left == 0;
    for (size_t i = begin; i + (7-depth) <= candidates.size(); ++i) {
        int x = candidates[i];
        Mask remaining = left;
        ++trials;
        int j = 0;
        for (; j < depth; ++j) {
            Mask bit = edge[x][seed[j]];
            if (!(remaining & bit)) break;
            remaining ^= bit;
        }
        if (j != depth) continue;
        seed[depth] = x;
        if (extend(depth+1, remaining, candidates, i+1)) return true;
    }
    return false;
}
int main() {
    std::ifstream in("mixed-input.txt");
    std::array<unsigned,prime> col;
    for (auto& c : col) if (!(in >> c) || c > 35) return 2;
    for (int x=0; x<prime; ++x)
        for (int y=0; y<prime; ++y)
            edge[x][y] = Mask{1} << col[(x-y+prime)%prime];
    auto start = std::chrono::steady_clock::now();
    int targets = 0;
    Mask left;
    std::array<int,14> fixed;
    bool found = false;
    while (in >> left) {
        for (auto& v : fixed) if (!(in >> v)) return 2;
        ++targets;
        Mask remaining = left ^ edge[1][0];
        std::vector<int> candidates;
        for (int x=2; x<prime; ++x) {
            Mask a=edge[x][0], b=edge[x][1];
            if ((a & remaining) && (b & remaining) && a!=b)
                candidates.push_back(x);
        }
        if (extend(2, remaining, candidates, 0)) {
            std::ofstream out("blocks.txt");
            for(int j=0; j<14; ++j) out << fixed[j] << (j%7==6 ? '\n' : ' ');
            for(int t : {1,14,196}) {
                for(int x : seed) out << t*x%prime << ' ';
                out << '\n';
            }
            found = true;
            break;
        }
    }
    auto seconds = std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout << "targets " << targets << " found " << found << " trials " << trials
              << " seconds " << seconds << " trials/s " << trials/seconds << "\nnodes";
    for (auto n : nodes) std::cout << ' ' << n;
    std::cout << '\n';
}
