// Backwards exact DP for a fixed rotation pair. No external libraries.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = __int128_t;
using Pattern = std::vector<int>;
constexpr int max_k = 10;
constexpr int max_h = 33; // Every partial sum is bounded in absolute value by h!.
using Gaps = std::array<int, max_k>;
size_t choose[max_k + max_h + 1][max_k + 1];

std::string decimal(Integer x) {
    if (x < 0) return "-" + decimal(-x);
    std::string result;
    do {
        result.push_back('0' + int(x % 10));
        x /= 10;
    } while (x);
    std::reverse(result.begin(), result.end());
    return result;
}
Pattern standardize(const Pattern& p) {
    Pattern result;
    for (int x : p)
        result.push_back(std::count_if(p.begin(), p.end(), [&](int y){return y < x;}));
    return result;
}
struct Transition {
    int state;   // -1 for A, -2 for B
    Pattern sources; // increasing value order. -1 denotes the new observation.
};
struct State {
    Pattern order;
    std::vector<Transition> next;
};
std::vector<State> automaton(const Pattern& a, const Pattern& b) {
    std::vector<State> states{{{}, {}}};
    for (int l = 1; l < int(a.size()); ++l)
        for (const Pattern* p : {&a, &b}) {
            auto order = standardize(Pattern(p->begin(), p->begin() + l));
            if (std::none_of(states.begin(), states.end(),
                             [&](const State& s){return s.order == order;}))
                states.push_back({order, {}});
        }
    for (auto& state : states) {
        int l = state.order.size();
        for (int q = 0; q <= l; ++q) {
            Pattern sequence = state.order;
            for (int& x : sequence) x += (x >= q);
            sequence.push_back(q);
            if (sequence == a || sequence == b) {
                state.next.push_back({sequence == a ? -1 : -2, {}});
                continue;
            }
            for (int id = states.size() - 1; id >= 0; --id) {
                int t = states[id].order.size();
                if (t > l + 1) continue;
                Pattern tail(sequence.end() - t, sequence.end());
                if (standardize(tail) != states[id].order) continue;
                std::sort(tail.begin(), tail.end());
                for (int& x : tail) x = x == q ? -1 : x - (x > q);
                state.next.push_back({id, tail});
                break;
            }
        }
    }
    return states;
}
template<class Func>
void each_gaps(Gaps& gaps, int length, int maximum, const Func& f) {
    if (!length) { f(); return; }
    for (int x = 0; x <= maximum; ++x) {
        gaps[length - 1] = x;
        each_gaps(gaps, length - 1, x, f);
    }
}
void run(const Pattern& a, int horizon, bool boundary) {
    Pattern b(a);
    std::rotate(b.begin(), b.end() - 1, b.end());
    const auto states = automaton(a,b);
    std::vector<std::vector<Integer>> old(states.size());
    for (int h = 1; h <= horizon; ++h) {
        std::vector<std::vector<Integer>> layer(states.size());
        bool certificate = true;
        for (size_t id = 0; id < states.size(); ++id) {
            const State& state = states[id];
            int l = state.order.size();
            auto& values = layer[id];
            values.reserve(choose[h+l][l]);
            Gaps g{};
            each_gaps(g, l, h, [&] {
                Integer total = 0;
                int q = 0;
                for (int r = 0; r < h; ++r) {
                    while (q < l && g[q] <= r) ++q;
                    const auto& tr = state.next[q];
                    if (tr.state < 0) {
                        if (h == 1) total += tr.state == -2 ? 1 : -1;
                    } else if (h > 1) {
                        size_t index = 0;
                        for (size_t i = 0; i < tr.sources.size(); ++i) {
                            int s = tr.sources[i];
                            int gap = s < 0 ? r : g[s] - (g[s] > r);
                            index += choose[gap + i][i+1];
                        }
                        total += old[tr.state][index];
                    }
                }
                values.push_back(total);
            });
            assert(values.size() == choose[h+l][l]);
            auto range = std::minmax_element(values.begin(), values.end());
            if (*range.first < 0 || *range.second <= 0) certificate = false;
        }
        if (h >= int(a.size())) {
            std::cout << a.size() << ',';
            for (int v : a) std::cout << char('0' + v + 1);
            std::cout << ',' << h << ',' << decimal(layer[0][0]) << ','
                      << (certificate ? 1 : 0) << '\n';
        }
        if (boundary && certificate) return;
        old = std::move(layer);
    }
}
int main(int argc, char** argv) {
    if (argc < 3 || argc > 5) {
        std::cerr << "usage: suffix_search K H [all|pattern] [certificate]\n";
        return 2;
    }
    int k = std::stoi(argv[1]), horizon = std::stoi(argv[2]);
    if (k < 3 || k > 9 || horizon < k || horizon > max_h) return 2;
    for (int n = 0; n <= max_k + max_h; ++n) {
        choose[n][0] = 1;
        for (int j = 1; j <= std::min(n,max_k); ++j)
            choose[n][j] = choose[n-1][j-1] + choose[n-1][j];
    }
    Pattern p(k);
    std::iota(p.begin(), p.end(), 0);
    std::cout << "k,A,n,b_minus_a,boundary_certificate\n";
    bool boundary = argc == 5 && std::string(argv[4]) == "certificate";
    if (argc >= 4 && std::string(argv[3]) != "all") {
        std::string s = argv[3];
        if (int(s.size()) != k) return 2;
        for (int i = 0; i < k; ++i) p[i] = s[i] - '1';
        auto sorted = p; std::sort(sorted.begin(), sorted.end());
        for (int i = 0; i < k; ++i) if (sorted[i] != i) return 2;
        run(p,horizon,boundary);
    } else {
        do {
            Pattern complement = p;
            for (int& v : complement) v = k - 1 - v;
            if (p < complement) run(p,horizon,boundary);
        } while (std::next_permutation(p.begin(), p.end()));
    }
}
