// Independent certificate check: enumerate whole permutations, with no DP.
// h=8, k=3 or 4. Directory order of the patterns is lexicographic.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

constexpr int H = 8;
using Word = std::vector<int>;
struct Enumerator {
    int k, n, boundaries = 1;
    std::vector<Word> patterns;
    std::vector<int> rotation, inverse, window_id, boundary_type, difference;
    std::array<int, 11> word{};

    int encode(int start, int length) const {
        int id = 0;
        for (int i = start; i < start + length; ++i) id = id*n + word[i];
        return id;
    }
    static Word standard(Word v) {
        auto sorted = v;
        std::sort(sorted.begin(), sorted.end());
        for (int& x : v)
            x = int(std::lower_bound(sorted.begin(), sorted.end(), x) - sorted.begin());
        return v;
    }
    void read_words(int used, unsigned available, int boundary, unsigned seen) {
        for (unsigned choices = available; choices; choices &= choices - 1) {
            const int x = __builtin_ctz(choices);
            word[used] = x;
            int s = (used + 1 == k - 1) ? encode(0, k-1) : boundary;
            int p = used + 1 >= k ? window_id[encode(used + 1 - k, k)] : -1;
            if (used + 1 == n) {
                if (seen & (1u << p)) continue;
                int base = s * patterns.size();
                if (!(seen & (1u << rotation[p]))) --difference[base + p];
                if (!(seen & (1u << inverse[p]))) ++difference[base + inverse[p]];
            } else {
                unsigned updated = p < 0 ? seen : seen | (1u << p);
                read_words(used+1, available ^ (1u << x), s, updated);
            }
        }
    }
    explicit Enumerator(int length) : k(length), n(k-1+H) {
        Word v(k);
        std::iota(v.begin(), v.end(), 0);
        do { patterns.push_back(v); } while (std::next_permutation(v.begin(),v.end()));
        rotation.resize(patterns.size());
        inverse.resize(patterns.size());
        for (int id = 0; id < int(patterns.size()); ++id) {
            auto b = patterns[id];
            std::rotate(b.begin(), b.end()-1, b.end());
            int target = std::lower_bound(patterns.begin(),patterns.end(),b) - patterns.begin();
            rotation[id] = target;
            inverse[target] = id;
        }
        for (int i = 0; i < k-1; ++i) boundaries *= n;
        boundary_type.assign(boundaries,-1);
        window_id.assign(boundaries*n,-1);
        difference.assign(boundaries*patterns.size(),0);
        for (int id = 0; id < boundaries*n; ++id) {
            Word w(k);
            int digits = id;
            for (int i = k; i-- > 0; digits /= n) w[i] = digits % n;
            auto p = standard(w);
            auto it = std::lower_bound(patterns.begin(),patterns.end(),p);
            if (it == patterns.end() || *it != p) continue;
            window_id[id] = int(it - patterns.begin());
            w.pop_back();
            int type = 0;
            for (int x : standard(w)) type = type*(k-1) + x;
            boundary_type[id/n] = type;
        }
    }
    void verify() {
        read_words(0,(1u << n)-1,0,0);
        for (int id = 0; id < int(patterns.size()); ++id) {
            int minimum = 40321;
            std::vector<int> maxima(boundaries,-40321);
            for (int s = 0; s < boundaries; ++s) {
                int type = boundary_type[s];
                if (type < 0) continue;
                int d = difference[s*patterns.size()+id];
                minimum = std::min(minimum, d);
                maxima[type] = std::max(maxima[type], d);
            }
            int type_min = 40321;
            for (int v : maxima) if (v != -40321) type_min = std::min(type_min,v);
            std::cout << k << ',';
            for (int v : patterns[id]) std::cout << v+1;
            std::cout << ',' << minimum << ',' << type_min << '\n';
            if (minimum < 0 || type_min <= 0) std::exit(1);
        }
    }
};
int main() {
    std::cout << "k,A,min_boundary,smallest_type_max\n";
    for (int k : {3,4}) Enumerator(k).verify();
}
