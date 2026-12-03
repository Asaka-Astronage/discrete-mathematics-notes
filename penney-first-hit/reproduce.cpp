// Exhaust all injective words over [11]. Each pattern of length n occurs
// C(11,n) times as such a word, once for each choice of its values.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

constexpr int N = 11;
constexpr int K = 10;
int fact[N + 1], word[N], suffix[N + 1][K + 1];
std::vector<int> right_rot[K + 1], left_rot[K + 1];
std::vector<unsigned char> seen[K + 1];
std::vector<int> difference[N + 1][K + 1];

int code(const std::vector<int>& p) {
    int result = 0;
    for (int j = 0; j < int(p.size()); ++j)
        result = (j + 1) * result + std::count_if(p.begin(), p.begin() + j,
            [&](int v) { return v < p[j]; });
    return result;
}

void enumerate(int n, unsigned unused) {
    for (unsigned choices = unused; choices; choices &= choices - 1) {
        int x = __builtin_ctz(choices);
        word[n] = x;
        int rank = 0, limit = std::min(K, n + 1);
        for (int k = 2; k <= limit; ++k) {
            rank += word[n + 1 - k] < x;
            int p = suffix[n + 1][k] = k * suffix[n][k - 1] + rank;
            if (k < 3) continue;
            if (n + 1 > k && !seen[k][p]) {
                if (!seen[k][right_rot[k][p]]) --difference[n + 1][k][p];
                int a = left_rot[k][p];
                if (!seen[k][a]) ++difference[n + 1][k][a];
            }
            ++seen[k][p];
        }
        if (n + 1 < N) enumerate(n + 1, unused ^ (1u << x));
        for (int k = 3; k <= limit; ++k) --seen[k][suffix[n + 1][k]];
    }
}

int main() {
    fact[0] = 1;
    for (int n = 1; n <= N; ++n) fact[n] = n * fact[n - 1];
    for (int k = 3; k <= K; ++k) {
        right_rot[k].resize(fact[k]);
        left_rot[k].resize(fact[k]);
        seen[k].resize(fact[k]);
        for (int n = k + 1; n <= N; ++n) difference[n][k].resize(fact[k]);
        std::vector<int> p(k);
        std::iota(p.begin(), p.end(), 0);
        do {
            auto b = p;
            std::rotate(b.begin(), b.end() - 1, b.end());
            int a_id = code(p), b_id = code(b);
            right_rot[k][a_id] = b_id;
            left_rot[k][b_id] = a_id;
        } while (std::next_permutation(p.begin(), p.end()));
    }
    enumerate(0, (1u << N) - 1);
    int expected[12][8] = {
       {}, {}, {}, {}, {1}, {2,1}, {5,6,1}, {22,32,7,1},
       {102,252,56,8,1}, {587,2096,469,72,9,1},
       {4120,19756,4685,720,90,10,1}, {30624,201326,50883,7794,990,110,11,1}
    };
    std::cout << "n,k,min_difference\n";
    for (int n = 4; n <= N; ++n)
        for (int k = 3; k < n; ++k) {
            int multiplicity = fact[N] / fact[n] / fact[N - n];
            const auto& delta = difference[n][k];
            for (int x : delta) assert(x % multiplicity == 0);
            int minimum = *std::min_element(delta.begin(), delta.end()) / multiplicity;
            std::cout << n << ',' << k << ',' << minimum << '\n';
            if (minimum != expected[n][k - 3]) return 1;
        }
}
