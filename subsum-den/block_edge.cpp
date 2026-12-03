// Test the first K determinants of the four-layer block, uniformly in n.
#include "leading_bounds.hpp"
#include <iostream>
#include <stdexcept>
#include <vector>

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const int K = std::stoi(argv[1]), start = std::stoi(argv[2]), cap = K+1;
    if (K < 1 || K > 200000 || start < 8 || start > 8*cap) return 2;
    std::vector<mpz_class> c(cap+1);
    c[0] = 1;
    std::uint64_t checked = 0, exact = 0;
    int degree = 0;
    for (int n = 1; n <= 8*cap; ++n) {
        int smallest = cap+2;
        int i = n;
        for (int row = 0; row < 4; ++row) {
            if (i <= cap) {
                smallest = i;
                degree = std::min(cap, degree+i);
                for (int j = degree; j >= i; --j) c[j] += c[j-i];
            }
            if (i % 2) break;
            i /= 2;
        }
        if (n < start) continue;
        if (degree < cap) throw std::runtime_error("start degree below truncation");
        int first = n == start ? 1 : std::max(1, smallest-1);
        if (first <= K) {
            Head left = head(c[first-1]), mid = head(c[first]);
            for (int j=first; j <= K; ++j) {
                Head right = head(c[j+1]);
                if (!certified_strict(left,mid,right)) {
                    ++exact;
                    if (c[j]*c[j] <= c[j-1]*c[j+1]) {
                        std::cerr << "non-strict n=" << n << " j=" << j << std::endl;
                        return 1;
                    }
                }
                ++checked;
                left = mid;
                mid = right;
            }
        }
        if (n % 16384 == 0 || n == 8*cap)
            std::cout << "from=" << start << " through=" << n << " K=" << K
                      << " changed_tests=" << checked << " exact_products=" << exact << std::endl;
    }
}
