// Incremental integer coefficient scan. Build with the system GMP library.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

#include "leading_bounds.hpp"

int main(int argc, char **argv) {
    if (argc != 2 && (argc != 3 || std::string(argv[2]) != "block")) return 2;
    int end = std::stoi(argv[1]);
    if (end < 1 || end > 2300) return 2;
    std::vector<mpz_class> c(1, 1);
    std::size_t degree = 0;
    std::uint64_t checked = 0, equal = 0, negative = 0, fallback = 0;
    for (int n = 1; n <= end; ++n) {
        for (int i = n, layer = 0; ; i /= 2, ++layer) {
            auto old_degree = degree;
            degree += i;
            c.resize(degree/2 + 1);
            // Old coefficients beyond the midpoint are read by reflection.
            // Fill these from the unmodified lower half, then update downwards.
            for (std::size_t k = old_degree/2 + 1; k < c.size(); ++k)
                if (k <= old_degree) c[k] = c[old_degree-k];
            for (std::size_t k = c.size(); k-- > static_cast<std::size_t>(i); )
                c[k] += c[k-i];
            if (i % 2 || (argc == 3 && layer == 3)) break;
        }
        Head left = head(c[0]), mid = left;
        if (degree >= 2) mid = head(c[1]);
        bool bad = false;
        for (std::size_t j = 1; j <= degree/2; ++j) {
            auto k = std::min(j+1,degree-j-1);
            Head right = head(c[k]);
            if (n <= 64 || !certified_strict(left, mid, right)) {
                ++fallback;
                mpz_class square = c[j]*c[j], neighbors = c[j-1]*c[k];
                if (square < neighbors) {
                    ++negative;
                    bad = true;
                    std::cout << "negative n=" << n << " j=" << j
                              << " delta=" << square-neighbors << std::endl;
                    if (n != 3 && n != 5 && n != 6 && n != 7) return 1;
                } else if (square == neighbors) {
                    ++equal;
                    std::cout << "equal n=" << n << " j=" << j << std::endl;
                }
            }
            left = mid;
            mid = right;
            ++checked;
        }
        if (bad != (n == 3 || n == 5 || n == 6 || n == 7)) return 3;
        if (n % 128 == 0 || n == end)
            std::cout << "through=" << n << " D=" << degree << " half_tests=" << checked
                      << " negative=" << negative << " equality=" << equal
                      << " exact_products=" << fallback << std::endl;
    }
}
