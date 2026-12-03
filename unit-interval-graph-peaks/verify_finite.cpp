// Optional independent finite check using the installed GMP library.
// Each row starts from the outer coefficient 1; all tests multiply full integers.
#include <algorithm>
#include <chrono>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = mpz_class;

// t[i] is the displacement-i coefficient of the symmetric free kernel.
void trinomial_row(int length, std::vector<Integer>& t) {
    t[length] = 1;
    t[length + 1] = t[length + 2] = 0;
    for (int j = 0; j < length; ++j) {
        int i = length - j;
        t[i - 1] = (length - j) * t[i] + (2 * length - j + 1) * t[i + 1];
        mpz_divexact_ui(t[i - 1].get_mpz_t(), t[i - 1].get_mpz_t(), j + 1);
    }
}

long long check_family(int length, int s, const std::vector<Integer>& t) {
    // The unrestricted half-line count is the zero image T(0)-T(s).
    Integer half_line = t[0] - t[s];
    Integer previous_bound = 0, left = 0, middle = 0;
    Integer bound, exact, square, product;
    for (int h = 0; h <= length / 2; ++h) {
        int period = 2 * h + 2 + s;
        bound = half_line;
        // Accumulate the positive and negative images explicitly.
        for (int i = period; i <= length + s; i += period) {
            if (i <= length) {
                bound += t[i];
                bound += t[i];
            }
            if (i + s <= length) bound -= t[i + s];
            bound -= t[i - s];
        }
        exact = bound - previous_bound;
        if (exact < 0) throw std::logic_error("negative height count");
        if (h > 0) {
            square = middle * middle;
            product = left * exact;
            if (square < product) {
                std::cerr << "Failure n=" << length + 1 << " s=" << s
                          << " degree=" << h << '\n';
                throw std::logic_error("log-concavity failure");
            }
        }
        swap(previous_bound, bound);
        swap(left, middle);
        swap(middle, exact);
    }
    if (previous_bound != half_line) throw std::logic_error("upper boundary");
    return length / 2;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: verify_finite first_n last_n\n";
        return 2;
    }
    int first = std::stoi(argv[1]), last = std::stoi(argv[2]);
    if (first < 0 || first > last) return 2;
    std::vector<Integer> t(last + 4);
    long long tested = 0;
    auto start = std::chrono::steady_clock::now();
    for (int n = std::max(1, first); n <= last; ++n) {
        trinomial_row(n - 1, t);
        tested += check_family(n - 1, 2, t);
        tested += check_family(n - 1, 1, t);
        if (n % 1000 == 0 || n == last) {
            std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - start;
            std::cout << "n=" << n << " tested=" << tested
                      << " elapsed_s=" << elapsed.count() << std::endl;
        }
    }
    std::cout << "PASS n=" << first << ".." << last << " both families, "
              << tested << " full-integer comparisons\n";
}
