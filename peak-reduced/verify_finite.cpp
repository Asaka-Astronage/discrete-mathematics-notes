// Independent finite check by extracting the numerator and each image directly.
// Rows are generated separately by exact division. Products use GMP integer arithmetic.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int first = std::stoi(argv[1]), last = std::stoi(argv[2]);
    if (first < 0 || last < first || last > 24000) return 2;
    std::vector<Z> edge(last+1), a(last+1);
    unsigned long long tests[3] = {};
    for (int n = std::max(1,first); n <= last; ++n) {
        int L = n-1;
        edge[0] = 1;
        for (int r = 1; r <= L; ++r) {
            edge[r] = edge[r-1]*(L-r+1);
            if (r > 1) mpz_addmul_ui(edge[r].get_mpz_t(),edge[r-2].get_mpz_t(),2*L-r+2);
            mpz_divexact_ui(edge[r].get_mpz_t(),edge[r].get_mpz_t(),r);
        }
        for (int d : {1,2}) {
            for (int r = 0; r <= L; ++r) {
                a[r] = edge[r];
                if (r >= d) mpz_submul_ui(a[r].get_mpz_t(),edge[r-d].get_mpz_t(),2);
                if (r >= 2*d) a[r] += edge[r-2*d];
            }
            Z left = 0, middle = 0, right, total = 0;
            Z square, product;
            for (int h = 0; h <= L/2; ++h) {
                right = 0;
                int period = 2*h+d;
                for (int k = 1, r = L-2*h; r >= 0; ++k, r -= period) {
                    right += a[r];
                    if (r >= 2*k) right -= a[r-2*k];
                }
                if (right < 0) throw std::runtime_error("negative coefficient");
                total += right;
                if (h > 0) {
                    ++tests[d];
                    mpz_mul(square.get_mpz_t(),middle.get_mpz_t(),middle.get_mpz_t());
                    mpz_mul(product.get_mpz_t(),left.get_mpz_t(),right.get_mpz_t());
                    if (square < product) {
                        std::cerr << n << ' ' << d << ' ' << h << '\n'
                                  << left << '\n' << middle << '\n' << right << '\n';
                        return 1;
                    }
                }
                left.swap(middle);
                middle.swap(right);
            }
            Z all = edge[L];
            if (L >= d) all -= edge[L-d];
            if (total != all) throw std::runtime_error("wrong total");
        }
    }
    std::cout << "{\"first\":" << first << ",\"last\":" << last
              << ",\"Motzkin_checks\":" << tests[2] << ",\"Riordan_checks\":" << tests[1]
              << ",\"failures\":0}\n";
}
