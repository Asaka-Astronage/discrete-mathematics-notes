// Exact univariate projections of the cleared parity block determinant.
// Compile with GMP. Input lines: m followed by m increasing same-parity rows.
#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using Z = mpz_class;
using Matrix = std::vector<std::vector<Z>>;

Z exact(const Z& a, const Z& b) {
    Z c;
    if (!mpz_divisible_p(a.get_mpz_t(), b.get_mpz_t()))
        throw std::runtime_error("inexact division");
    mpz_divexact(c.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return c;
}

Z determinant(Matrix m) {
    const int n = m.size();
    Z previous = 1;
    int sign = 1;
    for (int k = 0; k+1 < n; ++k) {
        int i = k;
        while (i < n && m[i][k] == 0) ++i;
        if (i == n) return 0;
        if (i != k) { std::swap(m[k],m[i]); sign = -sign; }
        const Z pivot = m[k][k];
        for (int a = k+1; a < n; ++a)
            for (int b = k+1; b < n; ++b)
                m[a][b] = exact(pivot*m[a][b]-m[a][k]*m[k][b],previous);
        previous = pivot;
    }
    return sign*m.back().back();
}

struct Projection {
    int bits, alpha, gamma, u, v;
    Z shift(const Z& x, long exponent) const {
        return x << (static_cast<unsigned long>(bits)*exponent);
    }
    Z times_d(const Z& x, int e) const {
        if (alpha<0) return shift(u*x,-alpha)-shift(v*x,gamma+e);
        return x-shift(x*u*v,alpha+gamma+e);
    }
    Z divide_d(const Z& x, int e) const {
        if (alpha<0 || u!=1 || v!=1) return exact(x,times_d(1,e));
        if (x==0) return 0;
        const unsigned long step=static_cast<unsigned long>(bits)*(alpha+gamma+e);
        if (!step) throw std::runtime_error("zero denominator");
        // For |x|=(2^step-1)y, multiply by a geometric sum to obtain
        // (2^span-1)y. The upper bits then give y-1 for 0<y<2^span.
        const Z magnitude=abs(x);
        Z accumulated=magnitude;
        unsigned long span=step;
        const size_t size=mpz_sizeinbase(magnitude.get_mpz_t(),2);
        while (span<size) {
            accumulated += accumulated<<span;
            span*=2;
        }
        Z quotient=(accumulated>>span)+1;
        if ((quotient<<step)-quotient!=magnitude)
            throw std::runtime_error("inexact binomial division");
        return x>0 ? -quotient : quotient;
    }
    Matrix scaled_rows(int N, int cols) const {
        Matrix h(N+1,std::vector<Z>(cols));
        h[0][0] = h[1][1] = 1;
        Z qint = 0;
        for (int r = 2; r <= N; ++r) {
            qint += shift(1,r-2);
            for (int k = r%2; k <= r && k < cols; k += 2) {
                Z second = qint*h[r-2][k];
                if (alpha<0)
                    second=shift(second*u,-alpha)+shift(second,r-2);
                else
                    second += shift(second*u,alpha+r-2);
                second += shift(second*v, gamma+r-2);
                if (r%2) second = times_d(second,r-3);
                Z value = second;
                if (k) value += times_d(h[r-1][k-1],2*r-3);
                h[r][k] = (r%2 ? divide_d(value,r-2) : value);
            }
        }
        return h;
    }
};

int main(int argc, char** argv) {
    if (argc != 8) return 2;
    int N=std::stoi(argv[1]), max_rank=std::stoi(argv[2]);
    Projection p{std::stoi(argv[3]),std::stoi(argv[4]),std::stoi(argv[5]),
                 std::stoi(argv[6]),std::stoi(argv[7])};
    if (p.bits%GMP_NUMB_BITS || p.u<1 || p.v<1 || p.gamma<0 ||
        max_rank<1 || N<1) return 2;
    const auto h=p.scaled_rows(N,2*max_rank);
    int m;
    while (std::cin >> m) {
        if (m<1 || m>max_rank) return 2;
        std::vector<int> rows(m);
        for (int i=0;i<m;++i) {
            if (!(std::cin >> rows[i]) || rows[i]<0 || rows[i]>N ||
                (i && (rows[i]<=rows[i-1] || rows[i]%2!=rows[0]%2))) return 2;
        }
        Matrix mat(m,std::vector<Z>(m));
        for (int i=0;i<m;++i)
            for (int j=0;j<m;++j)
                mat[i][j]=h[rows[i]][rows[0]%2+2*j];
        Z num=determinant(std::move(mat));
        for (int i=0;i<m;++i)
            for (int j=0;j<i;++j)
                num=p.divide_d(num,rows[i]+rows[j]-1);
        if (num<=0) { std::cout << "NONPOS " << 0 << std::endl; return 1; }
        // The driver bounds every signed coefficient in absolute value by 2^(bits-1).
        const size_t words=p.bits/GMP_NUMB_BITS;
        const size_t size=mpz_size(num.get_mpz_t());
        const auto* limbs=mpz_limbs_read(num.get_mpz_t());
        for (size_t i=words-1;i<size;i+=words)
            if (limbs[i] >> (GMP_NUMB_BITS-1)) {
                std::cout << "NEG " << i/words << std::endl;
                return 1;
            }
        Z residue = num % ((Z(1)<<p.bits)-1);
        std::cout << "OK " << residue << '\n';
    }
    return 0;
}
