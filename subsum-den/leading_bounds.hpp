#pragma once
#include <algorithm>
#include <cstdint>
#include <gmpxx.h>

using Word = std::uint64_t;
using Wide = unsigned __int128;

// h*2^e <= coefficient < (h+1)*2^e. Preserve 60 leading bits.
struct Head { Word h; int e; };

Head head(const mpz_class &x) {
    static_assert(GMP_NUMB_BITS == 64, "this fast path requires 64-bit GMP limbs");
    mpz_srcptr p = x.get_mpz_t();
    int size = static_cast<int>(mpz_size(p));
    if (size == 0) return {0, 0};
    Word top = mpz_getlimbn(p, size - 1);
    int bits = 64 - __builtin_clzll(top);
    if (size == 1 && bits <= 60) return {top, 0};
    int e = 64*(size - 1) + bits - 60;
    if (bits >= 60) return {top >> (bits - 60), e};
    Word next = mpz_getlimbn(p, size - 2);
    return {(top << (60 - bits)) | (next >> (4 + bits)), e};
}

Word at_scale(Head a, int e) {
    int shift = e - a.e;
    return shift >= 64 ? 0 : a.h >> shift;
}

// Return 1 only when the lower bound on c[j]^2 exceeds the upper
// bound on c[j-1]*c[j+1]. All inconclusive tests use exact GMP products.
bool certified_strict(Head left, Head mid, Head right) {
    int e = std::max({left.e, mid.e, right.e});
    Word l = at_scale(left,e), m = at_scale(mid,e), r = at_scale(right,e);
    return Wide(m)*m > Wide(l+1)*(r+1);
}
