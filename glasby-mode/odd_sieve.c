/* Output all odd primes p < s <= S for which
   s^(p-1) == (s-1)^(p-1) modulo p^2. Requires unsigned __int128. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t powmod(uint64_t b, uint64_t e, uint64_t n) {
    uint64_t x = 1;
    while (e) {
        if (e & 1) x = (uint64_t)(((__uint128_t)x * b) % n);
        b = (uint64_t)(((__uint128_t)b * b) % n);
        e >>= 1;
    }
    return x;
}

static uint32_t generator(uint32_t p, const uint32_t *factor) {
    for (uint32_t g = 2; g < p; ++g) {
        uint32_t t = p - 1;
        while (t > 1) {
            uint32_t q = factor[t];
            if (powmod(g, (p - 1) / q, p) == 1) break;
            while (t % q == 0) t /= q;
        }
        if (t == 1) return g;
    }
    return 0;
}

int main(int argc, char **argv) {
    char *end = NULL;
    long bound = argc == 2 ? strtol(argv[1], &end, 10) : 0;
    if (!end || *end || bound < 2 || bound > 2500001) return 2;
    uint32_t limit = (uint32_t)bound;
    uint32_t *factor = calloc(limit + 1, sizeof(*factor));
    uint32_t *lift = malloc((limit + 1) * sizeof(*lift));
    if (!factor || !lift) return 3;
    for (uint32_t p = 2; p <= limit; ++p) {
        if (factor[p]) continue;
        for (uint32_t i = p; i <= limit; i += p)
            if (!factor[i]) factor[i] = p;
    }
    for (uint32_t p = 3; p < limit; p += 2) {
        if (factor[p] != p) continue;
        uint64_t pp = (uint64_t)p * p;
        uint32_t g = generator(p, factor);
        if (!g) return 4;
        /* g^p generates the (p-1)-st roots of unity modulo p^2.
           Record the lift r + p*h of each residue r=1,...,p-1. */
        uint64_t G = powmod(g, p, pp);
        if (G % p != g) return 5;
        uint32_t T = (uint32_t)(G / p);
        uint32_t r = 1, h = 0;
        for (uint32_t j = 0; j < p - 1; ++j) {
            lift[r] = h;
            uint64_t product = (uint64_t)r * g;
            uint32_t carry = (uint32_t)(product / p);
            h = (uint32_t)(((uint64_t)h * g + (uint64_t)r * T + carry) % p);
            r = (uint32_t)(product - (uint64_t)carry * p);
        }
        if (r != 1 || h != 0) return 6;
        for (r = 2; r < p; ++r) {
            /* Solve h = r*lift[r-1] - (r-1)*lift[r] (mod p). */
            uint64_t first = (uint64_t)r * lift[r-1] + pp;
            uint32_t digit = (uint32_t)((first - (uint64_t)(r-1) * lift[r]) % p);
            uint64_t s = r + (uint64_t)digit * p;
            if (s <= p) s += pp;
            for (; s <= limit; s += pp)
                if (printf("%" PRIu32 " %" PRIu64 "\n", p, s) < 0) return 7;
        }
    }
    free(lift);
    free(factor);
    return fflush(stdout) == 0 ? 0 : 8;
}
