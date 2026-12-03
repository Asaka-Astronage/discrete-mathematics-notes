/* Evaluate a batch of forest linear forms. All coefficient sums are <= 3^n.
   Python restricts n <= 40. Squares are compared with 128-bit integers. */
#include <stdint.h>
#include <stddef.h>

int context_batch(const uint64_t *entries, const uint32_t *offsets, size_t states,
                  const uint64_t *forms, size_t count, unsigned heights,
                  unsigned degrees, size_t *bad_form, size_t *bad_state) {
    for (size_t f = 0; f < count; ++f) {
        const uint64_t *linear = forms + f * heights * degrees;
        unsigned first[41], stop[41];
        for (unsigned h = 0; h < heights; ++h) {
            const uint64_t *row = linear + h * degrees;
            first[h] = 0;
            stop[h] = degrees;
            while (first[h] < stop[h] && !row[first[h]]) ++first[h];
            while (first[h] < stop[h] && !row[stop[h]-1]) --stop[h];
        }
        for (size_t i = 0; i < states; ++i) {
            uint64_t gamma[21] = {0};
            for (uint32_t t = offsets[i]; t < offsets[i+1]; ++t) {
                uint64_t item = entries[t];
                unsigned h = (unsigned)(item >> 56);
                unsigned k = (unsigned)((item >> 48) & 255);
                uint64_t coeff = item & UINT64_C(0x0000ffffffffffff);
                const uint64_t *row = linear + h * degrees;
                for (unsigned j = first[h]; j < stop[h] && j+k < degrees; ++j)
                    gamma[j+k] += coeff * row[j];
            }
            for (unsigned j=1; j+1<degrees; ++j) {
                if ((__uint128_t)gamma[j]*gamma[j] <
                    (__uint128_t)gamma[j-1]*gamma[j+1]) {
                    *bad_form=f;
                    *bad_state=i;
                    return 1;
                }
            }
        }
    }
    return 0;
}
