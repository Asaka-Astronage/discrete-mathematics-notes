/* Exact sparse monomial multiplication for the bounded-excess certificate.
   Python checks positive and negative total masses separately before entry. */
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

typedef __int128 Wide;
typedef struct {
    size_t used, capacity;
    uint64_t *keys;  /* encoded monomial + 1, zero means empty */
    Wide *coefficients;
} Table;

static size_t slot(const Table *table, uint64_t key) {
    uint64_t hash = key;
    hash = (hash ^ (hash >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    hash = (hash ^ (hash >> 27)) * UINT64_C(0x94d049bb133111eb);
    hash ^= hash >> 31;
    size_t i = (size_t)hash & (table->capacity-1);
    while (table->keys[i] && table->keys[i] != key)
        i = (i+1) & (table->capacity-1);
    return i;
}

static int grow(Table *table) {
    size_t cap = table->capacity ? 2*table->capacity : 256;
    if (cap > ((size_t)1 << 23)) return 0;
    Table fresh = {table->used, cap, calloc(cap,sizeof(uint64_t)), calloc(cap,sizeof(Wide))};
    if (!fresh.keys || !fresh.coefficients) {
        free(fresh.keys); free(fresh.coefficients); return 0;
    }
    for (size_t i=0; i<table->capacity; ++i) {
        if (!table->keys[i]) continue;
        size_t j = slot(&fresh,table->keys[i]);
        fresh.keys[j] = table->keys[i];
        fresh.coefficients[j] = table->coefficients[i];
    }
    free(table->keys); free(table->coefficients);
    *table = fresh;
    return 1;
}

static int add(Table *table, uint64_t monomial, Wide value) {
    if (3*table->used >= 2*table->capacity && !grow(table)) return 0;
    uint64_t key = monomial+1;
    size_t i=slot(table,key);
    if (!table->keys[i]) { table->keys[i]=key; ++table->used; }
    table->coefficients[i]+=value;
    return 1;
}

int symbolic_difference(const uint64_t *a, size_t na,
                        const uint64_t *b, size_t nb,
                        const uint64_t *c, size_t nc,
                        size_t *terms, size_t *positive, uint64_t *failure) {
    Table table={0,0,NULL,NULL};
    int status=-1;
    for (size_t i=0; i<nb; ++i) {
        uint64_t x=b[2*i], s=b[2*i+1];
        if (!add(&table,2*x,(Wide)s*s)) goto done;
        for (size_t j=0; j<i; ++j)
            if (!add(&table,x+b[2*j],(Wide)2*s*b[2*j+1])) goto done;
    }
    for (size_t i=0; i<na; ++i)
        for (size_t j=0; j<nc; ++j)
            if (!add(&table,a[2*i]+c[2*j],-(Wide)a[2*i+1]*c[2*j+1])) goto done;
    *terms=table.used;
    *positive=0;
    status=0;
    for (size_t i=0; i<table.capacity; ++i) {
        if (table.coefficients[i]<0) {
            *failure=table.keys[i]-1; status=1; break;
        }
        if (table.coefficients[i]>0) ++*positive;
    }
done:
    free(table.keys); free(table.coefficients);
    return status;
}
