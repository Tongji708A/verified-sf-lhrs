/*
 * sf_lhrs_math.h
 * Exact 256-point negacyclic NTT over R_q = Z_q[X]/(X^256 + 1)
 * with 30-bit Solinas prime q = 2^30 + 2^13 + 1 = 1073750017 (zeta = 10314658),
 * FIPS-202 SHAKE256, and balanced base-16 gadget decomposition (g = 8).
 */
#ifndef SF_LHRS_MATH_H
#define SF_LHRS_MATH_H

#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <stdlib.h>
#include <math.h>

#define LH_N         256
#define LH_Q         1073750017  /* 2^30 + 2^13 + 1; 512 | (q - 1) */
#define LH_ZETA      10314658    /* Primitive 512-th root: 10314658^256 = q - 1 mod q */

/* Original Guo et al. LHRS (arXiv:2507.02281v4) message parameters */
#define LH_K         10          /* Even message dimension k = 2 * k0 (k0 = 5 odd per line 448) */
#define LH_K0        5           /* Max homomorphic ops k0 = k/2 (odd) */

/* Repaired SF-LHRS Module-MP12 split-box parameters (149.8b MLWE, 173.4b MSIS) */
#define SF_KSIS      5           /* 5 R_q rows = 1,280 Z_q equations */
#define SF_MBAR      11          /* 5 + 6 = 11 base R_q columns (1,536 eta=2 MLWE secrets) */
#define SF_GAD_G     8           /* Base-16 gadget length: 8*(16^8-1)/15 = 2,290,649,224 > q */
#define SF_GAD_COLS  (SF_KSIS * SF_GAD_G) /* 40 gadget columns */
#define SF_MCOLS     (SF_MBAR + SF_GAD_COLS) /* 51 total R_q columns per user */
#define SF_ETA       2           /* Short trapdoor bound in [-2, 2] */
#define SF_K0_MAX    7           /* Max homomorphic additions supported with wrap-free margin */
#define SF_MASK_B    4194304     /* 2^22 */
#define SF_SHIFT1    2800        /* Shift bound on top 11 polys: ||R_s * u||_inf <= 2800 */
#define SF_SHIFT2    8           /* Shift bound on bottom 40 polys: ||u||_inf <= 8 */
#define SF_RESP_B1   (SF_MASK_B - SF_SHIFT1) /* 4,191,504 */
#define SF_RESP_B2   (SF_MASK_B - SF_SHIFT2) /* 4,194,296 */

typedef struct {
    int32_t c[LH_N];
} lh_poly_t;

/* -------------------- FIPS-202 Keccak-f[1600] & SHAKE256 -------------------- */
static const uint64_t LH_KECCAK_RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL,
    0x8000000080008000ULL, 0x000000000000808bULL, 0x0000000080000001ULL,
    0x8000000080008081ULL, 0x8000000000008009ULL, 0x000000000000008aULL,
    0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL,
    0x8000000000008003ULL, 0x8000000000008002ULL, 0x8000000000000080ULL,
    0x000000000000800aULL, 0x800000008000000aULL, 0x8000000080008081ULL,
    0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL
};

static const int LH_KECCAK_ROTC[24] = {
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
    27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
};

static const int LH_KECCAK_PILN[24] = {
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
    15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
};

static inline uint64_t lh_rotl64(uint64_t x, int s) {
    return (x << s) | (x >> (64 - s));
}

static inline void lh_keccak_f1600(uint64_t st[25]) {
    for (int r = 0; r < 24; ++r) {
        uint64_t bc[5], t;
        for (int i = 0; i < 5; ++i)
            bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
        for (int i = 0; i < 5; ++i) {
            t = bc[(i + 4) % 5] ^ lh_rotl64(bc[(i + 1) % 5], 1);
            for (int j = 0; j < 25; j += 5) st[j + i] ^= t;
        }
        t = st[1];
        for (int i = 0; i < 24; ++i) {
            int j = LH_KECCAK_PILN[i];
            bc[0] = st[j];
            st[j] = lh_rotl64(t, LH_KECCAK_ROTC[i]);
            t = bc[0];
        }
        for (int j = 0; j < 25; j += 5) {
            for (int i = 0; i < 5; ++i) bc[i] = st[j + i];
            for (int i = 0; i < 5; ++i)
                st[j + i] ^= (~bc[(i + 1) % 5]) & bc[(i + 2) % 5];
        }
        st[0] ^= LH_KECCAK_RC[r];
    }
}

typedef struct {
    uint64_t st[25];
    uint8_t  buf[136];
    size_t   pos;
    int      finalized;
} lh_shake256_t;

static inline void lh_shake256_init(lh_shake256_t *ctx) {
    memset(ctx, 0, sizeof(*ctx));
}

static inline void lh_shake256_absorb(lh_shake256_t *ctx, const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    while (len > 0) {
        size_t take = 136 - ctx->pos;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->pos, p, take);
        ctx->pos += take;
        p += take;
        len -= take;
        if (ctx->pos == 136) {
            for (int i = 0; i < 17; ++i) {
                uint64_t w = 0;
                for (int b = 0; b < 8; ++b) w |= ((uint64_t)ctx->buf[i * 8 + b]) << (8 * b);
                ctx->st[i] ^= w;
            }
            lh_keccak_f1600(ctx->st);
            ctx->pos = 0;
        }
    }
}

static inline void lh_shake256_squeeze(lh_shake256_t *ctx, void *out, size_t outlen) {
    uint8_t *p = (uint8_t *)out;
    if (!ctx->finalized) {
        memset(ctx->buf + ctx->pos, 0, 136 - ctx->pos);
        ctx->buf[ctx->pos] ^= 0x1F;
        ctx->buf[135] ^= 0x80;
        for (int i = 0; i < 17; ++i) {
            uint64_t w = 0;
            for (int b = 0; b < 8; ++b) w |= ((uint64_t)ctx->buf[i * 8 + b]) << (8 * b);
            ctx->st[i] ^= w;
        }
        lh_keccak_f1600(ctx->st);
        for (int i = 0; i < 17; ++i)
            for (int b = 0; b < 8; ++b)
                ctx->buf[i * 8 + b] = (uint8_t)(ctx->st[i] >> (8 * b));
        ctx->pos = 0;
        ctx->finalized = 1;
    }
    while (outlen > 0) {
        if (ctx->pos == 136) {
            lh_keccak_f1600(ctx->st);
            for (int i = 0; i < 17; ++i)
                for (int b = 0; b < 8; ++b)
                    ctx->buf[i * 8 + b] = (uint8_t)(ctx->st[i] >> (8 * b));
            ctx->pos = 0;
        }
        size_t take = 136 - ctx->pos;
        if (take > outlen) take = outlen;
        memcpy(p, ctx->buf + ctx->pos, take);
        ctx->pos += take;
        p += take;
        outlen -= take;
    }
}

static inline uint32_t lh_xof_u32(lh_shake256_t *ctx) {
    uint8_t b[4];
    lh_shake256_squeeze(ctx, b, 4);
    return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
}

/* -------------------- Modular Arithmetic mod q = 1073750017 -------------------- */
static inline int32_t lh_norm(int64_t x) {
    int64_t r = x % (int64_t)LH_Q;
    if (r < 0) r += LH_Q;
    return (int32_t)r;
}

static inline int32_t lh_center(int32_t x) {
    int32_t r = lh_norm(x);
    if (r > (LH_Q - 1) / 2) r -= LH_Q;
    return r;
}

static inline int32_t lh_add(int32_t a, int32_t b) {
    int64_t s = (int64_t)a + (int64_t)b;
    if (s >= LH_Q) s -= LH_Q;
    if (s < 0) s += LH_Q;
    return (int32_t)s;
}

static inline int32_t lh_sub(int32_t a, int32_t b) {
    int64_t d = (int64_t)a - (int64_t)b;
    if (d < 0) d += LH_Q;
    if (d >= LH_Q) d -= LH_Q;
    return (int32_t)d;
}

static inline int32_t lh_mul(int32_t a, int32_t b) {
    return lh_norm((int64_t)a * (int64_t)b);
}

static inline int32_t lh_pow(int32_t base, int32_t exp) {
    int32_t res = 1, cur = lh_norm(base);
    while (exp > 0) {
        if (exp & 1) res = lh_mul(res, cur);
        cur = lh_mul(cur, cur);
        exp >>= 1;
    }
    return res;
}

/* -------------------- 256-Point Negacyclic NTT -------------------- */
static int32_t LH_NTT_ZETAS[LH_N];
static int32_t LH_N_INV_MOD_Q;

static inline uint32_t lh_bitrev8(uint32_t x) {
    uint32_t r = 0;
    for (int i = 0; i < 8; ++i) {
        r = (r << 1) | (x & 1u);
        x >>= 1;
    }
    return r;
}

static inline int lh_ntt_init(void) {
    if (lh_pow(LH_ZETA, LH_N) != LH_Q - 1) return -1;
    for (uint32_t i = 0; i < LH_N; ++i)
        LH_NTT_ZETAS[i] = lh_pow(LH_ZETA, (int32_t)lh_bitrev8(i));
    LH_N_INV_MOD_Q = lh_pow(LH_N, LH_Q - 2);
    return 0;
}

static inline void lh_poly_ntt(lh_poly_t *p) {
    int k = 0;
    for (int len = LH_N >> 1; len >= 1; len >>= 1) {
        for (int start = 0; start < LH_N; start += (len << 1)) {
            int32_t zeta = LH_NTT_ZETAS[++k];
            for (int j = start; j < start + len; ++j) {
                int32_t t = lh_mul(zeta, p->c[j + len]);
                p->c[j + len] = lh_sub(p->c[j], t);
                p->c[j] = lh_add(p->c[j], t);
            }
        }
    }
}

static inline void lh_poly_invntt(lh_poly_t *p) {
    int k = LH_N;
    for (int len = 1; len < LH_N; len <<= 1) {
        for (int start = 0; start < LH_N; start += (len << 1)) {
            int32_t zeta = lh_sub(0, LH_NTT_ZETAS[--k]);
            for (int j = start; j < start + len; ++j) {
                int32_t t = p->c[j];
                p->c[j] = lh_add(t, p->c[j + len]);
                p->c[j + len] = lh_mul(zeta, lh_sub(t, p->c[j + len]));
            }
        }
    }
    for (int i = 0; i < LH_N; ++i) p->c[i] = lh_mul(p->c[i], LH_N_INV_MOD_Q);
}

static inline void lh_poly_add(lh_poly_t *out, const lh_poly_t *a, const lh_poly_t *b) {
    for (int i = 0; i < LH_N; ++i) out->c[i] = lh_add(a->c[i], b->c[i]);
}

static inline void lh_poly_sub(lh_poly_t *out, const lh_poly_t *a, const lh_poly_t *b) {
    for (int i = 0; i < LH_N; ++i) out->c[i] = lh_sub(a->c[i], b->c[i]);
}

static inline int32_t lh_poly_inf_norm(const lh_poly_t *a) {
    int32_t m = 0;
    for (int i = 0; i < LH_N; ++i) {
        int32_t v = lh_center(a->c[i]);
        if (v < 0) v = -v;
        if (v > m) m = v;
    }
    return m;
}

static inline void lh_sample_uniform(lh_poly_t *out, const char *dom, const uint8_t *seed, size_t slen, uint32_t idx) {
    lh_shake256_t ctx;
    lh_shake256_init(&ctx);
    lh_shake256_absorb(&ctx, dom, strlen(dom));
    lh_shake256_absorb(&ctx, seed, slen);
    lh_shake256_absorb(&ctx, &idx, sizeof(idx));
    uint32_t lim = UINT32_MAX - (UINT32_MAX % (uint32_t)LH_Q);
    for (int i = 0; i < LH_N; ++i) {
        uint32_t v;
        do { v = lh_xof_u32(&ctx); } while (v >= lim);
        out->c[i] = (int32_t)(v % (uint32_t)LH_Q);
    }
}

static inline void lh_sample_bounded(lh_poly_t *out, const char *dom, const uint8_t *seed, size_t slen, uint32_t idx, int32_t bound) {
    lh_shake256_t ctx;
    lh_shake256_init(&ctx);
    lh_shake256_absorb(&ctx, dom, strlen(dom));
    lh_shake256_absorb(&ctx, seed, slen);
    lh_shake256_absorb(&ctx, &idx, sizeof(idx));
    uint32_t range = (uint32_t)(2 * bound + 1);
    uint32_t lim = UINT32_MAX - (UINT32_MAX % range);
    for (int i = 0; i < LH_N; ++i) {
        uint32_t v;
        do { v = lh_xof_u32(&ctx); } while (v >= lim);
        out->c[i] = lh_norm((int32_t)(v % range) - bound);
    }
}

/* Balanced base-16 decomposition of centered x in [-(q-1)/2, (q-1)/2] into 8 digits in [-8, 8]:
 * sum_{d=0}^7 digits[d] * 16^d == lh_center(x) exactly over Z (hence mod q)!
 */
static inline void lh_base16_decomp_scalar(int32_t digits[SF_GAD_G], int32_t x_mod_q) {
    int64_t val = (int64_t)lh_center(x_mod_q);
    for (int d = 0; d < SF_GAD_G; ++d) {
        int64_t rem = val % 16;
        if (rem < 0) rem += 16;
        if (rem > 8) rem -= 16;
        digits[d] = (int32_t)rem;
        val = (val - rem) / 16;
    }
}

static inline void lh_base16_decomp_vec(lh_poly_t u_out[SF_GAD_COLS], const lh_poly_t w[SF_KSIS]) {
    for (int r = 0; r < SF_KSIS; ++r) {
        for (int i = 0; i < LH_N; ++i) {
            int32_t dg[SF_GAD_G];
            lh_base16_decomp_scalar(dg, w[r].c[i]);
            for (int d = 0; d < SF_GAD_G; ++d)
                u_out[r * SF_GAD_G + d].c[i] = lh_norm(dg[d]);
        }
    }
}

#endif /* SF_LHRS_MATH_H */
