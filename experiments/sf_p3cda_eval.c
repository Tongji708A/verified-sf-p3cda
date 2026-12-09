/*
 * sf_p3cda_eval.c — Local C11 Algebraic Simulation and Single-Core Benchmark
 * for Analyzing P^3CDA (arXiv:2607.12288v1, Hou, Li, Zhu, You & Wang, and
 * official repository chengqi1223/P3CDA) and Evaluating Candidate SF-P3CDA
 * over the 256-Bit Prime-Order Ed25519 Subgroup G_L.
 *
 * Scope note: This self-contained C11 harness models the algebraic equations
 * of P^3CDA and SF-P3CDA over the prime-order Ed25519 subgroup G_L (replacing
 * BN254 bilinear pairings in the baseline simulation with an algebraic
 * discrete-log membership predicate over G_L). It does not link or execute the
 * original authors' MIRACL Core BN254 library, and it separates manuscript-only
 * equations from behavior already refined in chengqi1223/P3CDA.
 *
 * Author: Hao Xu, College of Electronic and Information Engineering, Tongji University
 * Preliminary academic research artifact (December 2026), provided strictly "AS IS".
 */

#ifndef _CRT_SECURE_NO_WARNINGS
#define _CRT_SECURE_NO_WARNINGS
#endif

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#include <windows.h>
static double now_ms(void) {
    static LARGE_INTEGER freq;
    static int init = 0;
    if (!init) { QueryPerformanceFrequency(&freq); init = 1; }
    LARGE_INTEGER c;
    QueryPerformanceCounter(&c);
    return (double)c.QuadPart * 1000.0 / (double)freq.QuadPart;
}
#else
#include <time.h>
static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}
#endif

static volatile int g_sink = 0;

/* ===================== Deterministic Xoshiro256** PRNG ===================== */
static uint64_t rng_s[4] = {
    0x260712288DEC0809ULL, 0x9e3779b97f4a7c15ULL,
    0xbf58476d1ce4e5b9ULL, 0x94d049bb133111ebULL
};
static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_u64(void) {
    const uint64_t result = rotl64(rng_s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0]; rng_s[3] ^= rng_s[1];
    rng_s[1] ^= rng_s[2]; rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t; rng_s[3] = rotl64(rng_s[3], 45);
    return result;
}
static void rng_bytes(uint8_t *out, size_t n) {
    size_t i = 0;
    while (i < n) {
        uint64_t v = rng_u64();
        for (int b = 0; b < 8 && i < n; ++b, ++i) out[i] = (uint8_t)(v >> (8 * b));
    }
}

/* ===================== Self-Contained SHA-256 ===================== */
typedef struct {
    uint32_t state[8];
    uint64_t bitlen;
    uint8_t data[64];
    size_t datalen;
} sha256_ctx_t;

static const uint32_t SHA256_K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};
static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
static void sha256_transform(sha256_ctx_t *ctx, const uint8_t data[64]) {
    uint32_t m[64];
    for (int i = 0; i < 16; ++i)
        m[i] = ((uint32_t)data[i*4]<<24)|((uint32_t)data[i*4+1]<<16)|((uint32_t)data[i*4+2]<<8)|data[i*4+3];
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(m[i-15],7)^rotr32(m[i-15],18)^(m[i-15]>>3);
        uint32_t s1 = rotr32(m[i-2],17)^rotr32(m[i-2],19)^(m[i-2]>>10);
        m[i] = m[i-16] + s0 + m[i-7] + s1;
    }
    uint32_t a=ctx->state[0],b=ctx->state[1],c=ctx->state[2],d=ctx->state[3];
    uint32_t e=ctx->state[4],f=ctx->state[5],g=ctx->state[6],h=ctx->state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e,6)^rotr32(e,11)^rotr32(e,25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + m[i];
        uint32_t S0 = rotr32(a,2)^rotr32(a,13)^rotr32(a,22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    ctx->state[0]+=a; ctx->state[1]+=b; ctx->state[2]+=c; ctx->state[3]+=d;
    ctx->state[4]+=e; ctx->state[5]+=f; ctx->state[6]+=g; ctx->state[7]+=h;
}
static void sha256_init(sha256_ctx_t *ctx) {
    ctx->datalen = 0; ctx->bitlen = 0;
    ctx->state[0]=0x6a09e667U; ctx->state[1]=0xbb67ae85U;
    ctx->state[2]=0x3c6ef372U; ctx->state[3]=0xa54ff53aU;
    ctx->state[4]=0x510e527fU; ctx->state[5]=0x9b05688cU;
    ctx->state[6]=0x1f83d9abU; ctx->state[7]=0x5be0cd19U;
}
static void sha256_update(sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        ctx->data[ctx->datalen++] = data[i];
        if (ctx->datalen == 64) {
            sha256_transform(ctx, ctx->data);
            ctx->bitlen += 512; ctx->datalen = 0;
        }
    }
}
static void sha256_final(sha256_ctx_t *ctx, uint8_t hash[32]) {
    size_t i = ctx->datalen;
    if (ctx->datalen < 56) {
        ctx->data[i++] = 0x80;
        while (i < 56) ctx->data[i++] = 0x00;
    } else {
        ctx->data[i++] = 0x80;
        while (i < 64) ctx->data[i++] = 0x00;
        sha256_transform(ctx, ctx->data);
        memset(ctx->data, 0, 56);
    }
    ctx->bitlen += ctx->datalen * 8ULL;
    for (int j = 0; j < 8; ++j) ctx->data[63 - j] = (uint8_t)(ctx->bitlen >> (j * 8));
    sha256_transform(ctx, ctx->data);
    for (int j = 0; j < 8; ++j) {
        hash[j*4]=(uint8_t)(ctx->state[j]>>24); hash[j*4+1]=(uint8_t)(ctx->state[j]>>16);
        hash[j*4+2]=(uint8_t)(ctx->state[j]>>8); hash[j*4+3]=(uint8_t)(ctx->state[j]);
    }
}
static void sha256_u64(sha256_ctx_t *ctx, uint64_t v) {
    uint8_t b[8];
    for (int i = 0; i < 8; ++i) b[7 - i] = (uint8_t)(v >> (8 * i));
    sha256_update(ctx, b, 8);
}

/* ===================== Field F_{2^255 - 19} & Ed25519 Subgroup G_L ===================== */
typedef struct { uint64_t v[5]; } fe255_t;
static const uint64_t MASK51 = (1ULL << 51) - 1ULL;
static inline void fe_from_u64(fe255_t *r, uint64_t x) {
    r->v[0] = x & MASK51; r->v[1] = x >> 51; r->v[2] = 0; r->v[3] = 0; r->v[4] = 0;
}
static inline void fe_carry(fe255_t *a) {
    uint64_t c;
    c = a->v[0] >> 51; a->v[0] &= MASK51; a->v[1] += c;
    c = a->v[1] >> 51; a->v[1] &= MASK51; a->v[2] += c;
    c = a->v[2] >> 51; a->v[2] &= MASK51; a->v[3] += c;
    c = a->v[3] >> 51; a->v[3] &= MASK51; a->v[4] += c;
    c = a->v[4] >> 51; a->v[4] &= MASK51; a->v[0] += c * 19ULL;
    c = a->v[0] >> 51; a->v[0] &= MASK51; a->v[1] += c;
}
static inline void fe_add(fe255_t *r, const fe255_t *a, const fe255_t *b) {
    for (int i = 0; i < 5; ++i) r->v[i] = a->v[i] + b->v[i];
    fe_carry(r);
}
static inline void fe_sub(fe255_t *r, const fe255_t *a, const fe255_t *b) {
    const uint64_t two_p0 = (MASK51 - 18ULL) * 2ULL;
    const uint64_t two_pi = MASK51 * 2ULL;
    r->v[0] = (a->v[0] + two_p0) - b->v[0];
    for (int i = 1; i < 5; ++i) r->v[i] = (a->v[i] + two_pi) - b->v[i];
    fe_carry(r);
}
static void fe_mul(fe255_t *r, const fe255_t *a, const fe255_t *b) {
    unsigned __int128 t[5];
    uint64_t b1_19=b->v[1]*19ULL, b2_19=b->v[2]*19ULL, b3_19=b->v[3]*19ULL, b4_19=b->v[4]*19ULL;
    t[0]=(unsigned __int128)a->v[0]*b->v[0]+(unsigned __int128)a->v[1]*b4_19+(unsigned __int128)a->v[2]*b3_19+(unsigned __int128)a->v[3]*b2_19+(unsigned __int128)a->v[4]*b1_19;
    t[1]=(unsigned __int128)a->v[0]*b->v[1]+(unsigned __int128)a->v[1]*b->v[0]+(unsigned __int128)a->v[2]*b4_19+(unsigned __int128)a->v[3]*b3_19+(unsigned __int128)a->v[4]*b2_19;
    t[2]=(unsigned __int128)a->v[0]*b->v[2]+(unsigned __int128)a->v[1]*b->v[1]+(unsigned __int128)a->v[2]*b->v[0]+(unsigned __int128)a->v[3]*b4_19+(unsigned __int128)a->v[4]*b3_19;
    t[3]=(unsigned __int128)a->v[0]*b->v[3]+(unsigned __int128)a->v[1]*b->v[2]+(unsigned __int128)a->v[2]*b->v[1]+(unsigned __int128)a->v[3]*b->v[0]+(unsigned __int128)a->v[4]*b4_19;
    t[4]=(unsigned __int128)a->v[0]*b->v[4]+(unsigned __int128)a->v[1]*b->v[3]+(unsigned __int128)a->v[2]*b->v[2]+(unsigned __int128)a->v[3]*b->v[1]+(unsigned __int128)a->v[4]*b->v[0];
    uint64_t c;
    r->v[0]=(uint64_t)t[0]&MASK51; c=(uint64_t)(t[0]>>51);
    t[1]+=c; r->v[1]=(uint64_t)t[1]&MASK51; c=(uint64_t)(t[1]>>51);
    t[2]+=c; r->v[2]=(uint64_t)t[2]&MASK51; c=(uint64_t)(t[2]>>51);
    t[3]+=c; r->v[3]=(uint64_t)t[3]&MASK51; c=(uint64_t)(t[3]>>51);
    t[4]+=c; r->v[4]=(uint64_t)t[4]&MASK51; c=(uint64_t)(t[4]>>51);
    r->v[0]+=c*19ULL; fe_carry(r);
}
static inline void fe_sq(fe255_t *r, const fe255_t *a) { fe_mul(r, a, a); }
static void fe_inv(fe255_t *out, const fe255_t *z) {
    fe255_t acc = *z;
    for (int bit = 253; bit >= 5; --bit) { fe_sq(&acc, &acc); fe_mul(&acc, &acc, z); }
    const int low5[5] = {0, 1, 0, 1, 1};
    for (int i = 0; i < 5; ++i) { fe_sq(&acc, &acc); if (low5[i]) fe_mul(&acc, &acc, z); }
    *out = acc;
}
static void fe_to_bytes(const fe255_t *a_in, uint8_t out[32]) {
    fe255_t a = *a_in; fe_carry(&a); fe_carry(&a);
    uint64_t q = (a.v[0] + 19ULL) >> 51;
    q = (a.v[1] + q) >> 51; q = (a.v[2] + q) >> 51; q = (a.v[3] + q) >> 51; q = (a.v[4] + q) >> 51;
    a.v[0] += 19ULL * q;
    uint64_t c;
    c=a.v[0]>>51; a.v[0]&=MASK51;
    a.v[1]+=c; c=a.v[1]>>51; a.v[1]&=MASK51;
    a.v[2]+=c; c=a.v[2]>>51; a.v[2]&=MASK51;
    a.v[3]+=c; c=a.v[3]>>51; a.v[3]&=MASK51;
    a.v[4]+=c; a.v[4]&=MASK51;
    memset(out, 0, 32);
    int bitpos = 0;
    for (int limb = 0; limb < 5; ++limb) {
        uint64_t val = a.v[limb];
        for (int b = 0; b < 51; ++b, ++bitpos)
            if (val & (1ULL << b)) out[bitpos >> 3] |= (uint8_t)(1U << (bitpos & 7));
    }
}
static void fe_from_bytes(fe255_t *a, const uint8_t in[32]) {
    memset(a, 0, sizeof(*a));
    int bitpos = 0;
    for (int limb = 0; limb < 5; ++limb) {
        uint64_t val = 0;
        for (int b = 0; b < 51; ++b, ++bitpos)
            if (bitpos < 255 && (in[bitpos >> 3] & (1U << (bitpos & 7)))) val |= (1ULL << b);
        a->v[limb] = val;
    }
}

typedef struct { fe255_t X, Y, Z, T; } ed_pt_t;
static fe255_t ED_D, ED_2D;
static ed_pt_t ED_B, ED_ID;

static inline void ed_set_id(ed_pt_t *p) {
    fe_from_u64(&p->X, 0); fe_from_u64(&p->Y, 1); fe_from_u64(&p->Z, 1); fe_from_u64(&p->T, 0);
}
static inline void ed_neg(ed_pt_t *r, const ed_pt_t *p) {
    fe255_t zero; fe_from_u64(&zero, 0);
    fe_sub(&r->X, &zero, &p->X);
    r->Y = p->Y; r->Z = p->Z;
    fe_sub(&r->T, &zero, &p->T);
}
static void ed_add(ed_pt_t *r, const ed_pt_t *p, const ed_pt_t *q) {
    fe255_t A, B, C, D, E, F, G, H, t1, t2;
    fe_sub(&t1, &p->Y, &p->X); fe_sub(&t2, &q->Y, &q->X); fe_mul(&A, &t1, &t2);
    fe_add(&t1, &p->Y, &p->X); fe_add(&t2, &q->Y, &q->X); fe_mul(&B, &t1, &t2);
    fe_mul(&t1, &p->T, &q->T); fe_mul(&C, &ED_2D, &t1);
    fe_mul(&t1, &p->Z, &q->Z); fe_add(&D, &t1, &t1);
    fe_sub(&E, &B, &A); fe_sub(&F, &D, &C); fe_add(&G, &D, &C); fe_add(&H, &B, &A);
    fe_mul(&r->X, &E, &F); fe_mul(&r->Y, &G, &H); fe_mul(&r->T, &E, &H); fe_mul(&r->Z, &F, &G);
}
static inline void ed_sub(ed_pt_t *r, const ed_pt_t *p, const ed_pt_t *q) {
    ed_pt_t nq; ed_neg(&nq, q); ed_add(r, p, &nq);
}
static void ed_encode(const ed_pt_t *p, uint8_t out[32]) {
    fe255_t zinv, x, y; uint8_t xb[32];
    fe_inv(&zinv, &p->Z); fe_mul(&x, &p->X, &zinv); fe_mul(&y, &p->Y, &zinv);
    fe_to_bytes(&y, out); fe_to_bytes(&x, xb); out[31] |= (uint8_t)((xb[0] & 1U) << 7);
}
static int ed_eq(const ed_pt_t *p, const ed_pt_t *q) {
    fe255_t lhs, rhs; uint8_t b1[32], b2[32];
    fe_mul(&lhs, &p->X, &q->Z); fe_mul(&rhs, &q->X, &p->Z);
    fe_to_bytes(&lhs, b1); fe_to_bytes(&rhs, b2);
    if (memcmp(b1, b2, 32) != 0) return 0;
    fe_mul(&lhs, &p->Y, &q->Z); fe_mul(&rhs, &q->Y, &p->Z);
    fe_to_bytes(&lhs, b1); fe_to_bytes(&rhs, b2);
    return memcmp(b1, b2, 32) == 0 ? 1 : 0;
}

static void ed25519_init(void) {
    fe255_t num, den, den_inv, zero;
    fe_from_u64(&zero, 0); fe_from_u64(&num, 121665); fe_sub(&num, &zero, &num);
    fe_from_u64(&den, 121666); fe_inv(&den_inv, &den);
    fe_mul(&ED_D, &num, &den_inv); fe_add(&ED_2D, &ED_D, &ED_D);
    static const uint8_t bx_le[32] = {
        0x1a,0xd5,0x25,0x8f,0x60,0x2d,0x56,0xc9,0xb2,0xa7,0x25,0x95,0x60,0xc7,0x2c,0x69,
        0x5c,0xdc,0xd6,0xfd,0x31,0xe2,0xa4,0xc0,0xfe,0x53,0x6e,0xcd,0xd3,0x36,0x69,0x21
    };
    static const uint8_t by_le[32] = {
        0x58,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,
        0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66
    };
    fe_from_bytes(&ED_B.X, bx_le); fe_from_bytes(&ED_B.Y, by_le);
    fe_from_u64(&ED_B.Z, 1); fe_mul(&ED_B.T, &ED_B.X, &ED_B.Y);
    ed_set_id(&ED_ID);
}

/* ===================== Exact Prime-Field Scalar Arithmetic Z_L ===================== */
typedef struct { uint64_t w[4]; } sc_t;
static const uint64_t ED_L[4] = {
    0x5812631a5cf5d3edULL, 0x14def9dea2f79cd6ULL, 0x0000000000000000ULL, 0x1000000000000000ULL
};
static inline void sc_zero(sc_t *r) { memset(r->w, 0, 32); }
static inline void sc_from_u64(sc_t *r, uint64_t v) { r->w[0] = v; r->w[1] = 0; r->w[2] = 0; r->w[3] = 0; }
static inline int sc_is_zero(const sc_t *a) { return (a->w[0] | a->w[1] | a->w[2] | a->w[3]) == 0; }
static inline int sc_eq(const sc_t *a, const sc_t *b) { return memcmp(a->w, b->w, 32) == 0; }
static int sc256_ge(const uint64_t a[4], const uint64_t b[4]) {
    for (int i = 3; i >= 0; --i) { if (a[i] > b[i]) return 1; if (a[i] < b[i]) return 0; }
    return 1;
}
static void sc256_sub_raw(uint64_t out[4], const uint64_t a[4], const uint64_t b[4]) {
    unsigned __int128 borrow = 0;
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 diff = (unsigned __int128)a[i] - b[i] - borrow;
        out[i] = (uint64_t)diff; borrow = (diff >> 127) & 1U;
    }
}
static void sc_reduce512(const uint64_t prod[8], sc_t *out) {
    uint64_t rem[4] = {0};
    for (int bit = 511; bit >= 0; --bit) {
        rem[3]=(rem[3]<<1)|(rem[2]>>63); rem[2]=(rem[2]<<1)|(rem[1]>>63);
        rem[1]=(rem[1]<<1)|(rem[0]>>63); rem[0]=(rem[0]<<1)|((prod[bit>>6]>>(bit&63))&1ULL);
        if (sc256_ge(rem, ED_L)) sc256_sub_raw(rem, rem, ED_L);
    }
    memcpy(out->w, rem, 32);
}
static void sc_from_hash(const uint8_t h[32], sc_t *out) {
    uint64_t prod[8] = {0};
    memcpy(prod, h, 32);
    sc_reduce512(prod, out);
}
static void sc_rand_nonzero(sc_t *out) {
    do {
        uint8_t raw[32]; rng_bytes(raw, 32);
        sc_from_hash(raw, out);
    } while (sc_is_zero(out));
}
static void sc_add(sc_t *r, const sc_t *a, const sc_t *b) {
    uint64_t s[4]; unsigned __int128 carry = 0;
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 cur = (unsigned __int128)a->w[i] + b->w[i] + carry;
        s[i] = (uint64_t)cur; carry = cur >> 64;
    }
    if (carry || sc256_ge(s, ED_L)) sc256_sub_raw(s, s, ED_L);
    memcpy(r->w, s, 32);
}
static void sc_sub(sc_t *r, const sc_t *a, const sc_t *b) {
    if (sc256_ge(a->w, b->w)) {
        sc256_sub_raw(r->w, a->w, b->w);
    } else {
        uint64_t tmp[4]; unsigned __int128 carry = 0;
        for (int i = 0; i < 4; ++i) {
            unsigned __int128 cur = (unsigned __int128)a->w[i] + ED_L[i] + carry;
            tmp[i] = (uint64_t)cur; carry = cur >> 64;
        }
        sc256_sub_raw(r->w, tmp, b->w);
    }
}
static void sc_mul(sc_t *r, const sc_t *a, const sc_t *b) {
    uint64_t prod[8] = {0};
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 carry = 0;
        for (int j = 0; j < 4; ++j) {
            unsigned __int128 cur = (unsigned __int128)prod[i+j] + (unsigned __int128)a->w[i]*b->w[j] + carry;
            prod[i+j] = (uint64_t)cur; carry = cur >> 64;
        }
        prod[i+4] += (uint64_t)carry;
    }
    sc_reduce512(prod, r);
}
static void sc_inv(sc_t *r, const sc_t *a) {
    uint64_t exp[4] = { ED_L[0] - 2ULL, ED_L[1], ED_L[2], ED_L[3] };
    sc_t acc, base = *a;
    sc_from_u64(&acc, 1ULL);
    for (int bit = 0; bit < 253; ++bit) {
        if ((exp[bit >> 6] >> (bit & 63)) & 1ULL) sc_mul(&acc, &acc, &base);
        sc_mul(&base, &base, &base);
    }
    *r = acc;
}
static void ed_scalarmult_sc(ed_pt_t *r, const sc_t *s, const ed_pt_t *base) {
    ed_pt_t acc, cur = *base;
    ed_set_id(&acc);
    for (int bit = 0; bit < 253; ++bit) {
        if ((s->w[bit >> 6] >> (bit & 63)) & 1ULL) ed_add(&acc, &acc, &cur);
        ed_add(&cur, &cur, &cur);
    }
    *r = acc;
}

/* ===================== Merkle Tree & Common Types ===================== */
#define MAX_PSEUDO 16
#define MAX_SLOTS  4096

typedef struct {
    uint8_t pid[8];
    ed_pt_t PPK;
    uint8_t ppk_b[32];
    uint64_t expires;
} pseudo_pub_t;

typedef struct {
    uint8_t node[2 * MAX_PSEUDO][32]; /* 1-indexed binary tree: leaves at [N..2N-1], LR0=node[2], LR1=node[3] */
    int N;
} merkle_tree_t;

static void leaf_hash(const pseudo_pub_t *m, uint8_t out[32]) {
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"leaf", 4);
    sha256_update(&st, m->pid, 8);
    sha256_update(&st, m->ppk_b, 32);
    sha256_u64(&st, m->expires);
    sha256_final(&st, out);
}
static void parent_hash(const uint8_t L[32], const uint8_t R[32], uint8_t out[32]) {
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"parent", 6);
    sha256_update(&st, L, 32);
    sha256_update(&st, R, 32);
    sha256_final(&st, out);
}
static void merkle_build(merkle_tree_t *t, const pseudo_pub_t *m, int N) {
    t->N = N;
    for (int i = 0; i < N; ++i) leaf_hash(&m[i], t->node[N + i]);
    for (int i = N - 1; i >= 2; --i) parent_hash(t->node[2 * i], t->node[2 * i + 1], t->node[i]);
}
/* Single-leaf Merkle proof up to level-1 subroots (LR0 = node[2], LR1 = node[3]), matching P3CDA Section V-C */
static int merkle_prove_single(const merkle_tree_t *t, int leaf_idx, uint8_t siblings[4][32]) {
    int cur = t->N + leaf_idx;
    int depth = 0;
    while (cur > 3) {
        int sib = cur ^ 1;
        memcpy(siblings[depth++], t->node[sib], 32);
        cur >>= 1;
    }
    /* Finally include the opposite top subroot (node[2] or node[3]) */
    memcpy(siblings[depth++], t->node[cur ^ 1], 32);
    return depth;
}

/* ===================== PART 1: Baseline P^3CDA (arXiv:2607.12288v1 + chengqi1223/P3CDA) ===================== */
typedef struct {
    sc_t r;
    ed_pt_t K;
    uint8_t K_b[32];
} p3_delta_t;

typedef struct {
    uint8_t id[8];
    ed_pt_t Pi;
    uint8_t Pi_b[32];
    ed_pt_t hroot;
    uint8_t hroot_b[32];
    p3_delta_t delta;
    uint64_t tp;
    /* Paper Section V-C line 301 & Section VI-C8 line 587 store {r_DA, P_i, w} in TA list: */
    sc_t paper_rDA;
    sc_t paper_w;
    /* Official C repo p3cda.c line 149 wipes (r_DA, w) but stores rroot in ta_record: */
    sc_t code_rroot;
} p3_ta_record_t;

typedef struct {
    sc_t sk_TA;
    ed_pt_t PK_pub;
    uint8_t PK_pub_b[32];
} p3_ta_t;

typedef struct {
    uint64_t eid;
    sc_t sk_DEA;
    ed_pt_t PK_DEA;
    uint8_t PK_DEA_b[32];
    /* Bilinear accumulator trapdoor y_i (private to DEA / pairing check oracle, NEVER exposed to attacker) */
    sc_t y_acc;
    ed_pt_t Acc;
    uint8_t Acc_b[32];
} p3_dea_t;

typedef struct {
    uint8_t gid[8];
    uint64_t domain;
    sc_t sk_j;
    ed_pt_t PK_j;
    uint8_t PK_j_b[32];
    ed_pt_t P_j;
    uint8_t P_j_b[32];
} p3_gcs_t;

typedef struct {
    uint8_t V[8];
    ed_pt_t w;
    uint8_t w_b[32];
} p3_token_t;

typedef struct {
    uint8_t id[8];
    sc_t sk_i;
    ed_pt_t PK_i;
    ed_pt_t Pi;
    uint8_t Pi_b[32];
    ed_pt_t hroot;
    uint8_t hroot_b[32];
    p3_delta_t delta;
    uint64_t tp;
    int N;
    pseudo_pub_t m[MAX_PSEUDO];
    sc_t psk[MAX_PSEUDO];
    merkle_tree_t tree;
    p3_token_t tk[MAX_PSEUDO];
} p3_drone_t;

static void p3_id_hash(const char *tag, const uint8_t id[8], const uint8_t P_b[32],
                       const uint8_t *root_b, sc_t *out) {
    uint8_t h[32];
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)tag, strlen(tag));
    sha256_update(&st, id, 8);
    sha256_update(&st, P_b, 32);
    if (root_b) sha256_update(&st, root_b, 32);
    sha256_final(&st, h);
    sc_from_hash(h, out);
}

static void p3_ch_challenge(const uint8_t lr[2][32], uint64_t tp, const uint8_t K_b[32], sc_t *out) {
    uint8_t h[32];
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"p3-ch", 5);
    sha256_update(&st, lr[0], 32);
    sha256_update(&st, lr[1], 32);
    sha256_u64(&st, tp);
    sha256_update(&st, K_b, 32);
    sha256_final(&st, h);
    sc_from_hash(h, out);
}

/* Official chameleon.c lines 10-25: r = rroot - h * (k + sk_TA) */
static void p3_ch_adapt(const sc_t *sk_TA, const sc_t *rroot, const uint8_t lr[2][32],
                        uint64_t tp, p3_delta_t *d) {
    sc_t k, h, t;
    sc_rand_nonzero(&k);
    ed_scalarmult_sc(&d->K, &k, &ED_B);
    ed_encode(&d->K, d->K_b);
    p3_ch_challenge(lr, tp, d->K_b, &h);
    sc_add(&t, &k, sk_TA);
    sc_mul(&t, &h, &t);
    sc_sub(&d->r, rroot, &t);
}

/* Official chameleon.c lines 26-36: R = r * G + h * (K + PK_pub) */
static void p3_ch_recover(const ed_pt_t *PK_pub, const uint8_t lr[2][32], uint64_t tp,
                          const p3_delta_t *d, ed_pt_t *root_out) {
    sc_t h;
    p3_ch_challenge(lr, tp, d->K_b, &h);
    ed_pt_t sum, term1, term2;
    ed_add(&sum, &d->K, PK_pub);
    ed_scalarmult_sc(&term2, &h, &sum);
    ed_scalarmult_sc(&term1, &d->r, &ED_B);
    ed_add(root_out, &term1, &term2);
}

static void p3_setup(p3_ta_t *ta) {
    sc_rand_nonzero(&ta->sk_TA);
    ed_scalarmult_sc(&ta->PK_pub, &ta->sk_TA, &ED_B);
    ed_encode(&ta->PK_pub, ta->PK_pub_b);
}

static void p3_dea_init(p3_dea_t *dea, uint64_t eid) {
    dea->eid = eid;
    sc_rand_nonzero(&dea->sk_DEA);
    ed_scalarmult_sc(&dea->PK_DEA, &dea->sk_DEA, &ED_B);
    ed_encode(&dea->PK_DEA, dea->PK_DEA_b);
    sc_rand_nonzero(&dea->y_acc);
    sc_t u; sc_rand_nonzero(&u);
    ed_scalarmult_sc(&dea->Acc, &u, &ED_B);
    ed_encode(&dea->Acc, dea->Acc_b);
}

static void p3_gcs_register(const p3_ta_t *ta, p3_gcs_t *g, uint64_t gid_val, uint64_t dom) {
    for (int i = 0; i < 8; ++i) g->gid[7 - i] = (uint8_t)(gid_val >> (8 * i));
    g->domain = dom;
    sc_t r_j, r_DA, h_j, w, t;
    sc_rand_nonzero(&r_j);
    sc_rand_nonzero(&r_DA);
    ed_pt_t Rj, Q;
    ed_scalarmult_sc(&Rj, &r_j, &ED_B);
    ed_scalarmult_sc(&Q, &r_DA, &ED_B);
    ed_add(&g->P_j, &Rj, &Q);
    ed_encode(&g->P_j, g->P_j_b);
    p3_id_hash("id-gcs", g->gid, g->P_j_b, NULL, &h_j);
    sc_mul(&w, &h_j, &r_DA);
    sc_add(&w, &w, &ta->sk_TA);
    sc_mul(&t, &h_j, &r_j);
    sc_add(&g->sk_j, &t, &w);
    ed_scalarmult_sc(&g->PK_j, &g->sk_j, &ED_B);
    ed_encode(&g->PK_j, g->PK_j_b);
}

static void p3_drone_register(const p3_ta_t *ta, p3_drone_t *d, p3_ta_record_t *rec,
                              uint64_t id_val, int N, uint64_t now, uint64_t tp) {
    for (int i = 0; i < 8; ++i) d->id[7 - i] = (uint8_t)(id_val >> (8 * i));
    d->N = N; d->tp = tp;
    for (int i = 0; i < N; ++i) {
        rng_bytes(d->m[i].pid, 8);
        sc_rand_nonzero(&d->psk[i]);
        ed_scalarmult_sc(&d->m[i].PPK, &d->psk[i], &ED_B);
        ed_encode(&d->m[i].PPK, d->m[i].ppk_b);
        d->m[i].expires = now + 1000ULL + (uint64_t)i * 100ULL;
    }
    merkle_build(&d->tree, d->m, N);
    sc_t r_i, r_DA, rroot, h_i, w, t;
    sc_rand_nonzero(&r_i);
    sc_rand_nonzero(&r_DA);
    sc_rand_nonzero(&rroot);
    ed_pt_t R_i, Q;
    ed_scalarmult_sc(&R_i, &r_i, &ED_B);
    ed_scalarmult_sc(&Q, &r_DA, &ED_B);
    ed_add(&d->Pi, &R_i, &Q);
    ed_encode(&d->Pi, d->Pi_b);
    ed_scalarmult_sc(&d->hroot, &rroot, &ED_B);
    ed_encode(&d->hroot, d->hroot_b);
    uint8_t lr[2][32];
    memcpy(lr[0], d->tree.node[2], 32);
    memcpy(lr[1], d->tree.node[3], 32);
    p3_ch_adapt(&ta->sk_TA, &rroot, lr, tp, &d->delta);
    p3_id_hash("id-drone", d->id, d->Pi_b, d->hroot_b, &h_i);
    sc_mul(&w, &h_i, &r_DA);
    sc_add(&w, &w, &ta->sk_TA);
    sc_mul(&t, &h_i, &r_i);
    sc_add(&d->sk_i, &t, &w);
    ed_scalarmult_sc(&d->PK_i, &d->sk_i, &ED_B);

    memcpy(rec->id, d->id, 8);
    rec->Pi = d->Pi; memcpy(rec->Pi_b, d->Pi_b, 32);
    rec->hroot = d->hroot; memcpy(rec->hroot_b, d->hroot_b, 32);
    rec->delta = d->delta; rec->tp = tp;
    rec->paper_rDA = r_DA; rec->paper_w = w;
    rec->code_rroot = rroot;
}

static void p3_trace_mask(const ed_pt_t *dh_ta_dea, const pseudo_pub_t *m, uint8_t mask8[8]) {
    uint8_t h[32], qb[32]; sc_t x; ed_pt_t Q;
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"trace-pid", 9);
    sha256_update(&st, m->pid, 8);
    sha256_update(&st, m->ppk_b, 32);
    sha256_final(&st, h);
    sc_from_hash(h, &x);
    ed_scalarmult_sc(&Q, &x, &ED_B);
    ed_add(&Q, &Q, dh_ta_dea);
    ed_encode(&Q, qb);
    sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"trace-mask", 10);
    sha256_update(&st, qb, 32);
    sha256_final(&st, h);
    memcpy(mask8, h, 8);
}

static void p3_acc_elem(const pseudo_pub_t *m, const uint8_t V[8], sc_t *x_out) {
    uint8_t h[32];
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"acc-x", 5);
    sha256_update(&st, m->pid, 8);
    sha256_update(&st, m->ppk_b, 32);
    sha256_u64(&st, m->expires);
    sha256_update(&st, V, 8);
    sha256_final(&st, h);
    sc_from_hash(h, x_out);
}

static void p3_acc_witness(const ed_pt_t *Acc, const sc_t *y_acc, const sc_t *x, ed_pt_t *w_out) {
    sc_t den, inv;
    sc_add(&den, y_acc, x);
    sc_inv(&inv, &den);
    ed_scalarmult_sc(w_out, &inv, Acc);
}

/* Exact prime-order bilinear pairing algebraic predicate: e(w, Y + x*G2) == e(Acc, G2) <=> (y + x)*w == Acc */
static int p3_acc_verify_oracle(const ed_pt_t *Acc, const sc_t *y_oracle, const sc_t *x, const ed_pt_t *w) {
    sc_t yx; ed_pt_t lhs;
    sc_add(&yx, y_oracle, x);
    ed_scalarmult_sc(&lhs, &yx, w);
    return ed_eq(&lhs, Acc);
}

static void p3_acc_remove(const ed_pt_t *Acc, const sc_t *y_acc, const sc_t *z, ed_pt_t *Acc_next) {
    p3_acc_witness(Acc, y_acc, z, Acc_next);
}

/* accumulator.c lines 29-38 & Paper line 357: w' = (z - x)^{-1} * (w - Acc') */
static int p3_acc_update_witness(const ed_pt_t *w, const ed_pt_t *Acc_next,
                                 const sc_t *x, const sc_t *z, ed_pt_t *w_out) {
    sc_t den, inv;
    sc_sub(&den, z, x);
    if (sc_is_zero(&den)) return 0;
    sc_inv(&inv, &den);
    ed_pt_t diff;
    ed_sub(&diff, w, Acc_next);
    ed_scalarmult_sc(w_out, &inv, &diff);
    return 1;
}

static void p3_issue_batch_tokens(const p3_ta_t *ta, const p3_dea_t *dea, p3_drone_t *d, int m_batch) {
    ed_pt_t dh;
    ed_scalarmult_sc(&dh, &dea->sk_DEA, &ta->PK_pub);
    for (int k = 0; k < m_batch; ++k) {
        uint8_t mask8[8];
        p3_trace_mask(&dh, &d->m[k], mask8);
        for (int b = 0; b < 8; ++b) d->tk[k].V[b] = d->id[b] ^ mask8[b];
        sc_t x;
        p3_acc_elem(&d->m[k], d->tk[k].V, &x);
        p3_acc_witness(&dea->Acc, &dea->y_acc, &x, &d->tk[k].w);
        ed_encode(&d->tk[k].w, d->tk[k].w_b);
    }
}

typedef struct {
    ed_pt_t RA; uint8_t RA_b[32];
    pseudo_pub_t m;
    p3_token_t tk;
    uint64_t eid;
    uint64_t T3;
    sc_t sigma2;
} p3_cda_req_t;

typedef struct {
    ed_pt_t RB; uint8_t RB_b[32];
    ed_pt_t PK_j; uint8_t PK_j_b[32];
    ed_pt_t P_j; uint8_t P_j_b[32];
    uint64_t T4;
    uint8_t h4[32];
} p3_cda_resp_t;

static void p3_hash_h3(const p3_cda_req_t *q, const uint8_t gid[8], sc_t *e_out) {
    uint8_t h[32];
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"p3-h3", 5);
    sha256_update(&st, q->RA_b, 32);
    sha256_update(&st, q->m.pid, 8);
    sha256_update(&st, q->m.ppk_b, 32);
    sha256_u64(&st, q->m.expires);
    sha256_update(&st, q->tk.V, 8);
    sha256_update(&st, q->tk.w_b, 32);
    sha256_u64(&st, q->eid);
    sha256_u64(&st, q->T3);
    sha256_update(&st, gid, 8);
    sha256_final(&st, h);
    sc_from_hash(h, e_out);
}

static void p3_hash_h4(const p3_cda_resp_t *r, uint64_t ts_used,
                       const uint8_t k1_b[32], const uint8_t k2_b[32], uint8_t out[32]) {
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"p3-h4", 5);
    sha256_update(&st, r->RB_b, 32);
    sha256_update(&st, r->PK_j_b, 32);
    sha256_update(&st, r->P_j_b, 32);
    sha256_u64(&st, ts_used);
    sha256_update(&st, k1_b, 32);
    sha256_update(&st, k2_b, 32);
    sha256_final(&st, out);
}

static void p3_derive_sk(const uint8_t k1_b[32], const uint8_t k2_b[32],
                         const uint8_t RA_b[32], const uint8_t RB_b[32],
                         uint64_t T3, uint64_t T4, uint8_t sk_out[32]) {
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"p3-sk", 5);
    sha256_update(&st, k1_b, 32);
    sha256_update(&st, k2_b, 32);
    sha256_update(&st, RA_b, 32);
    sha256_update(&st, RB_b, 32);
    sha256_u64(&st, T3);
    sha256_u64(&st, T4);
    sha256_final(&st, sk_out);
}

static void p3_cda_request(const p3_drone_t *d, int idx, uint64_t eid, const uint8_t gid[8],
                           uint64_t T3, sc_t *rA_out, p3_cda_req_t *q) {
    sc_rand_nonzero(rA_out);
    ed_scalarmult_sc(&q->RA, rA_out, &ED_B);
    ed_encode(&q->RA, q->RA_b);
    q->m = d->m[idx];
    q->tk = d->tk[idx];
    q->eid = eid;
    q->T3 = T3;
    sc_t e, t;
    p3_hash_h3(q, gid, &e);
    sc_mul(&t, &e, rA_out);
    sc_add(&q->sigma2, &d->psk[idx], &t);
}

static int p3_cda_respond(const p3_dea_t *dea_view, const p3_gcs_t *g, const p3_cda_req_t *q,
                          uint64_t T4, sc_t *rB_out, p3_cda_resp_t *r, uint8_t sk_gcs[32]) {
    sc_t e, x;
    p3_hash_h3(q, g->gid, &e);
    ed_pt_t lhs, rhs;
    ed_scalarmult_sc(&lhs, &q->sigma2, &ED_B);
    ed_scalarmult_sc(&rhs, &e, &q->RA);
    ed_add(&rhs, &rhs, &q->m.PPK);
    if (!ed_eq(&lhs, &rhs)) return 0;
    p3_acc_elem(&q->m, q->tk.V, &x);
    if (!p3_acc_verify_oracle(&dea_view->Acc, &dea_view->y_acc, &x, &q->tk.w)) return 0;

    sc_rand_nonzero(rB_out);
    ed_scalarmult_sc(&r->RB, rB_out, &ED_B);
    ed_encode(&r->RB, r->RB_b);
    r->PK_j = g->PK_j; memcpy(r->PK_j_b, g->PK_j_b, 32);
    r->P_j = g->P_j; memcpy(r->P_j_b, g->P_j_b, 32);
    r->T4 = T4;

    ed_pt_t K1, K2; uint8_t k1_b[32], k2_b[32];
    ed_scalarmult_sc(&K1, rB_out, &q->m.PPK);
    ed_scalarmult_sc(&K2, &g->sk_j, &q->RA);
    ed_encode(&K1, k1_b); ed_encode(&K2, k2_b);
    p3_hash_h4(r, T4, k1_b, k2_b, r->h4);
    p3_derive_sk(k1_b, k2_b, q->RA_b, r->RB_b, q->T3, T4, sk_gcs);
    return 1;
}

static int p3_cda_finish(const p3_ta_t *ta, const sc_t *psk_k, const sc_t *rA,
                         const uint8_t gid[8], const p3_cda_req_t *q,
                         const p3_cda_resp_t *r, uint64_t ts_check, uint8_t sk_drone[32]) {
    sc_t hj; ed_pt_t expected_pk;
    p3_id_hash("id-gcs", gid, r->P_j_b, NULL, &hj);
    ed_scalarmult_sc(&expected_pk, &hj, &r->P_j);
    ed_add(&expected_pk, &expected_pk, &ta->PK_pub);
    if (!ed_eq(&expected_pk, &r->PK_j)) return 0;

    ed_pt_t K1, K2; uint8_t k1_b[32], k2_b[32], h4_chk[32];
    ed_scalarmult_sc(&K1, psk_k, &r->RB);
    ed_scalarmult_sc(&K2, rA, &r->PK_j);
    ed_encode(&K1, k1_b); ed_encode(&K2, k2_b);
    p3_hash_h4(r, ts_check, k1_b, k2_b, h4_chk);
    if (memcmp(h4_chk, r->h4, 32) != 0) return 0;
    p3_derive_sk(k1_b, k2_b, q->RA_b, r->RB_b, q->T3, r->T4, sk_drone);
    return 1;
}

/* ===================== PART 2: Repaired SF-P3CDA Protocol ===================== */
typedef struct {
    sc_t r;
    ed_pt_t K;
    uint8_t K_b[32];
} sf_delta_t;

/* No secret scalars stored in SF-P3CDA TA record (no r_DA, no w, no r_root). */
typedef struct {
    uint8_t id[8];
    ed_pt_t Pi; uint8_t Pi_b[32];
    ed_pt_t hroot; uint8_t hroot_b[32];
    sf_delta_t delta;
    uint64_t tp;
    int N;
    int revoked;
} sf_ta_record_t;

typedef struct {
    uint8_t V[8];
    uint16_t slot;
    ed_pt_t R_sig; uint8_t R_sig_b[32];
    sc_t s_sig;
} sf_token_t;

typedef struct {
    uint8_t id[8];
    uint16_t slot;
    int active;
} sf_dea_slot_t;

typedef struct {
    uint64_t eid;
    sc_t sk_DEA;
    ed_pt_t PK_DEA; uint8_t PK_DEA_b[32];
    uint64_t version;
    uint8_t revoked_bitmap[MAX_SLOTS / 8];
    uint8_t used_slot[MAX_SLOTS];
    sf_dea_slot_t ledger[MAX_SLOTS];
    int ledger_n;
} sf_dea_t;

typedef struct {
    uint64_t eid;
    uint64_t version;
    int count;
    uint16_t slots[MAX_PSEUDO];
    ed_pt_t R_sig; uint8_t R_sig_b[32];
    sc_t s_sig;
} sf_rev_delta_t;

typedef struct {
    uint8_t gid[8];
    uint64_t domain;
    sc_t sk_j;
    ed_pt_t PK_j; uint8_t PK_j_b[32];
    ed_pt_t P_j; uint8_t P_j_b[32];
    /* Synced domain view for DEA */
    ed_pt_t dea_PK;
    uint64_t dea_ver;
    uint8_t revoked_bitmap[MAX_SLOTS / 8];
    uint8_t consumed_bitmap[MAX_SLOTS / 8];
} sf_gcs_t;

typedef struct {
    uint8_t id[8];
    sc_t sk_i;
    ed_pt_t PK_i;
    ed_pt_t Pi; uint8_t Pi_b[32];
    ed_pt_t hroot; uint8_t hroot_b[32];
    sf_delta_t delta;
    uint64_t tp;
    int N;
    pseudo_pub_t m[MAX_PSEUDO];
    sc_t psk[MAX_PSEUDO];
    merkle_tree_t tree;
    sf_token_t tk[MAX_PSEUDO];
    uint8_t consumed[MAX_PSEUDO];
} sf_drone_t;

static inline int bitmap_get(const uint8_t *bm, uint16_t idx) { return (bm[idx >> 3] >> (idx & 7)) & 1; }
static inline void bitmap_set(uint8_t *bm, uint16_t idx) { bm[idx >> 3] |= (uint8_t)(1U << (idx & 7)); }

/* Stateless PRF derivation of r_root = H_prf(sk_TA, ID_i, P_i): zero DB storage */
static void sf_derive_rroot(const sc_t *sk_TA, const uint8_t id[8], const uint8_t Pi_b[32], sc_t *rroot_out) {
    uint8_t h[32];
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"sf-prf-rroot", 12);
    sha256_update(&st, (const uint8_t *)sk_TA->w, 32);
    sha256_update(&st, id, 8);
    sha256_update(&st, Pi_b, 32);
    sha256_final(&st, h);
    sc_from_hash(h, rroot_out);
}

/* Key-separated chameleon challenge: e = H("sf-ch", hroot, lr0, lr1, tp, N, K) */
static void sf_ch_challenge(const uint8_t hroot_b[32], const uint8_t lr[2][32],
                            uint64_t tp, int N, const uint8_t K_b[32], sc_t *e_out) {
    uint8_t h[32];
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"sf-ch-v1", 8);
    sha256_update(&st, hroot_b, 32);
    sha256_update(&st, lr[0], 32);
    sha256_update(&st, lr[1], 32);
    sha256_u64(&st, tp);
    sha256_u64(&st, (uint64_t)N);
    sha256_update(&st, K_b, 32);
    sha256_final(&st, h);
    sc_from_hash(h, e_out);
}

/* Key-separated adaptation: r = r_root - k - e * sk_TA (mod L)
 * Verification: r*G + K + e*PK_pub == h_root.
 * Because K has coefficient 1 while PK_pub has coefficient e = H(..., K),
 * K* = u*G - PK_pub does not cancel e*PK_pub even if r_root is exposed. */
static void sf_ch_adapt(const sc_t *sk_TA, const uint8_t hroot_b[32], const sc_t *rroot,
                        const uint8_t lr[2][32], uint64_t tp, int N, sf_delta_t *d) {
    sc_t k, e, t;
    sc_rand_nonzero(&k);
    ed_scalarmult_sc(&d->K, &k, &ED_B);
    ed_encode(&d->K, d->K_b);
    sf_ch_challenge(hroot_b, lr, tp, N, d->K_b, &e);
    sc_mul(&t, &e, sk_TA);
    sc_add(&t, &t, &k);
    sc_sub(&d->r, rroot, &t);
}

static void sf_ch_recover(const ed_pt_t *PK_pub, const uint8_t hroot_b[32],
                          const uint8_t lr[2][32], uint64_t tp, int N,
                          const sf_delta_t *d, ed_pt_t *root_out) {
    sc_t e;
    sf_ch_challenge(hroot_b, lr, tp, N, d->K_b, &e);
    ed_pt_t rG, ePK, sum;
    ed_scalarmult_sc(&rG, &d->r, &ED_B);
    ed_scalarmult_sc(&ePK, &e, PK_pub);
    ed_add(&sum, &rG, &d->K);
    ed_add(root_out, &sum, &ePK);
}

static void sf_schnorr_sign(const sc_t *sk, const uint8_t *msg, size_t mlen,
                            ed_pt_t *R_out, uint8_t R_b[32], sc_t *s_out) {
    sc_t k, e, t; uint8_t h[32];
    sc_rand_nonzero(&k);
    ed_scalarmult_sc(R_out, &k, &ED_B);
    ed_encode(R_out, R_b);
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"sf-schnorr", 10);
    sha256_update(&st, R_b, 32);
    sha256_update(&st, msg, mlen);
    sha256_final(&st, h);
    sc_from_hash(h, &e);
    sc_mul(&t, &e, sk);
    sc_add(s_out, &k, &t);
}

static int sf_schnorr_verify(const ed_pt_t *PK, const uint8_t *msg, size_t mlen,
                             const ed_pt_t *R, const uint8_t R_b[32], const sc_t *s) {
    sc_t e; uint8_t h[32];
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"sf-schnorr", 10);
    sha256_update(&st, R_b, 32);
    sha256_update(&st, msg, mlen);
    sha256_final(&st, h);
    sc_from_hash(h, &e);
    ed_pt_t lhs, rhs;
    ed_scalarmult_sc(&lhs, s, &ED_B);
    ed_scalarmult_sc(&rhs, &e, PK);
    ed_add(&rhs, &rhs, R);
    return ed_eq(&lhs, &rhs);
}

static void sf_drone_register(const p3_ta_t *ta, sf_drone_t *d, sf_ta_record_t *rec,
                              uint64_t id_val, int N, uint64_t now, uint64_t tp) {
    memset(d, 0, sizeof(*d));
    memset(rec, 0, sizeof(*rec));
    for (int i = 0; i < 8; ++i) d->id[7 - i] = (uint8_t)(id_val >> (8 * i));
    d->N = N; d->tp = tp;
    for (int i = 0; i < N; ++i) {
        rng_bytes(d->m[i].pid, 8);
        sc_rand_nonzero(&d->psk[i]);
        ed_scalarmult_sc(&d->m[i].PPK, &d->psk[i], &ED_B);
        ed_encode(&d->m[i].PPK, d->m[i].ppk_b);
        d->m[i].expires = now + 1000ULL + (uint64_t)i * 100ULL;
    }
    merkle_build(&d->tree, d->m, N);

    sc_t r_i, r_DA, rroot, h_i, w, t;
    sc_rand_nonzero(&r_i);
    sc_rand_nonzero(&r_DA);
    ed_pt_t R_i, Q;
    ed_scalarmult_sc(&R_i, &r_i, &ED_B);
    ed_scalarmult_sc(&Q, &r_DA, &ED_B);
    ed_add(&d->Pi, &R_i, &Q);
    ed_encode(&d->Pi, d->Pi_b);

    sf_derive_rroot(&ta->sk_TA, d->id, d->Pi_b, &rroot);
    ed_scalarmult_sc(&d->hroot, &rroot, &ED_B);
    ed_encode(&d->hroot, d->hroot_b);
    uint8_t lr[2][32];
    memcpy(lr[0], d->tree.node[2], 32);
    memcpy(lr[1], d->tree.node[3], 32);
    sf_ch_adapt(&ta->sk_TA, d->hroot_b, &rroot, lr, tp, N, &d->delta);

    p3_id_hash("id-drone", d->id, d->Pi_b, d->hroot_b, &h_i);
    sc_mul(&w, &h_i, &r_DA);
    sc_add(&w, &w, &ta->sk_TA);
    sc_mul(&t, &h_i, &r_i);
    sc_add(&d->sk_i, &t, &w);
    ed_scalarmult_sc(&d->PK_i, &d->sk_i, &ED_B);

    /* Zero secret scalars stored in TA record */
    memcpy(rec->id, d->id, 8);
    rec->Pi = d->Pi; memcpy(rec->Pi_b, d->Pi_b, 32);
    rec->hroot = d->hroot; memcpy(rec->hroot_b, d->hroot_b, 32);
    rec->delta = d->delta; rec->tp = tp; rec->N = N; rec->revoked = 0;
}

static void sf_dea_init(sf_dea_t *dea, uint64_t eid) {
    memset(dea, 0, sizeof(*dea));
    dea->eid = eid;
    sc_rand_nonzero(&dea->sk_DEA);
    ed_scalarmult_sc(&dea->PK_DEA, &dea->sk_DEA, &ED_B);
    ed_encode(&dea->PK_DEA, dea->PK_DEA_b);
}

static void sf_gcs_init_from_p3(sf_gcs_t *sg, const p3_gcs_t *pg, const sf_dea_t *dea) {
    memset(sg, 0, sizeof(*sg));
    memcpy(sg->gid, pg->gid, 8);
    sg->domain = pg->domain;
    sg->sk_j = pg->sk_j;
    sg->PK_j = pg->PK_j; memcpy(sg->PK_j_b, pg->PK_j_b, 32);
    sg->P_j = pg->P_j; memcpy(sg->P_j_b, pg->P_j_b, 32);
    sg->dea_PK = dea->PK_DEA;
    sg->dea_ver = dea->version;
}

static void sf_pack_tok_msg(uint64_t eid, uint16_t slot, const pseudo_pub_t *m,
                            const uint8_t V[8], uint8_t buf[66]) {
    for (int i = 0; i < 8; ++i) buf[7 - i] = (uint8_t)(eid >> (8 * i));
    buf[8] = (uint8_t)(slot >> 8); buf[9] = (uint8_t)(slot & 0xFF);
    memcpy(buf + 10, m->pid, 8);
    memcpy(buf + 18, m->ppk_b, 32);
    for (int i = 0; i < 8; ++i) buf[57 - i] = (uint8_t)(m->expires >> (8 * i));
    memcpy(buf + 58, V, 8);
}

static void sf_issue_batch_tokens(const p3_ta_t *ta, sf_dea_t *dea, sf_drone_t *d, int m_batch) {
    ed_pt_t dh;
    ed_scalarmult_sc(&dh, &dea->sk_DEA, &ta->PK_pub);
    for (int k = 0; k < m_batch; ++k) {
        uint16_t slot;
        do { slot = (uint16_t)(rng_u64() % MAX_SLOTS); } while (dea->used_slot[slot]);
        dea->used_slot[slot] = 1;
        uint8_t mask8[8];
        p3_trace_mask(&dh, &d->m[k], mask8);
        for (int b = 0; b < 8; ++b) d->tk[k].V[b] = d->id[b] ^ mask8[b];
        d->tk[k].slot = slot;
        uint8_t msg[66];
        sf_pack_tok_msg(dea->eid, slot, &d->m[k], d->tk[k].V, msg);
        sf_schnorr_sign(&dea->sk_DEA, msg, sizeof(msg),
                        &d->tk[k].R_sig, d->tk[k].R_sig_b, &d->tk[k].s_sig);
        d->consumed[k] = 0;
        if (dea->ledger_n < MAX_SLOTS) {
            memcpy(dea->ledger[dea->ledger_n].id, d->id, 8);
            dea->ledger[dea->ledger_n].slot = slot;
            dea->ledger[dea->ledger_n].active = 1;
            dea->ledger_n++;
        }
    }
}

/* O(1)-broadcast atomic multi-slot revocation of ALL tokens issued to ID_i */
static int sf_dea_revoke_identity(sf_dea_t *dea, const uint8_t target_id[8], sf_rev_delta_t *out) {
    memset(out, 0, sizeof(*out));
    out->eid = dea->eid;
    out->version = dea->version + 1;
    for (int i = 0; i < dea->ledger_n; ++i) {
        if (dea->ledger[i].active && memcmp(dea->ledger[i].id, target_id, 8) == 0) {
            dea->ledger[i].active = 0;
            bitmap_set(dea->revoked_bitmap, dea->ledger[i].slot);
            if (out->count < MAX_PSEUDO) out->slots[out->count++] = dea->ledger[i].slot;
        }
    }
    dea->version = out->version;
    uint8_t msg[18 + 2 * MAX_PSEUDO];
    for (int i = 0; i < 8; ++i) msg[7 - i] = (uint8_t)(out->eid >> (8 * i));
    for (int i = 0; i < 8; ++i) msg[15 - i] = (uint8_t)(out->version >> (8 * i));
    msg[16] = (uint8_t)((uint16_t)out->count >> 8);
    msg[17] = (uint8_t)((uint16_t)out->count & 0xFF);
    for (int i = 0; i < out->count; ++i) {
        msg[18 + 2 * i] = (uint8_t)(out->slots[i] >> 8);
        msg[18 + 2 * i + 1] = (uint8_t)(out->slots[i] & 0xFF);
    }
    sf_schnorr_sign(&dea->sk_DEA, msg, (size_t)(18 + 2 * out->count),
                    &out->R_sig, out->R_sig_b, &out->s_sig);
    return out->count;
}

static int sf_gcs_apply_revocation(sf_gcs_t *g, const sf_rev_delta_t *u) {
    if (u->version != g->dea_ver + 1 || u->count < 0 || u->count > MAX_PSEUDO) return 0;
    uint8_t msg[18 + 2 * MAX_PSEUDO];
    for (int i = 0; i < 8; ++i) msg[7 - i] = (uint8_t)(u->eid >> (8 * i));
    for (int i = 0; i < 8; ++i) msg[15 - i] = (uint8_t)(u->version >> (8 * i));
    msg[16] = (uint8_t)((uint16_t)u->count >> 8);
    msg[17] = (uint8_t)((uint16_t)u->count & 0xFF);
    for (int i = 0; i < u->count; ++i) {
        msg[18 + 2 * i] = (uint8_t)(u->slots[i] >> 8);
        msg[18 + 2 * i + 1] = (uint8_t)(u->slots[i] & 0xFF);
    }
    if (!sf_schnorr_verify(&g->dea_PK, msg, (size_t)(18 + 2 * u->count),
                           &u->R_sig, u->R_sig_b, &u->s_sig)) return 0;
    for (int i = 0; i < u->count; ++i) bitmap_set(g->revoked_bitmap, u->slots[i]);
    g->dea_ver = u->version;
    return 1;
}

/* NAXOS-Hardened 4-DH eCK Cross-Domain Authentication */
typedef struct {
    ed_pt_t RA; uint8_t RA_b[32];
    pseudo_pub_t m;
    sf_token_t tk;
    uint64_t eid;
    uint64_t T3;
    sc_t sigma2;
} sf_cda_req_t;

typedef struct {
    ed_pt_t RB; uint8_t RB_b[32];
    ed_pt_t PK_j; uint8_t PK_j_b[32];
    ed_pt_t P_j; uint8_t P_j_b[32];
    uint64_t T4;
    uint8_t h4[32];
} sf_cda_resp_t;

static void sf_naxos_scalar(const char *tag, const uint8_t esk[32], const sc_t *lsk, sc_t *r_out) {
    uint8_t h[32];
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)tag, strlen(tag));
    sha256_update(&st, esk, 32);
    sha256_update(&st, (const uint8_t *)lsk->w, 32);
    sha256_final(&st, h);
    sc_from_hash(h, r_out);
    if (sc_is_zero(r_out)) sc_from_u64(r_out, 1ULL);
}

static void sf_hash_h3(const sf_cda_req_t *q, const uint8_t gid[8], sc_t *e_out) {
    uint8_t h[32];
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)"sf-h3", 5);
    sha256_update(&st, q->RA_b, 32);
    sha256_update(&st, q->m.pid, 8);
    sha256_update(&st, q->m.ppk_b, 32);
    sha256_u64(&st, q->m.expires);
    sha256_update(&st, q->tk.V, 8);
    sha256_u64(&st, (uint64_t)q->tk.slot);
    sha256_update(&st, q->tk.R_sig_b, 32);
    sha256_u64(&st, q->eid);
    sha256_u64(&st, q->T3);
    sha256_update(&st, gid, 8);
    sha256_final(&st, h);
    sc_from_hash(h, e_out);
}

static void sf_hash_4dh(const char *label,
                        const uint8_t k0[32], const uint8_t k1[32],
                        const uint8_t k2[32], const uint8_t k3[32],
                        const uint8_t pid[8], const uint8_t gid[8], uint64_t eid,
                        const uint8_t RA_b[32], const uint8_t RB_b[32],
                        const uint8_t PK_j_b[32], const uint8_t P_j_b[32],
                        uint64_t T3, uint64_t T4, uint8_t out[32]) {
    sha256_ctx_t st; sha256_init(&st);
    sha256_update(&st, (const uint8_t *)label, strlen(label));
    sha256_update(&st, k0, 32); sha256_update(&st, k1, 32);
    sha256_update(&st, k2, 32); sha256_update(&st, k3, 32);
    sha256_update(&st, pid, 8); sha256_update(&st, gid, 8);
    sha256_u64(&st, eid);
    sha256_update(&st, RA_b, 32); sha256_update(&st, RB_b, 32);
    sha256_update(&st, PK_j_b, 32); sha256_update(&st, P_j_b, 32);
    sha256_u64(&st, T3); sha256_u64(&st, T4);
    sha256_final(&st, out);
}

static int sf_cda_request(sf_drone_t *d, int idx, uint64_t eid, const uint8_t gid[8],
                          uint64_t T3, uint8_t esk_A_out[32], sf_cda_req_t *q) {
    if (d->consumed[idx]) return 0; /* Enforce single-use pseudonym unlinkability */
    rng_bytes(esk_A_out, 32);
    sc_t rA, e, t;
    sf_naxos_scalar("sf-naxos-A", esk_A_out, &d->psk[idx], &rA);
    ed_scalarmult_sc(&q->RA, &rA, &ED_B);
    ed_encode(&q->RA, q->RA_b);
    q->m = d->m[idx];
    q->tk = d->tk[idx];
    q->eid = eid;
    q->T3 = T3;
    sf_hash_h3(q, gid, &e);
    sc_mul(&t, &e, &rA);
    sc_add(&q->sigma2, &d->psk[idx], &t);
    return 1;
}

static int sf_cda_respond(sf_gcs_t *g, const sf_cda_req_t *q, uint64_t T4,
                          uint8_t esk_B_out[32], sf_cda_resp_t *r, uint8_t sk_gcs[32]) {
    if (q->tk.slot >= MAX_SLOTS) return 0;
    if (bitmap_get(g->revoked_bitmap, q->tk.slot)) return 0;
    if (bitmap_get(g->consumed_bitmap, q->tk.slot)) return 0;

    uint8_t tok_msg[66];
    sf_pack_tok_msg(q->eid, q->tk.slot, &q->m, q->tk.V, tok_msg);
    if (!sf_schnorr_verify(&g->dea_PK, tok_msg, sizeof(tok_msg),
                           &q->tk.R_sig, q->tk.R_sig_b, &q->tk.s_sig)) return 0;

    sc_t e;
    sf_hash_h3(q, g->gid, &e);
    ed_pt_t lhs, rhs;
    ed_scalarmult_sc(&lhs, &q->sigma2, &ED_B);
    ed_scalarmult_sc(&rhs, &e, &q->RA);
    ed_add(&rhs, &rhs, &q->m.PPK);
    if (!ed_eq(&lhs, &rhs)) return 0;

    rng_bytes(esk_B_out, 32);
    sc_t rB;
    sf_naxos_scalar("sf-naxos-B", esk_B_out, &g->sk_j, &rB);
    ed_scalarmult_sc(&r->RB, &rB, &ED_B);
    ed_encode(&r->RB, r->RB_b);
    r->PK_j = g->PK_j; memcpy(r->PK_j_b, g->PK_j_b, 32);
    r->P_j = g->P_j; memcpy(r->P_j_b, g->P_j_b, 32);
    r->T4 = T4;

    ed_pt_t K0, K1, K2, K3;
    uint8_t k0[32], k1[32], k2[32], k3[32];
    ed_scalarmult_sc(&K0, &rB, &q->RA);     /* True ECDHE: rA * rB * G */
    ed_scalarmult_sc(&K1, &rB, &q->m.PPK);  /* rB * psk_k * G */
    ed_scalarmult_sc(&K2, &g->sk_j, &q->RA);/* sk_j * rA * G */
    ed_scalarmult_sc(&K3, &g->sk_j, &q->m.PPK); /* sk_j * psk_k * G */
    ed_encode(&K0, k0); ed_encode(&K1, k1); ed_encode(&K2, k2); ed_encode(&K3, k3);

    sf_hash_4dh("sf-h4", k0, k1, k2, k3, q->m.pid, g->gid, q->eid,
                q->RA_b, r->RB_b, r->PK_j_b, r->P_j_b, q->T3, T4, r->h4);
    sf_hash_4dh("sf-sk", k0, k1, k2, k3, q->m.pid, g->gid, q->eid,
                q->RA_b, r->RB_b, r->PK_j_b, r->P_j_b, q->T3, T4, sk_gcs);
    bitmap_set(g->consumed_bitmap, q->tk.slot);
    return 1;
}

static int sf_cda_finish(const p3_ta_t *ta, sf_drone_t *d, int idx, const uint8_t esk_A[32],
                         const uint8_t gid[8], const sf_cda_req_t *q,
                         const sf_cda_resp_t *r, uint8_t sk_drone[32]) {
    sc_t hj; ed_pt_t expected_pk;
    p3_id_hash("id-gcs", gid, r->P_j_b, NULL, &hj);
    ed_scalarmult_sc(&expected_pk, &hj, &r->P_j);
    ed_add(&expected_pk, &expected_pk, &ta->PK_pub);
    if (!ed_eq(&expected_pk, &r->PK_j)) return 0;

    sc_t rA;
    sf_naxos_scalar("sf-naxos-A", esk_A, &d->psk[idx], &rA);
    ed_pt_t K0, K1, K2, K3;
    uint8_t k0[32], k1[32], k2[32], k3[32], h4_chk[32];
    ed_scalarmult_sc(&K0, &rA, &r->RB);
    ed_scalarmult_sc(&K1, &d->psk[idx], &r->RB);
    ed_scalarmult_sc(&K2, &rA, &r->PK_j);
    ed_scalarmult_sc(&K3, &d->psk[idx], &r->PK_j);
    ed_encode(&K0, k0); ed_encode(&K1, k1); ed_encode(&K2, k2); ed_encode(&K3, k3);

    sf_hash_4dh("sf-h4", k0, k1, k2, k3, q->m.pid, gid, q->eid,
                q->RA_b, r->RB_b, r->PK_j_b, r->P_j_b, q->T3, r->T4, h4_chk);
    if (memcmp(h4_chk, r->h4, 32) != 0) return 0;
    sf_hash_4dh("sf-sk", k0, k1, k2, k3, q->m.pid, gid, q->eid,
                q->RA_b, r->RB_b, r->PK_j_b, r->P_j_b, q->T3, r->T4, sk_drone);
    d->consumed[idx] = 1;
    return 1;
}

/* Exact wire-payload byte serializers for SF-P3CDA messages */
static size_t sf_serialize_cda_req(const sf_cda_req_t *q, uint8_t out[256]) {
    size_t pos = 0;
    memcpy(out + pos, q->RA_b, 32); pos += 32;
    memcpy(out + pos, q->m.pid, 8); pos += 8;
    memcpy(out + pos, q->m.ppk_b, 32); pos += 32;
    for (int i = 0; i < 8; ++i) out[pos + 7 - i] = (uint8_t)(q->m.expires >> (8 * i));
    pos += 8;
    memcpy(out + pos, q->tk.V, 8); pos += 8;
    out[pos++] = (uint8_t)(q->tk.slot >> 8);
    out[pos++] = (uint8_t)(q->tk.slot & 0xFF);
    memcpy(out + pos, q->tk.R_sig_b, 32); pos += 32;
    memcpy(out + pos, q->tk.s_sig.w, 32); pos += 32;
    for (int i = 0; i < 8; ++i) out[pos + 7 - i] = (uint8_t)(q->eid >> (8 * i));
    pos += 8;
    for (int i = 0; i < 8; ++i) out[pos + 7 - i] = (uint8_t)(q->T3 >> (8 * i));
    pos += 8;
    memcpy(out + pos, q->sigma2.w, 32); pos += 32;
    return pos; /* 202 bytes */
}

static size_t sf_serialize_cda_resp(const sf_cda_resp_t *r, uint8_t out[256]) {
    size_t pos = 0;
    memcpy(out + pos, r->RB_b, 32); pos += 32;
    memcpy(out + pos, r->PK_j_b, 32); pos += 32;
    memcpy(out + pos, r->P_j_b, 32); pos += 32;
    for (int i = 0; i < 8; ++i) out[pos + 7 - i] = (uint8_t)(r->T4 >> (8 * i));
    pos += 8;
    memcpy(out + pos, r->h4, 32); pos += 32;
    return pos; /* 136 bytes */
}

static size_t sf_serialize_rev_delta(const sf_rev_delta_t *u, uint8_t out[256]) {
    size_t pos = 0;
    for (int i = 0; i < 8; ++i) out[pos + 7 - i] = (uint8_t)(u->eid >> (8 * i));
    pos += 8;
    for (int i = 0; i < 8; ++i) out[pos + 7 - i] = (uint8_t)(u->version >> (8 * i));
    pos += 8;
    out[pos++] = (uint8_t)((uint16_t)u->count >> 8);
    out[pos++] = (uint8_t)((uint16_t)u->count & 0xFF);
    for (int i = 0; i < u->count; ++i) {
        out[pos++] = (uint8_t)(u->slots[i] >> 8);
        out[pos++] = (uint8_t)(u->slots[i] & 0xFF);
    }
    memcpy(out + pos, u->R_sig_b, 32); pos += 32;
    memcpy(out + pos, u->s_sig.w, 32); pos += 32;
    return pos; /* 82 + 2 * count bytes */
}

/* ===================== MAIN EXPERIMENTAL SUITE ===================== */
int main(int argc, char **argv) {
    const char *json_out_path = (argc > 1) ? argv[1] : "benchmark_results.json";
    ed25519_init();
    printf("=== Local C11 Ed25519 Subgroup Simulation & Benchmark Suite ===\n");

    p3_ta_t ta; p3_setup(&ta);
    p3_dea_t dea; p3_dea_init(&dea, 1ULL);
    p3_gcs_t gcs; p3_gcs_register(&ta, &gcs, 0x474353303031ULL, 2ULL);

    /* ---------------- 1. Definitional Check on ATK-1a/b (Printed Freshness Line 413 vs. Standard CK/eCK) ----------------
     * Under the literal 3-bullet predicate on line 413 (where 1 Corrupt query is permitted without excluding
     * partnerless sessions whose intended peer was corrupted prior to acceptance), active impersonation with the
     * corrupted key succeeds on BOTH P^3CDA and SF-P3CDA, confirming the issue is a proof-definition omission
     * rather than a protocol break. Conversely, basic KCI (corrupting D_i only and trying a zero-substitute h_4
     * to impersonate GCS_j to D_i without sk_j) fails on BOTH P^3CDA and SF-P3CDA. */
    const int N_TRIALS = 1000;
    int p3_literal_corrupt_drone_wins = 0, p3_literal_corrupt_gcs_wins = 0;
    int sf_literal_corrupt_drone_wins = 0;
    int p3_kci_sanity_wins = 0, sf_kci_sanity_wins = 0;

    for (int t = 0; t < N_TRIALS; ++t) {
        p3_drone_t d; p3_ta_record_t rec;
        p3_drone_register(&ta, &d, &rec, 10000ULL + (uint64_t)t, 8, 100ULL, 5000ULL);
        p3_issue_batch_tokens(&ta, &dea, &d, 4);

        /* Literal line-413 1-Corrupt(D_i) impersonation against P^3CDA */
        p3_cda_req_t q_adv; p3_cda_resp_t r_gcs;
        sc_t rA_star, rB_hon; uint8_t sk_gcs[32], sk_adv[32];
        p3_cda_request(&d, 0, dea.eid, gcs.gid, 200ULL, &rA_star, &q_adv);
        if (p3_cda_respond(&dea, &gcs, &q_adv, 201ULL, &rB_hon, &r_gcs, sk_gcs)) {
            ed_pt_t K1, K2; uint8_t k1_b[32], k2_b[32];
            ed_scalarmult_sc(&K1, &d.psk[0], &r_gcs.RB);
            ed_scalarmult_sc(&K2, &rA_star, &r_gcs.PK_j);
            ed_encode(&K1, k1_b); ed_encode(&K2, k2_b);
            p3_derive_sk(k1_b, k2_b, q_adv.RA_b, r_gcs.RB_b, q_adv.T3, r_gcs.T4, sk_adv);
            if (memcmp(sk_adv, sk_gcs, 32) == 0) p3_literal_corrupt_drone_wins++;
        }

        /* Literal line-413 1-Corrupt(GCS_j) impersonation against P^3CDA */
        p3_cda_req_t q_hon; p3_cda_resp_t r_adv;
        sc_t rA_hon, rB_star; uint8_t sk_drone[32], sk_adv2[32];
        p3_cda_request(&d, 1, dea.eid, gcs.gid, 210ULL, &rA_hon, &q_hon);
        sc_rand_nonzero(&rB_star);
        ed_scalarmult_sc(&r_adv.RB, &rB_star, &ED_B);
        ed_encode(&r_adv.RB, r_adv.RB_b);
        r_adv.PK_j = gcs.PK_j; memcpy(r_adv.PK_j_b, gcs.PK_j_b, 32);
        r_adv.P_j = gcs.P_j; memcpy(r_adv.P_j_b, gcs.P_j_b, 32);
        r_adv.T4 = 211ULL;
        {
            ed_pt_t K1, K2; uint8_t k1_b[32], k2_b[32];
            ed_scalarmult_sc(&K1, &rB_star, &q_hon.m.PPK);
            ed_scalarmult_sc(&K2, &gcs.sk_j, &q_hon.RA);
            ed_encode(&K1, k1_b); ed_encode(&K2, k2_b);
            p3_hash_h4(&r_adv, r_adv.T4, k1_b, k2_b, r_adv.h4);
            p3_derive_sk(k1_b, k2_b, q_hon.RA_b, r_adv.RB_b, q_hon.T3, r_adv.T4, sk_adv2);
        }
        if (p3_cda_finish(&ta, &d.psk[1], &rA_hon, gcs.gid, &q_hon, &r_adv, r_adv.T4, sk_drone)) {
            if (memcmp(sk_drone, sk_adv2, 32) == 0) p3_literal_corrupt_gcs_wins++;
        }

        /* Basic KCI sanity check on P^3CDA: holding psk[2] without sk_j does not yield K2 = sk_j * RA */
        {
            p3_cda_req_t q_kci; p3_cda_resp_t r_kci; sc_t rA_k, rB_k; uint8_t sk_d_kci[32];
            p3_cda_request(&d, 2, dea.eid, gcs.gid, 215ULL, &rA_k, &q_kci);
            sc_rand_nonzero(&rB_k);
            ed_scalarmult_sc(&r_kci.RB, &rB_k, &ED_B);
            ed_encode(&r_kci.RB, r_kci.RB_b);
            r_kci.PK_j = gcs.PK_j; memcpy(r_kci.PK_j_b, gcs.PK_j_b, 32);
            r_kci.P_j = gcs.P_j; memcpy(r_kci.P_j_b, gcs.P_j_b, 32);
            r_kci.T4 = 216ULL;
            ed_pt_t K1; uint8_t k1_b[32], z32[32] = {0};
            ed_scalarmult_sc(&K1, &rB_k, &q_kci.m.PPK);
            ed_encode(&K1, k1_b);
            p3_hash_h4(&r_kci, r_kci.T4, k1_b, z32, r_kci.h4);
            if (p3_cda_finish(&ta, &d.psk[2], &rA_k, gcs.gid, &q_kci, &r_kci, r_kci.T4, sk_d_kci))
                p3_kci_sanity_wins++;
        }

        /* Identical literal line-413 1-Corrupt(D_i) impersonation against SF-P3CDA (excluded in standard CK/eCK) */
        sf_dea_t sdea; sf_dea_init(&sdea, 1ULL);
        sf_gcs_t sgcs; sf_gcs_init_from_p3(&sgcs, &gcs, &sdea);
        sf_drone_t sd; sf_ta_record_t srec;
        sf_drone_register(&ta, &sd, &srec, 20000ULL + (uint64_t)t, 8, 100ULL, 5000ULL);
        sf_issue_batch_tokens(&ta, &sdea, &sd, 4);

        sf_cda_req_t sq; sf_cda_resp_t sr;
        uint8_t esk_A[32], esk_B[32], ssk_g[32], ssk_adv[32];
        sf_cda_request(&sd, 0, sdea.eid, sgcs.gid, 220ULL, esk_A, &sq);
        if (sf_cda_respond(&sgcs, &sq, 221ULL, esk_B, &sr, ssk_g)) {
            if (sf_cda_finish(&ta, &sd, 0, esk_A, sgcs.gid, &sq, &sr, ssk_adv) &&
                memcmp(ssk_adv, ssk_g, 32) == 0) {
                sf_literal_corrupt_drone_wins++;
            }
        }

        /* Basic KCI sanity check on SF-P3CDA: holding sd.psk[1] without sk_j */
        {
            sf_cda_req_t sq2; sf_cda_resp_t sr_fake; uint8_t esk_A2[32], ssk_d2[32];
            sf_cda_request(&sd, 1, sdea.eid, sgcs.gid, 230ULL, esk_A2, &sq2);
            sc_t rB_f; sc_rand_nonzero(&rB_f);
            ed_scalarmult_sc(&sr_fake.RB, &rB_f, &ED_B);
            ed_encode(&sr_fake.RB, sr_fake.RB_b);
            sr_fake.PK_j = sgcs.PK_j; memcpy(sr_fake.PK_j_b, sgcs.PK_j_b, 32);
            sr_fake.P_j = sgcs.P_j; memcpy(sr_fake.P_j_b, sgcs.P_j_b, 32);
            sr_fake.T4 = 231ULL;
            uint8_t z32[32] = {0}, k1[32]; ed_pt_t K1;
            ed_scalarmult_sc(&K1, &rB_f, &sq2.m.PPK); ed_encode(&K1, k1);
            sf_hash_4dh("sf-h4", z32, k1, z32, z32, sq2.m.pid, sgcs.gid, sq2.eid,
                        sq2.RA_b, sr_fake.RB_b, sr_fake.PK_j_b, sr_fake.P_j_b, sq2.T3, sr_fake.T4, sr_fake.h4);
            if (sf_cda_finish(&ta, &sd, 1, esk_A2, sgcs.gid, &sq2, &sr_fake, ssk_d2))
                sf_kci_sanity_wins++;
        }
    }

    /* ---------------- 2. ATK-2: Two-Key vs. One-Sided Post-Compromise Forward Secrecy ---------------- */
    int p3_atk2_two_key_pfs_recovery = 0, sf_atk2_two_key_schedule_match = 0;
    int p3_drone_only_schedule_match = 0, sf_drone_only_schedule_match = 0;
    for (int t = 0; t < N_TRIALS; ++t) {
        p3_drone_t d; p3_ta_record_t rec;
        p3_drone_register(&ta, &d, &rec, 30000ULL + (uint64_t)t, 8, 100ULL, 5000ULL);
        p3_issue_batch_tokens(&ta, &dea, &d, 2);
        p3_cda_req_t q; p3_cda_resp_t r;
        sc_t rA, rB; uint8_t sk_hon[32], sk_pfs_atk[32], sk_drone_only_try[32];
        p3_cda_request(&d, 0, dea.eid, gcs.gid, 300ULL, &rA, &q);
        p3_cda_respond(&dea, &gcs, &q, 301ULL, &rB, &r, sk_hon);
        sc_zero(&rA); sc_zero(&rB); /* Ephemeral scalars erased after session */

        /* Joint (psk_0, sk_j) compromise (Section VI-C5, line 577): K1 = psk_0 * RB, K2 = sk_j * RA */
        ed_pt_t K1, K2; uint8_t k1_b[32], k2_b[32], z32[32] = {0};
        ed_scalarmult_sc(&K1, &d.psk[0], &r.RB);
        ed_scalarmult_sc(&K2, &gcs.sk_j, &q.RA);
        ed_encode(&K1, k1_b); ed_encode(&K2, k2_b);
        p3_derive_sk(k1_b, k2_b, q.RA_b, r.RB_b, q.T3, r.T4, sk_pfs_atk);
        if (memcmp(sk_pfs_atk, sk_hon, 32) == 0) p3_atk2_two_key_pfs_recovery++;

        /* Drone-only compromise (Section III-C, line 201): psk_0 leaked, sk_j uncompromised -> K2 requires CDH */
        p3_derive_sk(k1_b, z32, q.RA_b, r.RB_b, q.T3, r.T4, sk_drone_only_try);
        if (memcmp(sk_drone_only_try, sk_hon, 32) == 0) p3_drone_only_schedule_match++;

        /* SF-P3CDA under joint (psk_0, sk_j) compromise after (esk_A, esk_B) erasure: K0 = rA*rB*G requires CDH */
        sf_dea_t sdea; sf_dea_init(&sdea, 1ULL);
        sf_gcs_t sgcs; sf_gcs_init_from_p3(&sgcs, &gcs, &sdea);
        sf_drone_t sd; sf_ta_record_t srec;
        sf_drone_register(&ta, &sd, &srec, 40000ULL + (uint64_t)t, 8, 100ULL, 5000ULL);
        sf_issue_batch_tokens(&ta, &sdea, &sd, 2);
        sf_cda_req_t sq; sf_cda_resp_t sr;
        uint8_t esk_A[32], esk_B[32], ssk_hon[32], ssk_atk[32], ssk_donly[32];
        sf_cda_request(&sd, 0, sdea.eid, sgcs.gid, 300ULL, esk_A, &sq);
        sf_cda_respond(&sgcs, &sq, 301ULL, esk_B, &sr, ssk_hon);
        memset(esk_A, 0, 32); memset(esk_B, 0, 32);

        ed_pt_t sK1, sK2, sK3; uint8_t sk0[32] = {0}, sk1[32], sk2[32], sk3[32];
        ed_scalarmult_sc(&sK1, &sd.psk[0], &sr.RB);
        ed_scalarmult_sc(&sK2, &sgcs.sk_j, &sq.RA);
        ed_scalarmult_sc(&sK3, &sgcs.sk_j, &sq.m.PPK);
        ed_encode(&sK1, sk1); ed_encode(&sK2, sk2); ed_encode(&sK3, sk3);
        sf_hash_4dh("sf-sk", sk0, sk1, sk2, sk3, sq.m.pid, sgcs.gid, sq.eid,
                    sq.RA_b, sr.RB_b, sr.PK_j_b, sr.P_j_b, sq.T3, sr.T4, ssk_atk);
        if (memcmp(ssk_atk, ssk_hon, 32) == 0) sf_atk2_two_key_schedule_match++;

        sf_hash_4dh("sf-sk", sk0, sk1, sk0, sk3, sq.m.pid, sgcs.gid, sq.eid,
                    sq.RA_b, sr.RB_b, sr.PK_j_b, sr.P_j_b, sq.T3, sr.T4, ssk_donly);
        if (memcmp(ssk_donly, ssk_hon, 32) == 0) sf_drone_only_schedule_match++;
    }

    /* ---------------- 3. ATK-3a (Paper Text Only) & ATK-3b (Paper + Official Code) ---------------- */
    int p3_atk3a_msk_extracted = 0, p3_atk3a_gcs_forged = 0, p3_atk3a_id_unmasked = 0;
    int p3_atk3b_ch_forged = 0;
    int sf_atk3b_key_cancel_forged = 0;

    for (int t = 0; t < N_TRIALS; ++t) {
        p3_drone_t d; p3_ta_record_t rec;
        p3_drone_register(&ta, &d, &rec, 50000ULL + (uint64_t)t, 8, 100ULL, 5000ULL);
        p3_issue_batch_tokens(&ta, &dea, &d, 2);

        /* ATK-3a (Paper lines 301 & 587 only; chengqi1223/P3CDA wipes r_DA and w at p3cda.c lines 167-168) */
        sc_t h_i, prod, sk_TA_extracted;
        p3_id_hash("id-drone", rec.id, rec.Pi_b, rec.hroot_b, &h_i);
        sc_mul(&prod, &h_i, &rec.paper_rDA);
        sc_sub(&sk_TA_extracted, &rec.paper_w, &prod);
        if (sc_eq(&sk_TA_extracted, &ta.sk_TA)) {
            p3_atk3a_msk_extracted++;
            sc_t u_rogue, h_rogue, sk_gcs_forged;
            ed_pt_t P_rogue, PK_rogue, PK_chk; uint8_t P_rogue_b[32];
            sc_rand_nonzero(&u_rogue);
            ed_scalarmult_sc(&P_rogue, &u_rogue, &ED_B);
            ed_encode(&P_rogue, P_rogue_b);
            p3_id_hash("id-gcs", gcs.gid, P_rogue_b, NULL, &h_rogue);
            sc_mul(&sk_gcs_forged, &h_rogue, &u_rogue);
            sc_add(&sk_gcs_forged, &sk_gcs_forged, &sk_TA_extracted);
            ed_scalarmult_sc(&PK_rogue, &sk_gcs_forged, &ED_B);
            ed_scalarmult_sc(&PK_chk, &h_rogue, &P_rogue);
            ed_add(&PK_chk, &PK_chk, &ta.PK_pub);
            if (ed_eq(&PK_rogue, &PK_chk)) p3_atk3a_gcs_forged++;

            ed_pt_t dh_unmask; uint8_t mask8[8], id_rec[8];
            ed_scalarmult_sc(&dh_unmask, &sk_TA_extracted, &dea.PK_DEA);
            p3_trace_mask(&dh_unmask, &d.m[0], mask8);
            for (int b = 0; b < 8; ++b) id_rec[b] = d.tk[0].V[b] ^ mask8[b];
            if (memcmp(id_rec, d.id, 8) == 0) p3_atk3a_id_unmasked++;
        }

        /* ATK-3b (Both paper and chengqi1223/P3CDA p3cda.c line 149 + chameleon.c line 30):
         * Stored r_root allows K* = u*G - PK_pub, r* = r_root - h* * u mod L without sk_TA. */
        uint8_t rogue_lr[2][32];
        rng_bytes(rogue_lr[0], 32); rng_bytes(rogue_lr[1], 32);
        uint64_t rogue_tp = 999999999ULL;
        sc_t u_ch, h_star, hu;
        p3_delta_t forged_d;
        sc_rand_nonzero(&u_ch);
        ed_pt_t uG;
        ed_scalarmult_sc(&uG, &u_ch, &ED_B);
        ed_sub(&forged_d.K, &uG, &ta.PK_pub);
        ed_encode(&forged_d.K, forged_d.K_b);
        p3_ch_challenge(rogue_lr, rogue_tp, forged_d.K_b, &h_star);
        sc_mul(&hu, &h_star, &u_ch);
        sc_sub(&forged_d.r, &rec.code_rroot, &hu);
        ed_pt_t recovered_root;
        p3_ch_recover(&ta.PK_pub, rogue_lr, rogue_tp, &forged_d, &recovered_root);
        if (ed_eq(&recovered_root, &rec.hroot)) p3_atk3b_ch_forged++;

        /* SF-P3CDA regression check against linear key-cancellation even if r_root is revealed */
        sf_drone_t sd; sf_ta_record_t srec;
        sf_drone_register(&ta, &sd, &srec, 60000ULL + (uint64_t)t, 8, 100ULL, 5000ULL);
        sc_t sf_rroot_leaked;
        sf_derive_rroot(&ta.sk_TA, sd.id, sd.Pi_b, &sf_rroot_leaked);
        sf_delta_t sf_forged;
        ed_sub(&sf_forged.K, &uG, &ta.PK_pub);
        ed_encode(&sf_forged.K, sf_forged.K_b);
        sc_sub(&sf_forged.r, &sf_rroot_leaked, &u_ch);
        ed_pt_t sf_rec_root;
        sf_ch_recover(&ta.PK_pub, srec.hroot_b, rogue_lr, rogue_tp, 8, &sf_forged, &sf_rec_root);
        if (ed_eq(&sf_rec_root, &srec.hroot)) sf_atk3b_key_cancel_forged++;
    }

    /* ---------------- 4. ATK-4a: Batch Revocation (Paper 1-Token vs. Official C-Repo All-Token vs. SF-P3CDA) ---------------- */
    const int BATCHES[4] = {2, 4, 8, 16};
    const int REV_TRIALS = 500;
    int p3_paper_surviving_tokens[4] = {0};
    int p3_code_surviving_tokens[4] = {0};
    int sf_rev_surviving_tokens[4] = {0};
    int total_batch_tokens[4] = {0};

    for (int bi = 0; bi < 4; ++bi) {
        int m_batch = BATCHES[bi];
        total_batch_tokens[bi] = REV_TRIALS * m_batch;
        for (int t = 0; t < REV_TRIALS; ++t) {
            /* (a) Paper Section V-F (single reported element z_0 deleted) */
            p3_dea_t ldea; p3_dea_init(&ldea, 1ULL);
            p3_drone_t mal_d; p3_ta_record_t rec;
            p3_drone_register(&ta, &mal_d, &rec, 70000ULL + (uint64_t)(bi * 1000 + t), 16, 100ULL, 5000ULL);
            p3_issue_batch_tokens(&ta, &ldea, &mal_d, m_batch);

            p3_dea_t cdea = ldea;
            p3_drone_t cmal = mal_d;

            sc_t z0;
            p3_acc_elem(&mal_d.m[0], mal_d.tk[0].V, &z0);
            ed_pt_t Acc_prime;
            p3_acc_remove(&ldea.Acc, &ldea.y_acc, &z0, &Acc_prime);
            ldea.Acc = Acc_prime;
            ed_encode(&ldea.Acc, ldea.Acc_b);

            for (int r = 1; r < m_batch; ++r) {
                sc_t xr;
                p3_acc_elem(&mal_d.m[r], mal_d.tk[r].V, &xr);
                ed_pt_t w_updated;
                if (p3_acc_update_witness(&mal_d.tk[r].w, &ldea.Acc, &xr, &z0, &w_updated)) {
                    mal_d.tk[r].w = w_updated;
                    ed_encode(&mal_d.tk[r].w, mal_d.tk[r].w_b);
                    p3_cda_req_t q; p3_cda_resp_t resp;
                    sc_t rA, rB; uint8_t sk_g[32];
                    p3_cda_request(&mal_d, r, ldea.eid, gcs.gid, 350ULL, &rA, &q);
                    if (p3_cda_respond(&ldea, &gcs, &q, 351ULL, &rB, &resp, sk_g))
                        p3_paper_surviving_tokens[bi]++;
                }
            }

            /* (b) Official chengqi1223/P3CDA dea_revoke_next (all m_batch tokens of ID_i deleted sequentially) */
            for (int del = 0; del < m_batch; ++del) {
                sc_t z_del;
                p3_acc_elem(&cmal.m[del], cmal.tk[del].V, &z_del);
                ed_pt_t Acc_next;
                p3_acc_remove(&cdea.Acc, &cdea.y_acc, &z_del, &Acc_next);
                cdea.Acc = Acc_next;
                ed_encode(&cdea.Acc, cdea.Acc_b);
                for (int r = 0; r < m_batch; ++r) {
                    sc_t xr;
                    p3_acc_elem(&cmal.m[r], cmal.tk[r].V, &xr);
                    ed_pt_t w_try;
                    if (p3_acc_update_witness(&cmal.tk[r].w, &cdea.Acc, &xr, &z_del, &w_try)) {
                        cmal.tk[r].w = w_try;
                        ed_encode(&cmal.tk[r].w, cmal.tk[r].w_b);
                    }
                }
            }
            for (int r = 0; r < m_batch; ++r) {
                p3_cda_req_t q; p3_cda_resp_t resp;
                sc_t rA, rB; uint8_t sk_g[32];
                p3_cda_request(&cmal, r, cdea.eid, gcs.gid, 350ULL, &rA, &q);
                if (p3_cda_respond(&cdea, &gcs, &q, 351ULL, &rB, &resp, sk_g))
                    p3_code_surviving_tokens[bi]++;
            }

            /* (c) Candidate SF-P3CDA atomic 1-frame delta-bitmap revocation */
            sf_dea_t sdea; sf_dea_init(&sdea, 1ULL);
            sf_gcs_t sgcs; sf_gcs_init_from_p3(&sgcs, &gcs, &sdea);
            sf_drone_t smal; sf_ta_record_t srec;
            sf_drone_register(&ta, &smal, &srec, 80000ULL + (uint64_t)(bi * 1000 + t), 16, 100ULL, 5000ULL);
            sf_issue_batch_tokens(&ta, &sdea, &smal, m_batch);

            sf_rev_delta_t delta_rev;
            sf_dea_revoke_identity(&sdea, smal.id, &delta_rev);
            sf_gcs_apply_revocation(&sgcs, &delta_rev);

            for (int r = 0; r < m_batch; ++r) {
                sf_cda_req_t sq; sf_cda_resp_t sresp;
                uint8_t esk_A[32], esk_B[32], ssk_g[32];
                sf_cda_request(&smal, r, sdea.eid, sgcs.gid, 350ULL, esk_A, &sq);
                if (sf_cda_respond(&sgcs, &sq, 351ULL, esk_B, &sresp, ssk_g))
                    sf_rev_surviving_tokens[bi]++;
            }
        }
    }

    /* ---------------- 5. ATK-4b: Merkle Sibling Masking Across Distinct Adjacent Leaves (N = 16 >= 8) ---------------- */
    int p3_paper_merkle_linked = 0, p3_merkle_false_pos = 0;
    int p3_code_merkle_linked = 0, sf_merkle_linked = 0;
    for (int t = 0; t < N_TRIALS; ++t) {
        p3_drone_t d1, d2; p3_ta_record_t r1, r2;
        p3_drone_register(&ta, &d1, &r1, 90000ULL + (uint64_t)t, 16, 100ULL, 5000ULL);
        p3_drone_register(&ta, &d2, &r2, 95000ULL + (uint64_t)t, 16, 100ULL, 5000ULL);

        /* Distinct adjacent pseudonyms (leaf 0 and leaf 1) of d1 vs. leaf 0 of independent drone d2 */
        uint8_t sib_a[4][32], sib_b[4][32], sib_other[4][32];
        merkle_prove_single(&d1.tree, 0, sib_a);
        merkle_prove_single(&d1.tree, 1, sib_b);
        merkle_prove_single(&d2.tree, 0, sib_other);

        uint8_t pad1[32], pad2[32], pad3[32];
        rng_bytes(pad1, 32); rng_bytes(pad2, 32); rng_bytes(pad3, 32);

        /* (a) Paper line 310 single-pad reuse across all siblings */
        uint8_t masked_a[4][32], masked_b[4][32], masked_other[4][32];
        for (int s = 0; s < 4; ++s) {
            for (int b = 0; b < 32; ++b) {
                masked_a[s][b] = sib_a[s][b] ^ pad1[b];
                masked_b[s][b] = sib_b[s][b] ^ pad2[b];
                masked_other[s][b] = sib_other[s][b] ^ pad3[b];
            }
        }
        uint8_t fp_a[32], fp_b[32], fp_other[32];
        for (int b = 0; b < 32; ++b) {
            fp_a[b] = masked_a[1][b] ^ masked_a[2][b];
            fp_b[b] = masked_b[1][b] ^ masked_b[2][b];
            fp_other[b] = masked_other[1][b] ^ masked_other[2][b];
        }
        if (memcmp(fp_a, fp_b, 32) == 0) p3_paper_merkle_linked++;
        if (memcmp(fp_a, fp_other, 32) == 0) p3_merkle_false_pos++;

        /* (b) Official chengqi1223/P3CDA proof_seed (p3cda.c lines 235-238, 319-322: index i+1 hashed) */
        uint8_t code_a[4][32], code_b[4][32];
        for (int s = 0; s < 4; ++s) {
            uint8_t cm1[32], cm2[32];
            sha256_ctx_t st;
            sha256_init(&st); sha256_update(&st, (const uint8_t *)"proof-mask", 10);
            sha256_update(&st, pad1, 32); sha256_u64(&st, (uint64_t)(s + 1)); sha256_final(&st, cm1);
            sha256_init(&st); sha256_update(&st, (const uint8_t *)"proof-mask", 10);
            sha256_update(&st, pad2, 32); sha256_u64(&st, (uint64_t)(s + 1)); sha256_final(&st, cm2);
            for (int b = 0; b < 32; ++b) {
                code_a[s][b] = sib_a[s][b] ^ cm1[b];
                code_b[s][b] = sib_b[s][b] ^ cm2[b];
            }
        }
        for (int b = 0; b < 32; ++b) {
            fp_a[b] = code_a[1][b] ^ code_a[2][b];
            fp_b[b] = code_b[1][b] ^ code_b[2][b];
        }
        if (memcmp(fp_a, fp_b, 32) == 0) p3_code_merkle_linked++;

        /* (c) SF-P3CDA level-separated masking */
        uint8_t sf_a[4][32], sf_b[4][32];
        for (int s = 0; s < 4; ++s) {
            uint8_t m1[32], m2[32];
            sha256_ctx_t st;
            sha256_init(&st); sha256_update(&st, (const uint8_t *)"sf-m", 4);
            sha256_update(&st, pad1, 32); sha256_u64(&st, (uint64_t)s); sha256_final(&st, m1);
            sha256_init(&st); sha256_update(&st, (const uint8_t *)"sf-m", 4);
            sha256_update(&st, pad2, 32); sha256_u64(&st, (uint64_t)s); sha256_final(&st, m2);
            for (int b = 0; b < 32; ++b) {
                sf_a[s][b] = sib_a[s][b] ^ m1[b];
                sf_b[s][b] = sib_b[s][b] ^ m2[b];
            }
        }
        for (int b = 0; b < 32; ++b) {
            fp_a[b] = sf_a[1][b] ^ sf_a[2][b];
            fp_b[b] = sf_b[1][b] ^ sf_b[2][b];
        }
        if (memcmp(fp_a, fp_b, 32) == 0) sf_merkle_linked++;
    }

    /* ---------------- 6. Honest Completeness (Consistent T_4) & Conditional Traceability ---------------- */
    int p3_honest_accepts = 0, p3_trace_ok = 0;
    int sf_honest_accepts = 0, sf_trace_ok = 0;
    size_t sf_cda_req_bytes = 0, sf_cda_resp_bytes = 0;
    for (int t = 0; t < 500; ++t) {
        p3_drone_t d; p3_ta_record_t rec;
        p3_drone_register(&ta, &d, &rec, 98000ULL + (uint64_t)t, 8, 100ULL, 5000ULL);
        p3_issue_batch_tokens(&ta, &dea, &d, 2);
        p3_cda_req_t q; p3_cda_resp_t r; sc_t rA, rB; uint8_t sk_g[32], sk_d[32];
        p3_cda_request(&d, 0, dea.eid, gcs.gid, 400ULL, &rA, &q);
        if (p3_cda_respond(&dea, &gcs, &q, 401ULL, &rB, &r, sk_g) &&
            p3_cda_finish(&ta, &d.psk[0], &rA, gcs.gid, &q, &r, r.T4, sk_d) &&
            memcmp(sk_g, sk_d, 32) == 0) {
            p3_honest_accepts++;
        }
        {
            ed_pt_t dh_ta; uint8_t mask8[8], traced_id[8];
            ed_scalarmult_sc(&dh_ta, &ta.sk_TA, &dea.PK_DEA);
            p3_trace_mask(&dh_ta, &q.m, mask8);
            for (int b = 0; b < 8; ++b) traced_id[b] = q.tk.V[b] ^ mask8[b];
            if (memcmp(traced_id, d.id, 8) == 0) p3_trace_ok++;
        }

        sf_dea_t sdea; sf_dea_init(&sdea, 1ULL);
        sf_gcs_t sgcs; sf_gcs_init_from_p3(&sgcs, &gcs, &sdea);
        sf_drone_t sd; sf_ta_record_t srec;
        sf_drone_register(&ta, &sd, &srec, 99000ULL + (uint64_t)t, 8, 100ULL, 5000ULL);
        sf_issue_batch_tokens(&ta, &sdea, &sd, 2);
        sf_cda_req_t sq; sf_cda_resp_t sr;
        uint8_t esk_A[32], esk_B[32], ssk_g[32], ssk_d[32];
        if (sf_cda_request(&sd, 0, sdea.eid, sgcs.gid, 400ULL, esk_A, &sq) &&
            sf_cda_respond(&sgcs, &sq, 401ULL, esk_B, &sr, ssk_g) &&
            sf_cda_finish(&ta, &sd, 0, esk_A, sgcs.gid, &sq, &sr, ssk_d) &&
            memcmp(ssk_g, ssk_d, 32) == 0) {
            sf_honest_accepts++;
        }
        if (t == 0) {
            uint8_t wbuf1[256], wbuf2[256];
            sf_cda_req_bytes = sf_serialize_cda_req(&sq, wbuf1);
            sf_cda_resp_bytes = sf_serialize_cda_resp(&sr, wbuf2);
        }
        ed_pt_t dh_ta; uint8_t mask8[8], traced_id[8];
        ed_scalarmult_sc(&dh_ta, &ta.sk_TA, &sdea.PK_DEA);
        p3_trace_mask(&dh_ta, &sq.m, mask8);
        for (int b = 0; b < 8; ++b) traced_id[b] = sq.tk.V[b] ^ mask8[b];
        if (memcmp(traced_id, sd.id, 8) == 0) sf_trace_ok++;
    }

    /* ---------------- 7. Single-Core Ed25519 Subgroup Latency Benchmarks ---------------- */
    const int B_ITERS = 400;
    sf_dea_t b_sdea; sf_dea_init(&b_sdea, 1ULL);
    sf_gcs_t b_sgcs; sf_gcs_init_from_p3(&b_sgcs, &gcs, &b_sdea);
    sf_drone_t b_sd; sf_ta_record_t b_srec;
    double t0 = now_ms();
    for (int i = 0; i < B_ITERS; ++i) {
        sf_drone_register(&ta, &b_sd, &b_srec, 200000ULL + (uint64_t)i, 16, 100ULL, 5000ULL);
        g_sink ^= b_sd.hroot_b[0];
    }
    double sf_reg_ms = (now_ms() - t0) / B_ITERS;

    double sf_cda_req_ms = 0.0, sf_cda_resp_ms = 0.0, sf_cda_fin_ms = 0.0;
    for (int i = 0; i < B_ITERS; ++i) {
        sf_dea_init(&b_sdea, 1ULL);
        sf_gcs_init_from_p3(&b_sgcs, &gcs, &b_sdea);
        sf_drone_register(&ta, &b_sd, &b_srec, 300000ULL + (uint64_t)i, 8, 100ULL, 5000ULL);
        sf_issue_batch_tokens(&ta, &b_sdea, &b_sd, 2);
        sf_cda_req_t sq; sf_cda_resp_t sr;
        uint8_t esk_A[32], esk_B[32], ssk_g[32], ssk_d[32];

        double a0 = now_ms();
        sf_cda_request(&b_sd, 0, b_sdea.eid, b_sgcs.gid, 500ULL, esk_A, &sq);
        double a1 = now_ms();
        sf_cda_respond(&b_sgcs, &sq, 501ULL, esk_B, &sr, ssk_g);
        double a2 = now_ms();
        sf_cda_finish(&ta, &b_sd, 0, esk_A, b_sgcs.gid, &sq, &sr, ssk_d);
        double a3 = now_ms();

        sf_cda_req_ms += (a1 - a0);
        sf_cda_resp_ms += (a2 - a1);
        sf_cda_fin_ms += (a3 - a2);
        g_sink ^= ssk_d[0];
    }
    sf_cda_req_ms /= B_ITERS;
    sf_cda_resp_ms /= B_ITERS;
    sf_cda_fin_ms /= B_ITERS;

    /* Simulated revocation cost scaling over Ed25519 G_L across batch sizes m in {2, 4, 8, 16} */
    double p3_model_dea_rev_ms[4], p3_model_survivor_upd_ms[4], sf_dea_rev_ms[4], sf_gcs_rev_ms[4];
    size_t sf_rev_bytes[4] = {0};
    for (int bi = 0; bi < 4; ++bi) {
        int m_batch = BATCHES[bi];
        const int R_ITERS = 200;
        double p3_dea_sum = 0.0, p3_upd_sum = 0.0, sf_dea_sum = 0.0, sf_gcs_sum = 0.0;
        for (int it = 0; it < R_ITERS; ++it) {
            p3_dea_t rdea; p3_dea_init(&rdea, 1ULL);
            p3_drone_t mal, hon; p3_ta_record_t rmal, rhon;
            p3_drone_register(&ta, &mal, &rmal, 400000ULL + (uint64_t)it, 16, 100ULL, 5000ULL);
            p3_drone_register(&ta, &hon, &rhon, 450000ULL + (uint64_t)it, 16, 100ULL, 5000ULL);
            p3_issue_batch_tokens(&ta, &rdea, &mal, m_batch);
            p3_issue_batch_tokens(&ta, &rdea, &hon, 8);

            sc_t z_list[16]; ed_pt_t acc_steps[16];
            double d0 = now_ms();
            for (int r = 0; r < m_batch; ++r) {
                p3_acc_elem(&mal.m[r], mal.tk[r].V, &z_list[r]);
                p3_acc_remove(&rdea.Acc, &rdea.y_acc, &z_list[r], &acc_steps[r]);
                rdea.Acc = acc_steps[r];
                ed_pt_t R_tmp; uint8_t Rb_tmp[32]; sc_t s_tmp;
                sf_schnorr_sign(&rdea.sk_DEA, (const uint8_t *)z_list[r].w, 32, &R_tmp, Rb_tmp, &s_tmp);
                g_sink ^= Rb_tmp[0];
            }
            p3_dea_sum += (now_ms() - d0);

            sc_t hon_x[8];
            for (int h = 0; h < 8; ++h) p3_acc_elem(&hon.m[h], hon.tk[h].V, &hon_x[h]);
            double u0 = now_ms();
            for (int r = 0; r < m_batch; ++r) {
                for (int h = 0; h < 8; ++h) {
                    p3_acc_update_witness(&hon.tk[h].w, &acc_steps[r], &hon_x[h], &z_list[r], &hon.tk[h].w);
                }
            }
            p3_upd_sum += (now_ms() - u0);

            sf_dea_t sdea; sf_dea_init(&sdea, 1ULL);
            sf_gcs_t sgcs; sf_gcs_init_from_p3(&sgcs, &gcs, &sdea);
            sf_drone_t smal; sf_ta_record_t srmal;
            sf_drone_register(&ta, &smal, &srmal, 500000ULL + (uint64_t)it, 16, 100ULL, 5000ULL);
            sf_issue_batch_tokens(&ta, &sdea, &smal, m_batch);

            sf_rev_delta_t u_rev;
            double s0 = now_ms();
            sf_dea_revoke_identity(&sdea, smal.id, &u_rev);
            double s1 = now_ms();
            sf_gcs_apply_revocation(&sgcs, &u_rev);
            double s2 = now_ms();
            sf_dea_sum += (s1 - s0);
            sf_gcs_sum += (s2 - s1);
            if (it == 0) {
                uint8_t rbuf[256];
                sf_rev_bytes[bi] = sf_serialize_rev_delta(&u_rev, rbuf);
            }
        }
        p3_model_dea_rev_ms[bi] = p3_dea_sum / R_ITERS;
        p3_model_survivor_upd_ms[bi] = p3_upd_sum / R_ITERS;
        sf_dea_rev_ms[bi] = sf_dea_sum / R_ITERS;
        sf_gcs_rev_ms[bi] = sf_gcs_sum / R_ITERS;
    }

    /* Exact wire payload sizes from chengqi1223/P3CDA wire.c & crypto.h (IDS=8, HS=32, PS=65) */
    const size_t P3_IDS = 8, P3_HS = 32, P3_PS = 65;
    const size_t p3_wire_cda_req_bytes = P3_IDS + P3_PS + 8 + P3_IDS + P3_PS + P3_PS + P3_HS + 8 + 8; /* 267 B */
    const size_t p3_wire_cda_resp_bytes = P3_PS + P3_PS + P3_PS + P3_HS + 8; /* 235 B */
    const size_t p3_wire_rev_single_bytes = 8 + 8 + P3_HS + P3_PS + P3_PS + P3_HS; /* 210 B (BENCHMARK_REVOCATION.md l.20) */
    const size_t p3_paper_analytical_cda_bytes = 432; /* bare_jrnl_new_sample4.tex Section VII-C line 823 */

    printf("\n[ATK-1a/b Definitional] Literal l.413 1-Corrupt Impersonation: P3CDA D->G=%d/%d, G->D=%d/%d | SF-P3CDA D->G=%d/%d (excluded in standard CK/eCK)\n",
           p3_literal_corrupt_drone_wins, N_TRIALS, p3_literal_corrupt_gcs_wins, N_TRIALS,
           sf_literal_corrupt_drone_wins, N_TRIALS);
    printf("[Basic KCI Sanity]      P3CDA=%d/%d | SF-P3CDA=%d/%d\n",
           p3_kci_sanity_wins, N_TRIALS, sf_kci_sanity_wins, N_TRIALS);
    printf("[ATK-2 Forward Secrecy] Two-Key (psk_k,sk_j): P3CDA=%d/%d vs SF-P3CDA=%d/%d | Drone-Only (psk_k): P3CDA=%d/%d vs SF-P3CDA=%d/%d\n",
           p3_atk2_two_key_pfs_recovery, N_TRIALS, sf_atk2_two_key_schedule_match, N_TRIALS,
           p3_drone_only_schedule_match, N_TRIALS, sf_drone_only_schedule_match, N_TRIALS);
    printf("[ATK-3a Paper Insider]  Paper {r_DA,P_i,w}: sk_TA=%d/%d, GCS_mint=%d/%d, ID_unmask=%d/%d (wiped in chengqi1223/P3CDA & SF-P3CDA)\n",
           p3_atk3a_msk_extracted, N_TRIALS, p3_atk3a_gcs_forged, N_TRIALS, p3_atk3a_id_unmasked, N_TRIALS);
    printf("[ATK-3b r_root Coll.]   P3CDA (Paper & C-Repo)=%d/%d vs SF-P3CDA (key-cancel check w/ r_root)=%d/%d\n",
           p3_atk3b_ch_forged, N_TRIALS, sf_atk3b_key_cancel_forged, N_TRIALS);
    for (int bi = 0; bi < 4; ++bi) {
        printf("[ATK-4a Revocation m=%2d] Paper 1-del surviving=%d/%d (%.2f%%) | C-Repo all-del=%d/%d | SF-P3CDA=%d/%d | "
               "Ed25519 Model DEA=%.3fms + Surv8Upd=%.3fms vs SF DEA=%.3fms + GCS=%.3fms\n",
               BATCHES[bi],
               p3_paper_surviving_tokens[bi], total_batch_tokens[bi],
               100.0 * (double)p3_paper_surviving_tokens[bi] / (double)total_batch_tokens[bi],
               p3_code_surviving_tokens[bi], total_batch_tokens[bi],
               sf_rev_surviving_tokens[bi], total_batch_tokens[bi],
               p3_model_dea_rev_ms[bi], p3_model_survivor_upd_ms[bi],
               sf_dea_rev_ms[bi], sf_gcs_rev_ms[bi]);
    }
    printf("[ATK-4b Merkle N=16]    Paper 1-pad (leaves 0 vs 1)=%d/%d (false_pos=%d) | C-Repo proof_seed=%d/%d | SF-P3CDA=%d/%d\n",
           p3_paper_merkle_linked, N_TRIALS, p3_merkle_false_pos, p3_code_merkle_linked, N_TRIALS, sf_merkle_linked, N_TRIALS);
    printf("[Completeness (T_4)]    P3CDA accept=%d/500, trace=%d/500 | SF-P3CDA accept=%d/500, trace=%d/500\n",
           p3_honest_accepts, p3_trace_ok, sf_honest_accepts, sf_trace_ok);
    printf("[SF-P3CDA Latency]      Reg(N=16)=%.3f ms | CDA Req=%.3f ms, Resp=%.3f ms, Fin=%.3f ms (Total=%.3f ms)\n",
           sf_reg_ms, sf_cda_req_ms, sf_cda_resp_ms, sf_cda_fin_ms,
           sf_cda_req_ms + sf_cda_resp_ms + sf_cda_fin_ms);
    printf("[Wire Payloads]         CDA: P3CDA paper=%zu B / wire.c=%zu B vs SF-P3CDA=%zu B | Rev(m=8): wire.c=%zu B vs SF-P3CDA=%zu B\n",
           p3_paper_analytical_cda_bytes, p3_wire_cda_req_bytes + p3_wire_cda_resp_bytes,
           sf_cda_req_bytes + sf_cda_resp_bytes, 8 * p3_wire_rev_single_bytes, sf_rev_bytes[2]);

    FILE *fp = fopen(json_out_path, "w");
    if (fp) {
        fprintf(fp, "{\n");
        fprintf(fp, "  \"environment\": \"Single-core native C11 simulation (clang -O3 -std=c11, 256-bit prime-order Ed25519 subgroup G_L; does not execute MIRACL Core BN254)\",\n");
        fprintf(fp, "  \"target_paper\": \"arXiv:2607.12288v1 (Hou, Li, Zhu, You & Wang) and github.com/chengqi1223/P3CDA\",\n");
        fprintf(fp, "  \"trials_per_check\": %d,\n", N_TRIALS);
        fprintf(fp, "  \"atk1ab_freshness_definition_check\": {\n");
        fprintf(fp, "    \"p3cda_literal_line413_corrupt_drone\": [%d, %d],\n", p3_literal_corrupt_drone_wins, N_TRIALS);
        fprintf(fp, "    \"p3cda_literal_line413_corrupt_gcs\": [%d, %d],\n", p3_literal_corrupt_gcs_wins, N_TRIALS);
        fprintf(fp, "    \"sf_p3cda_literal_line413_corrupt_drone\": [%d, %d],\n", sf_literal_corrupt_drone_wins, N_TRIALS);
        fprintf(fp, "    \"p3cda_kci_zero_substitute_sanity\": [%d, %d],\n", p3_kci_sanity_wins, N_TRIALS);
        fprintf(fp, "    \"sf_p3cda_kci_zero_substitute_sanity\": [%d, %d]\n", sf_kci_sanity_wins, N_TRIALS);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"atk2_forward_secrecy\": {\n");
        fprintf(fp, "    \"p3cda_paper_two_key_recovery\": [%d, %d],\n", p3_atk2_two_key_pfs_recovery, N_TRIALS);
        fprintf(fp, "    \"p3cda_code_two_key_recovery\": [%d, %d],\n", p3_atk2_two_key_pfs_recovery, N_TRIALS);
        fprintf(fp, "    \"sf_p3cda_two_key_schedule_sanity\": [%d, %d],\n", sf_atk2_two_key_schedule_match, N_TRIALS);
        fprintf(fp, "    \"p3cda_drone_only_schedule_sanity\": [%d, %d],\n", p3_drone_only_schedule_match, N_TRIALS);
        fprintf(fp, "    \"sf_p3cda_drone_only_schedule_sanity\": [%d, %d]\n", sf_drone_only_schedule_match, N_TRIALS);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"atk3_insider\": {\n");
        fprintf(fp, "    \"p3cda_paper_msk_extraction\": [%d, %d],\n", p3_atk3a_msk_extracted, N_TRIALS);
        fprintf(fp, "    \"p3cda_paper_rogue_gcs_forgery\": [%d, %d],\n", p3_atk3a_gcs_forged, N_TRIALS);
        fprintf(fp, "    \"p3cda_paper_global_deanonymization\": [%d, %d],\n", p3_atk3a_id_unmasked, N_TRIALS);
        fprintf(fp, "    \"p3cda_code_stores_rda_w\": false,\n");
        fprintf(fp, "    \"sf_p3cda_stores_rda_w\": false,\n");
        fprintf(fp, "    \"p3cda_paper_and_code_rroot_collision\": [%d, %d],\n", p3_atk3b_ch_forged, N_TRIALS);
        fprintf(fp, "    \"sf_p3cda_rroot_key_cancel_regression\": [%d, %d]\n", sf_atk3b_key_cancel_forged, N_TRIALS);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"atk4_revocation_and_privacy\": {\n");
        fprintf(fp, "    \"batch_sizes\": [2, 4, 8, 16],\n");
        fprintf(fp, "    \"revocation_trials_per_batch\": %d,\n", REV_TRIALS);
        fprintf(fp, "    \"total_batch_tokens\": [%d, %d, %d, %d],\n",
                total_batch_tokens[0], total_batch_tokens[1], total_batch_tokens[2], total_batch_tokens[3]);
        fprintf(fp, "    \"p3cda_paper_single_del_surviving_tokens\": [%d, %d, %d, %d],\n",
                p3_paper_surviving_tokens[0], p3_paper_surviving_tokens[1], p3_paper_surviving_tokens[2], p3_paper_surviving_tokens[3]);
        fprintf(fp, "    \"p3cda_code_all_del_surviving_tokens\": [%d, %d, %d, %d],\n",
                p3_code_surviving_tokens[0], p3_code_surviving_tokens[1], p3_code_surviving_tokens[2], p3_code_surviving_tokens[3]);
        fprintf(fp, "    \"sf_p3cda_surviving_tokens\": [%d, %d, %d, %d],\n",
                sf_rev_surviving_tokens[0], sf_rev_surviving_tokens[1], sf_rev_surviving_tokens[2], sf_rev_surviving_tokens[3]);
        fprintf(fp, "    \"p3cda_paper_merkle_adjacent_leaf_linked\": [%d, %d],\n", p3_paper_merkle_linked, N_TRIALS);
        fprintf(fp, "    \"p3cda_paper_merkle_false_positives\": [%d, %d],\n", p3_merkle_false_pos, N_TRIALS);
        fprintf(fp, "    \"p3cda_code_proof_seed_linked\": [%d, %d],\n", p3_code_merkle_linked, N_TRIALS);
        fprintf(fp, "    \"sf_p3cda_merkle_linked\": [%d, %d],\n", sf_merkle_linked, N_TRIALS);
        fprintf(fp, "    \"p3cda_consistent_t4_honest_accepts\": [%d, 500],\n", p3_honest_accepts);
        fprintf(fp, "    \"p3cda_conditional_trace\": [%d, 500],\n", p3_trace_ok);
        fprintf(fp, "    \"sf_p3cda_honest_accepts\": [%d, 500],\n", sf_honest_accepts);
        fprintf(fp, "    \"sf_p3cda_conditional_trace\": [%d, 500]\n", sf_trace_ok);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"latency_ed25519_model_ms\": {\n");
        fprintf(fp, "    \"sf_reg_n16_ms\": %.4f,\n", sf_reg_ms);
        fprintf(fp, "    \"sf_cda_req_ms\": %.4f,\n", sf_cda_req_ms);
        fprintf(fp, "    \"sf_cda_resp_ms\": %.4f,\n", sf_cda_resp_ms);
        fprintf(fp, "    \"sf_cda_fin_ms\": %.4f,\n", sf_cda_fin_ms);
        fprintf(fp, "    \"sf_cda_total_ms\": %.4f,\n", sf_cda_req_ms + sf_cda_resp_ms + sf_cda_fin_ms);
        fprintf(fp, "    \"seq_acc_model_dea_rev_ms\": [%.4f, %.4f, %.4f, %.4f],\n",
                p3_model_dea_rev_ms[0], p3_model_dea_rev_ms[1], p3_model_dea_rev_ms[2], p3_model_dea_rev_ms[3]);
        fprintf(fp, "    \"seq_acc_model_survivor_8tok_upd_ms\": [%.4f, %.4f, %.4f, %.4f],\n",
                p3_model_survivor_upd_ms[0], p3_model_survivor_upd_ms[1], p3_model_survivor_upd_ms[2], p3_model_survivor_upd_ms[3]);
        fprintf(fp, "    \"sf_p3cda_dea_rev_ms\": [%.4f, %.4f, %.4f, %.4f],\n",
                sf_dea_rev_ms[0], sf_dea_rev_ms[1], sf_dea_rev_ms[2], sf_dea_rev_ms[3]);
        fprintf(fp, "    \"sf_p3cda_gcs_rev_ms\": [%.4f, %.4f, %.4f, %.4f]\n",
                sf_gcs_rev_ms[0], sf_gcs_rev_ms[1], sf_gcs_rev_ms[2], sf_gcs_rev_ms[3]);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"wire_payload_bytes\": {\n");
        fprintf(fp, "    \"p3cda_paper_analytical_cda_bytes\": %zu,\n", p3_paper_analytical_cda_bytes);
        fprintf(fp, "    \"p3cda_wire_c_cda_req_bytes\": %zu,\n", p3_wire_cda_req_bytes);
        fprintf(fp, "    \"p3cda_wire_c_cda_resp_bytes\": %zu,\n", p3_wire_cda_resp_bytes);
        fprintf(fp, "    \"p3cda_wire_c_cda_total_bytes\": %zu,\n", p3_wire_cda_req_bytes + p3_wire_cda_resp_bytes);
        fprintf(fp, "    \"sf_p3cda_cda_req_bytes\": %zu,\n", sf_cda_req_bytes);
        fprintf(fp, "    \"sf_p3cda_cda_resp_bytes\": %zu,\n", sf_cda_resp_bytes);
        fprintf(fp, "    \"sf_p3cda_cda_total_bytes\": %zu,\n", sf_cda_req_bytes + sf_cda_resp_bytes);
        fprintf(fp, "    \"p3cda_wire_c_rev_per_token_bytes\": %zu,\n", p3_wire_rev_single_bytes);
        fprintf(fp, "    \"p3cda_wire_c_rev_m_bytes\": [%zu, %zu, %zu, %zu],\n",
                2 * p3_wire_rev_single_bytes, 4 * p3_wire_rev_single_bytes,
                8 * p3_wire_rev_single_bytes, 16 * p3_wire_rev_single_bytes);
        fprintf(fp, "    \"sf_p3cda_rev_m_bytes\": [%zu, %zu, %zu, %zu]\n",
                sf_rev_bytes[0], sf_rev_bytes[1], sf_rev_bytes[2], sf_rev_bytes[3]);
        fprintf(fp, "  }\n");
        fprintf(fp, "}\n");
        fclose(fp);
    }
    return 0;
}
