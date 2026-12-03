// Exact 128-bit integer (I128) multi-GPU CUDA Chebyshev trace + diagonal V_n weighted-trace engine
// for Spin-1 Heisenberg + D*(S^z)^2 (Delta = 1, D = p_D / S_H, S_H even, n = 4..14)
// across ALL 4 dihedral D_4 seams:
//   seam=0: I    (S^z basis, real Z)
//   seam=1: Rz   (S^z basis, real Z)
//   seam=2: R4   (S^z basis, Gaussian integers Z[i])
//   seam=3: Rx   (Cartesian basis, 4 D_2-parity blocks, real Z)
//
// Computes BOTH Tr(exp(-b H)) (W1, W2) AND Tr(V_n exp(-b H)) (WV1, WV2) in ONE Chebyshev pass
// at 0% extra matvecs (host-weighted orbit multiplicity * v(rep) * ||y||^2).
// In-place v0 overwrite (zero v2 array), packed 32-bit CSR, active-k skip, 2^64 split-limb mul_shr64,
// bit-for-bit identical to scripts/chebyshev_enclose_c2_cpu.cpp.
//
// Compile:
//   nvcc -O3 -std=c++17 -arch=native -DBATCH_SIZE=32 scripts/chebyshev_enclose_c2_cuda.cu -o scripts/chebyshev_enclose_c2_cuda
//
// Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)

#include <cuda_runtime.h>
#include <algorithm>
#include <atomic>
#include <cctype>
#include <cerrno>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

#ifndef BATCH_SIZE
#define BATCH_SIZE 32
#endif

static_assert(BATCH_SIZE == 16 || BATCH_SIZE == 32, "BATCH_SIZE must be 16 or 32");

#define CUDA_CHECK(call) do { \
    cudaError_t err__ = (call); \
    if (err__ != cudaSuccess) { \
        std::fprintf(stderr, "CUDA error %s at %s:%d\n", cudaGetErrorString(err__), __FILE__, __LINE__); \
        std::exit(1); \
    } \
} while (0)

static constexpr uint32_t COL_MASK = (1u << 29) - 1u;

struct alignas(16) I128 {
    uint64_t lo;
    int64_t hi;
};

__host__ __device__ static inline I128 i128_zero() { return {0ULL, 0LL}; }

__host__ __device__ static inline I128 i128_shl_bits(int bits) {
    if (bits < 64) return {1ULL << bits, 0LL};
    return {0ULL, 1LL << (bits - 64)};
}

__device__ static inline I128 i128_add(I128 a, I128 b) {
    I128 r;
    asm("add.cc.u64 %0, %2, %3;\n\t"
        "addc.s64 %1, %4, %5;"
        : "=l"(r.lo), "=l"(r.hi)
        : "l"(a.lo), "l"(b.lo), "l"(a.hi), "l"(b.hi));
    return r;
}

__device__ static inline I128 i128_sub(I128 a, I128 b) {
    I128 r;
    asm("sub.cc.u64 %0, %2, %3;\n\t"
        "subc.s64 %1, %4, %5;"
        : "=l"(r.lo), "=l"(r.hi)
        : "l"(a.lo), "l"(b.lo), "l"(a.hi), "l"(b.hi));
    return r;
}

__device__ static inline I128 i128_neg(I128 a) {
    return i128_sub({0ULL, 0LL}, a);
}

__device__ static inline I128 i128_mul_i32(I128 a, int32_t d) {
    bool neg = false;
    I128 ua = a;
    if (ua.hi < 0) { ua = i128_neg(ua); neg = !neg; }
    uint64_t ud = (d < 0) ? (uint64_t)(-(int64_t)d) : (uint64_t)d;
    if (d < 0) neg = !neg;
    uint64_t p_lo = ua.lo * ud;
    uint64_t p_hi = __umul64hi(ua.lo, ud) + (uint64_t)ua.hi * ud;
    I128 r = {p_lo, (int64_t)p_hi};
    return neg ? i128_neg(r) : r;
}

__device__ static inline I128 i128_floor_div(I128 a, uint32_t d) {
    bool neg = (a.hi < 0);
    I128 ua = neg ? i128_neg(a) : a;
    uint64_t uhi = (uint64_t)ua.hi;
    uint64_t ulo = ua.lo;
    uint64_t q_hi = uhi / d;
    uint64_t r_hi = uhi % d;
    uint64_t t1 = (r_hi << 32) | (ulo >> 32);
    uint64_t q1 = t1 / d;
    uint64_t r1 = t1 % d;
    uint64_t t0 = (r1 << 32) | (ulo & 0xFFFFFFFFULL);
    uint64_t q0 = t0 / d;
    uint64_t rem = t0 % d;
    uint64_t q_lo = (q1 << 32) | q0;
    I128 q = {q_lo, (int64_t)q_hi};
    if (!neg) return q;
    q = i128_neg(q);
    if (rem != 0ULL) q = i128_sub(q, {1ULL, 0LL});
    return q;
}

__device__ static inline I128 i128_mul_shr64(uint64_t c, I128 v) {
    bool neg = (v.hi < 0);
    uint64_t uvh = neg ? (uint64_t)(-(v.hi + 1LL)) + 1ULL : (uint64_t)v.hi;
    I128 t1 = {c * uvh, (int64_t)__umul64hi(c, uvh)};
    if (neg) t1 = i128_neg(t1);
    uint64_t hi_lo = __umul64hi(c, v.lo);
    return i128_add(t1, {hi_lo, 0LL});
}

using u128 = __uint128_t;
struct U256 {
    uint64_t w[4] = {0, 0, 0, 0};
    void add_u256(const U256& o) {
        u128 c = 0;
        for (int i = 0; i < 4; ++i) { c += (u128)w[i] + o.w[i]; w[i] = (uint64_t)c; c >>= 64; }
    }
    void add_scaled_u256(uint64_t mult, const U256& o) {
        if (mult == 0) return;
        u128 c = 0;
        for (int i = 0; i < 4; ++i) {
            u128 p = (u128)mult * o.w[i];
            u128 s = (u128)w[i] + (uint64_t)p + (uint64_t)c;
            w[i] = (uint64_t)s;
            c = (p >> 64) + (c >> 64) + (s >> 64);
        }
    }
    std::string to_dec() const {
        uint64_t tmp[4] = {w[0], w[1], w[2], w[3]};
        std::string out;
        while (tmp[0] || tmp[1] || tmp[2] || tmp[3]) {
            u128 rem = 0;
            for (int i = 3; i >= 0; --i) {
                u128 cur = (rem << 64) | tmp[i];
                tmp[i] = (uint64_t)(cur / 1000000000ULL);
                rem = cur % 1000000000ULL;
            }
            char buf[16];
            if (tmp[0] || tmp[1] || tmp[2] || tmp[3])
                std::snprintf(buf, sizeof(buf), "%09llu", (unsigned long long)rem);
            else
                std::snprintf(buf, sizeof(buf), "%llu", (unsigned long long)rem);
            out = std::string(buf) + out;
        }
        return out.empty() ? "0" : out;
    }
};

struct alignas(32) DevU256 {
    uint64_t w[4];
};

__device__ static inline void dev_u256_add_sq(DevU256& dst, I128 x) {
    if (x.hi < 0) x = i128_neg(x);
    uint64_t a0 = x.lo, a1 = (uint64_t)x.hi;
    if ((a0 | a1) == 0ULL) return;
    uint64_t p00_lo = a0 * a0, p00_hi = __umul64hi(a0, a0);
    uint64_t p01_lo = a0 * a1, p01_hi = __umul64hi(a0, a1);
    uint64_t p11_lo = a1 * a1, p11_hi = __umul64hi(a1, a1);
    asm("add.cc.u64  %0, %0, %4;\n\t"
        "addc.cc.u64 %1, %1, %5;\n\t"
        "addc.cc.u64 %2, %2, %6;\n\t"
        "addc.u64    %3, %3, %7;"
        : "+l"(dst.w[0]), "+l"(dst.w[1]), "+l"(dst.w[2]), "+l"(dst.w[3])
        : "l"(p00_lo), "l"(p00_hi), "l"(p11_lo), "l"(p11_hi));
    asm("add.cc.u64  %0, %0, %3;\n\t"
        "addc.cc.u64 %1, %1, %4;\n\t"
        "addc.u64    %2, %2, 0;"
        : "+l"(dst.w[1]), "+l"(dst.w[2]), "+l"(dst.w[3])
        : "l"(p01_lo), "l"(p01_hi));
    asm("add.cc.u64  %0, %0, %3;\n\t"
        "addc.cc.u64 %1, %1, %4;\n\t"
        "addc.u64    %2, %2, 0;"
        : "+l"(dst.w[1]), "+l"(dst.w[2]), "+l"(dst.w[3])
        : "l"(p01_lo), "l"(p01_hi));
}

__device__ static inline void dev_u256_add(DevU256& dst, const DevU256& src) {
    asm("add.cc.u64  %0, %0, %4;\n\t"
        "addc.cc.u64 %1, %1, %5;\n\t"
        "addc.cc.u64 %2, %2, %6;\n\t"
        "addc.u64    %3, %3, %7;"
        : "+l"(dst.w[0]), "+l"(dst.w[1]), "+l"(dst.w[2]), "+l"(dst.w[3])
        : "l"(src.w[0]), "l"(src.w[1]), "l"(src.w[2]), "l"(src.w[3]));
}

__global__ void init_real_kernel(
    int B_act, const uint32_t* __restrict__ rep_rows,
    const int32_t* __restrict__ diag, const uint32_t* __restrict__ row_ptr,
    const uint32_t* __restrict__ col_packed,
    I128 Q, int32_t S_H, uint32_t div1,
    uint64_t c1_0, uint64_t c2_0, uint64_t c1_1, uint64_t c2_1,
    I128* __restrict__ v0, I128* __restrict__ v1,
    I128* __restrict__ y1, I128* __restrict__ y2)
{
    int b = threadIdx.x;
    if (b >= B_act) return;
    uint32_t r = rep_rows[b];
    size_t ridx = (size_t)r * BATCH_SIZE + (size_t)b;
    v0[ridx] = Q;
    if (c1_0) y1[ridx] = i128_mul_shr64(c1_0, Q);
    if (c2_0) y2[ridx] = i128_mul_shr64(c2_0, Q);

    I128 vd = i128_floor_div(i128_mul_i32(Q, diag[r]), div1);
    v1[ridx] = vd;
    if (c1_1) y1[ridx] = i128_add(y1[ridx], i128_mul_shr64(c1_1, vd));
    if (c2_1) y2[ridx] = i128_add(y2[ridx], i128_mul_shr64(c2_1, vd));

    I128 qS = i128_mul_i32(Q, S_H);
    I128 nqS = i128_neg(qS);
    for (uint32_t e = row_ptr[r]; e < row_ptr[r + 1]; ++e) {
        uint32_t packed = col_packed[e];
        uint32_t j = packed & COL_MASK;
        uint32_t ht = packed >> 29;
        I128 vj = i128_floor_div((ht == 1u) ? qS : nqS, div1);
        size_t jidx = (size_t)j * BATCH_SIZE + (size_t)b;
        v1[jidx] = vj;
        if (c1_1) y1[jidx] = i128_add(y1[jidx], i128_mul_shr64(c1_1, vj));
        if (c2_1) y2[jidx] = i128_add(y2[jidx], i128_mul_shr64(c2_1, vj));
    }
}

__global__ void step_real_kernel(
    uint32_t dim, int B_act, const int32_t* __restrict__ diag,
    const uint32_t* __restrict__ row_ptr, const uint32_t* __restrict__ col_packed,
    int32_t S_H, uint32_t div2, uint64_t ck1, uint64_t ck2,
    I128* __restrict__ v0, const I128* __restrict__ v1,
    I128* __restrict__ y1, I128* __restrict__ y2)
{
    size_t tid = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    uint32_t i = (uint32_t)(tid / BATCH_SIZE);
    int lane = (int)(tid & (BATCH_SIZE - 1));
    if (i >= dim || lane >= B_act) return;
    size_t idx = (size_t)i * BATCH_SIZE + (size_t)lane;

    I128 hop = i128_zero();
    uint32_t start = row_ptr[i], end = row_ptr[i + 1];
    for (uint32_t e = start; e < end; ++e) {
        uint32_t packed = col_packed[e];
        uint32_t j = packed & COL_MASK;
        uint32_t ht = packed >> 29;
        I128 vj = v1[(size_t)j * BATCH_SIZE + (size_t)lane];
        hop = (ht == 1u) ? i128_add(hop, vj) : i128_sub(hop, vj);
    }
    I128 acc = i128_add(i128_mul_i32(v1[idx], diag[i]), i128_mul_i32(hop, S_H));
    I128 nv = i128_sub(i128_floor_div(acc, div2), v0[idx]);
    v0[idx] = nv;  // in-place v0 overwrite!
    if (ck1) y1[idx] = i128_add(y1[idx], i128_mul_shr64(ck1, nv));
    if (ck2) y2[idx] = i128_add(y2[idx], i128_mul_shr64(ck2, nv));
}

__global__ void init_complex_kernel(
    int B_act, const uint32_t* __restrict__ rep_rows,
    const int32_t* __restrict__ diag, const uint32_t* __restrict__ row_ptr,
    const uint32_t* __restrict__ col_packed,
    I128 Q, int32_t S_H, uint32_t div1,
    uint64_t c1_0, uint64_t c2_0, uint64_t c1_1, uint64_t c2_1,
    I128* __restrict__ v0r, I128* __restrict__ v1r, I128* __restrict__ v1i,
    I128* __restrict__ y1r, I128* __restrict__ y1i,
    I128* __restrict__ y2r, I128* __restrict__ y2i)
{
    int b = threadIdx.x;
    if (b >= B_act) return;
    uint32_t r = rep_rows[b];
    size_t ridx = (size_t)r * BATCH_SIZE + (size_t)b;
    v0r[ridx] = Q;
    if (c1_0) y1r[ridx] = i128_mul_shr64(c1_0, Q);
    if (c2_0) y2r[ridx] = i128_mul_shr64(c2_0, Q);

    I128 vd = i128_floor_div(i128_mul_i32(Q, diag[r]), div1);
    v1r[ridx] = vd;
    if (c1_1) y1r[ridx] = i128_add(y1r[ridx], i128_mul_shr64(c1_1, vd));
    if (c2_1) y2r[ridx] = i128_add(y2r[ridx], i128_mul_shr64(c2_1, vd));

    I128 qS = i128_mul_i32(Q, S_H);
    I128 nqS = i128_neg(qS);
    for (uint32_t e = row_ptr[r]; e < row_ptr[r + 1]; ++e) {
        uint32_t packed = col_packed[e];
        uint32_t j = packed & COL_MASK;
        uint32_t ht = packed >> 29;
        I128 jr = i128_zero(), ji = i128_zero();
        if (ht == 0u) jr = i128_floor_div(nqS, div1);
        else if (ht == 2u) ji = i128_floor_div(nqS, div1);
        else if (ht == 3u) ji = i128_floor_div(qS, div1);
        size_t jidx = (size_t)j * BATCH_SIZE + (size_t)b;
        v1r[jidx] = jr;
        v1i[jidx] = ji;
        if (c1_1) {
            y1r[jidx] = i128_add(y1r[jidx], i128_mul_shr64(c1_1, jr));
            y1i[jidx] = i128_add(y1i[jidx], i128_mul_shr64(c1_1, ji));
        }
        if (c2_1) {
            y2r[jidx] = i128_add(y2r[jidx], i128_mul_shr64(c2_1, jr));
            y2i[jidx] = i128_add(y2i[jidx], i128_mul_shr64(c2_1, ji));
        }
    }
}

__global__ void step_complex_kernel(
    uint32_t dim, int B_act, const int32_t* __restrict__ diag,
    const uint32_t* __restrict__ row_ptr, const uint32_t* __restrict__ col_packed,
    int32_t S_H, uint32_t div2, uint64_t ck1, uint64_t ck2,
    I128* __restrict__ v0r, I128* __restrict__ v0i,
    const I128* __restrict__ v1r, const I128* __restrict__ v1i,
    I128* __restrict__ y1r, I128* __restrict__ y1i,
    I128* __restrict__ y2r, I128* __restrict__ y2i)
{
    size_t tid = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    uint32_t i = (uint32_t)(tid / BATCH_SIZE);
    int lane = (int)(tid & (BATCH_SIZE - 1));
    if (i >= dim || lane >= B_act) return;
    size_t idx = (size_t)i * BATCH_SIZE + (size_t)lane;

    I128 hr = i128_zero(), hi = i128_zero();
    uint32_t start = row_ptr[i], end = row_ptr[i + 1];
    for (uint32_t e = start; e < end; ++e) {
        uint32_t packed = col_packed[e];
        uint32_t j = packed & COL_MASK;
        uint32_t ht = packed >> 29;
        size_t jidx = (size_t)j * BATCH_SIZE + (size_t)lane;
        I128 xr = v1r[jidx], xi = v1i[jidx];
        if (ht == 0u) {
            hr = i128_sub(hr, xr);
            hi = i128_sub(hi, xi);
        } else if (ht == 2u) {
            hr = i128_sub(hr, xi);
            hi = i128_add(hi, xr);
        } else {
            hr = i128_add(hr, xi);
            hi = i128_sub(hi, xr);
        }
    }
    int32_t di = diag[i];
    I128 ar = i128_add(i128_mul_i32(v1r[idx], di), i128_mul_i32(hr, S_H));
    I128 ai = i128_add(i128_mul_i32(v1i[idx], di), i128_mul_i32(hi, S_H));
    I128 nvr = i128_sub(i128_floor_div(ar, div2), v0r[idx]);
    I128 nvi = i128_sub(i128_floor_div(ai, div2), v0i[idx]);
    v0r[idx] = nvr;
    v0i[idx] = nvi;
    if (ck1) {
        y1r[idx] = i128_add(y1r[idx], i128_mul_shr64(ck1, nvr));
        y1i[idx] = i128_add(y1i[idx], i128_mul_shr64(ck1, nvi));
    }
    if (ck2) {
        y2r[idx] = i128_add(y2r[idx], i128_mul_shr64(ck2, nvr));
        y2i[idx] = i128_add(y2i[idx], i128_mul_shr64(ck2, nvi));
    }
}

__global__ void norm_reduce_kernel(
    uint32_t dim, int is_complex,
    const I128* __restrict__ y1r, const I128* __restrict__ y1i,
    const I128* __restrict__ y2r, const I128* __restrict__ y2i,
    DevU256* __restrict__ out1, DevU256* __restrict__ out2)
{
    int b = blockIdx.x;
    int t = threadIdx.x;
    DevU256 s1 = {{0, 0, 0, 0}}, s2 = {{0, 0, 0, 0}};
    if (!is_complex) {
        for (uint32_t i = (uint32_t)t; i < dim; i += blockDim.x) {
            size_t idx = (size_t)i * BATCH_SIZE + (size_t)b;
            dev_u256_add_sq(s1, y1r[idx]);
            dev_u256_add_sq(s2, y2r[idx]);
        }
    } else {
        for (uint32_t i = (uint32_t)t; i < dim; i += blockDim.x) {
            size_t idx = (size_t)i * BATCH_SIZE + (size_t)b;
            dev_u256_add_sq(s1, y1r[idx]); dev_u256_add_sq(s1, y1i[idx]);
            dev_u256_add_sq(s2, y2r[idx]); dev_u256_add_sq(s2, y2i[idx]);
        }
    }
    __shared__ DevU256 sh1[256], sh2[256];
    sh1[t] = s1; sh2[t] = s2;
    __syncthreads();
    for (int stride = 128; stride > 0; stride >>= 1) {
        if (t < stride) {
            dev_u256_add(sh1[t], sh1[t + stride]);
            dev_u256_add(sh2[t], sh2[t + stride]);
        }
        __syncthreads();
    }
    if (t == 0) {
        out1[b] = sh1[0];
        out2[b] = sh2[0];
    }
}

struct RepEntry {
    uint32_t row;
    uint32_t mult;
    uint32_t v_int;
};

struct BlockData {
    int id = 0;
    uint32_t dim = 0;
    std::vector<uint32_t> states;
    std::vector<int32_t> diag;
    std::vector<uint32_t> row_ptr;
    std::vector<uint32_t> col_packed;
    std::vector<RepEntry> reps;
};

static bool parse_strict_i64(const char* s, int64_t& out) {
    if (!s || !*s) return false;
    char* end = nullptr;
    errno = 0;
    long long v = std::strtoll(s, &end, 10);
    if (errno != 0 || end == s || *end != '\0') return false;
    out = (int64_t)v;
    return true;
}

static bool parse_strict_u64(const std::string& tok, uint64_t& out) {
    if (tok.empty() || tok[0] == '-' || tok[0] == '+') return false;
    char* end = nullptr;
    errno = 0;
    unsigned long long v = std::strtoull(tok.c_str(), &end, 10);
    if (errno != 0 || end == tok.c_str() || *end != '\0') return false;
    out = (uint64_t)v;
    return true;
}

static bool load_coeffs_strict(const char* path, int K, std::vector<uint64_t>& c1, std::vector<uint64_t>& c2) {
    std::ifstream ifs(path);
    if (!ifs) { std::fprintf(stderr, "ERROR: cannot open coeff file %s\n", path); return false; }
    c1.clear(); c2.clear();
    std::string line;
    int line_no = 0;
    while (std::getline(ifs, line)) {
        ++line_no;
        std::istringstream iss(line);
        std::string t1, t2, extra;
        if (!(iss >> t1)) continue;
        if (!(iss >> t2) || (iss >> extra)) {
            std::fprintf(stderr, "ERROR: coeff file %s line %d must have exactly 2 uint64 tokens\n", path, line_no);
            return false;
        }
        uint64_t a = 0, b = 0;
        if (!parse_strict_u64(t1, a) || !parse_strict_u64(t2, b)) {
            std::fprintf(stderr, "ERROR: coeff file %s line %d invalid uint64\n", path, line_no);
            return false;
        }
        c1.push_back(a); c2.push_back(b);
    }
    if ((int)c1.size() != K + 1) {
        std::fprintf(stderr, "ERROR: coeff file %s has %zu rows, expected K+1=%d\n", path, c1.size(), K + 1);
        return false;
    }
    return true;
}

static inline void encode_digits(uint32_t code, int n, uint8_t* d) {
    for (int j = 0; j < n; ++j) { d[j] = (uint8_t)(code % 3u); code /= 3u; }
}
static inline uint32_t decode_digits(const uint8_t* d, int n, const uint32_t* pw) {
    uint32_t code = 0;
    for (int j = 0; j < n; ++j) code += d[j] * pw[j];
    return code;
}

static BlockData build_block_sz(int n, int M, int seam, int32_t p_D, int32_t S_H, int32_t E_num, int32_t W,
                                bool uncompressed, const uint32_t* pw, std::vector<int32_t>& g2l) {
    BlockData blk; blk.id = M;
    uint32_t total = pw[n]; uint8_t d[16];
    for (uint32_t code = 0; code < total; ++code) {
        uint32_t x = code; int sum = 0;
        for (int j = 0; j < n; ++j) { sum += (int)(x % 3u) - 1; x /= 3u; }
        if (sum == M) { g2l[code] = (int32_t)blk.states.size(); blk.states.push_back(code); }
    }
    blk.dim = (uint32_t)blk.states.size();
    blk.diag.resize(blk.dim); blk.row_ptr.resize(blk.dim + 1);
    blk.col_packed.reserve((size_t)blk.dim * (n + 2));
    const int32_t base_shift = (int32_t)((int64_t)S_H * (int64_t)W - (int64_t)E_num * (int64_t)n);
    std::vector<uint32_t> state_v(blk.dim, 0);
    for (uint32_t i = 0; i < blk.dim; ++i) {
        uint32_t code = blk.states[i]; encode_digits(code, n, d);
        int zz = 0, sz2 = 0;
        for (int j = 0; j < n; ++j) {
            int s1 = (int)d[j] - 1, s2 = (int)d[(j + 1) % n] - 1;
            zz += s1 * s2; sz2 += s1 * s1;
        }
        state_v[i] = (uint32_t)sz2;
        blk.diag[i] = base_shift - S_H * zz - p_D * sz2;
        blk.row_ptr[i] = (uint32_t)blk.col_packed.size();
        for (int j = 0; j < n; ++j) {
            int k = (j + 1) % n; bool is_seam = (j == n - 1);
            if (d[j] < 2 && d[k] > 0) {
                int32_t dst = g2l[code + pw[j] - pw[k]];
                uint32_t ht = 0;
                if (is_seam) { if (seam == 1) ht = 1; else if (seam == 2) ht = 2; }
                blk.col_packed.push_back((uint32_t)dst | (ht << 29));
            }
            if (d[j] > 0 && d[k] < 2) {
                int32_t dst = g2l[code - pw[j] + pw[k]];
                uint32_t ht = 0;
                if (is_seam) { if (seam == 1) ht = 1; else if (seam == 2) ht = 3; }
                blk.col_packed.push_back((uint32_t)dst | (ht << 29));
            }
        }
    }
    blk.row_ptr[blk.dim] = (uint32_t)blk.col_packed.size();
    if (uncompressed) {
        blk.reps.reserve(blk.dim);
        for (uint32_t i = 0; i < blk.dim; ++i) blk.reps.push_back({i, 1u, state_v[i]});
    } else {
        std::vector<uint8_t> vis(blk.dim, 0); uint8_t tmp[16];
        std::vector<uint32_t> orb; orb.reserve(4 * n);
        for (uint32_t i = 0; i < blk.dim; ++i) {
            if (vis[i]) continue;
            encode_digits(blk.states[i], n, d); orb.clear();
            int neg_max = (M == 0) ? 2 : 1;
            for (int neg = 0; neg < neg_max; ++neg)
                for (int rev = 0; rev < 2; ++rev)
                    for (int sh = 0; sh < n; ++sh) {
                        for (int j = 0; j < n; ++j) {
                            int idx = rev ? ((n - 1 - j + sh) % n) : ((j + sh) % n);
                            uint8_t dig = d[idx]; if (neg) dig = (uint8_t)(2 - dig); tmp[j] = dig;
                        }
                        int32_t loc = g2l[decode_digits(tmp, n, pw)];
                        if (!vis[loc]) { vis[loc] = 1; orb.push_back((uint32_t)loc); }
                    }
            blk.reps.push_back({i, (uint32_t)orb.size() * (M > 0 ? 2u : 1u), state_v[i]});
        }
    }
    for (uint32_t code : blk.states) g2l[code] = -1;
    return blk;
}

static BlockData build_block_rx(int n, int sec, int32_t p_D, int32_t S_H, int32_t E_num, int32_t W,
                                bool uncompressed, const uint32_t* pw, std::vector<int32_t>& g2l) {
    BlockData blk; blk.id = sec;
    uint32_t total = pw[n]; uint8_t d[16];
    for (uint32_t code = 0; code < total; ++code) {
        uint32_t x = code; int cx = 0, cy = 0;
        for (int j = 0; j < n; ++j) { int dig = (int)(x % 3u); x /= 3u; if (dig == 0) cx ^= 1; else if (dig == 1) cy ^= 1; }
        if ((cx | (cy << 1)) == sec) { g2l[code] = (int32_t)blk.states.size(); blk.states.push_back(code); }
    }
    blk.dim = (uint32_t)blk.states.size();
    blk.diag.resize(blk.dim); blk.row_ptr.resize(blk.dim + 1);
    blk.col_packed.reserve((size_t)blk.dim * (2 * n));
    const int32_t base_shift = (int32_t)((int64_t)S_H * (int64_t)W - (int64_t)E_num * (int64_t)n);
    std::vector<uint32_t> state_v(blk.dim, 0);
    for (uint32_t i = 0; i < blk.dim; ++i) {
        uint32_t code = blk.states[i]; encode_digits(code, n, d);
        int sz2 = 0; for (int j = 0; j < n; ++j) if (d[j] != 2) ++sz2;
        state_v[i] = (uint32_t)sz2;
        blk.diag[i] = base_shift - p_D * sz2;
        blk.row_ptr[i] = (uint32_t)blk.col_packed.size();
        for (int j = 0; j < n; ++j) {
            int k = (j + 1) % n; bool is_seam = (j == n - 1);
            uint8_t a = d[j], b = d[k];
            if (a == b) {
                for (uint8_t v = 0; v < 3; ++v) {
                    if (v == a) continue;
                    int ax = 3 - (int)a - (int)v;
                    int sg = (is_seam && ax != 0) ? -1 : 1;
                    int32_t dst = g2l[code + (int)(v - a) * (int)pw[j] + (int)(v - a) * (int)pw[k]];
                    uint32_t ht = (sg > 0) ? 1u : 0u;
                    blk.col_packed.push_back((uint32_t)dst | (ht << 29));
                }
            } else {
                int ax = 3 - (int)a - (int)b;
                int sg = (is_seam && ax != 0) ? -1 : 1;
                int32_t dst = g2l[code + (int)(b - a) * (int)pw[j] + (int)(a - b) * (int)pw[k]];
                uint32_t ht = ((-sg) > 0) ? 1u : 0u;
                blk.col_packed.push_back((uint32_t)dst | (ht << 29));
            }
        }
    }
    blk.row_ptr[blk.dim] = (uint32_t)blk.col_packed.size();
    if (uncompressed) {
        blk.reps.reserve(blk.dim);
        for (uint32_t i = 0; i < blk.dim; ++i) blk.reps.push_back({i, 1u, state_v[i]});
    } else {
        std::vector<uint8_t> vis(blk.dim, 0); uint8_t tmp[16];
        std::vector<uint32_t> orb; orb.reserve(2 * n);
        for (uint32_t i = 0; i < blk.dim; ++i) {
            if (vis[i]) continue;
            encode_digits(blk.states[i], n, d); orb.clear();
            for (int rev = 0; rev < 2; ++rev)
                for (int sh = 0; sh < n; ++sh) {
                    for (int j = 0; j < n; ++j) {
                        int idx = rev ? ((n - 1 - j + sh) % n) : ((j + sh) % n);
                        tmp[j] = d[idx];
                    }
                    int32_t loc = g2l[decode_digits(tmp, n, pw)];
                    if (!vis[loc]) { vis[loc] = 1; orb.push_back((uint32_t)loc); }
                }
            blk.reps.push_back({i, (uint32_t)orb.size(), state_v[i]});
        }
    }
    for (uint32_t code : blk.states) g2l[code] = -1;
    return blk;
}

int main(int argc, char** argv) {
    if (argc < 10) {
        std::fprintf(stderr, "Usage: %s n seam(0=I,1=Rz,2=R4,3=Rx) p_D S_H E_num W K Q_bits coeff_file [--uncompressed] [--num-gpus G]\n", argv[0]);
        return 1;
    }
    int64_t n64, seam64, pD64, SH64, Enum64, W64, K64, Q64;
    if (!parse_strict_i64(argv[1], n64) || !parse_strict_i64(argv[2], seam64) ||
        !parse_strict_i64(argv[3], pD64) || !parse_strict_i64(argv[4], SH64) ||
        !parse_strict_i64(argv[5], Enum64) || !parse_strict_i64(argv[6], W64) ||
        !parse_strict_i64(argv[7], K64) || !parse_strict_i64(argv[8], Q64)) {
        std::fprintf(stderr, "ERROR: non-integer CLI argument\n");
        return 1;
    }
    if (n64 < 4 || n64 > 14 || seam64 < 0 || seam64 > 3 || SH64 <= 0 || (SH64 % 2) != 0 || SH64 > 2000 ||
        pD64 < -100000 || pD64 > 100000 || Enum64 < -100000 || Enum64 > 100000 ||
        W64 <= 0 || W64 > (1LL << 31) || K64 < 2 || K64 > 10000 || Q64 < 40 || Q64 > 96) {
        std::fprintf(stderr, "ERROR: CLI argument out of range\n");
        return 1;
    }
    const int64_t E_max_num64 = SH64 + (pD64 > 0 ? pD64 : 0);
    if (E_max_num64 + Enum64 <= 0 || (E_max_num64 + Enum64) * n64 > 2 * W64 * SH64) {
        std::fprintf(stderr, "ERROR: parameters violate Chebyshev spectral envelope (E_max + E_shift)*n <= 2*W\n");
        return 1;
    }
    const uint64_t div1_64 = (uint64_t)SH64 * (uint64_t)W64;
    const uint64_t div2_64 = (uint64_t)(SH64 / 2) * (uint64_t)W64;
    if (div1_64 == 0 || div1_64 >= (1ULL << 32) || div2_64 == 0) {
        std::fprintf(stderr, "ERROR: invalid divisor\n");
        return 1;
    }
    const uint32_t div1 = (uint32_t)div1_64;
    const uint32_t div2 = (uint32_t)div2_64;
    const int n = (int)n64, seam = (int)seam64, K = (int)K64, Q_bits = (int)Q64;
    const int32_t p_D = (int32_t)pD64, S_H = (int32_t)SH64, E_num = (int32_t)Enum64, W = (int32_t)W64;
    const char* coeff_path = argv[9];

    bool uncompressed = false;
    int req_gpus = 0;
    for (int i = 10; i < argc; ++i) {
        if (std::strcmp(argv[i], "--uncompressed") == 0) {
            uncompressed = true;
        } else if (std::strcmp(argv[i], "--num-gpus") == 0 && i + 1 < argc) {
            int64_t g64 = 0;
            if (!parse_strict_i64(argv[++i], g64) || g64 < 1 || g64 > 16) return 1;
            req_gpus = (int)g64;
        } else {
            std::fprintf(stderr, "ERROR: unknown CLI flag %s\n", argv[i]);
            return 1;
        }
    }

    int dev_count = 0;
    CUDA_CHECK(cudaGetDeviceCount(&dev_count));
    int ngpus = (req_gpus > 0) ? std::min(dev_count, req_gpus) : dev_count;
    if (ngpus < 1) { std::fprintf(stderr, "ERROR: no CUDA GPUs\n"); return 1; }

    std::vector<uint64_t> c1, c2;
    if (!load_coeffs_strict(coeff_path, K, c1, c2)) return 1;
    const I128 Q = i128_shl_bits(Q_bits);
    const bool is_complex = (seam == 2);

    auto t0 = std::chrono::steady_clock::now();
    uint32_t pw[16]; pw[0] = 1;
    for (int j = 1; j <= n; ++j) pw[j] = pw[j - 1] * 3u;
    std::vector<int32_t> g2l(pw[n], -1);

    std::vector<int> block_ids;
    if (seam == 3) {
        for (int s = 0; s < 4; ++s) block_ids.push_back(s);
    } else if (uncompressed) {
        for (int M = -n; M <= n; ++M) block_ids.push_back(M);
    } else {
        for (int M = 0; M <= n; ++M) block_ids.push_back(M);
    }

    U256 total_W1, total_WV1, total_W2, total_WV2;
    uint64_t total_mult = 0, total_v_mult = 0;

    for (int bid : block_ids) {
        BlockData blk = (seam == 3)
            ? build_block_rx(n, bid, p_D, S_H, E_num, W, uncompressed, pw, g2l)
            : build_block_sz(n, bid, seam, p_D, S_H, E_num, W, uncompressed, pw, g2l);
        if (blk.dim == 0 || blk.reps.empty()) continue;

        const uint32_t dim = blk.dim;
        const size_t nreps = blk.reps.size();
        for (const auto& r : blk.reps) {
            total_mult += r.mult;
            total_v_mult += (uint64_t)r.mult * r.v_int;
        }

        const size_t nbatches = (nreps + BATCH_SIZE - 1) / BATCH_SIZE;
        const int g_use = (int)std::min((size_t)ngpus, nbatches);
        std::atomic<size_t> next_batch{0};
        std::vector<U256> gW1(g_use), gWV1(g_use), gW2(g_use), gWV2(g_use);

        auto gpu_worker = [&](int gid) {
            CUDA_CHECK(cudaSetDevice(gid));
            int32_t* d_diag = nullptr;
            uint32_t *d_rp = nullptr, *d_cp = nullptr, *d_rep = nullptr;
            CUDA_CHECK(cudaMalloc(&d_diag, dim * sizeof(int32_t)));
            CUDA_CHECK(cudaMalloc(&d_rp, (dim + 1) * sizeof(uint32_t)));
            CUDA_CHECK(cudaMalloc(&d_cp, blk.col_packed.size() * sizeof(uint32_t)));
            CUDA_CHECK(cudaMalloc(&d_rep, BATCH_SIZE * sizeof(uint32_t)));
            CUDA_CHECK(cudaMemcpy(d_diag, blk.diag.data(), dim * sizeof(int32_t), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(d_rp, blk.row_ptr.data(), (dim + 1) * sizeof(uint32_t), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(d_cp, blk.col_packed.data(), blk.col_packed.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));

            const size_t vec_bytes = (size_t)dim * BATCH_SIZE * sizeof(I128);
            DevU256 *d_out1 = nullptr, *d_out2 = nullptr;
            CUDA_CHECK(cudaMalloc(&d_out1, BATCH_SIZE * sizeof(DevU256)));
            CUDA_CHECK(cudaMalloc(&d_out2, BATCH_SIZE * sizeof(DevU256)));
            DevU256 h_out1[BATCH_SIZE], h_out2[BATCH_SIZE];
            uint32_t h_rep[BATCH_SIZE];

            const int threads = 256;
            const size_t total_threads = (size_t)dim * BATCH_SIZE;
            const int blocks_grid = (int)((total_threads + threads - 1) / threads);

            if (!is_complex) {
                I128 *d_v0 = nullptr, *d_v1 = nullptr, *d_y1 = nullptr, *d_y2 = nullptr;
                CUDA_CHECK(cudaMalloc(&d_v0, vec_bytes));
                CUDA_CHECK(cudaMalloc(&d_v1, vec_bytes));
                CUDA_CHECK(cudaMalloc(&d_y1, vec_bytes));
                CUDA_CHECK(cudaMalloc(&d_y2, vec_bytes));

                while (true) {
                    size_t bidx = next_batch.fetch_add(1);
                    if (bidx >= nbatches) break;
                    size_t start_r = bidx * BATCH_SIZE;
                    int B_act = (int)std::min((size_t)BATCH_SIZE, nreps - start_r);
                    for (int b = 0; b < B_act; ++b) h_rep[b] = blk.reps[start_r + b].row;
                    CUDA_CHECK(cudaMemcpy(d_rep, h_rep, B_act * sizeof(uint32_t), cudaMemcpyHostToDevice));
                    CUDA_CHECK(cudaMemset(d_v0, 0, vec_bytes));
                    CUDA_CHECK(cudaMemset(d_v1, 0, vec_bytes));
                    CUDA_CHECK(cudaMemset(d_y1, 0, vec_bytes));
                    CUDA_CHECK(cudaMemset(d_y2, 0, vec_bytes));

                    init_real_kernel<<<1, BATCH_SIZE>>>(B_act, d_rep, d_diag, d_rp, d_cp, Q, S_H, div1,
                                                        c1[0], c2[0], c1[1], c2[1], d_v0, d_v1, d_y1, d_y2);
                    I128 *pv0 = d_v0, *pv1 = d_v1;
                    for (int k = 2; k <= K; ++k) {
                        step_real_kernel<<<blocks_grid, threads>>>(dim, B_act, d_diag, d_rp, d_cp, S_H, div2,
                                                                   c1[k], c2[k], pv0, pv1, d_y1, d_y2);
                        std::swap(pv0, pv1);
                    }
                    norm_reduce_kernel<<<B_act, 256>>>(dim, 0, d_y1, nullptr, d_y2, nullptr, d_out1, d_out2);
                    CUDA_CHECK(cudaMemcpy(h_out1, d_out1, B_act * sizeof(DevU256), cudaMemcpyDeviceToHost));
                    CUDA_CHECK(cudaMemcpy(h_out2, d_out2, B_act * sizeof(DevU256), cudaMemcpyDeviceToHost));
                    for (int b = 0; b < B_act; ++b) {
                        const RepEntry& rep = blk.reps[start_r + b];
                        U256 u1, u2;
                        for (int w = 0; w < 4; ++w) { u1.w[w] = h_out1[b].w[w]; u2.w[w] = h_out2[b].w[w]; }
                        gW1[gid].add_scaled_u256(rep.mult, u1);
                        gWV1[gid].add_scaled_u256((uint64_t)rep.mult * rep.v_int, u1);
                        gW2[gid].add_scaled_u256(rep.mult, u2);
                        gWV2[gid].add_scaled_u256((uint64_t)rep.mult * rep.v_int, u2);
                    }
                }
                CUDA_CHECK(cudaFree(d_v0)); CUDA_CHECK(cudaFree(d_v1));
                CUDA_CHECK(cudaFree(d_y1)); CUDA_CHECK(cudaFree(d_y2));
            } else {
                I128 *d_v0r, *d_v0i, *d_v1r, *d_v1i, *d_y1r, *d_y1i, *d_y2r, *d_y2i;
                CUDA_CHECK(cudaMalloc(&d_v0r, vec_bytes)); CUDA_CHECK(cudaMalloc(&d_v0i, vec_bytes));
                CUDA_CHECK(cudaMalloc(&d_v1r, vec_bytes)); CUDA_CHECK(cudaMalloc(&d_v1i, vec_bytes));
                CUDA_CHECK(cudaMalloc(&d_y1r, vec_bytes)); CUDA_CHECK(cudaMalloc(&d_y1i, vec_bytes));
                CUDA_CHECK(cudaMalloc(&d_y2r, vec_bytes)); CUDA_CHECK(cudaMalloc(&d_y2i, vec_bytes));

                while (true) {
                    size_t bidx = next_batch.fetch_add(1);
                    if (bidx >= nbatches) break;
                    size_t start_r = bidx * BATCH_SIZE;
                    int B_act = (int)std::min((size_t)BATCH_SIZE, nreps - start_r);
                    for (int b = 0; b < B_act; ++b) h_rep[b] = blk.reps[start_r + b].row;
                    CUDA_CHECK(cudaMemcpy(d_rep, h_rep, B_act * sizeof(uint32_t), cudaMemcpyHostToDevice));
                    CUDA_CHECK(cudaMemset(d_v0r, 0, vec_bytes)); CUDA_CHECK(cudaMemset(d_v0i, 0, vec_bytes));
                    CUDA_CHECK(cudaMemset(d_v1r, 0, vec_bytes)); CUDA_CHECK(cudaMemset(d_v1i, 0, vec_bytes));
                    CUDA_CHECK(cudaMemset(d_y1r, 0, vec_bytes)); CUDA_CHECK(cudaMemset(d_y1i, 0, vec_bytes));
                    CUDA_CHECK(cudaMemset(d_y2r, 0, vec_bytes)); CUDA_CHECK(cudaMemset(d_y2i, 0, vec_bytes));

                    init_complex_kernel<<<1, BATCH_SIZE>>>(B_act, d_rep, d_diag, d_rp, d_cp, Q, S_H, div1,
                                                           c1[0], c2[0], c1[1], c2[1],
                                                           d_v0r, d_v1r, d_v1i, d_y1r, d_y1i, d_y2r, d_y2i);
                    I128 *pv0r = d_v0r, *pv0i = d_v0i, *pv1r = d_v1r, *pv1i = d_v1i;
                    for (int k = 2; k <= K; ++k) {
                        step_complex_kernel<<<blocks_grid, threads>>>(dim, B_act, d_diag, d_rp, d_cp, S_H, div2,
                                                                      c1[k], c2[k],
                                                                      pv0r, pv0i, pv1r, pv1i,
                                                                      d_y1r, d_y1i, d_y2r, d_y2i);
                        std::swap(pv0r, pv1r);
                        std::swap(pv0i, pv1i);
                    }
                    norm_reduce_kernel<<<B_act, 256>>>(dim, 1, d_y1r, d_y1i, d_y2r, d_y2i, d_out1, d_out2);
                    CUDA_CHECK(cudaMemcpy(h_out1, d_out1, B_act * sizeof(DevU256), cudaMemcpyDeviceToHost));
                    CUDA_CHECK(cudaMemcpy(h_out2, d_out2, B_act * sizeof(DevU256), cudaMemcpyDeviceToHost));
                    for (int b = 0; b < B_act; ++b) {
                        const RepEntry& rep = blk.reps[start_r + b];
                        U256 u1, u2;
                        for (int w = 0; w < 4; ++w) { u1.w[w] = h_out1[b].w[w]; u2.w[w] = h_out2[b].w[w]; }
                        gW1[gid].add_scaled_u256(rep.mult, u1);
                        gWV1[gid].add_scaled_u256((uint64_t)rep.mult * rep.v_int, u1);
                        gW2[gid].add_scaled_u256(rep.mult, u2);
                        gWV2[gid].add_scaled_u256((uint64_t)rep.mult * rep.v_int, u2);
                    }
                }
                CUDA_CHECK(cudaFree(d_v0r)); CUDA_CHECK(cudaFree(d_v0i));
                CUDA_CHECK(cudaFree(d_v1r)); CUDA_CHECK(cudaFree(d_v1i));
                CUDA_CHECK(cudaFree(d_y1r)); CUDA_CHECK(cudaFree(d_y1i));
                CUDA_CHECK(cudaFree(d_y2r)); CUDA_CHECK(cudaFree(d_y2i));
            }
            CUDA_CHECK(cudaFree(d_out1)); CUDA_CHECK(cudaFree(d_out2));
            CUDA_CHECK(cudaFree(d_diag)); CUDA_CHECK(cudaFree(d_rp));
            CUDA_CHECK(cudaFree(d_cp));   CUDA_CHECK(cudaFree(d_rep));
        };

        std::vector<std::thread> ths;
        for (int g = 0; g < g_use; ++g) ths.emplace_back(gpu_worker, g);
        for (auto& th : ths) th.join();
        for (int g = 0; g < g_use; ++g) {
            total_W1.add_u256(gW1[g]); total_WV1.add_u256(gWV1[g]);
            total_W2.add_u256(gW2[g]); total_WV2.add_u256(gWV2[g]);
        }
    }

    const uint64_t expected_mult = pw[n];
    const uint64_t expected_v_mult = (uint64_t)n * 2ULL * pw[n - 1];
    if (total_mult != expected_mult || total_v_mult != expected_v_mult) {
        std::fprintf(stderr, "ERROR: trace count mismatch\n");
        return 1;
    }
    double elapsed_s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("RESULT n=%d seam=%d p_D=%d S_H=%d E_num=%d W=%d K=%d Q_bits=%d total_mult=%llu W1=%s WV1=%s W2=%s WV2=%s elapsed_s=%.3f\n",
                n, seam, p_D, S_H, E_num, W, K, Q_bits,
                (unsigned long long)total_mult,
                total_W1.to_dec().c_str(), total_WV1.to_dec().c_str(),
                total_W2.to_dec().c_str(), total_WV2.to_dec().c_str(),
                elapsed_s);
    return 0;
}
