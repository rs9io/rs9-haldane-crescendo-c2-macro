// Exact 128-bit integer (I128) CPU Chebyshev trace + diagonal V_n weighted-trace enclosure engine
// for Spin-1 Heisenberg + D*(S^z)^2 (Delta = 1, D = p_D / S_H, S_H even, n = 4..14)
// across ALL 4 dihedral D_4 seams:
//   seam=0: I    (S^z basis, real Z)
//   seam=1: Rz   (S^z basis, real Z)
//   seam=2: R4   (S^z basis, Gaussian integers Z[i])
//   seam=3: Rx   (Cartesian basis, 4 D_2-parity blocks, real Z)
//
// Computes BOTH Tr(exp(-b H)) (W1, W2) AND Tr(V_n exp(-b H)) (WV1, WV2) in ONE Chebyshev pass!
// 100% pure integer arithmetic, bit-for-bit identical to scripts/chebyshev_enclose_c2_cuda.cu.
//
// Compile: clang++ -O3 -std=c++17 -pthread scripts/chebyshev_enclose_c2_cpu.cpp -o scripts/chebyshev_enclose_c2_cpu
// Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)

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

using i128 = __int128_t;
using u128 = __uint128_t;

static constexpr uint32_t COL_MASK = (1u << 29) - 1u;

static inline i128 floor_div(i128 a, uint32_t d) {
    if (a >= 0) return a / (i128)d;
    i128 q = a / (i128)d;
    i128 r = a % (i128)d;
    return (r != 0) ? (q - 1) : q;
}

static inline i128 mul_shr64(uint64_t c, i128 v) {
    uint64_t vlo = (uint64_t)(u128)v;
    int64_t vh = (int64_t)((u128)v >> 64);
    u128 prod_lo = (u128)c * (u128)vlo;
    uint64_t hi_lo = (uint64_t)(prod_lo >> 64);
    return (i128)c * (i128)vh + (i128)hi_lo;
}

struct U256 {
    uint64_t w[4] = {0, 0, 0, 0};

    void add_sq(i128 x) {
        u128 ax = (x < 0) ? (u128)(-(x + 1)) + 1u : (u128)x;
        if (ax == 0) return;
        uint64_t a0 = (uint64_t)ax;
        uint64_t a1 = (uint64_t)(ax >> 64);
        u128 p00 = (u128)a0 * a0;
        u128 p01 = (u128)a0 * a1;
        u128 p11 = (u128)a1 * a1;
        // term = p00 + (2 * p01) * 2^64 + p11 * 2^128
        u128 s0 = (u128)w[0] + (uint64_t)p00;
        w[0] = (uint64_t)s0;
        u128 c = s0 >> 64;

        u128 mid1 = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p01;
        u128 s1 = (u128)w[1] + (uint64_t)mid1 + (uint64_t)c;
        w[1] = (uint64_t)s1;
        c = (mid1 >> 64) + (c >> 64) + (s1 >> 64);

        u128 mid2 = (p01 >> 64) + (p01 >> 64) + (uint64_t)p11;
        u128 s2 = (u128)w[2] + (uint64_t)mid2 + (uint64_t)c;
        w[2] = (uint64_t)s2;
        c = (mid2 >> 64) + (c >> 64) + (s2 >> 64);

        w[3] += (uint64_t)(p11 >> 64) + (uint64_t)c;
    }

    void add_u256(const U256& o) {
        u128 c = 0;
        for (int i = 0; i < 4; ++i) {
            c += (u128)w[i] + o.w[i];
            w[i] = (uint64_t)c;
            c >>= 64;
        }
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

struct RepEntry {
    uint32_t row;
    uint32_t mult;
    uint32_t v_int;  // exact eigenvalue of V_n = sum (S_i^z)^2 in {0..n}
};

struct BlockData {
    int id = 0;
    uint32_t dim = 0;
    std::vector<uint32_t> states;
    std::vector<int32_t> diag;
    std::vector<uint32_t> row_ptr;
    std::vector<uint32_t> col_packed;  // col_idx | (hop_type << 29)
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
    if (!ifs) {
        std::fprintf(stderr, "ERROR: cannot open coeff file %s\n", path);
        return false;
    }
    c1.clear();
    c2.clear();
    std::string line;
    int line_no = 0;
    while (std::getline(ifs, line)) {
        ++line_no;
        std::istringstream iss(line);
        std::string t1, t2, extra;
        if (!(iss >> t1)) continue;  // allow blank lines only? No, reject non-empty bad lines
        if (!(iss >> t2) || (iss >> extra)) {
            std::fprintf(stderr, "ERROR: coeff file %s line %d must have exactly 2 uint64 tokens\n", path, line_no);
            return false;
        }
        uint64_t a = 0, b = 0;
        if (!parse_strict_u64(t1, a) || !parse_strict_u64(t2, b)) {
            std::fprintf(stderr, "ERROR: coeff file %s line %d invalid uint64\n", path, line_no);
            return false;
        }
        c1.push_back(a);
        c2.push_back(b);
    }
    if ((int)c1.size() != K + 1) {
        std::fprintf(stderr, "ERROR: coeff file %s has %zu rows, expected K+1=%d\n", path, c1.size(), K + 1);
        return false;
    }
    return true;
}

static inline void encode_digits(uint32_t code, int n, uint8_t* d) {
    for (int j = 0; j < n; ++j) {
        d[j] = (uint8_t)(code % 3u);
        code /= 3u;
    }
}

static inline uint32_t decode_digits(const uint8_t* d, int n, const uint32_t* pw) {
    uint32_t code = 0;
    for (int j = 0; j < n; ++j) code += d[j] * pw[j];
    return code;
}

static BlockData build_block_sz(int n, int M, int seam, int32_t p_D, int32_t S_H, int32_t E_num, int32_t W,
                                bool uncompressed, const uint32_t* pw, std::vector<int32_t>& g2l) {
    BlockData blk;
    blk.id = M;
    uint32_t total = pw[n];
    uint8_t d[16];
    for (uint32_t code = 0; code < total; ++code) {
        uint32_t x = code;
        int sum = 0;
        for (int j = 0; j < n; ++j) { sum += (int)(x % 3u) - 1; x /= 3u; }
        if (sum == M) {
            g2l[code] = (int32_t)blk.states.size();
            blk.states.push_back(code);
        }
    }
    blk.dim = (uint32_t)blk.states.size();
    blk.diag.resize(blk.dim);
    blk.row_ptr.resize(blk.dim + 1);
    blk.col_packed.reserve((size_t)blk.dim * (n + 2));

    const int64_t base_shift64 = (int64_t)S_H * (int64_t)W - (int64_t)E_num * (int64_t)n;
    if (base_shift64 > INT32_MAX / 2 || base_shift64 < INT32_MIN / 2) {
        std::fprintf(stderr, "ERROR: base_shift overflow\n");
        std::exit(1);
    }
    const int32_t base_shift = (int32_t)base_shift64;

    std::vector<uint32_t> state_v(blk.dim, 0);
    for (uint32_t i = 0; i < blk.dim; ++i) {
        uint32_t code = blk.states[i];
        encode_digits(code, n, d);
        int zz = 0, sz2 = 0;
        for (int j = 0; j < n; ++j) {
            int s1 = (int)d[j] - 1;
            int s2 = (int)d[(j + 1) % n] - 1;
            zz += s1 * s2;
            sz2 += s1 * s1;
        }
        state_v[i] = (uint32_t)sz2;
        blk.diag[i] = base_shift - S_H * zz - p_D * sz2;
        blk.row_ptr[i] = (uint32_t)blk.col_packed.size();
        for (int j = 0; j < n; ++j) {
            int k = (j + 1) % n;
            bool is_seam = (j == n - 1);
            if (d[j] < 2 && d[k] > 0) {
                int32_t dst = g2l[code + pw[j] - pw[k]];
                if (dst < 0) { std::fprintf(stderr, "ERROR: invalid dst\n"); std::exit(1); }
                uint32_t ht = 0;
                if (is_seam) {
                    if (seam == 1) ht = 1;
                    else if (seam == 2) ht = 2;
                }
                blk.col_packed.push_back((uint32_t)dst | (ht << 29));
            }
            if (d[j] > 0 && d[k] < 2) {
                int32_t dst = g2l[code - pw[j] + pw[k]];
                if (dst < 0) { std::fprintf(stderr, "ERROR: invalid dst\n"); std::exit(1); }
                uint32_t ht = 0;
                if (is_seam) {
                    if (seam == 1) ht = 1;
                    else if (seam == 2) ht = 3;
                }
                blk.col_packed.push_back((uint32_t)dst | (ht << 29));
            }
        }
    }
    blk.row_ptr[blk.dim] = (uint32_t)blk.col_packed.size();

    if (uncompressed) {
        blk.reps.reserve(blk.dim);
        for (uint32_t i = 0; i < blk.dim; ++i) {
            blk.reps.push_back({i, 1u, state_v[i]});
        }
    } else {
        std::vector<uint8_t> vis(blk.dim, 0);
        uint8_t tmp[16];
        std::vector<uint32_t> orb;
        orb.reserve(4 * n);
        for (uint32_t i = 0; i < blk.dim; ++i) {
            if (vis[i]) continue;
            encode_digits(blk.states[i], n, d);
            orb.clear();
            int neg_max = (M == 0) ? 2 : 1;
            for (int neg = 0; neg < neg_max; ++neg) {
                for (int rev = 0; rev < 2; ++rev) {
                    for (int sh = 0; sh < n; ++sh) {
                        for (int j = 0; j < n; ++j) {
                            int idx = rev ? ((n - 1 - j + sh) % n) : ((j + sh) % n);
                            uint8_t dig = d[idx];
                            if (neg) dig = (uint8_t)(2 - dig);
                            tmp[j] = dig;
                        }
                        int32_t loc = g2l[decode_digits(tmp, n, pw)];
                        if (loc < 0) { std::fprintf(stderr, "ERROR: orbit loc\n"); std::exit(1); }
                        if (state_v[loc] != state_v[i]) {
                            std::fprintf(stderr, "ERROR: V_n not constant on orbit!\n");
                            std::exit(1);
                        }
                        if (!vis[loc]) { vis[loc] = 1; orb.push_back((uint32_t)loc); }
                    }
                }
            }
            uint32_t mult = (uint32_t)orb.size() * (M > 0 ? 2u : 1u);
            blk.reps.push_back({i, mult, state_v[i]});
        }
    }
    for (uint32_t code : blk.states) g2l[code] = -1;
    return blk;
}

static BlockData build_block_rx(int n, int sec, int32_t p_D, int32_t S_H, int32_t E_num, int32_t W,
                                bool uncompressed, const uint32_t* pw, std::vector<int32_t>& g2l) {
    BlockData blk;
    blk.id = sec;
    uint32_t total = pw[n];
    uint8_t d[16];
    for (uint32_t code = 0; code < total; ++code) {
        uint32_t x = code;
        int cx = 0, cy = 0;
        for (int j = 0; j < n; ++j) {
            int dig = (int)(x % 3u);
            x /= 3u;
            if (dig == 0) cx ^= 1;
            else if (dig == 1) cy ^= 1;
        }
        if ((cx | (cy << 1)) == sec) {
            g2l[code] = (int32_t)blk.states.size();
            blk.states.push_back(code);
        }
    }
    blk.dim = (uint32_t)blk.states.size();
    blk.diag.resize(blk.dim);
    blk.row_ptr.resize(blk.dim + 1);
    blk.col_packed.reserve((size_t)blk.dim * (2 * n));

    const int64_t base_shift64 = (int64_t)S_H * (int64_t)W - (int64_t)E_num * (int64_t)n;
    if (base_shift64 > INT32_MAX / 2 || base_shift64 < INT32_MIN / 2) {
        std::fprintf(stderr, "ERROR: base_shift overflow\n");
        std::exit(1);
    }
    const int32_t base_shift = (int32_t)base_shift64;

    std::vector<uint32_t> state_v(blk.dim, 0);
    for (uint32_t i = 0; i < blk.dim; ++i) {
        uint32_t code = blk.states[i];
        encode_digits(code, n, d);
        int sz2 = 0;
        for (int j = 0; j < n; ++j) if (d[j] != 2) ++sz2;
        state_v[i] = (uint32_t)sz2;
        blk.diag[i] = base_shift - p_D * sz2;
        blk.row_ptr[i] = (uint32_t)blk.col_packed.size();
        for (int j = 0; j < n; ++j) {
            int k = (j + 1) % n;
            bool is_seam = (j == n - 1);
            uint8_t a = d[j], b = d[k];
            if (a == b) {
                for (uint8_t v = 0; v < 3; ++v) {
                    if (v == a) continue;
                    int ax = 3 - (int)a - (int)v;
                    int sg = (is_seam && ax != 0) ? -1 : 1;
                    int32_t dst = g2l[code + (int)(v - a) * (int)pw[j] + (int)(v - a) * (int)pw[k]];
                    if (dst < 0) { std::fprintf(stderr, "ERROR: rx dst\n"); std::exit(1); }
                    uint32_t ht = (sg > 0) ? 1u : 0u;
                    blk.col_packed.push_back((uint32_t)dst | (ht << 29));
                }
            } else {
                int ax = 3 - (int)a - (int)b;
                int sg = (is_seam && ax != 0) ? -1 : 1;
                int32_t dst = g2l[code + (int)(b - a) * (int)pw[j] + (int)(a - b) * (int)pw[k]];
                if (dst < 0) { std::fprintf(stderr, "ERROR: rx dst2\n"); std::exit(1); }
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
        std::vector<uint8_t> vis(blk.dim, 0);
        uint8_t tmp[16];
        std::vector<uint32_t> orb;
        orb.reserve(2 * n);
        for (uint32_t i = 0; i < blk.dim; ++i) {
            if (vis[i]) continue;
            encode_digits(blk.states[i], n, d);
            orb.clear();
            for (int rev = 0; rev < 2; ++rev) {
                for (int sh = 0; sh < n; ++sh) {
                    for (int j = 0; j < n; ++j) {
                        int idx = rev ? ((n - 1 - j + sh) % n) : ((j + sh) % n);
                        tmp[j] = d[idx];
                    }
                    int32_t loc = g2l[decode_digits(tmp, n, pw)];
                    if (loc < 0) { std::fprintf(stderr, "ERROR: rx orbit\n"); std::exit(1); }
                    if (state_v[loc] != state_v[i]) {
                        std::fprintf(stderr, "ERROR: Rx V_n not constant on orbit!\n");
                        std::exit(1);
                    }
                    if (!vis[loc]) { vis[loc] = 1; orb.push_back((uint32_t)loc); }
                }
            }
            blk.reps.push_back({i, (uint32_t)orb.size(), state_v[i]});
        }
    }
    for (uint32_t code : blk.states) g2l[code] = -1;
    return blk;
}

static void run_selftest() {
    // 1. Test mul_shr64 & floor_div on signed edge cases
    i128 neg1 = -1;
    if (mul_shr64(123456789ULL, neg1) != -1 || mul_shr64(0ULL, neg1) != 0) {
        std::fprintf(stderr, "SELFTEST FAIL: mul_shr64 neg1\n");
        std::exit(1);
    }
    if (floor_div(-5, 3) != -2 || floor_div(-6, 3) != -2 || floor_div(5, 3) != 1) {
        std::fprintf(stderr, "SELFTEST FAIL: floor_div\n");
        std::exit(1);
    }
    // 2. Test 4-seam n=4 orbit sums equal 3^4 = 81 and V_n sums equal n * 2 * 3^(n-1) = 4 * 54 = 216
    uint32_t pw[16]; pw[0] = 1;
    for (int j = 1; j <= 14; ++j) pw[j] = pw[j - 1] * 3u;
    std::vector<int32_t> g2l(pw[4], -1);
    for (int seam = 0; seam < 4; ++seam) {
        uint64_t mult_sum = 0, v_sum = 0;
        int nblocks = (seam == 3) ? 4 : 5;
        for (int bid = 0; bid < nblocks; ++bid) {
            BlockData blk = (seam == 3)
                ? build_block_rx(4, bid, -15, 200, 330, 8, false, pw, g2l)
                : build_block_sz(4, bid, seam, -15, 200, 330, 8, false, pw, g2l);
            for (const auto& r : blk.reps) {
                mult_sum += r.mult;
                v_sum += (uint64_t)r.mult * r.v_int;
            }
        }
        if (mult_sum != 81 || v_sum != 216) {
            std::fprintf(stderr, "SELFTEST FAIL: seam=%d mult=%llu v_sum=%llu\n",
                         seam, (unsigned long long)mult_sum, (unsigned long long)v_sum);
            std::exit(1);
        }
    }
    std::printf("SELFTEST PASS (c2_cpu: mul_shr64, floor_div, 4-seam n=4 mult=81 & sum_V=216)\n");
}

int main(int argc, char** argv) {
    if (argc == 2 && std::strcmp(argv[1], "--selftest") == 0) {
        run_selftest();
        return 0;
    }
    // Usage: chebyshev_enclose_c2_cpu n seam p_D S_H E_num W K Q_bits coeff_file [--uncompressed] [--threads T]
    if (argc < 10) {
        std::fprintf(stderr, "Usage: %s n seam(0=I,1=Rz,2=R4,3=Rx) p_D S_H E_num W K Q_bits coeff_file [--uncompressed] [--threads T]\n", argv[0]);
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
    int nthreads = 4;
    for (int i = 10; i < argc; ++i) {
        if (std::strcmp(argv[i], "--uncompressed") == 0) {
            uncompressed = true;
        } else if (std::strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            int64_t t64 = 0;
            if (!parse_strict_i64(argv[++i], t64) || t64 < 1 || t64 > 64) {
                std::fprintf(stderr, "ERROR: invalid --threads\n");
                return 1;
            }
            nthreads = (int)t64;
        } else {
            std::fprintf(stderr, "ERROR: unknown CLI flag %s\n", argv[i]);
            return 1;
        }
    }

    std::vector<uint64_t> c1, c2;
    if (!load_coeffs_strict(coeff_path, K, c1, c2)) return 1;
    const i128 Q = ((i128)1) << Q_bits;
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
    uint64_t total_mult = 0;
    uint64_t total_v_mult = 0;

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

        int T_use = std::min(nthreads, (int)nreps);
        std::atomic<size_t> next_rep{0};
        std::vector<U256> tW1(T_use), tWV1(T_use), tW2(T_use), tWV2(T_use);

        auto worker = [&](int tid) {
            if (!is_complex) {
                std::vector<i128> v0(dim), v1(dim), y1(dim), y2(dim);
                while (true) {
                    size_t ridx = next_rep.fetch_add(1);
                    if (ridx >= nreps) break;
                    const RepEntry rep = blk.reps[ridx];
                    std::fill(v0.begin(), v0.end(), (i128)0);
                    std::fill(v1.begin(), v1.end(), (i128)0);
                    std::fill(y1.begin(), y1.end(), (i128)0);
                    std::fill(y2.begin(), y2.end(), (i128)0);

                    uint32_t r = rep.row;
                    v0[r] = Q;
                    if (c1[0]) y1[r] = mul_shr64(c1[0], Q);
                    if (c2[0]) y2[r] = mul_shr64(c2[0], Q);

                    i128 vd = floor_div(Q * (i128)blk.diag[r], div1);
                    v1[r] = vd;
                    if (c1[1]) y1[r] += mul_shr64(c1[1], vd);
                    if (c2[1]) y2[r] += mul_shr64(c2[1], vd);

                    i128 qS = Q * (i128)S_H;
                    i128 nqS = -qS;
                    for (uint32_t e = blk.row_ptr[r]; e < blk.row_ptr[r + 1]; ++e) {
                        uint32_t packed = blk.col_packed[e];
                        uint32_t j = packed & COL_MASK;
                        uint32_t ht = packed >> 29;
                        i128 vj = floor_div((ht == 1u) ? qS : nqS, div1);
                        v1[j] = vj;
                        if (c1[1]) y1[j] += mul_shr64(c1[1], vj);
                        if (c2[1]) y2[j] += mul_shr64(c2[1], vj);
                    }

                    i128* pv0 = v0.data();
                    i128* pv1 = v1.data();
                    for (int k = 2; k <= K; ++k) {
                        uint64_t ck1 = c1[k], ck2 = c2[k];
                        for (uint32_t i = 0; i < dim; ++i) {
                            i128 hop = 0;
                            uint32_t s = blk.row_ptr[i], e_end = blk.row_ptr[i + 1];
                            for (uint32_t e = s; e < e_end; ++e) {
                                uint32_t packed = blk.col_packed[e];
                                uint32_t j = packed & COL_MASK;
                                uint32_t ht = packed >> 29;
                                hop = (ht == 1u) ? (hop + pv1[j]) : (hop - pv1[j]);
                            }
                            i128 acc = pv1[i] * (i128)blk.diag[i] + hop * (i128)S_H;
                            i128 nv = floor_div(acc, div2) - pv0[i];
                            pv0[i] = nv;  // in-place v0 overwrite!
                            if (ck1) y1[i] += mul_shr64(ck1, nv);
                            if (ck2) y2[i] += mul_shr64(ck2, nv);
                        }
                        std::swap(pv0, pv1);
                    }
                    U256 ns1, ns2;
                    for (uint32_t i = 0; i < dim; ++i) {
                        ns1.add_sq(y1[i]);
                        ns2.add_sq(y2[i]);
                    }
                    tW1[tid].add_scaled_u256(rep.mult, ns1);
                    tWV1[tid].add_scaled_u256((uint64_t)rep.mult * rep.v_int, ns1);
                    tW2[tid].add_scaled_u256(rep.mult, ns2);
                    tWV2[tid].add_scaled_u256((uint64_t)rep.mult * rep.v_int, ns2);
                }
            } else {
                // Complex Z[i] for R4 = Rz(pi/2)
                std::vector<i128> v0r(dim), v0i(dim), v1r(dim), v1i(dim);
                std::vector<i128> y1r(dim), y1i(dim), y2r(dim), y2i(dim);
                while (true) {
                    size_t ridx = next_rep.fetch_add(1);
                    if (ridx >= nreps) break;
                    const RepEntry rep = blk.reps[ridx];
                    std::fill(v0r.begin(), v0r.end(), (i128)0);
                    std::fill(v0i.begin(), v0i.end(), (i128)0);
                    std::fill(v1r.begin(), v1r.end(), (i128)0);
                    std::fill(v1i.begin(), v1i.end(), (i128)0);
                    std::fill(y1r.begin(), y1r.end(), (i128)0);
                    std::fill(y1i.begin(), y1i.end(), (i128)0);
                    std::fill(y2r.begin(), y2r.end(), (i128)0);
                    std::fill(y2i.begin(), y2i.end(), (i128)0);

                    uint32_t r = rep.row;
                    v0r[r] = Q;
                    if (c1[0]) y1r[r] = mul_shr64(c1[0], Q);
                    if (c2[0]) y2r[r] = mul_shr64(c2[0], Q);

                    i128 vd = floor_div(Q * (i128)blk.diag[r], div1);
                    v1r[r] = vd;
                    if (c1[1]) y1r[r] += mul_shr64(c1[1], vd);
                    if (c2[1]) y2r[r] += mul_shr64(c2[1], vd);

                    i128 qS = Q * (i128)S_H;
                    i128 nqS = -qS;
                    for (uint32_t e = blk.row_ptr[r]; e < blk.row_ptr[r + 1]; ++e) {
                        uint32_t packed = blk.col_packed[e];
                        uint32_t j = packed & COL_MASK;
                        uint32_t ht = packed >> 29;
                        i128 jr = 0, ji = 0;
                        if (ht == 0u) jr = floor_div(nqS, div1);
                        else if (ht == 2u) ji = floor_div(nqS, div1);
                        else if (ht == 3u) ji = floor_div(qS, div1);
                        v1r[j] = jr;
                        v1i[j] = ji;
                        if (c1[1]) { y1r[j] += mul_shr64(c1[1], jr); y1i[j] += mul_shr64(c1[1], ji); }
                        if (c2[1]) { y2r[j] += mul_shr64(c2[1], jr); y2i[j] += mul_shr64(c2[1], ji); }
                    }

                    i128 *pv0r = v0r.data(), *pv0i = v0i.data();
                    i128 *pv1r = v1r.data(), *pv1i = v1i.data();
                    for (int k = 2; k <= K; ++k) {
                        uint64_t ck1 = c1[k], ck2 = c2[k];
                        for (uint32_t i = 0; i < dim; ++i) {
                            i128 hr = 0, hi = 0;
                            uint32_t s = blk.row_ptr[i], e_end = blk.row_ptr[i + 1];
                            for (uint32_t e = s; e < e_end; ++e) {
                                uint32_t packed = blk.col_packed[e];
                                uint32_t j = packed & COL_MASK;
                                uint32_t ht = packed >> 29;
                                i128 xr = pv1r[j], xi = pv1i[j];
                                if (ht == 0u) { hr -= xr; hi -= xi; }
                                else if (ht == 2u) { hr -= xi; hi += xr; }  // +i * (xr + i xi) = -xi + i xr -> wait: check sign!
                                // In M_int: ht==2 is -i*S_H on (S_n^+ S_1^-), Wait: check neg015 line 348!
                                // neg015 line 348: ht==2 => hop_r -= xi; hop_i += xr; (which is +i * (xr + i*xi), Wait:
                                // in init line 305: ht==2 => ji = -qS/div1 (i.e. -i*S_H * Q), Wait:
                                // in M * v, row i col j: if (i,j) has ht==2, then in init we set v1[j] = M_{j,r} Q!
                                // Because H is Hermitian, M_{j,r} = conj(M_{r,j})!
                                // Check neg015 lines 305-306 vs 347-353:
                                //   init (row r -> col j): ht==2 => ji = -qS/div1; ht==3 => ji = +qS/div1
                                //   step (row i <- col j): ht==2 => hop_r -= xi, hop_i += xr (+i * x);
                                //                          ht==3 => hop_r += xi, hop_i -= xr (-i * x)!
                                // Verify Hermitian consistency! Suppose r -> j has ht==2 (meaning d_r[n-1]<2, d_r[0]>0, so d_j[n-1]>0, d_j[0]<2).
                                // Then in row j, the reverse edge j -> r has ht==3!
                                // In init, v1[j] = M_{j,r} * Q. In step on row j, col r has ht==3, which gives (-i) * x_r = -i * Q!
                                // Matches init's ht==2 -> -i*Q!! EXACT MATCH to neg015!
                                else { hr += xi; hi -= xr; }
                            }
                            i128 ar = pv1r[i] * (i128)blk.diag[i] + hr * (i128)S_H;
                            i128 ai = pv1i[i] * (i128)blk.diag[i] + hi * (i128)S_H;
                            i128 nvr = floor_div(ar, div2) - pv0r[i];
                            i128 nvi = floor_div(ai, div2) - pv0i[i];
                            pv0r[i] = nvr;
                            pv0i[i] = nvi;
                            if (ck1) { y1r[i] += mul_shr64(ck1, nvr); y1i[i] += mul_shr64(ck1, nvi); }
                            if (ck2) { y2r[i] += mul_shr64(ck2, nvr); y2i[i] += mul_shr64(ck2, nvi); }
                        }
                        std::swap(pv0r, pv1r);
                        std::swap(pv0i, pv1i);
                    }
                    U256 ns1, ns2;
                    for (uint32_t i = 0; i < dim; ++i) {
                        ns1.add_sq(y1r[i]);
                        ns1.add_sq(y1i[i]);
                        ns2.add_sq(y2r[i]);
                        ns2.add_sq(y2i[i]);
                    }
                    tW1[tid].add_scaled_u256(rep.mult, ns1);
                    tWV1[tid].add_scaled_u256((uint64_t)rep.mult * rep.v_int, ns1);
                    tW2[tid].add_scaled_u256(rep.mult, ns2);
                    tWV2[tid].add_scaled_u256((uint64_t)rep.mult * rep.v_int, ns2);
                }
            }
        };

        std::vector<std::thread> ths;
        for (int t = 0; t < T_use; ++t) ths.emplace_back(worker, t);
        for (auto& th : ths) th.join();
        for (int t = 0; t < T_use; ++t) {
            total_W1.add_u256(tW1[t]);
            total_WV1.add_u256(tWV1[t]);
            total_W2.add_u256(tW2[t]);
            total_WV2.add_u256(tWV2[t]);
        }
    }

    const uint64_t expected_mult = pw[n];
    const uint64_t expected_v_mult = (uint64_t)n * 2ULL * pw[n - 1];
    if (total_mult != expected_mult || total_v_mult != expected_v_mult) {
        std::fprintf(stderr, "ERROR: trace count mismatch mult=%llu (exp %llu), v_mult=%llu (exp %llu)\n",
                     (unsigned long long)total_mult, (unsigned long long)expected_mult,
                     (unsigned long long)total_v_mult, (unsigned long long)expected_v_mult);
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
