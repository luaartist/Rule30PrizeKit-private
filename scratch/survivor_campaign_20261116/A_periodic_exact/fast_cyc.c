typedef unsigned char u8;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef unsigned __int128 u128;

int _DllMainCRTStartup(void* h, u32 r, void* v) { return 1; }

static inline u64 step64(u64 a, u64 b, int top) {
    return ((b >> 1) | ((b & 1ULL) << top)) ^ (b | a);
}

static inline u128 step128(u128 a, u128 b, int top) {
    return ((b >> 1) | ((b & (u128)1) << top)) ^ (b | a);
}

/*
 * Fast Brent cycle detection + 010 scan for P <= 64.
 * Returns 1 if cycle found within cap, 0 if cap exceeded.
 * Note: cap limits Phase 1 step count (same convention as enum_periodic.py).
 */
__declspec(dllexport) int brent_scan_64(
    u64 d, int P, u64 cap,
    u64 *out_mu, u64 *out_lam, u64 *out_cnt1, u64 *out_first1, u64 *out_acc
) {
    int top = P - 1;
    u64 ta = 0, tb = d;
    u64 ha = d, hb = step64(0, d, top);
    u64 power = 1, lam = 1, n = 1;

    while (ta != ha || tb != hb) {
        if (power == lam) {
            ta = ha;
            tb = hb;
            power <<= 1;
            lam = 0;
        }
        u64 nc = step64(ha, hb, top);
        ha = hb;
        hb = nc;
        lam++;
        n++;
        if (n > cap) {
            return 0;
        }
    }

    ta = 0; tb = d;
    ha = 0; hb = d;
    for (u64 i = 0; i < lam; i++) {
        u64 nc = step64(ha, hb, top);
        ha = hb;
        hb = nc;
    }
    u64 mu = 0;
    while (ta != ha || tb != hb) {
        u64 tc = step64(ta, tb, top);
        ta = tb; tb = tc;
        u64 hc = step64(ha, hb, top);
        ha = hb; hb = hc;
        mu++;
    }

    u64 a = ta, b = tb;
    u64 acc = 0, cnt1 = 0;
    u64 first1 = (u64)(-1);
    for (u64 j = 0; j < lam; j++) {
        u64 c = step64(a, b, top);
        u64 m = (~a) & b & (~c);
        acc |= m;
        if (m & 2ULL) {
            cnt1++;
            if (first1 == (u64)(-1)) first1 = mu + j;
        }
        a = b;
        b = c;
    }

    *out_mu = mu;
    *out_lam = lam;
    *out_cnt1 = cnt1;
    *out_first1 = first1;
    *out_acc = acc;
    return 1;
}

/*
 * Fast Brent cycle detection + 010 scan for 65 <= P <= 128.
 */
__declspec(dllexport) int brent_scan_128(
    u64 d_lo, u64 d_hi, int P, u64 cap,
    u64 *out_mu, u64 *out_lam, u64 *out_cnt1, u64 *out_first1, u64 *out_acc_lo, u64 *out_acc_hi
) {
    int top = P - 1;
    u128 d = ((u128)d_hi << 64) | (u128)d_lo;
    u128 ta = 0, tb = d;
    u128 ha = d, hb = step128(0, d, top);
    u64 power = 1, lam = 1, n = 1;

    while (ta != ha || tb != hb) {
        if (power == lam) {
            ta = ha;
            tb = hb;
            power <<= 1;
            lam = 0;
        }
        u128 nc = step128(ha, hb, top);
        ha = hb;
        hb = nc;
        lam++;
        n++;
        if (n > cap) {
            return 0;
        }
    }

    ta = 0; tb = d;
    ha = 0; hb = d;
    for (u64 i = 0; i < lam; i++) {
        u128 nc = step128(ha, hb, top);
        ha = hb;
        hb = nc;
    }
    u64 mu = 0;
    while (ta != ha || tb != hb) {
        u128 tc = step128(ta, tb, top);
        ta = tb; tb = tc;
        u128 hc = step128(ha, hb, top);
        ha = hb; hb = hc;
        mu++;
    }

    u128 a = ta, b = tb;
    u128 acc = 0;
    u64 cnt1 = 0;
    u64 first1 = (u64)(-1);
    for (u64 j = 0; j < lam; j++) {
        u128 c = step128(a, b, top);
        u128 m = (~a) & b & (~c);
        acc |= m;
        if ((u64)m & 2ULL) {
            cnt1++;
            if (first1 == (u64)(-1)) first1 = mu + j;
        }
        a = b;
        b = c;
    }

    *out_mu = mu;
    *out_lam = lam;
    *out_cnt1 = cnt1;
    *out_first1 = first1;
    *out_acc_lo = (u64)acc;
    *out_acc_hi = (u64)(acc >> 64);
    return 1;
}

/*
 * Checkpoints-enabled Brent or Distinguished-Points cycle detection can go here if needed,
 * plus exact column-0 extraction and next_col for Task 3!
 */
__declspec(dllexport) int extract_col0_64(
    u64 d, int P, u64 mu, u64 lam, u8 *out_col
) {
    int top = P - 1;
    u64 a = 0, b = d;
    u64 total = mu + lam;
    for (u64 i = 0; i < total; i++) {
        out_col[i] = (u8)(a & 1ULL);
        u64 c = step64(a, b, top);
        a = b;
        b = c;
    }
    return 1;
}

/*
 * Exact 4-state transducer for Task 3 (column cascade):
 * Given column pre[0..lp-1], per[0..pp-1], and d_t in {0,1},
 * computes next column c_t into out_buf (caller ensures capacity >= lp + 4*pp + 8),
 * using scratch arrays seen_k (capacity 4*pp) and seen_stamp (capacity 4*pp).
 * Sets *out_k0 and *out_k1 so pre_new = out_buf[0..k0-1], per_new = out_buf[k0..k1-1].
 * Note: does NOT minimize (or caller/C can minimize afterwards). Returns 1 on success.
 */
__declspec(dllexport) int next_col_c(
    const u8 *pre, int lp,
    const u8 *per, int pp,
    u8 dt,
    u8 *out_buf,
    int *seen_k, u32 *seen_stamp, u32 stamp,
    int *kmp_pi,
    int *out_k0, int *out_k1
) {
    out_buf[0] = 0;
    out_buf[1] = dt;
    int k = 0;
    int k0 = 0;
    while (1) {
        int j = k + 1;
        u8 x;
        if (j >= lp) {
            int ph = (j - lp) % pp;
            int idx = (((int)out_buf[k] << 1) | (int)out_buf[k + 1]) * pp + ph;
            if (seen_stamp[idx] == stamp) {
                k0 = seen_k[idx];
                break;
            }
            seen_stamp[idx] = stamp;
            seen_k[idx] = k;
            x = per[ph];
        } else {
            x = pre[j];
        }
        out_buf[k + 2] = x ^ (out_buf[k + 1] | out_buf[k]);
        k++;
    }
    int per_len = k - k0;
    /* KMP to find minimal period dividing per_len */
    if (per_len > 1) {
        const u8 *s = out_buf + k0;
        kmp_pi[0] = 0;
        for (int i = 1; i < per_len; i++) {
            int len = kmp_pi[i - 1];
            while (len > 0 && s[i] != s[len]) {
                len = kmp_pi[len - 1];
            }
            if (s[i] == s[len]) len++;
            kmp_pi[i] = len;
        }
        int p_cand = per_len - kmp_pi[per_len - 1];
        if (per_len % p_cand == 0) {
            per_len = p_cand;
        }
    }
    while (k0 > 0 && out_buf[k0 - 1] == out_buf[k0 + per_len - 1]) {
        k0--;
    }
    *out_k0 = k0;
    *out_k1 = k0 + per_len;
    return 1;
}

/* SplitMix64 mixer */
static inline u64 mix64(u64 x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline u64 hash_pair64(u64 a, u64 b) {
    return mix64(a ^ mix64(b));
}

static inline u64 hash_pair128(u128 a, u128 b) {
    u64 h1 = mix64((u64)a ^ mix64((u64)(a >> 64)));
    u64 h2 = mix64((u64)b ^ mix64((u64)(b >> 64)));
    return mix64(h1 ^ h2);
}

typedef struct {
    u64 a;
    u64 b;
    u64 k_plus_1;
} DPSlot64;

typedef struct {
    u64 a;
    u64 b;
} Ckpt64;

typedef struct {
    u64 a_lo;
    u64 a_hi;
    u64 b_lo;
    u64 b_hi;
    u64 k_plus_1;
} DPSlot128;

typedef struct {
    u64 a_lo;
    u64 a_hi;
    u64 b_lo;
    u64 b_hi;
} Ckpt128;

#define CKPT_SHIFT 16
#define CKPT_STEP (1ULL << CKPT_SHIFT)
#define CKPT_MASK (CKPT_STEP - 1ULL)

static Ckpt64 advance_from_ckpt64(const Ckpt64 *ckpts, u64 idx, int top) {
    u64 c = idx >> CKPT_SHIFT;
    u64 rem = idx & CKPT_MASK;
    u64 a = ckpts[c].a;
    u64 b = ckpts[c].b;
    for (u64 i = 0; i < rem; i++) {
        u64 nc = step64(a, b, top);
        a = b;
        b = nc;
    }
    Ckpt64 res = {a, b};
    return res;
}

static void advance_from_ckpt128(const Ckpt128 *ckpts, u64 idx, int top, u128 *out_a, u128 *out_b) {
    u64 c = idx >> CKPT_SHIFT;
    u64 rem = idx & CKPT_MASK;
    u128 a = ((u128)ckpts[c].a_hi << 64) | (u128)ckpts[c].a_lo;
    u128 b = ((u128)ckpts[c].b_hi << 64) | (u128)ckpts[c].b_lo;
    for (u64 i = 0; i < rem; i++) {
        u128 nc = step128(a, b, top);
        a = b;
        b = nc;
    }
    *out_a = a;
    *out_b = b;
}

/*
 * Distinguished Points + piggybacked Brent + Checkpoint Binary Search for P <= 64.
 * Caller provides zeroed ht of size ht_size (power of 2) and ckpts of size (cap >> 16) + 2.
 * Returns 1 if decided, 0 if cap exceeded (or ht full -> returns -1).
 */
__declspec(dllexport) int dp_scan_64(
    u64 d, int P, u64 cap,
    DPSlot64 *ht, u64 ht_size,
    Ckpt64 *ckpts,
    int dp_shift,
    u64 *out_mu, u64 *out_lam, u64 *out_cnt1, u64 *out_first1, u64 *out_acc
) {
    int top = P - 1;
    u64 ht_mask = ht_size - 1ULL;
    u64 dp_mask = (1ULL << dp_shift) - 1ULL;
    u64 max_fill = (ht_size * 3ULL) / 4ULL;
    u64 fill = 0;

    u64 a = 0, b = d;
    ckpts[0].a = a;
    ckpts[0].b = b;

    /* Also insert k=0 if it's a DP */
    {
        u64 h0 = hash_pair64(a, b);
        if ((h0 & dp_mask) == 0ULL) {
            u64 slot = (h0 >> dp_shift) & ht_mask;
            ht[slot].a = a;
            ht[slot].b = b;
            ht[slot].k_plus_1 = 1ULL;
            fill++;
        }
    }

    u64 ta = a, tb = b, ta_k = 0, power = 1;
    u64 lam = 0, upper_mu = 0;
    int found = 0;

    for (u64 k = 1; k <= cap; k++) {
        u64 c = step64(a, b, top);
        a = b;
        b = c;

        if ((k & CKPT_MASK) == 0ULL) {
            u64 ci = k >> CKPT_SHIFT;
            ckpts[ci].a = a;
            ckpts[ci].b = b;
        }

        if (a == ta && b == tb) {
            lam = k - ta_k;
            upper_mu = ta_k;
            found = 1;
            break;
        }

        u64 h = hash_pair64(a, b);
        if ((h & dp_mask) == 0ULL) {
            u64 slot = (h >> dp_shift) & ht_mask;
            while (1) {
                u64 kp1 = ht[slot].k_plus_1;
                if (kp1 == 0ULL) {
                    if (fill >= max_fill) {
                        return -1;
                    }
                    ht[slot].a = a;
                    ht[slot].b = b;
                    ht[slot].k_plus_1 = k + 1ULL;
                    fill++;
                    break;
                }
                if (ht[slot].a == a && ht[slot].b == b) {
                    u64 k_prev = kp1 - 1ULL;
                    lam = k - k_prev;
                    upper_mu = k_prev;
                    found = 1;
                    break;
                }
                slot = (slot + 1ULL) & ht_mask;
            }
            if (found) break;
        }

        if (k - ta_k == power) {
            ta = a;
            tb = b;
            ta_k = k;
            power <<= 1;
        }
    }

    if (!found) {
        return 0;
    }

    /* Binary search over checkpoints to find exact mu <= upper_mu */
    u64 mu = 0;
    u64 a_mu = 0, b_mu = d;

    Ckpt64 y0 = advance_from_ckpt64(ckpts, lam, top);
    if (y0.a == 0 && y0.b == d) {
        mu = 0;
        a_mu = 0;
        b_mu = d;
    } else {
        u64 c_hi = upper_mu >> CKPT_SHIFT;
        u64 c_start = 0;
        if (c_hi > 0) {
            u64 m_hi = c_hi << CKPT_SHIFT;
            Ckpt64 y_hi = advance_from_ckpt64(ckpts, m_hi + lam, top);
            if (y_hi.a != ckpts[c_hi].a || y_hi.b != ckpts[c_hi].b) {
                c_start = c_hi;
            } else {
                u64 lo = 0, hi = c_hi;
                while (lo + 1ULL < hi) {
                    u64 mid = (lo + hi) >> 1;
                    u64 m_mid = mid << CKPT_SHIFT;
                    Ckpt64 y_mid = advance_from_ckpt64(ckpts, m_mid + lam, top);
                    if (y_mid.a == ckpts[mid].a && y_mid.b == ckpts[mid].b) {
                        hi = mid;
                    } else {
                        lo = mid;
                    }
                }
                c_start = lo;
            }
        }
        u64 m = c_start << CKPT_SHIFT;
        u64 xa = ckpts[c_start].a, xb = ckpts[c_start].b;
        Ckpt64 yy = advance_from_ckpt64(ckpts, m + lam, top);
        u64 ya = yy.a, yb = yy.b;
        while (xa != ya || xb != yb) {
            u64 xc = step64(xa, xb, top);
            xa = xb; xb = xc;
            u64 yc = step64(ya, yb, top);
            ya = yb; yb = yc;
            m++;
        }
        mu = m;
        a_mu = xa;
        b_mu = xb;
    }

    u64 acc = 0, cnt1 = 0;
    u64 first1 = (u64)(-1);
    u64 ca = a_mu, cb = b_mu;
    for (u64 j = 0; j < lam; j++) {
        u64 cc = step64(ca, cb, top);
        u64 m = (~ca) & cb & (~cc);
        acc |= m;
        if (m & 2ULL) {
            cnt1++;
            if (first1 == (u64)(-1)) first1 = mu + j;
        }
        ca = cb;
        cb = cc;
    }

    *out_mu = mu;
    *out_lam = lam;
    *out_cnt1 = cnt1;
    *out_first1 = first1;
    *out_acc = acc;
    return 1;
}

__declspec(dllexport) int dp_scan_128(
    u64 d_lo, u64 d_hi, int P, u64 cap,
    DPSlot128 *ht, u64 ht_size,
    Ckpt128 *ckpts,
    int dp_shift,
    u64 *out_mu, u64 *out_lam, u64 *out_cnt1, u64 *out_first1, u64 *out_acc_lo, u64 *out_acc_hi
) {
    int top = P - 1;
    u64 ht_mask = ht_size - 1ULL;
    u64 dp_mask = (1ULL << dp_shift) - 1ULL;
    u64 max_fill = (ht_size * 3ULL) / 4ULL;
    u64 fill = 0;

    u128 d = ((u128)d_hi << 64) | (u128)d_lo;
    u128 a = 0, b = d;
    ckpts[0].a_lo = 0; ckpts[0].a_hi = 0;
    ckpts[0].b_lo = d_lo; ckpts[0].b_hi = d_hi;

    {
        u64 h0 = hash_pair128(a, b);
        if ((h0 & dp_mask) == 0ULL) {
            u64 slot = (h0 >> dp_shift) & ht_mask;
            ht[slot].a_lo = 0; ht[slot].a_hi = 0;
            ht[slot].b_lo = d_lo; ht[slot].b_hi = d_hi;
            ht[slot].k_plus_1 = 1ULL;
            fill++;
        }
    }

    u128 ta = a, tb = b;
    u64 ta_k = 0, power = 1;
    u64 lam = 0, upper_mu = 0;
    int found = 0;

    for (u64 k = 1; k <= cap; k++) {
        u128 c = step128(a, b, top);
        a = b;
        b = c;

        if ((k & CKPT_MASK) == 0ULL) {
            u64 ci = k >> CKPT_SHIFT;
            ckpts[ci].a_lo = (u64)a; ckpts[ci].a_hi = (u64)(a >> 64);
            ckpts[ci].b_lo = (u64)b; ckpts[ci].b_hi = (u64)(b >> 64);
        }

        if (a == ta && b == tb) {
            lam = k - ta_k;
            upper_mu = ta_k;
            found = 1;
            break;
        }

        u64 h = hash_pair128(a, b);
        if ((h & dp_mask) == 0ULL) {
            u64 slot = (h >> dp_shift) & ht_mask;
            u64 alo = (u64)a, ahi = (u64)(a >> 64);
            u64 blo = (u64)b, bhi = (u64)(b >> 64);
            while (1) {
                u64 kp1 = ht[slot].k_plus_1;
                if (kp1 == 0ULL) {
                    if (fill >= max_fill) {
                        return -1;
                    }
                    ht[slot].a_lo = alo; ht[slot].a_hi = ahi;
                    ht[slot].b_lo = blo; ht[slot].b_hi = bhi;
                    ht[slot].k_plus_1 = k + 1ULL;
                    fill++;
                    break;
                }
                if (ht[slot].a_lo == alo && ht[slot].a_hi == ahi &&
                    ht[slot].b_lo == blo && ht[slot].b_hi == bhi) {
                    u64 k_prev = kp1 - 1ULL;
                    lam = k - k_prev;
                    upper_mu = k_prev;
                    found = 1;
                    break;
                }
                slot = (slot + 1ULL) & ht_mask;
            }
            if (found) break;
        }

        if (k - ta_k == power) {
            ta = a;
            tb = b;
            ta_k = k;
            power <<= 1;
        }
    }

    if (!found) {
        return 0;
    }

    u64 mu = 0;
    u128 a_mu = 0, b_mu = d;

    u128 ya0, yb0;
    advance_from_ckpt128(ckpts, lam, top, &ya0, &yb0);
    if (ya0 == 0 && yb0 == d) {
        mu = 0;
        a_mu = 0;
        b_mu = d;
    } else {
        u64 c_hi = upper_mu >> CKPT_SHIFT;
        u64 c_start = 0;
        if (c_hi > 0) {
            u64 m_hi = c_hi << CKPT_SHIFT;
            u128 yha, yhb;
            advance_from_ckpt128(ckpts, m_hi + lam, top, &yha, &yhb);
            u128 cha = ((u128)ckpts[c_hi].a_hi << 64) | (u128)ckpts[c_hi].a_lo;
            u128 chb = ((u128)ckpts[c_hi].b_hi << 64) | (u128)ckpts[c_hi].b_lo;
            if (yha != cha || yhb != chb) {
                c_start = c_hi;
            } else {
                u64 lo = 0, hi = c_hi;
                while (lo + 1ULL < hi) {
                    u64 mid = (lo + hi) >> 1;
                    u64 m_mid = mid << CKPT_SHIFT;
                    u128 yma, ymb;
                    advance_from_ckpt128(ckpts, m_mid + lam, top, &yma, &ymb);
                    u128 cma = ((u128)ckpts[mid].a_hi << 64) | (u128)ckpts[mid].a_lo;
                    u128 cmb = ((u128)ckpts[mid].b_hi << 64) | (u128)ckpts[mid].b_lo;
                    if (yma == cma && ymb == cmb) {
                        hi = mid;
                    } else {
                        lo = mid;
                    }
                }
                c_start = lo;
            }
        }
        u64 m = c_start << CKPT_SHIFT;
        u128 xa = ((u128)ckpts[c_start].a_hi << 64) | (u128)ckpts[c_start].a_lo;
        u128 xb = ((u128)ckpts[c_start].b_hi << 64) | (u128)ckpts[c_start].b_lo;
        u128 ya, yb;
        advance_from_ckpt128(ckpts, m + lam, top, &ya, &yb);
        while (xa != ya || xb != yb) {
            u128 xc = step128(xa, xb, top);
            xa = xb; xb = xc;
            u128 yc = step128(ya, yb, top);
            ya = yb; yb = yc;
            m++;
        }
        mu = m;
        a_mu = xa;
        b_mu = xb;
    }

    u128 acc = 0;
    u64 cnt1 = 0;
    u64 first1 = (u64)(-1);
    u128 ca = a_mu, cb = b_mu;
    for (u64 j = 0; j < lam; j++) {
        u128 cc = step128(ca, cb, top);
        u128 m = (~ca) & cb & (~cc);
        acc |= m;
        if ((u64)m & 2ULL) {
            cnt1++;
            if (first1 == (u64)(-1)) first1 = mu + j;
        }
        ca = cb;
        cb = cc;
    }

    *out_mu = mu;
    *out_lam = lam;
    *out_cnt1 = cnt1;
    *out_first1 = first1;
    *out_acc_lo = (u64)acc;
    *out_acc_hi = (u64)(acc >> 64);
    return 1;
}
