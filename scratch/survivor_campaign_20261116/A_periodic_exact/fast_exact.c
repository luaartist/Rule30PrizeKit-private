#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

typedef unsigned __int128 u128;

static inline uint64_t step64(uint64_t a, uint64_t b, int top) {
    return ((b >> 1) | ((b & 1ULL) << top)) ^ (b | a);
}

static inline u128 step128(u128 a, u128 b, int top) {
    return ((b >> 1) | ((b & 1) << top)) ^ (b | a);
}

/* Returns 1 if cycle found within cap steps, 0 if cap exceeded.
 * Output: mu, lam, cnt1 (row-1 010s in cycle), first1 (UINT64_MAX if none),
 * acc_lo, acc_hi (bitmask of t in [0, P) having 010 in cycle).
 */
EXPORT int analyze_periodic(
    uint64_t d_lo, uint64_t d_hi, int P, uint64_t cap,
    uint64_t *out_mu, uint64_t *out_lam,
    uint64_t *out_cnt1, uint64_t *out_first1,
    uint64_t *out_acc_lo, uint64_t *out_acc_hi
) {
    if (P <= 64) {
        int top = P - 1;
        uint64_t d = d_lo;
        uint64_t ta = 0, tb = d;
        uint64_t ha = d, hb = step64(0, d, top);
        uint64_t power = 1, lam = 1, n = 1;
        while (ta != ha || tb != hb) {
            if (power == lam) {
                ta = ha; tb = hb;
                power <<= 1;
                lam = 0;
            }
            if (n >= cap) return 0;
            uint64_t rem = cap - n;
            uint64_t chunk = power - lam;
            if (chunk > rem) chunk = rem;
            uint64_t limit = lam + chunk;
            uint64_t start_lam = lam;
            while (lam < limit) {
                uint64_t hc = step64(ha, hb, top);
                ha = hb; hb = hc;
                lam++;
                if (ta == ha && tb == hb) {
                    goto found64;
                }
            }
            n += (lam - start_lam);
        }
    found64:;
        ta = 0; tb = d;
        ha = 0; hb = d;
        for (uint64_t i = 0; i < lam; i++) {
            uint64_t hc = step64(ha, hb, top);
            ha = hb; hb = hc;
        }
        uint64_t mu = 0;
        while (ta != ha || tb != hb) {
            uint64_t tc = step64(ta, tb, top);
            ta = tb; tb = tc;
            uint64_t hc = step64(ha, hb, top);
            ha = hb; hb = hc;
            mu++;
        }
        uint64_t acc = 0, cnt1 = 0, first1 = UINT64_MAX;
        uint64_t a = ta, b = tb;
        for (uint64_t j = 0; j < lam; j++) {
            uint64_t c = step64(a, b, top);
            uint64_t m = (~a) & b & (~c);
            acc |= m;
            if (m & 2ULL) {
                cnt1++;
                if (first1 == UINT64_MAX) first1 = mu + j;
            }
            a = b; b = c;
        }
        *out_mu = mu;
        *out_lam = lam;
        *out_cnt1 = cnt1;
        *out_first1 = first1;
        *out_acc_lo = acc;
        *out_acc_hi = 0;
        return 1;
    } else {
        int top = P - 1;
        u128 d = ((u128)d_hi << 64) | (u128)d_lo;
        u128 ta = 0, tb = d;
        u128 ha = d, hb = step128(0, d, top);
        uint64_t power = 1, lam = 1, n = 1;
        while (ta != ha || tb != hb) {
            if (power == lam) {
                ta = ha; tb = hb;
                power <<= 1;
                lam = 0;
            }
            if (n >= cap) return 0;
            uint64_t rem = cap - n;
            uint64_t chunk = power - lam;
            if (chunk > rem) chunk = rem;
            uint64_t limit = lam + chunk;
            uint64_t start_lam = lam;
            while (lam < limit) {
                u128 hc = step128(ha, hb, top);
                ha = hb; hb = hc;
                lam++;
                if (ta == ha && tb == hb) {
                    goto found128;
                }
            }
            n += (lam - start_lam);
        }
    found128:;
        ta = 0; tb = d;
        ha = 0; hb = d;
        for (uint64_t i = 0; i < lam; i++) {
            u128 hc = step128(ha, hb, top);
            ha = hb; hb = hc;
        }
        uint64_t mu = 0;
        while (ta != ha || tb != hb) {
            u128 tc = step128(ta, tb, top);
            ta = tb; tb = tc;
            u128 hc = step128(ha, hb, top);
            ha = hb; hb = hc;
            mu++;
        }
        u128 acc = 0;
        uint64_t cnt1 = 0, first1 = UINT64_MAX;
        u128 a = ta, b = tb;
        for (uint64_t j = 0; j < lam; j++) {
            u128 c = step128(a, b, top);
            u128 m = (~a) & b & (~c);
            acc |= m;
            if (m & (u128)2) {
                cnt1++;
                if (first1 == UINT64_MAX) first1 = mu + j;
            }
            a = b; b = c;
        }
        *out_mu = mu;
        *out_lam = lam;
        *out_cnt1 = cnt1;
        *out_first1 = first1;
        *out_acc_lo = (uint64_t)acc;
        *out_acc_hi = (uint64_t)(acc >> 64);
        return 1;
    }
}

EXPORT void advance_steps(
    uint64_t d_lo, uint64_t d_hi, int P, uint64_t steps,
    uint64_t *out_a_lo, uint64_t *out_a_hi
) {
    int top = P - 1;
    if (P <= 64) {
        uint64_t a = 0, b = d_lo;
        for (uint64_t k = 0; k < steps; k++) {
            uint64_t c = step64(a, b, top);
            a = b; b = c;
        }
        *out_a_lo = a;
        *out_a_hi = 0;
    } else {
        u128 a = 0, b = ((u128)d_hi << 64) | (u128)d_lo;
        for (uint64_t k = 0; k < steps; k++) {
            u128 c = step128(a, b, top);
            a = b; b = c;
        }
        *out_a_lo = (uint64_t)a;
        *out_a_hi = (uint64_t)(a >> 64);
    }
}

/* Compute exact column-cascade row 1 for actual prefix + periodic tail.
 * Inputs:
 *   u_arr[0..b]: uint8_t array of u_empty(s)
 *   tail[0..L-1]: uint8_t array (0 or 1), L >= 1
 *   b: black index >= 0
 *   cap: Brent cap for initial periodic column 0
 * Outputs:
 *   out_mu, out_lam, out_lp (row1 preperiod), out_pp (row1 period),
 *   out_occ_cnt (number of 010 in one period, cyclic), out_max_pp.
 * Returns 1 on success, 0 on cap exceeded, -1 on alloc failure.
 */
static size_t minimize_period(const uint8_t *buf, size_t n) {
    size_t p = n;
    size_t tmp = n;
    for (size_t f = 2; f * f <= tmp; f++) {
        if (tmp % f == 0) {
            while (tmp % f == 0) tmp /= f;
            while (p % f == 0) {
                size_t d = p / f;
                if (memcmp(buf, buf + d, p - d) == 0) {
                    p = d;
                } else {
                    break;
                }
            }
        }
    }
    if (tmp > 1) {
        size_t f = tmp;
        while (p % f == 0) {
            size_t d = p / f;
            if (memcmp(buf, buf + d, p - d) == 0) {
                p = d;
            } else {
                break;
            }
        }
    }
    return p;
}

EXPORT int compute_tail_row1(
    const uint8_t *u_arr, size_t b,
    const uint8_t *tail, size_t L,
    uint64_t cap,
    uint64_t *out_mu, uint64_t *out_lam,
    size_t *out_lp, size_t *out_pp,
    size_t *out_occ_cnt, size_t *out_max_pp
) {
    size_t P = 2 * L;
    if (P > 64) return -2;
    int top = (int)P - 1;
    uint64_t e_bits = 0;
    for (size_t tau = 0; tau < P; tau++) {
        uint64_t bit = (tau % 2 == 0) ? 1ULL : (uint64_t)(1 - tail[(tau / 2) % L]);
        e_bits |= bit << tau;
    }

    /* Brent on e_bits */
    uint64_t ta = 0, tb = e_bits;
    uint64_t ha = e_bits, hb = step64(0, e_bits, top);
    uint64_t power = 1, lam = 1, n = 1;
    while (ta != ha || tb != hb) {
        if (power == lam) {
            ta = ha; tb = hb;
            power <<= 1;
            lam = 0;
        }
        if (n >= cap) return 0;
        uint64_t rem = cap - n;
        uint64_t chunk = power - lam;
        if (chunk > rem) chunk = rem;
        uint64_t limit = lam + chunk;
        uint64_t start_lam = lam;
        while (lam < limit) {
            uint64_t hc = step64(ha, hb, top);
            ha = hb; hb = hc;
            lam++;
            if (ta == ha && tb == hb) goto found_tail;
        }
        n += (lam - start_lam);
    }
found_tail:;
    ta = 0; tb = e_bits;
    ha = 0; hb = e_bits;
    for (uint64_t i = 0; i < lam; i++) {
        uint64_t hc = step64(ha, hb, top);
        ha = hb; hb = hc;
    }
    uint64_t mu = 0;
    while (ta != ha || tb != hb) {
        uint64_t tc = step64(ta, tb, top);
        ta = tb; tb = tc;
        uint64_t hc = step64(ha, hb, top);
        ha = hb; hb = hc;
        mu++;
    }
    *out_mu = mu;
    *out_lam = lam;

    /* Initial column 0 */
    size_t init_len = (size_t)(mu + lam);
    size_t cap_buf = init_len + 4 * (size_t)lam + 65536;
    uint8_t *pre = (uint8_t *)malloc(cap_buf);
    uint8_t *per = (uint8_t *)malloc(cap_buf);
    uint8_t *out = (uint8_t *)malloc(cap_buf);
    size_t seen_cap = 4 * (size_t)lam + 4096;
    uint64_t *seen = (uint64_t *)calloc(seen_cap, sizeof(uint64_t));
    if (!pre || !per || !out || !seen) {
        free(pre); free(per); free(out); free(seen);
        return -1;
    }

    uint64_t ca = 0, cb = e_bits;
    for (size_t k = 0; k < init_len; k++) {
        out[k] = (uint8_t)(ca & 1ULL);
        uint64_t cc = step64(ca, cb, top);
        ca = cb; cb = cc;
    }
    size_t pp = minimize_period(out + mu, (size_t)lam);
    size_t lp = (size_t)mu;
    memcpy(per, out + mu, pp);
    if (lp > 0) memcpy(pre, out, lp);
    size_t pos_pull = pp - 1;
    while (lp > 0 && pre[lp - 1] == per[pos_pull]) {
        lp--;
        pos_pull = (pos_pull == 0) ? (pp - 1) : (pos_pull - 1);
    }
    size_t start_rot = (pos_pull + 1) % pp;
    if (start_rot != 0) {
        memcpy(out, per + start_rot, pp - start_rot);
        memcpy(out + (pp - start_rot), per, start_rot);
        memcpy(per, out, pp);
    }

    size_t max_pp = pp;
    size_t T0 = 2 * (b + 1);
    uint32_t gen = 1;

    for (size_t t = T0 - 1; t >= 1; t--) {
        uint8_t dt = (t % 2 == 0) ? 1 : (uint8_t)(1 - u_arr[t / 2]);
        /* Ensure lp >= 1 by shifting 1 bit from per if lp == 0 */
        if (lp == 0) {
            pre[0] = per[0];
            lp = 1;
            if (pp > 1) {
                uint8_t first = per[0];
                memmove(per, per + 1, pp - 1);
                per[pp - 1] = first;
            }
        }
        size_t need_buf = lp + 4 * pp + 16;
        if (need_buf > cap_buf) {
            cap_buf = need_buf * 2;
            uint8_t *np = (uint8_t *)realloc(pre, cap_buf);
            uint8_t *nq = (uint8_t *)realloc(per, cap_buf);
            uint8_t *no = (uint8_t *)realloc(out, cap_buf);
            if (!np || !nq || !no) {
                free(np ? np : pre); free(nq ? nq : per); free(no ? no : out); free(seen);
                return -1;
            }
            pre = np; per = nq; out = no;
        }
        size_t need_seen = 4 * pp;
        if (need_seen > seen_cap) {
            seen_cap = need_seen * 2;
            uint64_t *ns = (uint64_t *)realloc(seen, seen_cap * sizeof(uint64_t));
            if (!ns) { free(pre); free(per); free(out); free(seen); return -1; }
            seen = ns;
            memset(seen, 0, seen_cap * sizeof(uint64_t));
            gen = 1;
        } else {
            gen++;
            if (gen == 0) {
                memset(seen, 0, seen_cap * sizeof(uint64_t));
                gen = 1;
            }
        }

        out[0] = 0;
        out[1] = dt;
        uint8_t a = 0, bbit = dt;
        for (size_t k = 0; k + 1 < lp; k++) {
            uint8_t c = pre[k + 1] ^ (bbit | a);
            out[k + 2] = c;
            a = bbit; bbit = c;
        }

        uint64_t tag = ((uint64_t)gen) << 32;
        size_t k = lp - 1;
        size_t ph = 0;
        size_t k0 = 0;
        while (1) {
            uint8_t st = (uint8_t)((a << 1) | bbit);
            size_t idx = (ph << 2) | st;
            uint64_t entry = seen[idx];
            if ((uint32_t)(entry >> 32) == gen) {
                k0 = (size_t)(entry & 0xFFFFFFFFULL);
                break;
            }
            seen[idx] = tag | (uint64_t)k;
            uint8_t c = per[ph] ^ (bbit | a);
            out[k + 2] = c;
            a = bbit; bbit = c;
            k++;
            ph++;
            if (ph == pp) ph = 0;
        }

        size_t new_lp = k0;
        size_t raw_pp = k - k0;
        size_t new_pp = minimize_period(out + k0, raw_pp);
        if (new_pp > max_pp) max_pp = new_pp;

        /* Pull back pre */
        size_t pos = new_pp - 1;
        while (new_lp > 0 && out[new_lp - 1] == out[k0 + pos]) {
            new_lp--;
            pos = (pos == 0) ? (new_pp - 1) : (pos - 1);
        }
        size_t rot = (pos + 1) % new_pp;
        if (new_lp > 0) memcpy(pre, out, new_lp);
        if (rot == 0) {
            memcpy(per, out + k0, new_pp);
        } else {
            memcpy(per, out + k0 + rot, new_pp - rot);
            memcpy(per + (new_pp - rot), out + k0, rot);
        }
        lp = new_lp;
        pp = new_pp;
    }

    size_t occ = 0;
    for (size_t i = 0; i < pp; i++) {
        size_t i1 = (i + 1 == pp) ? 0 : (i + 1);
        size_t i2 = (i1 + 1 == pp) ? 0 : (i1 + 1);
        if (per[i] == 0 && per[i1] == 1 && per[i2] == 0) occ++;
    }

    *out_lp = lp;
    *out_pp = pp;
    *out_occ_cnt = occ;
    *out_max_pp = max_pp;

    free(pre); free(per); free(out); free(seen);
    return 1;
}
