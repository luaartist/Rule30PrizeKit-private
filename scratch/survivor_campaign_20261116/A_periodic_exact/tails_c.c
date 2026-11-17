typedef unsigned char u8;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef unsigned __int128 u128;

int _DllMainCRTStartup(void* h, u32 r, void* v) { return 1; }

static inline u64 step64(u64 a, u64 b, int top) {
    return ((b >> 1) | ((b & 1ULL) << top)) ^ (b | a);
}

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

__declspec(dllexport) int prefix_pass_c(const u8 *pre, int lp, u8 dt, u8 *out_buf) {
    out_buf[0] = 0;
    out_buf[1] = dt;
    for (int k = 0; k <= lp - 2; k++) {
        out_buf[k + 2] = pre[k + 1] ^ (out_buf[k + 1] | out_buf[k]);
    }
    return ((int)out_buf[lp - 1] << 1) | (int)out_buf[lp];
}

__declspec(dllexport) int tail_cycle_c(
    int s, const u8 *per, int pp,
    u8 *tail_buf,
    int *seen_k, u32 *seen_stamp, u32 stamp,
    int *kmp_pi,
    int *out_m0, int *out_m1
) {
    tail_buf[0] = (u8)((s >> 1) & 1);
    tail_buf[1] = (u8)(s & 1);
    int m = 0;
    int ph = 0;
    int m0 = 0;
    while (1) {
        int idx = (((int)tail_buf[m] << 1) | (int)tail_buf[m + 1]) * pp + ph;
        if (seen_stamp[idx] == stamp) {
            m0 = seen_k[idx];
            break;
        }
        seen_stamp[idx] = stamp;
        seen_k[idx] = m;
        tail_buf[m + 2] = per[ph] ^ (tail_buf[m + 1] | tail_buf[m]);
        m++;
        ph++;
        if (ph == pp) ph = 0;
    }
    int per_len = m - m0;
    if (per_len > 1) {
        const u8 *str = tail_buf + m0;
        kmp_pi[0] = 0;
        for (int i = 1; i < per_len; i++) {
            int len = kmp_pi[i - 1];
            while (len > 0 && str[i] != str[len]) {
                len = kmp_pi[len - 1];
            }
            if (str[i] == str[len]) len++;
            kmp_pi[i] = len;
        }
        int p_cand = per_len - kmp_pi[per_len - 1];
        if (per_len % p_cand == 0) {
            per_len = p_cand;
        }
    }
    *out_m0 = m0;
    *out_m1 = m0 + per_len;
    return 1;
}

__declspec(dllexport) u64 has010_cyclic_c(const u8 *per, int pp) {
    if (pp < 3) {
        u64 cnt = 0;
        for (int i = 0; i < pp; i++) {
            if (per[i] == 0 && per[(i + 1) % pp] == 1 && per[(i + 2) % pp] == 0) cnt++;
        }
        return cnt;
    }
    u64 cnt = 0;
    for (int i = 0; i <= pp - 3; i++) {
        if (per[i] == 0 && per[i + 1] == 1 && per[i + 2] == 0) cnt++;
    }
    if (per[pp - 2] == 0 && per[pp - 1] == 1 && per[0] == 0) cnt++;
    if (per[pp - 1] == 0 && per[0] == 1 && per[1] == 0) cnt++;
    return cnt;
}

__declspec(dllexport) int minimize_kmp_c(const u8 *per, int pp, int *kmp_pi) {
    if (pp <= 1) return pp;
    kmp_pi[0] = 0;
    for (int i = 1; i < pp; i++) {
        int len = kmp_pi[i - 1];
        while (len > 0 && per[i] != per[len]) {
            len = kmp_pi[len - 1];
        }
        if (per[i] == per[len]) len++;
        kmp_pi[i] = len;
    }
    int p_cand = pp - kmp_pi[pp - 1];
    return (pp % p_cand == 0) ? p_cand : pp;
}

/*
 * Check if 4-state transducer driven by per[0..pp-1] globally synchronizes within 2 laps.
 * If yes: populates out_sync[0..pp-1] with the unique attracting cycle bits (length pp),
 * and returns 1. Otherwise returns 0 (non-synchronizing or multi-lap period).
 */
__declspec(dllexport) int try_global_sync_c(const u8 *per, int pp, u8 *out_sync) {
    u32 mask = 0xFU; /* bit s set iff state s in {0,1,2,3} reachable */
    for (int lap = 0; lap < 2; lap++) {
        for (int ph = 0; ph < pp; ph++) {
            u8 x = per[ph];
            u32 nmask = 0;
            for (int s = 0; s < 4; s++) {
                if ((mask >> s) & 1U) {
                    int b0 = s >> 1;
                    int b1 = s & 1;
                    int b2 = x ^ (b1 | b0);
                    int ns = (b1 << 1) | b2;
                    nmask |= (1U << ns);
                }
            }
            mask = nmask;
        }
        if (mask == 1U || mask == 2U || mask == 4U || mask == 8U) {
            int s = (mask == 1U) ? 0 : (mask == 2U) ? 1 : (mask == 4U) ? 2 : 3;
            for (int ph = 0; ph < pp; ph++) {
                int b0 = s >> 1;
                int b1 = s & 1;
                out_sync[ph] = (u8)b1;
                int b2 = per[ph] ^ (b1 | b0);
                s = (b1 << 1) | b2;
            }
            return 1;
        }
    }
    return 0;
}

/*
 * Step (s, ph = rot) on per[0..pp-1] until s == target_s(qph) where
 * target_s(qph) = (sync_out[(qph - 1) mod q] << 1) | sync_out[qph].
 * Writes z_buf[m] = (s >> 1) including the winning m (so z_buf[0..m] precedes sync_out[qph..]).
 * Sets *out_m = m and *out_rot_next = qph.
 */
__declspec(dllexport) int follow_to_sync_c(
    int s, int rot,
    const u8 *per, int pp,
    const u8 *sync_out, int q,
    u8 *z_buf,
    int *out_m, int *out_rot_next
) {
    int ph = rot;
    int qph = rot % q;
    int qph_prev = (qph == 0) ? (q - 1) : (qph - 1);
    int m = 0;
    int max_steps = 3 * pp + 4;
    while (m <= max_steps) {
        int b0 = s >> 1;
        int b1 = s & 1;
        z_buf[m] = (u8)b0;
        int target_s = ((int)sync_out[qph_prev] << 1) | (int)sync_out[qph];
        if (s == target_s) {
            *out_m = m;
            *out_rot_next = qph;
            return 1;
        }
        int b2 = per[ph] ^ (b1 | b0);
        s = (b1 << 1) | b2;
        m++;
        ph++;
        if (ph == pp) ph = 0;
        qph_prev = qph;
        qph++;
        if (qph == q) qph = 0;
    }
    return 0;
}

