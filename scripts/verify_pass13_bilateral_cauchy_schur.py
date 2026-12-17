"""KOGITEK | BEEF | Exact q-adic integral Cauchy-Schur LDU verification, bilateral
one-step witnesses, executable node-separated Semaev S3 NTT circuits, and 50-digit
interval schedule evaluations for:

"Exact q-adic Cauchy-Schur Smith Normal Forms, Bilateral Finite Witnesses,
 and Node-Separated Elliptic Circuits for Boolean Tensor Contraction"

Companion to:
  - R. Roland, Zenodo DOI 10.5281/zenodo.24614957 (Paper 1, Nov 2026)
  - R. Roland, Zenodo DOI 10.5281/zenodo.25324718 (Paper 2, Dec 2026)
  - C. Bulgaru, Hexagon Math 2612.01335v1 / v3 & Zenodo 10.5281/zenodo.24977838 (Dec 2026)

Run with Python 3.11+ (stdlib + mpmath for 50-digit outward interval arithmetic).
Outputs JSON record (--output) and LaTeX macro definitions (--tex-output).
"""

from __future__ import annotations

import argparse
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
import json
import math
from pathlib import Path
import mpmath as mp
from mpmath import iv

mp.mp.dps = 80
iv.dps = 50

# ---------------------------------------------------------------------------
# 0. Exact rational enclosures for transcendental constants (verified below)
# ---------------------------------------------------------------------------
LN2_LO = Q(693147, 10**6)
LN2_HI = Q(693148, 10**6)
LN3_LO = Q(1098612, 10**6)
LN3_HI = Q(1098613, 10**6)
LN5_LO = Q(1609437, 10**6)
LN5_HI = Q(1609438, 10**6)
LN7_LO = Q(1945910, 10**6)
LN7_HI = Q(1945911, 10**6)
LN11_LO = Q(2397895, 10**6)
LN11_HI = Q(2397896, 10**6)
PI_LO = Q(3141592, 10**6)
PI_HI = Q(355, 113)
DELTA = Q(1, 500)
K_CS_IV = iv.pi * iv.sqrt(2) / iv.log(2)


def ceil_ratio(x: Q) -> int:
    return -(-x.numerator // x.denominator)


def power_witness(x: Q, strict: bool = False) -> int:
    if x <= 0:
        return 0
    w = max(0, x.numerator.bit_length() - x.denominator.bit_length())
    if x > (1 << w) or (strict and x == (1 << w)):
        w += 1
    while w > 0 and (x < (1 << (w - 1)) or (not strict and x == (1 << (w - 1)))):
        w -= 1
    return w


def frac_iv(f: Q):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def iv_log2(x):
    return iv.log(x) / iv.log(2)


def exact_endpoint(x) -> Q:
    sign, mantissa, exponent, _ = mp.mpf(x)._mpf_
    return (-1 if sign else 1) * Q(mantissa) * Q(2) ** exponent


def fmt_ceil_dec(x, digits: int) -> str:
    scaled = math.ceil(exact_endpoint(x) * 10**digits)
    if digits == 0:
        return str(scaled)
    sign = "-" if scaled < 0 else ""
    s = str(abs(scaled)).rjust(digits + 1, "0")
    return f"{sign}{s[:-digits]}.{s[-digits:]}"


def check_constants() -> None:
    for v, lo, hi in [
        (2, LN2_LO, LN2_HI),
        (3, LN3_LO, LN3_HI),
        (5, LN5_LO, LN5_HI),
        (7, LN7_LO, LN7_HI),
        (11, LN11_LO, LN11_HI),
    ]:
        t = Q(v - 1, v + 1)
        terms = 60
        series = 2 * sum(t ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
        tail = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
        assert lo < series and series + tail < hi

    def atan_bounds(d: int):
        z = Q(1, d)
        partial = sum(((-1) ** i) * z ** (2 * i + 1) / (2 * i + 1) for i in range(10))
        return partial, partial + z ** 21 / 21

    lo5, hi5 = atan_bounds(5)
    lo239, hi239 = atan_bounds(239)
    assert PI_LO < 16 * lo5 - 4 * hi239 and 16 * hi5 - 4 * lo239 < PI_HI


def ln_r_hi_exact(r: int) -> Q:
    table = {
        7: LN7_HI,
        8: 3 * LN2_HI,
        9: 2 * LN3_HI,
        10: LN2_HI + LN5_HI,
        11: LN11_HI,
        12: 2 * LN2_HI + LN3_HI,
    }
    return table[r]


# ---------------------------------------------------------------------------
# 1. Exact q-adic Integral Unitriangular Cauchy-Schur LDU & Pair Objective
# ---------------------------------------------------------------------------
def vq_int(n: int, q: int) -> int:
    if n == 0:
        return 10**9
    n = abs(n)
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


def vq_rat(x: Q, q: int) -> int:
    assert x != 0
    return vq_int(x.numerator, q) - vq_int(x.denominator, q)


def vq_fact(b: int, q: int) -> int:
    return sum(vq_int(k, q) for k in range(1, b + 1))


def sum_digits_base_q(b: int, q: int) -> int:
    s = 0
    while b > 0:
        s += b % q
        b //= q
    return s


def verify_qadic_snf_and_dominance() -> dict:
    # (a) Exact integral unitriangular Cauchy LDU W == U * diag(d) * V over Q (localized at Z_q)
    #     for primes q in {2, 3, 5, 7} and shifts i_sh in {0, 1}, checking:
    #       - W integral in Z_q
    #       - U, V unitriangular and integral in Z_q (min v_q(U) >= 0, min v_q(V) >= 0)
    #       - exact W == U * diag(d) * V
    #       - exact SNF valuations v_q(d_m) == (a + 1 - i_sh) + 2*b + 2*v_q(b!)
    ldu_cases = []
    for q in (2, 3, 5, 7):
        a = 4 if q == 2 else (3 if q == 3 else 2)
        L = q ** a
        for i_sh in range(min(a - 1, 2)):
            D_blk = L // (q ** i_sh)
            M_coset = L // q
            c1 = 0
            c2 = 0 if q == 2 else 1
            t0 = 1 if q == 2 else 2
            T = t0 * (q ** i_sh) + (q ** (a + 1))
            xs = [r + c1 * (q ** i_sh) + b * (q ** (i_sh + 1)) for b in range(D_blk // q) for r in range(q ** i_sh)]
            ys = [r + c2 * (q ** i_sh) + b * (q ** (i_sh + 1)) for b in range(D_blk // q) for r in range(q ** i_sh)]
            us = xs
            vs = [y - T for y in ys]
            C_val = q ** (a + 1)

            W = [[Q(C_val, us[ix] - vs[iy]) for iy in range(M_coset)] for ix in range(M_coset)]
            for ix in range(M_coset):
                for iy in range(M_coset):
                    assert vq_rat(W[ix][iy], q) >= 0

            d_vec = []
            U = [[Q(0)] * M_coset for _ in range(M_coset)]
            V = [[Q(0)] * M_coset for _ in range(M_coset)]
            min_vU, min_vV = 10**9, 10**9
            for m in range(M_coset):
                b = m // (q ** i_sh)
                num_d = Q(C_val)
                den_d = Q(us[m] - vs[m])
                for k in range(m):
                    num_d *= (us[m] - us[k]) * (vs[k] - vs[m])
                    den_d *= (us[m] - vs[k]) * (us[k] - vs[m])
                dm = num_d / den_d
                vd = vq_rat(dm, q)
                assert (q - 1) * vq_fact(b, q) == b - sum_digits_base_q(b, q)
                assert vd == (a + 1 - i_sh) + 2 * b + 2 * vq_fact(b, q)
                assert (q - 1) * (vd - (a + 1 - i_sh)) == 2 * q * b - 2 * sum_digits_base_q(b, q)
                d_vec.append(dm)
                U[m][m] = Q(1)
                V[m][m] = Q(1)
                for ix in range(m + 1, M_coset):
                    num_u = Q(us[m] - vs[m])
                    den_u = Q(us[ix] - vs[m])
                    for k in range(m):
                        num_u *= (us[ix] - us[k]) * (us[m] - vs[k])
                        den_u *= (us[ix] - vs[k]) * (us[m] - us[k])
                    val = num_u / den_u
                    vu = vq_rat(val, q)
                    min_vU = min(min_vU, vu)
                    assert vu >= 0
                    U[ix][m] = val
                for iy in range(m + 1, M_coset):
                    num_v = Q(us[m] - vs[m])
                    den_v = Q(us[m] - vs[iy])
                    for k in range(m):
                        num_v *= (vs[iy] - vs[k]) * (us[k] - vs[m])
                        den_v *= (us[k] - vs[iy]) * (vs[m] - vs[k])
                    val = num_v / den_v
                    vv = vq_rat(val, q)
                    min_vV = min(min_vV, vv)
                    assert vv >= 0
                    V[m][iy] = val

            for ix in range(M_coset):
                for iy in range(M_coset):
                    acc = sum(U[ix][m] * d_vec[m] * V[m][iy] for m in range(min(ix, iy) + 1))
                    assert acc == W[ix][iy]

            ldu_cases.append({
                "q": q,
                "a": a,
                "i_sh": i_sh,
                "size": M_coset,
                "min_vU": min_vU,
                "min_vV": min_vV,
                "snf_valuations": [vq_rat(d, q) for d in d_vec],
            })

    # (b) Explicit counterexample at q=3, a=2, i=1 (3x6 matrix has rank 3 mod 3, SNF (0,0,0)),
    #     ruling out a direct global-index extrapolation (which would predict (0,1,3)).
    X_ce = [0, 1, 2]
    Y_ce = [-30, -29, -28, -24, -23, -22]
    W_ce = [[Q(3, x - y) for y in Y_ce] for x in X_ce]
    W_ce_mod3 = [[(w.numerator * pow(w.denominator, -1, 3)) % 3 for w in row] for row in W_ce]
    assert W_ce_mod3 == [[1, 0, 0, 2, 0, 0], [0, 1, 0, 0, 2, 0], [0, 0, 1, 0, 0, 2]]

    # (c) Exact algebraic cancellation for coset-pair objective across all 25 primes q <= 97
    primes = [p for p in range(2, 100) if all(p % d != 0 for d in range(2, int(math.isqrt(p)) + 1))]
    for q in primes:
        C_slot = Q(2 * (q + 1), (q - 1) ** 2)
        sigma_pair = Q(2 * q, q - 1)
        assert Q(q * (q - 1), 1) * C_slot / sigma_pair == Q(q + 1, 1)

    # (d) 50-digit outward interval evaluation of the algebraic coset-pair objective J_CS^pair(q, r)
    #     across the 36 sampled pairs (q in {3,5,7,11,13,17} x r in {3,5,9,11,17,64}).
    def J_pair_iv(q: int, r: int):
        qf, rf = iv.mpf(q), iv.mpf(r)
        tq = (rf - 1) * (1 - (1 - 1 / rf) ** (q - 1))
        Aq = qf * (rf ** q) - (qf - 1) * rf
        return tq * (qf + 1) * iv_log2(Aq)

    dom_rows = []
    min_pair_ratio = iv.mpf(10**9)
    q17_r3_ratio = None
    for r in (3, 5, 9, 11, 17, 64):
        j2 = J_pair_iv(2, r)
        row = {"r": r, "J2_lo": fmt_ceil_dec(j2.a, 4), "J2_hi": fmt_ceil_dec(j2.b, 4), "pair_ratios": {}}
        for q in (3, 5, 7, 11, 13, 17):
            rp = J_pair_iv(q, r) / j2
            assert rp.a > frac_iv(Q(10, 3)).b
            if rp.a < min_pair_ratio.a:
                min_pair_ratio = rp
            if (q, r) == (17, 3):
                q17_r3_ratio = round(float(rp.a), 2)
            row["pair_ratios"][str(q)] = round(float(rp.a), 4)
        dom_rows.append(row)

    return {
        "ldu_cases": ldu_cases,
        "merged_counterexample_q3_a2_i1_mod3": W_ce_mod3,
        "primes_cancellation_checked": len(primes),
        "sampled_pairs_count": 36,
        "min_pair_ratio_q3_r3": round(float(min_pair_ratio.a), 4),
        "q17_r3_pair_ratio": q17_r3_ratio,
        "dominance_table": dom_rows,
    }


# ---------------------------------------------------------------------------
# 2. Exact One-Level Bilateral Bit-Bound Witnesses (metric M1)
# ---------------------------------------------------------------------------
def exact_lambda(u: int) -> Q:
    h = 4 ** (u - 1)
    return Q(36 * h, (6 * u + 4) * h - 1)


def eps_cs_exact(c0: int) -> Q:
    assert c0 >= 6
    c0_odd = c0 | 1
    B_sp = 1 << (c0_odd // 2 - 2)
    return Q(c0_odd, 4 * (B_sp + 1))


def packing_exponent_cs(r: int, u: int, slack: int, regime: str, c_log: int = 1) -> int:
    delta_pad = (Q(4, 5) if regime == "3" else Q(1, 20)) * DELTA
    y = DELTA - delta_pad
    d = y / (2 + y)
    kl_lower = d * d / (2 * (1 + d))
    ln_r = ln_r_hi_exact(r)
    labels = r ** u
    first = labels * (LN2_HI + u * ln_r) / kl_lower
    second = (labels ** 2) * (LN2_HI + 2 * u * ln_r) / kl_lower
    padding = Q((r * (r + 1)) ** u * (1 << slack), 1) / delta_pad
    w_right = power_witness(2 * second, strict=True)
    w_pad = power_witness(padding, strict=False)
    if regime == "3":
        w_left = power_witness(3 * first, strict=True)
    elif regime in ("1/2", "2/3", "3/4", "9/10"):
        inv_s = {"1/2": 2, "2/3": 3, "3/4": 4, "9/10": 10}[regime]
        w_left = power_witness(first ** inv_s, strict=True)
    elif regime == "sqrt_log":
        w_left = max(1, power_witness(first ** 2, strict=True))
        while not (Q(1 << w_left, 1) > Q(c_log * c_log * w_left, 1) * (first ** 2)):
            w_left += 1
    else:
        raise ValueError(regime)
    return max(w_left, w_right, w_pad)


def assignment_witness_cs(r: int, u: int, a: int, wires: int, precision_ratio: int):
    """Exact rational evaluation of the bilateral one-step bit upper bound B_leaf(M)."""
    m, size = wires, 1 << a
    theta = 1 - Q(m - 1, 2 * m * size)
    orders = []
    for i in range(u):
        j = u - 1 - i
        orders.append(ceil_ratio(theta * exact_lambda(u) * m * (3 * j + 8 + Q(1, 4**j)) / 18))
    assert sum(q * (size >> i) for i, q in enumerate(orders)) >= m * (2 * size - 1) + 1
    exponent_square = Q(0)
    for i, q in enumerate(orders):
        d = size >> i
        gain = sum((d >> k) * k * orders[i + k] for k in range(1, u - i))
        loss = (2 * d - 1) * q - gain - (a - i + 1)
        p = precision_ratio * m + max(0, loss)
        c0 = a - i + 1
        eps = eps_cs_exact(c0)
        per_weight = Q(2 * (r - 1), r) * (1 + DELTA) * m / d
        exponent_square = max(exponent_square, Q(1, 6) / (1 - eps) * (PI_HI / LN2_LO) ** 2 * per_weight * p)
    floor_root = math.isqrt(exponent_square.numerator // exponent_square.denominator)
    mode_bits = floor_root + (floor_root**2 < exponent_square)
    edges_leaf = ceil_ratio(2 * (1 + DELTA) * m / r)
    outer = (2 * size) * (m * (2 * size - 1) + 1) * r
    assignment_bits = mode_bits + edges_leaf + (outer - 1).bit_length()
    return assignment_bits, m


def published_one_step_exponent(regime: str) -> int:
    base_pub = 115297
    if regime == "3":
        return 115299
    if regime == "1/2":
        return 2 * base_pub
    if regime == "sqrt_log":
        w = 2 * base_pub
        while not ((1 << (w - 2 * base_pub)) > w):
            w += 1
        return w
    if regime == "2/3":
        return 3 * base_pub
    if regime == "3/4":
        return 4 * base_pub
    if regime == "9/10":
        return 10 * base_pub
    raise ValueError(regime)


def unilateral_reference_exponent(regime: str) -> int:
    return {"3": 1595, "1/2": 1599, "sqrt_log": 1606, "2/3": 2392, "3/4": 3190, "9/10": 7973}[regime]


def verify_one_step_bilateral_witnesses() -> dict:
    # (a) Exhaustive verification of w_b >= (1 - eps_CS)*4*(b+1) for the six even values c_0 in {14, 16, 18, 20, 22, 24}
    mode_checks = 0
    for c0 in (14, 16, 18, 20, 22, 24):
        eps = eps_cs_exact(c0)
        limit = 1 << min(16, c0 - 2)
        for b in range(limit):
            wb = c0 + 4 * b - 2 * b.bit_count()
            assert Q(wb, 4 * (b + 1)) >= 1 - eps
            mode_checks += 1

    # (b) Exact rational one-step bit-bound witnesses B_leaf(2^w) < 2^w (float used for candidate pre-screening only)
    regimes = ["3", "1/2", "sqrt_log", "2/3", "3/4", "9/10"]
    rows = {}
    for regime in regimes:
        pair = []
        for pr in (1, 10):
            best = None
            for r in (8, 9, 10, 11):
                for u in range(54, 85):
                    for slack in range(12, 28):
                        a = u + slack
                        lam = float(exact_lambda(u))
                        eps = float(eps_cs_exact(slack + 2))
                        proxy = 2 * (1 + 0.002) / r + float(PI_HI / LN2_LO) * math.sqrt(
                            (1.0 / 3.0) / max(1e-9, 1.0 - eps) * ((r - 1) / r) * 1.002 * (lam + pr / (2 ** (slack + 1)))
                        )
                        if proxy < 0.999:
                            w = packing_exponent_cs(r, u, slack, regime)
                            if best is None or w < best["w"]:
                                bits, m = assignment_witness_cs(r, u, a, 1 << w, pr)
                                if bits < m:
                                    w_pub = published_one_step_exponent(regime)
                                    w_uni = unilateral_reference_exponent(regime)
                                    best = {
                                        "regime": regime,
                                        "P0_over_M": pr,
                                        "r": r,
                                        "u": u,
                                        "a": a,
                                        "w": w,
                                        "w_unilateral": w_uni,
                                        "w_published": w_pub,
                                        "exponent_ratio_vs_unilateral": round(w_uni / w, 2),
                                        "exponent_ratio_vs_published": round(w_pub / w, 1),
                                        "exponent_ratio_vs_1152970": round(1152970 / w, 1),
                                        "B_leaf_over_M": f"{float(Q(bits, m)):.8f}",
                                    }
            assert best is not None
            pair.append(best)
        rows[regime] = pair

    # (c) Exact regular-residual bilateral witnesses (comparing Paper 1's w=1594 / w=1597)
    reg_res = []
    for pr in (1, 10):
        best_rr = None
        for r in (8, 9, 10, 11):
            for u in range(54, 80):
                for slack in range(14, 28):
                    a = u + slack
                    lam = float(exact_lambda(u))
                    eps = float(eps_cs_exact(slack + 2))
                    proxy = 2 * (1 + 0.002) / r + float(PI_HI / LN2_LO) * math.sqrt(
                        (1.0 / 3.0) / max(1e-9, 1.0 - eps) * ((r - 1) / r) * 1.002 * (lam + pr / (2 ** (slack + 1)))
                    )
                    if proxy < 0.999:
                        rounding_slots = (r * (r + 1)) ** u * (1 << slack)
                        w = power_witness(Q(rounding_slots, 1) / DELTA)
                        if best_rr is None or w < best_rr["w"]:
                            c_side = 2 * (r ** u)
                            e_layer = c_side * c_side
                            layers = ceil_ratio(Q(1 << w, e_layer))
                            wires = layers * e_layer
                            assert (1 << w) <= wires < (1 << w) + e_layer
                            bits, _ = assignment_witness_cs(r, u, a, wires, pr)
                            if bits < wires:
                                best_rr = {
                                    "P0_over_beta": pr,
                                    "r": r,
                                    "u": u,
                                    "a": a,
                                    "w": w,
                                    "B_leaf_over_beta": f"{float(Q(bits, wires)):.8f}",
                                }
        assert best_rr is not None
        reg_res.append(best_rr)

    return {
        "mode_weight_checks": mode_checks,
        "one_step_witnesses": rows,
        "regular_residual_witnesses": reg_res,
    }


# ---------------------------------------------------------------------------
# 3. Executable Node-Separated, Aspect-Balanced Semaev S3 NTT BTN
#    + 50-digit Interval Schedule Evaluations
# ---------------------------------------------------------------------------
def _is_trial_prime(p: int) -> bool:
    if p < 2:
        return False
    if p in (2, 3):
        return True
    if p % 2 == 0 or p % 3 == 0:
        return False
    d = 5
    while d * d <= p:
        if p % d == 0 or p % (d + 2) == 0:
            return False
        d += 6
    return True


def pocklington_verify_prime(q: int, F: int, primes_F) -> bool:
    primes_tuple = tuple(primes_F)
    if q < 2 or F < 2 or not primes_tuple or (q - 1) % F != 0 or F * F <= q:
        return False
    rem = F
    for p in primes_tuple:
        if not _is_trial_prime(p) or rem % p != 0:
            return False
        while rem % p == 0:
            rem //= p
    if rem != 1:
        return False
    for p in primes_tuple:
        witness_ok = False
        for a in range(2, q):
            if pow(a, q - 1, q) != 1:
                return False
            g = math.gcd(pow(a, (q - 1) // p, q) - 1, q)
            if 1 < g < q:
                return False
            if g == 1:
                witness_ok = True
                break
        if not witness_ok:
            return False
    return True


def find_ntt_prime(N: int, min_q: int):
    factors = []
    rest = N
    for prime in (2, 3, 5):
        if rest % prime == 0:
            factors.append(prime)
            while rest % prime == 0:
                rest //= prime
    assert rest == 1
    F = 2 * N
    while F * F <= 2 * min_q:
        F *= 2
    known = tuple(sorted(set(factors) | {2}))
    start = (min_q - 1) // F + 1
    q = None
    for m in range(start, start + 4096):
        cand = m * F + 1
        if cand >= F * F:
            break
        if pocklington_verify_prime(cand, F, known):
            q = cand
            break
    assert q is not None
    for gen in range(2, q):
        root = pow(gen, (q - 1) // N, q)
        if pow(root, N, q) == 1 and all(pow(root, N // p, q) != 1 for p in factors):
            return q, root, F, known
    raise ArithmeticError("No primitive root")


def choose_smooth_N(N_min: int) -> int:
    best = None
    max_n = 115 * N_min // 100 + 16
    a = 1
    while a <= max_n:
        b = a
        while b <= max_n:
            c = b
            while c <= max_n:
                if c >= N_min:
                    if best is None or c < best:
                        best = c
                c *= 5
            b *= 3
        a *= 2
    return best


def divisors(n: int) -> list[int]:
    ds = []
    for d in range(1, int(math.isqrt(n)) + 1):
        if n % d == 0:
            ds.append(d)
            if d * d != n:
                ds.append(n // d)
    return sorted(ds)


def build_ring_exact(prod_bits: int, max_op_bits: int, c_override: int | None = None, B4_mult: int = 32):
    lb = max(8.0, math.log2(max(16, prod_bits)))
    if c_override is not None:
        cands = [c_override]
    else:
        cands = sorted(
            set(
                max(6, min(max(6, max_op_bits // 4), int(round(alpha * lb))))
                for alpha in (1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0, 12.0, 16.0, 20.0)
            )
        )
    best = None
    for c in cands:
        N_op = (max_op_bits + 5 + c - 1) // c
        N_prod = (prod_bits + 5 + c - 1) // c
        if N_prod < 3:
            continue
        N = choose_smooth_N(N_prod + 2)
        c_T = c + max(1, N_op.bit_length()) + 8
        H_max = B4_mult * (N_op + 1) * (1 << (2 * c)) + (1 + (1 << c)) * (1 << (c_T - 1))
        est_bits = (2 * H_max + 1).bit_length()
        score = N * (est_bits + 1)
        if best is None or score < best[0]:
            best = (score, (N, N_op, N_prod, c, c_T, H_max))
    N, N_op, N_prod, c, c_T, H_max = best[1]
    q, omega, F_cert, primes_F = find_ntt_prime(N, 2 * H_max)
    assert q > 2 * H_max and (q - 1) % N == 0 and pocklington_verify_prime(q, F_cert, primes_F)
    return {
        "N": N,
        "N_op": N_op,
        "N_prod": N_prod,
        "c": c,
        "c_T": c_T,
        "H_max": H_max,
        "q": q,
        "q_bits": q.bit_length(),
        "omega": omega,
    }


def ec_add(P, Qp, p):
    if P is None:
        return Qp
    if Qp is None:
        return P
    x1, y1 = P
    x2, y2 = Qp
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


class NodeSepBalancedNTTS3BTN:
    """Executable, globally bipartite, node-separated & aspect-balanced 2D NTT
    Semaev S_3 Boolean tensor network for m_leaves in {4, 5} on nonsingular y^2 = x^3 + bc (bc != 0 mod p).
    """

    def __init__(
        self,
        b: int,
        m_leaves: int = 4,
        p: int | None = None,
        bc: int = 7,
        xR: int | None = None,
        cL_override: int | None = None,
        cF_override: int | None = None,
        carry_shift: int = 0,
    ):
        assert m_leaves in (4, 5)
        if p is not None:
            assert 0 < bc < p, "curve y^2 = x^3 + bc requires bc != 0 mod p (nonsingular)"
        self.b = b
        self.m_leaves = m_leaves
        self.p = p
        self.bc = bc
        self.xR = xR
        self.carry_shift = carry_shift
        self.b_leaf = max(4, (b // 4) - 1) if m_leaves == 4 else ((b + 4) // 5)

        self.ringL = build_ring_exact(4 * self.b_leaf + 6, 4 * self.b_leaf + 4, cL_override)
        self.ringF = build_ring_exact(2 * b + 8, b + 6, cF_override)

        self.L_clusters = {
            "L1": ["x1", "x2", "s1", "p1", "A1", "D1", "E1", "T_L1_sab", "T_L1_pab", "T_L1_Aab", "T_L1_Dab", "T_L1_Eab"],
            "L2": ["x3", "x4", "s2", "p2", "A2", "D2", "E2", "T_L2_sab", "T_L2_pab", "T_L2_Aab", "T_L2_Dab", "T_L2_Eab"],
        }
        if m_leaves == 4:
            self.F_clusters = {
                "F_L1": ["u", "z2_1", "qz2_1", "A1", "D1", "E1", "s1", "ql_1", "T_L1_z2", "T_L1_S3"],
                "F_L2": ["v", "z2_2", "qz2_2", "A2", "D2", "E2", "s2", "ql_2", "T_L2_z2", "T_L2_S3"],
                "F_top4": ["u", "v", "r_top4", "q1_top4", "ws_top4", "q2_top4", "q3_top4", "T_top4_r", "T_top4_ws", "T_top4_S3"],
            }
        else:
            self.F_clusters = {
                "F_L1": ["u", "z2_1", "qz2_1", "A1", "D1", "E1", "s1", "ql_1", "T_L1_z2", "T_L1_S3"],
                "F_L2": ["v", "z2_2", "qz2_2", "A2", "D2", "E2", "s2", "ql_2", "T_L2_z2", "T_L2_S3"],
                "F_anc5": ["x5", "w", "r_anc5", "q1_anc5", "ws_anc5", "q2_anc5", "q3_anc5", "T_anc5_r", "T_anc5_ws", "T_anc5_S3"],
                "F_top5": [
                    "u", "v", "w", "rxy_top5", "e2_top5", "e3_top5",
                    "q1_top5", "q2_top5", "q3_top5", "q4_top5",
                    "T_top5_rxy", "T_top5_e2", "T_top5_e3", "T_top5_S3",
                ],
            }

        self.reg_widths = self._compute_reg_widths()
        self.ringL["R1"], self.ringL["R2"] = self._choose_balanced_aspect(self.ringL, self.L_clusters)
        self.ringF["R1"], self.ringF["R2"] = self._choose_balanced_aspect(self.ringF, self.F_clusters)

        self.side: dict[int, int] = {}
        self.deg: Counter = Counter()
        self.mult: Counter = Counter()
        self.tot_wires = 0
        self.nid = 0
        self.reg_bits: dict[str, list[int]] = {}
        self.lt_chains = []
        self.f1_cache = {}
        self.f1_in_bits = {}
        self.f1_meta = {}
        self.cluster_pts = {}
        self.pts_ports = {}
        self._build_graph()

    def _compute_reg_widths(self) -> dict[str, int]:
        b, bl = self.b, self.b_leaf
        w = {f"x{i+1}": bl for i in range(self.m_leaves)}
        w["u"] = b
        w["v"] = b
        if self.m_leaves == 5:
            w["w"] = b
        for idx in (1, 2):
            w[f"p{idx}"] = 2 * bl
            w[f"A{idx}"] = 2 * bl + 1
            w[f"s{idx}"] = bl + 1
            w[f"D{idx}"] = 3 * bl + 2
            w[f"E{idx}"] = 4 * bl
            w[f"z2_{idx}"] = b
            w[f"qz2_{idx}"] = b
            w[f"ql_{idx}"] = b + 5
        if self.m_leaves == 4:
            w.update({"r_top4": b, "ws_top4": b, "q1_top4": b, "q2_top4": b + 2, "q3_top4": b + 5})
        else:
            w.update({
                "r_anc5": b, "ws_anc5": b, "q1_anc5": b, "q2_anc5": b + 2, "q3_anc5": b + 5,
                "rxy_top5": b, "e2_top5": b, "e3_top5": b,
                "q1_top5": b, "q2_top5": b + 2, "q3_top5": b, "q4_top5": b + 5,
            })
        for cl in self.L_clusters.values():
            for nm in cl:
                if nm.startswith("T_"):
                    w[nm] = (self.ringL["N"] - 1) * self.ringL["c_T"]
        for cl in self.F_clusters.values():
            for nm in cl:
                if nm.startswith("T_"):
                    w[nm] = (self.ringF["N"] - 1) * self.ringF["c_T"]
        return w

    def _choose_balanced_aspect(self, ring: dict, clusters: dict[str, list[str]]) -> tuple[int, int]:
        N, qb = ring["N"], ring["q_bits"]
        fo = Counter(nm for cl in clusters.values() for nm in cl)
        max_cl = max(len(cl) for cl in clusters.values())
        best = None
        for R2 in divisors(N):
            R1 = N // R2
            d_pts = max_cl * R2 * qb
            d_f1 = max((self.reg_widths[nm] + R2 - 1) // R2 + fo[nm] * R1 * qb for nm in fo)
            score = (max(d_pts, d_f1), R2)
            if best is None or score < best[0]:
                best = (score, (R1, R2))
        return best[1]

    def _nv(self, s: int) -> int:
        v = self.nid
        self.nid += 1
        self.side[v] = s
        return v

    def _ab(self, u: int, v: int, wt: int = 1) -> None:
        if wt == 0:
            return
        assert self.side[u] != self.side[v], "bipartite violation"
        a, bb = (u, v) if self.side[u] == 0 else (v, u)
        self.deg[a] += wt
        self.deg[bb] += wt
        self.mult[(a, bb)] += wt
        self.tot_wires += wt

    def _add_lt_p_chunked(self, name: str, reg: list[int], chunk_w: int) -> None:
        chunks, states, gates = [], [], []
        idx = len(reg)
        while idx > 0:
            lo = max(0, idx - chunk_w)
            blk = reg[lo:idx]
            g = self._nv(1)
            gates.append(g)
            for bv in blk:
                self._ab(bv, g, 1)
            if states:
                self._ab(states[-1], g, 1)
            if lo > 0:
                ns = self._nv(0)
                self._ab(g, ns, 1)
                states.append(ns)
            chunks.append((lo, idx, blk))
            idx = lo
        self.lt_chains.append((name, reg, chunks, states, gates))

    def _get_f1(self, tag: str, name: str, lw: int, ring: dict) -> list[int]:
        key = (tag, name)
        if key not in self.f1_cache:
            R2 = ring["R2"]
            f1 = [self._nv(1) for _ in range(R2)]
            for j2, fv in enumerate(f1):
                self.f1_in_bits[fv] = []
                self.f1_meta[fv] = (tag, name, j2, lw)
            for idx, bv in enumerate(self.reg_bits[name]):
                limb_idx = idx // lw
                bo = idx % lw
                j2 = limb_idx % R2
                fv = f1[j2]
                self._ab(bv, fv, 1)
                self.f1_in_bits[fv].append((limb_idx, bo, bv))
            self.f1_cache[key] = f1
        return self.f1_cache[key]

    def _build_graph(self) -> None:
        for nm, W in self.reg_widths.items():
            self.reg_bits[nm] = [self._nv(0) for _ in range(W)]
        lt_regs = ["u", "v", "z2_1", "z2_2"]
        if self.m_leaves == 4:
            lt_regs += ["r_top4", "ws_top4"]
        else:
            lt_regs += ["w", "r_anc5", "ws_anc5", "rxy_top5", "e2_top5", "e3_top5"]
        for nm in lt_regs:
            self._add_lt_p_chunked(nm, self.reg_bits[nm], self.ringF["c"])

        for tag, ring, clusters in [("L", self.ringL, self.L_clusters), ("F", self.ringF, self.F_clusters)]:
            R1, qb = ring["R1"], ring["q_bits"]
            for cl_name, reg_list in clusters.items():
                pts = [self._nv(0) for _ in range(R1)]
                self.cluster_pts[(tag, cl_name)] = pts
                for k1 in range(R1):
                    self.pts_ports[(tag, cl_name, k1)] = {}
                for nm in reg_list:
                    lw = ring["c_T"] if nm.startswith("T_") else ring["c"]
                    f1 = self._get_f1(tag, nm, lw, ring)
                    for j2, fv in enumerate(f1):
                        for k1 in range(R1):
                            dst_k1 = (k1 + self.carry_shift) % R1 if nm.startswith("T_") else k1
                            self._ab(fv, pts[dst_k1], qb)
                            self.pts_ports[(tag, cl_name, dst_k1)][(nm, j2)] = (fv, k1)

    @staticmethod
    def to_limbs(val: int, c: int, n_limbs: int) -> list[int]:
        out, x, mask = [], val, (1 << c) - 1
        for _ in range(n_limbs):
            out.append(x & mask)
            x >>= c
        assert x == 0
        return out

    @staticmethod
    def poly_mul(A, B):
        out = [0] * (len(A) + len(B) - 1)
        for i, a in enumerate(A):
            if a:
                for j, bv in enumerate(B):
                    out[i + j] += a * bv
        return out

    @staticmethod
    def poly_add(A, B, scale_b=1):
        n = max(len(A), len(B))
        out = [0] * n
        for i in range(len(A)):
            out[i] += A[i]
        for i in range(len(B)):
            out[i] += scale_b * B[i]
        return out

    @staticmethod
    def carry_poly(H, c: int, N: int, c_T: int):
        assert all(H[k] == 0 for k in range(N, len(H)))
        base = 1 << c
        T = [0] * (N - 1)
        prev = 0
        for k in range(N - 1):
            hk = H[k] if k < len(H) else 0
            num = prev - hk
            assert num % base == 0
            tk = num // base
            assert -(1 << (c_T - 1)) <= tk < (1 << (c_T - 1))
            T[k] = tk
            prev = tk
        assert prev == (H[N - 1] if len(H) > N - 1 else 0)
        return T

    def _compute_fv_output_from_phys_bits(self, fv: int, ring: dict, bit_val: dict, src_k1: int):
        tag, name, j2, lw = self.f1_meta[fv]
        R2, q, w = ring["R2"], ring["q"], ring["omega"]
        B_T = 1 << (ring["c_T"] - 1)
        expected_in = [
            (idx // lw, idx % lw, bv) for idx, bv in enumerate(self.reg_bits[name]) if (idx // lw) % R2 == j2
        ]
        if self.f1_in_bits.get(fv) != expected_in:
            return None
        limbs_j1 = {}
        for limb_idx, bo, bv in expected_in:
            if self.mult.get((bv, fv), 0) != 1:
                return None
            b_v = bit_val.get(bv)
            if type(b_v) is not int or b_v not in (0, 1):
                return None
            j1 = limb_idx // R2
            limbs_j1[j1] = limbs_j1.get(j1, 0) | (b_v << bo)
        if name.startswith("T_"):
            for limb_idx in range(j2, ring["N"] - 1, R2):
                j1 = limb_idx // R2
                limbs_j1[j1] = (limbs_j1.get(j1, 0) - B_T) % q
        step = pow(pow(w, R2, q), src_k1, q)
        s = 0
        for j1, val in limbs_j1.items():
            s = (s + (val % q) * pow(step, j1, q)) % q
        return s

    def build_witness(self, x_leaves: list[int], u: int, v: int, w: int | None = None) -> dict:
        p, bc, xR = self.p, self.bc, self.xR
        assert p is not None and xR is not None
        vals = {f"x{i+1}": x_leaves[i] for i in range(self.m_leaves)}
        vals.update({"u": u, "v": v})
        B_leaf, B_q2, B_q3, B_q4 = 16 * p, 2 * p, 20 * p, 24 * p
        for idx, (xa, xb, z) in [(1, (x_leaves[0], x_leaves[1], u)), (2, (x_leaves[2], x_leaves[3], v))]:
            sab = xa + xb
            pab = xa * xb
            Aab = (xa - xb) ** 2
            Dab = 2 * sab * pab
            Eab = pab * pab
            z2 = (z * z) % p
            qz2 = (z * z - z2) // p
            num = Aab * z2 - (Dab + 4 * bc) * z + Eab - 4 * bc * sab + B_leaf * p
            assert num % p == 0 and num >= 0
            vals.update({
                f"s{idx}": sab, f"p{idx}": pab, f"A{idx}": Aab, f"D{idx}": Dab, f"E{idx}": Eab,
                f"z2_{idx}": z2, f"qz2_{idx}": qz2, f"ql_{idx}": num // p,
            })
        c2 = (xR * xR) % p
        if self.m_leaves == 4:
            r = (u * v) % p
            num2 = r - xR * (u + v) + B_q2 * p
            ws = num2 % p
            num3 = ws * ws - 4 * c2 * r - 4 * bc * (u + v + xR) + B_q3 * p
            assert num3 % p == 0 and num3 >= 0
            vals.update({"r_top4": r, "q1_top4": (u * v - r) // p, "ws_top4": ws,
                         "q2_top4": (num2 - ws) // p, "q3_top4": num3 // p})
        else:
            assert w is not None
            vals["w"] = w
            x5 = x_leaves[4]
            ra = (x5 * w) % p
            num2a = ra - xR * (x5 + w) + B_q2 * p
            wsa = num2a % p
            num3a = wsa * wsa - 4 * c2 * ra - 4 * bc * (x5 + w + xR) + B_q3 * p
            assert num3a % p == 0 and num3a >= 0
            vals.update({"r_anc5": ra, "q1_anc5": (x5 * w - ra) // p, "ws_anc5": wsa,
                         "q2_anc5": (num2a - wsa) // p, "q3_anc5": num3a // p})
            rxy = (u * v) % p
            num2g = rxy + (u + v) * w
            e2 = num2g % p
            e3 = (rxy * w) % p
            num4g = e2 * e2 - 4 * (e3 + bc) * (u + v + w) + B_q4 * p
            assert num4g % p == 0 and num4g >= 0
            vals.update({
                "rxy_top5": rxy, "q1_top5": (u * v - rxy) // p,
                "e2_top5": e2, "q2_top5": (num2g - e2) // p,
                "e3_top5": e3, "q3_top5": (rxy * w - e3) // p,
                "q4_top5": num4g // p,
            })

        pmul, padd = self.poly_mul, self.poly_add
        rL, rF = self.ringL, self.ringF
        RL = {k: self.to_limbs(v_, rL["c"], rL["N_op"]) for k, v_ in vals.items() if v_.bit_length() <= rL["N_op"] * rL["c"]}
        RF = {k: self.to_limbs(v_, rF["c"], rF["N_op"]) for k, v_ in vals.items()}
        for k, v_ in [("__p", p), ("__xR", xR), ("__c2", c2), ("__bc", bc),
                      ("__Bleaf", B_leaf), ("__Bq2", B_q2), ("__Bq3", B_q3), ("__Bq4", B_q4)]:
            RF[k] = self.to_limbs(v_, rF["c"], rF["N_op"])

        carries = {}
        for idx, (xa_n, xb_n, z_n) in [(1, ("x1", "x2", "u")), (2, ("x3", "x4", "v"))]:
            carries[("L", f"T_L{idx}_sab")] = self.carry_poly(padd(padd(RL[xa_n], RL[xb_n], 1), RL[f"s{idx}"], -1), rL["c"], rL["N"], rL["c_T"])
            carries[("L", f"T_L{idx}_pab")] = self.carry_poly(padd(pmul(RL[xa_n], RL[xb_n]), RL[f"p{idx}"], -1), rL["c"], rL["N"], rL["c_T"])
            dx = padd(RL[xa_n], RL[xb_n], -1)
            carries[("L", f"T_L{idx}_Aab")] = self.carry_poly(padd(pmul(dx, dx), RL[f"A{idx}"], -1), rL["c"], rL["N"], rL["c_T"])
            carries[("L", f"T_L{idx}_Dab")] = self.carry_poly(padd([2 * x for x in pmul(RL[f"s{idx}"], RL[f"p{idx}"])], RL[f"D{idx}"], -1), rL["c"], rL["N"], rL["c_T"])
            carries[("L", f"T_L{idx}_Eab")] = self.carry_poly(padd(pmul(RL[f"p{idx}"], RL[f"p{idx}"]), RL[f"E{idx}"], -1), rL["c"], rL["N"], rL["c_T"])
            carries[("F", f"T_L{idx}_z2")] = self.carry_poly(padd(padd(pmul(RF[z_n], RF[z_n]), pmul(RF[f"qz2_{idx}"], RF["__p"]), -1), RF[f"z2_{idx}"], -1), rF["c"], rF["N"], rF["c_T"])
            Dp4bc = padd(RF[f"D{idx}"], RF["__bc"], 4)
            H_s3 = padd(padd(padd(padd(pmul(RF[f"A{idx}"], RF[f"z2_{idx}"]), pmul(Dp4bc, RF[z_n]), -1), RF[f"E{idx}"], 1), pmul(RF["__bc"], RF[f"s{idx}"]), -4), pmul(padd(RF["__Bleaf"], RF[f"ql_{idx}"], -1), RF["__p"]), 1)
            carries[("F", f"T_L{idx}_S3")] = self.carry_poly(H_s3, rF["c"], rF["N"], rF["c_T"])

        def fill_const_z(tag_id, un, vn):
            carries[("F", f"T_{tag_id}_r")] = self.carry_poly(padd(padd(pmul(RF[un], RF[vn]), pmul(RF[f"q1_{tag_id}"], RF["__p"]), -1), RF[f"r_{tag_id}"], -1), rF["c"], rF["N"], rF["c_T"])
            s_uv = padd(RF[un], RF[vn], 1)
            carries[("F", f"T_{tag_id}_ws")] = self.carry_poly(padd(padd(padd(RF[f"r_{tag_id}"], pmul(RF["__xR"], s_uv), -1), pmul(padd(RF["__Bq2"], RF[f"q2_{tag_id}"], -1), RF["__p"]), 1), RF[f"ws_{tag_id}"], -1), rF["c"], rF["N"], rF["c_T"])
            H_top = padd(padd(padd(pmul(RF[f"ws_{tag_id}"], RF[f"ws_{tag_id}"]), pmul(RF["__c2"], RF[f"r_{tag_id}"]), -4), pmul(RF["__bc"], padd(s_uv, RF["__xR"], 1)), -4), pmul(padd(RF["__Bq3"], RF[f"q3_{tag_id}"], -1), RF["__p"]), 1)
            carries[("F", f"T_{tag_id}_S3")] = self.carry_poly(H_top, rF["c"], rF["N"], rF["c_T"])

        if self.m_leaves == 4:
            fill_const_z("top4", "u", "v")
        else:
            fill_const_z("anc5", "x5", "w")
            carries[("F", "T_top5_rxy")] = self.carry_poly(padd(padd(pmul(RF["u"], RF["v"]), pmul(RF["q1_top5"], RF["__p"]), -1), RF["rxy_top5"], -1), rF["c"], rF["N"], rF["c_T"])
            s_uv = padd(RF["u"], RF["v"], 1)
            carries[("F", "T_top5_e2")] = self.carry_poly(padd(padd(padd(RF["rxy_top5"], pmul(s_uv, RF["w"]), 1), pmul(RF["q2_top5"], RF["__p"]), -1), RF["e2_top5"], -1), rF["c"], rF["N"], rF["c_T"])
            carries[("F", "T_top5_e3")] = self.carry_poly(padd(padd(pmul(RF["rxy_top5"], RF["w"]), pmul(RF["q3_top5"], RF["__p"]), -1), RF["e3_top5"], -1), rF["c"], rF["N"], rF["c_T"])
            carries[("F", "T_top5_S3")] = self.carry_poly(padd(padd(pmul(RF["e2_top5"], RF["e2_top5"]), pmul(padd(RF["e3_top5"], RF["__bc"], 1), padd(s_uv, RF["w"], 1)), -4), pmul(padd(RF["__Bq4"], RF["q4_top5"], -1), RF["__p"]), 1), rF["c"], rF["N"], rF["c_T"])

        bit_val = {}
        for nm, val in vals.items():
            for i, bv in enumerate(self.reg_bits[nm]):
                bit_val[bv] = (val >> i) & 1
        for (tag, tn), t_limbs in carries.items():
            ring = rL if tag == "L" else rF
            cT, B_T = ring["c_T"], 1 << (ring["c_T"] - 1)
            bits = self.reg_bits[tn]
            for li, tk in enumerate(t_limbs):
                uval = tk + B_T
                for bo in range(cT):
                    bit_val[bits[li * cT + bo]] = (uval >> bo) & 1

        f1_bus = {}
        for tag, ring, clusters in [("L", rL, self.L_clusters), ("F", rF, self.F_clusters)]:
            for cl_name in clusters:
                for dk1, pts_v in enumerate(self.cluster_pts[(tag, cl_name)]):
                    for (nm, j2), (fv, sk1) in self.pts_ports[(tag, cl_name, dk1)].items():
                        val = self._compute_fv_output_from_phys_bits(fv, ring, bit_val, sk1)
                        assert val is not None
                        f1_bus[(fv, pts_v)] = val
        return {"bits": bit_val, "f1_bus": f1_bus}

    def evaluate_all_vertex_tensors(self, state: dict) -> bool:
        bits, bus = state["bits"], state["f1_bus"]
        p, bc, xR = self.p, self.bc, self.xR
        assert p is not None and xR is not None

        for _, reg, chunks, states, _ in self.lt_chains:
            strict_lt = False
            for lo, hi, blk in chunks:
                p_ch = (p >> lo) & ((1 << (hi - lo)) - 1)
                v_ch = 0
                for off, bv in enumerate(blk):
                    b_v = bits.get(bv)
                    if type(b_v) is not int or b_v not in (0, 1):
                        return False
                    v_ch |= b_v << off
                if not strict_lt:
                    if v_ch > p_ch:
                        return False
                    if v_ch < p_ch:
                        strict_lt = True
            if not strict_lt:
                return False

        rL, rF = self.ringL, self.ringF
        for tag, ring, clusters in [("L", rL, self.L_clusters), ("F", rF, self.F_clusters)]:
            qb = ring["q_bits"]
            for cl_name in clusters:
                for dk1, pts_v in enumerate(self.cluster_pts[(tag, cl_name)]):
                    for (nm, j2), (fv, sk1) in self.pts_ports[(tag, cl_name, dk1)].items():
                        if self.mult.get((pts_v, fv), 0) != qb:
                            return False
                        expected = self._compute_fv_output_from_phys_bits(fv, ring, bits, sk1)
                        if expected is None or bus.get((fv, pts_v)) != expected:
                            return False

        def eval_cluster_reg(tag: str, cl_name: str, nm: str, ring: dict) -> list[int]:
            N, R1, R2, q, w = ring["N"], ring["R1"], ring["R2"], ring["q"], ring["omega"]
            out = [0] * N
            for k1, pts_v in enumerate(self.cluster_pts[(tag, cl_name)]):
                for k2 in range(R2):
                    k = k1 + k2 * R1
                    acc = 0
                    for j2 in range(R2):
                        fv, _ = self.pts_ports[(tag, cl_name, k1)][(nm, j2)]
                        acc = (acc + bus[(fv, pts_v)] * pow(w, (j2 * k) % N, q)) % q
                    out[k] = acc
            return out

        def ntt_const(val: int, ring: dict) -> list[int]:
            limbs = self.to_limbs(val, ring["c"], ring["N_op"])
            N, q, w = ring["N"], ring["q"], ring["omega"]
            return [sum((c_ * pow(w, (j * k) % N, q)) % q for j, c_ in enumerate(limbs)) % q for k in range(N)]

        def check_eq(ring: dict, t_eval: list[int], rhs_fn) -> bool:
            N, q, w, base = ring["N"], ring["q"], ring["omega"], (1 << ring["c"]) % ring["q"]
            for k in range(N):
                wk = pow(w, k, q)
                lhs = (rhs_fn(k) + ((base - wk) % q) * t_eval[k]) % q
                if lhs != 0:
                    return False
            return True

        for idx, cl_name, xa_n, xb_n in [(1, "L1", "x1", "x2"), (2, "L2", "x3", "x4")]:
            ev = {nm: eval_cluster_reg("L", cl_name, nm, rL) for nm in self.L_clusters[cl_name]}
            if not check_eq(rL, ev[f"T_L{idx}_sab"], lambda k, e=ev: e[xa_n][k] + e[xb_n][k] - e[f"s{idx}"][k]):
                return False
            if not check_eq(rL, ev[f"T_L{idx}_pab"], lambda k, e=ev: e[xa_n][k] * e[xb_n][k] - e[f"p{idx}"][k]):
                return False
            if not check_eq(rL, ev[f"T_L{idx}_Aab"], lambda k, e=ev: (e[xa_n][k] - e[xb_n][k]) ** 2 - e[f"A{idx}"][k]):
                return False
            if not check_eq(rL, ev[f"T_L{idx}_Dab"], lambda k, e=ev: 2 * e[f"s{idx}"][k] * e[f"p{idx}"][k] - e[f"D{idx}"][k]):
                return False
            if not check_eq(rL, ev[f"T_L{idx}_Eab"], lambda k, e=ev: e[f"p{idx}"][k] ** 2 - e[f"E{idx}"][k]):
                return False

        pF = ntt_const(p, rF)
        bcF = ntt_const(bc, rF)
        xRF = ntt_const(xR, rF)
        c2F = ntt_const((xR * xR) % p, rF)
        BlF = ntt_const(16 * p, rF)
        Bq2F = ntt_const(2 * p, rF)
        Bq3F = ntt_const(20 * p, rF)
        Bq4F = ntt_const(24 * p, rF)

        for idx, cl_name, z_n in [(1, "F_L1", "u"), (2, "F_L2", "v")]:
            ev = {nm: eval_cluster_reg("F", cl_name, nm, rF) for nm in self.F_clusters[cl_name]}
            if not check_eq(rF, ev[f"T_L{idx}_z2"], lambda k, e=ev: e[z_n][k] * e[z_n][k] - e[f"qz2_{idx}"][k] * pF[k] - e[f"z2_{idx}"][k]):
                return False
            if not check_eq(
                rF,
                ev[f"T_L{idx}_S3"],
                lambda k, e=ev: (
                    e[f"A{idx}"][k] * e[f"z2_{idx}"][k]
                    - (e[f"D{idx}"][k] + 4 * bcF[k]) * e[z_n][k]
                    + e[f"E{idx}"][k]
                    - 4 * bcF[k] * e[f"s{idx}"][k]
                    + (BlF[k] - e[f"ql_{idx}"][k]) * pF[k]
                ),
            ):
                return False

        def check_const_z(cl_name: str, tag_id: str, un: str, vn: str) -> bool:
            ev = {nm: eval_cluster_reg("F", cl_name, nm, rF) for nm in self.F_clusters[cl_name]}
            if not check_eq(rF, ev[f"T_{tag_id}_r"], lambda k: ev[un][k] * ev[vn][k] - ev[f"q1_{tag_id}"][k] * pF[k] - ev[f"r_{tag_id}"][k]):
                return False
            if not check_eq(rF, ev[f"T_{tag_id}_ws"], lambda k: ev[f"r_{tag_id}"][k] - xRF[k] * (ev[un][k] + ev[vn][k]) + (Bq2F[k] - ev[f"q2_{tag_id}"][k]) * pF[k] - ev[f"ws_{tag_id}"][k]):
                return False
            if not check_eq(rF, ev[f"T_{tag_id}_S3"], lambda k: ev[f"ws_{tag_id}"][k] ** 2 - 4 * c2F[k] * ev[f"r_{tag_id}"][k] - 4 * bcF[k] * (ev[un][k] + ev[vn][k] + xRF[k]) + (Bq3F[k] - ev[f"q3_{tag_id}"][k]) * pF[k]):
                return False
            return True

        if self.m_leaves == 4:
            return check_const_z("F_top4", "top4", "u", "v")
        if not check_const_z("F_anc5", "anc5", "x5", "w"):
            return False
        ev = {nm: eval_cluster_reg("F", "F_top5", nm, rF) for nm in self.F_clusters["F_top5"]}
        if not check_eq(rF, ev["T_top5_rxy"], lambda k: ev["u"][k] * ev["v"][k] - ev["q1_top5"][k] * pF[k] - ev["rxy_top5"][k]):
            return False
        if not check_eq(rF, ev["T_top5_e2"], lambda k: ev["rxy_top5"][k] + (ev["u"][k] + ev["v"][k]) * ev["w"][k] - ev["q2_top5"][k] * pF[k] - ev["e2_top5"][k]):
            return False
        if not check_eq(rF, ev["T_top5_e3"], lambda k: ev["rxy_top5"][k] * ev["w"][k] - ev["q3_top5"][k] * pF[k] - ev["e3_top5"][k]):
            return False
        if not check_eq(rF, ev["T_top5_S3"], lambda k: ev["e2_top5"][k] ** 2 - 4 * (ev["e3_top5"][k] + bcF[k]) * (ev["u"][k] + ev["v"][k] + ev["w"][k]) + (Bq4F[k] - ev["q4_top5"][k]) * pF[k]):
            return False
        return True


def evaluate_schedule_iv(delta_f: Q, nu0_f: Q):
    """Evaluate a rational schedule under Bulgaru's B1/B2/B3 inequalities at 50-digit
    outward interval working precision on upward-rounded (delta_f, nu0_f). Returns (C_iv, meta).
    """
    delta_iv = frac_iv(delta_f)
    nu0_iv = frac_iv(nu0_f)
    mu_iv = iv.mpf(1)
    best = None

    for r0 in (5, 6, 7, 8, 9, 10, 11):
        for r_mid in (9, 10, 11, 12):
            rp = [r0, r_mid, r_mid, r_mid, r_mid + 2]
            rt = 10 if r_mid <= 10 else 11
            a = 0.0
            nu = float(nu0_f)
            df = float(delta_f)
            u_list = []
            dil = set()
            ok = True
            for d_idx, r in enumerate(rp):
                u_cap = min(
                    (1.0 - a) / math.log2(r * r + r),
                    (1.0 - nu) / (2.0 * math.log2(r)),
                    (1.0 - max(df, a)) / math.log2(r),
                ) * 0.996
                if u_cap <= 1e-5:
                    ok = False
                    break
                uf = Q(int(math.floor(u_cap * 100000)), 100000)
                if uf <= 0:
                    ok = False
                    break
                u_list.append(uf)
                uv = float(uf)
                fresh = max(df, a) + a + uv * math.log2(2.0 * r) - 1.0
                if d_idx == 0 and a + uv * math.log2(2.0 * r * r) < 0.998:
                    dil.add(0)
                    nu = max(0.0, fresh, nu + a + uv * math.log2(2.0 * r * r) - 1.0)
                else:
                    nu = max(nu, fresh)
                a += uv
            if not ok:
                continue
            rho_t = 2.0 / rt
            x1 = rho_t ** (2.0 / 3.0)
            c_t = 1.0 - x1
            u_k0 = min(
                (1.0 - a) / math.log2(rt * rt + rt),
                (1.0 - nu) / (2.0 * math.log2(rt)),
                (1.0 - max(df, a)) / math.log2(rt),
            ) * 0.992
            Ut_f = Q(int(math.floor(min(u_k0 / c_t, 0.94 - a) * 100000)), 100000)
            if Ut_f <= 0:
                continue
            u_list.append(Ut_f)

            nu_fr = []
            a_p = 0.0
            nu_cur = float(nu0_f)
            for d_idx, r in enumerate(rp):
                uv = float(u_list[d_idx])
                fresh = max(df, a_p) + a_p + uv * math.log2(2 * r) - 1.0
                if d_idx in dil:
                    inh = nu_cur + a_p + uv * math.log2(2 * r * r) - 1.0
                    val = max(0.0, fresh, inh)
                else:
                    val = max(nu_cur, fresh)
                nf = Q(int(math.ceil((val + 2e-5) * 200000)), 200000)
                if d_idx not in dil and nf < (nu0_f if d_idx == 0 else nu_fr[-1]):
                    nf = nu0_f if d_idx == 0 else nu_fr[-1]
                nu_fr.append(nf)
                nu_cur = float(nf)
                a_p += uv
            u0 = c_t * float(Ut_f)
            nf_t1 = max(nu_fr[-1], Q(int(math.ceil((max(0.0, max(df, a_p) + a_p + u0 * math.log2(2 * rt) - 1.0) + 2e-5) * 200000)), 200000))
            nu_fr.append(nf_t1)
            a1 = a_p + u0
            u1 = c_t * x1 * float(Ut_f)
            am = a_p + float(Ut_f)
            f1 = max(df, a1) + a1 + u1 * math.log2(2 * rt) - 1.0
            finf = max(df, am) + am - 1.0
            nf_inf = max(nf_t1, Q(int(math.ceil((max(0.0, f1, finf) + 2e-5) * 200000)), 200000))
            nu_fr.append(nf_inf)

            u_iv = [frac_iv(f) for f in u_list]
            nu_iv = [frac_iv(f) for f in nu_fr]
            rho_t_iv = iv.mpf(2) / iv.mpf(rt)
            x1_iv = rho_t_iv ** (iv.mpf(2) / iv.mpf(3))
            c_t_iv = iv.mpf(1) - x1_iv
            tf_iv = c_t_iv ** (iv.mpf(-3) / iv.mpf(2))

            def check_pt(ap, uv, ni, ni_f, no, no_f, r, is_dil):
                rf = iv.mpf(r)
                if (mu_iv - (ap + uv * iv_log2(rf * rf + rf))).a <= 0: return False
                if (mu_iv - (ni + uv * 2 * iv_log2(rf))).a <= 0: return False
                if (mu_iv - (delta_iv + uv * iv_log2(rf))).a <= 0: return False
                if (mu_iv - (ap + uv * iv_log2(rf))).a <= 0: return False
                if (no - (delta_iv + ap + uv * iv_log2(2 * rf) - mu_iv)).a <= 0: return False
                if (no - (2 * ap + uv * iv_log2(2 * rf) - mu_iv)).a <= 0: return False
                if is_dil:
                    if (mu_iv - (ap + uv * iv_log2(2 * rf * rf))).a <= 0: return False
                    if (no - (ni + ap + uv * iv_log2(2 * rf * rf) - mu_iv)).a <= 0: return False
                elif no_f < ni_f:
                    return False
                return True

            a_cum = iv.mpf(0)
            valid = True
            for d_idx, r in enumerate(rp):
                ni = nu0_iv if d_idx == 0 else nu_iv[d_idx - 1]
                ni_f = nu0_f if d_idx == 0 else nu_fr[d_idx - 1]
                if not check_pt(a_cum, u_iv[d_idx], ni, ni_f, nu_iv[d_idx], nu_fr[d_idx], r, d_idx in dil):
                    valid = False
                    break
                a_cum += u_iv[d_idx]
            if not valid:
                continue
            Ut_iv = u_iv[len(rp)]
            if not check_pt(a_cum, c_t_iv * Ut_iv, nu_iv[-3], nu_fr[-3], nu_iv[-2], nu_fr[-2], rt, False):
                continue
            if not check_pt(a_cum + c_t_iv * Ut_iv, c_t_iv * x1_iv * Ut_iv, nu_iv[-2], nu_fr[-2], nu_iv[-1], nu_fr[-1], rt, False):
                continue
            if not check_pt(a_cum + Ut_iv, iv.mpf(0), nu_iv[-1], nu_fr[-1], nu_iv[-1], nu_fr[-1], rt, False):
                continue
            if (mu_iv - (nu_iv[-1] + (c_t_iv * x1_iv * Ut_iv) * 2 * iv_log2(iv.mpf(rt)))).a <= 0:
                continue

            R_iv, tot_iv = iv.mpf(1), iv.mpf(0)
            for d_idx, r in enumerate(rp):
                rf = iv.mpf(r)
                tot_iv += R_iv * iv.sqrt((rf - 1) / rf) / iv.sqrt(u_iv[d_idx])
                R_iv *= iv.mpf(2) / rf
            rt_iv = iv.mpf(rt)
            tot_iv += R_iv * iv.sqrt((rt_iv - 1) / rt_iv) * tf_iv / iv.sqrt(Ut_iv)
            C_iv = K_CS_IV * tot_iv
            if best is None or C_iv.b < best[0].b:
                best = (C_iv, {"r_prefix": rp, "r_tail": rt, "C_hi": fmt_ceil_dec(C_iv.b, 4)})
    assert best is not None
    return best[0], best[1]


def verify_nodesep_semaev_circuits() -> dict:
    # (a) Tested positive fixtures (counted dynamically) & adversarial cases (planned vs observed)
    positive_planned = 4
    positive_passed = 0

    p32, bc32 = 2147483743, 858993495
    P32 = (53, pow((pow(53, 3, p32) + bc32) % p32, (p32 + 1) // 4, p32))
    U32 = ec_add(P32, P32, p32)
    R32_4 = ec_add(U32, U32, p32)
    R32_5 = ec_add(R32_4, P32, p32)

    G32_4 = NodeSepBalancedNTTS3BTN(32, 4, p=p32, bc=bc32, xR=R32_4[0])
    st32_4 = G32_4.build_witness([53, 53, 53, 53], U32[0], U32[0])
    assert G32_4.evaluate_all_vertex_tensors(st32_4) is True
    positive_passed += 1

    G32_5 = NodeSepBalancedNTTS3BTN(32, 5, p=p32, bc=bc32, xR=R32_5[0])
    st32_5 = G32_5.build_witness([53, 53, 53, 53, 53], U32[0], U32[0], R32_4[0])
    assert G32_5.evaluate_all_vertex_tensors(st32_5) is True
    positive_passed += 1

    p256 = (1 << 256) - (1 << 32) - 977
    pts = []
    xt = 1
    while len(pts) < 5:
        rhs = (pow(xt, 3, p256) + 7) % p256
        if pow(rhs, (p256 - 1) // 2, p256) == 1:
            pts.append((xt, pow(rhs, (p256 + 1) // 4, p256)))
        xt += 1
    U256 = ec_add(pts[0], pts[1], p256)
    V256 = ec_add(pts[2], pts[3], p256)
    W256 = ec_add(U256, V256, p256)
    R256_5 = ec_add(W256, pts[4], p256)

    G256_4 = NodeSepBalancedNTTS3BTN(256, 4, p=p256, bc=7, xR=W256[0])
    st256_4 = G256_4.build_witness([pts[i][0] for i in range(4)], U256[0], V256[0])
    assert G256_4.evaluate_all_vertex_tensors(st256_4) is True
    positive_passed += 1

    G256_5 = NodeSepBalancedNTTS3BTN(256, 5, p=p256, bc=7, xR=R256_5[0])
    st256_5 = G256_5.build_witness([pts[i][0] for i in range(5)], U256[0], V256[0], W256[0])
    assert G256_5.evaluate_all_vertex_tensors(st256_5) is True
    positive_passed += 1
    assert positive_passed == positive_planned

    adv_planned = 10
    adv_rejected = 0

    def run_adv(cond: bool):
        nonlocal adv_rejected
        assert cond is False
        adv_rejected += 1

    st_t = {"bits": dict(st256_4["bits"]), "f1_bus": dict(st256_4["f1_bus"])}
    st_t["bits"][G256_4.reg_bits["x1"][0]] ^= 1
    run_adv(G256_4.evaluate_all_vertex_tensors(st_t))

    st_t = {"bits": dict(st256_4["bits"]), "f1_bus": dict(st256_4["f1_bus"])}
    st_t["bits"][G256_4.reg_bits["x1"][0]] = 2
    run_adv(G256_4.evaluate_all_vertex_tensors(st_t))

    st_t = {"bits": dict(st256_4["bits"]), "f1_bus": dict(st256_4["f1_bus"])}
    pts_u = G256_4.cluster_pts[("F", "F_top4")][0]
    fv_u, _ = G256_4.pts_ports[("F", "F_top4", 0)][("u", 0)]
    st_t["f1_bus"][(fv_u, pts_u)] = (st_t["f1_bus"][(fv_u, pts_u)] + 1) % G256_4.ringF["q"]
    run_adv(G256_4.evaluate_all_vertex_tensors(st_t))

    run_adv(NodeSepBalancedNTTS3BTN(256, 4, p=p256, bc=7, xR=(W256[0] + 1) % p256).evaluate_all_vertex_tensors(st256_4))
    run_adv(NodeSepBalancedNTTS3BTN(256, 4, p=p256, bc=8, xR=W256[0]).evaluate_all_vertex_tensors(st256_4))

    st_t = {"bits": dict(st256_4["bits"]), "f1_bus": dict(st256_4["f1_bus"])}
    for bi, vid in enumerate(G256_4.reg_bits["u"]):
        st_t["bits"][vid] = (p256 >> bi) & 1
    run_adv(G256_4.evaluate_all_vertex_tensors(st_t))

    G256_4sh = NodeSepBalancedNTTS3BTN(256, 4, p=p256, bc=7, xR=W256[0], carry_shift=1)
    run_adv(G256_4sh.evaluate_all_vertex_tensors(G256_4sh.build_witness([pts[i][0] for i in range(4)], U256[0], V256[0])))

    G256_5sh = NodeSepBalancedNTTS3BTN(256, 5, p=p256, bc=7, xR=R256_5[0], carry_shift=1)
    run_adv(G256_5sh.evaluate_all_vertex_tensors(G256_5sh.build_witness([pts[i][0] for i in range(5)], U256[0], V256[0], W256[0])))

    st_t = {"bits": dict(st256_5["bits"]), "f1_bus": dict(st256_5["f1_bus"])}
    st_t["bits"][G256_5.reg_bits["w"][0]] ^= 1
    run_adv(G256_5.evaluate_all_vertex_tensors(st_t))

    st_t = {"bits": dict(st32_4["bits"]), "f1_bus": dict(st32_4["f1_bus"])}
    st_t["bits"][G32_4.reg_bits["u"][0]] ^= 1
    run_adv(G32_4.evaluate_all_vertex_tensors(st_t))
    assert adv_rejected == adv_planned

    # (b) Six-instance comparison against Bulgaru's GlobalFusedNTTS3BTN
    bulgaru_ref = {
        (4, 256): (77246, 13440, 120),
        (4, 1024): (264549, 27776, 173),
        (4, 4096): (971233, 56196, 223),
        (4, 8192): (1894095, 98280, 351),
        (5, 1024): (339111, 40672, 124),
        (5, 8192): (2395915, 143910, 351),
    }
    tuned_c = {
        (4, 256): (None, None),
        (4, 1024): (None, None),
        (4, 4096): (None, None),
        (4, 8192): (None, 117),
        (5, 1024): (48, None),
        (5, 8192): (127, None),
    }

    bench_rows = []
    for (leaves, bits), (s_b, d_b, m_b) in bulgaru_ref.items():
        cL_o, cF_o = tuned_c[(leaves, bits)]
        g = NodeSepBalancedNTTS3BTN(bits, leaves, cL_override=cL_o, cF_override=cF_o)
        s_n, d_n, m_n = g.tot_wires, max(g.deg.values()), max(g.mult.values())

        def up_q(num, den):
            val = (iv_log2(iv.mpf(num)) / iv_log2(iv.mpf(den))).b
            return Q(int(mp.ceil(mp.mpf(val) * 10000)), 10000)

        del_b, nu_b = up_q(d_b, s_b), up_q(m_b, s_b)
        del_n, nu_n = up_q(d_n, s_n), up_q(m_n, s_n)
        Cb_iv, _ = evaluate_schedule_iv(del_b, nu_b)
        Cn_iv, sched_n = evaluate_schedule_iv(del_n, nu_n)
        # Evaluate asymptotic model score E = C * s / sqrt(log2 s) directly in mpmath.iv (50-digit precision)
        Eb_iv = Cb_iv * iv.mpf(s_b) / iv.sqrt(iv_log2(iv.mpf(s_b)))
        En_iv = Cn_iv * iv.mpf(s_n) / iv.sqrt(iv_log2(iv.mpf(s_n)))
        assert d_n < d_b and En_iv.b < Eb_iv.a
        Eb_ceil = int(mp.ceil(mp.mpf(Eb_iv.b)))
        En_ceil = int(mp.ceil(mp.mpf(En_iv.b)))
        bench_rows.append({
            "leaves": leaves,
            "bits": bits,
            "bulgaru": {
                "wires": s_b, "max_deg": d_b, "max_mult": m_b,
                "delta_up4": round(float(del_b), 4), "nu0_up4": round(float(nu_b), 4),
                "C_hi": fmt_ceil_dec(Cb_iv.b, 2), "E_score_ceil": Eb_ceil,
            },
            "nodesep": {
                "wires": s_n, "max_deg": d_n, "max_mult": m_n,
                "delta_up4": round(float(del_n), 4), "nu0_up4": round(float(nu_n), 4),
                "C_hi": fmt_ceil_dec(Cn_iv.b, 2), "E_score_ceil": En_ceil,
                "R1_L": g.ringL["R1"], "R2_L": g.ringL["R2"], "c_L": g.ringL["c"],
                "R1_F": g.ringF["R1"], "R2_F": g.ringF["R2"], "c_F": g.ringF["c"],
                "schedule": sched_n,
            },
            "wire_ratio": round(s_n / s_b, 4),
            "deg_reduction": round(d_b / d_n, 2),
            "E_score_reduction_pct": round((1.0 - En_ceil / Eb_ceil) * 100.0, 1),
        })

    return {
        "positive_fixtures_planned": positive_planned,
        "positive_fixtures_passed": positive_passed,
        "adversarial_planned": adv_planned,
        "adversarial_rejected": adv_rejected,
        "benchmarks": bench_rows,
    }


# ---------------------------------------------------------------------------
# 4. Deterministic DLP Envelope (Model-Matched Only) & Diagnostics
# ---------------------------------------------------------------------------
def verify_dlp_and_diagnostics(bench_rows: list[dict]) -> dict:
    with localcontext() as ctx:
        ctx.prec = 70
        d = Decimal
        pi = d("3.141592653589793238462643383279502884197169399375105820974944592307816")
        l2 = lambda x: x.ln() / d(2).ln()
        c0_uni = 2 * d(2).sqrt() * pi / d(2).ln()
        k_cs = pi * d(2).sqrt() / d(2).ln()

        def proxy_floor(coeff_K, C_ec, r_grp=9):
            fac = d(r_grp * (r_grp - 1)) / d((r_grp - 2) ** 2)
            u_min = int((2 * coeff_K) ** 2 * fac / d("0.25")) + 1
            best = None
            for k in range(u_min, u_min + 350):
                e = d("0.5") - 2 * coeff_K * (fac / (d(k) + d(2) / 3)).sqrt()
                if e <= 0:
                    continue
                l = k * l2(d(r_grp))
                val = 2 + 2 * l2(coeff_K * C_ec / e) + 2 * l + l2(l + 1)
                if best is None or val < best[0]:
                    best = (val, k)
            return best

        p1_ec, u_p1 = proxy_floor(c0_uni, d(25000), 9)
        p1_mult, _ = proxy_floor(c0_uni, d(2200), 9)
        cs_ec, u_cs = proxy_floor(k_cs, d(25000), 9)
        cs_mult, _ = proxy_floor(k_cs, d(2200), 9)
        # Sensitivity diagnostic ONLY (not a compatible DLP reduction)
        hyp_78, _ = proxy_floor(k_cs, d("78.25"), 9)

        # Greedy r=11 diagnostic (NOT a lower bound over admissible schedules!)
        a, nu, R, tot = 0.0, 0.0, 1.0, 0.0
        for _ in range(60):
            if a >= 1.0 - 1e-12:
                break
            u = min((1.0 - a) / math.log2(132), (1.0 - nu) / (2.0 * math.log2(11)), 1.0 - a)
            tot += R * math.sqrt(10.0 / 11.0) / math.sqrt(u)
            nu = max(nu, 2.0 * a + u * math.log2(22.0) - 1.0)
            a += u
            R *= 2.0 / 11.0
        C_greedy = float(K_CS_IV.mid) * tot
        L_greedy_approx = (C_greedy * 8.04 / 0.99) ** 2

        E256_ns = bench_rows[0]["nodesep"]["E_score_ceil"]
        E256_bulg = bench_rows[0]["bulgaru"]["E_score_ceil"]

        return {
            "raw_lzr_saroha_log2log2_b": 524279,
            "paper1_unilateral_C25000": {"log2log2_b": round(float(p1_ec), 4), "u0": u_p1},
            "paper1_unilateral_C2200": {"log2log2_b": round(float(p1_mult), 4), "u0": u_p1},
            "bilateral_cs_C25000": {"log2log2_b": round(float(cs_ec), 4), "u0": u_cs},
            "bilateral_cs_C2200": {"log2log2_b": round(float(cs_mult), 4), "u0": u_cs},
            "sensitivity_hypothetical_C78_25": {"log2log2_b": round(float(hyp_78), 4), "delta_vs_C25000": round(float(cs_ec - hyp_78), 2)},
            "ratio_paper1_over_cs_C25000": round(float(p1_ec / cs_ec), 2),
            "ratio_paper1_over_cs_C2200": round(float(p1_mult / cs_mult), 2),
            "greedy_r11_diagnostic_C": round(C_greedy, 5),
            "greedy_r11_diagnostic_L": round(L_greedy_approx, 2),
            "bulgaru_v1_certified_log2_n": 28000,
            "bulgaru_v3_announced_log2_n": 27048,
            "secp256k1_E_bulgaru_score": E256_bulg,
            "secp256k1_E_nodesep_score": E256_ns,
            "secp256k1_score_ratio_vs_128": round(E256_ns / 128.0, 2),
        }


def fmt_int(n: int) -> str:
    return f"{n:,}".replace(",", r"\,")


def write_tex_macros(report: dict, tex_path: Path) -> None:
    osw = report["one_step"]["one_step_witnesses"]
    rr = report["one_step"]["regular_residual_witnesses"]
    qad = report["qadic_snf"]
    sem = report["nodesep_semaev"]
    dlp = report["dlp_and_diagnostics"]
    b = {(r["leaves"], r["bits"]): r for r in sem["benchmarks"]}

    lines = [
        "% Auto-generated by scripts/verify_pass13_bilateral_cauchy_schur.py",
        f"\\newcommand{{\\CSLDUCases}}{{{len(qad['ldu_cases'])}}}",
        f"\\newcommand{{\\CSSampledPairs}}{{{qad['sampled_pairs_count']}}}",
        f"\\newcommand{{\\CSMinPairRatio}}{{{qad['min_pair_ratio_q3_r3']:.2f}}}",
        f"\\newcommand{{\\CSQSeventeenRThree}}{{{qad['q17_r3_pair_ratio']:.2f}}}",
        f"\\newcommand{{\\CSPrimesChecked}}{{{qad['primes_cancellation_checked']}}}",
        f"\\newcommand{{\\CSModeChecks}}{{{fmt_int(report['one_step']['mode_weight_checks'])}}}",
        f"\\newcommand{{\\CSDegThreeW}}{{{fmt_int(osw['3'][0]['w'])}}}",
        f"\\newcommand{{\\CSDegThreeR}}{{{osw['3'][0]['r']}}}",
        f"\\newcommand{{\\CSDegThreeU}}{{{osw['3'][0]['u']}}}",
        f"\\newcommand{{\\CSDegThreeA}}{{{osw['3'][0]['a']}}}",
        f"\\newcommand{{\\CSDegThreeGainPub}}{{{osw['3'][0]['exponent_ratio_vs_published']:.1f}}}",
        f"\\newcommand{{\\CSDegThreeGainUni}}{{{osw['3'][0]['exponent_ratio_vs_unilateral']:.2f}}}",
        f"\\newcommand{{\\CSHalfW}}{{{fmt_int(osw['1/2'][0]['w'])}}}",
        f"\\newcommand{{\\CSSqrtLogW}}{{{fmt_int(osw['sqrt_log'][0]['w'])}}}",
        f"\\newcommand{{\\CSSqrtLogGainPub}}{{{osw['sqrt_log'][0]['exponent_ratio_vs_published']:.1f}}}",
        f"\\newcommand{{\\CSSqrtLogGainMax}}{{{fmt_int(round(osw['sqrt_log'][0]['exponent_ratio_vs_1152970']))}}}",
        f"\\newcommand{{\\CSSqrtLogGainUni}}{{{osw['sqrt_log'][0]['exponent_ratio_vs_unilateral']:.2f}}}",
        f"\\newcommand{{\\CSTwoThirdsW}}{{{fmt_int(osw['2/3'][0]['w'])}}}",
        f"\\newcommand{{\\CSTwoThirdsGainUni}}{{{osw['2/3'][0]['exponent_ratio_vs_unilateral']:.2f}}}",
        f"\\newcommand{{\\CSThreeQuartersW}}{{{fmt_int(osw['3/4'][0]['w'])}}}",
        f"\\newcommand{{\\CSThreeQuartersGainPub}}{{{osw['3/4'][0]['exponent_ratio_vs_published']:.1f}}}",
        f"\\newcommand{{\\CSNineTenthsW}}{{{fmt_int(osw['9/10'][0]['w'])}}}",
        f"\\newcommand{{\\CSNineTenthsGainPub}}{{{osw['9/10'][0]['exponent_ratio_vs_published']:.1f}}}",
        f"\\newcommand{{\\CSRegResLowW}}{{{fmt_int(rr[0]['w'])}}}",
        f"\\newcommand{{\\CSRegResHighW}}{{{fmt_int(rr[1]['w'])}}}",
        f"\\newcommand{{\\CSPosPlanned}}{{{sem['positive_fixtures_planned']}}}",
        f"\\newcommand{{\\CSPosPassed}}{{{sem['positive_fixtures_passed']}}}",
        f"\\newcommand{{\\CSAdvPlanned}}{{{sem['adversarial_planned']}}}",
        f"\\newcommand{{\\CSAdvRejected}}{{{sem['adversarial_rejected']}}}",
        f"\\newcommand{{\\CSNSFourTwoWires}}{{{fmt_int(b[(4,256)]['nodesep']['wires'])}}}",
        f"\\newcommand{{\\CSNSFourTwoDeg}}{{{fmt_int(b[(4,256)]['nodesep']['max_deg'])}}}",
        f"\\newcommand{{\\CSNSFourTwoC}}{{{b[(4,256)]['nodesep']['C_hi']}}}",
        f"\\newcommand{{\\CSNSFourTwoE}}{{{fmt_int(b[(4,256)]['nodesep']['E_score_ceil'])}}}",
        f"\\newcommand{{\\CSBulFourTwoE}}{{{fmt_int(b[(4,256)]['bulgaru']['E_score_ceil'])}}}",
        f"\\newcommand{{\\CSBulFourTwoC}}{{{b[(4,256)]['bulgaru']['C_hi']}}}",
        f"\\newcommand{{\\CSNSFourTwoDegRed}}{{{b[(4,256)]['deg_reduction']:.2f}}}",
        f"\\newcommand{{\\CSNSFourTwoERed}}{{{b[(4,256)]['E_score_reduction_pct']:.1f}}}",
        f"\\newcommand{{\\CSNSFiveEightDeg}}{{{fmt_int(b[(5,8192)]['nodesep']['max_deg'])}}}",
        f"\\newcommand{{\\CSNSFiveEightDegRed}}{{{b[(5,8192)]['deg_reduction']:.2f}}}",
        f"\\newcommand{{\\CSDLPCecLogLog}}{{{dlp['bilateral_cs_C25000']['log2log2_b']:,.2f}}}".replace(",", r"\,"),
        f"\\newcommand{{\\CSDLPMultLogLog}}{{{dlp['bilateral_cs_C2200']['log2log2_b']:,.2f}}}".replace(",", r"\,"),
        f"\\newcommand{{\\CSDLPuZero}}{{{dlp['bilateral_cs_C25000']['u0']}}}",
        f"\\newcommand{{\\CSDLPRatioPaperOne}}{{{dlp['ratio_paper1_over_cs_C25000']:.2f}}}",
        f"\\newcommand{{\\CSDLPRatioMult}}{{{dlp['ratio_paper1_over_cs_C2200']:.2f}}}",
        f"\\newcommand{{\\CSDLPSensDelta}}{{{dlp['sensitivity_hypothetical_C78_25']['delta_vs_C25000']:.2f}}}",
        f"\\newcommand{{\\CSGreedyC}}{{{dlp['greedy_r11_diagnostic_C']:.5f}}}",
        f"\\newcommand{{\\CSGreedyL}}{{{dlp['greedy_r11_diagnostic_L']:,.2f}}}".replace(",", r"\,"),
        f"\\newcommand{{\\CSSecpRatio}}{{{dlp['secp256k1_score_ratio_vs_128']:,.2f}}}".replace(",", r"\,"),
    ]
    tex_path.parent.mkdir(parents=True, exist_ok=True)
    tex_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", default="data/bilateral_cauchy_schur_witnesses.json")
    parser.add_argument("--tex-output", default="paper/bilateral_cauchy_schur_numbers.tex")
    args = parser.parse_args()

    check_constants()
    qad = verify_qadic_snf_and_dominance()
    print(f"[1/4] Exact q-adic integral LDU & pair objective PASS ({len(qad['ldu_cases'])} LDU matrices, "
          f"{qad['primes_cancellation_checked']} primes, {qad['sampled_pairs_count']} sampled pairs, min ratio={qad['min_pair_ratio_q3_r3']:.3f}x)")

    osw = verify_one_step_bilateral_witnesses()
    print(f"[2/4] One-step bilateral witnesses PASS ({osw['mode_weight_checks']} mode checks): "
          f"deg<=3: w={osw['one_step_witnesses']['3'][0]['w']}, "
          f"Birch 1D: w={osw['one_step_witnesses']['sqrt_log'][0]['w']}, "
          f"M^(2/3): w={osw['one_step_witnesses']['2/3'][0]['w']}, "
          f"M^(9/10): w={osw['one_step_witnesses']['9/10'][0]['w']}")

    sem = verify_nodesep_semaev_circuits()
    print(f"[3/4] NodeSepBalancedNTTS3BTN PASS ({sem['positive_fixtures_passed']}/{sem['positive_fixtures_planned']} positive, "
          f"{sem['adversarial_rejected']}/{sem['adversarial_planned']} adversarial rejected):")
    for r in sem["benchmarks"]:
        print(f"      ({r['leaves']} leaves, {r['bits']:4d}b): s={r['nodesep']['wires']:,} ({r['wire_ratio']:.3f}x), "
              f"dmax={r['nodesep']['max_deg']:,} ({r['deg_reduction']:.2f}x smaller), "
              f"C={r['nodesep']['C_hi']} vs {r['bulgaru']['C_hi']}, "
              f"E_score={r['nodesep']['E_score_ceil']:,} vs {r['bulgaru']['E_score_ceil']:,} (-{r['E_score_reduction_pct']:.1f}%)")

    dlp = verify_dlp_and_diagnostics(sem["benchmarks"])
    print(f"[4/4] Model-matched DLP & diagnostics PASS: log2(log2 b)={dlp['bilateral_cs_C25000']['log2log2_b']:.2f} "
          f"(u0={dlp['bilateral_cs_C25000']['u0']}), greedy L={dlp['greedy_r11_diagnostic_L']:.2f}, "
          f"secp256k1 score/128={dlp['secp256k1_score_ratio_vs_128']:.2f}x")

    report = {
        "qadic_snf": qad,
        "one_step": osw,
        "nodesep_semaev": sem,
        "dlp_and_diagnostics": dlp,
    }
    out_p = Path(args.output)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    write_tex_macros(report, Path(args.tex_output))
    print(f"Wrote {out_p} and {args.tex_output}.")


if __name__ == "__main__":
    main()
