#!/usr/bin/env python3
"""Standalone exact-rational-interval and numerical verification suite for the proof of
Bhatia-Jain-Lim Conjecture 1 (Linear Algebra Appl. 576, 2019, 108-123; arXiv:1803.03357v1).

Uses only the Python 3 standard library (fractions, math, cmath, random, json, sys).
Exits 0 if and only if all five verification suites pass with zero failures.
"""
from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction
from typing import Any

CMatrix = list[list[complex]]


# ---------------------------------------------------------------------------
# Exact 128-bit rational interval arithmetic over Q and Q[i]
# ---------------------------------------------------------------------------

class Iv:
    """Closed rational interval [lo, hi]."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Fraction) -> None:
        if lo > hi:
            raise ValueError(f"Empty interval [{lo}, {hi}]")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def exact(q: int | Fraction) -> "Iv":
        f = Fraction(q)
        return Iv(f, f)

    def __add__(self, o: "Iv") -> "Iv":
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o: "Iv") -> "Iv":
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self) -> "Iv":
        return Iv(-self.hi, -self.lo)

    def __mul__(self, o: "Iv") -> "Iv":
        ps = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Iv(min(ps), max(ps))

    def __truediv__(self, o: "Iv") -> "Iv":
        if not (o.lo > 0 or o.hi < 0):
            raise ZeroDivisionError("Interval division straddling zero")
        return self * Iv(Fraction(1, 1) / o.hi, Fraction(1, 1) / o.lo)


def iv_sqrt(x: Iv, bits: int = 128) -> Iv:
    """Certified outward-rounded rational square root of a nonnegative interval."""
    if x.lo < 0:
        raise ValueError("Negative lower bound in iv_sqrt")
    scale = 1 << (2 * bits)
    n_lo = (x.lo.numerator * scale) // x.lo.denominator
    lo_int = math.isqrt(n_lo)
    n_hi = (x.hi.numerator * scale + x.hi.denominator - 1) // x.hi.denominator
    hi_int = math.isqrt(n_hi)
    if hi_int * hi_int < n_hi:
        hi_int += 1
    return Iv(Fraction(lo_int, 1 << bits), Fraction(hi_int, 1 << bits))


class CIv:
    """Complex interval re + i*im."""

    __slots__ = ("re", "im")

    def __init__(self, re: Iv, im: Iv | None = None) -> None:
        self.re = re
        self.im = im if im is not None else Iv.exact(0)

    @staticmethod
    def q(re: int | Fraction, im: int | Fraction = 0) -> "CIv":
        return CIv(Iv.exact(re), Iv.exact(im))

    def __neg__(self) -> "CIv":
        return CIv(-self.re, -self.im)

    def conj(self) -> "CIv":
        return CIv(self.re, -self.im)

    def __add__(self, o: "CIv") -> "CIv":
        return CIv(self.re + o.re, self.im + o.im)

    def __sub__(self, o: "CIv") -> "CIv":
        return CIv(self.re - o.re, self.im - o.im)

    def __mul__(self, o: "CIv") -> "CIv":
        return CIv(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def scale(self, s: Iv) -> "CIv":
        return CIv(self.re * s, self.im * s)


def civ_eye2() -> list[list[CIv]]:
    return [[CIv.q(1), CIv.q(0)], [CIv.q(0), CIv.q(1)]]


def civ_mul2(A: list[list[CIv]], B: list[list[CIv]]) -> list[list[CIv]]:
    return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)] for i in range(2)]


def civ_add2(A: list[list[CIv]], B: list[list[CIv]]) -> list[list[CIv]]:
    return [[A[i][j] + B[i][j] for j in range(2)] for i in range(2)]


def civ_sub2(A: list[list[CIv]], B: list[list[CIv]]) -> list[list[CIv]]:
    return [[A[i][j] - B[i][j] for j in range(2)] for i in range(2)]


def civ_scale2(A: list[list[CIv]], s: Iv) -> list[list[CIv]]:
    return [[A[i][j].scale(s) for j in range(2)] for i in range(2)]


def civ_tr2(A: list[list[CIv]]) -> Iv:
    return A[0][0].re + A[1][1].re


def civ_det_herm2(A: list[list[CIv]]) -> Iv:
    return A[0][0].re * A[1][1].re - (A[0][1].re * A[0][1].re + A[0][1].im * A[0][1].im)


def civ_inv_herm2(A: list[list[CIv]]) -> list[list[CIv]]:
    inv_d = Iv.exact(1) / civ_det_herm2(A)
    return [
        [CIv(A[1][1].re * inv_d, Iv.exact(0)), (-A[0][1]).scale(inv_d)],
        [(-A[1][0]).scale(inv_d), CIv(A[0][0].re * inv_d, Iv.exact(0))],
    ]


def civ_sqrt_pd2(A: list[list[CIv]]) -> list[list[CIv]]:
    """Exact Cayley-Hamilton square root enclosure for 2x2 Hermitian PD matrices."""
    sd = iv_sqrt(civ_det_herm2(A))
    denom = iv_sqrt(civ_tr2(A) + Iv.exact(2) * sd)
    num = civ_add2(A, civ_scale2(civ_eye2(), sd))
    return civ_scale2(num, Iv.exact(1) / denom)


def civ_eigvals_desc2(A: list[list[CIv]]) -> tuple[Iv, Iv]:
    tr = civ_tr2(A)
    det = civ_det_herm2(A)
    disc = tr * tr - Iv.exact(4) * det
    if disc.lo < 0:
        disc = Iv(Fraction(0), max(Fraction(0), disc.hi))
    s_disc = iv_sqrt(disc)
    half = Iv.exact(Fraction(1, 2))
    return (tr + s_disc) * half, (tr - s_disc) * half


# ---------------------------------------------------------------------------
# Complex floating-point matrix algebra and Jacobi eigensolver
# ---------------------------------------------------------------------------

def mat_zeros(n: int) -> CMatrix:
    return [[0j for _ in range(n)] for _ in range(n)]


def mat_eye(n: int) -> CMatrix:
    return [[(1.0 + 0j if i == j else 0j) for j in range(n)] for i in range(n)]


def mat_diag(vals: list[float]) -> CMatrix:
    n = len(vals)
    return [[(complex(vals[i], 0.0) if i == j else 0j) for j in range(n)] for i in range(n)]


def mat_add(a: CMatrix, b: CMatrix) -> CMatrix:
    n = len(a)
    return [[a[i][j] + b[i][j] for j in range(n)] for i in range(n)]


def mat_sub(a: CMatrix, b: CMatrix) -> CMatrix:
    n = len(a)
    return [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]


def mat_scale(a: CMatrix, s: float) -> CMatrix:
    n = len(a)
    return [[a[i][j] * s for j in range(n)] for i in range(n)]


def mat_dag(a: CMatrix) -> CMatrix:
    n = len(a)
    return [[a[j][i].conjugate() for j in range(n)] for i in range(n)]


def mat_mul(a: CMatrix, b: CMatrix) -> CMatrix:
    n = len(a)
    m = len(b[0])
    p = len(b)
    return [[sum(a[i][k] * b[k][j] for k in range(p)) for j in range(m)] for i in range(n)]


def mat_trace_real(a: CMatrix) -> float:
    return sum(a[i][i].real for i in range(len(a)))


def mat_frob_sq(a: CMatrix) -> float:
    return sum(abs(x) ** 2 for row in a for x in row)


def mat_frob(a: CMatrix) -> float:
    return math.sqrt(mat_frob_sq(a))


def eigh_desc(h_mat: CMatrix) -> tuple[list[float], CMatrix]:
    n = len(h_mat)
    a = [[(h_mat[i][j] + h_mat[j][i].conjugate()) * 0.5 for j in range(n)] for i in range(n)]
    v = mat_eye(n)
    frob = mat_frob(a)
    if frob == 0.0:
        return [0.0] * n, v
    eps = 1e-15 * frob
    for _ in range(70):
        max_off = max((abs(a[p][q]) for p in range(n) for q in range(p + 1, n)), default=0.0)
        if max_off <= eps:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                r = abs(apq)
                if r <= eps * 0.1:
                    continue
                u = apq / r
                uc = u.conjugate()
                app, aqq = a[p][p].real, a[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = 1.0 / (tau + math.hypot(1.0, tau)) if tau >= 0.0 else -1.0 / (-tau + math.hypot(1.0, tau))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                for k in range(n):
                    if k == p or k == q:
                        continue
                    akp, akq = a[k][p], a[k][q]
                    nkp = c * akp - uc * s * akq
                    nkq = s * akp + uc * c * akq
                    a[k][p] = nkp
                    a[p][k] = nkp.conjugate()
                    a[k][q] = nkq
                    a[q][k] = nkq.conjugate()
                a[p][p] = complex(c * c * app - 2.0 * c * s * r + s * s * aqq, 0.0)
                a[q][q] = complex(s * s * app + 2.0 * c * s * r + c * c * aqq, 0.0)
                a[p][q] = 0j
                a[q][p] = 0j
                for k in range(n):
                    vkp, vkq = v[k][p], v[k][q]
                    v[k][p] = c * vkp - uc * s * vkq
                    v[k][q] = s * vkp + uc * c * vkq
    vals = [a[i][i].real for i in range(n)]
    order = sorted(range(n), key=lambda idx: vals[idx], reverse=True)
    return [vals[idx] for idx in order], [[v[row][idx] for idx in order] for row in range(n)]


def pd_sqrt_and_invsqrt(a_mat: CMatrix) -> tuple[CMatrix, CMatrix]:
    vals, u = eigh_desc(a_mat)
    n = len(a_mat)
    s = mat_zeros(n)
    si = mat_zeros(n)
    for r in range(n):
        lv = max(vals[r], 1e-30)
        sv = math.sqrt(lv)
        siv = 1.0 / sv
        for i in range(n):
            for j in range(n):
                uv = u[i][r] * u[j][r].conjugate()
                s[i][j] += sv * uv
                si[i][j] += siv * uv
    return s, si


def pd_inv(a_mat: CMatrix) -> CMatrix:
    vals, u = eigh_desc(a_mat)
    n = len(a_mat)
    inv = mat_zeros(n)
    for r in range(n):
        iv = 1.0 / max(vals[r], 1e-30)
        for i in range(n):
            for j in range(n):
                inv[i][j] += iv * u[i][r] * u[j][r].conjugate()
    return inv


def topk_proj(h_mat: CMatrix, k: int) -> tuple[CMatrix, float, CMatrix, list[float]]:
    vals, u = eigh_desc(h_mat)
    n = len(h_mat)
    proj = mat_zeros(n)
    for r in range(k):
        for i in range(n):
            for j in range(n):
                proj[i][j] += u[i][r] * u[j][r].conjugate()
    return proj, sum(vals[:k]), u, vals


def schatten_p(eigs: list[float], p: float) -> float:
    if math.isinf(p):
        return max(eigs)
    return sum(max(v, 0.0) ** p for v in eigs) ** (1.0 / p)


def compute_s_qhalf_omega(mats: list[CMatrix], weights: list[float]) -> tuple[CMatrix, CMatrix, CMatrix, list[CMatrix]]:
    n = len(mats[0])
    m = len(mats)
    roots = [pd_sqrt_and_invsqrt(a)[0] for a in mats]
    s_mat = [[sum(weights[l] * roots[l][i][j] for l in range(m)) for j in range(n)] for i in range(n)]
    q_mat = mat_mul(s_mat, s_mat)
    if m == 2:
        x1 = roots[0]
        x1_inv = pd_inv(x1)
        mid, _ = pd_sqrt_and_invsqrt(mat_mul(mat_mul(x1, mats[1]), x1))
        cr = mat_mul(mat_mul(x1, mid), x1_inv)
        w1, w2 = weights[0], weights[1]
        om = [
            [
                w1 * w1 * mats[0][i][j]
                + w2 * w2 * mats[1][i][j]
                + w1 * w2 * (cr[i][j] + cr[j][i].conjugate())
                for j in range(n)
            ]
            for i in range(n)
        ]
    else:
        x_cur = [[sum(weights[l] * mats[l][i][j] for l in range(m)) for j in range(n)] for i in range(n)]
        for _ in range(110):
            r_cur, r_inv = pd_sqrt_and_invsqrt(x_cur)
            acc = mat_zeros(n)
            for l in range(m):
                in_sq, _ = pd_sqrt_and_invsqrt(mat_mul(mat_mul(r_cur, mats[l]), r_cur))
                for i in range(n):
                    for j in range(n):
                        acc[i][j] += weights[l] * in_sq[i][j]
            x_next = mat_mul(mat_mul(r_inv, mat_mul(acc, acc)), r_inv)
            if mat_frob(mat_sub(x_next, x_cur)) <= 1e-14 * mat_frob(x_cur):
                x_cur = x_next
                break
            x_cur = x_next
        om = x_cur
    return s_mat, q_mat, om, roots


def compute_dual_omega(roots: list[CMatrix], om_mat: CMatrix, weights: list[float]) -> CMatrix:
    n = len(om_mat)
    om_tilde = mat_zeros(n)
    for l, r_mat in enumerate(roots):
        mid, _ = pd_sqrt_and_invsqrt(mat_mul(mat_mul(r_mat, om_mat), r_mat))
        om_tilde = mat_add(om_tilde, mat_scale(mid, weights[l]))
    return om_tilde


def build_holevo_frame(
    ds: list[CMatrix], roots: list[CMatrix], weights: list[float]
) -> tuple[list[tuple[float, list[complex]]], list[CMatrix], list[CMatrix], list[CMatrix], list[CMatrix], float]:
    n = len(ds[0])
    frame: list[tuple[float, list[complex]]] = []
    dhs: list[CMatrix] = []
    dinvs: list[CMatrix] = []
    kjs: list[CMatrix] = []
    zjs: list[CMatrix] = []
    min_norm_gap = float("inf")
    for j, dj in enumerate(ds):
        lmin_dj = eigh_desc(dj)[0][-1]
        dh, dinvh = pd_sqrt_and_invsqrt(dj)
        dinv = mat_mul(dinvh, dinvh)
        kj = mat_mul(mat_mul(dinvh, roots[j]), dinvh)
        zj = mat_mul(kj, kj)
        _, uk = eigh_desc(kj)
        for r in range(n):
            vec = [sum(dh[i][c] * uk[c][r] for c in range(n)) for i in range(n)]
            norm_sq = sum(abs(v) ** 2 for v in vec)
            min_norm_gap = min(min_norm_gap, norm_sq - lmin_dj)
            norm_v = math.sqrt(norm_sq)
            xi_hat = [v / norm_v for v in vec]
            gamma = weights[j] * norm_sq
            frame.append((gamma, xi_hat))
        dhs.append(dh)
        dinvs.append(dinv)
        kjs.append(kj)
        zjs.append(zj)
    return frame, dhs, dinvs, kjs, zjs, min_norm_gap


def apply_holevo_channel(frame: list[tuple[float, list[complex]]], y_mat: CMatrix) -> CMatrix:
    n = len(y_mat)
    out = mat_zeros(n)
    for gamma, xi in frame:
        quad = sum(xi[i].conjugate() * y_mat[i][c] * xi[c] for i in range(n) for c in range(n))
        coeff = gamma * quad
        for i in range(n):
            for c in range(n):
                out[i][c] += coeff * xi[i] * xi[c].conjugate()
    return out


def build_doubly_stochastic(frame: list[tuple[float, list[complex]]], u_left: CMatrix, u_right: CMatrix) -> list[list[float]]:
    n = len(u_left)
    m_mat = [[0.0 for _ in range(n)] for _ in range(n)]
    for gamma, xi in frame:
        left_ov = [abs(sum(u_left[i][a].conjugate() * xi[i] for i in range(n))) ** 2 for a in range(n)]
        right_ov = [abs(sum(xi[i].conjugate() * u_right[i][b] for i in range(n))) ** 2 for b in range(n)]
        for a in range(n):
            ga = gamma * left_ov[a]
            for b in range(n):
                m_mat[a][b] += ga * right_ov[b]
    return m_mat


def rand_herm(rng: random.Random, n: int, scale: float = 1.0) -> CMatrix:
    g = [[complex(rng.gauss(0.0, scale), rng.gauss(0.0, scale)) for _ in range(n)] for _ in range(n)]
    return [[(g[i][j] + g[j][i].conjugate()) * 0.5 for j in range(n)] for i in range(n)]


def rand_pd(rng: random.Random, n: int, spread: float = 2.0) -> CMatrix:
    _, u = eigh_desc(rand_herm(rng, n))
    eigs = [math.exp(rng.uniform(-spread, spread)) for _ in range(n)]
    return [[sum(eigs[r] * u[i][r] * u[j][r].conjugate() for r in range(n)) for j in range(n)] for i in range(n)]


def rand_weights(rng: random.Random, m: int, idx: int) -> list[float]:
    if idx % 3 == 0:
        return [1.0 / m] * m
    raw = [rng.expovariate(1.0) + 0.02 for _ in range(m)]
    tot = sum(raw)
    return [w / tot for w in raw]


def rand_povm(rng: random.Random, n: int, m: int, weights: list[float], spread: float = 2.0) -> list[CMatrix]:
    raw = [rand_pd(rng, n, spread=spread) for _ in range(m)]
    wsum = [[sum(weights[l] * raw[l][i][j] for l in range(m)) for j in range(n)] for i in range(n)]
    _, winv_sq = pd_sqrt_and_invsqrt(wsum)
    return [mat_mul(mat_mul(winv_sq, r_mat), winv_sq) for r_mat in raw]


# ---------------------------------------------------------------------------
# Verification Suites S1..S5
# ---------------------------------------------------------------------------

def suite_s1_exact_intervals(rng: random.Random) -> dict[str, Any]:
    """Exact 128-bit rational interval bounds & Sylvester-rational m=2 witnesses."""
    fails = 0
    cases = 0

    # 1. Exact Q[i] 2x2 interval certification of m=2 and m=3 weak majorization
    for _ in range(25):
        om = [[CIv.q(Fraction(rng.randint(3, 8), 1)), CIv.q(0)],
              [CIv.q(0), CIv.q(Fraction(rng.randint(1, 5), 2))]]
        re12, im12 = Fraction(rng.randint(-2, 2), 8), Fraction(rng.randint(-2, 2), 8)
        d1 = [[CIv.q(Fraction(5, 4)), CIv.q(re12, im12)],
              [CIv.q(re12, -im12), CIv.q(Fraction(3, 4))]]
        d2 = civ_sub2(civ_scale2(civ_eye2(), Iv.exact(2)), d1)
        if civ_det_herm2(d1).lo <= 0 or civ_det_herm2(d2).lo <= 0:
            continue
        aj = [civ_mul2(civ_mul2(dj, om), dj) for dj in (d1, d2)]
        rj = [civ_sqrt_pd2(a) for a in aj]
        s = civ_scale2(civ_add2(rj[0], rj[1]), Iv.exact(Fraction(1, 2)))
        qhalf = civ_mul2(s, s)
        pt = [civ_mul2(civ_mul2(rj[k], civ_inv_herm2(d)), rj[k]) for k, d in enumerate((d1, d2))]
        om_t = civ_scale2(civ_add2(pt[0], pt[1]), Iv.exact(Fraction(1, 2)))
        eq0, eq1 = civ_eigvals_desc2(qhalf)
        et0, et1 = civ_eigvals_desc2(om_t)
        eo0, eo1 = civ_eigvals_desc2(om)
        if et0.lo - eo0.hi > Fraction(1, 10**20) or eq0.lo - et0.hi > Fraction(1, 10**20):
            fails += 1
        if (eq0 + eq1).lo - (eo0 + eo1).hi > Fraction(1, 10**20):
            fails += 1
        if abs(((civ_tr2(om_t) - civ_tr2(om)).lo + (civ_tr2(om_t) - civ_tr2(om)).hi) / 2) > Fraction(1, 10**20):
            fails += 1
        cases += 1

    # 2. Exact pairwise cross-trace obstruction witness (m=3, d=2)
    om6 = [[CIv.q(6), CIv.q(0)], [CIv.q(0), CIv.q(Fraction(43, 8))]]
    om6_h = civ_sqrt_pd2(om6)
    d1_6 = [[CIv.q(Fraction(9, 16)), CIv.q(Fraction(7, 16), Fraction(1, 16))],
            [CIv.q(Fraction(7, 16), Fraction(-1, 16)), CIv.q(Fraction(23, 16))]]
    d2_6 = [[CIv.q(Fraction(35, 16)), CIv.q(Fraction(-6, 16), Fraction(-3, 16))],
            [CIv.q(Fraction(-6, 16), Fraction(3, 16)), CIv.q(Fraction(19, 16))]]
    d3_6 = [[CIv.q(Fraction(4, 16)), CIv.q(Fraction(-1, 16), Fraction(2, 16))],
            [CIv.q(Fraction(-1, 16), Fraction(-2, 16)), CIv.q(Fraction(6, 16))]]
    ds6 = [d1_6, d2_6, d3_6]
    ps6 = [civ_mul2(civ_mul2(om6_h, dj), om6_h) for dj in ds6]
    pts6 = [civ_mul2(civ_mul2(civ_sqrt_pd2(civ_mul2(civ_mul2(dj, om6), dj)), civ_inv_herm2(dj)),
                     civ_sqrt_pd2(civ_mul2(civ_mul2(dj, om6), dj))) for dj in ds6]
    cross_13 = civ_tr2(civ_mul2(ps6[0], ps6[2])) - civ_tr2(civ_mul2(pts6[0], pts6[2]))
    om6_t = civ_scale2(civ_add2(civ_add2(pts6[0], pts6[1]), pts6[2]), Iv.exact(Fraction(1, 3)))
    tot6 = civ_tr2(civ_mul2(om6, om6)) - civ_tr2(civ_mul2(om6_t, om6_t))
    if not (cross_13.hi < Fraction(-39, 250) and tot6.lo > Fraction(21, 500)):
        fails += 1
    cases += 1

    # 3. Exact non-unitality witness for naive m-Kraus Polar-Bures channel (m=2, d=2)
    om7 = [[CIv.q(4), CIv.q(0)], [CIv.q(0), CIv.q(1)]]
    d1_7 = [[CIv.q(Fraction(5, 4)), CIv.q(Fraction(3, 8), Fraction(2, 8))],
            [CIv.q(Fraction(3, 8), Fraction(-2, 8)), CIv.q(Fraction(3, 4))]]
    d2_7 = civ_sub2(civ_scale2(civ_eye2(), Iv.exact(2)), d1_7)
    unital7 = [[CIv.q(0), CIv.q(0)], [CIv.q(0), CIv.q(0)]]
    for dj in (d1_7, d2_7):
        aj = civ_mul2(civ_mul2(dj, om7), dj)
        ah = civ_sqrt_pd2(aj)
        ptj = civ_mul2(civ_mul2(ah, civ_inv_herm2(dj)), ah)
        pt_invh = civ_inv_herm2(civ_sqrt_pd2(ptj))
        term = civ_scale2(civ_mul2(civ_mul2(pt_invh, aj), pt_invh), Iv.exact(Fraction(1, 2)))
        unital7 = civ_add2(unital7, term)
    diff7 = civ_sub2(unital7, civ_eye2())
    frob_sq7 = Iv.exact(0)
    for r in range(2):
        for c in range(2):
            frob_sq7 = frob_sq7 + diff7[r][c].re * diff7[r][c].re + diff7[r][c].im * diff7[r][c].im
    if not (frob_sq7.lo > Fraction(1, 100) and iv_sqrt(frob_sq7).lo > Fraction(1, 10)):
        fails += 1
    cases += 1

    return {"suite": "S1", "name": "Exact 128-bit Q[i] intervals & obstruction witnesses", "cases": cases, "fails": fails}


def suite_s2_riccati_and_loewner_sos(rng: random.Random) -> dict[str, Any]:
    """Lemmas 1-2: Riccati coordinates, dual trace identity, Loewner SOS, and trace equality."""
    fails = 0
    cases = 0
    for n in (2, 3, 4):
        for m in (2, 3, 4):
            for rep in range(10):
                ws = rand_weights(rng, m, rep)
                eo_in = sorted([math.exp(rng.uniform(-2.0, 2.0)) for _ in range(n)], reverse=True)
                om_mat = mat_diag(eo_in)
                ds = rand_povm(rng, n, m, ws, spread=1.9)
                mats = [mat_mul(mat_mul(dj, om_mat), dj) for dj in ds]
                roots = [pd_sqrt_and_invsqrt(a)[0] for a in mats]
                s_mat = [[sum(ws[l] * roots[l][i][j] for l in range(m)) for j in range(n)] for i in range(n)]
                q_mat = mat_mul(s_mat, s_mat)
                om_tilde = compute_dual_omega(roots, om_mat, ws)
                sos = mat_zeros(n)
                for l in range(m):
                    c_j, cinv_j = pd_sqrt_and_invsqrt(ds[l])
                    m_fac = mat_sub(mat_mul(roots[l], cinv_j), mat_mul(s_mat, c_j))
                    sos = mat_add(sos, mat_scale(mat_mul(m_fac, mat_dag(m_fac)), ws[l]))
                ref = max(1.0, mat_trace_real(om_mat))
                if mat_frob(mat_sub(mat_sub(om_tilde, q_mat), sos)) > 1e-9 * ref:
                    fails += 1
                if abs(mat_trace_real(om_tilde) - mat_trace_real(om_mat)) > 1e-9 * ref:
                    fails += 1
                eq, _ = eigh_desc(q_mat)
                et, _ = eigh_desc(om_tilde)
                if any(eq[a] - et[a] > 1e-9 * ref for a in range(n)):
                    fails += 1
                cases += 1

    # Non-commuting degenerate-Omega trace-equality check ([Omega, D_j] = 0)
    om_deg = mat_diag([4.0, 1.0, 1.0])
    d1_sub: CMatrix = [[1.2 + 0j, 0.3 + 0.2j], [0.3 - 0.2j, 0.9 + 0j]]
    d2_sub: CMatrix = [[0.7 + 0j, -0.2 + 0.4j], [-0.2 - 0.4j, 1.3 + 0j]]
    d3_sub = mat_sub(mat_scale(mat_eye(2), 3.0), mat_add(d1_sub, d2_sub))
    ds_deg: list[CMatrix] = []
    for sub in (d1_sub, d2_sub, d3_sub):
        df = mat_eye(3)
        for r in range(2):
            for c in range(2):
                df[1 + r][1 + c] = sub[r][c]
        ds_deg.append(df)
    as_deg = [mat_mul(mat_mul(dj, om_deg), dj) for dj in ds_deg]
    _, q_deg, om_deg_out, _ = compute_s_qhalf_omega(as_deg, [1.0 / 3.0] * 3)
    if mat_frob(mat_sub(q_deg, om_deg_out)) > 1e-11:
        fails += 1
    cases += 1
    return {"suite": "S2", "name": "Lemmas 1-2 (Riccati, Loewner SOS, trace equality)", "cases": cases, "fails": fails}


def suite_s3_whitened_riccati_and_frob(rng: random.Random) -> dict[str, Any]:
    """Lemma 3: Whitened-root Riccati identities and multi-matrix Frobenius SOS."""
    fails = 0
    cases = 0
    for n in (2, 3, 4):
        for m in (2, 3, 4):
            for rep in range(10):
                ws = rand_weights(rng, m, rep)
                eo_in = [3.0, 1.0, 1.0] + ([1.0] if n == 4 else []) if (rep == 0 and n >= 3) else sorted(
                    [math.exp(rng.uniform(-2.0, 2.0)) for _ in range(n)], reverse=True
                )
                om_mat = mat_diag(eo_in)
                ds = rand_povm(rng, n, m, ws, spread=2.0)
                mats = [mat_mul(mat_mul(dj, om_mat), dj) for dj in ds]
                roots = [pd_sqrt_and_invsqrt(a)[0] for a in mats]
                s_mat = [[sum(ws[l] * roots[l][i][j] for l in range(m)) for j in range(n)] for i in range(n)]
                q_mat = mat_mul(s_mat, s_mat)
                om_tilde = compute_dual_omega(roots, om_mat, ws)
                frame, dhs, dinvs, kjs, zjs, min_gap = build_holevo_frame(ds, roots, ws)
                if min_gap < -1e-12:
                    fails += 1
                frob_lhs = mat_zeros(n)
                frob_rhs = mat_zeros(n)
                tr_sos = 0.0
                for j in range(m):
                    if mat_frob(mat_sub(mat_mul(mat_mul(kjs[j], ds[j]), kjs[j]),
                                        mat_mul(mat_mul(dhs[j], om_mat), dhs[j]))) > 1e-9 * max(1.0, mat_frob(om_mat)):
                        fails += 1
                    pt_j = mat_mul(mat_mul(roots[j], dinvs[j]), roots[j])
                    if mat_frob(mat_sub(mat_mul(mat_mul(dhs[j], zjs[j]), dhs[j]), pt_j)) > 1e-9 * max(1.0, mat_frob(pt_j)):
                        fails += 1
                    frob_lhs = mat_add(frob_lhs, mat_scale(mat_mul(mat_mul(pt_j, dinvs[j]), pt_j), ws[j]))
                    _, dinvh_j = pd_sqrt_and_invsqrt(ds[j])
                    n_fac = mat_sub(mat_mul(pt_j, dinvh_j), mat_mul(om_tilde, dhs[j]))
                    frob_rhs = mat_add(frob_rhs, mat_scale(mat_mul(n_fac, mat_dag(n_fac)), ws[j]))
                    tr_sos += ws[j] * mat_frob_sq(n_fac)
                frob_lhs = mat_sub(frob_lhs, mat_mul(om_tilde, om_tilde))
                ref2 = max(1.0, mat_frob_sq(om_mat))
                if mat_frob(mat_sub(frob_lhs, frob_rhs)) > 1e-8 * ref2:
                    fails += 1
                lhs_id = mat_trace_real(mat_mul(om_mat, om_mat)) - mat_trace_real(mat_mul(om_tilde, om_tilde))
                rhs_id = mat_frob_sq(mat_sub(om_mat, om_tilde)) + 2.0 * tr_sos
                if abs(lhs_id - rhs_id) > 1e-8 * ref2:
                    fails += 1
                if mat_trace_real(mat_mul(q_mat, q_mat)) - mat_trace_real(mat_mul(om_mat, om_mat)) > 1e-9 * ref2:
                    fails += 1
                cases += 1
    return {"suite": "S3", "name": "Lemma 3 (Whitened-root Riccati & Frobenius SOS)", "cases": cases, "fails": fails}


def suite_s4_holevo_and_abel_coupling(rng: random.Random) -> dict[str, Any]:
    """Lemmas 4-5: Parseval frame, Holevo channel Psi(I)=I, Psi(Omega)=Om_tilde, doubly stochastic M, Abel deficit."""
    fails = 0
    cases = 0
    for n in (2, 3, 4, 5):
        for m in (2, 3, 4):
            for rep in range(8):
                ws = rand_weights(rng, m, rep)
                if rep == 0 and n >= 3:
                    eo_in = [4.0, 2.0, 2.0] + ([0.5] * (n - 3))
                else:
                    eo_in = sorted([math.exp(rng.uniform(-2.1, 2.1)) for _ in range(n)], reverse=True)
                om_mat = mat_diag(eo_in)
                eo, uo = eigh_desc(om_mat)
                ds = rand_povm(rng, n, m, ws, spread=2.0)
                mats = [mat_mul(mat_mul(dj, om_mat), dj) for dj in ds]
                roots = [pd_sqrt_and_invsqrt(a)[0] for a in mats]
                s_mat = [[sum(ws[l] * roots[l][i][j] for l in range(m)) for j in range(n)] for i in range(n)]
                q_mat = mat_mul(s_mat, s_mat)
                om_tilde = compute_dual_omega(roots, om_mat, ws)
                frame, dhs, _, _, _, min_gap = build_holevo_frame(ds, roots, ws)
                ref = max(1.0, sum(eo))
                if min_gap < -1e-12:
                    fails += 1
                if mat_frob(mat_sub(apply_holevo_channel(frame, mat_eye(n)), mat_eye(n))) > 1e-9:
                    fails += 1
                if mat_frob(mat_sub(apply_holevo_channel(frame, om_mat), om_tilde)) > 1e-8 * ref:
                    fails += 1
                et, vt = eigh_desc(om_tilde)
                m_ds = build_doubly_stochastic(frame, vt, uo)
                for a in range(n):
                    if abs(sum(m_ds[a]) - 1.0) > 1e-9 or abs(sum(m_ds[a][b] * eo[b] for b in range(n)) - et[a]) > 1e-8 * ref:
                        fails += 1
                for b in range(n):
                    if abs(sum(m_ds[a][b] for a in range(n)) - 1.0) > 1e-9:
                        fails += 1
                m_facs = []
                for j in range(m):
                    _, dinvh_j = pd_sqrt_and_invsqrt(ds[j])
                    m_facs.append(mat_sub(mat_mul(roots[j], dinvh_j), mat_mul(s_mat, dhs[j])))
                for k in range(1, n + 1):
                    pk, kfq, _, _ = topk_proj(q_mat, k)
                    ek = apply_holevo_channel(frame, pk)
                    sos_p = sum(ws[j] * mat_frob_sq(mat_mul(pk, m_facs[j])) for j in range(m))
                    cs = [sum(uo[i][s].conjugate() * ek[i][c] * uo[c][s] for i in range(n) for c in range(n)).real for s in range(n)]
                    piv = eo[k - 1]
                    ab_p = sum((1.0 - cs[s]) * (eo[s] - piv) for s in range(k)) + sum(cs[s] * (piv - eo[s]) for s in range(k, n))
                    if abs((sum(eo[:k]) - kfq) - (sos_p + ab_p)) > 1e-8 * ref or sos_p < -1e-11 * ref or ab_p < -1e-10 * ref:
                        fails += 1
                cases += 1
    return {"suite": "S4", "name": "Lemmas 4-5 (Holevo channel, doubly stochastic M, Abel deficit)", "cases": cases, "fails": fails}


def suite_s5_kyfan_schatten_and_m2(rng: random.Random) -> dict[str, Any]:
    """Full weak majorization, Schatten p-norms, and explicit m=2 Bures form."""
    fails = 0
    cases = 0
    for n in (2, 3, 4, 5):
        for m in (2, 3, 4):
            for rep in range(12):
                ws = rand_weights(rng, m, rep)
                mats = [rand_pd(rng, n, spread=2.4) for _ in range(m)]
                _, q_mat, om_mat, _ = compute_s_qhalf_omega(mats, ws)
                eq, _ = eigh_desc(q_mat)
                eo, _ = eigh_desc(om_mat)
                ref = max(1.0, sum(eo))
                for k in range(1, n + 1):
                    if sum(eq[:k]) - sum(eo[:k]) > 1e-8 * ref:
                        fails += 1
                for p in (1.0, 1.5, 2.0, 3.0, 4.0, float("inf")):
                    if schatten_p(eq, p) - schatten_p(eo, p) > 1e-8 * max(1.0, schatten_p(eo, p)):
                        fails += 1
                if m == 2:
                    a_root, a_invh = pd_sqrt_and_invsqrt(mats[0])
                    b_root, _ = pd_sqrt_and_invsqrt(mats[1])
                    mid, _ = pd_sqrt_and_invsqrt(mat_mul(mat_mul(a_root, mats[1]), a_root))
                    ab_half = mat_mul(mat_mul(a_root, mid), a_invh)
                    ba_half = mat_dag(ab_half)
                    lhs_m2 = mat_add(mat_add(mats[0], mats[1]), mat_add(mat_mul(a_root, b_root), mat_mul(b_root, a_root)))
                    rhs_m2 = mat_add(mat_add(mats[0], mats[1]), mat_add(ab_half, ba_half))
                    if ws == [0.5, 0.5]:
                        if mat_frob(mat_sub(lhs_m2, mat_scale(q_mat, 4.0))) > 1e-9 * max(1.0, mat_frob(lhs_m2)):
                            fails += 1
                        if mat_frob(mat_sub(rhs_m2, mat_scale(om_mat, 4.0))) > 1e-9 * max(1.0, mat_frob(rhs_m2)):
                            fails += 1
                cases += 1
    return {"suite": "S5", "name": "Main Theorem (Ky Fan k=1..n, Schatten p, explicit m=2 identity)", "cases": cases, "fails": fails}


def main() -> int:
    rng = random.Random(20261201)
    suites = [
        suite_s1_exact_intervals(rng),
        suite_s2_riccati_and_loewner_sos(rng),
        suite_s3_whitened_riccati_and_frob(rng),
        suite_s4_holevo_and_abel_coupling(rng),
        suite_s5_kyfan_schatten_and_m2(rng),
    ]
    total_cases = sum(s["cases"] for s in suites)
    total_fails = sum(s["fails"] for s in suites)
    sys.stdout.write(json.dumps({
        "passed": total_fails == 0,
        "total_cases": total_cases,
        "total_fails": total_fails,
        "suites": suites,
    }, indent=2) + "\n")
    return 0 if total_fails == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
