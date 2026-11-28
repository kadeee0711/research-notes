#!/usr/bin/env python3
"""Standalone exact-rational and numerical verification suite for the proof of
the Audenaert-Kittaneh multi-matrix trace inequality (Banach Center Publ. 112,
2017; arXiv:1201.5232v3, Section 8.3, eq. (47)) with sharp constant c = 1.

Uses only the Python 3 standard library (fractions, math, cmath, random, json).
Exits 0 if and only if all five verification suites pass with zero failures.
"""
from __future__ import annotations

import cmath
import json
import math
import random
import sys
from fractions import Fraction
from typing import Any

CMatrix = list[list[complex]]


# ---------------------------------------------------------------------------
# Exact Gaussian-rational arithmetic over Q[i]
# ---------------------------------------------------------------------------

class QComplex:
    __slots__ = ("re", "im")

    def __init__(self, re: int | Fraction = 0, im: int | Fraction = 0) -> None:
        self.re = Fraction(re)
        self.im = Fraction(im)

    def conj(self) -> "QComplex":
        return QComplex(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def __add__(self, other: "QComplex") -> "QComplex":
        return QComplex(self.re + other.re, self.im + other.im)

    def __sub__(self, other: "QComplex") -> "QComplex":
        return QComplex(self.re - other.re, self.im - other.im)

    def __mul__(self, other: "QComplex") -> "QComplex":
        return QComplex(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QComplex):
            return False
        return self.re == other.re and self.im == other.im


QMatrix = list[list[QComplex]]


def q_zeros(n: int, m: int | None = None) -> QMatrix:
    if m is None:
        m = n
    return [[QComplex() for _ in range(m)] for _ in range(n)]


def q_mul(a: QMatrix, b: QMatrix) -> QMatrix:
    r, k_len, c = len(a), len(a[0]), len(b[0])
    out = q_zeros(r, c)
    for i in range(r):
        for k in range(k_len):
            aik = a[i][k]
            if aik.re == 0 and aik.im == 0:
                continue
            for j in range(c):
                out[i][j] = out[i][j] + aik * b[k][j]
    return out


def q_add(a: QMatrix, b: QMatrix) -> QMatrix:
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def q_sub(a: QMatrix, b: QMatrix) -> QMatrix:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def q_trace_re(a: QMatrix) -> Fraction:
    return sum((a[i][i].re for i in range(len(a))), Fraction(0))


def isqrt_floor(n: int) -> int:
    return math.isqrt(n)


def frac_sqrt_bounds(x: Fraction, denom_bits: int = 40) -> tuple[Fraction, Fraction]:
    """Rigorous rational interval [lo, hi] enclosing sqrt(x) for x >= 0."""
    assert x >= 0
    if x == 0:
        return Fraction(0), Fraction(0)
    scale = 1 << denom_bits
    scaled_num = x.numerator * (scale * scale)
    q, rem = divmod(scaled_num, x.denominator)
    lo_int = isqrt_floor(q)
    if lo_int * lo_int == q and rem == 0:
        exact = Fraction(lo_int, scale)
        return exact, exact
    return Fraction(lo_int, scale), Fraction(lo_int + 1, scale)


# ---------------------------------------------------------------------------
# Pure-Python complex Hermitian Jacobi eigensolver
# ---------------------------------------------------------------------------

def zeros(n: int, m: int | None = None) -> CMatrix:
    if m is None:
        m = n
    return [[0j for _ in range(m)] for _ in range(n)]


def eye(n: int) -> CMatrix:
    out = zeros(n, n)
    for i in range(n):
        out[i][i] = 1.0 + 0j
    return out


def mat_dagger(a: CMatrix) -> CMatrix:
    r, c = len(a), len(a[0])
    return [[a[i][j].conjugate() for i in range(r)] for j in range(c)]


def mat_add(a: CMatrix, b: CMatrix) -> CMatrix:
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_sub(a: CMatrix, b: CMatrix) -> CMatrix:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_scale(a: CMatrix, s: complex) -> CMatrix:
    return [[a[i][j] * s for j in range(len(a[0]))] for i in range(len(a))]


def mat_mul(a: CMatrix, b: CMatrix) -> CMatrix:
    r, k_len, c = len(a), len(a[0]), len(b[0])
    out = zeros(r, c)
    for i in range(r):
        ai, oi = a[i], out[i]
        for k in range(k_len):
            aik = ai[k]
            if aik == 0j:
                continue
            bk = b[k]
            for j in range(c):
                oi[j] += aik * bk[j]
    return out


def mat_trace(a: CMatrix) -> complex:
    return sum((a[i][i] for i in range(len(a))), 0j)


def mat_frob_norm(a: CMatrix) -> float:
    return math.sqrt(sum(abs(x) * abs(x) for row in a for x in row))


def hermitize(a: CMatrix) -> CMatrix:
    n = len(a)
    out = zeros(n, n)
    for i in range(n):
        out[i][i] = complex(a[i][i].real, 0.0)
        for j in range(i + 1, n):
            avg = 0.5 * (a[i][j] + a[j][i].conjugate())
            out[i][j] = avg
            out[j][i] = avg.conjugate()
    return out


def hermitian_eigh(a_in: CMatrix, tol: float = 1e-14, max_sweeps: int = 80) -> tuple[list[float], CMatrix]:
    n = len(a_in)
    if n == 0:
        return [], []
    if n == 1:
        return [a_in[0][0].real], [[1.0 + 0j]]
    a = hermitize(a_in)
    v = eye(n)
    scale = mat_frob_norm(a)
    if scale == 0.0:
        return [0.0] * n, v
    eps = tol * scale

    for _ in range(max_sweeps):
        max_off = max(abs(a[p][q]) for p in range(n) for q in range(p + 1, n))
        if max_off <= eps:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                r = abs(apq)
                if r <= eps * 0.1:
                    continue
                u = apq / r
                u_conj = u.conjugate()
                app, aqq = a[p][p].real, a[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = 1.0 / (tau + math.hypot(1.0, tau)) if tau >= 0.0 else -1.0 / (-tau + math.hypot(1.0, tau))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                for k in range(n):
                    if k == p or k == q:
                        continue
                    akp, akq = a[k][p], a[k][q]
                    new_kp = c * akp - u_conj * s * akq
                    new_kq = s * akp + u_conj * c * akq
                    a[k][p] = new_kp
                    a[p][k] = new_kp.conjugate()
                    a[k][q] = new_kq
                    a[q][k] = new_kq.conjugate()
                a[p][p] = complex(c * c * app - 2.0 * c * s * r + s * s * aqq, 0.0)
                a[q][q] = complex(s * s * app + 2.0 * c * s * r + c * c * aqq, 0.0)
                a[p][q] = 0j
                a[q][p] = 0j
                for k in range(n):
                    vkp, vkq = v[k][p], v[k][q]
                    v[k][p] = c * vkp - u_conj * s * vkq
                    v[k][q] = s * vkp + u_conj * c * vkq

    vals = [a[i][i].real for i in range(n)]
    order = sorted(range(n), key=lambda idx: vals[idx], reverse=True)
    return [vals[idx] for idx in order], [[v[row][idx] for idx in order] for row in range(n)]


def psd_sqrt(a: CMatrix) -> CMatrix:
    vals, v = hermitian_eigh(a)
    n = len(a)
    vs = zeros(n, n)
    for j in range(n):
        sv = math.sqrt(max(vals[j], 0.0))
        for i in range(n):
            vs[i][j] = v[i][j] * sv
    return hermitize(mat_mul(vs, mat_dagger(v)))


def trace_sqrt(a: CMatrix, zero_rel_tol: float = 1e-13) -> float:
    vals, _ = hermitian_eigh(a)
    if not vals:
        return 0.0
    cutoff = zero_rel_tol * max(max(vals), 0.0)
    return sum(math.sqrt(x) for x in vals if x > cutoff)


def trace_norm_hermitian(a: CMatrix) -> float:
    vals, _ = hermitian_eigh(a)
    return sum(abs(x) for x in vals)


def eval_L(mats: list[CMatrix]) -> float:
    d = len(mats[0])
    sq_sum = zeros(d, d)
    for a in mats:
        sq_sum = mat_add(sq_sum, mat_mul(a, a))
    return sum(mat_trace(a).real for a in mats) - trace_sqrt(sq_sum)


def eval_R2(a: CMatrix, b: CMatrix) -> float:
    return mat_trace(a).real + mat_trace(b).real - trace_norm_hermitian(mat_sub(a, b))


def eval_R(mats: list[CMatrix]) -> float:
    m = len(mats)
    return sum(eval_R2(mats[j], mats[k]) for j in range(m) for k in range(j + 1, m))


def eval_Q2(a: CMatrix, b: CMatrix, eig_tol: float = 1e-13) -> float:
    la, va = hermitian_eigh(a)
    lb, vb = hermitian_eigh(b)
    sa = max(max(la), 0.0) if la else 0.0
    sb = max(max(lb), 0.0) if lb else 0.0
    ta, tb = eig_tol * max(1.0, sa), eig_tol * max(1.0, sb)
    u_ov = mat_mul(mat_dagger(va), vb)
    total = 0.0
    for alpha, lval in enumerate(la):
        if lval <= ta:
            continue
        for beta, mval in enumerate(lb):
            if mval <= tb:
                continue
            ov_sq = abs(u_ov[alpha][beta]) ** 2
            total += (lval * mval / (lval + mval)) * ov_sq
    return 2.0 * total


def eval_Q(mats: list[CMatrix]) -> float:
    m = len(mats)
    return sum(eval_Q2(mats[j], mats[k]) for j in range(m) for k in range(j + 1, m))


def rand_psd(rng: random.Random, d: int, rank: int | None = None, scale: float = 1.0) -> CMatrix:
    r = d if rank is None else rank
    if r == 0:
        return zeros(d, d)
    x = [[complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(r)] for _ in range(d)]
    h = mat_mul(x, mat_dagger(x))
    tr = mat_trace(h).real
    return mat_scale(h, scale / tr) if tr > 0 else h


def rand_unitary(rng: random.Random, d: int) -> CMatrix:
    h = [[complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(d)] for _ in range(d)]
    _, u = hermitian_eigh(hermitize(h))
    return u


# ---------------------------------------------------------------------------
# Five Verification Suites
# ---------------------------------------------------------------------------

def run_suite_s1_exact_rational() -> dict[str, Any]:
    cases = 0
    failures = 0

    # 1. Exact Q[i] pairwise-orthogonal rank-1 projectors in d = 3 (equality L = Q = R = 0)
    vecs = [
        [QComplex(1, 0), QComplex(0, 0), QComplex(0, 0)],
        [QComplex(0, 0), QComplex(Fraction(3, 5), 0), QComplex(0, Fraction(4, 5))],
        [QComplex(0, 0), QComplex(Fraction(4, 5), 0), QComplex(0, Fraction(-3, 5))],
    ]
    projs: list[QMatrix] = []
    for v in vecs:
        p = [[v[i] * v[j].conj() for j in range(3)] for i in range(3)]
        projs.append(p)
    for j in range(3):
        assert q_mul(projs[j], projs[j]) == projs[j]
        for k in range(j + 1, 3):
            if q_mul(projs[j], projs[k]) != q_zeros(3, 3):
                failures += 1
    sq_sum = q_add(q_add(q_mul(projs[0], projs[0]), q_mul(projs[1], projs[1])), q_mul(projs[2], projs[2]))
    if q_trace_re(sq_sum) != Fraction(3):
        failures += 1
    cases += 1

    # 2. Exact separation from PGM error bound on m identical rank-1 states (m = 3..20):
    # L(A) = m - sqrt(m), Err_m^{pg}(A) = m - 1, R(A) = m(m - 1).
    # Verify rigorously in Q that L(A) / Err_m^{pg}(A) > 1/2 for all m >= 5 (so Err^{pg} <= 2 R
    # gives at best L <= 2 R, never c = 1), while L(A) <= R(A) holds strictly.
    max_pgm_ratio_lo = Fraction(0)
    for m in range(3, 21):
        _, sq_hi = frac_sqrt_bounds(Fraction(m))
        sq_lo, _ = frac_sqrt_bounds(Fraction(m))
        L_lo = Fraction(m) - sq_hi
        L_hi = Fraction(m) - sq_lo
        err_pg = Fraction(m - 1)
        R_exact = Fraction(m * (m - 1))
        if not (L_hi <= R_exact):
            failures += 1
        ratio_lo = L_lo / err_pg
        if m >= 5 and not (ratio_lo > Fraction(1, 2)):
            failures += 1
        if ratio_lo > max_pgm_ratio_lo:
            max_pgm_ratio_lo = ratio_lo
        cases += 1

    # 3. Exact rational certification of regular d-simplex ratio bounds for d = 2..16:
    # L = (d + 1) - sqrt(d(d + 1)), Q = (d + 1)/(2d), R = (d + 1)(d - sqrt(d^2 - 1)).
    # Verify rigorous rational enclosure L_hi < Q_exact < R_lo and L_lo / R_hi -> 1.
    max_simplex_ratio_lo = Fraction(0)
    for d in range(2, 17):
        s1_lo, s1_hi = frac_sqrt_bounds(Fraction(d * (d + 1)))
        s2_lo, s2_hi = frac_sqrt_bounds(Fraction(d * d - 1))
        L_lo = Fraction(d + 1) - s1_hi
        L_hi = Fraction(d + 1) - s1_lo
        Q_ex = Fraction(d + 1, 2 * d)
        R_lo = Fraction(d + 1) * (Fraction(d) - s2_hi)
        R_hi = Fraction(d + 1) * (Fraction(d) - s2_lo)
        if not (Fraction(0) < L_lo <= L_hi < Q_ex < R_lo <= R_hi):
            failures += 1
        rat_lo = L_lo / R_hi
        if rat_lo > max_simplex_ratio_lo:
            max_simplex_ratio_lo = rat_lo
        cases += 1

    return {
        "suite": "S1_exact_rational",
        "cases": cases,
        "failures": failures,
        "max_L_over_PGM_lo_m20": float(max_pgm_ratio_lo),
        "max_simplex_L_over_R_lo_d16": float(max_simplex_ratio_lo),
    }


def run_suite_s2_helstrom_and_harmonic(rng: random.Random) -> dict[str, Any]:
    cases = 0
    failures = 0
    max_helstrom_err = 0.0
    max_sos_err = 0.0

    configs = [(2, None), (2, 1), (3, None), (3, 1), (3, 2), (4, None), (4, 2)]
    for d, rnk in configs:
        for _ in range(30):
            a = rand_psd(rng, d, rank=rnk, scale=rng.uniform(0.2, 5.0))
            b = rand_psd(rng, d, rank=rnk, scale=rng.uniform(0.2, 5.0))
            diff = mat_sub(a, b)
            evals_x, ux = hermitian_eigh(diff)
            # Construct P_minus = sum_{gamma_r < 0} |w_r><w_r|
            p_minus = zeros(d, d)
            for r_idx, gval in enumerate(evals_x):
                if gval < -1e-13:
                    for i in range(d):
                        for j in range(d):
                            p_minus[i][j] += ux[i][r_idx] * ux[j][r_idx].conjugate()
            i_minus_p = mat_sub(eye(d), p_minus)
            lhs_r2 = eval_R2(a, b)
            rhs_r2 = 2.0 * (mat_trace(mat_mul(p_minus, a)).real + mat_trace(mat_mul(i_minus_p, b)).real)
            herr = abs(lhs_r2 - rhs_r2) / max(1.0, mat_trace(a).real + mat_trace(b).real)
            max_helstrom_err = max(max_helstrom_err, herr)

            # Verify Lemma L2 exact SOS identity
            la, ua = hermitian_eigh(a)
            lb, ub = hermitian_eigh(b)
            m_mat = mat_mul(mat_mul(mat_dagger(ua), p_minus), ub)
            n_mat = mat_mul(mat_mul(mat_dagger(ua), i_minus_p), ub)
            ta = 1e-13 * max(1.0, max(la))
            tb = 1e-13 * max(1.0, max(lb))
            q2_val = 0.0
            rem_sos = 0.0
            for al, lval in enumerate(la):
                lv = max(lval, 0.0) if lval > ta else 0.0
                for be, mval in enumerate(lb):
                    mv = max(mval, 0.0) if mval > tb else 0.0
                    mab, nab = m_mat[al][be], n_mat[al][be]
                    if lv > 0.0 and mv > 0.0:
                        q2_val += 2.0 * (lv * mv / (lv + mv)) * (abs(mab + nab) ** 2)
                        rem_sos += 2.0 * (abs(lv * mab - mv * nab) ** 2) / (lv + mv)
                    elif lv > 0.0:
                        rem_sos += 2.0 * lv * (abs(mab) ** 2)
                    elif mv > 0.0:
                        rem_sos += 2.0 * mv * (abs(nab) ** 2)
            serr = abs((rhs_r2 - q2_val) - rem_sos) / max(1.0, rhs_r2)
            max_sos_err = max(max_sos_err, serr)
            if herr > 1e-11 or serr > 1e-11 or lhs_r2 + 1e-11 < q2_val:
                failures += 1
            cases += 1

    return {
        "suite": "S2_L1_L2_helstrom_harmonic",
        "cases": cases,
        "failures": failures,
        "max_helstrom_rel_err": max_helstrom_err,
        "max_L2_sos_rel_err": max_sos_err,
    }


def run_suite_s3_gram_reduction(rng: random.Random) -> dict[str, Any]:
    cases = 0
    failures = 0
    max_gram_err = 0.0
    max_basis_inv_err = 0.0

    for d in (2, 3, 4):
        for m in (3, 4, 5):
            for trial in range(10):
                mats = [
                    rand_psd(rng, d, rank=(0 if (trial == 0 and j == 0) else rng.randint(1, d)))
                    for j in range(m)
                ]
                pos_cols: list[tuple[int, float, list[complex]]] = []
                for j, a in enumerate(mats):
                    vals, u = hermitian_eigh(a)
                    tol = 1e-13 * max(1.0, max(vals))
                    for al, lv in enumerate(vals):
                        if lv > tol:
                            pos_cols.append((j, lv, [u[row][al] for row in range(d)]))
                n_pos = len(pos_cols)
                if n_pos == 0:
                    cases += 1
                    continue
                w = [[pos_cols[p][1] * pos_cols[p][2][i] for p in range(n_pos)] for i in range(d)]
                g = mat_mul(mat_dagger(w), w)
                l_orig = eval_L(mats)
                l_gram = sum(pos_cols[p][1] for p in range(n_pos)) - trace_sqrt(g)
                q_orig = eval_Q(mats)
                q_gram = 0.0
                for p in range(n_pos):
                    ap = pos_cols[p][1]
                    for q in range(n_pos):
                        aq = pos_cols[q][1]
                        epq = g[p][q] - (ap * ap if p == q else 0.0)
                        q_gram += (abs(epq) ** 2) / (ap * aq * (ap + aq))
                err = max(abs(l_orig - l_gram), abs(q_orig - q_gram)) / max(1.0, sum(pos_cols[p][1] for p in range(n_pos)))
                max_gram_err = max(max_gram_err, err)
                if err > 1e-10:
                    failures += 1
                cases += 1

    # Degenerate eigenspace basis-invariance check
    for d in (3, 4):
        for _ in range(10):
            u1 = rand_unitary(rng, d)
            # Degenerate eigenvalues [2.0, 2.0, 0.5, ...]
            ev = [2.0, 2.0] + [0.5] * (d - 2)
            a = zeros(d, d)
            for al in range(d):
                for i in range(d):
                    for j in range(d):
                        a[i][j] += ev[al] * u1[i][al] * u1[j][al].conjugate()
            b = rand_psd(rng, d)
            # Rotate the 2D eigenspace of eigenvalue 2.0 by a random 2x2 unitary
            rot2 = rand_unitary(rng, 2)
            u1_rot = [row[:] for row in u1]
            for i in range(d):
                u1_rot[i][0] = u1[i][0] * rot2[0][0] + u1[i][1] * rot2[1][0]
                u1_rot[i][1] = u1[i][0] * rot2[0][1] + u1[i][1] * rot2[1][1]
            u_ov1 = mat_mul(mat_dagger(u1), hermitian_eigh(b)[1])
            u_ov2 = mat_mul(mat_dagger(u1_rot), hermitian_eigh(b)[1])
            lb = hermitian_eigh(b)[0]
            q_a = sum(2.0 * (ev[al] * lb[be] / (ev[al] + lb[be])) * (abs(u_ov1[al][be]) ** 2) for al in range(d) for be in range(d) if lb[be] > 1e-13)
            q_b = sum(2.0 * (ev[al] * lb[be] / (ev[al] + lb[be])) * (abs(u_ov2[al][be]) ** 2) for al in range(d) for be in range(d) if lb[be] > 1e-13)
            berr = abs(q_a - q_b)
            max_basis_inv_err = max(max_basis_inv_err, berr)
            if berr > 1e-12:
                failures += 1
            cases += 1

    return {
        "suite": "S3_L3_gram_reduction",
        "cases": cases,
        "failures": failures,
        "max_gram_rel_err": max_gram_err,
        "max_basis_invariance_err": max_basis_inv_err,
    }


def run_suite_s4_lyapunov_sos(rng: random.Random) -> dict[str, Any]:
    cases = 0
    failures = 0
    max_sos_rel_err = 0.0

    for n in (2, 3, 4, 5, 6):
        for trial in range(40):
            # Construct correlation matrix C >= 0 with C_pp = 1, then G = D1 C D1
            d_amb = rng.randint(1, n + 2)
            raw_vecs = [[complex(rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)) for _ in range(d_amb)] for _ in range(n)]
            unit_vecs = []
            for v in raw_vecs:
                nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
                unit_vecs.append([x / nrm for x in v])
            a_diag = [
                10.0 ** rng.uniform(-2.0, 2.0) if trial % 4 == 0 else rng.uniform(0.2, 4.0)
                for _ in range(n)
            ]
            g = [[a_diag[p] * a_diag[q] * sum(unit_vecs[p][k].conjugate() * unit_vecs[q][k] for k in range(d_amb)) for q in range(n)] for p in range(n)]
            s = psd_sqrt(g)
            d1 = zeros(n, n)
            disq = zeros(n, n)
            dsq = zeros(n, n)
            for p in range(n):
                d1[p][p] = a_diag[p]
                dsq[p][p] = math.sqrt(a_diag[p])
                disq[p][p] = 1.0 / math.sqrt(a_diag[p])
            delta = mat_sub(s, d1)
            ms = mat_add(mat_mul(s, delta), mat_mul(delta, s))

            lhs = 0.0
            rem2 = 0.0
            for p in range(n):
                ap = a_diag[p]
                for q in range(n):
                    aq = a_diag[q]
                    epq = g[p][q] - (ap * ap if p == q else 0.0)
                    denom = ap * aq * (ap + aq)
                    lhs += (abs(epq) ** 2) / denom
                    rem2 += 0.25 * (abs(ms[p][q]) ** 2) / denom

            deficit = sum(a_diag) - mat_trace(s).real
            a_mat = hermitize(mat_mul(mat_mul(disq, s), disq))
            k_mat = mat_mul(mat_sub(a_mat, eye(n)), dsq)
            rem1 = mat_trace(mat_mul(mat_mul(mat_dagger(k_mat), a_mat), k_mat)).real

            rhs = deficit + rem1 + rem2
            scale = max(1.0, sum(a_diag), lhs)
            rel_err = abs(lhs - rhs) / scale
            max_sos_rel_err = max(max_sos_rel_err, rel_err)
            if rel_err > 1e-9 or rem1 < -1e-10 or lhs + 1e-9 * scale < deficit:
                failures += 1
            cases += 1

    return {
        "suite": "S4_L4_weighted_lyapunov_sos",
        "cases": cases,
        "failures": failures,
        "max_sos_rel_err": max_sos_rel_err,
    }


def run_suite_s5_closure_and_simplex(rng: random.Random) -> dict[str, Any]:
    cases = 0
    failures = 0

    # Canonical quantum ensembles
    # 1. Qubit trine (d = 2, m = 3)
    trine = []
    for j in range(3):
        theta = j * math.pi / 3.0
        u = [math.cos(theta), math.sin(theta)]
        trine.append([[u[0] * u[0], u[0] * u[1]], [u[1] * u[0], u[1] * u[1]]])
    ratio_trine = eval_L(trine) / eval_R(trine)
    if not (0.6848 < ratio_trine < 0.6849):
        failures += 1
    cases += 1

    # 2. Qubit tetrahedral SIC-POVM states (d = 2, m = 4)
    bloch_vecs = [
        (0.0, 0.0, 1.0),
        (2.0 * math.sqrt(2.0) / 3.0, 0.0, -1.0 / 3.0),
        (-math.sqrt(2.0) / 3.0, math.sqrt(2.0 / 3.0), -1.0 / 3.0),
        (-math.sqrt(2.0) / 3.0, -math.sqrt(2.0 / 3.0), -1.0 / 3.0),
    ]
    sic2 = []
    for bx, by, bz in bloch_vecs:
        sic2.append([
            [0.5 * (1.0 + bz), 0.5 * complex(bx, -by)],
            [0.5 * complex(bx, by), 0.5 * (1.0 - bz)],
        ])
    ratio_sic2 = eval_L(sic2) / eval_R(sic2)
    if not (0.5320 < ratio_sic2 < 0.5321):
        failures += 1
    cases += 1

    # 3. Random complex PSD stress tests across (m, d)
    max_rand_ratio = 0.0
    for d in (2, 3, 4, 5):
        for m in (3, 4, 5, 6):
            for _ in range(10):
                mats = [rand_psd(rng, d, rank=rng.randint(1, d), scale=rng.uniform(0.1, 3.0)) for _ in range(m)]
                lv, qv, rv = eval_L(mats), eval_Q(mats), eval_R(mats)
                if lv > qv + 1e-10 or qv > rv + 1e-10:
                    failures += 1
                if rv > 1e-12:
                    max_rand_ratio = max(max_rand_ratio, lv / rv)
                cases += 1

    # 4. Explicit regular d-simplex matrix realization for d = 2..12 + closed-form asymptotic check up to d = 1024
    max_formula_err = 0.0
    simplex_ratios: dict[str, float] = {}
    for d in (2, 3, 4, 6, 8, 12):
        m = d + 1
        # Construct unit simplex vertices in R^d via centered orthonormal rows
        # Gram matrix G_{jk} = (d+1)/d delta_{jk} - 1/d
        g_simp = [[(1.0 if j == k else -1.0 / d) for k in range(m)] for j in range(m)]
        evals_g, ug = hermitian_eigh(g_simp)
        # Keep the d positive eigenvalues (all equal to (d+1)/d)
        vecs_d = [[math.sqrt(max(evals_g[r], 0.0)) * ug[j][r] for r in range(d)] for j in range(m)]
        mats_simp = [
            [[vecs_d[j][a] * vecs_d[j][b].conjugate() for b in range(d)] for a in range(d)]
            for j in range(m)
        ]
        lv, qv, rv = eval_L(mats_simp), eval_Q(mats_simp), eval_R(mats_simp)
        l_closed = (d + 1) - math.sqrt(d * (d + 1))
        q_closed = (d + 1) / (2.0 * d)
        r_closed = (d + 1) * (d - math.sqrt(d * d - 1.0))
        ferr = max(abs(lv - l_closed), abs(qv - q_closed), abs(rv - r_closed))
        max_formula_err = max(max_formula_err, ferr)
        if ferr > 1e-11 or not (lv < qv < rv):
            failures += 1
        simplex_ratios[f"d={d}"] = round(lv / rv, 6)
        cases += 1

    for d in (16, 32, 64, 128, 1024):
        ratio_exact = (d + math.sqrt(d * d - 1.0)) / ((d + 1.0) + math.sqrt(d * (d + 1.0)))
        asymp = 1.0 - 0.75 / d
        if abs(ratio_exact - asymp) > 1.0 / (d * d):
            failures += 1
        simplex_ratios[f"d={d}"] = round(ratio_exact, 6)
        cases += 1

    return {
        "suite": "S5_closure_and_simplex_sharpness",
        "cases": cases,
        "failures": failures,
        "ratio_qubit_trine": round(ratio_trine, 6),
        "ratio_qubit_sic4": round(ratio_sic2, 6),
        "max_random_ratio": round(max_rand_ratio, 6),
        "max_simplex_realization_err": max_formula_err,
        "simplex_L_over_R": simplex_ratios,
    }


def main() -> int:
    rng = random.Random(20261128)
    suites = [
        run_suite_s1_exact_rational(),
        run_suite_s2_helstrom_and_harmonic(rng),
        run_suite_s3_gram_reduction(rng),
        run_suite_s4_lyapunov_sos(rng),
        run_suite_s5_closure_and_simplex(rng),
    ]
    total_cases = sum(s["cases"] for s in suites)
    total_failures = sum(s["failures"] for s in suites)
    report = {
        "passed": total_failures == 0,
        "total_cases": total_cases,
        "total_failures": total_failures,
        "suites": suites,
    }
    sys.stdout.write(json.dumps(report, indent=2) + "\n")
    return 0 if total_failures == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
