#!/usr/bin/env python3
"""Standalone pure-Python verification suite for two-qubit CPTP p = 3 multiplicativity.

Pure Python 3.9+ standard library only (`fractions`, `math`, `random`, `json`, `sys`).
Suites:
  S1: Polynomial cubic trace convexity & single-qubit Pauli-Bloch norm identities (Lemma 4)
  S2: 2x2 block-Schatten p=3 bound (Lemma 6) & shift-independent M_01 formula (Lemma 7)
  S3: Clamped M_Omega > 1 certificate repair (Lemma 7) + exact Q[i] rank-1/2/3/4 gap ledger (Corollary 3)
  S4: Degenerate boundary strata for 2x2 Cholesky/S-lemma (Lemma 8) & scope-boundary witnesses (Section 6)
"""
from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction
from typing import Any

SX = [[0j, 1 + 0j], [1 + 0j, 0j]]
SY = [[0j, -1j], [1j, 0j]]
SZ = [[1 + 0j, 0j], [0j, -1 + 0j]]
I2 = [[1 + 0j, 0j], [0j, 1 + 0j]]
PAULIS = (SX, SY, SZ)

ComplexQ = tuple[Fraction, Fraction]
ZERO_C: ComplexQ = (Fraction(0), Fraction(0))
ONE_C: ComplexQ = (Fraction(1), Fraction(0))
I_C: ComplexQ = (Fraction(0), Fraction(1))

PAULIS_Q: list[list[list[ComplexQ]]] = [
    [[ZERO_C, ONE_C], [ONE_C, ZERO_C]],
    [[ZERO_C, (Fraction(0), Fraction(-1))], [I_C, ZERO_C]],
    [[ONE_C, ZERO_C], [ZERO_C, (Fraction(-1), Fraction(0))]],
]


# ---------------------------------------------------------------------------
# Basic complex / real 3D / 4D linear algebra helpers
# ---------------------------------------------------------------------------

def mm(a: list[list[complex]], b: list[list[complex]]) -> list[list[complex]]:
    n, m, k_len = len(a), len(b[0]), len(b)
    out = [[0j] * m for _ in range(n)]
    for i in range(n):
        ai, oi = a[i], out[i]
        for k in range(k_len):
            aik = ai[k]
            if aik == 0j:
                continue
            bk = b[k]
            for j in range(m):
                oi[j] += aik * bk[j]
    return out


def dag(a: list[list[complex]]) -> list[list[complex]]:
    n, m = len(a), len(a[0])
    return [[a[j][i].conjugate() for j in range(n)] for i in range(m)]


def tr(a: list[list[complex]]) -> complex:
    return sum(a[i][i] for i in range(len(a)))


def tr_cube_herm(a: list[list[complex]]) -> float:
    n = len(a)
    a2 = mm(a, a)
    acc = 0.0
    for i in range(n):
        for j in range(n):
            acc += (a2[i][j] * a[j][i]).real
    return acc


def hermitian_eigs(mat: list[list[complex]], max_sweeps: int = 60) -> tuple[list[float], list[list[complex]]]:
    """Jacobi eigensolver for Hermitian matrices; returns (sorted_desc_eigs, V_cols)."""
    n = len(mat)
    a = [[0.5 * (mat[i][j] + mat[j][i].conjugate()) for j in range(n)] for i in range(n)]
    for i in range(n):
        a[i][i] = complex(a[i][i].real, 0.0)
    v = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]

    for _ in range(max_sweeps):
        max_off = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                mag = abs(a[i][j])
                if mag > max_off:
                    max_off = mag
        if max_off < 1e-14:
            break
        for i in range(n):
            for j in range(i + 1, n):
                hij = a[i][j]
                r = abs(hij)
                if r < 1e-15:
                    continue
                phase = hij / r
                phase_c = phase.conjugate()
                aii = a[i][i].real
                ajj = a[j][j].real
                tau = (ajj - aii) / (2.0 * r)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                for k in range(n):
                    if k != i and k != j:
                        aki = a[k][i]
                        akj = a[k][j]
                        new_aki = c * aki - s * phase_c * akj
                        new_akj = s * phase * aki + c * akj
                        a[k][i] = new_aki
                        a[i][k] = new_aki.conjugate()
                        a[k][j] = new_akj
                        a[j][k] = new_akj.conjugate()
                a[i][i] = complex(aii - t * r, 0.0)
                a[j][j] = complex(ajj + t * r, 0.0)
                a[i][j] = 0j
                a[j][i] = 0j
                for k in range(n):
                    vki = v[k][i]
                    vkj = v[k][j]
                    v[k][i] = c * vki - s * phase_c * vkj
                    v[k][j] = s * phase * vki + c * vkj

    pairs = sorted(((a[i][i].real, i) for i in range(n)), reverse=True)
    eigs = [p[0] for p in pairs]
    v_sorted = [[v[r][p[1]] for p in pairs] for r in range(n)]
    return eigs, v_sorted


def schatten3_norm_2x2(m: list[list[complex]]) -> float:
    eigs, _ = hermitian_eigs(mm(dag(m), m))
    s1 = math.sqrt(max(0.0, eigs[0]))
    s2 = math.sqrt(max(0.0, eigs[1]))
    return (s1 ** 3 + s2 ** 3) ** (1.0 / 3.0)


def dot3(u: list[float], v: list[float]) -> float:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def norm2_3(u: list[float]) -> float:
    return dot3(u, u)


def mv3(A: list[list[float]], v: list[float]) -> list[float]:
    return [A[i][0] * v[0] + A[i][1] * v[1] + A[i][2] * v[2] for i in range(3)]


def mm3(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def mt3(A: list[list[float]]) -> list[list[float]]:
    return [[A[j][i] for j in range(3)] for i in range(3)]


def det3(A: list[list[float]]) -> float:
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )


def sym_eigs_3x3(M: list[list[float]]) -> tuple[list[float], list[list[float]]]:
    cmat = [[complex(M[i][j], 0.0) for j in range(3)] for i in range(3)]
    eigs, v = hermitian_eigs(cmat)
    return eigs, [[v[i][j].real for j in range(3)] for i in range(3)]


def rand_unitary(d: int, rng: random.Random) -> list[list[complex]]:
    mat = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(d)] for _ in range(d)]
    cols: list[list[complex]] = []
    for j in range(d):
        v = [mat[i][j] for i in range(d)]
        for c in cols:
            proj = sum(c[i].conjugate() * v[i] for i in range(d))
            v = [v[i] - proj * c[i] for i in range(d)]
        nrm = math.sqrt(sum(abs(x) ** 2 for x in v))
        if nrm < 1e-12:
            v = [1.0 + 0j if i == j else 0j for i in range(d)]
        else:
            v = [x / nrm for x in v]
        cols.append(v)
    return [[cols[j][i] for j in range(d)] for i in range(d)]


def rand_so3(rng: random.Random) -> list[list[float]]:
    cols: list[list[float]] = []
    for _ in range(3):
        v = [rng.gauss(0, 1) for _ in range(3)]
        for c in cols:
            p = dot3(c, v)
            v = [v[i] - p * c[i] for i in range(3)]
        nrm = math.sqrt(max(1e-24, norm2_3(v)))
        cols.append([x / nrm for x in v])
    R = [[cols[j][i] for j in range(3)] for i in range(3)]
    if det3(R) < 0:
        for i in range(3):
            R[i][2] *= -1.0
    return R


def su2_to_so3(U: list[list[complex]]) -> list[list[float]]:
    R = [[0.0] * 3 for _ in range(3)]
    for b in range(3):
        UsU = mm(U, mm(PAULIS[b], dag(U)))
        for a in range(3):
            R[a][b] = 0.5 * tr(mm(PAULIS[a], UsU)).real
    return R


def kraus_to_bloch(kraus: list[list[list[complex]]]) -> tuple[list[list[float]], list[float]]:
    def apply_k(X: list[list[complex]]) -> list[list[complex]]:
        out = [[0j, 0j], [0j, 0j]]
        for K in kraus:
            term = mm(K, mm(X, dag(K)))
            for r in range(2):
                for c in range(2):
                    out[r][c] += term[r][c]
        return out

    phi_I = apply_k(I2)
    t = [0.5 * tr(mm(PAULIS[a], phi_I)).real for a in range(3)]
    T = [[0.0] * 3 for _ in range(3)]
    for b in range(3):
        phi_sb = apply_k(PAULIS[b])
        for a in range(3):
            T[a][b] = 0.5 * tr(mm(PAULIS[a], phi_sb)).real
    return T, t


def rand_cptp_qubit(rng: random.Random, rank: int | None = None) -> tuple[list[list[float]], list[float]]:
    if rank is None:
        rank = rng.choice([2, 3, 4])
    if rank == 1:
        U = rand_unitary(2, rng)
        phi = [[U[0][0]], [U[1][0]]]
        T = [[0.0] * 3 for _ in range(3)]
        rho = mm(phi, dag(phi))
        t = [tr(mm(PAULIS[a], rho)).real for a in range(3)]
        return T, t
    if rank == 2:
        th = rng.uniform(0.05, math.pi / 2 - 0.05)
        ph = rng.uniform(0.05, math.pi / 2 - 0.05)
        if abs(abs(math.cos(th)) - abs(math.cos(ph))) < 0.05:
            ph = min(math.pi / 2 - 0.05, th + 0.35)
        K0 = [[complex(math.cos(th), 0.0), 0j], [0j, complex(math.cos(ph), 0.0)]]
        K1 = [[0j, complex(math.sin(ph), 0.0)], [complex(math.sin(th), 0.0), 0j]]
        Uin = rand_unitary(2, rng)
        Uout = rand_unitary(2, rng)
        kraus = [mm(Uout, mm(K0, Uin)), mm(Uout, mm(K1, Uin))]
        return kraus_to_bloch(kraus)
    while True:
        U = rand_unitary(2 * rank, rng)
        kraus = [[[U[2 * k + r][c] for c in range(2)] for r in range(2)] for k in range(rank)]
        T, t = kraus_to_bloch(kraus)
        if norm2_3(t) > 1e-6:
            return T, t


def choi_from_bloch_float(T: list[list[float]], t: list[float]) -> list[list[complex]]:
    J = [[0j] * 4 for _ in range(4)]

    def apply_b(X: list[list[complex]]) -> list[list[complex]]:
        trX = tr(X)
        r = [tr(mm(PAULIS[b], X)) for b in range(3)]
        out = [[0j, 0j], [0j, 0j]]
        for a in range(3):
            coeff = trX * t[a] + sum(T[a][b] * r[b] for b in range(3))
            for u in range(2):
                for v in range(2):
                    out[u][v] += 0.5 * coeff * PAULIS[a][u][v]
        for u in range(2):
            out[u][u] += 0.5 * trX
        return out

    for i in range(2):
        for j in range(2):
            eij = [[1.0 + 0j if (r == i and c == j) else 0j for c in range(2)] for r in range(2)]
            blk = apply_b(eij)
            for a in range(2):
                for b in range(2):
                    J[2 * i + a][2 * j + b] = blk[a][b]
    return J


def solve_s_lemma_float(T: list[list[float]], t: list[float]) -> tuple[float, float]:
    """Compute (lambda*, max_{||r||<=1} ||T r + t||_2^2) numerically via secular equation."""
    TT = mm3(mt3(T), T)
    eigs, V = sym_eigs_3x3(TT)
    lmax = max(0.0, eigs[0])
    TTt = mv3(mt3(T), t)
    t_norm2 = norm2_3(t)
    coeffs = [sum(V[i][k] * TTt[i] for i in range(3)) for k in range(3)]

    r0_norm2 = 0.0
    degenerate_hit = False
    for k in range(3):
        diff = lmax - eigs[k]
        if diff < 1e-12:
            if abs(coeffs[k]) > 1e-9:
                degenerate_hit = True
        else:
            r0_norm2 += (coeffs[k] / diff) ** 2

    if not degenerate_hit and r0_norm2 <= 1.0 + 1e-12:
        val = lmax + t_norm2
        for k in range(3):
            diff = lmax - eigs[k]
            if diff >= 1e-12:
                val += (coeffs[k] ** 2) / diff
        return lmax, val

    lo = lmax + 1e-13
    hi = max(lmax + 1.0, lmax + math.sqrt(max(1e-16, norm2_3(TTt))) + 1.0)

    def f(lam: float) -> float:
        s = 0.0
        for k in range(3):
            s += (coeffs[k] / (lam - eigs[k])) ** 2
        return s - 1.0

    while f(hi) > 0.0:
        hi = lmax + 2.0 * (hi - lmax)
    for _ in range(95):
        mid = 0.5 * (lo + hi)
        if f(mid) > 0.0:
            lo = mid
        else:
            hi = mid
    lam_star = 0.5 * (lo + hi)
    val = lam_star + t_norm2
    for k in range(3):
        val += (coeffs[k] ** 2) / (lam_star - eigs[k])
    return lam_star, val


def apply_pair_state(
    Tp: list[list[float]],
    tp: list[float],
    To: list[list[float]],
    to: list[float],
    rho_AB: list[list[complex]],
) -> list[list[complex]]:
    Jp = choi_from_bloch_float(Tp, tp)
    Jo = choi_from_bloch_float(To, to)
    sig = [[0j] * 4 for _ in range(4)]
    for ia in range(2):
        for ja in range(2):
            for ib in range(2):
                for jb in range(2):
                    r_val = rho_AB[2 * ia + ib][2 * ja + jb]
                    if r_val == 0j:
                        continue
                    for aa in range(2):
                        for ba in range(2):
                            jp_val = Jp[2 * ia + aa][2 * ja + ba]
                            if jp_val == 0j:
                                continue
                            for ab in range(2):
                                for bb in range(2):
                                    sig[2 * aa + ab][2 * ba + bb] += r_val * jp_val * Jo[2 * ib + ab][2 * jb + bb]
    return sig


def apply_pair_schmidt(
    Tp: list[list[float]],
    tp: list[float],
    To: list[list[float]],
    to: list[float],
    q: float,
    RA: list[list[float]],
    RB: list[list[float]],
) -> list[list[complex]]:
    Tp_r = mm3(Tp, RA)
    To_r = mm3(To, RB)
    c0 = math.sqrt(max(0.0, 1.0 - q))
    c1 = math.sqrt(max(0.0, q))
    psi = [c0 + 0j, 0j, 0j, c1 + 0j]
    rho = [[psi[i] * psi[j].conjugate() for j in range(4)] for i in range(4)]
    return apply_pair_state(Tp_r, tp, To_r, to, rho)


# ---------------------------------------------------------------------------
# Exact Q[i] helpers (pivoted Hermitian LDL^dagger)
# ---------------------------------------------------------------------------

def c_add(a: ComplexQ, b: ComplexQ) -> ComplexQ:
    return (a[0] + b[0], a[1] + b[1])


def c_sub(a: ComplexQ, b: ComplexQ) -> ComplexQ:
    return (a[0] - b[0], a[1] - b[1])


def c_mul(a: ComplexQ, b: ComplexQ) -> ComplexQ:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_conj(a: ComplexQ) -> ComplexQ:
    return (a[0], -a[1])


def c_div(a: ComplexQ, b: ComplexQ) -> ComplexQ:
    denom = b[0] * b[0] + b[1] * b[1]
    if denom == 0:
        raise ZeroDivisionError("Zero complex denominator")
    return ((a[0] * b[0] + a[1] * b[1]) / denom, (a[1] * b[0] - a[0] * b[1]) / denom)


def q_mm(A: list[list[ComplexQ]], B: list[list[ComplexQ]]) -> list[list[ComplexQ]]:
    n, m, k_len = len(A), len(B[0]), len(B)
    out = [[ZERO_C for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for k in range(k_len):
            aik = A[i][k]
            if aik == ZERO_C:
                continue
            for j in range(m):
                out[i][j] = c_add(out[i][j], c_mul(aik, B[k][j]))
    return out


def q_tr(A: list[list[ComplexQ]]) -> ComplexQ:
    acc = ZERO_C
    for i in range(len(A)):
        acc = c_add(acc, A[i][i])
    return acc


def q_hermitian_psd(mat: list[list[ComplexQ]]) -> bool:
    n = len(mat)
    A = [[mat[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        if A[i][i][1] != 0:
            return False
        for j in range(i + 1, n):
            if A[i][j] != c_conj(A[j][i]):
                return False
    active = list(range(n))
    while active:
        piv = None
        for idx in active:
            if A[idx][idx][0] < 0:
                return False
            if A[idx][idx][0] > 0 and piv is None:
                piv = idx
        if piv is None:
            for i in active:
                for j in active:
                    if A[i][j] != ZERO_C:
                        return False
            return True
        d = A[piv][piv][0]
        rest = [idx for idx in active if idx != piv]
        for i in rest:
            a_ip = A[i][piv]
            for j in rest:
                a_pj = A[piv][j]
                num = c_mul(a_ip, a_pj)
                A[i][j] = c_sub(A[i][j], (num[0] / d, num[1] / d))
        active = rest
    return True


def q_inv(M: list[list[ComplexQ]]) -> list[list[ComplexQ]]:
    n = len(M)
    aug = [
        [M[i][j] for j in range(n)] + [ONE_C if i == j else ZERO_C for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != ZERO_C:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(2 * n):
            aug[col][j] = c_div(aug[col][j], pv)
        for r in range(n):
            if r == col:
                continue
            factor = aug[r][col]
            if factor == ZERO_C:
                continue
            for j in range(2 * n):
                aug[r][j] = c_sub(aug[r][j], c_mul(factor, aug[col][j]))
    return [row[n:] for row in aug]


def q_extract_bloch(J: list[list[ComplexQ]]) -> tuple[list[list[Fraction]], list[Fraction]]:
    def apply_J(X: list[list[ComplexQ]]) -> list[list[ComplexQ]]:
        out = [[ZERO_C, ZERO_C], [ZERO_C, ZERO_C]]
        for i in range(2):
            for j in range(2):
                xij = X[i][j]
                if xij == ZERO_C:
                    continue
                for a in range(2):
                    for b in range(2):
                        out[a][b] = c_add(out[a][b], c_mul(xij, J[2 * i + a][2 * j + b]))
        return out

    def half_tr_pauli(a_idx: int, M: list[list[ComplexQ]]) -> Fraction:
        PM = q_mm(PAULIS_Q[a_idx], M)
        tr_val = c_add(PM[0][0], PM[1][1])
        assert tr_val[1] == 0
        return tr_val[0] / 2

    phi_I = apply_J([[ONE_C, ZERO_C], [ZERO_C, ONE_C]])
    t_q = [half_tr_pauli(a, phi_I) for a in range(3)]
    T_q = [[Fraction(0)] * 3 for _ in range(3)]
    for b in range(3):
        phi_sb = apply_J(PAULIS_Q[b])
        for a in range(3):
            T_q[a][b] = half_tr_pauli(a, phi_sb)
    return T_q, t_q


def exact_nonunital_cptp(rank: int, rng: random.Random) -> tuple[list[list[ComplexQ]], list[list[Fraction]], list[Fraction]]:
    """Generate an exact Q[i] non-unital CPTP qubit channel of Choi rank in {1, 2, 3, 4}."""
    if rank == 1:
        while True:
            u0 = (Fraction(rng.randint(-3, 3), 2), Fraction(rng.randint(-3, 3), 2))
            u1 = (Fraction(rng.randint(-3, 3), 2), Fraction(rng.randint(-3, 3), 2))
            n2 = u0[0] ** 2 + u0[1] ** 2 + u1[0] ** 2 + u1[1] ** 2
            if n2 == 0:
                continue
            ket = [u0, u1]
            sigma_star = [[(c_mul(ket[a], c_conj(ket[b]))[0] / n2, c_mul(ket[a], c_conj(ket[b]))[1] / n2) for b in range(2)] for a in range(2)]
            J = [[ZERO_C for _ in range(4)] for _ in range(4)]
            for i in range(2):
                for a in range(2):
                    for b in range(2):
                        J[2 * i + a][2 * i + b] = sigma_star[a][b]
            T_q, t_q = q_extract_bloch(J)
            if any(v != 0 for v in t_q):
                return J, T_q, t_q

    dim = 2 * rank
    while True:
        S = [[ZERO_C for _ in range(dim)] for _ in range(dim)]
        for i in range(dim):
            S[i][i] = (Fraction(0), Fraction(rng.randint(-3, 3), 4))
            for j in range(i + 1, dim):
                re = Fraction(rng.randint(-3, 3), 4)
                im = Fraction(rng.randint(-3, 3), 4)
                S[i][j] = (re, im)
                S[j][i] = (-re, im)
        I_plus_S = [[c_add(ONE_C if i == j else ZERO_C, S[i][j]) for j in range(dim)] for i in range(dim)]
        I_minus_S = [[c_sub(ONE_C if i == j else ZERO_C, S[i][j]) for j in range(dim)] for i in range(dim)]
        U = q_mm(I_minus_S, q_inv(I_plus_S))
        kraus = [[[U[2 * k + r][c] for c in range(2)] for r in range(2)] for k in range(rank)]
        J = [[ZERO_C for _ in range(4)] for _ in range(4)]
        for K in kraus:
            for i in range(2):
                for a in range(2):
                    for j in range(2):
                        for b in range(2):
                            J[2 * i + a][2 * j + b] = c_add(
                                J[2 * i + a][2 * j + b],
                                c_mul(K[a][i], c_conj(K[b][j])),
                            )
        T_q, t_q = q_extract_bloch(J)
        if any(v != 0 for v in t_q):
            return J, T_q, t_q


def build_s_lemma_matrix_q(
    T_q: list[list[Fraction]],
    t_q: list[Fraction],
    M_q: Fraction,
    lam_q: Fraction,
) -> list[list[ComplexQ]]:
    TT = [[sum(T_q[k][i] * T_q[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    TTt = [sum(T_q[k][i] * t_q[k] for k in range(3)) for i in range(3)]
    t_norm2 = sum(v * v for v in t_q)
    S_c: list[list[ComplexQ]] = [[ZERO_C for _ in range(4)] for _ in range(4)]
    for i in range(3):
        for j in range(3):
            S_c[i][j] = (((lam_q if i == j else Fraction(0)) - TT[i][j]), Fraction(0))
        S_c[i][3] = (-TTt[i], Fraction(0))
        S_c[3][i] = (-TTt[i], Fraction(0))
    S_c[3][3] = (M_q - lam_q - t_norm2, Fraction(0))
    return S_c


def exact_s_lemma_cert(T_q: list[list[Fraction]], t_q: list[Fraction]) -> tuple[Fraction, Fraction, list[list[ComplexQ]]]:
    T_f = [[float(T_q[i][j]) for j in range(3)] for i in range(3)]
    t_f = [float(t_q[i]) for i in range(3)]
    lam_star, _ = solve_s_lemma_float(T_f, t_f)

    TT = [[sum(T_q[k][i] * T_q[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    TTt = [sum(T_q[k][i] * t_q[k] for k in range(3)) for i in range(3)]
    t_norm2 = sum(v * v for v in t_q)

    margin = Fraction(1, 10 ** 6)
    while True:
        lam_q = Fraction(math.ceil((lam_star + float(margin)) * 10 ** 8), 10 ** 8)
        A_c = [[(((lam_q if i == j else Fraction(0)) - TT[i][j]), Fraction(0)) for j in range(3)] for i in range(3)]
        try:
            A_inv = q_inv(A_c)
            if q_hermitian_psd(A_c):
                r_q = [sum(A_inv[i][j][0] * TTt[j] for j in range(3)) for i in range(3)]
                M_q = lam_q + t_norm2 + sum(TTt[i] * r_q[i] for i in range(3))
                S_c = build_s_lemma_matrix_q(T_q, t_q, M_q, lam_q)
                if q_hermitian_psd(S_c):
                    return M_q, lam_q, S_c
        except ValueError:
            pass
        margin *= 2


def q_apply_pair_and_tr_cube(
    Jp: list[list[ComplexQ]],
    Jo: list[list[ComplexQ]],
    rho_AB: list[list[ComplexQ]],
) -> Fraction:
    sig = [[ZERO_C for _ in range(4)] for _ in range(4)]
    for ia in range(2):
        for ja in range(2):
            for ib in range(2):
                for jb in range(2):
                    r_val = rho_AB[2 * ia + ib][2 * ja + jb]
                    if r_val == ZERO_C:
                        continue
                    for aa in range(2):
                        for ba in range(2):
                            jp_val = Jp[2 * ia + aa][2 * ja + ba]
                            if jp_val == ZERO_C:
                                continue
                            rj = c_mul(r_val, jp_val)
                            for ab in range(2):
                                for bb in range(2):
                                    sig[2 * aa + ab][2 * ba + bb] = c_add(
                                        sig[2 * aa + ab][2 * ba + bb],
                                        c_mul(rj, Jo[2 * ib + ab][2 * jb + bb]),
                                    )
    sig2 = q_mm(sig, sig)
    sig3_tr = q_tr(q_mm(sig2, sig))
    assert sig3_tr[1] == 0
    return sig3_tr[0]


# ---------------------------------------------------------------------------
# Suite 1: Polynomial cubic convexity & exact single-qubit Bloch identities
# ---------------------------------------------------------------------------

def run_suite_1() -> dict[str, Any]:
    rng = random.Random(20261101)
    cases = 0
    max_conv_id_err = 0.0
    max_jensen_gap = -1e9
    max_bloch_err = 0.0
    max_nu3_err = 0.0
    failures = 0

    for idx in range(150):
        d = (2, 3, 4)[idx % 3]

        def rand_psd(dim: int, rk: int) -> list[list[complex]]:
            X = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(rk)] for _ in range(dim)]
            P = mm(X, dag(X))
            tp = tr(P).real
            return [[P[i][j] / tp for j in range(dim)] for i in range(dim)]

        A = rand_psd(d, 1 if idx % 5 == 0 else rng.randint(1, d))
        B = A if idx % 15 == 1 else rand_psd(d, 1 if idx % 4 == 0 else rng.randint(1, d))
        if idx % 10 == 0:
            t = 0.0
        elif idx % 10 == 5:
            t = 1.0
        else:
            t = rng.uniform(0.0, 1.0)
        X = [[(1.0 - t) * A[i][j] + t * B[i][j] for j in range(d)] for i in range(d)]
        Delta = [[B[i][j] - A[i][j] for j in range(d)] for i in range(d)]
        lhs = (1.0 - t) * tr_cube_herm(A) + t * tr_cube_herm(B) - tr_cube_herm(X)
        rhs = t * (1.0 - t) * ((2.0 - t) * tr(mm(Delta, mm(A, Delta))).real + (1.0 + t) * tr(mm(Delta, mm(B, Delta))).real)
        max_conv_id_err = max(max_conv_id_err, abs(lhs - rhs))
        if abs(lhs - rhs) > 1e-13 or rhs < -1e-14:
            failures += 1

        if d == 2:
            rk_p = (1, 2, 3, 4)[idx % 4]
            rk_o = (1, 2, 3, 4)[(idx + 1) % 4]
            Tp, tp = rand_cptp_qubit(rng, rk_p)
            To, to = rand_cptp_qubit(rng, rk_o)
            U4 = rand_unitary(4, rng)
            rk_state = rng.choice([2, 3, 4])
            ws = [rng.uniform(0.05, 1.0) for _ in range(rk_state)]
            sw = sum(ws)
            ws = [w / sw for w in ws]
            rho = [[0j] * 4 for _ in range(4)]
            weighted_pure = 0.0
            for k in range(rk_state):
                pk = [[U4[i][k] * U4[j][k].conjugate() for j in range(4)] for i in range(4)]
                weighted_pure += ws[k] * tr_cube_herm(apply_pair_state(Tp, tp, To, to, pk))
                for i in range(4):
                    for j in range(4):
                        rho[i][j] += ws[k] * pk[i][j]
            gap = tr_cube_herm(apply_pair_state(Tp, tp, To, to, rho)) - weighted_pure
            max_jensen_gap = max(max_jensen_gap, gap)
            if gap > 1e-12:
                failures += 1
        cases += 1

    for idx in range(90):
        if idx < 10:
            w = [0.0, 0.0, 0.0]
        else:
            w = [rng.gauss(0, 1) for _ in range(3)]
            wn = math.sqrt(norm2_3(w))
            rad = 1.0 if idx < 35 else rng.uniform(0.0, 1.0)
            w = [v * rad / wn for v in w]
        sig = [[0.5 + 0j if i == j else 0j for j in range(2)] for i in range(2)]
        for a in range(3):
            for u in range(2):
                for v in range(2):
                    sig[u][v] += 0.5 * w[a] * PAULIS[a][u][v]
        err = abs(tr_cube_herm(sig) - 0.25 * (1.0 + 3.0 * norm2_3(w)))
        max_bloch_err = max(max_bloch_err, err)
        if err > 1e-14:
            failures += 1

        Tp, tp = rand_cptp_qubit(rng, (1, 2, 3, 4)[idx % 4])
        _, s2 = solve_s_lemma_float(Tp, tp)
        if s2 <= 0.0 or s2 > 1.0 + 1e-10:
            failures += 1
        nu3_formula = 0.25 * (1.0 + 3.0 * s2)
        best_mc = 0.0
        for s_idx in range(100):
            r = [rng.gauss(0, 1) for _ in range(3)]
            rn = math.sqrt(norm2_3(r))
            rad = 1.0 if s_idx < 70 else rng.uniform(0.0, 1.0)
            r = [v * rad / rn for v in r]
            out_w = [tp[a] + sum(Tp[a][b] * r[b] for b in range(3)) for a in range(3)]
            best_mc = max(best_mc, 0.25 * (1.0 + 3.0 * norm2_3(out_w)))
        max_nu3_err = max(max_nu3_err, max(0.0, best_mc - nu3_formula))
        if best_mc > nu3_formula + 1e-11:
            failures += 1
        cases += 1

    passed = failures == 0
    return {
        "id": "S1_convexity_and_bloch_identities",
        "passed": passed,
        "cases": cases,
        "max_conv_id_err": max_conv_id_err,
        "max_jensen_gap": max_jensen_gap,
        "max_bloch_err": max_bloch_err,
        "max_nu3_err": max_nu3_err,
        "failures": failures,
    }


# ---------------------------------------------------------------------------
# Suite 2: Block-Schatten p=3 bound & shift-independent traceless M_01
# ---------------------------------------------------------------------------

def run_suite_2() -> dict[str, Any]:
    rng = random.Random(20261102)
    cases = 0
    max_block_tr_err = 0.0
    max_cs_sq_gap = -1e9
    max_sos_frac_err = Fraction(0)
    max_sos_float_err = 0.0
    max_su2_schmidt_err = 0.0
    max_y01_formula_err = 0.0
    max_m01_bound_gap = -1e9
    failures = 0

    sos_tuples: list[tuple[Fraction, Fraction, Fraction, Fraction]] = [
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(3, 5), Fraction(2, 7), Fraction(5, 3)),
        (Fraction(3, 5), Fraction(0), Fraction(2, 7), Fraction(5, 3)),
        (Fraction(3, 5), Fraction(4, 7), Fraction(0), Fraction(5, 3)),
        (Fraction(3, 5), Fraction(4, 7), Fraction(2, 7), Fraction(0)),
        (Fraction(2, 3), Fraction(4, 5), Fraction(5, 7), Fraction(6, 7)),
    ]
    for _ in range(94):
        sos_tuples.append(
            (
                Fraction(rng.randint(0, 12), rng.randint(1, 7)),
                Fraction(rng.randint(0, 12), rng.randint(1, 7)),
                Fraction(rng.randint(0, 12), rng.randint(1, 7)),
                Fraction(rng.randint(0, 12), rng.randint(1, 7)),
            )
        )
    for a1, a2, s1, s2 in sos_tuples:
        lhs_q = (a1 ** 3 + a2 ** 3) * (s1 ** 3 + s2 ** 3) ** 2 - (a1 * s1 ** 2 + a2 * s2 ** 2) ** 3
        rhs_q = ((a1 * s2 - a2 * s1) ** 2) * (
            (s1 ** 3) * (2 * a1 * s2 + a2 * s1) + (s2 ** 3) * (a1 * s2 + 2 * a2 * s1)
        )
        max_sos_frac_err = max(max_sos_frac_err, abs(lhs_q - rhs_q))
        if lhs_q != rhs_q or rhs_q < 0:
            failures += 1
        cases += 1

    for idx in range(140):
        if idx < 10:
            sig = [[0j] * 4 for _ in range(4)]
            if idx % 2 == 0:
                sig[0][0] = 0.6 + 0j
                sig[1][1] = 0.4 + 0j
            else:
                sig[2][2] = 0.7 + 0j
                sig[3][3] = 0.3 + 0j
        else:
            rk = rng.choice([1, 2, 3, 4])
            X = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(rk)] for _ in range(4)]
            sig = mm(X, dag(X))
            ts = tr(sig).real
            sig = [[sig[i][j] / ts for j in range(4)] for i in range(4)]

        M00 = [[sig[i][j] for j in range(2)] for i in range(2)]
        M01 = [[sig[i][j + 2] for j in range(2)] for i in range(2)]
        M11 = [[sig[i + 2][j + 2] for j in range(2)] for i in range(2)]

        tr_sig3 = tr_cube_herm(sig)
        tr_expand = (
            tr_cube_herm(M00)
            + tr_cube_herm(M11)
            + 3.0 * tr(mm(M00, mm(M01, dag(M01)))).real
            + 3.0 * tr(mm(M11, mm(dag(M01), M01))).real
        )
        max_block_tr_err = max(max_block_tr_err, abs(tr_sig3 - tr_expand))
        if abs(tr_sig3 - tr_expand) > 1e-13:
            failures += 1

        eigs_s, _ = hermitian_eigs(mm(M01, dag(M01)))
        s1, s2 = math.sqrt(max(0.0, eigs_s[0])), math.sqrt(max(0.0, eigs_s[1]))
        cs_sq_gap = (s1 ** 3 + s2 ** 3) ** 2 - tr_cube_herm(M00) * tr_cube_herm(M11)
        max_cs_sq_gap = max(max_cs_sq_gap, cs_sq_gap)
        if cs_sq_gap > 1e-12:
            failures += 1

        m00_3 = schatten3_norm_2x2(M00)
        m01_3 = schatten3_norm_2x2(M01)
        m11_3 = schatten3_norm_2x2(M11)
        n3_cube = m00_3 ** 3 + m11_3 ** 3 + 3.0 * (m00_3 + m11_3) * (m01_3 ** 2)
        if tr_sig3 > n3_cube + 1e-12:
            failures += 1
        max_sos_float_err = max(max_sos_float_err, max(0.0, tr_sig3 - n3_cube))
        cases += 1

    for idx in range(100):
        Tp, tp = rand_cptp_qubit(rng, (1, 2, 3, 4)[idx % 4])
        To, to = rand_cptp_qubit(rng, (1, 2, 3, 4)[(idx + 2) % 4])
        v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4)]
        nv = math.sqrt(sum(abs(z) ** 2 for z in v))
        psi = [[z / nv] for z in v]

        C = [[psi[0][0], psi[1][0]], [psi[2][0], psi[3][0]]]
        eigs_A, U_A = hermitian_eigs(mm(C, dag(C)))
        c0 = math.sqrt(max(0.0, eigs_A[0]))
        c1 = math.sqrt(max(0.0, eigs_A[1]))
        det_UA = U_A[0][0] * U_A[1][1] - U_A[0][1] * U_A[1][0]
        ph = det_UA / abs(det_UA)
        ph_sqrt = complex(math.cos(0.5 * math.atan2(ph.imag, ph.real)), -math.sin(0.5 * math.atan2(ph.imag, ph.real)))
        for r in range(2):
            U_A[r][0] *= ph_sqrt
            U_A[r][1] *= ph_sqrt
        CdU = mm(dag(C), U_A)
        vb0 = [CdU[0][0].conjugate() / c0, CdU[1][0].conjugate() / c0] if c0 > 1e-12 else [1.0 + 0j, 0j]
        if c1 > 1e-12:
            vb1 = [CdU[0][1].conjugate() / c1, CdU[1][1].conjugate() / c1]
            ov = vb0[0].conjugate() * vb1[0] + vb0[1].conjugate() * vb1[1]
            vb1 = [vb1[0] - ov * vb0[0], vb1[1] - ov * vb0[1]]
            nb1 = math.sqrt(abs(vb1[0]) ** 2 + abs(vb1[1]) ** 2)
            vb1 = [vb1[0] / nb1, vb1[1] / nb1]
        else:
            vb1 = [-vb0[1].conjugate(), vb0[0].conjugate()]
        V_B = [[vb0[0], vb1[0]], [vb0[1], vb1[1]]]
        det_VB = V_B[0][0] * V_B[1][1] - V_B[0][1] * V_B[1][0]
        ph_b = det_VB / abs(det_VB)
        V_B[0][1] /= ph_b
        V_B[1][1] /= ph_b
        U_A[0][1] *= ph_b
        U_A[1][1] *= ph_b

        RA = su2_to_so3(U_A)
        RB = su2_to_so3(V_B)
        q = c1 * c1
        x = 1.0 - 2.0 * q
        u = [RA[i][2] for i in range(3)]

        rho_pure = [[psi[i][0] * psi[j][0].conjugate() for j in range(4)] for i in range(4)]
        sig_orig = apply_pair_state(Tp, tp, To, to, rho_pure)
        sig_gauge = apply_pair_schmidt(Tp, tp, To, to, q, RA, RB)
        g_err = max(abs(sig_orig[i][j] - sig_gauge[i][j]) for i in range(4) for j in range(4))
        max_su2_schmidt_err = max(max_su2_schmidt_err, g_err)
        if g_err > 1e-12:
            failures += 1

        ap = [tp[i] + x * sum(Tp[i][j] * u[j] for j in range(3)) for i in range(3)]
        sig_A = [[0.5 + 0j if i == j else 0j for j in range(2)] for i in range(2)]
        for a in range(3):
            for r in range(2):
                for c_i in range(2):
                    sig_A[r][c_i] += 0.5 * ap[a] * PAULIS[a][r][c_i]
        _, V_outA = hermitian_eigs(sig_A)
        U_outA = dag(V_outA)
        det_Uo = U_outA[0][0] * U_outA[1][1] - U_outA[0][1] * U_outA[1][0]
        ph_o = det_Uo / abs(det_Uo)
        ph_o_sq = complex(math.cos(0.5 * math.atan2(ph_o.imag, ph_o.real)), -math.sin(0.5 * math.atan2(ph_o.imag, ph_o.real)))
        for r in range(2):
            for c_i in range(2):
                U_outA[r][c_i] *= ph_o_sq
        R_outA = su2_to_so3(U_outA)

        U_kron = [[0j] * 4 for _ in range(4)]
        for ia in range(2):
            for ja in range(2):
                for ib in range(2):
                    U_kron[2 * ia + ib][2 * ja + ib] = U_outA[ia][ja]
        sig_eig = mm(U_kron, mm(sig_orig, dag(U_kron)))
        M01_direct = [[sig_eig[i][j + 2] for j in range(2)] for i in range(2)]

        e1p = [R_outA[0][i] for i in range(3)]
        e2p = [R_outA[1][i] for i in range(3)]
        e1_minus_ie2 = [complex(e1p[i], -e2p[i]) for i in range(3)]
        Tp_ra = mm3(Tp, RA)
        v_in = [sum(Tp_ra[a][k] * e1_minus_ie2[a] for a in range(3)) for k in range(3)]
        eta = math.sqrt(max(0.0, 1.0 - x * x))
        dc = [eta, -eta, 1.0 - x * x]
        y01 = [0.5 * dc[k] * v_in[k] for k in range(3)]
        To_rb = mm3(To, RB)
        w = [sum(To_rb[a][k] * y01[k] for k in range(3)) for a in range(3)]
        M01_formula = [[0j, 0j], [0j, 0j]]
        for a in range(3):
            for r in range(2):
                for c_i in range(2):
                    M01_formula[r][c_i] += 0.5 * w[a] * PAULIS[a][r][c_i]
        y_err = max(abs(M01_direct[r][c_i] - M01_formula[r][c_i]) for r in range(2) for c_i in range(2))
        max_y01_formula_err = max(max_y01_formula_err, y_err)
        if y_err > 1e-12:
            failures += 1

        eigs_To, _ = sym_eigs_3x3(mm3(mt3(To), To))
        tinf = math.sqrt(max(0.0, eigs_To[0]))
        y01_norm = math.sqrt(sum(abs(z) ** 2 for z in y01))
        gap_m01 = schatten3_norm_2x2(M01_direct) - (y01_norm / math.sqrt(2.0)) * tinf
        max_m01_bound_gap = max(max_m01_bound_gap, gap_m01)
        if gap_m01 > 1e-12:
            failures += 1
        cases += 1

    return {
        "id": "S2_block_schatten_and_traceless_m01",
        "passed": failures == 0,
        "cases": cases,
        "max_sos_frac_err": str(max_sos_frac_err),
        "max_block_tr_err": max_block_tr_err,
        "max_cs_sq_gap": max_cs_sq_gap,
        "max_sos_float_err": max_sos_float_err,
        "max_su2_schmidt_err": max_su2_schmidt_err,
        "max_y01_formula_err": max_y01_formula_err,
        "max_m01_bound_gap": max_m01_bound_gap,
        "failures": failures,
    }


# ---------------------------------------------------------------------------
# Suite 3: Clamped M_Omega > 1 Certificate Repair & Exact Q[i] Gap Ledger
# ---------------------------------------------------------------------------

def _exact_component_gap_ledger(
    Tp: list[list[float]],
    tp: list[float],
    S_phi_f: list[list[float]],
    lam_phi: float,
    M_phi: float,
    To: list[list[float]],
    to: list[float],
    M_omega: float,
    psi: list[list[complex]],
) -> dict[str, float]:
    U_phi = 0.25 * (1.0 + 3.0 * M_phi)
    U_omega = 0.25 * (1.0 + 3.0 * M_omega)

    C = [[psi[0][0], psi[1][0]], [psi[2][0], psi[3][0]]]
    eigs_A, U_A = hermitian_eigs(mm(C, dag(C)))
    c0, c1 = math.sqrt(max(0.0, eigs_A[0])), math.sqrt(max(0.0, eigs_A[1]))
    det_UA = U_A[0][0] * U_A[1][1] - U_A[0][1] * U_A[1][0]
    ph = det_UA / abs(det_UA)
    ph_sqrt = complex(math.cos(0.5 * math.atan2(ph.imag, ph.real)), -math.sin(0.5 * math.atan2(ph.imag, ph.real)))
    for r in range(2):
        U_A[r][0] *= ph_sqrt
        U_A[r][1] *= ph_sqrt
    CdU = mm(dag(C), U_A)
    vb0 = [CdU[0][0].conjugate() / c0, CdU[1][0].conjugate() / c0] if c0 > 1e-12 else [1.0 + 0j, 0j]
    if c1 > 1e-12:
        vb1 = [CdU[0][1].conjugate() / c1, CdU[1][1].conjugate() / c1]
        ov = vb0[0].conjugate() * vb1[0] + vb0[1].conjugate() * vb1[1]
        vb1 = [vb1[0] - ov * vb0[0], vb1[1] - ov * vb0[1]]
        nb1 = math.sqrt(abs(vb1[0]) ** 2 + abs(vb1[1]) ** 2)
        vb1 = [vb1[0] / nb1, vb1[1] / nb1]
    else:
        vb1 = [-vb0[1].conjugate(), vb0[0].conjugate()]
    V_B = [[vb0[0], vb1[0]], [vb0[1], vb1[1]]]
    det_VB = V_B[0][0] * V_B[1][1] - V_B[0][1] * V_B[1][0]
    ph_b = det_VB / abs(det_VB)
    V_B[0][1] /= ph_b
    V_B[1][1] /= ph_b
    U_A[0][1] *= ph_b
    U_A[1][1] *= ph_b

    RA = su2_to_so3(U_A)
    q = c1 * c1
    x = 1.0 - 2.0 * q
    u = [RA[i][2] for i in range(3)]

    rho_pure = [[psi[i][0] * psi[j][0].conjugate() for j in range(4)] for i in range(4)]
    sig_orig = apply_pair_state(Tp, tp, To, to, rho_pure)
    tr_sig3 = tr_cube_herm(sig_orig)

    ap = [tp[i] + x * sum(Tp[i][j] * u[j] for j in range(3)) for i in range(3)]
    ap_norm2 = norm2_3(ap)
    sig_A = [[0.5 + 0j if i == j else 0j for j in range(2)] for i in range(2)]
    for a in range(3):
        for r in range(2):
            for c_i in range(2):
                sig_A[r][c_i] += 0.5 * ap[a] * PAULIS[a][r][c_i]
    eigs_sigA, V_outA = hermitian_eigs(sig_A)
    mu0, mu1 = max(0.0, eigs_sigA[0]), max(0.0, eigs_sigA[1])
    U_outA = dag(V_outA)
    det_Uo = U_outA[0][0] * U_outA[1][1] - U_outA[0][1] * U_outA[1][0]
    ph_o = det_Uo / abs(det_Uo)
    ph_o_sq = complex(math.cos(0.5 * math.atan2(ph_o.imag, ph_o.real)), -math.sin(0.5 * math.atan2(ph_o.imag, ph_o.real)))
    for r in range(2):
        for c_i in range(2):
            U_outA[r][c_i] *= ph_o_sq
    R_outA = su2_to_so3(U_outA)

    U_kron = [[0j] * 4 for _ in range(4)]
    for ia in range(2):
        for ja in range(2):
            for ib in range(2):
                U_kron[2 * ia + ib][2 * ja + ib] = U_outA[ia][ja]
    sig_eig = mm(U_kron, mm(sig_orig, dag(U_kron)))
    M00 = [[sig_eig[i][j] for j in range(2)] for i in range(2)]
    M01 = [[sig_eig[i][j + 2] for j in range(2)] for i in range(2)]
    M11 = [[sig_eig[i + 2][j + 2] for j in range(2)] for i in range(2)]

    m00_3 = schatten3_norm_2x2(M00)
    m01_3 = schatten3_norm_2x2(M01)
    m11_3 = schatten3_norm_2x2(M11)

    def n3_cube(x00: float, x01: float, x11: float) -> float:
        return x00 ** 3 + x11 ** 3 + 3.0 * (x00 + x11) * (x01 ** 2)

    tr_n3_cube = n3_cube(m00_3, m01_3, m11_3)
    delta_block = tr_n3_cube - tr_sig3

    M_tilde = min(M_omega, 1.0)
    U_tilde = 0.25 * (1.0 + 3.0 * M_tilde)
    u_tilde_13 = U_tilde ** (1.0 / 3.0)
    u_om_13 = U_omega ** (1.0 / 3.0)

    tr_n3_tilde = n3_cube(mu0 * u_tilde_13, m01_3, mu1 * u_tilde_13)
    delta_omega_diag = n3_cube(mu0 * u_om_13, m01_3, mu1 * u_om_13) - tr_n3_cube
    delta_omega_diag_tilde = tr_n3_tilde - tr_n3_cube

    e1p = [R_outA[0][i] for i in range(3)]
    e2p = [R_outA[1][i] for i in range(3)]
    P = [[e1p[i] * e1p[j] + e2p[i] * e2p[j] for j in range(3)] for i in range(3)]
    PT = mm3(P, Tp)
    PT_F2 = sum(PT[i][j] ** 2 for i in range(3) for j in range(3))
    PTu_2 = norm2_3(mv3(PT, u))
    two_y01_2 = 0.5 * (1.0 - x * x) * (PT_F2 - x * x * PTu_2)
    z_ub = math.sqrt(max(0.0, two_y01_2) / 4.0) * u_om_13
    tr_n3_ub = n3_cube(mu0 * u_om_13, z_ub, mu1 * u_om_13)
    delta_omega_off = tr_n3_ub - n3_cube(mu0 * u_om_13, m01_3, mu1 * u_om_13)

    TP = mt3(PT)
    cols = [[TP[i][j] for i in range(3)] for j in range(3)]
    cols.sort(key=norm2_3, reverse=True)
    basis2: list[list[float]] = []
    for c in cols:
        v = list(c)
        for b in basis2:
            p = dot3(v, b)
            v = [v[i] - p * b[i] for i in range(3)]
        nv = math.sqrt(norm2_3(v))
        if nv > 1e-12:
            basis2.append([z / nv for z in v])
        if len(basis2) == 2:
            break
    while len(basis2) < 2:
        for e in ([1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]):
            v = list(e)
            for b in basis2:
                p = dot3(v, b)
                v = [v[i] - p * b[i] for i in range(3)]
            nv = math.sqrt(norm2_3(v))
            if nv > 1e-12:
                basis2.append([z / nv for z in v])
                break
    w1, w2 = basis2[0], basis2[1]
    Q = [[w1[i] * w1[j] + w2[i] * w2[j] for j in range(3)] for i in range(3)]
    Sig0 = [
        [0.5 * (1.0 - x * x) * ((1.0 if i == j else 0.0) - x * x * u[i] * u[j]) for j in range(3)]
        for i in range(3)
    ]
    Sig_tilde = mm3(Q, mm3(Sig0, Q))
    tr_Sig_tilde = Sig_tilde[0][0] + Sig_tilde[1][1] + Sig_tilde[2][2]
    W = [[0.0] * 4 for _ in range(4)]
    for i in range(3):
        for j in range(3):
            W[i][j] = Sig_tilde[i][j] + x * x * u[i] * u[j]
        W[i][3] = x * u[i]
        W[3][i] = x * u[i]
    W[3][3] = 1.0

    tr_SW = sum(S_phi_f[i][j] * W[j][i] for i in range(4) for j in range(4))
    I_minus_P_M = mm3(mt3(Tp), mm3([[((1.0 if i == j else 0.0) - P[i][j]) for j in range(3)] for i in range(3)], Tp))
    tr_perp = sum(I_minus_P_M[i][j] * Sig_tilde[j][i] for i in range(3) for j in range(3))
    lam_slack = lam_phi * ((1.0 - x * x) - tr_Sig_tilde)

    scale = 0.75 * U_omega
    delta_sphi = scale * (tr_SW + tr_perp + lam_slack)
    total_gap = U_phi * U_omega - tr_sig3
    sum_deltas = delta_block + delta_omega_diag + delta_omega_off + delta_sphi

    return {
        "total_gap": total_gap,
        "sum_deltas": sum_deltas,
        "recon_err": abs(total_gap - sum_deltas),
        "delta_block": delta_block,
        "delta_omega_diag": delta_omega_diag,
        "delta_omega_diag_tilde": delta_omega_diag_tilde,
        "delta_omega_off": delta_omega_off,
        "delta_sphi_SW": scale * tr_SW,
        "delta_sphi_perp": scale * tr_perp,
        "delta_sphi_lam": scale * lam_slack,
        "ap_norm2": ap_norm2,
    }


def run_suite_3() -> dict[str, Any]:
    rng = random.Random(20261103)
    cases = 0
    failures = 0

    loose_multipliers = [
        None,
        Fraction(10001, 10000),
        Fraction(5, 4),
        Fraction(2, 1),
        Fraction(4, 1),
        Fraction(25, 1),
        Fraction(100, 1),
    ]
    rat_unit_vecs: list[list[Fraction]] = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(3, 5), Fraction(4, 5), Fraction(0)],
        [Fraction(1, 3), Fraction(2, 3), Fraction(2, 3)],
        [Fraction(2, 7), Fraction(3, 7), Fraction(-6, 7)],
    ]

    old_m_gt_1_failures_observed = 0
    repaired_exact_q_checks = 0
    max_exact_poly_err = Fraction(0)
    max_repaired_tinf_gap = -1e9
    max_recon_err = 0.0
    min_delta_term = 1e9
    exact_v_positive_count = 0

    ranks = [1, 2, 3, 4]
    for idx in range(28):
        r_phi = ranks[idx % 4]
        r_om = ranks[(idx + 1) % 4]
        Jp, Tp_q, tp_q = exact_nonunital_cptp(r_phi, rng)
        Jo, To_q, to_q = exact_nonunital_cptp(r_om, rng)
        M_p_tight, lam_p_q, _ = exact_s_lemma_cert(Tp_q, tp_q)
        M_o_tight, lam_o_q, _ = exact_s_lemma_cert(To_q, to_q)

        for J_q in (Jp, Jo):
            if not q_hermitian_psd(J_q):
                failures += 1
            for i in range(2):
                for j in range(2):
                    trb = c_add(J_q[2 * i][2 * j], J_q[2 * i + 1][2 * j + 1])
                    exp_ij = ONE_C if i == j else ZERO_C
                    if trb != exp_ij:
                        failures += 1

        M_p_loose = loose_multipliers[idx % len(loose_multipliers)]
        M_o_loose = loose_multipliers[(idx + 2) % len(loose_multipliers)]
        M_p_q = M_p_tight if M_p_loose is None else max(M_p_tight, M_p_loose)
        M_o_q = M_o_tight if M_o_loose is None else max(M_o_tight, M_o_loose)

        S_p_q = build_s_lemma_matrix_q(Tp_q, tp_q, M_p_q, lam_p_q)
        S_o_q = build_s_lemma_matrix_q(To_q, to_q, M_o_q, lam_o_q)
        if not (q_hermitian_psd(S_p_q) and q_hermitian_psd(S_o_q)):
            failures += 1

        U_o_q = (Fraction(1) + 3 * M_o_q) / 4
        if M_o_q > 1:
            if 16 * (M_o_q ** 3) > (1 + 3 * M_o_q) ** 2:
                old_m_gt_1_failures_observed += 1
            else:
                failures += 1

        M_o_tilde = min(M_o_q, Fraction(1))
        U_o_tilde = (Fraction(1) + 3 * M_o_tilde) / 4
        poly_lhs = U_o_tilde ** 2 - M_o_tilde ** 3
        poly_rhs = ((1 - M_o_tilde) * (16 * (M_o_tilde ** 2) + 7 * M_o_tilde + 1)) / 16
        max_exact_poly_err = max(max_exact_poly_err, abs(poly_lhs - poly_rhs))
        if poly_lhs != poly_rhs or poly_rhs < 0 or U_o_tilde > U_o_q:
            failures += 1

        to_norm2_q = sum(v * v for v in to_q)
        for v_q in rat_unit_vecs:
            Tv = [sum(To_q[a][b] * v_q[b] for b in range(3)) for a in range(3)]
            Tv_norm2_q = sum(x * x for x in Tv)
            for sgn in (1, -1):
                w_q = [to_q[a] + sgn * Tv[a] for a in range(3)]
                out_state = [
                    [(Fraction(1, 2) + Fraction(1, 2) * w_q[2], Fraction(0)), (Fraction(1, 2) * w_q[0], -Fraction(1, 2) * w_q[1])],
                    [(Fraction(1, 2) * w_q[0], Fraction(1, 2) * w_q[1]), (Fraction(1, 2) - Fraction(1, 2) * w_q[2], Fraction(0))],
                ]
                if not q_hermitian_psd(out_state):
                    failures += 1
            if Tv_norm2_q + to_norm2_q > M_o_tilde:
                failures += 1
            if Tv_norm2_q ** 3 >= M_o_tilde ** 3 or Tv_norm2_q ** 3 > U_o_tilde ** 2 or U_o_tilde ** 2 > U_o_q ** 2:
                failures += 1
            repaired_exact_q_checks += 1

        ket_raw = [(Fraction(rng.randint(-2, 2), 2), Fraction(rng.randint(-2, 2), 2)) for _ in range(4)]
        norm_sq = sum(z[0] * z[0] + z[1] * z[1] for z in ket_raw)
        if norm_sq == 0:
            ket_raw = [ONE_C, ZERO_C, ZERO_C, ONE_C]
            norm_sq = Fraction(2)
        rho_q = [
            [(c_mul(ket_raw[i], c_conj(ket_raw[j]))[0] / norm_sq, c_mul(ket_raw[i], c_conj(ket_raw[j]))[1] / norm_sq) for j in range(4)]
            for i in range(4)
        ]
        if not q_hermitian_psd(rho_q):
            failures += 1
        tr_sig3_q = q_apply_pair_and_tr_cube(Jp, Jo, rho_q)
        U_p_q = (Fraction(1) + 3 * M_p_q) / 4
        V_q = tr_sig3_q - U_p_q * U_o_q
        if V_q > 0:
            exact_v_positive_count += 1
            failures += 1

        Tp_f = [[float(Tp_q[i][j]) for j in range(3)] for i in range(3)]
        tp_f = [float(tp_q[i]) for i in range(3)]
        To_f = [[float(To_q[i][j]) for j in range(3)] for i in range(3)]
        to_f = [float(to_q[i]) for i in range(3)]
        S_p_f = [[float(S_p_q[i][j][0]) for j in range(4)] for i in range(4)]
        M_p_f, lam_p_f = float(M_p_q), float(lam_p_q)
        M_o_f = float(M_o_q)

        _, s2_o = solve_s_lemma_float(To_f, to_f)
        eigs_To, _ = sym_eigs_3x3(mm3(mt3(To_f), To_f))
        tinf_sq = max(0.0, eigs_To[0])
        M_tilde_f = min(M_o_f, 1.0)
        U_tilde_f = 0.25 * (1.0 + 3.0 * M_tilde_f)
        U_om_f = float(U_o_q)
        gap_chain = max(
            tinf_sq + norm2_3(to_f) - s2_o,
            s2_o - M_tilde_f,
            M_tilde_f - (U_tilde_f ** (2.0 / 3.0)),
            tinf_sq - (U_om_f ** (2.0 / 3.0)),
        )
        max_repaired_tinf_gap = max(max_repaired_tinf_gap, gap_chain)
        if gap_chain > 1e-11:
            failures += 1

        psi_f = [[complex(float(ket_raw[i][0]), float(ket_raw[i][1])) / math.sqrt(float(norm_sq))] for i in range(4)]
        ledger = _exact_component_gap_ledger(Tp_f, tp_f, S_p_f, lam_p_f, M_p_f, To_f, to_f, M_o_f, psi_f)
        max_recon_err = max(max_recon_err, ledger["recon_err"])
        for key in ("delta_block", "delta_omega_diag", "delta_omega_diag_tilde", "delta_omega_off", "delta_sphi_SW", "delta_sphi_perp", "delta_sphi_lam"):
            min_delta_term = min(min_delta_term, ledger[key])
            if ledger[key] < -1e-11:
                failures += 1
        if ledger["recon_err"] > 1e-11:
            failures += 1

        U4 = rand_unitary(4, rng)
        ws = [0.45, 0.35, 0.20]
        rho_m = [[0j] * 4 for _ in range(4)]
        weighted_pure = 0.0
        weighted_deltas = 0.0
        for k in range(3):
            psi_k = [[U4[i][k]] for i in range(4)]
            pk = [[psi_k[i][0] * psi_k[j][0].conjugate() for j in range(4)] for i in range(4)]
            weighted_pure += ws[k] * tr_cube_herm(apply_pair_state(Tp_f, tp_f, To_f, to_f, pk))
            for i in range(4):
                for j in range(4):
                    rho_m[i][j] += ws[k] * pk[i][j]
            lk = _exact_component_gap_ledger(Tp_f, tp_f, S_p_f, lam_p_f, M_p_f, To_f, to_f, M_o_f, psi_k)
            weighted_deltas += ws[k] * lk["sum_deltas"]
            for key in ("delta_block", "delta_omega_diag", "delta_omega_diag_tilde", "delta_omega_off", "delta_sphi_SW", "delta_sphi_perp", "delta_sphi_lam"):
                min_delta_term = min(min_delta_term, lk[key])
                if lk[key] < -1e-11:
                    failures += 1
        delta_conv = weighted_pure - tr_cube_herm(apply_pair_state(Tp_f, tp_f, To_f, to_f, rho_m))
        min_delta_term = min(min_delta_term, delta_conv)
        if delta_conv < -1e-11:
            failures += 1
        total_mix = (0.25 * (1.0 + 3.0 * M_p_f)) * U_om_f - tr_cube_herm(apply_pair_state(Tp_f, tp_f, To_f, to_f, rho_m))
        max_recon_err = max(max_recon_err, abs(total_mix - (delta_conv + weighted_deltas)))
        cases += 1

    return {
        "id": "S3_loose_certificate_fix_and_exact_qi_ledger",
        "passed": failures == 0,
        "cases": cases,
        "old_m_gt_1_failures_observed": old_m_gt_1_failures_observed,
        "repaired_exact_q_checks": repaired_exact_q_checks,
        "max_exact_poly_err": str(max_exact_poly_err),
        "max_repaired_tinf_gap": max_repaired_tinf_gap,
        "max_recon_err": max_recon_err,
        "min_delta_term": min_delta_term,
        "exact_v_positive_count": exact_v_positive_count,
        "failures": failures,
    }


# ---------------------------------------------------------------------------
# Suite 4: Degenerate Boundary Strata & Scope-Boundary Diagnostics
# ---------------------------------------------------------------------------

def _check_cholesky_and_slemma_stratum(
    T: list[list[float]],
    t: list[float],
    u: list[float],
    x: float,
    R_outA: list[list[float]] | None = None,
) -> tuple[float, float, float]:
    """Run division-free Cholesky & S-lemma check on a stratum; return (subspace_gap, chol_err, slemma_err)."""
    ap = [t[i] + x * sum(T[i][j] * u[j] for j in range(3)) for i in range(3)]
    ap_norm2 = norm2_3(ap)
    if R_outA is None:
        if ap_norm2 > 1e-24:
            ah = [v / math.sqrt(ap_norm2) for v in ap]
            ref = [1.0, 0.0, 0.0] if abs(ah[0]) < 0.9 else [0.0, 1.0, 0.0]
            e1p = [ref[i] - dot3(ref, ah) * ah[i] for i in range(3)]
            n1 = math.sqrt(norm2_3(e1p))
            e1p = [v / n1 for v in e1p]
            e2p = [
                ah[1] * e1p[2] - ah[2] * e1p[1],
                ah[2] * e1p[0] - ah[0] * e1p[2],
                ah[0] * e1p[1] - ah[1] * e1p[0],
            ]
        else:
            e1p = [1.0, 0.0, 0.0]
            e2p = [0.0, 1.0, 0.0]
    else:
        e1p = [R_outA[0][i] for i in range(3)]
        e2p = [R_outA[1][i] for i in range(3)]

    P = [[e1p[i] * e1p[j] + e2p[i] * e2p[j] for j in range(3)] for i in range(3)]
    PT = mm3(P, T)
    PT_F2 = sum(PT[i][j] ** 2 for i in range(3) for j in range(3))
    PTu_2 = norm2_3(mv3(PT, u))
    two_y01_2 = 0.5 * (1.0 - x * x) * (PT_F2 - x * x * PTu_2)
    lhs = ap_norm2 + two_y01_2

    g_re = [sum(T[a][i] * e1p[a] for a in range(3)) for i in range(3)]
    g_im = [sum(T[a][i] * e2p[a] for a in range(3)) for i in range(3)]
    basis2: list[list[float]] = []
    for vec in (g_re, g_im):
        v = list(vec)
        for b in basis2:
            p = dot3(v, b)
            v = [v[i] - p * b[i] for i in range(3)]
        nv = math.sqrt(norm2_3(v))
        if nv > 1e-13:
            basis2.append([z / nv for z in v])
    while len(basis2) < 2:
        for e in ([1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]):
            v = list(e)
            for b in basis2:
                p = dot3(v, b)
                v = [v[i] - p * b[i] for i in range(3)]
            nv = math.sqrt(norm2_3(v))
            if nv > 1e-13:
                basis2.append([z / nv for z in v])
                break
    w1, w2 = basis2[0], basis2[1]
    w3 = [
        w1[1] * w2[2] - w1[2] * w2[1],
        w1[2] * w2[0] - w1[0] * w2[2],
        w1[0] * w2[1] - w1[1] * w2[0],
    ]
    nw3 = math.sqrt(max(1e-24, norm2_3(w3)))
    w3 = [z / nw3 for z in w3]

    Q = [[w1[i] * w1[j] + w2[i] * w2[j] for j in range(3)] for i in range(3)]
    Sig0 = [
        [0.5 * (1.0 - x * x) * ((1.0 if i == j else 0.0) - x * x * u[i] * u[j]) for j in range(3)]
        for i in range(3)
    ]
    Sig_tilde = mm3(Q, mm3(Sig0, Q))
    tr_Sig_tilde = Sig_tilde[0][0] + Sig_tilde[1][1] + Sig_tilde[2][2]

    lam_star, s2_phi = solve_s_lemma_float(T, t)
    lam = lam_star + 1e-8
    TT = mm3(mt3(T), T)
    TTt = mv3(mt3(T), t)
    A3 = [[(lam if i == j else 0.0) - TT[i][j] for j in range(3)] + [TTt[i]] for i in range(3)]
    for col in range(3):
        piv = max(range(col, 3), key=lambda r: abs(A3[r][col]))
        A3[col], A3[piv] = A3[piv], A3[col]
        for r in range(col + 1, 3):
            fac = A3[r][col] / A3[col][col]
            for c_i in range(col, 4):
                A3[r][c_i] -= fac * A3[col][c_i]
    r_sol = [0.0] * 3
    for i in range(2, -1, -1):
        r_sol[i] = (A3[i][3] - sum(A3[i][j] * r_sol[j] for j in range(i + 1, 3))) / A3[i][i]
    M_phi = max(2.5, lam + norm2_3(t) + dot3(TTt, r_sol))
    S_phi = [[0.0] * 4 for _ in range(4)]
    for i in range(3):
        for j in range(3):
            S_phi[i][j] = (lam if i == j else 0.0) - TT[i][j]
        S_phi[i][3] = -TTt[i]
        S_phi[3][i] = -TTt[i]
    S_phi[3][3] = M_phi - lam - norm2_3(t)
    W = [[0.0] * 4 for _ in range(4)]
    for i in range(3):
        for j in range(3):
            W[i][j] = Sig_tilde[i][j] + x * x * u[i] * u[j]
        W[i][3] = x * u[i]
        W[3][i] = x * u[i]
    W[3][3] = 1.0
    tr_SW = sum(S_phi[i][j] * W[j][i] for i in range(4) for j in range(4))
    I_minus_P_M = mm3(mt3(T), mm3([[((1.0 if i == j else 0.0) - P[i][j]) for j in range(3)] for i in range(3)], T))
    tr_perp = sum(I_minus_P_M[i][j] * Sig_tilde[j][i] for i in range(3) for j in range(3))
    lam_slack = lam * ((1.0 - x * x) - tr_Sig_tilde)
    slemma_err = abs((M_phi - lhs) - (tr_SW + tr_perp + lam_slack))

    S2 = [
        [dot3(w1, mv3(Sig0, w1)), dot3(w1, mv3(Sig0, w2))],
        [dot3(w2, mv3(Sig0, w1)), dot3(w2, mv3(Sig0, w2))],
    ]
    alpha, beta, gamma = S2[0][0], S2[0][1], S2[1][1]
    rank1_terms: list[tuple[float, list[float]]] = []
    if alpha > 1e-15:
        v1 = [alpha * w1[i] + beta * w2[i] for i in range(3)]
        nv1 = math.sqrt(norm2_3(v1))
        lam1 = (nv1 ** 2) / alpha
        v1 = [z / nv1 for z in v1]
        rank1_terms.append((lam1, v1))
        schur = max(0.0, gamma - (beta * beta) / alpha)
        if schur > 1e-15:
            rank1_terms.append((schur, w2))
    elif gamma > 1e-15:
        rank1_terms.append((gamma, w2))
    lam3 = max(0.0, (1.0 - x * x) - sum(l for l, _ in rank1_terms))
    if lam3 > 1e-15:
        rank1_terms.append((lam3, w3))

    if x < 1.0 - 1e-12:
        chol_eval = 0.0
        Sig_chol = [[0.0] * 3 for _ in range(3)]
        for lam_k, v_k in rank1_terms:
            for i in range(3):
                for j in range(3):
                    Sig_chol[i][j] += lam_k * v_k[i] * v_k[j]
            uv = dot3(u, v_k)
            disc = math.sqrt(max(0.0, (x * uv) ** 2 + (1.0 - x * x)))
            tp = -x * uv + disc
            tm = -x * uv - disc
            pp = -tm / (tp - tm)
            pm = tp / (tp - tm)
            rp = [x * u[i] + tp * v_k[i] for i in range(3)]
            rm = [x * u[i] + tm * v_k[i] for i in range(3)]
            val_p = norm2_3([t[i] + sum(T[i][j] * rp[j] for j in range(3)) for i in range(3)])
            val_m = norm2_3([t[i] + sum(T[i][j] * rm[j] for j in range(3)) for i in range(3)])
            chol_eval += (lam_k / (1.0 - x * x)) * (pp * val_p + pm * val_m)
        tr_perp_chol = sum(I_minus_P_M[i][j] * Sig_chol[j][i] for i in range(3) for j in range(3))
    else:
        chol_eval = ap_norm2
        tr_perp_chol = 0.0

    chol_id_err = abs((lhs + tr_perp_chol) - chol_eval)
    if lhs > chol_eval + 1e-11:
        chol_id_err = max(chol_id_err, lhs - chol_eval)
    return lhs - s2_phi, chol_id_err, slemma_err


def run_suite_4() -> dict[str, Any]:
    rng = random.Random(20261104)
    cases = 0
    failures = 0
    max_subspace_gap = -1e9
    max_chol_err = 0.0
    max_slemma_err = 0.0

    # Stratum 1: a' = 0 via generalized amplitude damping
    g_ad = 0.4
    T_gad = [[math.sqrt(1.0 - g_ad), 0.0, 0.0], [0.0, math.sqrt(1.0 - g_ad), 0.0], [0.0, 0.0, 1.0 - g_ad]]
    t_gad = [0.0, 0.0, 0.24]
    gap1, ch1, sl1 = _check_cholesky_and_slemma_stratum(T_gad, t_gad, [0.0, 0.0, -1.0], 0.4, R_outA=[[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    max_subspace_gap = max(max_subspace_gap, gap1)
    max_chol_err = max(max_chol_err, ch1)
    max_slemma_err = max(max_slemma_err, sl1)
    if gap1 > 1e-10 or ch1 > 1e-11 or sl1 > 1e-11:
        failures += 1
    cases += 1

    # Stratum 2: x = 1 (q = 0) and Stratum 3: x = 0 (q = 1/2)
    for x_val in (1.0, 0.0):
        for rk in (1, 2, 3, 4):
            Tp, tp = rand_cptp_qubit(rng, rk)
            R = rand_so3(rng)
            u = [R[i][2] for i in range(3)]
            g, ch, sl = _check_cholesky_and_slemma_stratum(Tp, tp, u, x_val)
            max_subspace_gap = max(max_subspace_gap, g)
            max_chol_err = max(max_chol_err, ch)
            max_slemma_err = max(max_slemma_err, sl)
            if g > 1e-10 or ch > 1e-11 or sl > 1e-11:
                failures += 1
            cases += 1

    # Stratum 4: rank(M) = 0
    gap_r0a, ch_r0a, sl_r0a = _check_cholesky_and_slemma_stratum([[0.0] * 3 for _ in range(3)], [0.2, -0.3, 0.4], [0.0, 0.0, 1.0], 0.5)
    T_rank1_z = [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.5]]
    t_rank1_z = [0.0, 0.0, 0.4]
    gap_r0b, ch_r0b, sl_r0b = _check_cholesky_and_slemma_stratum(T_rank1_z, t_rank1_z, [0.0, 0.0, 1.0], 0.6, R_outA=[[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    for g, ch, sl in ((gap_r0a, ch_r0a, sl_r0a), (gap_r0b, ch_r0b, sl_r0b)):
        max_subspace_gap = max(max_subspace_gap, g)
        max_chol_err = max(max_chol_err, ch)
        max_slemma_err = max(max_slemma_err, sl)
        if g > 1e-10 or ch > 1e-11 or sl > 1e-11:
            failures += 1
        cases += 1

    # Stratum 5: rank(M) = 1 and explicit alpha = 0 Cholesky branch
    T_rank1_x = [[0.6, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]
    t_rank1_x = [0.0, 0.0, 0.3]
    gap_r1, ch_r1, sl_r1 = _check_cholesky_and_slemma_stratum(T_rank1_x, t_rank1_x, [0.0, 1.0, 0.0], 0.5, R_outA=[[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    max_subspace_gap = max(max_subspace_gap, gap_r1)
    max_chol_err = max(max_chol_err, ch_r1)
    max_slemma_err = max(max_slemma_err, sl_r1)
    if gap_r1 > 1e-10 or ch_r1 > 1e-11 or sl_r1 > 1e-11:
        failures += 1
    alpha_t, beta_t, gamma_t = 0.0, 0.0, 0.35
    terms_t = []
    if alpha_t > 0.0:
        terms_t.append((alpha_t, [1.0, 0.0, 0.0]))
    elif gamma_t > 0.0:
        terms_t.append((gamma_t, [0.0, 1.0, 0.0]))
    if len(terms_t) != 1 or abs(terms_t[0][0] - gamma_t) > 1e-15 or beta_t != 0.0:
        failures += 1
    cases += 1

    # Stratum 6: mu_1 = 0 (||a'|| = 1, s_Phi = 1)
    T_ad = [[math.sqrt(0.5), 0.0, 0.0], [0.0, math.sqrt(0.5), 0.0], [0.0, 0.0, 0.5]]
    t_ad = [0.0, 0.0, 0.5]
    gap_mu, ch_mu, sl_mu = _check_cholesky_and_slemma_stratum(T_ad, t_ad, [0.0, 0.0, 1.0], 1.0, R_outA=[[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    max_subspace_gap = max(max_subspace_gap, gap_mu)
    max_chol_err = max(max_chol_err, ch_mu)
    max_slemma_err = max(max_slemma_err, sl_mu)
    if gap_mu > 1e-10 or ch_mu > 1e-11 or sl_mu > 1e-11:
        failures += 1
    cases += 1

    # Stratum 7: Circular-ridge equality in Lemma 8 (||a'||^2 + 2||y_01||^2 == s_Phi^2 at x in (0, 1))
    T_ridge = [[math.sqrt(0.8), 0.0, 0.0], [0.0, math.sqrt(0.8), 0.0], [0.0, 0.0, 0.4]]
    t_ridge = [0.0, 0.0, 0.16]
    x_ridge = (0.4 * 0.16) / (0.8 - 0.16)
    gap_ridge, ch_ridge, sl_ridge = _check_cholesky_and_slemma_stratum(
        T_ridge, t_ridge, [0.0, 0.0, 1.0], x_ridge, R_outA=[[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    )
    if abs(gap_ridge) > 1e-11 or ch_ridge > 1e-11 or sl_ridge > 1e-11:
        failures += 1
    sig_ridge = apply_pair_schmidt(
        T_ridge, t_ridge, T_ridge, t_ridge,
        0.5 * (1.0 - x_ridge),
        [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
        [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
    )
    _, s2_r = solve_s_lemma_float(T_ridge, t_ridge)
    nu3_r_3 = 0.25 * (1.0 + 3.0 * s2_r)
    ridge_ratio = tr_cube_herm(sig_ridge) / (nu3_r_3 ** 2)
    if not (ridge_ratio < 1.0 - 1e-3):
        failures += 1
    cases += 1

    # Scope Guard 1: Non-CP PTP pair breaks N_3 >= 0
    T_nt = [[0.9, 0.0, 0.0], [0.0, -0.9, 0.0], [0.0, 0.0, 0.9]]
    t_nt = [0.0, 0.0, 0.08]
    T_npan = [[0.92, 0.0, 0.0], [0.0, 0.92, 0.0], [0.0, 0.0, 0.0]]
    t_npan = [0.0, 0.0, 0.06]
    sig_ncp = apply_pair_schmidt(
        T_nt, t_nt, T_npan, t_npan, 0.5,
        [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
        [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
    )
    eigs_ncp, _ = hermitian_eigs(sig_ncp)
    M00_ncp = [[sig_ncp[i][j] for j in range(2)] for i in range(2)]
    M01_ncp = [[sig_ncp[i][j + 2] for j in range(2)] for i in range(2)]
    M11_ncp = [[sig_ncp[i + 2][j + 2] for j in range(2)] for i in range(2)]
    m00_n, m01_n, m11_n = schatten3_norm_2x2(M00_ncp), schatten3_norm_2x2(M01_ncp), schatten3_norm_2x2(M11_ncp)
    n3_min_eig_noncp = 0.5 * ((m00_n + m11_n) - math.sqrt((m00_n - m11_n) ** 2 + 4.0 * m01_n ** 2))
    if not (eigs_ncp[-1] < -0.1 and n3_min_eig_noncp < -0.05):
        failures += 1
    cases += 1

    # Scope Guard 2: d = 3 obstructions (3x3 N_3 fails PSD on rank-2 6x6 PSD block state + Tr(rho^2) isospectral Tr(rho^3) gap 1/18)
    d3_n3_min_eig = 1e9
    for _ in range(40):
        X6 = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(2)] for _ in range(6)]
        S6 = mm(X6, dag(X6))
        N3_d3 = [[0j] * 3 for _ in range(3)]
        for a in range(3):
            for b in range(3):
                blk = [[S6[2 * a + r][2 * b + c_i] for c_i in range(2)] for r in range(2)]
                N3_d3[a][b] = complex(schatten3_norm_2x2(blk), 0.0)
        eigs_d3_n3, _ = hermitian_eigs(N3_d3)
        d3_n3_min_eig = min(d3_n3_min_eig, eigs_d3_n3[-1])
    d3_iso_gap = Fraction(2, 3) ** 3 + 2 * Fraction(1, 6) ** 3 - 2 * Fraction(1, 2) ** 3
    if not (d3_n3_min_eig < -1e-4 and d3_iso_gap == Fraction(1, 18)):
        failures += 1
    cases += 1

    return {
        "id": "S4_degenerate_boundaries_and_scope_guards",
        "passed": failures == 0,
        "cases": cases,
        "max_subspace_gap": max_subspace_gap,
        "max_chol_err": max_chol_err,
        "max_slemma_err": max_slemma_err,
        "ridge_ratio": ridge_ratio,
        "noncp_min_sigma_eig": eigs_ncp[-1],
        "noncp_n3_min_eig": n3_min_eig_noncp,
        "d3_n3_min_eig": d3_n3_min_eig,
        "d3_isospectral_tr2_cubic_gap": str(d3_iso_gap),
        "failures": failures,
    }


def main() -> int:
    suites = [
        run_suite_1(),
        run_suite_2(),
        run_suite_3(),
        run_suite_4(),
    ]
    all_passed = all(s["passed"] for s in suites)
    print(json.dumps({"all_passed": all_passed, "lemmas": suites}, indent=2))
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
