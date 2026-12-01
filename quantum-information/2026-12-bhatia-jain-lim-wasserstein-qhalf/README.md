# Proof of the Bhatia--Jain--Lim Weak Majorization Conjecture for the Matrix Wasserstein Mean

- **Outcome**: Formal Proof
- **Target / Primary Source**: [arXiv:1803.03357](https://arxiv.org/abs/1803.03357) (`arXiv:1803.03357v1`), Conjecture 1
- **Target Paper**: Rajendra Bhatia and Tanvi Jain and Yongdo Lim, *Inequalities for the Wasserstein mean of positive definite matrices* (2019)

## Abstract

In their study of matrix means associated with the Bures–Wasserstein distance (\emph{Linear Algebra and its Applications}, 2019; DOI: \nolinkurl{10.1016/j.laa.2018.03.017}; arXiv:1803.03357v1), Bhatia, Jain, and Lim conjectured that for any positive weights $w_1, \dots, w_m > 0$ ($\sum_{j=1}^m w_j = 1$) and any $n \times n$ complex Hermitian positive definite matrices $A_1, \dots, A_m \succ 0$, the eigenvalues of the $p = 1/2$ matrix power mean $Q_{1/2}(w; A_1, \dots, A_m) := (\sum_{j=1}^m w_j A_j^{1/2})^2$ are weakly majorized by those of the weighted Bures–Wasserstein barycenter $\Omega(w; A_1, \dots, A_m)$, equivalently $|||Q_{1/2}(w; A_1, \dots, A_m)||| \le |||\Omega(w; A_1, \dots, A_m)|||$ for every unitarily invariant norm. We prove this conjecture in full generality for all $m \ge 2$, $n \ge 2$, weights $w$, and $A_j \succ 0$, and characterize all equality cases. Our proof decouples the comparison at the dual Wasserstein operator $\widetilde{\Omega} := \sum_{j=1}^m w_j (A_j^{1/2} \Omega A_j^{1/2})^{1/2}$: an explicit Hermitian sum-of-squares identity yields the Loewner bound $0 \prec Q_{1/2} \preceq \widetilde{\Omega}$, while diagonalizing the whitened roots $K_j := D_j^{-1/2} A_j^{1/2} D_j^{-1/2}$ ($D_j := \Omega^{-1/2}(\Omega^{1/2} A_j \Omega^{1/2})^{1/2}\Omega^{-1/2}$) constructs a rank-$1$ Parseval tight frame whose self-adjoint Holevo entanglement-breaking channel $\Psi$ is unital, trace-preserving, and maps $\Omega$ onto $\widetilde{\Omega}$. An explicit doubly stochastic coupling matrix and Abel's pivot summation identity then yield $\lambda(\widetilde{\Omega}) \prec \lambda(\Omega)$ and a two-part nonnegative Ky Fan deficit formula valid across arbitrary degenerate eigenspaces. The universal weak majorization inequality across all $m \ge 2$, $n \ge 2$, $k \le n$ is formally machine-checked in Lean 4.36.0 with Mathlib (zero \nolinkurl{sorry}, standard axioms only), and a standalone Python suite independently verifies all lemmas, equality conditions, and exact rational interval witnesses.

## Independent Verification

### Exact Rational Verification (Python 3)

```bash
python3 verify_proof.py
```

### Formal Machine-Checked Proof (Lean 4 + Mathlib)

```bash
lake exe cache get && lake build
```

Formalized modules: `VerifyResult.lean`.

## Files

- `README.md`
- `VerifyResult.lean`
- `lake-manifest.json`
- `lakefile.toml`
- `lean-toolchain`
- `main.pdf`
- `main.tex`
- `refs.bib`
- `verify_proof.py`

## Build PDF

Upload `main.tex` and `refs.bib` to Overleaf, or compile locally:

```bash
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

## Author

- **yinghuochong** (`yinghuochongyyy@gmail.com`)
