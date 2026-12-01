# Research Notes & Conjecture Resolutions

Verified mathematical and physics conjecture resolutions, counterexamples, and machine-checked proofs.
Every entry in this repository includes standalone exact verification scripts (and/or Lean 4 certificates) and LaTeX source.

## Index

| Date | Domain | Title | Target / Source | Outcome | Verification |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 2026-12-01 | `quantum-information` | [Proof of the Bhatia--Jain--Lim Weak Majorization Conjecture for the Matrix Wasserstein Mean](./quantum-information/2026-12-bhatia-jain-lim-wasserstein-qhalf/) | Rajendra Bhatia and Tanvi Jain and Yongdo Lim, [arXiv:1803.03357](https://arxiv.org/abs/1803.03357) (`arXiv:1803.03357v1`, Conjecture 1) | Formal Proof | `verify_proof.py`, `VerifyResult.lean` |
| 2026-11-28 | `quantum-information` | [Proof of the Audenaert–Kittaneh Multi-Matrix Trace Inequality with Sharp Universal Constant $c = 1$](./quantum-information/2026-11-audenaert-kittaneh-qht-trace/) | Koenraad M. R. Audenaert and Fuad Kittaneh, [arXiv:1201.5232](https://arxiv.org/abs/1201.5232) (`arXiv:1201.5232v3`, Section 8.3, eq. (47) (Universal Constant c = 1)) | Formal Proof | `verify_proof.py`, `VerifyResult.lean` |
| 2026-11-27 | `quantum-information` | [A Rank-3 Counterexample in Dimension 10 to the Pentagon Measurement-Order Contextuality Conjecture](./quantum-information/2026-11-wu-kcbs-pentagon-counterexample/) | Shengjun Wu, [arXiv:2611.24604](https://arxiv.org/abs/2611.24604) (`arXiv:2611.24604v1`, Conjecture 2 (KCBS Pentagon Bound)) | Counterexample | `verify_counterexample.py`, `VerifyCounterexample.lean` |
| 2026-11-27 | `quantum-information` | [Multiplicativity of the Maximal Output Schatten $3$-Norm for Two-Qubit Physical Quantum Channels](./quantum-information/2026-11-king-koldan-qubit-p3-multiplicativity/) | Christopher King and Nilufer Koldan, [arXiv:quant-ph/0512185](https://arxiv.org/abs/quant-ph/0512185) (Open 2 < p < 4 Gap (p = 3, Two-Qubit CPTP Slice)) | Formal Proof | `verify_proof.py`, `proof.lean`, `verifier.lean` |

## By Domain

### `quantum-information`

- **2026-12-01** — [Proof of the Bhatia--Jain--Lim Weak Majorization Conjecture for the Matrix Wasserstein Mean](./quantum-information/2026-12-bhatia-jain-lim-wasserstein-qhalf/) (Formal Proof; target: Rajendra Bhatia and Tanvi Jain and Yongdo Lim, [arXiv:1803.03357](https://arxiv.org/abs/1803.03357) (`arXiv:1803.03357v1`, Conjecture 1)) — *Inequalities for the Wasserstein mean of positive definite matrices*
- **2026-11-28** — [Proof of the Audenaert–Kittaneh Multi-Matrix Trace Inequality with Sharp Universal Constant $c = 1$](./quantum-information/2026-11-audenaert-kittaneh-qht-trace/) (Formal Proof; target: Koenraad M. R. Audenaert and Fuad Kittaneh, [arXiv:1201.5232](https://arxiv.org/abs/1201.5232) (`arXiv:1201.5232v3`, Section 8.3, eq. (47) (Universal Constant c = 1))) — *Problems and conjectures in matrix and operator inequalities*
- **2026-11-27** — [A Rank-3 Counterexample in Dimension 10 to the Pentagon Measurement-Order Contextuality Conjecture](./quantum-information/2026-11-wu-kcbs-pentagon-counterexample/) (Counterexample; target: Shengjun Wu, [arXiv:2611.24604](https://arxiv.org/abs/2611.24604) (`arXiv:2611.24604v1`, Conjecture 2 (KCBS Pentagon Bound))) — *Measurement-order dependence bounds uncertainty, contextuality, steering, and Bell nonlocality*
- **2026-11-27** — [Multiplicativity of the Maximal Output Schatten $3$-Norm for Two-Qubit Physical Quantum Channels](./quantum-information/2026-11-king-koldan-qubit-p3-multiplicativity/) (Formal Proof; target: Christopher King and Nilufer Koldan, [arXiv:quant-ph/0512185](https://arxiv.org/abs/quant-ph/0512185) (Open 2 < p < 4 Gap (p = 3, Two-Qubit CPTP Slice))) — *New multiplicativity results for qubit maps*

## Maintainer

- **yinghuochong** (`yinghuochongyyy@gmail.com`)
