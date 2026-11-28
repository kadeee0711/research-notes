# Proof of the Audenaert–Kittaneh Multi-Matrix Trace Inequality with Sharp Universal Constant $c = 1$

- **Outcome**: Formal Proof
- **Target / Primary Source**: [arXiv:1201.5232](https://arxiv.org/abs/1201.5232) (`arXiv:1201.5232v3`), Section 8.3, eq. (47) (Universal Constant c = 1)
- **Target Paper**: Koenraad M. R. Audenaert and Fuad Kittaneh, *Problems and conjectures in matrix and operator inequalities* (2017)

## Abstract

In Section 8.3, equation (47) of their survey on open problems in matrix and operator inequalities (*Banach Center Publications* **112**, 2017, pp. 15–31; arXiv:1201.5232v3), Audenaert and Kittaneh conjectured that for every integer $m \ge 3$ and any $m$ positive semidefinite matrices $A_1, \dots, A_m \in M_d(\mathbb{C})$, $$ \sum_{j=1}^m \operatorname{Tr}(A_j) - \operatorname{Tr}\!\sqrt{\sum_{j=1}^m A_j^2} \;\le\; c \sum_{1 \le j < k \le m} \Bigl(\operatorname{Tr}(A_j + A_k) - \|A_j - A_k\|_1\Bigr) $$ holds with a universal constant $c > 0$ independent of $m$ and $d$, and explicitly conjectured $c = 1$. We prove this inequality in full generality for all $m \ge 2$, $d \ge 1$, and all positive semidefinite complex matrices $A_1, \dots, A_m \in M_d(\mathbb{C})$ with the conjectured constant $c = 1$. The proof is purely algebraic, requiring neither operator calculus nor semidefinite programming duality: we introduce the pairwise spectral harmonic-mean overlap functional $Q(A_1, \dots, A_m)$, combine the pairwise Helstrom harmonic-mean bound $Q \le R$ with a spectral rank-$1$ Gram reduction, and establish an exact weighted Lyapunov sum-of-squares identity on the Gram matrix showing $L \le Q$. We further prove on paper that equality holds if and only if $A_j A_k = 0$ for all $j < k$, and that $c = 1$ is asymptotically sharp across dimension and cardinality via the regular $d$-simplex ($m = d + 1$), which achieves $L / R = \bigl(d + \sqrt{d^2 - 1}\bigr) / \bigl((d + 1) + \sqrt{d(d + 1)}\bigr) = 1 - \frac{3}{4d} + O(d^{-2}) \to 1$ as $d \to \infty$. The universal inequality $L \le R$ ($c = 1$) for all $m \ge 3$ and $d \ge 2$ is formally machine-checked in Lean 4.36.0 with Mathlib (zero `sorry`, standard axioms only), and all identities, equality cases, and sharpness witnesses are independently verified by a standalone Python suite.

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
