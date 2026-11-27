# Multiplicativity of the Maximal Output Schatten $3$-Norm for Two-Qubit Physical Quantum Channels

- **Outcome**: Formal Proof
- **Target / Primary Source**: [arXiv:quant-ph/0512185](https://arxiv.org/abs/quant-ph/0512185)
- **Target Paper**: Christopher King and Nilufer Koldan, *New multiplicativity results for qubit maps* (2006)

## Abstract

We prove that the maximal output Schatten $3$-norm is multiplicative for every pair of physical completely positive trace-preserving (CPTP) qubit channels $\Phi, \Omega : M_2(\mathbb{C}) \to M_2(\mathbb{C})$: \[ \nu_3(\Phi \otimes \Omega) = \nu_3(\Phi)\,\nu_3(\Omega), \] or equivalently, \[ \max_{\rho_{AB} \in D(\mathbb{C}^2 \otimes \mathbb{C}^2)} \Tr\!\big(((\Phi \otimes \Omega)(\rho_{AB}))^3\big) \le \nu_3(\Phi)^3 \nu_3(\Omega)^3. \] This resolves the cubic $p = 3$ case of the $2 < p < 4$ gap left open by King and Koldan (2006) on the two-qubit ($d_A = d_B = 2$) physical CPTP slice, covering all Choi ranks $1, 2, 3, 4$ and both unital and non-unital channels (the unital case having been settled for all $p \ge 1$ by King in 2002). Unlike King and Koldan's results for $p = 2$ and $p \ge 4$, which allow an arbitrary finite-dimensional completely positive partner $\Omega$ and a positive trace-preserving qubit map $\Phi$, our argument is strictly scoped to $d_A = d_B = 2$ CPTP pairs at $p = 3$ and relies essentially on complete positivity and the $2 \times 2$ block structure. The proof combines polynomial cubic trace convexity, an $SU(2)$ Schmidt gauge reduction, an exact cancellation of both non-unital Bloch shifts in the off-diagonal output block $M_{01}$, a zero-division $2 \times 2$ block-Schatten sum-of-squares bound, and a constructive $2 \times 2$ Cholesky six-chord decomposition on the Bloch sphere. The main two-qubit CPTP multiplicativity theorem is formally machine-checked in Lean 4.36.0 with Mathlib (zero \nolinkurl{sorry}, standard axioms only), while a strict-inequality characterization in the non-unital regime and an unconditional rational $S$-lemma certificate corollary are established on paper and cross-checked by an accompanying exact rational Python verification suite.

## Independent Verification

### Exact Rational Verification (Python 3)

```bash
python3 verify_proof.py
```

### Formal Machine-Checked Proof (Lean 4 + Mathlib)

```bash
lake exe cache get && lake build
```

Formalized modules: `proof.lean`, `verifier.lean`.

## Files

- `README.md`
- `main.pdf`
- `main.tex`
- `proof.lean`
- `refs.bib`
- `verifier.lean`
- `verify_proof.py`

## Build PDF

Upload `main.tex` and `refs.bib` to Overleaf, or compile locally with `tectonic` (or `pdflatex`):

```bash
tectonic main.tex
# or: pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

## Author

- **yinghuochong** (`yinghuochongyyy@gmail.com`)
