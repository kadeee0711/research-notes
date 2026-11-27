import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Formal Lean 4 Counterexample to Wu (2026) Conjecture 2 (`conj:kcbs`)

Machine-checked disproof in dimension `d = 10` with five rank-`3` real symmetric
orthogonal projectors `P₀, P₁, P₂, P₃, P₄` over `ℂ^10` satisfying `Pᵢ Pᵢ₊₁ = 0`.
Uses pure-kernel integer certificates (`decide`) lifted via Mathlib spectral theory
and C*-operator norm bounds (`Matrix.Norms.L2Operator`).
-/

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Largest eigenvalue of a Hermitian matrix on a nonempty finite index type. -/
noncomputable def lambdaMax {d : ℕ} [NeZero d] (S : Matrix (Fin d) (Fin d) ℂ)
    (hS : S.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues

/-- Wu (2026, arXiv:2611.24604v1), Conjecture 2 (`conj:kcbs`, Pentagon Bound). -/
def WuPentagonBound : Prop :=
  ∀ (d : ℕ) [NeZero d] (P : Fin 5 → Matrix (Fin d) (Fin d) ℂ),
    (∀ i, (P i).IsHermitian) →
    (∀ i, P i * P i = P i) →
    (∀ i, P i * P (i + 1) = 0) →
    ∀ (hS : (∑ i : Fin 5, P i).IsHermitian),
      lambdaMax (∑ i : Fin 5, P i) hS - 2 ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 =>
          ‖P i * P (i + 2) - P (i + 2) * P i‖ *
          ‖P (i + 1) * P (i + 3) - P (i + 3) * P (i + 1)‖)

namespace WuKcbsCounterexample

/-! ### Abstract Spectral, PSD, and Operator-Norm Bridge Lemmas -/

/-- Rayleigh-Ritz lower bound for the largest eigenvalue of a Hermitian matrix. -/
lemma rayleigh_le_lambdaMax {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℂ}
    (hS : S.IsHermitian) (x : Fin d → ℂ) :
    (star x ⬝ᵥ (S *ᵥ x)).re ≤ lambdaMax S hS * (star x ⬝ᵥ x).re := by
  set lam : ℝ := lambdaMax S hS
  set U : Matrix (Fin d) (Fin d) ℂ := hS.eigenvectorUnitary.1
  have hle : ∀ i : Fin d, hS.eigenvalues i ≤ lam := fun i =>
    Finset.le_sup' hS.eigenvalues (Finset.mem_univ i)
  have hdiag : (diagonal (Complex.ofReal ∘ fun i : Fin d => lam - hS.eigenvalues i)).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    simp only [Function.comp_apply]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hle i))
  have hconj : ((lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - S).PosSemidef := by
    have hspec : S = U * diagonal (Complex.ofReal ∘ hS.eigenvalues) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hS.spectral_theorem
    have h1 : (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        U * diagonal (fun _ : Fin d => (lam : ℂ)) * star U := by
      have hU : U * star U = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
      have hdiag1 : diagonal (fun _ : Fin d => (lam : ℂ)) = (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
    have hEq : (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - S =
        U * diagonal (Complex.ofReal ∘ fun i : Fin d => lam - hS.eigenvalues i) * star U := by
      have hd_sub : diagonal (fun _ : Fin d => (lam : ℂ)) - diagonal (Complex.ofReal ∘ hS.eigenvalues) =
          diagonal (Complex.ofReal ∘ fun i : Fin d => lam - hS.eigenvalues i) := by
        ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_sub]
      calc (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - S
          = U * diagonal (fun _ : Fin d => (lam : ℂ)) * star U -
              U * diagonal (Complex.ofReal ∘ hS.eigenvalues) * star U := by
            nth_rw 1 [h1]
            nth_rw 1 [hspec]
        _ = U * (diagonal (fun _ : Fin d => (lam : ℂ)) -
              diagonal (Complex.ofReal ∘ hS.eigenvalues)) * star U := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U * diagonal (Complex.ofReal ∘ fun i : Fin d => lam - hS.eigenvalues i) * star U := by
            rw [hd_sub]
    rw [hEq]
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hdiag.mul_mul_conjTranspose_same U
  have hnonneg : 0 ≤ (star x ⬝ᵥ (((lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - S) *ᵥ x)).re :=
    hconj.re_dotProduct_nonneg x
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hnonneg
  linarith

/-- A real symmetric diagonally dominant matrix has nonnegative quadratic form on `ℂ^n`. -/
lemma re_dotProduct_nonneg_of_diagDom {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (hsym : Eᵀ = E) (hdd : ∀ i : Fin n, ∑ j : Fin n, |E i j| ≤ 2 * E i i) (x : Fin n → ℂ) :
    0 ≤ (star x ⬝ᵥ ((E.map Complex.ofReal) *ᵥ x)).re := by
  have hsym' : ∀ i j, E j i = E i j := fun i j => congr_fun (congr_fun hsym i) j
  have hdiag_nonneg : ∀ i, 0 ≤ E i i := fun i => by
    have h0 : 0 ≤ ∑ j : Fin n, |E i j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith [hdd i]
  have hterm : ∀ i j : Fin n,
      (if i = j then 2 * E i i * ‖x i‖ ^ 2 else 0) - |E i j| * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2
      ≤ E i j * (star (x i) * x j).re := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hre : (star (x i) * x i).re = ‖x i‖ ^ 2 := by
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp only [ite_true, hre, abs_of_nonneg (hdiag_nonneg i)]
      ring_nf; linarith
    · simp only [hij, ite_false, zero_sub]
      have habs : |(star (x i) * x j).re| ≤ ‖x i‖ * ‖x j‖ := by
        simpa [norm_mul, norm_star] using Complex.abs_re_le_norm (star (x i) * x j)
      have h1 : -(‖x i‖ * ‖x j‖) ≤ (star (x i) * x j).re := neg_le_of_abs_le habs
      have h2 : (star (x i) * x j).re ≤ ‖x i‖ * ‖x j‖ := le_of_abs_le habs
      have h3 : -(|E i j| * (‖x i‖ * ‖x j‖)) ≤ E i j * (star (x i) * x j).re := by
        rcases le_total 0 (E i j) with hpos | hneg
        · rw [abs_of_nonneg hpos]; nlinarith
        · rw [abs_of_nonpos hneg]; nlinarith
      have h4 : ‖x i‖ * ‖x j‖ ≤ (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
      have h5 : |E i j| * (‖x i‖ * ‖x j‖) ≤ |E i j| * ((‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      linarith
  have hsum_eq : (star x ⬝ᵥ ((E.map Complex.ofReal) *ᵥ x)).re =
      ∑ i : Fin n, ∑ j : Fin n, E i j * (star (x i) * x j).re := by
    simp only [dotProduct, mulVec, map_apply, Complex.re_sum, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmul : star (x i) * ((E i j : ℂ) * x j) = (E i j : ℂ) * (star (x i) * x j) := by ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hsum_eq]
  have hge := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm i j
  have hcalc : (∑ i : Fin n, ∑ j : Fin n,
      ((if i = j then 2 * E i i * ‖x i‖ ^ 2 else 0) - |E i j| * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2))
      = ∑ i : Fin n, (2 * E i i - ∑ j : Fin n, |E i j|) * ‖x i‖ ^ 2 := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hsplit : ∀ i j : Fin n,
        |E i j| * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2 =
          (|E i j| * ‖x i‖ ^ 2) / 2 + (|E i j| * ‖x j‖ ^ 2) / 2 := fun i j => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, |E i j| * ‖x j‖ ^ 2 / 2) =
        ∑ i : Fin n, ∑ j : Fin n, |E i j| * ‖x i‖ ^ 2 / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym' i j]
    rw [hswap, ← Finset.sum_add_distrib]
    have hcombine : ∀ i : Fin n,
        (∑ j : Fin n, |E i j| * ‖x i‖ ^ 2 / 2) + (∑ j : Fin n, |E i j| * ‖x i‖ ^ 2 / 2) =
        (∑ j : Fin n, |E i j|) * ‖x i‖ ^ 2 := fun i => by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hcombine, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpos : 0 ≤ ∑ i : Fin n, (2 * E i i - ∑ j : Fin n, |E i j|) * ‖x i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hdd i)) (sq_nonneg _)
  linarith

/-- Skew-Hermitian L2 operator norm bound via Cholesky + diagonally dominant decomposition. -/
lemma l2_opNorm_le_of_cholesky_diagDom {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℂ} (hskew : Kᴴ = -K)
    {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (R E : Matrix (Fin n) (Fin n) ℝ)
    (hEsym : Eᵀ = E) (hEdd : ∀ i : Fin n, ∑ j : Fin n, |E i j| ≤ 2 * E i i)
    (hcert : (t ^ 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + K * K =
      (R * Rᵀ).map Complex.ofReal + (c : ℂ) • (E.map Complex.ofReal)) :
    ‖K‖ ≤ t := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun x => ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) K x‖ ^ 2 ≤ (t * ‖x‖) ^ 2 := by
    set xv : Fin n → ℂ := WithLp.ofLp x
    have hKx_norm : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) K x‖ ^ 2 =
        (star xv ⬝ᵥ (-(K * K) *ᵥ xv)).re := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : Fin n, ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) K x) i‖ ^ 2 =
          (star (K *ᵥ xv) ⬝ᵥ (K *ᵥ xv)).re := by
        simp only [dotProduct, Complex.re_sum, Matrix.ofLp_toEuclideanCLM, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ‖(K *ᵥ xv) i‖ ^ 2 = (star ((K *ᵥ xv) i) * (K *ᵥ xv) i).re
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hskew,
        Matrix.neg_mul, Matrix.dotProduct_mulVec]
    have hx_norm : ‖x‖ ^ 2 = (star xv ⬝ᵥ xv).re := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Complex.re_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖xv i‖ ^ 2 = (star (xv i) * xv i).re
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hR : 0 ≤ (star xv ⬝ᵥ (((R * Rᵀ).map Complex.ofReal) *ᵥ xv)).re := by
      have hmap : (R * Rᵀ).map Complex.ofReal =
          (R.map Complex.ofReal) * (R.map Complex.ofReal)ᴴ := by
        ext i j
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hmap]
      exact (Matrix.posSemidef_self_mul_conjTranspose (R.map Complex.ofReal)).re_dotProduct_nonneg xv
    have hE : 0 ≤ (star xv ⬝ᵥ ((E.map Complex.ofReal) *ᵥ xv)).re :=
      re_dotProduct_nonneg_of_diagDom E hEsym hEdd xv
    have hdiff : (t * ‖x‖) ^ 2 - ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) K x‖ ^ 2 =
        (star xv ⬝ᵥ (((t ^ 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + K * K) *ᵥ xv)).re := by
      rw [mul_pow, hx_norm, hKx_norm]
      simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, neg_mulVec, dotProduct_neg, Complex.neg_re]
      have htsq_re : ((t ^ 2 : ℂ)).re = t ^ 2 := by norm_cast
      have htsq_im : ((t ^ 2 : ℂ)).im = 0 := by norm_cast
      rw [htsq_re, htsq_im]
      ring
    rw [hcert] at hdiff
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hdiff
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).mp hsq

/-- Rank of a Hermitian idempotent matrix equals its integer trace. -/
lemma rank_eq_of_isHermitian_idempotent {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hH : P.IsHermitian) (hidem : P * P = P) {k : ℕ} (htr : P.trace = (k : ℂ)) :
    P.rank = k := by
  have heig01 : ∀ i : Fin n, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    set v : Fin n → ℂ := ⇑(hH.eigenvectorBasis i)
    have hv : P *ᵥ v = (hH.eigenvalues i : ℝ) • v := hH.mulVec_eigenvectorBasis i
    have hv_ne : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
    have h2 : (P * P) *ᵥ v = ((hH.eigenvalues i : ℝ) * (hH.eigenvalues i : ℝ)) • v := by
      rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul]
    rw [hidem, hv] at h2
    have hsub : ((hH.eigenvalues i : ℝ) * (hH.eigenvalues i : ℝ) - hH.eigenvalues i) • v = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact h2.symm
    have hscalar : (hH.eigenvalues i) * (hH.eigenvalues i) - hH.eigenvalues i = 0 := by
      rcases smul_eq_zero.mp hsub with hs | hv0
      · exact hs
      · exact absurd hv0 hv_ne
    have hfac : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum : (∑ i : Fin n, hH.eigenvalues i) =
      (Fintype.card {i : Fin n // hH.eigenvalues i ≠ 0} : ℝ) := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases heig01 i with h0 | h1
    · simp [h0]
    · simp [h1]
  have htr' := hH.trace_eq_sum_eigenvalues
  rw [htr] at htr'
  have htr_re := congr_arg Complex.re htr'
  simp only [Complex.natCast_re, Complex.re_sum] at htr_re
  have hnat : (k : ℝ) = (Fintype.card {i : Fin n // hH.eigenvalues i ≠ 0} : ℝ) := by
    simpa [hsum] using htr_re
  have hrank := hH.rank_eq_card_non_zero_eigs
  exact hrank.trans (Nat.cast_injective (R := ℝ) hnat.symm)

/-! ### Exact Integer-Lattice Helpers and Counterexample Data -/

def get10 (m : List (List Int)) (i j : Fin 10) : Int :=
  (m.getD i.1 []).getD j.1 0

def getV10 (v : List Int) (i : Fin 10) : Int :=
  v.getD i.1 0

def sum10 (f : Fin 10 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9

def mul10 (a b : Fin 10 → Fin 10 → Int) (i j : Fin 10) : Int :=
  sum10 (fun k => a i k * b k j)

def comm10 (a b : Fin 10 → Fin 10 → Int) (i j : Fin 10) : Int :=
  mul10 a b i j - mul10 b a i j

def quad10 (a : Fin 10 → Fin 10 → Int) (v : Fin 10 → Int) : Int :=
  sum10 (fun i => v i * sum10 (fun j => a i j * v j))

lemma sum10_eq_sum (f : Fin 10 → Int) : (∑ k : Fin 10, f k) = sum10 f := by
  simp [sum10, Fin.sum_univ_succ, add_assoc]

lemma sum10_cast_eq_sum {R : Type*} [AddCommMonoid R] (g : Int →+ R) (f : Fin 10 → Int) :
    (∑ k : Fin 10, g (f k)) = g (sum10 f) := by
  simp [sum10, Fin.sum_univ_succ, add_assoc]

def d0 : Int := 1
def d1 : Int := 1
def d2 : Int := 231007345
def d3 : Int := 52113247544206186857
def d4 : Int := 249409955

def A0_raw : List (List Int) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def A1_raw : List (List Int) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def A2_raw : List (List Int) := [
  [83854620, 48883495, 54399130, 0, 0, 0, 12585865, 14197090, 2482525, 81390725],
  [48883495, 73687470, 67453010, 0, 0, 0, -67351690, -192790, -4881955, 9637330],
  [54399130, 67453010, 77082144, 0, 0, 0, -42280174, -13151844, 46977576, 13719834],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [12585865, -67351690, -42280174, 0, 0, 0, 130831629, 6138389, 42958589, 68853211],
  [14197090, -192790, -13151844, 0, 0, 0, 6138389, 22132119, -56733426, 31494831],
  [2482525, -4881955, 46977576, 0, 0, 0, 42958589, -56733426, 188572704, -26476479],
  [81390725, 9637330, 13719834, 0, 0, 0, 68853211, 31494831, -26476479, 116861349]
]
def A3_raw : List (List Int) := [
  [15854765881233970701, -13812120884253767166, 4779770832870340950, 14138305961095028514, 2167275035852841462, 282595259845449321, -347778293577489936, 3663050080807813941, -2225675342880044559, -11751071970679742169],
  [-13812120884253767166, 32162829290544248856, -11030260538246882310, -2762322867841634256, 1607770857003139452, 8408924454716677686, 13738963833348449724, 7161725100495717486, 2623133761256526966, -1168304800173653394],
  [4779770832870340950, -11030260538246882310, 6094093395957965865, -2543659520127005856, -6007952282808896358, -8289368607859206774, -2814708845135979036, 3197364610500603396, -611218038090963744, -2476595747550951684],
  [14138305961095028514, -2762322867841634256, -2543659520127005856, 22586400650570553301, 11985467097461227811, 12682133052168121199, 3192297543858413697, -451842236142873804, -2109877746791727030, -11557613838467066271],
  [2167275035852841462, 1607770857003139452, -6007952282808896358, 11985467097461227811, 13844983342281868537, 14373131674132026529, -2146674461194536441, -11010848346259653600, -879103374182959278, 3096422228327220699],
  [282595259845449321, 8408924454716677686, -8289368607859206774, 12682133052168121199, 14373131674132026529, 16448557049539738126, 1375996255340302533, -8679565747334322261, -433269315098693715, 1513218867669007746],
  [-347778293577489936, 13738963833348449724, -2814708845135979036, 3192297543858413697, -2146674461194536441, 1375996255340302533, 10493631870659654913, 11388122588165376690, 743077721853566064, -9643880002816784277],
  [3663050080807813941, 7161725100495717486, 3197364610500603396, -451842236142873804, -11010848346259653600, -8679565747334322261, 11388122588165376690, 19858440614224029237, 551064717214190613, -15454060065291016071],
  [-2225675342880044559, 2623133761256526966, -611218038090963744, -2109877746791727030, -879103374182959278, -433269315098693715, 743077721853566064, 551064717214190613, 372875240320799769, 903708378890446815],
  [-11751071970679742169, -1168304800173653394, -2476595747550951684, -11557613838467066271, 3096422228327220699, 1513218867669007746, -9643880002816784277, -15454060065291016071, 903708378890446815, 18623165297285731266]
]
def A4_raw : List (List Int) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 71784841, -69393782, 13305150, 5038412, 30205339, 3370416, 82517627],
  [0, 0, 0, -69393782, 160548489, -46029005, -37676974, 67491682, -23496377, -28383914],
  [0, 0, 0, 13305150, -46029005, 20139605, -1370760, -22135620, 42224165, -6853700],
  [0, 0, 0, 5038412, -37676974, -1370760, 44811609, -47354757, -73960078, -2999331],
  [0, 0, 0, 30205339, 67491682, -22135620, -47354757, 120063966, 18824344, 83519388],
  [0, 0, 0, 3370416, -23496377, 42224165, -73960078, 18824344, 205181581, -30067908],
  [0, 0, 0, 82517627, -28383914, -6853700, -2999331, 83519388, -30067908, 125699774]
]

def A0 : Fin 10 → Fin 10 → Int := get10 A0_raw
def A1 : Fin 10 → Fin 10 → Int := get10 A1_raw
def A2 : Fin 10 → Fin 10 → Int := get10 A2_raw
def A3 : Fin 10 → Fin 10 → Int := get10 A3_raw
def A4 : Fin 10 → Fin 10 → Int := get10 A4_raw

def dVec : Fin 5 → Int
  | 0 => d0
  | 1 => d1
  | 2 => d2
  | 3 => d3
  | 4 => d4

def AVec : Fin 5 → Fin 10 → Fin 10 → Int
  | 0 => A0
  | 1 => A1
  | 2 => A2
  | 3 => A3
  | 4 => A4

def v_raw : List Int := [75, -13, 19, 76, -13, 12, 13, 20, -20, 36]
def vVec : Fin 10 → Int := getV10 v_raw

def qVec : Fin 5 → Int
  | 0 => 6155
  | 1 => 6089
  | 2 => 1433051282771
  | 3 => 326866445363843798215750
  | 4 => 1578342630030

def Qchol : Int := 100000

def C0_raw : List (List Int) := [
  [9412, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1556, 22895, 0, 0, 0, 0, 0, 0, 0, 0],
  [-10243, -21837, 761, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 37397, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 37397, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 37397, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 13559, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -10334, 34951, 0, 0],
  [0, 0, 0, 0, 0, 0, 22475, 9764, 19466, 0],
  [0, 0, 0, 0, 0, 0, 2830, -4381, -8767, 665]
]
def C1_raw : List (List Int) := [
  [24194, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5052, 31867, 0, 0, 0, 0, 0, 0, 0, 0],
  [7811, 7120, 28593, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 2125, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -9829, 24107, 0, 0, 0, 0, 0],
  [0, 0, 0, 11104, -20159, 1470, 0, 0, 0, 0],
  [-6220, 1067, 2287, 0, 0, 0, 35107, 0, 0, 0],
  [4977, 9546, -21670, 0, 0, 0, 928, 5301, 0, 0],
  [4848, -858, -2945, 0, 0, 0, 1648, -25333, 25332, 0],
  [23782, -9505, -3905, 0, 0, 0, 9105, 6405, -2569, 1299]
]
def C2_raw : List (List Int) := [
  [24915, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-4711, 35102, 0, 0, 0, 0, 0, 0, 0, 0],
  [1479, -5292, 28432, 0, 0, 0, 0, 0, 0, 0],
  [18346, 2438, -7743, 16725, 0, 0, 0, 0, 0, 0],
  [668, -932, -7458, 7521, 28030, 0, 0, 0, 0, 0],
  [-9700, 23, 11350, 27581, 5561, 6171, 0, 0, 0, 0],
  [-9112, -1800, -8590, 11363, -13190, -5544, 17341, 0, 0, 0],
  [-957, 1798, 8574, -5172, 8591, -20402, 18507, 4402, 0, 0],
  [-3300, -1463, -7484, -3714, 4850, -3541, 3236, 803, 2836, 0],
  [-12793, -3397, -3675, -6001, 6114, 9452, -11855, -1247, 4322, 1644]
]
def C3_raw : List (List Int) := [
  [2760, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5132, 9961, 0, 0, 0, 0, 0, 0, 0, 0],
  [10901, 26478, 4165, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 23449, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -6514, 33699, 0, 0, 0, 0, 0],
  [0, 0, 0, -291, -7042, 27829, 0, 0, 0, 0],
  [0, 0, 0, 5607, -3095, -19085, 14418, 0, 0, 0],
  [0, 0, 0, -3749, -751, -4828, -27599, 16195, 0, 0],
  [0, 0, 0, 5835, 793, -3244, -16234, -29219, 11418, 0],
  [0, 0, 0, 24593, 6116, 828, -5881, 9691, -4254, 3496]
]
def C4_raw : List (List Int) := [
  [36446, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 36446, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 36446, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 9005, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 10222, 6713, 0, 0, 0, 0, 0],
  [0, 0, 0, 19615, 23771, 2292, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 33101, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 11463, 15466, 0, 0],
  [0, 0, 0, 0, 0, 0, -4101, 28181, 11838, 0],
  [0, 0, 0, 0, 0, 0, -7258, -2193, -6198, 833]
]

def C0 : Fin 10 → Fin 10 → Int := get10 C0_raw
def C1 : Fin 10 → Fin 10 → Int := get10 C1_raw
def C2 : Fin 10 → Fin 10 → Int := get10 C2_raw
def C3 : Fin 10 → Fin 10 → Int := get10 C3_raw
def C4 : Fin 10 → Fin 10 → Int := get10 C4_raw

def tNum : Fin 5 → Int
  | 0 => 187
  | 1 => 183
  | 2 => 149
  | 3 => 183
  | 4 => 729

def tDen : Fin 5 → Int
  | 0 => 500
  | 1 => 500
  | 2 => 400
  | 3 => 500
  | 4 => 2000

def errInt (dA dB tN tD : Int) (A B C : Fin 10 → Fin 10 → Int) (i j : Fin 10) : Int :=
  let K := comm10 A B
  let Ksq := mul10 K K
  let CC := sum10 (fun k => C i k * C j k)
  (if i = j then (tN * dA * dB * Qchol) ^ 2 else 0)
  + (tD * Qchol) ^ 2 * Ksq i j
  - (tD * dA * dB) ^ 2 * CC

/-! ### Generic Matrix Construction and Bridge Lemmas -/

noncomputable def projMat (d : Int) (A : Fin 10 → Fin 10 → Int) : Matrix (Fin 10) (Fin 10) ℂ :=
  ((1 : ℂ) / (d : ℂ)) • Matrix.of (fun i j => (A i j : ℂ))

lemma projMat_isHermitian {d : Int} {A : Fin 10 → Fin 10 → Int}
    (hsym : ∀ i j : Fin 10, A j i = A i j) :
    (projMat d A).IsHermitian := by
  ext i j
  simp only [projMat, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, star_mul', hsym i j]
  simp

lemma projMat_idem {d : Int} (hd : d ≠ 0) {A : Fin 10 → Fin 10 → Int}
    (hidem : ∀ i j : Fin 10, mul10 A A i j = d * A i j) :
    projMat d A * projMat d A = projMat d A := by
  have hdC : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  ext i j
  simp only [projMat, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hsum : (∑ k : Fin 10, ((1 : ℂ) / (d : ℂ) * (A i k : ℂ)) * ((1 : ℂ) / (d : ℂ) * (A k j : ℂ))) =
      ((1 : ℂ) / (d : ℂ)) ^ 2 * ((mul10 A A i j : Int) : ℂ) := by
    have hmul : ∀ k : Fin 10,
        ((1 : ℂ) / (d : ℂ) * (A i k : ℂ)) * ((1 : ℂ) / (d : ℂ) * (A k j : ℂ)) =
          ((1 : ℂ) / (d : ℂ)) ^ 2 * ((A i k * A k j : Int) : ℂ) := fun k => by
      push_cast; ring
    simp_rw [hmul, ← Finset.mul_sum]
    congr 1
    exact sum10_cast_eq_sum (Int.castAddHom ℂ) (fun k => A i k * A k j)
  rw [hsum, hidem i j]
  push_cast
  field_simp [hdC]

lemma projMat_trace {d : Int} (hd : d ≠ 0) {A : Fin 10 → Fin 10 → Int}
    (htr : sum10 (fun i => A i i) = 3 * d) :
    (projMat d A).trace = (3 : ℂ) := by
  have hdC : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  simp only [projMat, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, ← Finset.mul_sum]
  have hsum : (∑ i : Fin 10, (A i i : ℂ)) = ((sum10 (fun i => A i i) : Int) : ℂ) :=
    sum10_cast_eq_sum (Int.castAddHom ℂ) (fun i => A i i)
  rw [hsum, htr]
  push_cast
  field_simp [hdC]

lemma projMat_mul_eq_zero {dA dB : Int} {A B : Fin 10 → Fin 10 → Int}
    (horth : ∀ i j : Fin 10, mul10 A B i j = 0) :
    projMat dA A * projMat dB B = 0 := by
  ext i j
  simp only [projMat, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply,
    smul_eq_mul]
  have hsum : (∑ k : Fin 10, ((1 : ℂ) / (dA : ℂ) * (A i k : ℂ)) * ((1 : ℂ) / (dB : ℂ) * (B k j : ℂ))) =
      ((1 : ℂ) / (dA : ℂ)) * ((1 : ℂ) / (dB : ℂ)) * ((mul10 A B i j : Int) : ℂ) := by
    have hmul : ∀ k : Fin 10,
        ((1 : ℂ) / (dA : ℂ) * (A i k : ℂ)) * ((1 : ℂ) / (dB : ℂ) * (B k j : ℂ)) =
          ((1 : ℂ) / (dA : ℂ)) * ((1 : ℂ) / (dB : ℂ)) * ((A i k * B k j : Int) : ℂ) := fun k => by
      push_cast; ring
    simp_rw [hmul, ← Finset.mul_sum]
    congr 1
    exact sum10_cast_eq_sum (Int.castAddHom ℂ) (fun k => A i k * B k j)
  rw [hsum, horth i j]
  simp

lemma projMat_quad {d : Int} (hd : d ≠ 0) {A : Fin 10 → Fin 10 → Int}
    {q : Int} (hq : quad10 A vVec = q) :
    (star (fun i => (vVec i : ℂ)) ⬝ᵥ (projMat d A *ᵥ (fun i => (vVec i : ℂ)))).re =
      (q : ℝ) / (d : ℝ) := by
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hv_star : ∀ i : Fin 10, star (vVec i : ℂ) = (vVec i : ℂ) := fun i => by
    simp
  have hsum : (star (fun i => (vVec i : ℂ)) ⬝ᵥ (projMat d A *ᵥ (fun i => (vVec i : ℂ)))) =
      ((1 : ℂ) / (d : ℂ)) * ((quad10 A vVec : Int) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, projMat, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Pi.star_apply, hv_star]
    have hinner : ∀ i : Fin 10,
        (vVec i : ℂ) * (∑ j : Fin 10, ((1 : ℂ) / (d : ℂ) * (A i j : ℂ)) * (vVec j : ℂ)) =
          ((1 : ℂ) / (d : ℂ)) * ((vVec i * sum10 (fun j => A i j * vVec j) : Int) : ℂ) := by
      intro i
      have hterm : ∀ j : Fin 10,
          ((1 : ℂ) / (d : ℂ) * (A i j : ℂ)) * (vVec j : ℂ) =
            ((1 : ℂ) / (d : ℂ)) * ((A i j * vVec j : Int) : ℂ) := fun j => by
        push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsj : (∑ j : Fin 10, ((A i j * vVec j : Int) : ℂ)) =
          ((sum10 (fun j => A i j * vVec j) : Int) : ℂ) :=
        sum10_cast_eq_sum (Int.castAddHom ℂ) (fun j => A i j * vVec j)
      rw [hsj]
      push_cast; ring
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    exact sum10_cast_eq_sum (Int.castAddHom ℂ)
      (fun i => vVec i * sum10 (fun j => A i j * vVec j))
  rw [hsum, hq]
  have hre : (((1 : ℂ) / (d : ℂ)) * (q : ℂ)).re = (q : ℝ) / (d : ℝ) := by
    have : ((1 : ℂ) / (d : ℂ)) * (q : ℂ) = (((q : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  exact hre

lemma chord_norm_bound_of_int_cert
    {dA dB tN tD : Int} (hdA : dA ≠ 0) (hdB : dB ≠ 0) (htN : 0 ≤ tN) (htD : 0 < tD)
    {A B C : Fin 10 → Fin 10 → Int}
    (hAsym : ∀ i j : Fin 10, A j i = A i j)
    (hBsym : ∀ i j : Fin 10, B j i = B i j)
    (hEdd : ∀ i : Fin 10, sum10 (fun j => (Int.natAbs (errInt dA dB tN tD A B C i j) : Int)) ≤
      2 * errInt dA dB tN tD A B C i i) :
    ‖projMat dA A * projMat dB B - projMat dB B * projMat dA A‖ ≤ (tN : ℝ) / (tD : ℝ) := by
  set PA := projMat dA A
  set PB := projMat dB B
  set K := PA * PB - PB * PA
  have hPA : PA.IsHermitian := projMat_isHermitian hAsym
  have hPB : PB.IsHermitian := projMat_isHermitian hBsym
  have hskew : Kᴴ = -K := by
    simp only [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hPA.eq, hPB.eq]
    abel
  have ht : 0 ≤ (tN : ℝ) / (tD : ℝ) := by positivity
  set denom : ℝ := (tD : ℝ) * (dA : ℝ) * (dB : ℝ) * (Qchol : ℝ)
  have hQpos : (0 : ℝ) < (Qchol : ℝ) := by norm_num [Qchol]
  have hdenom_ne : denom ≠ 0 := by
    have h1 : (tD : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr htD)
    have h2 : (dA : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdA
    have h3 : (dB : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdB
    have h4 : (Qchol : ℝ) ≠ 0 := ne_of_gt hQpos
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  have hc : 0 ≤ (1 : ℝ) / (denom ^ 2) := by positivity
  let R : Matrix (Fin 10) (Fin 10) ℝ :=
    Matrix.of (fun i j => (C i j : ℝ) / (Qchol : ℝ))
  let E : Matrix (Fin 10) (Fin 10) ℝ :=
    Matrix.of (fun i j => (errInt dA dB tN tD A B C i j : ℝ))
  have hEsym : Eᵀ = E := by
    ext i j
    simp only [E, Matrix.transpose_apply, Matrix.of_apply]
    congr 1
    have hKsym : ∀ r s : Fin 10, comm10 A B s r = -comm10 A B r s := by
      intro r s
      simp only [comm10, mul10]
      have hpt1 : ∀ k, A s k * B k r = B r k * A k s := fun k => by
        rw [hAsym s k, hBsym k r, mul_comm]
      have hpt2 : ∀ k, B s k * A k r = A r k * B k s := fun k => by
        rw [hBsym s k, hAsym k r, mul_comm]
      have h1 : sum10 (fun k => A s k * B k r) = sum10 (fun k => B r k * A k s) := by
        simp only [sum10, hpt1]
      have h2 : sum10 (fun k => B s k * A k r) = sum10 (fun k => A r k * B k s) := by
        simp only [sum10, hpt2]
      omega
    have hKsq_sym : ∀ r s : Fin 10, mul10 (comm10 A B) (comm10 A B) s r =
        mul10 (comm10 A B) (comm10 A B) r s := by
      intro r s
      have hpt : ∀ k, comm10 A B s k * comm10 A B k r = comm10 A B r k * comm10 A B k s := fun k => by
        rw [hKsym s k, hKsym k r]; ring
      simp only [mul10, sum10, hpt]
    simp only [errInt, sum10]
    have hKsq_eq := hKsq_sym i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ite_false]
      rw [hKsq_eq]; ring
  have hEddR : ∀ i : Fin 10, ∑ j : Fin 10, |E i j| ≤ 2 * E i i := by
    intro i
    have habs : ∀ j : Fin 10, |E i j| = ((Int.natAbs (errInt dA dB tN tD A B C i j) : Int) : ℝ) := by
      intro j
      simp only [E, Matrix.of_apply]
      norm_cast
    simp_rw [habs]
    have hsum : (∑ j : Fin 10, ((Int.natAbs (errInt dA dB tN tD A B C i j) : Int) : ℝ)) =
        ((sum10 (fun j => (Int.natAbs (errInt dA dB tN tD A B C i j) : Int)) : Int) : ℝ) :=
      sum10_cast_eq_sum (Int.castAddHom ℝ)
        (fun j => (Int.natAbs (errInt dA dB tN tD A B C i j) : Int))
    rw [hsum]
    have hle := Int.cast_le (R := ℝ) |>.mpr (hEdd i)
    simpa [E] using hle
  have hcert : ((((tN : ℝ) / (tD : ℝ)) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 10) (Fin 10) ℂ) + K * K =
      (R * Rᵀ).map Complex.ofReal + ((1 : ℝ) / (denom ^ 2) : ℂ) • (E.map Complex.ofReal) := by
    have hK_entry : ∀ i j : Fin 10, K i j =
        ((1 : ℂ) / ((dA : ℂ) * (dB : ℂ))) * ((comm10 A B i j : Int) : ℂ) := by
      intro i j
      simp only [K, PA, PB, projMat, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      have hAB : (∑ k : Fin 10, ((1 : ℂ) / (dA : ℂ) * (A i k : ℂ)) * ((1 : ℂ) / (dB : ℂ) * (B k j : ℂ))) =
          ((1 : ℂ) / ((dA : ℂ) * (dB : ℂ))) * ((mul10 A B i j : Int) : ℂ) := by
        have ht1 : ∀ k : Fin 10,
            ((1 : ℂ) / (dA : ℂ) * (A i k : ℂ)) * ((1 : ℂ) / (dB : ℂ) * (B k j : ℂ)) =
              ((1 : ℂ) / ((dA : ℂ) * (dB : ℂ))) * ((A i k * B k j : Int) : ℂ) := fun k => by
          push_cast; ring
        simp_rw [ht1, ← Finset.mul_sum]
        congr 1
        exact sum10_cast_eq_sum (Int.castAddHom ℂ) (fun k => A i k * B k j)
      have hBA : (∑ k : Fin 10, ((1 : ℂ) / (dB : ℂ) * (B i k : ℂ)) * ((1 : ℂ) / (dA : ℂ) * (A k j : ℂ))) =
          ((1 : ℂ) / ((dA : ℂ) * (dB : ℂ))) * ((mul10 B A i j : Int) : ℂ) := by
        have ht2 : ∀ k : Fin 10,
            ((1 : ℂ) / (dB : ℂ) * (B i k : ℂ)) * ((1 : ℂ) / (dA : ℂ) * (A k j : ℂ)) =
              ((1 : ℂ) / ((dA : ℂ) * (dB : ℂ))) * ((B i k * A k j : Int) : ℂ) := fun k => by
          push_cast; ring
        simp_rw [ht2, ← Finset.mul_sum]
        congr 1
        exact sum10_cast_eq_sum (Int.castAddHom ℂ) (fun k => B i k * A k j)
      rw [hAB, hBA, ← mul_sub]
      simp only [comm10]; push_cast; ring
    ext i j
    have hKK_ij : (K * K) i j =
        ((1 : ℂ) / (((dA : ℂ) * (dB : ℂ)) ^ 2)) *
          ((mul10 (comm10 A B) (comm10 A B) i j : Int) : ℂ) := by
      simp only [Matrix.mul_apply, hK_entry]
      have ht3 : ∀ k : Fin 10,
          (((1 : ℂ) / ((dA : ℂ) * (dB : ℂ))) * ((comm10 A B i k : Int) : ℂ)) *
          (((1 : ℂ) / ((dA : ℂ) * (dB : ℂ))) * ((comm10 A B k j : Int) : ℂ)) =
            ((1 : ℂ) / (((dA : ℂ) * (dB : ℂ)) ^ 2)) * ((comm10 A B i k * comm10 A B k j : Int) : ℂ) :=
        fun k => by push_cast; ring
      simp_rw [ht3, ← Finset.mul_sum]
      congr 1
      exact sum10_cast_eq_sum (Int.castAddHom ℂ)
        (fun k => comm10 A B i k * comm10 A B k j)
    have hRR_ij : Complex.ofReal ((R * Rᵀ) i j) =
        ((1 : ℂ) / ((Qchol : ℂ) ^ 2)) * ((sum10 (fun k => C i k * C j k) : Int) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply]
      have ht4 : ∀ k : Fin 10,
          ((C i k : ℝ) / (Qchol : ℝ)) * ((C j k : ℝ) / (Qchol : ℝ)) =
            (1 / (Qchol : ℝ) ^ 2) * ((C i k * C j k : Int) : ℝ) := fun k => by
        push_cast; ring
      simp_rw [ht4, ← Finset.mul_sum]
      have hsR : (∑ k : Fin 10, ((C i k * C j k : Int) : ℝ)) =
          ((sum10 (fun k => C i k * C j k) : Int) : ℝ) :=
        sum10_cast_eq_sum (Int.castAddHom ℝ) (fun k => C i k * C j k)
      rw [hsR]
      push_cast; ring
    have hdAC : (dA : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hdA
    have hdBC : (dB : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hdB
    have htDC : (tD : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt htD)
    have hQC : (Qchol : ℂ) ≠ 0 := by norm_num [Qchol]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul]
    rw [hKK_ij, hRR_ij]
    simp only [E, Matrix.of_apply, errInt]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, mul_one]
      push_cast [denom]
      field_simp [hdAC, hdBC, htDC, hQC]
      ring
    · simp only [hij, ite_false, mul_zero, zero_add]
      push_cast [denom]
      field_simp [hdAC, hdBC, htDC, hQC]
      ring
  exact l2_opNorm_le_of_cholesky_diagDom hskew ht hc R E hEsym hEddR
    (by simpa [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow] using hcert)

/-! ### Pure-Kernel Computational Certificates (`decide`, No `native_decide`) -/

theorem check_d_ne_zero : d0 ≠ 0 ∧ d1 ≠ 0 ∧ d2 ≠ 0 ∧ d3 ≠ 0 ∧ d4 ≠ 0 := by decide

theorem check_sym_0 : ∀ i j : Fin 10, A0 j i = A0 i j := by decide
theorem check_sym_1 : ∀ i j : Fin 10, A1 j i = A1 i j := by decide
theorem check_sym_2 : ∀ i j : Fin 10, A2 j i = A2 i j := by decide
theorem check_sym_3 : ∀ i j : Fin 10, A3 j i = A3 i j := by decide
theorem check_sym_4 : ∀ i j : Fin 10, A4 j i = A4 i j := by decide

theorem check_idem_0 : ∀ i j : Fin 10, mul10 A0 A0 i j = d0 * A0 i j := by decide
theorem check_idem_1 : ∀ i j : Fin 10, mul10 A1 A1 i j = d1 * A1 i j := by decide
theorem check_idem_2 : ∀ i j : Fin 10, mul10 A2 A2 i j = d2 * A2 i j := by decide
theorem check_idem_3 : ∀ i j : Fin 10, mul10 A3 A3 i j = d3 * A3 i j := by decide
theorem check_idem_4 : ∀ i j : Fin 10, mul10 A4 A4 i j = d4 * A4 i j := by decide

theorem check_tr_0 : sum10 (fun i => A0 i i) = 3 * d0 := by decide
theorem check_tr_1 : sum10 (fun i => A1 i i) = 3 * d1 := by decide
theorem check_tr_2 : sum10 (fun i => A2 i i) = 3 * d2 := by decide
theorem check_tr_3 : sum10 (fun i => A3 i i) = 3 * d3 := by decide
theorem check_tr_4 : sum10 (fun i => A4 i i) = 3 * d4 := by decide

theorem check_orth_01 : ∀ i j : Fin 10, mul10 A0 A1 i j = 0 := by decide
theorem check_orth_12 : ∀ i j : Fin 10, mul10 A1 A2 i j = 0 := by decide
theorem check_orth_23 : ∀ i j : Fin 10, mul10 A2 A3 i j = 0 := by decide
theorem check_orth_34 : ∀ i j : Fin 10, mul10 A3 A4 i j = 0 := by decide
theorem check_orth_40 : ∀ i j : Fin 10, mul10 A4 A0 i j = 0 := by decide

theorem check_vv : sum10 (fun i => vVec i * vVec i) = 14509 := by decide
theorem check_q0 : quad10 A0 vVec = qVec 0 := by decide
theorem check_q1 : quad10 A1 vVec = qVec 1 := by decide
theorem check_q2 : quad10 A2 vVec = qVec 2 := by decide
theorem check_q3 : quad10 A3 vVec = qVec 3 := by decide
theorem check_q4 : quad10 A4 vVec = qVec 4 := by decide

theorem check_E0_dd : ∀ i : Fin 10,
    sum10 (fun j => (Int.natAbs (errInt d0 d2 (tNum 0) (tDen 0) A0 A2 C0 i j) : Int)) ≤
      2 * errInt d0 d2 (tNum 0) (tDen 0) A0 A2 C0 i i := by decide
theorem check_E1_dd : ∀ i : Fin 10,
    sum10 (fun j => (Int.natAbs (errInt d1 d3 (tNum 1) (tDen 1) A1 A3 C1 i j) : Int)) ≤
      2 * errInt d1 d3 (tNum 1) (tDen 1) A1 A3 C1 i i := by decide
theorem check_E2_dd : ∀ i : Fin 10,
    sum10 (fun j => (Int.natAbs (errInt d2 d4 (tNum 2) (tDen 2) A2 A4 C2 i j) : Int)) ≤
      2 * errInt d2 d4 (tNum 2) (tDen 2) A2 A4 C2 i i := by decide
theorem check_E3_dd : ∀ i : Fin 10,
    sum10 (fun j => (Int.natAbs (errInt d3 d0 (tNum 3) (tDen 3) A3 A0 C3 i j) : Int)) ≤
      2 * errInt d3 d0 (tNum 3) (tDen 3) A3 A0 C3 i i := by decide
theorem check_E4_dd : ∀ i : Fin 10,
    sum10 (fun j => (Int.natAbs (errInt d4 d1 (tNum 4) (tDen 4) A4 A1 C4 i j) : Int)) ≤
      2 * errInt d4 d1 (tNum 4) (tDen 4) A4 A1 C4 i i := by decide

noncomputable def P : Fin 5 → Matrix (Fin 10) (Fin 10) ℂ :=
  fun i => projMat (dVec i) (AVec i)

lemma P_isHermitian (i : Fin 5) : (P i).IsHermitian := by
  fin_cases i
  · exact projMat_isHermitian check_sym_0
  · exact projMat_isHermitian check_sym_1
  · exact projMat_isHermitian check_sym_2
  · exact projMat_isHermitian check_sym_3
  · exact projMat_isHermitian check_sym_4

lemma P_idem (i : Fin 5) : P i * P i = P i := by
  rcases check_d_ne_zero with ⟨hd0, hd1, hd2, hd3, hd4⟩
  fin_cases i
  · exact projMat_idem hd0 check_idem_0
  · exact projMat_idem hd1 check_idem_1
  · exact projMat_idem hd2 check_idem_2
  · exact projMat_idem hd3 check_idem_3
  · exact projMat_idem hd4 check_idem_4

lemma P_rank (i : Fin 5) : (P i).rank = 3 := by
  rcases check_d_ne_zero with ⟨hd0, hd1, hd2, hd3, hd4⟩
  refine rank_eq_of_isHermitian_idempotent (P_isHermitian i) (P_idem i) ?_
  fin_cases i
  · exact projMat_trace hd0 check_tr_0
  · exact projMat_trace hd1 check_tr_1
  · exact projMat_trace hd2 check_tr_2
  · exact projMat_trace hd3 check_tr_3
  · exact projMat_trace hd4 check_tr_4

lemma P_orth (i : Fin 5) : P i * P (i + 1) = 0 := by
  fin_cases i
  · exact projMat_mul_eq_zero check_orth_01
  · exact projMat_mul_eq_zero check_orth_12
  · exact projMat_mul_eq_zero check_orth_23
  · exact projMat_mul_eq_zero check_orth_34
  · exact projMat_mul_eq_zero check_orth_40

lemma P_sum_isHermitian : (∑ i : Fin 5, P i).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := congr_fun (congr_fun (P_isHermitian k).eq i) j
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using this

lemma P_chord_bound (i : Fin 5) :
    ‖P i * P (i + 2) - P (i + 2) * P i‖ ≤ (tNum i : ℝ) / (tDen i : ℝ) := by
  rcases check_d_ne_zero with ⟨hd0, hd1, hd2, hd3, hd4⟩
  fin_cases i
  · exact chord_norm_bound_of_int_cert hd0 hd2 (by decide) (by decide) check_sym_0 check_sym_2 check_E0_dd
  · exact chord_norm_bound_of_int_cert hd1 hd3 (by decide) (by decide) check_sym_1 check_sym_3 check_E1_dd
  · exact chord_norm_bound_of_int_cert hd2 hd4 (by decide) (by decide) check_sym_2 check_sym_4 check_E2_dd
  · exact chord_norm_bound_of_int_cert hd3 hd0 (by decide) (by decide) check_sym_3 check_sym_0 check_E3_dd
  · exact chord_norm_bound_of_int_cert hd4 hd1 (by decide) (by decide) check_sym_4 check_sym_1 check_E4_dd

lemma P_lhs_lower_bound :
    (18644542173689482729982442027285568207177 : ℝ) /
        8712748682420021531629885493864655349635 ≤
      lambdaMax (∑ i : Fin 5, P i) P_sum_isHermitian := by
  rcases check_d_ne_zero with ⟨hd0, hd1, hd2, hd3, hd4⟩
  let x : Fin 10 → ℂ := fun i => (vVec i : ℂ)
  have hray := rayleigh_le_lambdaMax P_sum_isHermitian x
  have hxx : (star x ⬝ᵥ x).re = 14509 := by
    have hv_star : ∀ i : Fin 10, star (x i) = (vVec i : ℂ) := fun i => by
      dsimp only [x]; simp only [RCLike.star_def, map_intCast]
    have hsum_eq : (star x ⬝ᵥ x).re = ∑ i : Fin 10, ((vVec i * vVec i : Int) : ℝ) := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, hv_star]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (vVec i : ℂ) * x i = (((vVec i * vVec i : Int) : ℝ) : ℂ) := by
        simp only [x]; push_cast; ring
      rw [this, Complex.ofReal_re]
    have hsum_int : (∑ i : Fin 10, ((vVec i * vVec i : Int) : ℝ)) =
        ((sum10 (fun i => vVec i * vVec i) : Int) : ℝ) :=
      sum10_cast_eq_sum (Int.castAddHom ℝ) (fun i => vVec i * vVec i)
    rw [hsum_eq, hsum_int, check_vv]
    norm_num
  have hS : (star x ⬝ᵥ ((∑ i : Fin 5, P i) *ᵥ x)).re =
      ∑ i : Fin 5, (qVec i : ℝ) / (dVec i : ℝ) := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i
    · exact projMat_quad hd0 check_q0
    · exact projMat_quad hd1 check_q1
    · exact projMat_quad hd2 check_q2
    · exact projMat_quad hd3 check_q3
    · exact projMat_quad hd4 check_q4
  have hnum_lhs : ∑ i : Fin 5, (qVec i : ℝ) / (dVec i : ℝ) =
      ((18644542173689482729982442027285568207177 : ℝ) /
        8712748682420021531629885493864655349635) * 14509 := by
    simp only [Fin.sum_univ_five, qVec, dVec, d0, d1, d2, d3, d4]
    norm_num
  rw [hxx, hS, hnum_lhs] at hray
  linarith

lemma P_rhs_upper_bound :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 =>
      ‖P i * P (i + 2) - P (i + 2) * P i‖ *
      ‖P (i + 1) * P (i + 3) - P (i + 3) * P (i + 1)‖) ≤ (34221 : ℝ) / 250000 := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  have hb1 := P_chord_bound i
  have hb2 : ‖P (i + 1) * P (i + 3) - P (i + 3) * P (i + 1)‖ ≤
      (tNum (i + 1) : ℝ) / (tDen (i + 1) : ℝ) := by
    have hidx : i + 1 + 2 = i + 3 := by rw [add_assoc, show (1 : Fin 5) + 2 = 3 by decide]
    simpa only [hidx] using P_chord_bound (i + 1)
  have h10 : 0 ≤ ‖P i * P (i + 2) - P (i + 2) * P i‖ := norm_nonneg _
  have h20 : 0 ≤ ‖P (i + 1) * P (i + 3) - P (i + 3) * P (i + 1)‖ := norm_nonneg _
  have hprod : ‖P i * P (i + 2) - P (i + 2) * P i‖ *
      ‖P (i + 1) * P (i + 3) - P (i + 3) * P (i + 1)‖ ≤
      ((tNum i : ℝ) / (tDen i : ℝ)) * ((tNum (i + 1) : ℝ) / (tDen (i + 1) : ℝ)) :=
    mul_le_mul hb1 hb2 h20 (le_trans h10 hb1)
  have hnum : ((tNum i : ℝ) / (tDen i : ℝ)) * ((tNum (i + 1) : ℝ) / (tDen (i + 1) : ℝ)) ≤
      (34221 : ℝ) / 250000 := by
    fin_cases i <;> norm_num [tNum, tDen]
  exact le_trans hprod hnum

end WuKcbsCounterexample

/-- Certified `(d, rank) = (10, 3)` counterexample to Wu (2026, Conjecture 2). -/
theorem wu_conj2_counterexample_dim10_rank3 :
    ∃ (P : Fin 5 → Matrix (Fin 10) (Fin 10) ℂ)
      (hS : (∑ i : Fin 5, P i).IsHermitian),
      (∀ i, (P i).IsHermitian) ∧
      (∀ i, P i * P i = P i) ∧
      (∀ i, (P i).rank = 3) ∧
      (∀ i, P i * P (i + 1) = 0) ∧
      (1320445910252871969352289680704401251378133 : ℝ) /
          435637434121001076581494274693232767481750000 ≤
        (lambdaMax (∑ i : Fin 5, P i) hS - 2) -
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 =>
            ‖P i * P (i + 2) - P (i + 2) * P i‖ *
            ‖P (i + 1) * P (i + 3) - P (i + 3) * P (i + 1)‖) := by
  refine ⟨WuKcbsCounterexample.P, WuKcbsCounterexample.P_sum_isHermitian,
    WuKcbsCounterexample.P_isHermitian, WuKcbsCounterexample.P_idem,
    WuKcbsCounterexample.P_rank, WuKcbsCounterexample.P_orth, ?_⟩
  have hL := WuKcbsCounterexample.P_lhs_lower_bound
  have hR := WuKcbsCounterexample.P_rhs_upper_bound
  have hgap : (1320445910252871969352289680704401251378133 : ℝ) /
        435637434121001076581494274693232767481750000 =
      (18644542173689482729982442027285568207177 : ℝ) /
          8712748682420021531629885493864655349635 - 2 - (34221 : ℝ) / 250000 := by
    norm_num
  linarith

/-- Disproof of Wu (2026) Conjecture 2 (`WuPentagonBound`). -/
theorem disproof_wu_conj2 : ¬ WuPentagonBound := by
  intro hBound
  rcases wu_conj2_counterexample_dim10_rank3 with
    ⟨P, hS, hHerm, hIdem, _, hOrth, hGap⟩
  have hle := hBound 10 P hHerm hIdem hOrth hS
  linarith
