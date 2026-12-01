import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

/-! Standalone Lean 4 Verification Bundle (Statement + Proof) -/

section __StandaloneSpec

open Matrix
open scoped MatrixOrder ComplexOrder BigOperators

/-- Bhatia–Jain–Lim Conjecture 1 (Linear Algebra Appl. 563, 2019, 440–445; arXiv:1803.03357v1, eqs. (25)–(26)):
For every `m ≥ 2`, `n ≥ 2`, positive weight vector `w : Fin m → ℝ` (`w j > 0`, `∑ j, w j = 1`),
strictly positive definite complex Hermitian matrices `A : Fin m → Matrix (Fin n) (Fin n) ℂ`,
and positive definite Wasserstein barycenter `Ω` (`Ω.PosDef`, `Ω = ∑ j, w j • √(√Ω A_j √Ω)`),
`Q_{1/2}(w; A) := (∑ j, w j • √(A_j))^2` is Hermitian and satisfies the weak majorization
`∑_{i < k} λ_i^↓(Q_{1/2}(w; A)) ≤ ∑_{i < k} λ_i^↓(Ω)` for all `k ≤ n`
(using Mathlib's antitone descending eigenvalue tuple `Matrix.IsHermitian.eigenvalues₀`). -/
def TargetStatement : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (w : Fin m → ℝ),
      (∀ j : Fin m, 0 < w j) →
      (∑ j : Fin m, w j = 1) →
      ∀ (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
        (∀ j : Fin m, (A j).PosDef) →
        ∀ (Ω : Matrix (Fin n) (Fin n) ℂ) (hΩ : Ω.PosDef),
          Ω = (∑ j : Fin m, w j • CFC.sqrt (CFC.sqrt Ω * A j * CFC.sqrt Ω)) →
          ∃ (hQ : ((∑ j : Fin m, w j • CFC.sqrt (A j)) ^ 2).IsHermitian),
            ∀ k : ℕ, k ≤ n →
              (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) => i.val < k),
                hQ.eigenvalues₀ i) ≤
              (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) => i.val < k),
                hΩ.1.eigenvalues₀ i)
end __StandaloneSpec

section __StandaloneProof

open Matrix Unitary
open scoped MatrixOrder ComplexOrder BigOperators

noncomputable section BJLProofSection

namespace BJLProof

/-! ### 1. Basic Matrix, Spectral Square Root, and Positive-Definite Inverse Helpers -/

lemma complex_zero_le_ofReal {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

lemma cfc_sqrt_eq_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    CFC.sqrt H =
      (hH.1.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i ↦ (Real.sqrt (hH.1.eigenvalues i) : ℂ)) *
        (hH.1.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  set U : Matrix ι ι ℂ := (hH.1.eigenvectorUnitary : Matrix ι ι ℂ)
  set D : Matrix ι ι ℂ := diagonal (fun i ↦ (Real.sqrt (hH.1.eigenvalues i) : ℂ))
  have hD_psd : D.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    exact complex_zero_le_ofReal (Real.sqrt_nonneg _)
  have hUDU_psd : (U * D * Uᴴ).PosSemidef := hD_psd.mul_mul_conjTranspose_same U
  have hUU : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.1.eigenvectorUnitary
  have hDD : D * D = diagonal (Complex.ofReal ∘ hH.1.eigenvalues) := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, Function.comp_apply]
      norm_cast
      rw [← sq, Real.sq_sqrt (hH.eigenvalues_nonneg i)]
    · simp [diagonal_apply_ne _ hij]
  have hsq : (U * D * Uᴴ) * (U * D * Uᴴ) = H := by
    calc (U * D * Uᴴ) * (U * D * Uᴴ)
      _ = U * (D * (Uᴴ * U) * D) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]
      _ = U * diagonal (Complex.ofReal ∘ hH.1.eigenvalues) * Uᴴ := by rw [hDD]
      _ = H := by
        have hspec := hH.1.spectral_theorem
        simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using hspec.symm
  exact (CFC.sqrt_eq_iff H (U * D * Uᴴ) hH.nonneg hUDU_psd.nonneg).mpr hsq

lemma posDef_iff_vec {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} :
    M.PosDef ↔ M.IsHermitian ∧ ∀ x : n → ℂ, x ≠ 0 → 0 < star x ⬝ᵥ M *ᵥ x :=
  Matrix.posDef_iff_dotProduct_mulVec

lemma quad_conj_herm {n : Type*} [Fintype n] [DecidableEq n]
    (M X : Matrix n n ℂ) (hM : M.IsHermitian) (x : n → ℂ) :
    star x ⬝ᵥ (M * X * M) *ᵥ x = star (M *ᵥ x) ⬝ᵥ X *ᵥ (M *ᵥ x) := by
  calc star x ⬝ᵥ (M * X * M) *ᵥ x
    _ = star x ⬝ᵥ ((M * X) *ᵥ (M *ᵥ x)) := by rw [mulVec_mulVec]
    _ = star x ᵥ* (M * X) ⬝ᵥ (M *ᵥ x) := by rw [dotProduct_mulVec]
    _ = (star x ᵥ* M) ᵥ* X ⬝ᵥ (M *ᵥ x) := by rw [← Matrix.vecMul_vecMul]
    _ = star (M *ᵥ x) ⬝ᵥ X *ᵥ (M *ᵥ x) := by rw [← dotProduct_mulVec, star_mulVec, hM.eq]

lemma quad_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U D : Matrix n n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ (U * D * Uᴴ) *ᵥ x = star (Uᴴ *ᵥ x) ⬝ᵥ D *ᵥ (Uᴴ *ᵥ x) := by
  calc star x ⬝ᵥ (U * D * Uᴴ) *ᵥ x
    _ = star x ⬝ᵥ ((U * D) *ᵥ (Uᴴ *ᵥ x)) := by rw [mulVec_mulVec]
    _ = star x ᵥ* (U * D) ⬝ᵥ (Uᴴ *ᵥ x) := by rw [dotProduct_mulVec]
    _ = (star x ᵥ* U) ᵥ* D ⬝ᵥ (Uᴴ *ᵥ x) := by rw [← Matrix.vecMul_vecMul]
    _ = star (Uᴴ *ᵥ x) ⬝ᵥ D *ᵥ (Uᴴ *ᵥ x) := by
        rw [← dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

lemma unit_mul_star {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary

lemma unit_star_mul {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary

lemma posDef_conj_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {X M Minv : Matrix n n ℂ} (hX : X.PosDef) (hM : M.IsHermitian)
    (h_inv : Minv * M = 1) : (M * X * M).PosDef := by
  rw [posDef_iff_vec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, hM.eq, hX.1.eq, Matrix.mul_assoc]
  · intro x hx
    have hMx : M *ᵥ x ≠ 0 := by
      intro h0
      have : Minv *ᵥ (M *ᵥ x) = 0 := by rw [h0, mulVec_zero]
      rw [mulVec_mulVec, h_inv, one_mulVec] at this
      exact hx this
    rw [quad_conj_herm M X hM x]
    exact (posDef_iff_vec.mp hX).2 (M *ᵥ x) hMx

lemma posDef_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {D U : Matrix n n ℂ} (hD : D.PosDef) (hU : U * Uᴴ = 1) :
    (U * D * Uᴴ).PosDef := by
  rw [posDef_iff_vec]
  refine ⟨(hD.posSemidef.mul_mul_conjTranspose_same U).1, ?_⟩
  intro x hx
  have hUx : Uᴴ *ᵥ x ≠ 0 := by
    intro h0
    have : U *ᵥ (Uᴴ *ᵥ x) = 0 := by rw [h0, mulVec_zero]
    rw [mulVec_mulVec, hU, one_mulVec] at this
    exact hx this
  rw [quad_unitary_conj U D x]
  exact (posDef_iff_vec.mp hD).2 (Uᴴ *ᵥ x) hUx

lemma posDef_cfc_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.PosDef) : (CFC.sqrt H).PosDef := by
  have hS := hH.posSemidef
  have hD_pd : (diagonal (fun i ↦ (Real.sqrt (hS.1.eigenvalues i) : ℂ))).PosDef := by
    rw [posDef_diagonal_iff]
    intro i
    exact Complex.pos_iff.mpr ⟨Real.sqrt_pos.mpr (hH.eigenvalues_pos i), rfl⟩
  rw [cfc_sqrt_eq_spectral hS]
  exact @posDef_conj_unitary n _ _ _ (hS.1.eigenvectorUnitary : Matrix n n ℂ) hD_pd (unit_mul_star hS.1)

def invSqrtHerm {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) : Matrix n n ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i ↦ (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
    (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ

def invSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.PosDef) : Matrix n n ℂ :=
  invSqrtHerm hH.1

lemma invSqrtHerm_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (hpos : ∀ i, 0 < hH.eigenvalues i) :
    (invSqrtHerm hH).PosDef := by
  have hD_pd : (diagonal (fun i ↦ (((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ) : ℂ))).PosDef := by
    rw [posDef_diagonal_iff]
    intro i
    exact Complex.pos_iff.mpr ⟨inv_pos.mpr (Real.sqrt_pos.mpr (hpos i)), rfl⟩
  unfold invSqrtHerm
  exact @posDef_conj_unitary n _ _ _ (hH.eigenvectorUnitary : Matrix n n ℂ) hD_pd (unit_mul_star hH)

lemma invSqrt_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.PosDef) : (invSqrt hH).PosDef :=
  invSqrtHerm_posDef hH.1 hH.eigenvalues_pos

lemma cfc_sqrt_mul_invSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.PosDef) : CFC.sqrt H * invSqrt hH = 1 := by
  set U : Matrix n n ℂ := (hH.1.eigenvectorUnitary : Matrix n n ℂ)
  set Ds : Matrix n n ℂ := diagonal (fun i ↦ (Real.sqrt (hH.1.eigenvalues i) : ℂ))
  set Di : Matrix n n ℂ := diagonal (fun i ↦ (((Real.sqrt (hH.1.eigenvalues i))⁻¹ : ℝ) : ℂ))
  have hU_mul : U * Uᴴ = 1 := unit_mul_star hH.1
  have hUU : Uᴴ * U = 1 := unit_star_mul hH.1
  have hDsDi : Ds * Di = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : Real.sqrt (hH.1.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hH.eigenvalues_pos i))
      simp only [diagonal_apply_eq]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one, Matrix.one_apply_eq]
    · simp only [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  calc CFC.sqrt H * invSqrt hH
    _ = (U * Ds * Uᴴ) * (U * Di * Uᴴ) := by rw [cfc_sqrt_eq_spectral hH.posSemidef, invSqrt, invSqrtHerm]
    _ = U * (Ds * (Uᴴ * U) * Di) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Ds * Di) * Uᴴ := by rw [hUU, Matrix.mul_one]
    _ = 1 := by rw [hDsDi, Matrix.mul_one, hU_mul]

lemma invSqrt_mul_cfc_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.PosDef) : invSqrt hH * CFC.sqrt H = 1 := by
  set U : Matrix n n ℂ := (hH.1.eigenvectorUnitary : Matrix n n ℂ)
  set Ds : Matrix n n ℂ := diagonal (fun i ↦ (Real.sqrt (hH.1.eigenvalues i) : ℂ))
  set Di : Matrix n n ℂ := diagonal (fun i ↦ (((Real.sqrt (hH.1.eigenvalues i))⁻¹ : ℝ) : ℂ))
  have hU_mul : U * Uᴴ = 1 := unit_mul_star hH.1
  have hUU : Uᴴ * U = 1 := unit_star_mul hH.1
  have hDiDs : Di * Ds = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : Real.sqrt (hH.1.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hH.eigenvalues_pos i))
      simp only [diagonal_apply_eq]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, Matrix.one_apply_eq]
    · simp only [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  calc invSqrt hH * CFC.sqrt H
    _ = (U * Di * Uᴴ) * (U * Ds * Uᴴ) := by rw [cfc_sqrt_eq_spectral hH.posSemidef, invSqrt, invSqrtHerm]
    _ = U * (Di * (Uᴴ * U) * Ds) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (Di * Ds) * Uᴴ := by rw [hUU, Matrix.mul_one]
    _ = 1 := by rw [hDiDs, Matrix.mul_one, hU_mul]

/-! ### 2. Dual Wasserstein SOS Sandwich (from `lean_bank/L7a`) -/

lemma dual_wasserstein_sub_qhalf_posSemidef
    {ι n : Type*} [DecidableEq n] [Fintype n]
    (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j)
    (R C Cinv : ι → Matrix n n ℂ)
    (hR : ∀ j ∈ s, (R j).IsHermitian)
    (hC : ∀ j ∈ s, (C j).IsHermitian)
    (hCi : ∀ j ∈ s, (Cinv j).IsHermitian)
    (h_inv1 : ∀ j ∈ s, C j * Cinv j = 1)
    (h_inv2 : ∀ j ∈ s, Cinv j * C j = 1)
    (hw_povm : ∑ j ∈ s, w j • (C j * C j) = 1) :
    let S := ∑ j ∈ s, w j • R j
    let Ω_tilde := ∑ j ∈ s, w j • (R j * (Cinv j * Cinv j) * R j)
    (Ω_tilde - S * S).PosSemidef := by
  intro S Ω_tilde
  have hS : Sᴴ = S := by
    dsimp [S]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp [(hR j hj).eq]
  have h_sos : Ω_tilde - S * S =
      ∑ j ∈ s, w j • ((R j * Cinv j - S * C j) * (R j * Cinv j - S * C j)ᴴ) := by
    have h_term : ∀ j ∈ s,
        w j • ((R j * Cinv j - S * C j) * (R j * Cinv j - S * C j)ᴴ) =
          w j • (R j * (Cinv j * Cinv j) * R j) -
          w j • (R j * S) -
          w j • (S * R j) +
          S * (w j • (C j * C j)) * S := by
      intro j hj
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          (hR j hj).eq, (hC j hj).eq, (hCi j hj).eq, hS]
      rw [sub_mul, mul_sub, mul_sub]
      have t1 : (R j * Cinv j) * (Cinv j * R j) = R j * (Cinv j * Cinv j) * R j := by
        simp only [Matrix.mul_assoc]
      have t2 : (R j * Cinv j) * (C j * S) = R j * S := by
        calc (R j * Cinv j) * (C j * S)
          _ = R j * (Cinv j * C j) * S := by simp only [Matrix.mul_assoc]
          _ = R j * 1 * S := by rw [h_inv2 j hj]
          _ = R j * S := by simp
      have t3 : (S * C j) * (Cinv j * R j) = S * R j := by
        calc (S * C j) * (Cinv j * R j)
          _ = S * (C j * Cinv j) * R j := by simp only [Matrix.mul_assoc]
          _ = S * 1 * R j := by rw [h_inv1 j hj]
          _ = S * R j := by simp
      have t4 : (S * C j) * (C j * S) = S * (C j * C j) * S := by
        simp only [Matrix.mul_assoc]
      rw [t1, t2, t3, t4]
      simp only [smul_sub, Matrix.mul_smul, Matrix.smul_mul]
      abel
    rw [Finset.sum_congr rfl h_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have sum_RS : (∑ j ∈ s, w j • (R j * S)) = S * S := by
      calc (∑ j ∈ s, w j • (R j * S))
        _ = (∑ j ∈ s, (w j • R j) * S) :=
            Finset.sum_congr rfl (fun j _ => (Matrix.smul_mul _ _ _).symm)
        _ = (∑ j ∈ s, w j • R j) * S := by rw [← Finset.sum_mul]
        _ = S * S := rfl
    have sum_SR : (∑ j ∈ s, w j • (S * R j)) = S * S := by
      calc (∑ j ∈ s, w j • (S * R j))
        _ = (∑ j ∈ s, S * (w j • R j)) :=
            Finset.sum_congr rfl (fun j _ => (Matrix.mul_smul _ _ _).symm)
        _ = S * (∑ j ∈ s, w j • R j) := by rw [← Finset.mul_sum]
        _ = S * S := rfl
    have sum_SCS : (∑ j ∈ s, S * (w j • (C j * C j)) * S) = S * S := by
      have h_in : (∑ j ∈ s, S * (w j • (C j * C j))) = S * (∑ j ∈ s, w j • (C j * C j)) :=
        (Finset.mul_sum s (fun j => w j • (C j * C j)) S).symm
      have h_out : (∑ j ∈ s, (S * (w j • (C j * C j))) * S) =
          (∑ j ∈ s, S * (w j • (C j * C j))) * S :=
        (Finset.sum_mul s (fun j => S * (w j • (C j * C j))) S).symm
      rw [h_out, h_in, hw_povm, Matrix.mul_one]
    rw [sum_RS, sum_SR, sum_SCS]
    dsimp [Ω_tilde]
    abel
  rw [h_sos]
  refine Matrix.posSemidef_sum s (fun j hj => ?_)
  let M := R j * Cinv j - S * C j
  have h_mm : (M * Mᴴ).PosSemidef := by
    simpa using (Matrix.PosSemidef.one (n := n) (R := ℂ)).mul_mul_conjTranspose_same M
  exact h_mm.smul (hw j hj)

/-! ### 3. Diagonal PSD and `eigenvalues₀` Matrix Formulae -/

lemma posSemidef_diag_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (i : n) :
    0 ≤ (M i i).re := by
  have h := hM.dotProduct_mulVec_nonneg (Pi.single i 1)
  have h2 : star (Pi.single i (1 : ℂ)) ⬝ᵥ M *ᵥ Pi.single i 1 = M i i := by
    simp [mulVec_single]
  rw [h2] at h
  exact (Complex.nonneg_iff.mp h).1

lemma eig0_eq_conj_diag {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (a : Fin (Fintype.card (Fin n))) :
    let U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    let σ : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    hH.eigenvalues₀ a = ((Uᴴ * H * U) (σ a) (σ a)).re := by
  intro U σ
  set lam : Fin n → ℝ := hH.eigenvalues
  have hUU : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : H = U * diagonal (Complex.ofReal ∘ lam) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc]
      using hH.spectral_theorem
  have hconj : Uᴴ * H * U = diagonal (Complex.ofReal ∘ lam) := by
    have h1 : Uᴴ * H * U = Uᴴ * (U * diagonal (Complex.ofReal ∘ lam) * Uᴴ) * U := by
      congr 2
    calc Uᴴ * H * U
      _ = Uᴴ * (U * diagonal (Complex.ofReal ∘ lam) * Uᴴ) * U := h1
      _ = (Uᴴ * U) * diagonal (Complex.ofReal ∘ lam) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal (Complex.ofReal ∘ lam) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  rw [hconj, diagonal_apply_eq, Function.comp_apply, Complex.ofReal_re]
  simp [lam, Matrix.IsHermitian.eigenvalues, σ]

/-! ### 4. Abel Pivot Majorization for Doubly Stochastic Matrices -/

lemma abel_pivot_majorization
    {n : ℕ} (Mmat : Fin n → Fin n → ℝ)
    (h_nonneg : ∀ a b, 0 ≤ Mmat a b)
    (h_row : ∀ a, (∑ b : Fin n, Mmat a b) = 1)
    (h_col : ∀ b, (∑ a : Fin n, Mmat a b) = 1)
    (x : Fin n → ℝ) (hx : Antitone x) (k : ℕ) (hk : k ≤ n) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < k), ∑ b : Fin n, Mmat a b * x b) ≤
    ∑ b ∈ Finset.univ.filter (fun b : Fin n => b.val < k), x b := by
  classical
  set S_k : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  by_cases hk0 : k = 0
  · subst hk0
    have h_empty : S_k = ∅ := by ext i; simp [S_k]
    simp [h_empty]
  · have h_k_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have h_kp_lt : k - 1 < n := lt_of_lt_of_le (Nat.sub_lt h_k_pos one_pos) hk
    let p : Fin n := ⟨k - 1, h_kp_lt⟩
    let c : Fin n → ℝ := fun b => ∑ a ∈ S_k, Mmat a b
    have hc_ge0 : ∀ b, 0 ≤ c b := fun b => Finset.sum_nonneg (fun a _ => h_nonneg a b)
    have hc_le1 : ∀ b, c b ≤ 1 := by
      intro b
      calc c b = ∑ a ∈ S_k, Mmat a b := rfl
        _ ≤ ∑ a : Fin n, Mmat a b :=
            Finset.sum_le_univ_sum_of_nonneg (fun a => h_nonneg a b)
        _ = 1 := h_col b
    have h_sum_c : (∑ b : Fin n, c b) = ∑ b ∈ S_k, (1 : ℝ) := by
      calc (∑ b : Fin n, c b)
        _ = ∑ b : Fin n, ∑ a ∈ S_k, Mmat a b := rfl
        _ = ∑ a ∈ S_k, ∑ b : Fin n, Mmat a b := Finset.sum_comm
        _ = ∑ a ∈ S_k, (1 : ℝ) := Finset.sum_congr rfl (fun a _ => h_row a)
    have h_lhs : (∑ a ∈ S_k, ∑ b : Fin n, Mmat a b * x b) = ∑ b : Fin n, c b * x b := by
      calc (∑ a ∈ S_k, ∑ b : Fin n, Mmat a b * x b)
        _ = ∑ b : Fin n, ∑ a ∈ S_k, Mmat a b * x b := Finset.sum_comm
        _ = ∑ b : Fin n, (∑ a ∈ S_k, Mmat a b) * x b := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [← Finset.sum_mul]
    rw [h_lhs]
    have h_split_c : (∑ b ∈ S_k, c b) + (∑ b ∈ S_kᶜ, c b) = (∑ b ∈ S_k, (1 : ℝ)) := by
      rw [Finset.sum_add_sum_compl, h_sum_c]
    have h_bal : (∑ b ∈ S_k, (1 - c b)) = ∑ b ∈ S_kᶜ, c b := by
      rw [Finset.sum_sub_distrib]
      linarith [h_split_c]
    have h_term1 : 0 ≤ ∑ b ∈ S_k, (1 - c b) * (x b - x p) := by
      refine Finset.sum_nonneg (fun b hb => mul_nonneg (sub_nonneg.mpr (hc_le1 b)) ?_)
      have hblt : b.val < k := (Finset.mem_filter.mp hb).2
      have hble : b ≤ p := Fin.mk_le_mk.mpr (Nat.le_pred_of_lt hblt)
      exact sub_nonneg.mpr (hx hble)
    have h_term2 : 0 ≤ ∑ b ∈ S_kᶜ, c b * (x p - x b) := by
      refine Finset.sum_nonneg (fun b hb => mul_nonneg (hc_ge0 b) ?_)
      have hbge : k ≤ b.val :=
        not_lt.mp (fun hlt => (Finset.mem_compl.mp hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩))
      have hple : p ≤ b := Fin.mk_le_mk.mpr (le_trans (Nat.pred_le k) hbge)
      exact sub_nonneg.mpr (hx hple)
    have h_id : (∑ b ∈ S_k, x b) - (∑ b : Fin n, c b * x b) =
        (∑ b ∈ S_k, (1 - c b) * (x b - x p)) + (∑ b ∈ S_kᶜ, c b * (x p - x b)) := by
      have h_split_cx : (∑ b : Fin n, c b * x b) = (∑ b ∈ S_k, c b * x b) + ∑ b ∈ S_kᶜ, c b * x b :=
        (Finset.sum_add_sum_compl S_k (fun b => c b * x b)).symm
      have h_e1 : (∑ b ∈ S_k, (1 - c b) * (x b - x p)) =
          (∑ b ∈ S_k, x b) - (∑ b ∈ S_k, c b * x b) - (∑ b ∈ S_k, (1 - c b)) * x p := by
        calc (∑ b ∈ S_k, (1 - c b) * (x b - x p))
          _ = ∑ b ∈ S_k, ((x b - c b * x b) - (1 - c b) * x p) :=
              Finset.sum_congr rfl (fun b _ => by ring)
          _ = (∑ b ∈ S_k, (x b - c b * x b)) - ∑ b ∈ S_k, (1 - c b) * x p := by
              rw [Finset.sum_sub_distrib]
          _ = (∑ b ∈ S_k, x b) - (∑ b ∈ S_k, c b * x b) - (∑ b ∈ S_k, (1 - c b)) * x p := by
              rw [Finset.sum_sub_distrib, Finset.sum_mul]
      have h_e2 : (∑ b ∈ S_kᶜ, c b * (x p - x b)) =
          (∑ b ∈ S_kᶜ, c b) * x p - ∑ b ∈ S_kᶜ, c b * x b := by
        calc (∑ b ∈ S_kᶜ, c b * (x p - x b))
          _ = ∑ b ∈ S_kᶜ, (c b * x p - c b * x b) :=
              Finset.sum_congr rfl (fun b _ => by ring)
          _ = (∑ b ∈ S_kᶜ, c b * x p) - ∑ b ∈ S_kᶜ, c b * x b := by
              rw [Finset.sum_sub_distrib]
          _ = (∑ b ∈ S_kᶜ, c b) * x p - ∑ b ∈ S_kᶜ, c b * x b := by rw [Finset.sum_mul]
      rw [h_e1, h_e2, h_bal, h_split_cx]
      ring
    linarith [h_term1, h_term2, h_id]

/-! ### 5. Complete Bhatia-Jain-Lim Theorem via Whitened-Root Holevo Channel -/

lemma complex_mul_star_self_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp [Complex.mul_re, Complex.normSq_apply, mul_comm]

lemma complex_self_mul_star_re (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [mul_comm, complex_mul_star_self_re]

lemma complex_self_mul_real_mul_star_re (z : ℂ) (x : ℝ) :
    (z * (x : ℂ) * star z).re = Complex.normSq z * x := by
  have h1 : z * (x : ℂ) * star z = (z * star z) * (x : ℂ) := by ring
  rw [h1, Complex.mul_re, complex_self_mul_star_re]
  simp

lemma ring_riccati_k_om {R : Type*} [Ring R]
    (C Ci Rmat D Om : R)
    (hCiC : Ci * C = 1) (hCCi : C * Ci = 1) (hCC : C * C = D)
    (hRR : Rmat * Rmat = D * Om * D) :
    (Ci * Rmat * Ci) * D * (Ci * Rmat * Ci) = C * Om * C := by
  calc (Ci * Rmat * Ci) * D * (Ci * Rmat * Ci)
    _ = Ci * Rmat * (Ci * C) * (C * Ci) * Rmat * Ci := by rw [← hCC]; simp only [mul_assoc]
    _ = Ci * (Rmat * Rmat) * Ci := by rw [hCiC, hCCi]; simp only [mul_one, mul_assoc]
    _ = Ci * (D * Om * D) * Ci := by rw [hRR]
    _ = (Ci * C) * C * Om * C * (C * Ci) := by rw [← hCC]; simp only [mul_assoc]
    _ = C * Om * C := by rw [hCiC, hCCi]; simp only [one_mul, mul_one]

lemma conj_diag_sq_re {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) (d : n → ℝ) (i : n) :
    ((W * diagonal (fun r => (d r : ℂ)) * Wᴴ) i i).re =
      ∑ r : n, Complex.normSq (W i r) * d r := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Matrix.mul_apply, Finset.sum_eq_single r
    (fun b _ hb => by rw [diagonal_apply_ne _ hb, mul_zero])
    (fun hr => (hr (Finset.mem_univ r)).elim)]
  rw [diagonal_apply_eq, conjTranspose_apply, ← starRingEnd_apply]
  exact complex_self_mul_real_mul_star_re (W i r) (d r)

lemma ring_conj_k_inner {R : Type*} [Ring R]
    (UK UKd C K D Om Kd : R)
    (hU1 : UK * UKd = 1) (hU2 : UKd * K * UK = Kd) (hKOm : K * D * K = C * Om * C)
    (hCC : C * C = D) :
    UKd * (C * Om * C) * UK = Kd * (UKd * C * (C * UK)) * Kd := by
  calc UKd * (C * Om * C) * UK
    _ = UKd * (K * D * K) * UK := by rw [← hKOm]
    _ = UKd * K * (UK * UKd) * (C * C) * (UK * UKd) * K * UK := by rw [hU1, hCC]; simp only [mul_one, mul_assoc]
    _ = (UKd * K * UK) * (UKd * C * (C * UK)) * (UKd * K * UK) := by simp only [mul_assoc]
    _ = Kd * (UKd * C * (C * UK)) * Kd := by rw [hU2]

lemma ring_p_tilde_fac {R : Type*} [Ring R]
    (C Ci Rmat UK UKd KdSq : R)
    (hCiC : Ci * C = 1) (hCCi : C * Ci = 1)
    (hKsq : (Ci * Rmat * Ci) * (Ci * Rmat * Ci) = UK * KdSq * UKd) :
    Rmat * (Ci * Ci) * Rmat = (C * UK) * KdSq * (UKd * C) := by
  calc Rmat * (Ci * Ci) * Rmat
    _ = (C * Ci) * Rmat * (Ci * Ci) * Rmat * (Ci * C) := by rw [hCCi, hCiC]; simp only [one_mul, mul_one]
    _ = C * ((Ci * Rmat * Ci) * (Ci * Rmat * Ci)) * C := by simp only [mul_assoc]
    _ = C * (UK * KdSq * UKd) * C := by rw [hKsq]
    _ = (C * UK) * KdSq * (UKd * C) := by simp only [mul_assoc]

lemma ring_vinv_v {R : Type*} [Ring R] (UKd Ci C UK : R)
    (hCiC : Ci * C = 1) (hUK2 : UKd * UK = 1) :
    (UKd * Ci) * (C * UK) = 1 := by
  calc (UKd * Ci) * (C * UK)
    _ = UKd * (Ci * C) * UK := by simp only [mul_assoc]
    _ = 1 := by rw [hCiC, mul_one, hUK2]

lemma bjl_weak_majorization
    (m n : ℕ) (_hm : 2 ≤ m) (_hn : 2 ≤ n)
    (w : Fin m → ℝ) (hw_pos : ∀ j : Fin m, 0 < w j) (_hw_sum : ∑ j : Fin m, w j = 1)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ j : Fin m, (A j).PosDef)
    (Ω : Matrix (Fin n) (Fin n) ℂ) (hΩ : Ω.PosDef)
    (h_bary : Ω = ∑ j : Fin m, w j • CFC.sqrt (CFC.sqrt Ω * A j * CFC.sqrt Ω)) :
    ∃ (hQ : ((∑ j : Fin m, w j • CFC.sqrt (A j)) ^ 2).IsHermitian),
      ∀ k : ℕ, k ≤ n →
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) => i.val < k),
          hQ.eigenvalues₀ i) ≤
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) => i.val < k),
          hΩ.1.eigenvalues₀ i) := by
  classical
  -- Step A: Riccati coordinates D_j = Ω^{-1/2} P_j Ω^{-1/2}
  set Ωh : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt Ω
  set Ωhi : Matrix (Fin n) (Fin n) ℂ := invSqrt hΩ
  have hΩh_pd : Ωh.PosDef := posDef_cfc_sqrt hΩ
  have hΩh_herm : Ωh.IsHermitian := hΩh_pd.1
  have hΩhi_herm : Ωhi.IsHermitian := (invSqrt_posDef hΩ).1
  have hΩh_sq : Ωh * Ωh = Ω := CFC.sqrt_mul_sqrt_self Ω hΩ.posSemidef.nonneg
  have hΩh_inv1 : Ωh * Ωhi = 1 := cfc_sqrt_mul_invSqrt hΩ
  have hΩh_inv2 : Ωhi * Ωh = 1 := invSqrt_mul_cfc_sqrt hΩ
  have hΩhi_sq : Ωhi * Ω * Ωhi = 1 := by
    calc Ωhi * Ω * Ωhi
      _ = Ωhi * (Ωh * Ωh) * Ωhi := by rw [hΩh_sq]
      _ = (Ωhi * Ωh) * (Ωh * Ωhi) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hΩh_inv2, hΩh_inv1, Matrix.mul_one]

  let P : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => CFC.sqrt (Ωh * A j * Ωh)
  have hP_pd : ∀ j, (P j).PosDef := fun j =>
    posDef_cfc_sqrt (posDef_conj_hermitian (hA j) hΩh_herm hΩh_inv2)
  have hP_sq : ∀ j, P j * P j = Ωh * A j * Ωh := fun j =>
    CFC.sqrt_mul_sqrt_self _ (posDef_conj_hermitian (hA j) hΩh_herm hΩh_inv2).posSemidef.nonneg

  let D : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => Ωhi * P j * Ωhi
  have hD_pd : ∀ j, (D j).PosDef := fun j =>
    posDef_conj_hermitian (hP_pd j) hΩhi_herm hΩh_inv1
  have hw_povm : ∑ j : Fin m, w j • D j = 1 := by
    calc ∑ j : Fin m, w j • D j
      _ = ∑ j : Fin m, (Ωhi * (w j • P j)) * Ωhi := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          dsimp [D]
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (∑ j : Fin m, Ωhi * (w j • P j)) * Ωhi := (Finset.sum_mul Finset.univ _ Ωhi).symm
      _ = (Ωhi * (∑ j : Fin m, w j • P j)) * Ωhi := by rw [← Finset.mul_sum]
      _ = Ωhi * Ω * Ωhi := by rw [← h_bary]
      _ = 1 := hΩhi_sq

  have h_riccati : ∀ j, D j * Ω * D j = A j := by
    intro j
    calc D j * Ω * D j
      _ = (Ωhi * P j * Ωhi) * (Ωh * Ωh) * (Ωhi * P j * Ωhi) := by rw [hΩh_sq]
      _ = Ωhi * P j * ((Ωhi * Ωh) * (Ωh * Ωhi)) * P j * Ωhi := by simp only [Matrix.mul_assoc]
      _ = Ωhi * (P j * P j) * Ωhi := by
          rw [hΩh_inv2, hΩh_inv1, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Ωhi * (Ωh * A j * Ωh) * Ωhi := by rw [hP_sq j]
      _ = (Ωhi * Ωh) * A j * (Ωh * Ωhi) := by simp only [Matrix.mul_assoc]
      _ = A j := by rw [hΩh_inv2, hΩh_inv1, Matrix.one_mul, Matrix.mul_one]

  -- Step B: R_j = √A_j, C_j = √D_j, Ci_j = D_j^{-1/2}, S, Q, Ω_tilde, and SOS Ω_tilde - Q ≥ 0
  let R : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => CFC.sqrt (A j)
  have hR_pd : ∀ j, (R j).PosDef := fun j => posDef_cfc_sqrt (hA j)
  have hR_sq : ∀ j, R j * R j = A j := fun j =>
    CFC.sqrt_mul_sqrt_self (A j) (hA j).posSemidef.nonneg

  let C : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => CFC.sqrt (D j)
  let Ci : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => invSqrt (hD_pd j)
  have hC_pd : ∀ j, (C j).PosDef := fun j => posDef_cfc_sqrt (hD_pd j)
  have hCi_pd : ∀ j, (Ci j).PosDef := fun j => invSqrt_posDef (hD_pd j)
  have hC_sq : ∀ j, C j * C j = D j := fun j =>
    CFC.sqrt_mul_sqrt_self (D j) (hD_pd j).posSemidef.nonneg
  have hC_inv1 : ∀ j, C j * Ci j = 1 := fun j => cfc_sqrt_mul_invSqrt (hD_pd j)
  have hC_inv2 : ∀ j, Ci j * C j = 1 := fun j => invSqrt_mul_cfc_sqrt (hD_pd j)

  set S : Matrix (Fin n) (Fin n) ℂ := ∑ j : Fin m, w j • R j
  set Q : Matrix (Fin n) (Fin n) ℂ := S ^ 2
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [(hR_pd j).1.eq]
  have hQ_herm : Q.IsHermitian := by
    change Qᴴ = Q
    dsimp [Q]
    rw [sq, conjTranspose_mul, hS_herm.eq, ← sq]
  have hQ_eq_SS : Q = S * S := sq S

  let Ω_tilde : Matrix (Fin n) (Fin n) ℂ := ∑ j : Fin m, w j • (R j * (Ci j * Ci j) * R j)
  have h_sos_psd : (Ω_tilde - Q).PosSemidef := by
    rw [hQ_eq_SS]
    have h_sum_cc : ∑ j : Fin m, w j • (C j * C j) = 1 := by
      calc ∑ j : Fin m, w j • (C j * C j)
        _ = ∑ j : Fin m, w j • D j := Finset.sum_congr rfl (fun j _ => by rw [hC_sq j])
        _ = 1 := hw_povm
    exact dual_wasserstein_sub_qhalf_posSemidef Finset.univ w (fun j _ => le_of_lt (hw_pos j))
      R C Ci (fun j _ => (hR_pd j).1) (fun j _ => (hC_pd j).1) (fun j _ => (hCi_pd j).1)
      (fun j _ => hC_inv1 j) (fun j _ => hC_inv2 j) h_sum_cc

  -- Step C: Whitened roots K_j = Ci_j R_j Ci_j and Holevo frame V_j = C_j * UK_j
  let K : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => Ci j * R j * Ci j
  have hK_pd : ∀ j, (K j).PosDef := fun j =>
    posDef_conj_hermitian (hR_pd j) (hCi_pd j).1 (hC_inv1 j)
  have hK_riccati_om : ∀ j, K j * D j * K j = C j * Ω * C j := fun j =>
    ring_riccati_k_om (C j) (Ci j) (R j) (D j) Ω (hC_inv2 j) (hC_inv1 j) (hC_sq j)
      (by rw [hR_sq j, h_riccati j])

  let UK : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => ((hK_pd j).1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let κ : Fin m → Fin n → ℝ := fun j => (hK_pd j).1.eigenvalues
  have hUK_unit1 : ∀ j, UK j * (UK j)ᴴ = 1 := fun j => by
    simpa [UK, star_eq_conjTranspose] using Unitary.coe_mul_star_self (hK_pd j).1.eigenvectorUnitary
  have hUK_unit2 : ∀ j, (UK j)ᴴ * UK j = 1 := fun j => by
    simpa [UK, star_eq_conjTranspose] using Unitary.coe_star_mul_self (hK_pd j).1.eigenvectorUnitary
  have hK_spec : ∀ j, K j = UK j * diagonal (Complex.ofReal ∘ κ j) * (UK j)ᴴ := fun j => by
    simpa [UK, κ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc]
      using (hK_pd j).1.spectral_theorem

  let V : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => C j * UK j
  have hV_dag : ∀ j, (V j)ᴴ = (UK j)ᴴ * C j := fun j => by
    simp [V, conjTranspose_mul, (hC_pd j).1.eq]
  have hV_outer : ∀ j, V j * (V j)ᴴ = D j := by
    intro j
    calc V j * (V j)ᴴ
      _ = (C j * UK j) * ((UK j)ᴴ * C j) := by rw [hV_dag j]
      _ = C j * (UK j * (UK j)ᴴ) * C j := by simp only [Matrix.mul_assoc]
      _ = D j := by rw [hUK_unit1 j, Matrix.mul_one, hC_sq j]
  have hKV_om : ∀ j, (V j)ᴴ * Ω * V j =
      diagonal (Complex.ofReal ∘ κ j) * ((V j)ᴴ * V j) * diagonal (Complex.ofReal ∘ κ j) := by
    intro j
    have h1 : (V j)ᴴ * Ω * V j = (UK j)ᴴ * (C j * Ω * C j) * UK j := by
      rw [hV_dag j]; simp only [V, Matrix.mul_assoc]
    have h2 : (UK j)ᴴ * K j * UK j = diagonal (Complex.ofReal ∘ κ j) := by
      have hspec := hK_spec j
      calc (UK j)ᴴ * K j * UK j
        _ = (UK j)ᴴ * (UK j * diagonal (Complex.ofReal ∘ κ j) * (UK j)ᴴ) * UK j := by congr 2
        _ = ((UK j)ᴴ * UK j) * diagonal (Complex.ofReal ∘ κ j) * ((UK j)ᴴ * UK j) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal (Complex.ofReal ∘ κ j) := by rw [hUK_unit2 j, Matrix.one_mul, Matrix.mul_one]
    have h3 : (V j)ᴴ * V j = (UK j)ᴴ * C j * (C j * UK j) := by
      rw [hV_dag j]
    rw [h1, h3]
    exact ring_conj_k_inner (UK j) (UK j)ᴴ (C j) (K j) (D j) Ω (diagonal (Complex.ofReal ∘ κ j))
      (hUK_unit1 j) h2 (hK_riccati_om j) (hC_sq j)

  have hP_tilde_eq : ∀ j, R j * (Ci j * Ci j) * R j =
      V j * diagonal (fun r => (((κ j r) ^ 2 : ℝ) : ℂ)) * (V j)ᴴ := by
    intro j
    have hK_sq : K j * K j = UK j * diagonal (fun r => (((κ j r) ^ 2 : ℝ) : ℂ)) * (UK j)ᴴ := by
      have hspec := hK_spec j
      have hdd : diagonal (Complex.ofReal ∘ κ j) * diagonal (Complex.ofReal ∘ κ j) =
          diagonal (fun r => (((κ j r) ^ 2 : ℝ) : ℂ)) := by
        rw [diagonal_mul_diagonal]
        ext a b
        by_cases hab : a = b
        · subst hab; simp [Function.comp_apply, sq]
        · simp [hab]
      calc K j * K j
        _ = (UK j * diagonal (Complex.ofReal ∘ κ j) * (UK j)ᴴ) *
            (UK j * diagonal (Complex.ofReal ∘ κ j) * (UK j)ᴴ) := by
            rw [hK_spec j]
        _ = UK j * (diagonal (Complex.ofReal ∘ κ j) * ((UK j)ᴴ * UK j) * diagonal (Complex.ofReal ∘ κ j)) * (UK j)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = UK j * diagonal (fun r => (((κ j r) ^ 2 : ℝ) : ℂ)) * (UK j)ᴴ := by
            rw [hUK_unit2 j, Matrix.mul_one, hdd]
    rw [hV_dag j]
    exact ring_p_tilde_fac (C j) (Ci j) (R j) (UK j) (UK j)ᴴ
      (diagonal (fun r => (((κ j r) ^ 2 : ℝ) : ℂ))) (hC_inv2 j) (hC_inv1 j) hK_sq

  let ν : Fin m → Fin n → ℝ := fun j r => (((V j)ᴴ * V j) r r).re
  have hν_pos : ∀ j r, 0 < ν j r := by
    intro j r
    have h_vpd : ((V j)ᴴ * V j).PosDef := by
      rw [posDef_iff_vec]
      refine ⟨(posSemidef_conjTranspose_mul_self (V j)).isHermitian, ?_⟩
      intro x hx
      have h_vx : V j *ᵥ x ≠ 0 := by
        intro h0
        have hinv : ((UK j)ᴴ * Ci j) * V j = 1 :=
          ring_vinv_v (UK j)ᴴ (Ci j) (C j) (UK j) (hC_inv2 j) (hUK_unit2 j)
        have : ((UK j)ᴴ * Ci j) *ᵥ (V j *ᵥ x) = 0 := by rw [h0, mulVec_zero]
        rw [mulVec_mulVec, hinv, one_mulVec] at this
        exact hx this
      have h_ip : star x ⬝ᵥ ((V j)ᴴ * V j) *ᵥ x =
          star (V j *ᵥ x) ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ (V j *ᵥ x) := by
        calc star x ⬝ᵥ ((V j)ᴴ * V j) *ᵥ x
          _ = star x ⬝ᵥ ((V j)ᴴ *ᵥ (V j *ᵥ x)) := by rw [mulVec_mulVec]
          _ = star x ᵥ* (V j)ᴴ ⬝ᵥ (V j *ᵥ x) := by rw [dotProduct_mulVec]
          _ = star (V j *ᵥ x) ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ (V j *ᵥ x) := by
              have hs : star (V j *ᵥ x) = star x ᵥ* (V j)ᴴ := by
                rw [star_mulVec]
              rw [← hs, one_mulVec]
      rw [h_ip]
      exact (posDef_iff_vec.mp (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℂ).PosDef)).2 (V j *ᵥ x) h_vx
    have h_s : 0 < star (Pi.single r (1 : ℂ)) ⬝ᵥ ((V j)ᴴ * V j) *ᵥ Pi.single r 1 :=
      (posDef_iff_vec.mp h_vpd).2 (Pi.single r 1) (by
        intro h0
        have := congr_fun h0 r
        simp at this)
    have h_eq : star (Pi.single r (1 : ℂ)) ⬝ᵥ ((V j)ᴴ * V j) *ᵥ Pi.single r 1 = ((V j)ᴴ * V j) r r := by
      simp [mulVec_single]
    rw [h_eq] at h_s
    exact (Complex.pos_iff.mp h_s).1

  -- Step D: Eigenbases of Q and Ω, doubly stochastic coupling Mmat, and Abel pivot closure
  set N : ℕ := Fintype.card (Fin n)
  let σ : Fin N ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin N)
  set UQ : Matrix (Fin n) (Fin n) ℂ := (hQ_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  set UΩ : Matrix (Fin n) (Fin n) ℂ := (hΩ.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hUQ_unit : UQ * UQᴴ = 1 := by
    simpa [UQ, star_eq_conjTranspose] using Unitary.coe_mul_star_self hQ_herm.eigenvectorUnitary
  have hUΩ_unit : UΩ * UΩᴴ = 1 := by
    simpa [UΩ, star_eq_conjTranspose] using Unitary.coe_mul_star_self hΩ.1.eigenvectorUnitary

  have h_q_le_tilde : ∀ a : Fin N, hQ_herm.eigenvalues₀ a ≤ ((UQᴴ * Ω_tilde * UQ) (σ a) (σ a)).re := by
    intro a
    rw [eig0_eq_conj_diag hQ_herm a]
    have h_diff_psd : (UQᴴ * (Ω_tilde - Q) * UQ).PosSemidef := by
      have h_eq : UQᴴ * (Ω_tilde - Q) * UQ = UQᴴ * (Ω_tilde - Q) * (UQᴴ)ᴴ := by
        simp [conjTranspose_conjTranspose]
      rw [h_eq]
      exact h_sos_psd.mul_mul_conjTranspose_same UQᴴ
    have h_diag := posSemidef_diag_re_nonneg h_diff_psd (σ a)
    have h_sub : (UQᴴ * (Ω_tilde - Q) * UQ) (σ a) (σ a) =
        (UQᴴ * Ω_tilde * UQ) (σ a) (σ a) - (UQᴴ * Q * UQ) (σ a) (σ a) := by
      rw [mul_sub, sub_mul]; rfl
    rw [h_sub, Complex.sub_re] at h_diag
    linarith

  let Mmat : Fin N → Fin N → ℝ := fun a b =>
    ∑ j : Fin m, ∑ r : Fin n,
      (w j / ν j r) * Complex.normSq ((UQᴴ * V j) (σ a) r) * Complex.normSq (((V j)ᴴ * UΩ) r (σ b))

  have hM_nonneg : ∀ a b : Fin N, 0 ≤ Mmat a b := fun a b =>
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun r _ =>
      mul_nonneg (mul_nonneg (div_nonneg (le_of_lt (hw_pos j)) (le_of_lt (hν_pos j r)))
        (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)))

  have h_sum_UΩ_normSq : ∀ j r, (∑ s : Fin n, Complex.normSq (((V j)ᴴ * UΩ) r s)) = ν j r := by
    intro j r
    have h1 : ((V j)ᴴ * UΩ) * ((V j)ᴴ * UΩ)ᴴ = (V j)ᴴ * V j := by
      have h_dag2 : ((V j)ᴴ * UΩ)ᴴ = UΩᴴ * V j := by
        rw [conjTranspose_mul, hV_dag j, conjTranspose_mul, conjTranspose_conjTranspose, (hC_pd j).1.eq]
      calc ((V j)ᴴ * UΩ) * ((V j)ᴴ * UΩ)ᴴ
        _ = (V j)ᴴ * UΩ * (UΩᴴ * V j) := by rw [h_dag2]
        _ = (V j)ᴴ * (UΩ * UΩᴴ) * V j := by simp only [Matrix.mul_assoc]
        _ = (V j)ᴴ * V j := by rw [hUΩ_unit, Matrix.mul_one]
    have hentry := congr_fun (congr_fun h1 r) r
    have hre := congr_arg Complex.re hentry
    dsimp [ν]
    rw [← hre, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [conjTranspose_apply, ← starRingEnd_apply]
    exact (complex_self_mul_star_re (((V j)ᴴ * UΩ) r s)).symm

  have h_sum_UQ_normSq : ∀ j r, (∑ p : Fin n, Complex.normSq ((UQᴴ * V j) p r)) = ν j r := by
    intro j r
    have h1 : (UQᴴ * V j)ᴴ * (UQᴴ * V j) = (V j)ᴴ * V j := by
      calc (UQᴴ * V j)ᴴ * (UQᴴ * V j)
        _ = ((V j)ᴴ * UQ) * (UQᴴ * V j) := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
        _ = (V j)ᴴ * (UQ * UQᴴ) * V j := by simp only [Matrix.mul_assoc]
        _ = (V j)ᴴ * V j := by rw [hUQ_unit, Matrix.mul_one]
    have hentry := congr_fun (congr_fun h1 r) r
    have hre := congr_arg Complex.re hentry
    dsimp [ν]
    rw [← hre, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [conjTranspose_apply, ← starRingEnd_apply]
    exact (complex_mul_star_self_re ((UQᴴ * V j) p r)).symm

  have h_row : ∀ a : Fin N, (∑ b : Fin N, Mmat a b) = 1 := by
    intro a
    dsimp [Mmat]
    calc (∑ b : Fin N, ∑ j : Fin m, ∑ r : Fin n,
        (w j / ν j r) * Complex.normSq ((UQᴴ * V j) (σ a) r) * Complex.normSq (((V j)ᴴ * UΩ) r (σ b)))
      _ = ∑ j : Fin m, ∑ r : Fin n, ∑ b : Fin N,
          ((w j / ν j r) * Complex.normSq ((UQᴴ * V j) (σ a) r)) * Complex.normSq (((V j)ᴴ * UΩ) r (σ b)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = ∑ j : Fin m, ∑ r : Fin n,
          ((w j / ν j r) * Complex.normSq ((UQᴴ * V j) (σ a) r)) *
            (∑ b : Fin N, Complex.normSq (((V j)ᴴ * UΩ) r (σ b))) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun r _ => ?_))
          rw [← Finset.mul_sum]
      _ = ∑ j : Fin m, ∑ r : Fin n, w j * Complex.normSq ((UQᴴ * V j) (σ a) r) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun r _ => ?_))
          have h_σ : (∑ b : Fin N, Complex.normSq (((V j)ᴴ * UΩ) r (σ b))) =
              ∑ s : Fin n, Complex.normSq (((V j)ᴴ * UΩ) r s) :=
            Equiv.sum_comp σ (fun s => Complex.normSq (((V j)ᴴ * UΩ) r s))
          rw [h_σ, h_sum_UΩ_normSq j r]
          have hne : ν j r ≠ 0 := ne_of_gt (hν_pos j r)
          field_simp [hne]
      _ = ∑ j : Fin m, w j * (∑ r : Fin n, Complex.normSq ((UQᴴ * V j) (σ a) r)) := by
          refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum Finset.univ _ _).symm)
      _ = ∑ j : Fin m, w j * (((UQᴴ * D j * UQ) (σ a) (σ a)).re) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          congr 1
          have h1 : (UQᴴ * V j) * (UQᴴ * V j)ᴴ = UQᴴ * D j * UQ := by
            calc (UQᴴ * V j) * (UQᴴ * V j)ᴴ
              _ = UQᴴ * V j * ((V j)ᴴ * UQ) := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
              _ = UQᴴ * (V j * (V j)ᴴ) * UQ := by simp only [Matrix.mul_assoc]
              _ = UQᴴ * D j * UQ := by rw [hV_outer j]
          have hentry := congr_fun (congr_fun h1 (σ a)) (σ a)
          have hre := congr_arg Complex.re hentry
          rw [← hre, Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [conjTranspose_apply, ← starRingEnd_apply]
          exact (complex_self_mul_star_re ((UQᴴ * V j) (σ a) r)).symm
      _ = ((UQᴴ * (∑ j : Fin m, w j • D j) * UQ) (σ a) (σ a)).re := by
          have h_pull : UQᴴ * (∑ j : Fin m, w j • D j) * UQ =
              ∑ j : Fin m, w j • (UQᴴ * D j * UQ) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [h_pull]
          simp only [Matrix.sum_apply, Complex.re_sum, Matrix.smul_apply, Complex.real_smul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ = 1 := by
          rw [hw_povm, Matrix.mul_one]
          have h11 : UQᴴ * UQ = 1 := by
            simpa [UQ, star_eq_conjTranspose] using Unitary.coe_star_mul_self hQ_herm.eigenvectorUnitary
          rw [h11]
          simp

  have h_col : ∀ b : Fin N, (∑ a : Fin N, Mmat a b) = 1 := by
    intro b
    dsimp [Mmat]
    calc (∑ a : Fin N, ∑ j : Fin m, ∑ r : Fin n,
        (w j / ν j r) * Complex.normSq ((UQᴴ * V j) (σ a) r) * Complex.normSq (((V j)ᴴ * UΩ) r (σ b)))
      _ = ∑ j : Fin m, ∑ r : Fin n, ∑ a : Fin N,
          ((w j / ν j r) * Complex.normSq (((V j)ᴴ * UΩ) r (σ b))) * Complex.normSq ((UQᴴ * V j) (σ a) r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun a _ => by ring))
      _ = ∑ j : Fin m, ∑ r : Fin n,
          ((w j / ν j r) * Complex.normSq (((V j)ᴴ * UΩ) r (σ b))) *
            (∑ a : Fin N, Complex.normSq ((UQᴴ * V j) (σ a) r)) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun r _ => ?_))
          rw [← Finset.mul_sum]
      _ = ∑ j : Fin m, ∑ r : Fin n, w j * Complex.normSq (((V j)ᴴ * UΩ) r (σ b)) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun r _ => ?_))
          have h_σ : (∑ a : Fin N, Complex.normSq ((UQᴴ * V j) (σ a) r)) =
              ∑ p : Fin n, Complex.normSq ((UQᴴ * V j) p r) :=
            Equiv.sum_comp σ (fun p => Complex.normSq ((UQᴴ * V j) p r))
          rw [h_σ, h_sum_UQ_normSq j r]
          have hne : ν j r ≠ 0 := ne_of_gt (hν_pos j r)
          field_simp [hne]
      _ = ∑ j : Fin m, w j * (∑ r : Fin n, Complex.normSq (((V j)ᴴ * UΩ) r (σ b))) := by
          refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum Finset.univ _ _).symm)
      _ = ∑ j : Fin m, w j * (((UΩᴴ * D j * UΩ) (σ b) (σ b)).re) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          congr 1
          have h1 : ((V j)ᴴ * UΩ)ᴴ * ((V j)ᴴ * UΩ) = UΩᴴ * D j * UΩ := by
            calc ((V j)ᴴ * UΩ)ᴴ * ((V j)ᴴ * UΩ)
              _ = (UΩᴴ * V j) * ((V j)ᴴ * UΩ) := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
              _ = UΩᴴ * (V j * (V j)ᴴ) * UΩ := by simp only [Matrix.mul_assoc]
              _ = UΩᴴ * D j * UΩ := by rw [hV_outer j]
          have hentry := congr_fun (congr_fun h1 (σ b)) (σ b)
          have hre := congr_arg Complex.re hentry
          rw [← hre, Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [conjTranspose_apply, ← starRingEnd_apply]
          exact (complex_mul_star_self_re (((V j)ᴴ * UΩ) r (σ b))).symm
      _ = ((UΩᴴ * (∑ j : Fin m, w j • D j) * UΩ) (σ b) (σ b)).re := by
          have h_pull : UΩᴴ * (∑ j : Fin m, w j • D j) * UΩ =
              ∑ j : Fin m, w j • (UΩᴴ * D j * UΩ) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [h_pull]
          simp only [Matrix.sum_apply, Complex.re_sum, Matrix.smul_apply, Complex.real_smul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ = 1 := by
          rw [hw_povm, Matrix.mul_one]
          have h11 : UΩᴴ * UΩ = 1 := by
            simpa [UΩ, star_eq_conjTranspose] using Unitary.coe_star_mul_self hΩ.1.eigenvectorUnitary
          rw [h11]
          simp

  have h_spectral_Ω : Ω = UΩ * diagonal (Complex.ofReal ∘ hΩ.1.eigenvalues) * UΩᴴ := by
    simpa [UΩ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc]
      using hΩ.1.spectral_theorem

  have h_sum_b_om : ∀ j r,
      (∑ b : Fin N, Complex.normSq (((V j)ᴴ * UΩ) r (σ b)) * hΩ.1.eigenvalues₀ b) =
      (κ j r) ^ 2 * ν j r := by
    intro j r
    have h_σ : (∑ b : Fin N, Complex.normSq (((V j)ᴴ * UΩ) r (σ b)) * hΩ.1.eigenvalues₀ b) =
        ∑ s : Fin n, Complex.normSq (((V j)ᴴ * UΩ) r s) * hΩ.1.eigenvalues s := by
      have h_eq_fn : (fun b : Fin N => Complex.normSq (((V j)ᴴ * UΩ) r (σ b)) * hΩ.1.eigenvalues₀ b) =
          (fun b : Fin N => Complex.normSq (((V j)ᴴ * UΩ) r (σ b)) * hΩ.1.eigenvalues (σ b)) := by
        ext b
        congr 1
        simp [Matrix.IsHermitian.eigenvalues, σ]
      rw [h_eq_fn]
      exact Equiv.sum_comp σ (fun s => Complex.normSq (((V j)ᴴ * UΩ) r s) * hΩ.1.eigenvalues s)
    rw [h_σ]
    have h_diag_om : ((V j)ᴴ * UΩ) * diagonal (Complex.ofReal ∘ hΩ.1.eigenvalues) * ((V j)ᴴ * UΩ)ᴴ =
        (V j)ᴴ * Ω * V j := by
      have h_dag2 : ((V j)ᴴ * UΩ)ᴴ = UΩᴴ * V j := by
        rw [conjTranspose_mul, hV_dag j, conjTranspose_mul, conjTranspose_conjTranspose, (hC_pd j).1.eq]
      calc ((V j)ᴴ * UΩ) * diagonal (Complex.ofReal ∘ hΩ.1.eigenvalues) * ((V j)ᴴ * UΩ)ᴴ
        _ = (V j)ᴴ * (UΩ * diagonal (Complex.ofReal ∘ hΩ.1.eigenvalues) * UΩᴴ) * V j := by
            rw [h_dag2]; simp only [Matrix.mul_assoc]
        _ = (V j)ᴴ * Ω * V j := by rw [← h_spectral_Ω]
    have h_lhs_re : ((((V j)ᴴ * Ω * V j) r r)).re =
        ∑ s : Fin n, Complex.normSq (((V j)ᴴ * UΩ) r s) * hΩ.1.eigenvalues s := by
      rw [← h_diag_om]
      exact conj_diag_sq_re ((V j)ᴴ * UΩ) hΩ.1.eigenvalues r
    rw [← h_lhs_re, hKV_om j]
    have h_rr : ((diagonal (Complex.ofReal ∘ κ j) * ((V j)ᴴ * V j) *
        diagonal (Complex.ofReal ∘ κ j)) r r) =
        ((κ j r : ℂ) * ((V j)ᴴ * V j) r r * (κ j r : ℂ)) := by
      simp [diagonal_mul, mul_diagonal]
    rw [h_rr]
    have h_re_calc : ((κ j r : ℂ) * ((V j)ᴴ * V j) r r * (κ j r : ℂ)).re =
        (κ j r) ^ 2 * (((V j)ᴴ * V j) r r).re := by
      have : ((κ j r : ℂ) * ((V j)ᴴ * V j) r r * (κ j r : ℂ)) =
          ((((κ j r) ^ 2 : ℝ) : ℂ) * ((V j)ᴴ * V j) r r) := by
        push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h_re_calc]

  have h_chan_entry : ∀ a : Fin N,
      (∑ b : Fin N, Mmat a b * hΩ.1.eigenvalues₀ b) = ((UQᴴ * Ω_tilde * UQ) (σ a) (σ a)).re := by
    intro a
    dsimp [Mmat]
    calc (∑ b : Fin N, (∑ j : Fin m, ∑ r : Fin n,
        (w j / ν j r) * Complex.normSq ((UQᴴ * V j) (σ a) r) *
          Complex.normSq (((V j)ᴴ * UΩ) r (σ b))) * hΩ.1.eigenvalues₀ b)
      _ = ∑ j : Fin m, ∑ r : Fin n, ∑ b : Fin N,
          ((w j / ν j r) * Complex.normSq ((UQᴴ * V j) (σ a) r)) *
            (Complex.normSq (((V j)ᴴ * UΩ) r (σ b)) * hΩ.1.eigenvalues₀ b) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun b _ => by ring))
      _ = ∑ j : Fin m, ∑ r : Fin n,
          ((w j / ν j r) * Complex.normSq ((UQᴴ * V j) (σ a) r)) *
            (∑ b : Fin N, Complex.normSq (((V j)ᴴ * UΩ) r (σ b)) * hΩ.1.eigenvalues₀ b) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun r _ => ?_))
          rw [← Finset.mul_sum]
      _ = ∑ j : Fin m, ∑ r : Fin n, w j * (Complex.normSq ((UQᴴ * V j) (σ a) r) * (κ j r) ^ 2) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun r _ => ?_))
          rw [h_sum_b_om j r]
          have hne : ν j r ≠ 0 := ne_of_gt (hν_pos j r)
          field_simp [hne]
      _ = ∑ j : Fin m, w j * ((UQᴴ * (R j * (Ci j * Ci j) * R j) * UQ) (σ a) (σ a)).re := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.mul_sum]
          congr 1
          rw [hP_tilde_eq j]
          have h_vdag : (V j)ᴴ * UQ = (UQᴴ * V j)ᴴ := by
            calc (V j)ᴴ * UQ
              _ = (V j)ᴴ * (UQᴴ)ᴴ := by rw [conjTranspose_conjTranspose]
              _ = (UQᴴ * V j)ᴴ := (conjTranspose_mul UQᴴ (V j)).symm
          have h_conj : UQᴴ * (V j * diagonal (fun r => (((κ j r) ^ 2 : ℝ) : ℂ)) * (V j)ᴴ) * UQ =
              (UQᴴ * V j) * diagonal (fun r => (((κ j r) ^ 2 : ℝ) : ℂ)) * (UQᴴ * V j)ᴴ := by
            rw [← h_vdag]; simp only [Matrix.mul_assoc]
          rw [h_conj]
          exact (conj_diag_sq_re (UQᴴ * V j) (fun r => (κ j r) ^ 2) (σ a)).symm
      _ = ((UQᴴ * Ω_tilde * UQ) (σ a) (σ a)).re := by
          have h_pull : UQᴴ * Ω_tilde * UQ =
              ∑ j : Fin m, w j • (UQᴴ * (R j * (Ci j * Ci j) * R j) * UQ) := by
            dsimp [Ω_tilde]
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp only [Matrix.mul_smul, Matrix.smul_mul]
          rw [h_pull]
          simp only [Matrix.sum_apply, Complex.re_sum, Matrix.smul_apply, Complex.real_smul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

  refine ⟨hQ_herm, fun k hk => ?_⟩
  let S_k : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val < k)
  have h1 : (∑ a ∈ S_k, hQ_herm.eigenvalues₀ a) ≤ ∑ a ∈ S_k, ∑ b : Fin N, Mmat a b * hΩ.1.eigenvalues₀ b := by
    refine Finset.sum_le_sum (fun a _ => ?_)
    rw [h_chan_entry a]
    exact h_q_le_tilde a
  have h2 := abel_pivot_majorization Mmat hM_nonneg h_row h_col hΩ.1.eigenvalues₀ hΩ.1.eigenvalues₀_antitone k
    (by simpa [N, Fintype.card_fin] using hk)
  exact le_trans h1 h2

end BJLProof

theorem main_proof : TargetStatement := by
  intro m n hm hn w hw_pos hw_sum A hA Ω hΩ h_bary
  exact BJLProof.bjl_weak_majorization m n hm hn w hw_pos hw_sum A hA Ω hΩ h_bary

end BJLProofSection
end __StandaloneProof

theorem verified_result : _root_.TargetStatement := main_proof
