import Mathlib.Analysis.Matrix.Order

/-! Standalone Lean 4 Verification Bundle (Statement + Proof) -/

section __StandaloneSpec

open Matrix
open scoped MatrixOrder ComplexOrder BigOperators

/-- Audenaert–Kittaneh Conjecture (Banach Center Publ. 112, 2017; arXiv:1201.5232v3, Sec. 8.3, eq. (47))
with universal constant `c = 1`:
For every `m ≥ 3`, `d ≥ 2`, and positive semidefinite complex matrices `A : Fin m → Matrix (Fin d) (Fin d) ℂ`,
`∑ j, Re(Tr(A_j)) - Re(Tr(√(∑ j, A_j^2))) ≤ ∑_{j < k} (Re(Tr(A_j + A_k)) - Re(Tr(√((A_j - A_k)ᴴ (A_j - A_k)))))`. -/
def TargetStatement : Prop :=
  ∀ (m d : ℕ), 3 ≤ m → 2 ≤ d →
    ∀ (A : Fin m → Matrix (Fin d) (Fin d) ℂ),
      (∀ j : Fin m, (A j).PosSemidef) →
      (∑ j : Fin m, ((A j).trace).re) -
          ((CFC.sqrt (∑ j : Fin m, (A j) ^ 2)).trace).re ≤
        ∑ p : {p : Fin m × Fin m // p.1 < p.2},
          (((A p.1.1 + A p.1.2).trace).re -
            ((CFC.sqrt ((A p.1.1 - A p.1.2)ᴴ * (A p.1.1 - A p.1.2))).trace).re)
end __StandaloneSpec

section __StandaloneProof

open Matrix Unitary
open scoped MatrixOrder ComplexOrder BigOperators

noncomputable section AudenaertKittanehSection

namespace AudenaertKittanehProof

lemma complex_zero_le_ofReal {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

lemma normSq_star (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := by
  simp

lemma sum_subtype_eq_sum_if {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    {β : Type*} [AddCommMonoid β] (g : α → β) :
    (∑ p : {x : α // P x}, g p.1) = ∑ x : α, if P x then g x else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (p : {x : α // P x}) _ ↦ p.1) ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
  · intro p₁ _ p₂ _ h; exact Subtype.ext h
  · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

lemma trace_fromBlocks_eq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix α β ℂ) (C : Matrix β α ℂ) (D : Matrix β β ℂ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, diag, Fintype.sum_sum_type]

lemma trace_mul_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (v : ι → ℂ) :
    (X * diagonal v).trace = ∑ i : ι, X i i * v i := by
  simp [Matrix.trace, diag, mul_diagonal]

lemma ring_helstrom_alg {R : Type*} [Ring R] (A B P : R) :
    (A + B) - (1 - (P + P)) * (A - B) = (P * A + (1 - P) * B) + (P * A + (1 - P) * B) := by
  noncomm_ring

lemma ring_lyapunov_double {R : Type*} [Ring R] (S D1 : R) :
    (S * S - D1 * D1) + (S * S - D1 * D1) =
      (D1 * (S - D1) + (S - D1) * D1) + (S * (S - D1) + (S - D1) * S) := by
  noncomm_ring

lemma ring_conj_sub_one {R : Type*} [Ring R] (Dsq Amat : R) :
    Dsq * (Amat - 1) * Dsq = Dsq * Amat * Dsq - Dsq * Dsq := by
  noncomm_ring

lemma ring_trace_comm_1 {R : Type*} [Ring R] (Amat D1 : R) :
    (Amat - 1) * ((Amat - 1) * Amat * D1) = (Amat - 1) * Amat * (Amat - 1) * D1 := by
  noncomm_ring

lemma ring_trace_comm_2 {R : Type*} [Ring R] (Amat D1 : R) :
    Amat * ((Amat - 1) * (Amat - 1) * D1) = (Amat - 1) * Amat * (Amat - 1) * D1 := by
  noncomm_ring

/-! ### 1. Spectral Characterization of `CFC.sqrt` and Rectangular `Tr(√(W Wᴴ)) = Tr(√(Wᴴ W))` -/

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
    calc
      (U * D * Uᴴ) * (U * D * Uᴴ) = U * (D * (Uᴴ * U) * D) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]
      _ = U * diagonal (Complex.ofReal ∘ hH.1.eigenvalues) * Uᴴ := by rw [hDD]
      _ = H := by
        have hspec := hH.1.spectral_theorem
        simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using hspec.symm
  exact (CFC.sqrt_eq_iff H (U * D * Uᴴ) hH.nonneg hUDU_psd.nonneg).mpr hsq

lemma trace_re_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    ((CFC.sqrt H).trace).re = ∑ i : ι, Real.sqrt (hH.1.eigenvalues i) := by
  rw [cfc_sqrt_eq_spectral hH]
  set U : Matrix ι ι ℂ := (hH.1.eigenvectorUnitary : Matrix ι ι ℂ)
  set D : Matrix ι ι ℂ := diagonal (fun i ↦ (Real.sqrt (hH.1.eigenvalues i) : ℂ))
  have hUU : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.1.eigenvectorUnitary
  have htr : (U * D * Uᴴ).trace = D.trace := by
    rw [Matrix.trace_mul_comm (U * D) Uᴴ, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [htr, trace_diagonal]
  simp

def inlProj (α β : Type*) [DecidableEq α] : Matrix (α ⊕ β) α ℂ :=
  Matrix.of fun s j ↦ Sum.casesOn s (fun i ↦ if i = j then 1 else 0) (fun _ ↦ 0)

def inrProj (α β : Type*) [DecidableEq β] : Matrix (α ⊕ β) β ℂ :=
  Matrix.of fun s j ↦ Sum.casesOn s (fun _ ↦ 0) (fun i ↦ if i = j then 1 else 0)

lemma inlProj_mul_conjTranspose {α β : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    inlProj α β * M * (inlProj α β)ᴴ = fromBlocks M (0 : Matrix α β ℂ) (0 : Matrix β α ℂ) (0 : Matrix β β ℂ) := by
  ext (i | i) (j | j) <;> simp [inlProj, Matrix.mul_apply, conjTranspose_apply]

lemma inrProj_mul_conjTranspose {α β : Type*} [Fintype β] [DecidableEq β] (N : Matrix β β ℂ) :
    inrProj α β * N * (inrProj α β)ᴴ = fromBlocks (0 : Matrix α α ℂ) (0 : Matrix α β ℂ) (0 : Matrix β α ℂ) N := by
  ext (i | i) (j | j) <;> simp [inrProj, Matrix.mul_apply, conjTranspose_apply]

lemma cfc_sqrt_fromBlocks_11 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) :
    CFC.sqrt (fromBlocks M (0 : Matrix α β ℂ) (0 : Matrix β α ℂ) (0 : Matrix β β ℂ)) =
      fromBlocks (CFC.sqrt M) (0 : Matrix α β ℂ) (0 : Matrix β α ℂ) (0 : Matrix β β ℂ) := by
  have hFB_psd : (fromBlocks M (0 : Matrix α β ℂ) (0 : Matrix β α ℂ) (0 : Matrix β β ℂ)).PosSemidef := by
    rw [← inlProj_mul_conjTranspose M]
    exact hM.mul_mul_conjTranspose_same _
  have hS_psd : (CFC.sqrt M).PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hFBS_psd : (fromBlocks (CFC.sqrt M) (0 : Matrix α β ℂ) (0 : Matrix β α ℂ) (0 : Matrix β β ℂ)).PosSemidef := by
    rw [← inlProj_mul_conjTranspose (CFC.sqrt M)]
    exact hS_psd.mul_mul_conjTranspose_same _
  apply (CFC.sqrt_eq_iff _ _ hFB_psd.nonneg hFBS_psd.nonneg).mpr
  rw [fromBlocks_multiply]
  simp [CFC.sqrt_mul_sqrt_self M hM.nonneg]

lemma cfc_sqrt_fromBlocks_22 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {N : Matrix β β ℂ} (hN : N.PosSemidef) :
    CFC.sqrt (fromBlocks (0 : Matrix α α ℂ) (0 : Matrix α β ℂ) (0 : Matrix β α ℂ) N) =
      fromBlocks (0 : Matrix α α ℂ) (0 : Matrix α β ℂ) (0 : Matrix β α ℂ) (CFC.sqrt N) := by
  have hFB_psd : (fromBlocks (0 : Matrix α α ℂ) (0 : Matrix α β ℂ) (0 : Matrix β α ℂ) N).PosSemidef := by
    rw [← inrProj_mul_conjTranspose N]
    exact hN.mul_mul_conjTranspose_same _
  have hS_psd : (CFC.sqrt N).PosSemidef := (CFC.sqrt_nonneg N).posSemidef
  have hFBS_psd : (fromBlocks (0 : Matrix α α ℂ) (0 : Matrix α β ℂ) (0 : Matrix β α ℂ) (CFC.sqrt N)).PosSemidef := by
    rw [← inrProj_mul_conjTranspose (CFC.sqrt N)]
    exact hS_psd.mul_mul_conjTranspose_same _
  apply (CFC.sqrt_eq_iff _ _ hFB_psd.nonneg hFBS_psd.nonneg).mpr
  rw [fromBlocks_multiply]
  simp [CFC.sqrt_mul_sqrt_self N hN.nonneg]

/-- Lemma L3(i): `Tr(√(W Wᴴ)) = Tr(√(Wᴴ W))` for any rectangular complex matrix `W`. -/
lemma trace_re_cfc_sqrt_mul_conjTranspose_comm {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (W : Matrix α β ℂ) :
    ((CFC.sqrt (W * Wᴴ)).trace).re = ((CFC.sqrt (Wᴴ * W)).trace).re := by
  set Wtilde : Matrix (α ⊕ β) (α ⊕ β) ℂ := fromBlocks 0 W 0 0
  have h1 : Wtilde * Wtildeᴴ = fromBlocks (W * Wᴴ) (0 : Matrix α β ℂ) (0 : Matrix β α ℂ) (0 : Matrix β β ℂ) := by
    simp [Wtilde, fromBlocks_conjTranspose, fromBlocks_multiply]
  have h2 : Wtildeᴴ * Wtilde = fromBlocks (0 : Matrix α α ℂ) (0 : Matrix α β ℂ) (0 : Matrix β α ℂ) (Wᴴ * W) := by
    simp [Wtilde, fromBlocks_conjTranspose, fromBlocks_multiply]
  have hpsd1 : (Wtilde * Wtildeᴴ).PosSemidef := posSemidef_self_mul_conjTranspose Wtilde
  have hpsd2 : (Wtildeᴴ * Wtilde).PosSemidef := posSemidef_conjTranspose_mul_self Wtilde
  have heig : hpsd1.1.eigenvalues = hpsd2.1.eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff]
    exact Matrix.charpoly_mul_comm Wtilde Wtildeᴴ
  have htr_eq : ((CFC.sqrt (Wtilde * Wtildeᴴ)).trace).re =
      ((CFC.sqrt (Wtildeᴴ * Wtilde)).trace).re := by
    rw [trace_re_cfc_sqrt hpsd1, trace_re_cfc_sqrt hpsd2, heig]
  rw [h1, cfc_sqrt_fromBlocks_11 (posSemidef_self_mul_conjTranspose W), trace_fromBlocks_eq] at htr_eq
  rw [h2, cfc_sqrt_fromBlocks_22 (posSemidef_conjTranspose_mul_self W), trace_fromBlocks_eq] at htr_eq
  simpa using htr_eq

/-! ### 2. Lemmas L1 & L2: Helstrom Projection Identity & Harmonic-Mean Lower Bound -/

def spectralHarmonicOverlap {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : ℝ :=
  let UA : Matrix (Fin d) (Fin d) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let UB : Matrix (Fin d) (Fin d) ℂ := (hB.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let lam := hA.1.eigenvalues
  let mu := hB.1.eigenvalues
  2 * ∑ α : Fin d, ∑ β : Fin d,
    if 0 < lam α ∧ 0 < mu β then
      (lam α * mu β / (lam α + mu β)) * Complex.normSq ((UAᴴ * UB) α β)
    else 0

lemma helstrom_projection_identity {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ,
      P.IsHermitian ∧ P * P = P ∧
      ((A + B).trace).re - ((CFC.sqrt ((A - B)ᴴ * (A - B))).trace).re =
        2 * (((P * A).trace).re + (((1 - P) * B).trace).re) := by
  classical
  set X : Matrix (Fin d) (Fin d) ℂ := A - B
  have hX : X.IsHermitian := hA.1.sub hB.1
  set UX : Matrix (Fin d) (Fin d) ℂ := (hX.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set γ : Fin d → ℝ := hX.eigenvalues
  have hUX_star_mul : UXᴴ * UX = 1 := by
    simpa [UX, star_eq_conjTranspose] using Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hUX_mul_star : UX * UXᴴ = 1 := by
    simpa [UX, star_eq_conjTranspose] using Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hX_spec : X = UX * diagonal (Complex.ofReal ∘ γ) * UXᴴ := by
    simpa [UX, γ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using hX.spectral_theorem

  set Dneg : Matrix (Fin d) (Fin d) ℂ := diagonal (fun r ↦ if γ r < 0 then (1 : ℂ) else 0)
  set P : Matrix (Fin d) (Fin d) ℂ := UX * Dneg * UXᴴ

  have hDneg_herm : Dneg.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hlt : γ i < 0 <;> simp [Dneg, hlt]
    · simp [Dneg, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]

  have hP_herm : P.IsHermitian := by
    simp only [IsHermitian, P, conjTranspose_mul, conjTranspose_conjTranspose, hDneg_herm.eq, Matrix.mul_assoc]

  have hDneg_idem : Dneg * Dneg = Dneg := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hlt : γ i < 0 <;> simp [Dneg, hlt]
    · simp [Dneg, diagonal_apply_ne _ hij]

  have hP_idem : P * P = P := by
    calc
      P * P = UX * (Dneg * (UXᴴ * UX) * Dneg) * UXᴴ := by simp only [P, Matrix.mul_assoc]
      _ = UX * (Dneg * Dneg) * UXᴴ := by rw [hUX_star_mul, Matrix.mul_one]
      _ = P := by rw [hDneg_idem]

  set Dabs : Matrix (Fin d) (Fin d) ℂ := diagonal (fun r ↦ ((|γ r| : ℝ) : ℂ))
  have hDabs_psd : Dabs.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro r
    exact complex_zero_le_ofReal (abs_nonneg _)
  have hAbs_psd : (UX * Dabs * UXᴴ).PosSemidef := hDabs_psd.mul_mul_conjTranspose_same UX

  have hXX_eq : Xᴴ * X = UX * diagonal (fun r ↦ ((γ r : ℂ)) ^ 2) * UXᴴ := by
    rw [hX.eq]
    have hX2 : X * X = (UX * diagonal (Complex.ofReal ∘ γ) * UXᴴ) *
        (UX * diagonal (Complex.ofReal ∘ γ) * UXᴴ) := by rw [← hX_spec]
    rw [hX2]
    calc
      (UX * diagonal (Complex.ofReal ∘ γ) * UXᴴ) * (UX * diagonal (Complex.ofReal ∘ γ) * UXᴴ) =
          UX * (diagonal (Complex.ofReal ∘ γ) * (UXᴴ * UX) * diagonal (Complex.ofReal ∘ γ)) * UXᴴ := by
        simp only [Matrix.mul_assoc]
      _ = UX * (diagonal (Complex.ofReal ∘ γ) * diagonal (Complex.ofReal ∘ γ)) * UXᴴ := by
        rw [hUX_star_mul, Matrix.mul_one]
      _ = UX * diagonal (fun r ↦ ((γ r : ℂ)) ^ 2) * UXᴴ := by
        rw [diagonal_mul_diagonal]
        have hd : (fun i : Fin d ↦ (Complex.ofReal ∘ γ) i * (Complex.ofReal ∘ γ) i) =
            (fun r : Fin d ↦ ((γ r : ℂ)) ^ 2) := by
          funext r; simp [sq]
        rw [hd]

  have hsqrt_XX : CFC.sqrt (Xᴴ * X) = UX * Dabs * UXᴴ := by
    apply (CFC.sqrt_eq_iff _ _ (posSemidef_conjTranspose_mul_self X).nonneg hAbs_psd.nonneg).mpr
    calc
      (UX * Dabs * UXᴴ) * (UX * Dabs * UXᴴ) = UX * (Dabs * (UXᴴ * UX) * Dabs) * UXᴴ := by
        simp only [Matrix.mul_assoc]
      _ = UX * (Dabs * Dabs) * UXᴴ := by rw [hUX_star_mul, Matrix.mul_one]
      _ = UX * diagonal (fun r ↦ ((γ r : ℂ)) ^ 2) * UXᴴ := by
        dsimp only [Dabs]
        rw [diagonal_mul_diagonal]
        have hd : (fun i : Fin d ↦ (((|γ i| : ℝ) : ℂ) * ((|γ i| : ℝ) : ℂ))) =
            (fun r : Fin d ↦ ((γ r : ℂ)) ^ 2) := by
          funext r
          norm_cast
          rw [← sq, sq_abs]
        rw [hd]
      _ = Xᴴ * X := hXX_eq.symm

  have hsign_X : (1 - (P + P)) * X = UX * Dabs * UXᴴ := by
    have hdiag_1_2P : diagonal (fun _ : Fin d ↦ (1 : ℂ)) - (Dneg + Dneg) =
        diagonal (fun r ↦ if γ r < 0 then (-1 : ℂ) else 1) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hlt : γ i < 0
        · simp [Dneg, Matrix.sub_apply, hlt]
        · simp [Dneg, Matrix.sub_apply, hlt]
      · simp [Dneg, Matrix.sub_apply, diagonal_apply_ne _ hij, one_apply_ne hij]
    have h1_sub_2P : 1 - (P + P) = UX * diagonal (fun r ↦ if γ r < 0 then (-1 : ℂ) else 1) * UXᴴ := by
      rw [← hdiag_1_2P]
      calc
        (1 : Matrix (Fin d) (Fin d) ℂ) - (P + P) =
            UX * diagonal (fun _ : Fin d ↦ (1 : ℂ)) * UXᴴ - (UX * Dneg * UXᴴ + UX * Dneg * UXᴴ) := by
          rw [diagonal_one, Matrix.mul_one, hUX_mul_star]
        _ = UX * (diagonal (fun _ : Fin d ↦ (1 : ℂ)) - (Dneg + Dneg)) * UXᴴ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add]
    rw [h1_sub_2P, hX_spec]
    calc
      (UX * diagonal (fun r ↦ if γ r < 0 then (-1 : ℂ) else 1) * UXᴴ) *
          (UX * diagonal (Complex.ofReal ∘ γ) * UXᴴ) =
          UX * (diagonal (fun r ↦ if γ r < 0 then (-1 : ℂ) else 1) * (UXᴴ * UX) *
            diagonal (Complex.ofReal ∘ γ)) * UXᴴ := by
        simp only [Matrix.mul_assoc]
      _ = UX * (diagonal (fun r ↦ if γ r < 0 then (-1 : ℂ) else 1) *
            diagonal (Complex.ofReal ∘ γ)) * UXᴴ := by
        rw [hUX_star_mul, Matrix.mul_one]
      _ = UX * Dabs * UXᴴ := by
        dsimp only [Dabs]
        rw [diagonal_mul_diagonal]
        have hd : (fun i : Fin d ↦ (if γ i < 0 then (-1 : ℂ) else 1) * (Complex.ofReal ∘ γ) i) =
            (fun r : Fin d ↦ ((|γ r| : ℝ) : ℂ)) := by
          funext r
          by_cases hlt : γ r < 0
          · simp [hlt, abs_of_neg hlt]
          · simp [hlt, abs_of_nonneg (not_lt.mp hlt)]
        rw [hd]

  have halg : (A + B) - (1 - (P + P)) * (A - B) = (P * A + (1 - P) * B) + (P * A + (1 - P) * B) :=
    ring_helstrom_alg A B P

  refine ⟨P, hP_herm, hP_idem, ?_⟩
  rw [hsqrt_XX, ← hsign_X]
  have htr_alg : (((A + B) - (1 - (P + P)) * X).trace).re =
      (((P * A + (1 - P) * B) + (P * A + (1 - P) * B)).trace).re := by
    rw [show X = A - B from rfl, halg]
  simp only [trace_sub, trace_add, Complex.sub_re, Complex.add_re] at htr_alg ⊢
  linarith

lemma pairwise_harmonic_le_helstrom {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    spectralHarmonicOverlap A B hA hB ≤
      ((A + B).trace).re - ((CFC.sqrt ((A - B)ᴴ * (A - B))).trace).re := by
  obtain ⟨P, hP_herm, hP_idem, hHelstrom⟩ := helstrom_projection_identity A B hA hB
  rw [hHelstrom]
  set UA : Matrix (Fin d) (Fin d) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set UB : Matrix (Fin d) (Fin d) ℂ := (hB.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set lam : Fin d → ℝ := hA.1.eigenvalues
  set mu : Fin d → ℝ := hB.1.eigenvalues
  have hUA_mul_star : UA * UAᴴ = 1 := by
    simpa [UA, star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have hUB_mul_star : UB * UBᴴ = 1 := by
    simpa [UB, star_eq_conjTranspose] using Unitary.coe_mul_star_self hB.1.eigenvectorUnitary

  set M : Matrix (Fin d) (Fin d) ℂ := UAᴴ * P * UB
  set Q : Matrix (Fin d) (Fin d) ℂ := 1 - P
  set N : Matrix (Fin d) (Fin d) ℂ := UAᴴ * Q * UB

  have hQ_herm : Q.IsHermitian := isHermitian_one.sub hP_herm
  have hQ_idem : Q * Q = Q := by
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP_idem]; abel

  have hMN_sum : ∀ α β : Fin d, M α β + N α β = (UAᴴ * UB) α β := by
    intro α β
    have hmat : M + N = UAᴴ * UB := by
      calc
        UAᴴ * P * UB + UAᴴ * (1 - P) * UB = UAᴴ * (P + (1 - P)) * UB := by noncomm_ring
        _ = UAᴴ * 1 * UB := by simp
        _ = UAᴴ * UB := by rw [Matrix.mul_one]
    exact congr_fun (congr_fun hmat α) β

  have hPA_trace : ((P * A).trace).re =
      ∑ α : Fin d, ∑ β : Fin d, lam α * Complex.normSq (M α β) := by
    have hMM : M * Mᴴ = UAᴴ * P * UA := by
      calc
        (UAᴴ * P * UB) * (UAᴴ * P * UB)ᴴ = UAᴴ * P * (UB * UBᴴ) * Pᴴ * (UAᴴ)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = UAᴴ * (P * P) * UA := by
          rw [hUB_mul_star, Matrix.mul_one, hP_herm.eq, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
        _ = UAᴴ * P * UA := by rw [hP_idem]
    have hA_spec : A = UA * diagonal (Complex.ofReal ∘ lam) * UAᴴ := by
      simpa [UA, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using hA.1.spectral_theorem
    have htr_eq : (P * A).trace = ((M * Mᴴ) * diagonal (Complex.ofReal ∘ lam)).trace := by
      rw [hMM]
      have hPA_eq : P * A = P * (UA * diagonal (Complex.ofReal ∘ lam) * UAᴴ) := by rw [← hA_spec]
      rw [hPA_eq]
      calc
        (P * (UA * diagonal (Complex.ofReal ∘ lam) * UAᴴ)).trace =
            (UAᴴ * (P * UA * diagonal (Complex.ofReal ∘ lam))).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ UAᴴ]
        _ = ((UAᴴ * P * UA) * diagonal (Complex.ofReal ∘ lam)).trace := by
          simp only [Matrix.mul_assoc]
    rw [htr_eq, trace_mul_diagonal_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hentry : (M * Mᴴ) α α = ∑ β : Fin d, M α β * star (M α β) := by
      simp only [Matrix.mul_apply, conjTranspose_apply]
    rw [hentry, Function.comp_apply, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring

  have hQB_trace : ((Q * B).trace).re =
      ∑ α : Fin d, ∑ β : Fin d, mu β * Complex.normSq (N α β) := by
    have hNN : Nᴴ * N = UBᴴ * Q * UB := by
      calc
        (UAᴴ * Q * UB)ᴴ * (UAᴴ * Q * UB) = UBᴴ * Qᴴ * ((UAᴴ)ᴴ * UAᴴ) * Q * UB := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = UBᴴ * (Q * Q) * UB := by
          rw [conjTranspose_conjTranspose, hUA_mul_star, Matrix.mul_one, hQ_herm.eq]
          simp only [Matrix.mul_assoc]
        _ = UBᴴ * Q * UB := by rw [hQ_idem]
    have hB_spec : B = UB * diagonal (Complex.ofReal ∘ mu) * UBᴴ := by
      simpa [UB, mu, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using hB.1.spectral_theorem
    have htr_eq : (Q * B).trace = ((Nᴴ * N) * diagonal (Complex.ofReal ∘ mu)).trace := by
      rw [hNN]
      have hQB_eq : Q * B = Q * (UB * diagonal (Complex.ofReal ∘ mu) * UBᴴ) := by rw [← hB_spec]
      rw [hQB_eq]
      calc
        (Q * (UB * diagonal (Complex.ofReal ∘ mu) * UBᴴ)).trace =
            (UBᴴ * (Q * UB * diagonal (Complex.ofReal ∘ mu))).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ UBᴴ]
        _ = ((UBᴴ * Q * UB) * diagonal (Complex.ofReal ∘ mu)).trace := by
          simp only [Matrix.mul_assoc]
    rw [htr_eq, trace_mul_diagonal_eq, Complex.re_sum]
    have hinner : ∀ β : Fin d,
        ((Nᴴ * N) β β * (Complex.ofReal ∘ mu) β).re =
          ∑ α : Fin d, mu β * Complex.normSq (N α β) := by
      intro β
      have hentry : (Nᴴ * N) β β = ∑ α : Fin d, star (N α β) * N α β := by
        simp only [Matrix.mul_apply, conjTranspose_apply]
      rw [hentry, Function.comp_apply, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hinner]
    exact Finset.sum_comm

  rw [hPA_trace, hQB_trace, ← Finset.sum_add_distrib]
  simp only [spectralHarmonicOverlap]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  have hlam_nn : 0 ≤ lam α := hA.eigenvalues_nonneg α
  have hmu_nn : 0 ≤ mu β := hB.eigenvalues_nonneg β
  by_cases hpos : 0 < lam α ∧ 0 < mu β
  · have hite :
        (if 0 < lam α ∧ 0 < mu β then
          (lam α * mu β / (lam α + mu β)) * Complex.normSq ((UAᴴ * UB) α β)
         else 0) =
        (lam α * mu β / (lam α + mu β)) * Complex.normSq ((UAᴴ * UB) α β) := by
      simp [hpos]
    rw [hite, ← hMN_sum α β]
    have hsum_pos : 0 < lam α + mu β := add_pos hpos.1 hpos.2
    have hdiff_eq :
        (lam α * Complex.normSq (M α β) + mu β * Complex.normSq (N α β)) -
            (lam α * mu β / (lam α + mu β)) * Complex.normSq (M α β + N α β) =
          Complex.normSq ((lam α : ℂ) * M α β - (mu β : ℂ) * N α β) / (lam α + mu β) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hsum_pos.ne']
      ring
    have hrem_nn : 0 ≤ Complex.normSq ((lam α : ℂ) * M α β - (mu β : ℂ) * N α β) / (lam α + mu β) :=
      div_nonneg (Complex.normSq_nonneg _) hsum_pos.le
    linarith
  · have hite :
        (if 0 < lam α ∧ 0 < mu β then
          (lam α * mu β / (lam α + mu β)) * Complex.normSq ((UAᴴ * UB) α β)
         else 0) = 0 := by
      simp [hpos]
    rw [hite]
    exact add_nonneg (mul_nonneg hlam_nn (Complex.normSq_nonneg _))
      (mul_nonneg hmu_nn (Complex.normSq_nonneg _))

/-! ### 3. Lemma L4: Weighted Lyapunov Sum-of-Squares Identity -/

lemma gram_sqrt_deficit_le_weighted_offdiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : ∀ p, 0 < a p)
    (G : Matrix ι ι ℂ) (hG : G.PosSemidef)
    (hGdiag : ∀ p, G p p = ((a p : ℂ)) ^ 2) :
    (∑ p : ι, a p) - ((CFC.sqrt G).trace).re ≤
      ∑ p : ι, ∑ q : ι, Complex.normSq (G p q - diagonal (fun r ↦ ((a r : ℂ)) ^ 2) p q) /
        (a p * a q * (a p + a q)) := by
  set S : Matrix ι ι ℂ := CFC.sqrt G
  have hS_psd : S.PosSemidef := (CFC.sqrt_nonneg G).posSemidef
  have hS_herm : S.IsHermitian := hS_psd.1
  have hS_sq : S * S = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  set D1 : Matrix ι ι ℂ := diagonal (fun p ↦ (a p : ℂ))
  set D2 : Matrix ι ι ℂ := diagonal (fun p ↦ ((a p : ℂ)) ^ 2)
  set Δ : Matrix ι ι ℂ := S - D1
  set MS : Matrix ι ι ℂ := S * Δ + Δ * S
  set E : Matrix ι ι ℂ := G - D2

  have hD1_herm : D1.IsHermitian := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [D1]
    · simp [D1, diagonal_apply_ne _ hpq, diagonal_apply_ne _ (Ne.symm hpq)]
  have hΔ_herm : Δ.IsHermitian := hS_herm.sub hD1_herm

  have hE_eq : ∀ p q : ι, E p q = ((2⁻¹ : ℝ) : ℂ) * (((a p + a q : ℝ) : ℂ) * Δ p q + MS p q) := by
    intro p q
    have hD1sq : D1 * D1 = D2 := by
      dsimp only [D1, D2]
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [sq]
      · simp [diagonal_apply_ne _ hij]
    have hmat : E + E = (D1 * Δ + Δ * D1) + MS := by
      calc
        E + E = (S * S - D1 * D1) + (S * S - D1 * D1) := by rw [show E = G - D2 from rfl, ← hS_sq, hD1sq]
        _ = (D1 * (S - D1) + (S - D1) * D1) + (S * (S - D1) + (S - D1) * S) := ring_lyapunov_double S D1
        _ = (D1 * Δ + Δ * D1) + MS := rfl
    have h2E : (2 : ℂ) * E p q = ((a p + a q : ℝ) : ℂ) * Δ p q + MS p q := by
      have hlhs : (2 : ℂ) * E p q = (E + E) p q := by simp [Matrix.add_apply, two_mul]
      rw [hlhs, hmat]
      simp only [Matrix.add_apply, D1, diagonal_mul, mul_diagonal]
      push_cast
      ring
    calc
      E p q = ((2⁻¹ : ℝ) : ℂ) * ((2 : ℂ) * E p q) := by push_cast; ring
      _ = ((2⁻¹ : ℝ) : ℂ) * (((a p + a q : ℝ) : ℂ) * Δ p q + MS p q) := by rw [h2E]

  have hpointwise : ∀ p q : ι,
      Complex.normSq (E p q) / (a p * a q * (a p + a q)) =
        (a p + a q) * Complex.normSq (Δ p q) / (4 * a p * a q) +
        (star (Δ p q) * MS p q).re / (2 * a p * a q) +
        Complex.normSq (MS p q) / (4 * a p * a q * (a p + a q)) := by
    intro p q
    have hap : a p ≠ 0 := (ha p).ne'
    have haq : a q ≠ 0 := (ha q).ne'
    have hapq : a p + a q ≠ 0 := (add_pos (ha p) (ha q)).ne'
    rw [hE_eq p q]
    simp only [Complex.normSq_apply, Complex.star_def, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    field_simp [hap, haq, hapq]
    ring

  have hsum_decomp :
      ∑ p : ι, ∑ q : ι, Complex.normSq (E p q) / (a p * a q * (a p + a q)) =
        (∑ p : ι, ∑ q : ι, (a p + a q) * Complex.normSq (Δ p q) / (4 * a p * a q)) +
        (∑ p : ι, ∑ q : ι, (star (Δ p q) * MS p q).re / (2 * a p * a q)) +
        (∑ p : ι, ∑ q : ι, Complex.normSq (MS p q) / (4 * a p * a q * (a p + a q))) := by
    simp_rw [hpointwise, Finset.sum_add_distrib]

  have hΔ_normSq_symm : ∀ p q : ι, Complex.normSq (Δ q p) = Complex.normSq (Δ p q) := by
    intro p q
    have hqp : Δ q p = star (Δ p q) := by
      simpa [conjTranspose_apply] using (congr_fun (congr_fun hΔ_herm q) p).symm
    rw [hqp, normSq_star]

  have hS_row_normSq : ∀ p : ι, ∑ q : ι, Complex.normSq (S p q) = (a p) ^ 2 := by
    intro p
    have hdiag_p : (S * S) p p = ((a p : ℂ)) ^ 2 := by rw [hS_sq, hGdiag p]
    have hmul_p : ((S * S) p p).re = ∑ q : ι, Complex.normSq (S p q) := by
      simp only [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hqp : S q p = star (S p q) := by
        simpa [conjTranspose_apply] using (congr_fun (congr_fun hS_herm q) p).symm
      rw [hqp]
      simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hrhs : (((a p : ℂ)) ^ 2).re = (a p) ^ 2 := by simp [sq]
    linarith [congr_arg Complex.re hdiag_p]

  have hΔ_row_normSq : ∀ p : ι, ∑ q : ι, Complex.normSq (Δ p q) = 2 * a p * (a p - (S p p).re) := by
    intro p
    have hSpp_im : (S p p).im = 0 := by
      have hh := congr_arg Complex.im (congr_fun (congr_fun hS_herm p) p)
      simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at hh
      linarith
    have hsplit : ∀ q : ι,
        Complex.normSq (Δ p q) =
          Complex.normSq (S p q) + (if p = q then (a p) ^ 2 - 2 * a p * (S p p).re else 0) := by
      intro q
      by_cases hpq : p = q
      · subst hpq
        have hΔpp : Δ p p = S p p - (a p : ℂ) := by
          simp [Δ, D1, Matrix.sub_apply]
        have hite : (if p = p then (a p) ^ 2 - 2 * a p * (S p p).re else 0) =
            (a p) ^ 2 - 2 * a p * (S p p).re := by simp
        rw [hite, hΔpp]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, hSpp_im]
        ring
      · have hΔpq : Δ p q = S p q := by
          simp [Δ, D1, Matrix.sub_apply, diagonal_apply_ne _ hpq]
        simp [hpq, hΔpq]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      hS_row_normSq p]
    ring

  have hterm1 :
      (∑ p : ι, ∑ q : ι, (a p + a q) * Complex.normSq (Δ p q) / (4 * a p * a q)) =
        (∑ p : ι, a p) - (S.trace).re := by
    have hsplit2 : ∀ p q : ι,
        (a p + a q) * Complex.normSq (Δ p q) / (4 * a p * a q) =
          Complex.normSq (Δ p q) / (4 * a q) + Complex.normSq (Δ p q) / (4 * a p) := by
      intro p q
      have hap : a p ≠ 0 := (ha p).ne'
      have haq : a q ≠ 0 := (ha q).ne'
      field_simp [hap, haq]
    simp_rw [hsplit2, Finset.sum_add_distrib]
    have hswap :
        (∑ p : ι, ∑ q : ι, Complex.normSq (Δ p q) / (4 * a q)) =
          ∑ p : ι, ∑ q : ι, Complex.normSq (Δ p q) / (4 * a p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hΔ_normSq_symm q p]
    rw [hswap, ← two_mul]
    have hinner : ∀ p : ι,
        (∑ q : ι, Complex.normSq (Δ p q) / (4 * a p)) = (a p - (S p p).re) / 2 := by
      intro p
      have hap : a p ≠ 0 := (ha p).ne'
      rw [← Finset.sum_div, hΔ_row_normSq p]
      field_simp [hap]
      ring
    simp_rw [hinner, ← Finset.sum_div, Finset.sum_sub_distrib]
    have htr_re : (S.trace).re = ∑ p : ι, (S p p).re := by
      simp [Matrix.trace, diag, Complex.re_sum]
    rw [htr_re]
    ring

  set Dsq : Matrix ι ι ℂ := diagonal (fun p ↦ (Real.sqrt (a p) : ℂ))
  set Disq : Matrix ι ι ℂ := diagonal (fun p ↦ ((Real.sqrt (a p))⁻¹ : ℂ))
  set Dinv : Matrix ι ι ℂ := diagonal (fun p ↦ ((a p)⁻¹ : ℂ))
  set Amat : Matrix ι ι ℂ := Disq * S * Disq
  set K : Matrix ι ι ℂ := (Amat - 1) * Dsq

  have hDisq_herm : Disq.IsHermitian := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [Disq]
    · simp [Disq, diagonal_apply_ne _ hpq, diagonal_apply_ne _ (Ne.symm hpq)]
  have hDsq_herm : Dsq.IsHermitian := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [Dsq]
    · simp [Dsq, diagonal_apply_ne _ hpq, diagonal_apply_ne _ (Ne.symm hpq)]

  have hAmat_psd : Amat.PosSemidef := by
    have : Amat = Disqᴴ * S * Disq := by rw [hDisq_herm.eq]
    rw [this]
    exact hS_psd.conjTranspose_mul_mul_same Disq

  have hKAK_psd : (Kᴴ * Amat * K).PosSemidef := hAmat_psd.conjTranspose_mul_mul_same K
  have hKAK_tr_nonneg : 0 ≤ ((Kᴴ * Amat * K).trace).re :=
    (Complex.nonneg_iff.mp hKAK_psd.trace_nonneg).1

  have hDsq_mul_Disq : Dsq * Disq = 1 := by
    dsimp only [Dsq, Disq]
    rw [diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      have hsq_ne : (Real.sqrt (a p) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ha p)).ne'
      simp [mul_inv_cancel₀ hsq_ne]
    · simp [diagonal_apply_ne _ hpq, one_apply_ne hpq]

  have hDisq_mul_Dsq : Disq * Dsq = 1 := by
    dsimp only [Dsq, Disq]
    rw [diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      have hsq_ne : (Real.sqrt (a p) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ha p)).ne'
      simp [inv_mul_cancel₀ hsq_ne]
    · simp [diagonal_apply_ne _ hpq, one_apply_ne hpq]

  have hDsq_sq : Dsq * Dsq = D1 := by
    dsimp only [Dsq]
    rw [diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [diagonal_apply_eq, D1]
      norm_cast
      rw [← sq, Real.sq_sqrt (ha p).le]
    · simp [D1, diagonal_apply_ne _ hpq]

  have hDisq_sq : Disq * Disq = Dinv := by
    dsimp only [Disq]
    rw [diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [diagonal_apply_eq, Dinv]
      rw [← mul_inv]
      congr 1
      norm_cast
      rw [← sq, Real.sq_sqrt (ha p).le]
    · simp [Dinv, diagonal_apply_ne _ hpq]

  have hS_from_A : Dsq * Amat * Dsq = S := by
    simp only [Amat]
    calc
      Dsq * (Disq * S * Disq) * Dsq = (Dsq * Disq) * S * (Disq * Dsq) := by
        simp only [Matrix.mul_assoc]
      _ = S := by rw [hDsq_mul_Disq, hDisq_mul_Dsq, Matrix.one_mul, Matrix.mul_one]

  have hΔ_from_A : Dsq * (Amat - 1) * Dsq = Δ := by
    rw [ring_conj_sub_one Dsq Amat, hS_from_A, hDsq_sq]

  have hDinv_Δ_Dinv : Dinv * Δ * Dinv = Disq * (Amat - 1) * Disq := by
    rw [← hDisq_sq, ← hΔ_from_A]
    calc
      (Disq * Disq) * (Dsq * (Amat - 1) * Dsq) * (Disq * Disq) =
          Disq * (Disq * Dsq) * (Amat - 1) * (Dsq * Disq) * Disq := by
        simp only [Matrix.mul_assoc]
      _ = Disq * (Amat - 1) * Disq := by
        rw [hDisq_mul_Dsq, hDsq_mul_Disq, Matrix.mul_one, Matrix.mul_one]

  have hK_conj : Kᴴ = Dsq * (Amat - 1) := by
    simp only [K, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hDsq_herm.eq, hAmat_psd.1.eq]

  have hKAK_tr_eq : (Kᴴ * Amat * K).trace = ((Amat - 1) * Amat * (Amat - 1) * D1).trace := by
    rw [hK_conj]
    simp only [K]
    calc
      (Dsq * (Amat - 1) * Amat * ((Amat - 1) * Dsq)).trace =
          ((Amat - 1) * Amat * (Amat - 1) * (Dsq * Dsq)).trace := by
        rw [show Dsq * (Amat - 1) * Amat * ((Amat - 1) * Dsq) =
              Dsq * ((Amat - 1) * Amat * (Amat - 1) * Dsq) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm Dsq _, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ((Amat - 1) * Amat * (Amat - 1) * D1).trace := by rw [hDsq_sq]

  have htr_MS : ((Dinv * Δ * Dinv) * MS).trace = (2 : ℂ) • (Kᴴ * Amat * K).trace := by
    rw [hDinv_Δ_Dinv, two_smul, hKAK_tr_eq]
    simp only [MS, Matrix.mul_add, trace_add]
    have hp1 : (Disq * (Amat - 1) * Disq * (S * Δ)).trace =
        ((Amat - 1) * Amat * (Amat - 1) * D1).trace := by
      rw [← hS_from_A, ← hΔ_from_A]
      have hm1 : Disq * (Amat - 1) * Disq * (Dsq * Amat * Dsq * (Dsq * (Amat - 1) * Dsq)) =
          Disq * ((Amat - 1) * Amat * D1 * (Amat - 1) * Dsq) := by
        calc
          Disq * (Amat - 1) * Disq * (Dsq * Amat * Dsq * (Dsq * (Amat - 1) * Dsq)) =
              Disq * ((Amat - 1) * (Disq * Dsq) * Amat * (Dsq * Dsq) * (Amat - 1) * Dsq) := by
            simp only [Matrix.mul_assoc]
          _ = Disq * ((Amat - 1) * Amat * D1 * (Amat - 1) * Dsq) := by
            rw [hDisq_mul_Dsq, hDsq_sq, Matrix.mul_one]
      rw [hm1, Matrix.trace_mul_comm Disq _,
        show (Amat - 1) * Amat * D1 * (Amat - 1) * Dsq * Disq =
          (Amat - 1) * Amat * D1 * (Amat - 1) * (Dsq * Disq) by simp only [Matrix.mul_assoc],
        hDsq_mul_Disq, Matrix.mul_one,
        Matrix.trace_mul_comm ((Amat - 1) * Amat * D1) (Amat - 1),
        ring_trace_comm_1 Amat D1]
    have hp2 : (Disq * (Amat - 1) * Disq * (Δ * S)).trace =
        ((Amat - 1) * Amat * (Amat - 1) * D1).trace := by
      rw [← hS_from_A, ← hΔ_from_A]
      have hm2 : Disq * (Amat - 1) * Disq * (Dsq * (Amat - 1) * Dsq * (Dsq * Amat * Dsq)) =
          Disq * ((Amat - 1) * (Amat - 1) * D1 * Amat * Dsq) := by
        calc
          Disq * (Amat - 1) * Disq * (Dsq * (Amat - 1) * Dsq * (Dsq * Amat * Dsq)) =
              Disq * ((Amat - 1) * (Disq * Dsq) * (Amat - 1) * (Dsq * Dsq) * Amat * Dsq) := by
            simp only [Matrix.mul_assoc]
          _ = Disq * ((Amat - 1) * (Amat - 1) * D1 * Amat * Dsq) := by
            rw [hDisq_mul_Dsq, hDsq_sq, Matrix.mul_one]
      rw [hm2, Matrix.trace_mul_comm Disq _,
        show (Amat - 1) * (Amat - 1) * D1 * Amat * Dsq * Disq =
          (Amat - 1) * (Amat - 1) * D1 * Amat * (Dsq * Disq) by simp only [Matrix.mul_assoc],
        hDsq_mul_Disq, Matrix.mul_one,
        Matrix.trace_mul_comm ((Amat - 1) * (Amat - 1) * D1) Amat,
        ring_trace_comm_2 Amat D1]
    rw [hp1, hp2]

  have hterm2_eq :
      (∑ p : ι, ∑ q : ι, (star (Δ p q) * MS p q).re / (2 * a p * a q)) =
        ((Kᴴ * Amat * K).trace).re := by
    have hsum_tr :
        (((Dinv * Δ * Dinv) * MS).trace).re / 2 =
          ∑ p : ι, ∑ q : ι, (star (Δ p q) * MS p q).re / (2 * a p * a q) := by
      have hDΔD : ∀ q p : ι, (Dinv * Δ * Dinv) q p = ((a q)⁻¹ : ℂ) * Δ q p * ((a p)⁻¹ : ℂ) := by
        intro q p
        simp only [Dinv, mul_diagonal, diagonal_mul]
      simp only [Matrix.trace, diag, Matrix.mul_apply, hDΔD, Complex.re_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hqp : Δ q p = star (Δ p q) := by
        simpa [conjTranspose_apply] using (congr_fun (congr_fun hΔ_herm q) p).symm
      rw [hqp]
      have hap : a p ≠ 0 := (ha p).ne'
      have haq : a q ≠ 0 := (ha q).ne'
      simp only [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
        Complex.normSq_ofReal, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hap, haq]
      ring
    rw [← hsum_tr, htr_MS, two_smul, Complex.add_re]
    ring

  have hterm3_nn :
      0 ≤ ∑ p : ι, ∑ q : ι, Complex.normSq (MS p q) / (4 * a p * a q * (a p + a q)) := by
    refine Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
    have hd_pos : 0 < 4 * a p * a q * (a p + a q) := by
      have hp := ha p; have hq := ha q; positivity
    exact div_nonneg (Complex.normSq_nonneg _) hd_pos.le

  change (∑ p : ι, a p) - (S.trace).re ≤
    ∑ p : ι, ∑ q : ι, Complex.normSq (E p q) / (a p * a q * (a p + a q))
  linarith [hsum_decomp, hterm1, hterm2_eq, hKAK_tr_nonneg, hterm3_nn]

/-! ### 4. Lemma L3(ii) & Global Closure (Theorem G0) -/

theorem audenaert_kittaneh_c_eq_one (m d : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j : Fin m, (A j).PosSemidef) :
    (∑ j : Fin m, ((A j).trace).re) -
        ((CFC.sqrt (∑ j : Fin m, (A j) ^ 2)).trace).re ≤
      ∑ p : {p : Fin m × Fin m // p.1 < p.2},
        (((A p.1.1 + A p.1.2).trace).re -
          ((CFC.sqrt ((A p.1.1 - A p.1.2)ᴴ * (A p.1.1 - A p.1.2))).trace).re) := by
  classical
  set eig : Fin m → Fin d → ℝ := fun j ↦ (hA j).1.eigenvalues
  set U : Fin m → Matrix (Fin d) (Fin d) ℂ := fun j ↦ ((hA j).1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let PosIdx : Type := {x : Fin m × Fin d // 0 < eig x.1 x.2}
  let a : PosIdx → ℝ := fun p ↦ eig p.1.1 p.1.2
  have ha : ∀ p : PosIdx, 0 < a p := fun p ↦ p.2
  set W : Matrix (Fin d) PosIdx ℂ := Matrix.of fun i p ↦ (a p : ℂ) * U p.1.1 i p.1.2

  have hU_star_mul : ∀ j : Fin m, (U j)ᴴ * U j = 1 := fun j ↦ by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self (hA j).1.eigenvectorUnitary

  have heig_zero_of_not_pos : ∀ (j : Fin m) (α : Fin d), ¬ (0 < eig j α) → eig j α = 0 := by
    intro j α hnp
    exact le_antisymm (not_lt.mp hnp) ((hA j).eigenvalues_nonneg α)

  have hA_sq_entry : ∀ (j : Fin m) (i l : Fin d),
      ((A j) ^ 2) i l = ∑ α : Fin d, ((eig j α : ℂ)) ^ 2 * U j i α * star (U j l α) := by
    intro j i l
    have hspec : A j = U j * diagonal (Complex.ofReal ∘ eig j) * (U j)ᴴ := by
      simpa [U, eig, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using (hA j).1.spectral_theorem
    have hsq : (A j) ^ 2 = U j * diagonal (fun α ↦ ((eig j α : ℂ)) ^ 2) * (U j)ᴴ := by
      rw [sq, hspec]
      calc
        (U j * diagonal (Complex.ofReal ∘ eig j) * (U j)ᴴ) *
            (U j * diagonal (Complex.ofReal ∘ eig j) * (U j)ᴴ) =
            U j * (diagonal (Complex.ofReal ∘ eig j) * ((U j)ᴴ * U j) *
              diagonal (Complex.ofReal ∘ eig j)) * (U j)ᴴ := by
          simp only [Matrix.mul_assoc]
        _ = U j * (diagonal (Complex.ofReal ∘ eig j) * diagonal (Complex.ofReal ∘ eig j)) * (U j)ᴴ := by
          rw [hU_star_mul j, Matrix.mul_one]
        _ = U j * diagonal (fun α ↦ ((eig j α : ℂ)) ^ 2) * (U j)ᴴ := by
          rw [diagonal_mul_diagonal]
          have hd : (fun r : Fin d ↦ (Complex.ofReal ∘ eig j) r * (Complex.ofReal ∘ eig j) r) =
              (fun α : Fin d ↦ ((eig j α : ℂ)) ^ 2) := by
            funext α; simp [sq]
          rw [hd]
    rw [hsq, Matrix.mul_apply]
    simp only [mul_diagonal, conjTranspose_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring

  have hWWt : W * Wᴴ = ∑ j : Fin m, (A j) ^ 2 := by
    ext i l
    have hW_lhs : (W * Wᴴ) i l =
        ∑ p : PosIdx, ((eig p.1.1 p.1.2 : ℂ) * U p.1.1 i p.1.2) *
          star ((eig p.1.1 p.1.2 : ℂ) * U p.1.1 l p.1.2) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, W, of_apply, a]
    rw [hW_lhs, sum_subtype_eq_sum_if (fun x : Fin m × Fin d ↦ 0 < eig x.1 x.2)
      (fun x ↦ ((eig x.1 x.2 : ℂ) * U x.1 i x.2) * star ((eig x.1 x.2 : ℂ) * U x.1 l x.2))]
    have hif :
        (∑ x : Fin m × Fin d,
          if 0 < eig x.1 x.2 then
            ((eig x.1 x.2 : ℂ) * U x.1 i x.2) * star ((eig x.1 x.2 : ℂ) * U x.1 l x.2)
          else 0) =
        ∑ x : Fin m × Fin d, ((eig x.1 x.2 : ℂ)) ^ 2 * U x.1 i x.2 * star (U x.1 l x.2) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : 0 < eig x.1 x.2
      · simp only [hx, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      · simp [heig_zero_of_not_pos x.1 x.2 hx]
    rw [hif, Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa only [Prod.fst, Prod.snd] using (hA_sq_entry j i l).symm

  have htr_sum : ∑ j : Fin m, ((A j).trace).re = ∑ p : PosIdx, a p := by
    symm
    rw [sum_subtype_eq_sum_if (fun x : Fin m × Fin d ↦ 0 < eig x.1 x.2) (fun x ↦ eig x.1 x.2),
        Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htr_j : ((A j).trace).re = ∑ α : Fin d, eig j α := by
      rw [(hA j).1.trace_eq_sum_eigenvalues]
      simp [eig, Complex.re_sum]
    rw [htr_j]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hx : 0 < eig j α
    · simp [hx]
    · simp [heig_zero_of_not_pos j α hx]

  set G : Matrix PosIdx PosIdx ℂ := Wᴴ * W
  have hG_psd : G.PosSemidef := posSemidef_conjTranspose_mul_self W

  have hG_entry : ∀ p q : PosIdx,
      G p q = (a p : ℂ) * (a q : ℂ) * ((U p.1.1)ᴴ * U q.1.1) p.1.2 q.1.2 := by
    intro p q
    have h1 : G p q = ∑ i : Fin d, star ((a p : ℂ) * U p.1.1 i p.1.2) * ((a q : ℂ) * U q.1.1 i q.1.2) := by
      simp only [G, W, Matrix.mul_apply, conjTranspose_apply, of_apply]
    have h2 : ((U p.1.1)ᴴ * U q.1.1) p.1.2 q.1.2 =
        ∑ i : Fin d, star (U p.1.1 i p.1.2) * U q.1.1 i q.1.2 := by
      simp only [Matrix.mul_apply, conjTranspose_apply]
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring

  have hG_diag : ∀ p : PosIdx, G p p = ((a p : ℂ)) ^ 2 := by
    intro p
    rw [hG_entry p p, hU_star_mul p.1.1, one_apply_eq, mul_one, sq]

  have hL_eq : (∑ j : Fin m, ((A j).trace).re) - ((CFC.sqrt (∑ j : Fin m, (A j) ^ 2)).trace).re =
      (∑ p : PosIdx, a p) - ((CFC.sqrt G).trace).re := by
    rw [htr_sum, ← hWWt, trace_re_cfc_sqrt_mul_conjTranspose_comm W]

  have hL4 := gram_sqrt_deficit_le_weighted_offdiag a ha G hG_psd hG_diag

  have hQ_eq :
      (∑ p : PosIdx, ∑ q : PosIdx,
        Complex.normSq (G p q - diagonal (fun r ↦ ((a r : ℂ)) ^ 2) p q) /
          (a p * a q * (a p + a q))) =
      ∑ r : {r : Fin m × Fin m // r.1 < r.2},
        spectralHarmonicOverlap (A r.1.1) (A r.1.2) (hA r.1.1) (hA r.1.2) := by
    have hterm_pq : ∀ p q : PosIdx,
        Complex.normSq (G p q - diagonal (fun r ↦ ((a r : ℂ)) ^ 2) p q) /
            (a p * a q * (a p + a q)) =
          if p.1.1 ≠ q.1.1 then
            (a p * a q / (a p + a q)) * Complex.normSq (((U p.1.1)ᴴ * U q.1.1) p.1.2 q.1.2)
          else 0 := by
      intro p q
      by_cases hjk : p.1.1 = q.1.1
      · simp only [hjk, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hpq : p = q
        · subst hpq
          rw [hG_diag p, diagonal_apply_eq, sub_self, Complex.normSq_zero, zero_div]
        · have hαβ : p.1.2 ≠ q.1.2 := by
            intro heq
            apply hpq
            exact Subtype.ext (Prod.ext hjk heq)
          have hG0 : G p q = 0 := by
            rw [hG_entry p q]
            have hUeq : U q.1.1 = U p.1.1 := by rw [hjk]
            rw [hUeq, hU_star_mul p.1.1, one_apply_ne hαβ, mul_zero]
          rw [hG0, diagonal_apply_ne _ hpq, sub_zero, Complex.normSq_zero, zero_div]
      · simp only [hjk, ne_eq, not_false_eq_true, ↓reduceIte]
        have hpq : p ≠ q := fun heq ↦ hjk (congr_arg (fun z : PosIdx ↦ z.1.1) heq)
        rw [diagonal_apply_ne _ hpq, sub_zero, hG_entry p q]
        rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
        have hap : a p ≠ 0 := (ha p).ne'
        have haq : a q ≠ 0 := (ha q).ne'
        have hapq : a p + a q ≠ 0 := (add_pos (ha p) (ha q)).ne'
        field_simp [hap, haq, hapq]
    simp_rw [hterm_pq]
    set pairTerm : Fin m → Fin m → ℝ := fun j k ↦
      ∑ α : Fin d, ∑ β : Fin d,
        if 0 < eig j α ∧ 0 < eig k β then
          (eig j α * eig k β / (eig j α + eig k β)) * Complex.normSq (((U j)ᴴ * U k) α β)
        else 0
    have hexpand_p :
        (∑ p : PosIdx, ∑ q : PosIdx,
          if p.1.1 ≠ q.1.1 then
            (a p * a q / (a p + a q)) * Complex.normSq (((U p.1.1)ᴴ * U q.1.1) p.1.2 q.1.2)
          else 0) =
        ∑ j : Fin m, ∑ k : Fin m, if j ≠ k then pairTerm j k else 0 := by
      have hinner_q : ∀ p : PosIdx,
          (∑ q : PosIdx,
            if p.1.1 ≠ q.1.1 then
              (a p * a q / (a p + a q)) * Complex.normSq (((U p.1.1)ᴴ * U q.1.1) p.1.2 q.1.2)
            else 0) =
          ∑ k : Fin m, ∑ β : Fin d,
            if p.1.1 ≠ k ∧ 0 < eig k β then
              (eig p.1.1 p.1.2 * eig k β / (eig p.1.1 p.1.2 + eig k β)) *
                Complex.normSq (((U p.1.1)ᴴ * U k) p.1.2 β)
            else 0 := by
        intro p
        rw [sum_subtype_eq_sum_if (fun y : Fin m × Fin d ↦ 0 < eig y.1 y.2)
          (fun y ↦ if p.1.1 ≠ y.1 then
            (eig p.1.1 p.1.2 * eig y.1 y.2 / (eig p.1.1 p.1.2 + eig y.1 y.2)) *
              Complex.normSq (((U p.1.1)ᴴ * U y.1) p.1.2 y.2)
          else 0), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        by_cases hy : 0 < eig k β <;> by_cases hjk : p.1.1 ≠ k <;> simp [hy, hjk]
      simp_rw [hinner_q]
      rw [sum_subtype_eq_sum_if (fun x : Fin m × Fin d ↦ 0 < eig x.1 x.2)
        (fun x ↦ ∑ k : Fin m, ∑ β : Fin d,
          if x.1 ≠ k ∧ 0 < eig k β then
            (eig x.1 x.2 * eig k β / (eig x.1 x.2 + eig k β)) *
              Complex.normSq (((U x.1)ᴴ * U k) x.2 β)
          else 0), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpush : ∀ α : Fin d,
          (if 0 < eig j α then
            ∑ k : Fin m, ∑ β : Fin d,
              if j ≠ k ∧ 0 < eig k β then
                (eig j α * eig k β / (eig j α + eig k β)) * Complex.normSq (((U j)ᴴ * U k) α β)
              else 0
          else 0) =
          ∑ k : Fin m, ∑ β : Fin d,
            if j ≠ k then
              (if 0 < eig j α ∧ 0 < eig k β then
                (eig j α * eig k β / (eig j α + eig k β)) * Complex.normSq (((U j)ᴴ * U k) α β)
               else 0)
            else 0 := by
        intro α
        by_cases hx : 0 < eig j α
        · have hlhs :
              (if 0 < eig j α then
                ∑ k : Fin m, ∑ β : Fin d,
                  if j ≠ k ∧ 0 < eig k β then
                    (eig j α * eig k β / (eig j α + eig k β)) * Complex.normSq (((U j)ᴴ * U k) α β)
                  else 0
              else 0) =
              ∑ k : Fin m, ∑ β : Fin d,
                if j ≠ k ∧ 0 < eig k β then
                  (eig j α * eig k β / (eig j α + eig k β)) * Complex.normSq (((U j)ᴴ * U k) α β)
                else 0 := by simp [hx]
          rw [hlhs]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          by_cases hjk : j ≠ k <;> simp [hjk, hx]
        · simp [hx]
      simp_rw [hpush]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j ≠ k
      · simp [hjk, pairTerm]
      · simp [hjk]
    rw [hexpand_p]
    have hpair_symm : ∀ j k : Fin m, pairTerm k j = pairTerm j k := by
      intro j k
      simp only [pairTerm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases h1 : 0 < eig j α <;> by_cases h2 : 0 < eig k β
      · simp only [h1, h2, and_self, ↓reduceIte]
        have hconj : ((U k)ᴴ * U j) β α = star (((U j)ᴴ * U k) α β) := by
          simp only [Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hconj, normSq_star]
        ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hne_split : ∀ j k : Fin m,
        (if j ≠ k then pairTerm j k else 0) =
          (if j < k then pairTerm j k else 0) + (if k < j then pairTerm j k else 0) := by
      intro j k
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
      · simp
      · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
    simp_rw [hne_split, Finset.sum_add_distrib]
    have hgt_eq_lt :
        (∑ j : Fin m, ∑ k : Fin m, if k < j then pairTerm j k else 0) =
          ∑ j : Fin m, ∑ k : Fin m, if j < k then pairTerm j k else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hkj : k < j
      · simp [hkj, hpair_symm j k]
      · simp [hkj]
    rw [hgt_eq_lt, ← two_mul]
    symm
    rw [sum_subtype_eq_sum_if (fun r : Fin m × Fin m ↦ r.1 < r.2)
      (fun r ↦ spectralHarmonicOverlap (A r.1) (A r.2) (hA r.1) (hA r.2)),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j < k
    · simp [hjk, spectralHarmonicOverlap, pairTerm, U, eig]
    · simp [hjk]

  have hR_le :
      (∑ r : {r : Fin m × Fin m // r.1 < r.2},
        spectralHarmonicOverlap (A r.1.1) (A r.1.2) (hA r.1.1) (hA r.1.2)) ≤
      ∑ r : {r : Fin m × Fin m // r.1 < r.2},
        (((A r.1.1 + A r.1.2).trace).re -
          ((CFC.sqrt ((A r.1.1 - A r.1.2)ᴴ * (A r.1.1 - A r.1.2))).trace).re) := by
    exact Finset.sum_le_sum fun r _ ↦ pairwise_harmonic_le_helstrom (A r.1.1) (A r.1.2) (hA r.1.1) (hA r.1.2)

  linarith [hL_eq, hL4, hQ_eq, hR_le]

end AudenaertKittanehProof

theorem main_proof : TargetStatement := by
  intro m d _ _ A hA
  exact AudenaertKittanehProof.audenaert_kittaneh_c_eq_one m d A hA

end AudenaertKittanehSection
end __StandaloneProof

theorem verified_result : _root_.TargetStatement := main_proof
