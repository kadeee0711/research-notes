import Mathlib.Analysis.Matrix.PosDef

/-!
# Formal Lean 4 Proof: Two-Qubit CPTP `p = 3` Multiplicativity

Machine-checked proof of `unrestricted_qubit_p3_multiplicativity : UnrestrictedQubitP3Multiplicativity`
and `main_proof : TargetStatement` against the specification in `verifier.lean`, using Mathlib and
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`.

Structure:
- Module 1: PSD helpers, polynomial cubic trace convexity, and single-qubit Pauli-Bloch identities.
- Module 2: 2x2 SVD, unitary channel covariance, and pure-state Schmidt reduction.
- Module 3: 2x2 block cubic trace identity and zero-division polynomial SOS bound.
- Module 4: Aligned eigenbasis block bounds and shift cancellation in `M_01`.
- Module 5: 2D ONB, 2x2 Cholesky chord bound, and end-to-end assembly.
-/


open Matrix
open scoped ComplexOrder

namespace KingKoldanProof

/-! ## Module 1: PSD helpers, cubic trace convexity, and Pauli-Bloch identities -/

def pureState {d : ℕ} (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

lemma pureState_posSemidef {d : ℕ} (ψ : Fin d → ℂ) : (pureState ψ).PosSemidef := by
  let V : Matrix (Fin d) (Fin 1) ℂ := Matrix.of fun i _ => ψ i
  have hVV : pureState ψ = V * Vᴴ := by
    ext i j
    simp [pureState, V, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hVV]
  exact Matrix.posSemidef_self_mul_conjTranspose V

lemma pureState_trace {d : ℕ} (ψ : Fin d → ℂ) :
    Matrix.trace (pureState ψ) = ∑ i : Fin d, ((Complex.normSq (ψ i) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, pureState, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

lemma isDensityMatrix_pureState {d : ℕ} {ψ : Fin d → ℂ}
    (hψ : ∑ i : Fin d, Complex.normSq (ψ i) = 1) :
    IsDensityMatrix (pureState ψ) := by
  have hpsd := pureState_posSemidef ψ
  refine ⟨hpsd.isHermitian, hpsd, ?_⟩
  rw [pureState_trace]
  exact_mod_cast hψ

lemma posSemidef_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  let S : Matrix n n ℂ := (Real.sqrt c : ℂ) • (1 : Matrix n n ℂ)
  have hSM : ((c : ℂ) • M) = S * M * Sᴴ := by
    have hc_sqrt : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hc
    simp only [S, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, smul_smul, hc_sqrt]
  rw [hSM]
  exact hM.mul_mul_conjTranspose_same S

lemma kronQubit_add_left (A₁ A₂ B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronQubit (A₁ + A₂) B = kronQubit A₁ B + kronQubit A₂ B := by
  ext r c
  simp [kronQubit, add_mul]

lemma kronQubit_add_right (A B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kronQubit A (B₁ + B₂) = kronQubit A B₁ + kronQubit A B₂ := by
  ext r c
  simp [kronQubit, mul_add]

lemma kronQubit_sum_left {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronQubit (∑ i ∈ s, A i) B = ∑ i ∈ s, kronQubit (A i) B := by
  ext r c
  simp [kronQubit, Finset.sum_mul]

lemma kronQubit_sum_right {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    kronQubit A (∑ i ∈ s, B i) = ∑ i ∈ s, kronQubit A (B i) := by
  ext r c
  simp [kronQubit, Finset.mul_sum]

lemma kronQubit_smul_left (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronQubit (c • A) B = c • kronQubit A B := by
  ext r c'
  simp [kronQubit, mul_assoc]

lemma kronQubit_smul_right (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronQubit A (c • B) = c • kronQubit A B := by
  ext r c'
  simp [kronQubit, mul_left_comm]

lemma kronQubit_mul (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kronQubit A₁ B₁ * kronQubit A₂ B₂ = kronQubit (A₁ * A₂) (B₁ * B₂) := by
  ext r c
  simp only [kronQubit, Matrix.mul_apply, Matrix.of_apply,
    Fin.sum_univ_four, Fin.sum_univ_two, qubitSplitA, qubitSplitB]
  norm_num
  ring

lemma kronQubit_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kronQubit A B)ᴴ = kronQubit Aᴴ Bᴴ := by
  ext r c
  simp [kronQubit, Matrix.conjTranspose_apply, star_mul']

lemma kronQubit_one : kronQubit (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [kronQubit, qubitSplitA, qubitSplitB, Matrix.one_apply]

lemma matrix4_eq_sum_kronQubit_basis (X : Matrix (Fin 4) (Fin 4) ℂ) :
    X = ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
      X (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
        kronQubit (qubitBasisElem iA jA) (qubitBasisElem iB jB) := by
  ext r c
  simp only [Matrix.sum_apply, kronQubit, qubitBasisElem, Matrix.of_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c <;>
    simp [qubitPairIdx, qubitSplitA, qubitSplitB]

lemma sum_fin4_eq_pair {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    (∑ x : Fin 4, f x) = ∑ i : Fin 2, ∑ j : Fin 2, f (qubitPairIdx i j) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, qubitPairIdx]
  simp only [add_assoc]
  rfl

lemma kronQubit_sandwich_apply (K L : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Fin 4) (Fin 4) ℂ)
    (r c : Fin 4) :
    (kronQubit K L * ρ * (kronQubit K L)ᴴ) r c =
      ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
        ρ (qubitPairIdx iA iB) (qubitPairIdx jA jB) *
          ((K (qubitSplitA r) iA * star (K (qubitSplitA c) jA)) *
           (L (qubitSplitB r) iB * star (L (qubitSplitB c) jB))) := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, sum_fin4_eq_pair]
  simp only [kronQubit, Matrix.conjTranspose_apply, Matrix.of_apply,
    qubitSplitA_pair, qubitSplitB_pair, star_mul', Finset.sum_mul]
  conv_lhs => arg 2; ext jA; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun iA _ => Finset.sum_congr rfl fun jA _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun iB _ => Finset.sum_congr rfl fun jB _ => by ring

private lemma sum_fin2_4_pull2 {α : Type*} [AddCommMonoid α] {m₁ m₂ : ℕ}
    (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin m₁ → Fin m₂ → α) :
    (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ i₃ : Fin 2, ∑ i₄ : Fin 2, ∑ a : Fin m₁, ∑ b : Fin m₂,
        f i₁ i₂ i₃ i₄ a b) =
      ∑ a : Fin m₁, ∑ b : Fin m₂, ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ i₃ : Fin 2, ∑ i₄ : Fin 2,
        f i₁ i₂ i₃ i₄ a b := by
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib]

lemma tensorChannel_kraus_eq {Φ Ω : QubitMap} {m₁ m₂ : ℕ}
    {K : Fin m₁ → Matrix (Fin 2) (Fin 2) ℂ}
    {L : Fin m₂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : ∀ X, Φ X = ∑ a : Fin m₁, K a * X * (K a)ᴴ)
    (hΩ : ∀ Y, Ω Y = ∑ b : Fin m₂, L b * Y * (L b)ᴴ)
    (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    tensorChannel Φ Ω ρ =
      ∑ a : Fin m₁, ∑ b : Fin m₂, kronQubit (K a) (L b) * ρ * (kronQubit (K a) (L b))ᴴ := by
  ext r c
  rw [tensorChannel, LinearMap.coe_mk, AddHom.coe_mk]
  have hKbasis : ∀ iA jA α β : Fin 2,
      (Φ (qubitBasisElem iA jA)) α β =
        ∑ a : Fin m₁, K a α iA * star (K a β jA) := by
    intro iA jA α β
    rw [hΦ]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      qubitBasisElem, Matrix.of_apply, Fin.sum_univ_two]
    fin_cases iA <;> fin_cases jA <;> simp
  have hLbasis : ∀ iB jB α β : Fin 2,
      (Ω (qubitBasisElem iB jB)) α β =
        ∑ b : Fin m₂, L b α iB * star (L b β jB) := by
    intro iB jB α β
    rw [hΩ]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      qubitBasisElem, Matrix.of_apply, Fin.sum_univ_two]
    fin_cases iB <;> fin_cases jB <;> simp
  have hL :
      (∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
        (ρ (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
          kronQubit (Φ (qubitBasisElem iA jA)) (Ω (qubitBasisElem iB jB)))) r c =
      ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2, ∑ a : Fin m₁, ∑ b : Fin m₂,
        ρ (qubitPairIdx iA iB) (qubitPairIdx jA jB) *
          ((K a (qubitSplitA r) iA * star (K a (qubitSplitA c) jA)) *
           (L b (qubitSplitB r) iB * star (L b (qubitSplitB c) jB))) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronQubit, Matrix.of_apply,
      hKbasis, hLbasis, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun iA _ => Finset.sum_congr rfl fun jA _ =>
      Finset.sum_congr rfl fun iB _ => Finset.sum_congr rfl fun jB _ => ?_
    rw [Finset.sum_comm]
  have hR :
      (∑ a : Fin m₁, ∑ b : Fin m₂, kronQubit (K a) (L b) * ρ * (kronQubit (K a) (L b))ᴴ) r c =
      ∑ a : Fin m₁, ∑ b : Fin m₂, ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
        ρ (qubitPairIdx iA iB) (qubitPairIdx jA jB) *
          ((K a (qubitSplitA r) iA * star (K a (qubitSplitA c) jA)) *
           (L b (qubitSplitB r) iB * star (L b (qubitSplitB c) jB))) := by
    simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact kronQubit_sandwich_apply (K a) (L b) ρ r c
  rw [hL, hR]
  exact sum_fin2_4_pull2 fun iA jA iB jB a b =>
    ρ (qubitPairIdx iA iB) (qubitPairIdx jA jB) *
      ((K a (qubitSplitA r) iA * star (K a (qubitSplitA c) jA)) *
       (L b (qubitSplitB r) iB * star (L b (qubitSplitB c) jB)))

lemma tensorChannel_posSemidef {Φ Ω : QubitMap}
    (hΦ : IsQubitCPTP Φ) (hΩ : IsQubitCPTP Ω)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : X.PosSemidef) :
    (tensorChannel Φ Ω X).PosSemidef := by
  obtain ⟨m₁, K, hK, _⟩ := (isQubitCPTP_iff_hasQubitKrausCPTP Φ).mp hΦ
  obtain ⟨m₂, L, hL, _⟩ := (isQubitCPTP_iff_hasQubitKrausCPTP Ω).mp hΩ
  rw [tensorChannel_kraus_eq hK hL X]
  refine Matrix.posSemidef_sum Finset.univ fun a _ => ?_
  exact Matrix.posSemidef_sum Finset.univ fun b _ =>
    hX.mul_mul_conjTranspose_same (kronQubit (K a) (L b))

lemma tensorChannel_cube_im_zero {Φ Ω : QubitMap}
    (hΦ : IsQubitCPTP Φ) (hΩ : IsQubitCPTP Ω)
    {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : X.PosSemidef) :
    (Matrix.trace ((tensorChannel Φ Ω X) ^ 3)).im = 0 := by
  have hσ := tensorChannel_posSemidef hΦ hΩ hX
  exact (Complex.nonneg_iff.mp (hσ.pow 3).trace_nonneg).2.symm

lemma trace_add_smul_cube {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : Matrix n n ℂ) (c : ℂ) :
    Matrix.trace ((A + c • Δ) ^ 3) =
      Matrix.trace (A ^ 3) + 3 * c * Matrix.trace (A * A * Δ) +
      3 * c ^ 2 * Matrix.trace (Δ * A * Δ) + c ^ 3 * Matrix.trace (Δ ^ 3) := by
  have hpow : (A + c • Δ) ^ 3 =
      (A + c • Δ) * (A + c • Δ) * (A + c • Δ) := by
    simp only [pow_succ, pow_zero, one_mul]
  rw [hpow]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have h1 : Matrix.trace (A * (Δ * A)) = Matrix.trace (A * (A * Δ)) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * Δ) A]
  have h2 : Matrix.trace (Δ * (A * A)) = Matrix.trace (A * (A * Δ)) := by
    rw [Matrix.trace_mul_comm Δ (A * A), Matrix.mul_assoc]
  have h4 : Matrix.trace (Δ * (Δ * A)) = Matrix.trace (Δ * (A * Δ)) := by
    rw [Matrix.trace_mul_comm Δ (Δ * A), Matrix.mul_assoc]
  have h3 : Matrix.trace (A * (Δ * Δ)) = Matrix.trace (Δ * (A * Δ)) := by
    rw [Matrix.trace_mul_comm A (Δ * Δ), Matrix.mul_assoc, h4]
  have hA3 : Matrix.trace (A * (A * A)) = Matrix.trace (A ^ 3) := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  have hD3 : Matrix.trace (Δ * (Δ * Δ)) = Matrix.trace (Δ ^ 3) := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
  rw [h1, h2, h3, h4, hA3, hD3, ← Matrix.mul_assoc A A Δ, ← Matrix.mul_assoc Δ A Δ]
  ring

lemma cubic_trace_convex_two {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Matrix.trace ((((1 - t : ℝ) : ℂ) • A + (t : ℂ) • B) ^ 3)).re ≤
      (1 - t) * (Matrix.trace (A ^ 3)).re + t * (Matrix.trace (B ^ 3)).re := by
  let Δ : Matrix n n ℂ := B - A
  let X : Matrix n n ℂ := ((1 - t : ℝ) : ℂ) • A + (t : ℂ) • B
  have hAX : A = X + (-(t : ℂ)) • Δ := by
    dsimp [X, Δ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hBX : B = X + ((1 - t : ℝ) : ℂ) • Δ := by
    dsimp [X, Δ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have htrA := trace_add_smul_cube X Δ (-(t : ℂ))
  have htrB := trace_add_smul_cube X Δ ((1 - t : ℝ) : ℂ)
  rw [← hAX] at htrA
  rw [← hBX] at htrB
  have hX1 : Matrix.trace (Δ * X * Δ) =
      ((1 - t : ℝ) : ℂ) * Matrix.trace (Δ * A * Δ) + (t : ℂ) * Matrix.trace (Δ * B * Δ) := by
    have hmul : Δ * X * Δ =
        ((1 - t : ℝ) : ℂ) • (Δ * A * Δ) + (t : ℂ) • (Δ * B * Δ) := by
      simp only [X, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hD3 : Matrix.trace (Δ ^ 3) = Matrix.trace (Δ * B * Δ) - Matrix.trace (Δ * A * Δ) := by
    have hpow : Δ ^ 3 = Δ * B * Δ - Δ * A * Δ := by
      simp only [pow_succ, pow_zero, one_mul, Δ]
      noncomm_ring
    rw [hpow, Matrix.trace_sub]
  have hcomb : ((1 - t : ℝ) : ℂ) * Matrix.trace (A ^ 3) + (t : ℂ) * Matrix.trace (B ^ 3) -
      Matrix.trace (X ^ 3) =
      ((t * (1 - t) : ℝ) : ℂ) *
        (((2 - t : ℝ) : ℂ) * Matrix.trace (Δ * A * Δ) +
         ((1 + t : ℝ) : ℂ) * Matrix.trace (Δ * B * Δ)) := by
    rw [htrA, htrB, hX1, hD3]
    push_cast
    ring
  have hΔherm : Δᴴ = Δ := (hB.isHermitian.sub hA.isHermitian).eq
  have hDAD : (Δ * A * Δ).PosSemidef := by
    have h1 := hA.mul_mul_conjTranspose_same Δ
    simpa [hΔherm] using h1
  have hDBD : (Δ * B * Δ).PosSemidef := by
    have h1 := hB.mul_mul_conjTranspose_same Δ
    simpa [hΔherm] using h1
  have hDAD_nn : 0 ≤ (Matrix.trace (Δ * A * Δ)).re :=
    (Complex.nonneg_iff.mp hDAD.trace_nonneg).1
  have hDBD_nn : 0 ≤ (Matrix.trace (Δ * B * Δ)).re :=
    (Complex.nonneg_iff.mp hDBD.trace_nonneg).1
  have hre := congr_arg Complex.re hcomb
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  have hgap : 0 ≤ t * (1 - t) *
      ((2 - t) * (Matrix.trace (Δ * A * Δ)).re + (1 + t) * (Matrix.trace (Δ * B * Δ)).re) := by
    refine mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) ?_
    exact add_nonneg (mul_nonneg (by linarith) hDAD_nn) (mul_nonneg (by linarith) hDBD_nn)
  linarith

lemma cubic_trace_convex_finset {n : Type*} [Fintype n] [DecidableEq n]
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι → ℝ) (M : ι → Matrix n n ℂ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i)
    (hp_sum : ∑ i ∈ s, p i = 1)
    (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (Matrix.trace ((∑ i ∈ s, (p i : ℂ) • M i) ^ 3)).re ≤
      ∑ i ∈ s, p i * (Matrix.trace ((M i) ^ 3)).re := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    simp at hp_sum
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at hp_sum
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    by_cases ht_sum0 : ∑ i ∈ t, p i = 0
    · have ha1 : p a = 1 := by linarith
      have ht_zero : ∀ i ∈ t, p i = 0 := fun i hi =>
        le_antisymm
          ((Finset.single_le_sum (fun j hj => hp_nn j (Finset.mem_insert_of_mem hj)) hi).trans
            (le_of_eq ht_sum0))
          (hp_nn i (Finset.mem_insert_of_mem hi))
      have hM_sum : ∑ i ∈ t, (p i : ℂ) • M i = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [ht_zero i hi]
      have hR_sum : ∑ i ∈ t, p i * (Matrix.trace ((M i) ^ 3)).re = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [ht_zero i hi]
      rw [hM_sum, hR_sum, ha1]
      simp
    · set S : ℝ := ∑ i ∈ t, p i
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi => hp_nn i (Finset.mem_insert_of_mem hi)
      have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm ht_sum0)
      have hS_le1 : S ≤ 1 := by linarith [hp_nn a (Finset.mem_insert_self a t)]
      let q : ι → ℝ := fun i => p i / S
      have hq_nn : ∀ i ∈ t, 0 ≤ q i := fun i hi =>
        div_nonneg (hp_nn i (Finset.mem_insert_of_mem hi)) hS_nn
      have hq_sum : ∑ i ∈ t, q i = 1 := by
        simp only [q, ← Finset.sum_div]
        exact div_self (ne_of_gt hS_pos)
      have ih_t := ih q hq_nn hq_sum (fun i hi => hM i (Finset.mem_insert_of_mem hi))
      let B : Matrix n n ℂ := ∑ i ∈ t, (q i : ℂ) • M i
      have hB_psd : B.PosSemidef := Matrix.posSemidef_sum t fun i hi =>
        posSemidef_real_smul (hM i (Finset.mem_insert_of_mem hi)) (hq_nn i hi)
      have hsplit : (p a : ℂ) • M a + ∑ i ∈ t, (p i : ℂ) • M i =
          ((1 - S : ℝ) : ℂ) • M a + (S : ℂ) • B := by
        have h1S : (1 - S : ℝ) = p a := by linarith
        rw [h1S]
        congr 1
        simp only [B, Finset.smul_sum, smul_smul, q]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hS_ne : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hS_pos)
        congr 1
        push_cast
        field_simp [hS_ne]
      rw [hsplit]
      have htwo := cubic_trace_convex_two (hM a (Finset.mem_insert_self a t)) hB_psd hS_nn hS_le1
      have hS_mul : S * (Matrix.trace (B ^ 3)).re ≤
          ∑ i ∈ t, p i * (Matrix.trace ((M i) ^ 3)).re := by
        calc
          S * (Matrix.trace (B ^ 3)).re
              ≤ S * ∑ i ∈ t, q i * (Matrix.trace ((M i) ^ 3)).re :=
            mul_le_mul_of_nonneg_left ih_t hS_nn
          _ = ∑ i ∈ t, S * (q i * (Matrix.trace ((M i) ^ 3)).re) := Finset.mul_sum ..
          _ = ∑ i ∈ t, p i * (Matrix.trace ((M i) ^ 3)).re := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [q]
            field_simp [ne_of_gt hS_pos]
      have h1S : 1 - S = p a := by linarith
      have htwo' : (Matrix.trace ((((1 - S : ℝ) : ℂ) • M a + (S : ℂ) • B) ^ 3)).re ≤
          p a * (Matrix.trace (M a ^ 3)).re + S * (Matrix.trace (B ^ 3)).re := by
        simpa [h1S] using htwo
      linarith

lemma densityMatrix_eq_sum_pureState {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ∃ (p : Fin d → ℝ) (ψ : Fin d → Fin d → ℂ),
      (∀ k, 0 ≤ p k) ∧
      (∑ k : Fin d, p k = 1) ∧
      (∀ k, ∑ r : Fin d, Complex.normSq (ψ k r) = 1) ∧
      ρ = ∑ k : Fin d, (p k : ℂ) • pureState (ψ k) := by
  rcases hρ with ⟨hρH, hρpsd, hρtr⟩
  let U : Matrix (Fin d) (Fin d) ℂ :=
    (hρH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let p : Fin d → ℝ := hρH.eigenvalues
  let ψ : Fin d → Fin d → ℂ := fun k r => U r k
  refine ⟨p, ψ, fun k => hρpsd.eigenvalues_nonneg k, ?_, ?_, ?_⟩
  · have hspec := hρH.spectral_theorem
    have htr_diag : Matrix.trace ρ = ∑ k : Fin d, (p k : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
      have hUU : star (hρH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
          (hρH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 :=
        Unitary.coe_star_mul_self hρH.eigenvectorUnitary
      rw [hUU, one_mul]
      simp [p, Matrix.trace_diagonal]
    have hre := congr_arg Complex.re (htr_diag.symm.trans hρtr)
    simpa using hre
  · intro k
    have hUU : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hρH.eigenvectorUnitary
    have hkk := congr_fun (congr_fun hUU k) k
    have hkk' : (∑ r : Fin d, ((Complex.normSq (ψ k r) : ℝ) : ℂ)) = 1 := by
      simpa [ψ, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.conj_mul', Complex.normSq_eq_norm_sq] using hkk
    exact_mod_cast congr_arg Complex.re hkk'
  · have hspec := hρH.spectral_theorem
    ext i j
    have hij := congr_fun (congr_fun hspec i) j
    simpa [U, p, ψ, Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, pureState, Matrix.of_apply, smul_eq_mul,
      mul_assoc, mul_left_comm, mul_comm] using hij

/-! ### Pauli matrices and single-qubit Bloch formula -/

def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

noncomputable def blochMat (r : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + ∑ a : Fin 3, (r a : ℂ) • pauli a)

lemma pauli_isHermitian (a : Fin 3) : (pauli a).IsHermitian := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.conjTranspose_apply]

lemma blochMat_isHermitian (r : Fin 3 → ℝ) : (blochMat r).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochMat, pauli, Fin.sum_univ_three, Matrix.conjTranspose_apply] <;>
    ring

lemma blochMat_trace (r : Fin 3 → ℝ) : Matrix.trace (blochMat r) = 1 := by
  simp only [blochMat, pauli, Fin.sum_univ_three, Matrix.trace_fin_two,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, ↓reduceIte]
  push_cast
  ring

lemma isDensityMatrix_blochMat {r : Fin 3 → ℝ} (hr : dot3 r r ≤ 1) :
    IsDensityMatrix (blochMat r) := by
  refine ⟨blochMat_isHermitian r, ?_, blochMat_trace r⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (blochMat_isHermitian r) fun x => ?_
  let x0 := (x 0).re
  let y0 := (x 0).im
  let x1 := (x 1).re
  let y1 := (x 1).im
  have hval : star x ⬝ᵥ (blochMat r *ᵥ x) =
      (((1 + r 2) * (x0 ^ 2 + y0 ^ 2) + (1 - r 2) * (x1 ^ 2 + y1 ^ 2) +
        2 * r 0 * (x0 * x1 + y0 * y1) + 2 * r 1 * (x0 * y1 - y0 * x1)) / 2 : ℝ) := by
    apply Complex.ext
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, blochMat, pauli,
        Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply, Pi.star_apply, Complex.star_def, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      norm_num [x0, y0, x1, y1]
      ring
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, blochMat, pauli,
        Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply, Pi.star_apply, Complex.star_def, smul_eq_mul,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      norm_num [x0, y0, x1, y1]
      ring
  rw [hval, Complex.nonneg_iff]
  refine ⟨?_, rfl⟩
  simp only [Complex.ofReal_re]
  dsimp [dot3] at hr
  have hr2_sq : r 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
  have ha_nn : 0 ≤ 1 + r 2 := by nlinarith
  by_cases ha0 : 1 + r 2 = 0
  · have hr2 : r 2 = -1 := by linarith
    have hr0 : r 0 = 0 := by nlinarith [sq_nonneg (r 1)]
    have hr1 : r 1 = 0 := by nlinarith [sq_nonneg (r 0)]
    rw [ha0, hr0, hr1, hr2]
    nlinarith [sq_nonneg x1, sq_nonneg y1]
  · have ha_pos : 0 < 1 + r 2 := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hmul : 0 ≤ (1 + r 2) * ((1 + r 2) * (x0 ^ 2 + y0 ^ 2) + (1 - r 2) * (x1 ^ 2 + y1 ^ 2) +
        2 * r 0 * (x0 * x1 + y0 * y1) + 2 * r 1 * (x0 * y1 - y0 * x1)) := by
      have hid : (1 + r 2) * ((1 + r 2) * (x0 ^ 2 + y0 ^ 2) + (1 - r 2) * (x1 ^ 2 + y1 ^ 2) +
          2 * r 0 * (x0 * x1 + y0 * y1) + 2 * r 1 * (x0 * y1 - y0 * x1)) =
          ((1 + r 2) * x0 + r 0 * x1 + r 1 * y1) ^ 2 +
          ((1 + r 2) * y0 + r 0 * y1 - r 1 * x1) ^ 2 +
          (1 - (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2)) * (x1 ^ 2 + y1 ^ 2) := by
        ring
      rw [hid]
      exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (by linarith) (add_nonneg (sq_nonneg x1) (sq_nonneg y1)))
    have hnonneg_num : 0 ≤ (1 + r 2) * (x0 ^ 2 + y0 ^ 2) + (1 - r 2) * (x1 ^ 2 + y1 ^ 2) +
        2 * r 0 * (x0 * x1 + y0 * y1) + 2 * r 1 * (x0 * y1 - y0 * x1) :=
      nonneg_of_mul_nonneg_right hmul ha_pos
    linarith

lemma trace_blochMat_cube_re (w : Fin 3 → ℝ) :
    (Matrix.trace ((blochMat w) ^ 3)).re = (1 + 3 * dot3 w w) / 4 := by
  have htr : Matrix.trace (blochMat w) = 1 := blochMat_trace w
  have hdet : (blochMat w).det = ((1 - dot3 w w) / 4 : ℂ) := by
    simp only [blochMat, pauli, dot3, Fin.sum_univ_three, Matrix.det_fin_two,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    norm_num
    ring_nf
    simp [Complex.I_sq]
    ring
  have hcube : Matrix.trace ((blochMat w) ^ 3) =
      (Matrix.trace (blochMat w)) ^ 3 - 3 * Matrix.trace (blochMat w) * (blochMat w).det := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_apply, Matrix.trace_fin_two,
      Matrix.det_fin_two, Fin.sum_univ_two]
    ring
  rw [hcube, htr, hdet]
  simp only [one_pow, mul_one]
  norm_num
  ring

noncomputable def blochShift (Ψ : QubitMap) (a : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (Matrix.trace (pauli a * Ψ 1)).re

noncomputable def blochTrans (Ψ : QubitMap) (a b : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (Matrix.trace (pauli a * Ψ (pauli b))).re

noncomputable def blochAffine (Ψ : QubitMap) (r : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  ∑ b : Fin 3, blochTrans Ψ a b * r b + blochShift Ψ a

noncomputable def blochUpper (Ψ : QubitMap) : ℝ :=
  (4 * nu3Cubed Ψ - 1) / 3

lemma qubit2_eq_pauli_decomp (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X = ((1 / 2 : ℝ) : ℂ) • (Matrix.trace X • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ a : Fin 3, Matrix.trace (pauli a * X) • pauli a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma cptp_hermitian_preserving {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    (Ψ X).IsHermitian := by
  obtain ⟨m, K, hK, _⟩ := (isQubitCPTP_iff_hasQubitKrausCPTP Ψ).mp hΨ
  rw [hK X]
  ext i j
  simp only [Matrix.sum_apply, Matrix.conjTranspose_apply]
  have hterm : ∀ k : Fin m,
      star ((K k * X * (K k)ᴴ) j i) = (K k * X * (K k)ᴴ) i j := by
    intro k
    have hh : (K k * X * (K k)ᴴ)ᴴ = K k * X * (K k)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX.eq,
        Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hh i) j
  simp only [star_sum, hterm]

lemma cptp_trace_preserving {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (Ψ X) = Matrix.trace X := by
  obtain ⟨m, K, hK, hTP⟩ := (isQubitCPTP_iff_hasQubitKrausCPTP Ψ).mp hΨ
  rw [hK X, Matrix.trace_sum]
  have hcyc : ∀ k : Fin m, Matrix.trace (K k * X * (K k)ᴴ) = Matrix.trace (((K k)ᴴ * K k) * X) := by
    intro k
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, hTP, one_mul]

lemma trace_pauli_hermitian_im_zero {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.IsHermitian)
    (a : Fin 3) : (Matrix.trace (pauli a * Y)).im = 0 := by
  have hstar : star (Matrix.trace (pauli a * Y)) = Matrix.trace (pauli a * Y) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hY.eq, (pauli_isHermitian a).eq,
      Matrix.trace_mul_comm]
  simpa [Complex.star_def, Complex.conj_eq_iff_im] using hstar

lemma cptp_apply_one_pauli {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ) :
    Ψ 1 = 1 + ∑ a : Fin 3, (blochShift Ψ a : ℂ) • pauli a := by
  have hH : (Ψ 1).IsHermitian := cptp_hermitian_preserving hΨ Matrix.isHermitian_one
  have htr : Matrix.trace (Ψ 1) = 2 := by
    rw [cptp_trace_preserving hΨ 1]
    simp
  conv_lhs => rw [qubit2_eq_pauli_decomp (Ψ 1)]
  rw [htr]
  have hcoeff : ∀ a : Fin 3, Matrix.trace (pauli a * Ψ 1) = (2 * blochShift Ψ a : ℂ) := by
    intro a
    apply Complex.ext
    · simp [blochShift]
    · simpa using trace_pauli_hermitian_im_zero hH a
  simp_rw [hcoeff]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.one_apply, mul_assoc, ← Finset.mul_sum]
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma cptp_apply_pauli {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ) (b : Fin 3) :
    Ψ (pauli b) = ∑ a : Fin 3, (blochTrans Ψ a b : ℂ) • pauli a := by
  have hH : (Ψ (pauli b)).IsHermitian := cptp_hermitian_preserving hΨ (pauli_isHermitian b)
  have htr0 : Matrix.trace (pauli b) = 0 := by
    fin_cases b <;> simp [pauli, Matrix.trace_fin_two]
  have htr : Matrix.trace (Ψ (pauli b)) = 0 := by
    rw [cptp_trace_preserving hΨ (pauli b), htr0]
  conv_lhs => rw [qubit2_eq_pauli_decomp (Ψ (pauli b))]
  rw [htr, zero_smul, zero_add]
  have hcoeff : ∀ a : Fin 3, Matrix.trace (pauli a * Ψ (pauli b)) = (2 * blochTrans Ψ a b : ℂ) := by
    intro a
    apply Complex.ext
    · simp [blochTrans]
    · simpa using trace_pauli_hermitian_im_zero hH a
  simp_rw [hcoeff]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  norm_num
  ring

lemma cptp_apply_blochMat {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ) (r : Fin 3 → ℝ) :
    Ψ (blochMat r) = blochMat (blochAffine Ψ r) := by
  simp only [blochMat, map_smul, map_add, map_sum, cptp_apply_one_pauli hΨ, cptp_apply_pauli hΨ]
  congr 1
  rw [add_assoc]
  congr 1
  simp only [blochAffine, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, add_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← add_smul, ← Finset.sum_smul]
  congr 1
  push_cast
  simp only [mul_comm, add_comm]

lemma cptp_apply_traceless_complex {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ) (z : Fin 3 → ℂ) :
    Ψ (((1 / 2 : ℝ) : ℂ) • ∑ b : Fin 3, z b • pauli b) =
      ((1 / 2 : ℝ) : ℂ) • ∑ a : Fin 3, (∑ b : Fin 3, (blochTrans Ψ a b : ℂ) * z b) • pauli a := by
  simp only [map_smul, map_sum, cptp_apply_pauli hΨ, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  ring

lemma blochAffine_normSq_le_blochUpper {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ)
    {r : Fin 3 → ℝ} (hr : dot3 r r ≤ 1) :
    dot3 (blochAffine Ψ r) (blochAffine Ψ r) ≤ blochUpper Ψ := by
  have hρ := isDensityMatrix_blochMat hr
  have hle : (Matrix.trace ((Ψ (blochMat r)) ^ 3)).re ≤ nu3Cubed Ψ :=
    le_csSup (outputCubicTraceSet_bddAbove hΨ) ⟨blochMat r, hρ, rfl⟩
  rw [cptp_apply_blochMat hΨ r, trace_blochMat_cube_re] at hle
  dsimp [blochUpper]
  linarith

lemma blochUpper_props {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ) :
    0 ≤ blochUpper Ψ ∧ blochUpper Ψ ≤ 1 ∧ (blochUpper Ψ) ^ 3 ≤ (nu3Cubed Ψ) ^ 2 := by
  have h0 : dot3 (0 : Fin 3 → ℝ) 0 ≤ 1 := by simp [dot3]
  have hshift := blochAffine_normSq_le_blochUpper hΨ h0
  have hnn_aff : 0 ≤ dot3 (blochAffine Ψ 0) (blochAffine Ψ 0) := by
    dsimp [dot3]; nlinarith [sq_nonneg (blochAffine Ψ 0 0), sq_nonneg (blochAffine Ψ 0 1),
      sq_nonneg (blochAffine Ψ 0 2)]
  have hbu_nn : 0 ≤ blochUpper Ψ := hnn_aff.trans hshift
  have hnu_le1 : nu3Cubed Ψ ≤ 1 :=
    csSup_le (outputCubicTraceSet_nonempty Ψ) fun _ ⟨_, hρ, hx⟩ =>
      hx ▸ (cptp_output_cubicTrace_props hΨ hρ).2.2.2
  have hbu_le1 : blochUpper Ψ ≤ 1 := by
    dsimp [blochUpper]; linarith
  have hnu_eq : nu3Cubed Ψ = (1 + 3 * blochUpper Ψ) / 4 := by
    dsimp [blochUpper]; ring
  have hpoly : (nu3Cubed Ψ) ^ 2 - (blochUpper Ψ) ^ 3 =
      (1 - blochUpper Ψ) * (16 * (blochUpper Ψ) ^ 2 + 7 * blochUpper Ψ + 1) / 16 := by
    rw [hnu_eq]; ring
  have hpoly_nn : 0 ≤ (nu3Cubed Ψ) ^ 2 - (blochUpper Ψ) ^ 3 := by
    rw [hpoly]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hbu_le1) (by nlinarith)) (by norm_num)
  exact ⟨hbu_nn, hbu_le1, by linarith⟩

lemma blochTrans_antipodal_real {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ)
    {v : Fin 3 → ℝ} (hv : dot3 v v ≤ 1) :
    dot3 (fun a => ∑ b : Fin 3, blochTrans Ψ a b * v b)
         (fun a => ∑ b : Fin 3, blochTrans Ψ a b * v b) ≤ blochUpper Ψ := by
  have hp := blochAffine_normSq_le_blochUpper hΨ hv
  have hm : dot3 (-v) (-v) ≤ 1 := by simpa [dot3] using hv
  have hn := blochAffine_normSq_le_blochUpper hΨ hm
  have havg : dot3 (fun a => ∑ b : Fin 3, blochTrans Ψ a b * v b)
                   (fun a => ∑ b : Fin 3, blochTrans Ψ a b * v b) +
              dot3 (blochShift Ψ) (blochShift Ψ) =
      (dot3 (blochAffine Ψ v) (blochAffine Ψ v) +
       dot3 (blochAffine Ψ (-v)) (blochAffine Ψ (-v))) / 2 := by
    simp only [dot3, blochAffine, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  have hs_nn : 0 ≤ dot3 (blochShift Ψ) (blochShift Ψ) := by
    dsimp [dot3]; nlinarith [sq_nonneg (blochShift Ψ 0), sq_nonneg (blochShift Ψ 1),
      sq_nonneg (blochShift Ψ 2)]
  linarith

lemma blochTrans_complex_normSq_le {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ) (z : Fin 3 → ℂ) :
    ∑ a : Fin 3, Complex.normSq (∑ b : Fin 3, (blochTrans Ψ a b : ℂ) * z b) ≤
      blochUpper Ψ * ∑ b : Fin 3, Complex.normSq (z b) := by
  let zr : Fin 3 → ℝ := fun b => (z b).re
  let zi : Fin 3 → ℝ := fun b => (z b).im
  have hsplit : ∑ a : Fin 3, Complex.normSq (∑ b : Fin 3, (blochTrans Ψ a b : ℂ) * z b) =
      dot3 (fun a => ∑ b : Fin 3, blochTrans Ψ a b * zr b)
           (fun a => ∑ b : Fin 3, blochTrans Ψ a b * zr b) +
      dot3 (fun a => ∑ b : Fin 3, blochTrans Ψ a b * zi b)
           (fun a => ∑ b : Fin 3, blochTrans Ψ a b * zi b) := by
    simp only [Fin.sum_univ_three, Complex.normSq_apply, dot3,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    simp only [zr, zi]
    ring
  have hreal_bound : ∀ u : Fin 3 → ℝ,
      dot3 (fun a => ∑ b : Fin 3, blochTrans Ψ a b * u b)
           (fun a => ∑ b : Fin 3, blochTrans Ψ a b * u b) ≤
        blochUpper Ψ * dot3 u u := by
    intro u
    by_cases hu0 : dot3 u u = 0
    · have hu_zero : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
        dsimp [dot3] at hu0
        exact ⟨by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)],
               by nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)],
               by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]⟩
      simp [dot3, hu_zero.1, hu_zero.2.1, hu_zero.2.2, Fin.sum_univ_three]
    · have hu_nn : 0 ≤ dot3 u u := by
        dsimp [dot3]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have hu_pos : 0 < dot3 u u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      let s := Real.sqrt (dot3 u u)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
      have hs_sq : s ^ 2 = dot3 u u := Real.sq_sqrt hu_nn
      let v : Fin 3 → ℝ := fun b => u b / s
      have hv : dot3 v v ≤ 1 := by
        have hvv : dot3 v v = 1 := by
          dsimp [v, dot3]
          field_simp [ne_of_gt hs_pos]
          dsimp [dot3] at hs_sq
          linarith
        exact le_of_eq hvv
      have htv := blochTrans_antipodal_real hΨ hv
      have hscale : dot3 (fun a => ∑ b : Fin 3, blochTrans Ψ a b * u b)
                         (fun a => ∑ b : Fin 3, blochTrans Ψ a b * u b) =
          dot3 u u * dot3 (fun a => ∑ b : Fin 3, blochTrans Ψ a b * v b)
                          (fun a => ∑ b : Fin 3, blochTrans Ψ a b * v b) := by
        dsimp [v, dot3]
        simp only [Fin.sum_univ_three]
        field_simp [ne_of_gt hs_pos]
        dsimp [dot3] at hs_sq
        rw [hs_sq]
        ring
      rw [hscale]
      calc
        dot3 u u * dot3 (fun a => ∑ b : Fin 3, blochTrans Ψ a b * v b)
                        (fun a => ∑ b : Fin 3, blochTrans Ψ a b * v b)
            ≤ dot3 u u * blochUpper Ψ := mul_le_mul_of_nonneg_left htv hu_nn
        _ = blochUpper Ψ * dot3 u u := mul_comm _ _
  rw [hsplit]
  have hsum_z : ∑ b : Fin 3, Complex.normSq (z b) = dot3 zr zr + dot3 zi zi := by
    simp only [Fin.sum_univ_three, Complex.normSq_apply, dot3, zr, zi]
    ring
  rw [hsum_z, mul_add]
  exact add_le_add (hreal_bound zr) (hreal_bound zi)

/-! ## Module 2: 2x2 SVD, unitary channel covariance, and Schmidt reduction -/

def IsUnitary2 {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

lemma isUnitary2_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsUnitary2 (1 : Matrix n n ℂ) := by
  simp [IsUnitary2]

lemma isUnitary2_pauli0 : IsUnitary2 (pauli 0) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

lemma isUnitary2_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : IsUnitary2 U) : IsUnitary2 Uᴴ := by
  simpa [IsUnitary2] using And.symm hU

lemma isUnitary2_mul {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℂ} (hU : IsUnitary2 U) (hV : IsUnitary2 V) : IsUnitary2 (U * V) := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hV.1, one_mul, hU.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU.2, one_mul, hV.2]

lemma isUnitary2_kronQubit {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsUnitary2 A) (hB : IsUnitary2 B) : IsUnitary2 (kronQubit A B) := by
  constructor
  · rw [kronQubit_conjTranspose, kronQubit_mul, hA.1, hB.1, kronQubit_one]
  · rw [kronQubit_conjTranspose, kronQubit_mul, hA.2, hB.2, kronQubit_one]

lemma isUnitary2_of_eigenvectorUnitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    IsUnitary2 (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  constructor
  · simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  · simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary

lemma isUnitary2_trace_cube {n : Type*} [Fintype n] [DecidableEq n]
    {U X : Matrix n n ℂ} (hU : IsUnitary2 U) :
    Matrix.trace ((U * X * Uᴴ) ^ 3) = Matrix.trace (X ^ 3) := by
  have hpow : (U * X * Uᴴ) ^ 3 = U * (X ^ 3) * Uᴴ := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU.2, one_mul,
        ← Matrix.mul_assoc Uᴴ U, hU.2, one_mul]
  rw [hpow, Matrix.trace_mul_cycle, hU.2, one_mul]

lemma isDensityMatrix_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U ρ : Matrix n n ℂ} (hU : IsUnitary2 U) (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (U * ρ * Uᴴ) := by
  rcases hρ with ⟨hρH, hρpsd, hρtr⟩
  refine ⟨?_, hρpsd.mul_mul_conjTranspose_same U, ?_⟩
  · ext i j
    have hh : (U * ρ * Uᴴ)ᴴ = U * ρ * Uᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρH.eq,
        Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hh i) j
  · rw [Matrix.trace_mul_cycle, hU.2, one_mul, hρtr]

lemma isUnitary2_from_col (u : Fin 2 → ℂ)
    (hu : Complex.normSq (u 0) + Complex.normSq (u 1) = 1) :
    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => if j = 0 then u i else (if i = 0 then -star (u 1) else star (u 0))
    IsUnitary2 U := by
  intro U
  have hnorm : u 0 * star (u 0) + u 1 * star (u 1) = 1 := by
    have huC : ((Complex.normSq (u 0) + Complex.normSq (u 1) : ℝ) : ℂ) = 1 := by exact_mod_cast hu
    rw [Complex.ofReal_add] at huC
    simpa [Complex.star_def, Complex.mul_conj] using huC
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · simpa [Complex.star_def, mul_comm] using hnorm
  · ring
  · ring
  · simpa [Complex.star_def, add_comm, mul_comm] using hnorm
  · simpa [Complex.star_def, mul_comm] using hnorm
  · ring
  · ring
  · simpa [Complex.star_def, add_comm, mul_comm] using hnorm

private lemma unitary2_mul_conj_one_of_conj_mul_one
    {U : Matrix (Fin 2) (Fin 2) ℂ} (h : Uᴴ * U = 1) : U * Uᴴ = 1 := by
  have hdet0 : (Uᴴ * U).det = 1 := by rw [h, Matrix.det_one]
  rw [Matrix.det_mul] at hdet0
  have hdetU : U.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet0
  have hadj : U * U.adjugate = U.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.mul_adjugate U
  have hzero : (U * Uᴴ - 1) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h, mul_one, one_mul, sub_self]
  have hzero2 : (U * Uᴴ - 1) * (U * U.adjugate) = 0 := by
    rw [← Matrix.mul_assoc, hzero, Matrix.zero_mul]
  rw [hadj, Matrix.mul_smul, Matrix.mul_one] at hzero2
  have hsub0 : U * Uᴴ - 1 = 0 := (smul_eq_zero_iff_right hdetU).mp hzero2
  exact sub_eq_zero.mp hsub0

lemma svd_fin2_sorted (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (U V : Matrix (Fin 2) (Fin 2) ℂ) (c₀ c₁ : ℝ),
      IsUnitary2 U ∧ IsUnitary2 V ∧
      0 ≤ c₁ ∧ c₁ ≤ c₀ ∧
      M = U * Matrix.diagonal ![(c₀ : ℂ), (c₁ : ℂ)] * Vᴴ := by
  have hHpsd : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hH := hHpsd.isHermitian
  let V₀ : Matrix (Fin 2) (Fin 2) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hV₀ : IsUnitary2 V₀ := isUnitary2_of_eigenvectorUnitary hH
  let e : Fin 2 → ℝ := hH.eigenvalues
  have he_nn : ∀ k : Fin 2, 0 ≤ e k := hHpsd.eigenvalues_nonneg
  let s : Fin 2 → ℝ := fun k => Real.sqrt (e k)
  have hs_nn : ∀ k : Fin 2, 0 ≤ s k := fun k => Real.sqrt_nonneg (e k)
  have hs_sq : ∀ k : Fin 2, s k ^ 2 = e k := fun k => Real.sq_sqrt (he_nn k)
  let C : Matrix (Fin 2) (Fin 2) ℂ := M * V₀
  have hCC : Cᴴ * C = Matrix.diagonal fun k => ((e k : ℝ) : ℂ) := by
    have hspec := hH.spectral_theorem
    have hdiag : V₀ᴴ * (Mᴴ * M) * V₀ = Matrix.diagonal (RCLike.ofReal ∘ e) := by
      conv_lhs => rw [hspec]
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      change V₀ᴴ * (V₀ * Matrix.diagonal (RCLike.ofReal ∘ e) * V₀ᴴ) * V₀ = _
      simp only [Matrix.mul_assoc]
      rw [hV₀.2, mul_one, ← Matrix.mul_assoc, hV₀.2, one_mul]
    calc
      Cᴴ * C = V₀ᴴ * (Mᴴ * M) * V₀ := by
        simp only [C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ e) := hdiag
      _ = Matrix.diagonal fun k => ((e k : ℝ) : ℂ) := rfl
  have hcol_norm : ∀ k : Fin 2,
      Complex.normSq (C 0 k) + Complex.normSq (C 1 k) = e k := by
    intro k
    have hkk := congr_fun (congr_fun hCC k) k
    have hkk' : ((Complex.normSq (C 0 k) + Complex.normSq (C 1 k) : ℝ) : ℂ) = (e k : ℂ) := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_add] using hkk
    exact_mod_cast congr_arg Complex.re hkk'
  have hcol_ortho : star (C 0 0) * C 0 1 + star (C 1 0) * C 1 1 = 0 := by
    have h01 := congr_fun (congr_fun hCC 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h01
  have hex_unsorted : ∃ U₀ : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnitary2 U₀ ∧ C = U₀ * Matrix.diagonal ![(s 0 : ℂ), (s 1 : ℂ)] := by
    by_cases hs0 : s 0 = 0
    · by_cases hs1 : s 1 = 0
      · have he0 : e 0 = 0 := by rw [← hs_sq 0, hs0]; norm_num
        have he1 : e 1 = 0 := by rw [← hs_sq 1, hs1]; norm_num
        have hC0 : C = 0 := by
          ext i j
          fin_cases j
          · have hn := hcol_norm 0
            rw [he0] at hn
            fin_cases i
            · exact Complex.normSq_eq_zero.mp (by dsimp; linarith [Complex.normSq_nonneg (C 0 0), Complex.normSq_nonneg (C 1 0)])
            · exact Complex.normSq_eq_zero.mp (by dsimp; linarith [Complex.normSq_nonneg (C 0 0), Complex.normSq_nonneg (C 1 0)])
          · have hn := hcol_norm 1
            rw [he1] at hn
            fin_cases i
            · exact Complex.normSq_eq_zero.mp (by dsimp; linarith [Complex.normSq_nonneg (C 0 1), Complex.normSq_nonneg (C 1 1)])
            · exact Complex.normSq_eq_zero.mp (by dsimp; linarith [Complex.normSq_nonneg (C 0 1), Complex.normSq_nonneg (C 1 1)])
        refine ⟨1, isUnitary2_one, ?_⟩
        rw [hC0, hs0, hs1]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      · have hs1_pos : 0 < s 1 := lt_of_le_of_ne (hs_nn 1) (Ne.symm hs1)
        let u1 : Fin 2 → ℂ := fun i => C i 1 / (s 1 : ℂ)
        have hu1 : Complex.normSq (u1 0) + Complex.normSq (u1 1) = 1 := by
          simp only [u1, map_div₀, Complex.normSq_ofReal]
          have hn := hcol_norm 1
          rw [← hs_sq 1] at hn
          field_simp [ne_of_gt hs1_pos]
          linarith
        let u0 : Fin 2 → ℂ := fun i => if i = 0 then -star (u1 1) else star (u1 0)
        let U₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then u0 i else u1 i
        have hU₀ : IsUnitary2 U₀ := by
          have hU' := isUnitary2_from_col u1 hu1
          have hU_eq : U₀ = Matrix.of (fun i j => if j = 0 then u1 i else u0 i) * pauli 0 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [U₀, u0, pauli, Matrix.mul_apply, Fin.sum_univ_two]
          rw [hU_eq]
          exact isUnitary2_mul hU' isUnitary2_pauli0
        have he0 : e 0 = 0 := by rw [← hs_sq 0, hs0]; norm_num
        have hC_col0 : ∀ i : Fin 2, C i 0 = 0 := by
          have hn := hcol_norm 0
          rw [he0] at hn
          intro i; fin_cases i
          · exact Complex.normSq_eq_zero.mp (by dsimp; linarith [Complex.normSq_nonneg (C 0 0), Complex.normSq_nonneg (C 1 0)])
          · exact Complex.normSq_eq_zero.mp (by dsimp; linarith [Complex.normSq_nonneg (C 0 0), Complex.normSq_nonneg (C 1 0)])
        refine ⟨U₀, hU₀, ?_⟩
        ext i j
        have hs1C : (s 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs1_pos)
        fin_cases j
        · simp [U₀, hs0, hC_col0 i]
        · simp [U₀, u1, Matrix.mul_apply, Matrix.diagonal_apply]
          field_simp [hs1C]
    · have hs0_pos : 0 < s 0 := lt_of_le_of_ne (hs_nn 0) (Ne.symm hs0)
      let u0 : Fin 2 → ℂ := fun i => C i 0 / (s 0 : ℂ)
      have hu0 : Complex.normSq (u0 0) + Complex.normSq (u0 1) = 1 := by
        simp only [u0, map_div₀, Complex.normSq_ofReal]
        have hn := hcol_norm 0
        rw [← hs_sq 0] at hn
        field_simp [ne_of_gt hs0_pos]
        linarith
      by_cases hs1 : s 1 = 0
      · let U₀ : Matrix (Fin 2) (Fin 2) ℂ :=
          Matrix.of fun i j => if j = 0 then u0 i else (if i = 0 then -star (u0 1) else star (u0 0))
        have he1 : e 1 = 0 := by rw [← hs_sq 1, hs1]; norm_num
        have hC_col1 : ∀ i : Fin 2, C i 1 = 0 := by
          have hn := hcol_norm 1
          rw [he1] at hn
          intro i; fin_cases i
          · exact Complex.normSq_eq_zero.mp (by dsimp; linarith [Complex.normSq_nonneg (C 0 1), Complex.normSq_nonneg (C 1 1)])
          · exact Complex.normSq_eq_zero.mp (by dsimp; linarith [Complex.normSq_nonneg (C 0 1), Complex.normSq_nonneg (C 1 1)])
        refine ⟨U₀, isUnitary2_from_col u0 hu0, ?_⟩
        ext i j
        have hs0C : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs0_pos)
        fin_cases j
        · simp [U₀, u0, Matrix.mul_apply, Matrix.diagonal_apply]
          field_simp [hs0C]
        · simp [U₀, hs1, hC_col1 i]
      · have hs1_pos : 0 < s 1 := lt_of_le_of_ne (hs_nn 1) (Ne.symm hs1)
        let u1 : Fin 2 → ℂ := fun i => C i 1 / (s 1 : ℂ)
        have hu1 : Complex.normSq (u1 0) + Complex.normSq (u1 1) = 1 := by
          simp only [u1, map_div₀, Complex.normSq_ofReal]
          have hn := hcol_norm 1
          rw [← hs_sq 1] at hn
          field_simp [ne_of_gt hs1_pos]
          linarith
        let U₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then u0 i else u1 i
        have hU_ortho : star (u0 0) * u1 0 + star (u0 1) * u1 1 = 0 := by
          simp only [u0, u1, map_div₀, Complex.star_def, Complex.conj_ofReal]
          calc
            (starRingEnd ℂ) (C 0 0) / (s 0 : ℂ) * (C 0 1 / (s 1 : ℂ)) +
                (starRingEnd ℂ) (C 1 0) / (s 0 : ℂ) * (C 1 1 / (s 1 : ℂ))
              = (star (C 0 0) * C 0 1 + star (C 1 0) * C 1 1) / ((s 0 : ℂ) * (s 1 : ℂ)) := by
                simp only [Complex.star_def]; ring
            _ = 0 := by rw [hcol_ortho, zero_div]
        have hU_left : U₀ᴴ * U₀ = 1 := by
          have hu0_ip : star (u0 0) * u0 0 + star (u0 1) * u0 1 = 1 := by
            have huC : ((Complex.normSq (u0 0) + Complex.normSq (u0 1) : ℝ) : ℂ) = 1 := by exact_mod_cast hu0
            rw [Complex.ofReal_add] at huC
            simpa [Complex.star_def, Complex.mul_conj, mul_comm] using huC
          have hu1_ip : star (u1 0) * u1 0 + star (u1 1) * u1 1 = 1 := by
            have huC : ((Complex.normSq (u1 0) + Complex.normSq (u1 1) : ℝ) : ℂ) = 1 := by exact_mod_cast hu1
            rw [Complex.ofReal_add] at huC
            simpa [Complex.star_def, Complex.mul_conj, mul_comm] using huC
          have hU_ortho' : star (u1 0) * u0 0 + star (u1 1) * u0 1 = 0 := by
            have hconj := congr_arg star hU_ortho
            simpa [star_add, star_mul', mul_comm] using hconj
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [U₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
          · simpa [Complex.star_def] using hu0_ip
          · simpa [Complex.star_def] using hU_ortho
          · simpa [Complex.star_def] using hU_ortho'
          · simpa [Complex.star_def] using hu1_ip
        have hU₀ : IsUnitary2 U₀ := ⟨unitary2_mul_conj_one_of_conj_mul_one hU_left, hU_left⟩
        refine ⟨U₀, hU₀, ?_⟩
        ext i j
        have hs0C : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs0_pos)
        have hs1C : (s 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs1_pos)
        fin_cases j
        · simp [U₀, u0, Matrix.mul_apply, Matrix.diagonal_apply]
          field_simp [hs0C]
        · simp [U₀, u1, Matrix.mul_apply, Matrix.diagonal_apply]
          field_simp [hs1C]
  obtain ⟨U₀, hU₀, hCeq⟩ := hex_unsorted
  have hMeq : M = U₀ * Matrix.diagonal ![(s 0 : ℂ), (s 1 : ℂ)] * V₀ᴴ := by
    calc
      M = M * (V₀ * V₀ᴴ) := by rw [hV₀.1, mul_one]
      _ = C * V₀ᴴ := by simp [C, Matrix.mul_assoc]
      _ = U₀ * Matrix.diagonal ![(s 0 : ℂ), (s 1 : ℂ)] * V₀ᴴ := by rw [hCeq]
  by_cases hord : s 1 ≤ s 0
  · exact ⟨U₀, V₀, s 0, s 1, hU₀, hV₀, hs_nn 1, hord, hMeq⟩
  · have hord' : s 0 ≤ s 1 := le_of_not_ge hord
    refine ⟨U₀ * pauli 0, V₀ * pauli 0, s 1, s 0,
      isUnitary2_mul hU₀ isUnitary2_pauli0, isUnitary2_mul hV₀ isUnitary2_pauli0,
      hs_nn 0, hord', ?_⟩
    have hswap : pauli 0 * Matrix.diagonal ![(s 1 : ℂ), (s 0 : ℂ)] * (pauli 0)ᴴ =
        Matrix.diagonal ![(s 0 : ℂ), (s 1 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [pauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one] <;> norm_num
    calc
      M = U₀ * Matrix.diagonal ![(s 0 : ℂ), (s 1 : ℂ)] * V₀ᴴ := hMeq
      _ = U₀ * (pauli 0 * Matrix.diagonal ![(s 1 : ℂ), (s 0 : ℂ)] * (pauli 0)ᴴ) * V₀ᴴ := by
        rw [hswap]
      _ = (U₀ * pauli 0) * Matrix.diagonal ![(s 1 : ℂ), (s 0 : ℂ)] * (V₀ * pauli 0)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ### Channel unitary covariance and Schmidt gauge reduction -/

def inConjMap (Ψ : QubitMap) (U : Matrix (Fin 2) (Fin 2) ℂ) : QubitMap where
  toFun X := Ψ (U * X * Uᴴ)
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

def outConjMap (Ψ : QubitMap) (U : Matrix (Fin 2) (Fin 2) ℂ) : QubitMap where
  toFun X := U * Ψ X * Uᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

lemma isQubitCPTP_inConjMap {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsUnitary2 U) :
    IsQubitCPTP (inConjMap Ψ U) := by
  obtain ⟨m, K, hK, hTP⟩ := (isQubitCPTP_iff_hasQubitKrausCPTP Ψ).mp hΨ
  refine (isQubitCPTP_iff_hasQubitKrausCPTP _).mpr ⟨m, fun k => K k * U, ?_, ?_⟩
  · intro X
    simp only [inConjMap, LinearMap.coe_mk, AddHom.coe_mk, hK, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hsum : (∑ k : Fin m, Uᴴ * ((K k)ᴴ * (K k * U))) =
        Uᴴ * (∑ k : Fin m, (K k)ᴴ * K k) * U := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by simp only [Matrix.mul_assoc]
    rw [hsum, hTP, mul_one, hU.2]

lemma isQubitCPTP_outConjMap {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsUnitary2 U) :
    IsQubitCPTP (outConjMap Ψ U) := by
  obtain ⟨m, K, hK, hTP⟩ := (isQubitCPTP_iff_hasQubitKrausCPTP Ψ).mp hΨ
  refine (isQubitCPTP_iff_hasQubitKrausCPTP _).mpr ⟨m, fun k => U * K k, ?_, ?_⟩
  · intro X
    simp only [outConjMap, LinearMap.coe_mk, AddHom.coe_mk, hK, Matrix.conjTranspose_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  · simp only [Matrix.conjTranspose_mul]
    have hterm : ∀ k : Fin m, (K k)ᴴ * Uᴴ * (U * K k) = (K k)ᴴ * K k := by
      intro k
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU.2, one_mul]
    simp_rw [hterm, hTP]

lemma nu3Cubed_inConjMap {Ψ : QubitMap} {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsUnitary2 U) :
    nu3Cubed (inConjMap Ψ U) = nu3Cubed Ψ := by
  have hin : ∀ X, inConjMap Ψ U X = Ψ (U * X * Uᴴ) := fun _ => rfl
  have hset : outputCubicTraceSet (inConjMap Ψ U) = outputCubicTraceSet Ψ := by
    ext x
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      refine ⟨U * ρ * Uᴴ, isDensityMatrix_conj hU hρ, ?_⟩
      rw [hin]
    · rintro ⟨ρ, hρ, rfl⟩
      refine ⟨Uᴴ * ρ * U,
        by simpa only [Matrix.conjTranspose_conjTranspose] using
          isDensityMatrix_conj (isUnitary2_conjTranspose hU) hρ,
        ?_⟩
      have hconj : U * (Uᴴ * ρ * U) * Uᴴ = ρ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hU.1, one_mul, mul_one]
      rw [hin, hconj]
  simp only [nu3Cubed, hset]

lemma nu3Cubed_outConjMap {Ψ : QubitMap} {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsUnitary2 U) :
    nu3Cubed (outConjMap Ψ U) = nu3Cubed Ψ := by
  have hout : ∀ X, outConjMap Ψ U X = U * Ψ X * Uᴴ := fun _ => rfl
  have hset : outputCubicTraceSet (outConjMap Ψ U) = outputCubicTraceSet Ψ := by
    ext x
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      refine ⟨ρ, hρ, ?_⟩
      rw [hout, isUnitary2_trace_cube hU]
    · rintro ⟨ρ, hρ, rfl⟩
      refine ⟨ρ, hρ, ?_⟩
      rw [hout, isUnitary2_trace_cube hU]
  simp only [nu3Cubed, hset]

lemma tensorChannel_inConjMap (Φ Ω : QubitMap) (UA UB : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    tensorChannel Φ Ω (kronQubit UA UB * X * (kronQubit UA UB)ᴴ) =
      tensorChannel (inConjMap Φ UA) (inConjMap Ω UB) X := by
  have hin : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      tensorChannel Φ Ω (kronQubit UA UB * kronQubit A B * (kronQubit UA UB)ᴴ) =
        tensorChannel (inConjMap Φ UA) (inConjMap Ω UB) (kronQubit A B) := by
    intro A B
    rw [kronQubit_conjTranspose, kronQubit_mul, kronQubit_mul, tensorChannel_kronQubit,
        tensorChannel_kronQubit]
    simp only [inConjMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hX := matrix4_eq_sum_kronQubit_basis X
  calc
    tensorChannel Φ Ω (kronQubit UA UB * X * (kronQubit UA UB)ᴴ)
        = tensorChannel Φ Ω (kronQubit UA UB *
            (∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
              X (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
                kronQubit (qubitBasisElem iA jA) (qubitBasisElem iB jB)) *
            (kronQubit UA UB)ᴴ) := by nth_rw 1 [hX]
    _ = ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
          X (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
            tensorChannel Φ Ω (kronQubit UA UB *
              kronQubit (qubitBasisElem iA jA) (qubitBasisElem iB jB) *
              (kronQubit UA UB)ᴴ) := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
            map_sum, map_smul]
    _ = ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
          X (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
            tensorChannel (inConjMap Φ UA) (inConjMap Ω UB)
              (kronQubit (qubitBasisElem iA jA) (qubitBasisElem iB jB)) := by
          refine Finset.sum_congr rfl fun iA _ => Finset.sum_congr rfl fun jA _ =>
            Finset.sum_congr rfl fun iB _ => Finset.sum_congr rfl fun jB _ => ?_
          rw [hin]
    _ = tensorChannel (inConjMap Φ UA) (inConjMap Ω UB) X := by
          simp only [← map_smul, ← map_sum, ← hX]

lemma tensorChannel_outConjMap (Φ Ω : QubitMap) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    tensorChannel (outConjMap Φ U) Ω X =
      kronQubit U 1 * tensorChannel Φ Ω X * (kronQubit U 1)ᴴ := by
  have hout : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      tensorChannel (outConjMap Φ U) Ω (kronQubit A B) =
        kronQubit U 1 * tensorChannel Φ Ω (kronQubit A B) * (kronQubit U 1)ᴴ := by
    intro A B
    rw [tensorChannel_kronQubit, tensorChannel_kronQubit, kronQubit_conjTranspose,
        kronQubit_mul, kronQubit_mul, Matrix.conjTranspose_one, one_mul, mul_one]
    rfl
  have hX := matrix4_eq_sum_kronQubit_basis X
  calc
    tensorChannel (outConjMap Φ U) Ω X
        = tensorChannel (outConjMap Φ U) Ω
            (∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
              X (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
                kronQubit (qubitBasisElem iA jA) (qubitBasisElem iB jB)) := by nth_rw 1 [hX]
    _ = ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
          X (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
            tensorChannel (outConjMap Φ U) Ω
              (kronQubit (qubitBasisElem iA jA) (qubitBasisElem iB jB)) := by
          simp only [map_sum, map_smul]
    _ = ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
          X (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
            (kronQubit U 1 * tensorChannel Φ Ω
              (kronQubit (qubitBasisElem iA jA) (qubitBasisElem iB jB)) *
              (kronQubit U 1)ᴴ) := by
          refine Finset.sum_congr rfl fun iA _ => Finset.sum_congr rfl fun jA _ =>
            Finset.sum_congr rfl fun iB _ => Finset.sum_congr rfl fun jB _ => ?_
          rw [hout]
    _ = kronQubit U 1 * tensorChannel Φ Ω X * (kronQubit U 1)ᴴ := by
          symm
          calc
            kronQubit U 1 * tensorChannel Φ Ω X * (kronQubit U 1)ᴴ
                = kronQubit U 1 * tensorChannel Φ Ω
                    (∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
                      X (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
                        kronQubit (qubitBasisElem iA jA) (qubitBasisElem iB jB)) *
                    (kronQubit U 1)ᴴ := by nth_rw 1 [hX]
            _ = ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
                  X (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
                    (kronQubit U 1 * tensorChannel Φ Ω
                      (kronQubit (qubitBasisElem iA jA) (qubitBasisElem iB jB)) *
                      (kronQubit U 1)ᴴ) := by
                  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul,
                    Matrix.mul_smul, Matrix.smul_mul]

noncomputable def canonPure (q : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  pureState ![((Real.sqrt (1 - q) : ℝ) : ℂ), 0, 0, ((Real.sqrt q : ℝ) : ℂ)]

lemma pureState_schmidt {ψ : Fin 4 → ℂ} (hψ : ∑ r : Fin 4, Complex.normSq (ψ r) = 1) :
    ∃ (UA UB : Matrix (Fin 2) (Fin 2) ℂ) (q : ℝ),
      IsUnitary2 UA ∧ IsUnitary2 UB ∧ 0 ≤ q ∧ q ≤ 1 / 2 ∧
      pureState ψ = kronQubit UA UB * canonPure q * (kronQubit UA UB)ᴴ := by
  let Ψmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => ψ (qubitPairIdx i j)
  obtain ⟨UA, V, c₀, c₁, hUA, hV, hc₁_nn, hc_le, hsvd⟩ := svd_fin2_sorted Ψmat
  let UB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => star (V i j)
  have hUB : IsUnitary2 UB := by
    have hV1 : V * Vᴴ = 1 := hV.1
    have hV2 : Vᴴ * V = 1 := hV.2
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j
    · simpa [UB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using
        congr_fun (congr_fun hV1 0) 0
    · simpa [UB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using
        congr_fun (congr_fun hV1 1) 0
    · simpa [UB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using
        congr_fun (congr_fun hV1 0) 1
    · simpa [UB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using
        congr_fun (congr_fun hV1 1) 1
    · simpa [UB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using
        congr_fun (congr_fun hV2 0) 0
    · simpa [UB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using
        congr_fun (congr_fun hV2 1) 0
    · simpa [UB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using
        congr_fun (congr_fun hV2 0) 1
    · simpa [UB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using
        congr_fun (congr_fun hV2 1) 1
  have hc_sum : c₀ ^ 2 + c₁ ^ 2 = 1 := by
    have htr1 : Matrix.trace (Ψmatᴴ * Ψmat) = 1 := by
      have hsum' : (∑ i : Fin 2, ∑ j : Fin 2, ((Complex.normSq (ψ (qubitPairIdx i j)) : ℝ) : ℂ)) = 1 := by
        have := congr_arg (Complex.ofReal) hψ
        rw [sum_fin4_eq_pair] at this
        simpa [Complex.ofReal_sum] using this
      calc
        Matrix.trace (Ψmatᴴ * Ψmat)
            = ∑ i : Fin 2, ∑ j : Fin 2, ((Complex.normSq (ψ (qubitPairIdx i j)) : ℝ) : ℂ) := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Ψmat, Matrix.of_apply, Complex.star_def, Complex.conj_mul',
                Complex.normSq_eq_norm_sq, Fin.sum_univ_two]
              push_cast; ring
        _ = 1 := hsum'
    have htr2 : Matrix.trace (Ψmatᴴ * Ψmat) = ((c₀ ^ 2 + c₁ ^ 2 : ℝ) : ℂ) := by
      have hD : (Matrix.diagonal ![(c₀ : ℂ), (c₁ : ℂ)])ᴴ =
          Matrix.diagonal ![(c₀ : ℂ), (c₁ : ℂ)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      calc
        Matrix.trace (Ψmatᴴ * Ψmat)
            = Matrix.trace ((V * Matrix.diagonal ![(c₀ : ℂ), (c₁ : ℂ)] * UAᴴ) *
                (UA * Matrix.diagonal ![(c₀ : ℂ), (c₁ : ℂ)] * Vᴴ)) := by
              rw [hsvd]
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD,
                Matrix.mul_assoc]
        _ = Matrix.trace (V * (Matrix.diagonal ![(c₀ : ℂ), (c₁ : ℂ)] *
                Matrix.diagonal ![(c₀ : ℂ), (c₁ : ℂ)]) * Vᴴ) := by
              congr 1
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc UAᴴ UA, hUA.2, one_mul]
        _ = Matrix.trace (Matrix.diagonal ![(c₀ : ℂ), (c₁ : ℂ)] *
                Matrix.diagonal ![(c₀ : ℂ), (c₁ : ℂ)]) := by
              rw [Matrix.trace_mul_cycle, hV.2, one_mul]
        _ = ((c₀ ^ 2 + c₁ ^ 2 : ℝ) : ℂ) := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
                Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
              push_cast; ring
    have hre := congr_arg Complex.re (htr1.symm.trans htr2)
    rw [Complex.one_re, Complex.ofReal_re] at hre
    exact hre.symm
  let q : ℝ := c₁ ^ 2
  have hq_nn : 0 ≤ q := sq_nonneg c₁
  have hq_le : q ≤ 1 / 2 := by
    have hsq : c₁ ^ 2 ≤ c₀ ^ 2 := by nlinarith
    linarith
  have hc₀_nn : 0 ≤ c₀ := hc₁_nn.trans hc_le
  have hc₀_eq : Real.sqrt (1 - q) = c₀ := by
    rw [show (1 - q : ℝ) = c₀ ^ 2 by linarith]
    exact Real.sqrt_sq hc₀_nn
  have hc₁_eq : Real.sqrt q = c₁ := Real.sqrt_sq hc₁_nn
  refine ⟨UA, UB, q, hUA, hUB, hq_nn, hq_le, ?_⟩
  let φ : Fin 4 → ℂ := ![((Real.sqrt (1 - q) : ℝ) : ℂ), 0, 0, ((Real.sqrt q : ℝ) : ℂ)]
  have hvec : ∀ r : Fin 4, (kronQubit UA UB *ᵥ φ) r = ψ r := by
    intro r
    have hpair : ψ r = Ψmat (qubitSplitA r) (qubitSplitB r) := by
      conv_lhs => rw [← qubitPairIdx_split r]
      rfl
    rw [hpair, hsvd]
    fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, sum_fin4_eq_pair, kronQubit, qubitPairIdx,
        qubitSplitA, qubitSplitB, φ, hc₀_eq, hc₁_eq, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.conjTranspose_apply, UB, Fin.sum_univ_two] <;>
      ring
  ext r c
  have hL : pureState ψ r c = (kronQubit UA UB *ᵥ φ) r * star ((kronQubit UA UB *ᵥ φ) c) := by
    simp [pureState, hvec r, hvec c]
  have hR : (kronQubit UA UB * canonPure q * (kronQubit UA UB)ᴴ) r c =
      (kronQubit UA UB *ᵥ φ) r * star ((kronQubit UA UB *ᵥ φ) c) := by
    simp only [canonPure, pureState, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.mulVec, dotProduct, φ, star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      simp only [star_mul']
      ring
  rw [hL, hR]

lemma canonPure_pauli_expansion {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    let x := 1 - 2 * q
    let η := Real.sqrt (1 - x ^ 2)
    canonPure q =
      kronQubit (blochMat ![0, 0, x]) (blochMat ![0, 0, x]) +
      ((1 / 4 : ℝ) : ℂ) • ((η : ℂ) • kronQubit (pauli 0) (pauli 0) -
        (η : ℂ) • kronQubit (pauli 1) (pauli 1) +
        ((1 - x ^ 2 : ℝ) : ℂ) • kronQubit (pauli 2) (pauli 2)) := by
  intro x η
  have hη : Real.sqrt (1 - q) * Real.sqrt q = η / 2 := by
    have hprod : Real.sqrt (1 - q) * Real.sqrt q = Real.sqrt ((1 - q) * q) :=
      (Real.sqrt_mul (by linarith) q).symm
    have h1q : (1 - q) * q = (1 - x ^ 2) / 4 := by dsimp [x]; ring
    rw [hprod, h1q, Real.sqrt_div (by nlinarith [show 0 ≤ 1 - x ^ 2 by dsimp [x]; nlinarith]),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη' : Real.sqrt q * Real.sqrt (1 - q) = η / 2 := by rw [mul_comm, hη]
  have hsq1 : Real.sqrt (1 - q) * Real.sqrt (1 - q) = 1 - q := Real.mul_self_sqrt (by linarith)
  have hsq2 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [canonPure, pureState, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, kronQubit, blochMat, pauli, Matrix.one_apply,
      Fin.sum_univ_three, qubitSplitA, qubitSplitB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.star_def]
  all_goals first
    | (norm_num [x]; done)
    | (norm_num [x]
       try simp only [← Complex.ofReal_mul, hsq1, hsq2, hη, hη']
       push_cast
       ring)

/-! ## Module 3: 2x2 block cubic trace identity and zero-division polynomial SOS bound -/

def block2x2 (σ : Matrix (Fin 4) (Fin 4) ℂ) (α β : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  σ.submatrix (qubitPairIdx α) (qubitPairIdx β)

lemma block2x2_conjTranspose {σ : Matrix (Fin 4) (Fin 4) ℂ} (hσ : σ.IsHermitian)
    (α β : Fin 2) : block2x2 σ β α = (block2x2 σ α β)ᴴ := by
  ext i j
  simp only [block2x2, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  have hij := congr_fun (congr_fun hσ.eq (qubitPairIdx β i)) (qubitPairIdx α j)
  simpa [Matrix.conjTranspose_apply] using hij.symm

lemma trace_cube_block2x2 {σ : Matrix (Fin 4) (Fin 4) ℂ} (hσ : σ.IsHermitian) :
    Matrix.trace (σ ^ 3) =
      Matrix.trace ((block2x2 σ 0 0) ^ 3) + Matrix.trace ((block2x2 σ 1 1) ^ 3) +
      3 * Matrix.trace (block2x2 σ 0 0 * block2x2 σ 0 1 * (block2x2 σ 0 1)ᴴ) +
      3 * Matrix.trace (block2x2 σ 1 1 * (block2x2 σ 0 1)ᴴ * block2x2 σ 0 1) := by
  rw [← block2x2_conjTranspose hσ 0 1]
  simp only [pow_succ, pow_zero, one_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    block2x2, Matrix.submatrix_apply, Fin.sum_univ_four, Fin.sum_univ_two, qubitPairIdx]
  norm_num
  ring

private lemma block_offdiag_cubic_diag_bound
    (At : Matrix (Fin 2) (Fin 2) ℂ) (hAt_psd : At.PosSemidef)
    (l0 l1 : ℝ) (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) :
    0 ≤ (Matrix.trace (At * Matrix.diagonal ![(l0 : ℂ), (l1 : ℂ)])).re ∧
    ((Matrix.trace (At * Matrix.diagonal ![(l0 : ℂ), (l1 : ℂ)])).re) ^ 3 ≤
      (Matrix.trace (At ^ 3)).re * (l0 + l1) ^ 3 := by
  let a0 : ℝ := (At 0 0).re
  let a1 : ℝ := (At 1 1).re
  have ha0 : 0 ≤ a0 := (Complex.nonneg_iff.mp (hAt_psd.diag_nonneg (i := 0))).1
  have ha1 : 0 ≤ a1 := (Complex.nonneg_iff.mp (hAt_psd.diag_nonneg (i := 1))).1
  have hAt00_im : (At 0 0).im = 0 := (Complex.nonneg_iff.mp (hAt_psd.diag_nonneg (i := 0))).2.symm
  have hAt11_im : (At 1 1).im = 0 := (Complex.nonneg_iff.mp (hAt_psd.diag_nonneg (i := 1))).2.symm
  have hAt00 : At 0 0 = (a0 : ℂ) := Complex.ext rfl hAt00_im
  have hAt11 : At 1 1 = (a1 : ℂ) := Complex.ext rfl hAt11_im
  have hAt10 : At 1 0 = star (At 0 1) := by
    have h10 := congr_fun (congr_fun hAt_psd.isHermitian.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h10.symm
  have hAt3_ge : a0 ^ 3 + a1 ^ 3 ≤ (Matrix.trace (At ^ 3)).re := by
    have htr_eq : Matrix.trace (At ^ 3) =
        ((a0 ^ 3 + a1 ^ 3 + 3 * (a0 + a1) * Complex.normSq (At 0 1) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [pow_succ, pow_zero, one_mul, Matrix.trace_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two, hAt00, hAt11, hAt10, Complex.normSq_apply]
        ring
      · simp [pow_succ, pow_zero, one_mul, Matrix.trace_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two, hAt00, hAt11, hAt10]
        ring
    have hre := congr_arg Complex.re htr_eq
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    nlinarith [Complex.normSq_nonneg (At 0 1)]
  have htr_prod : (Matrix.trace (At * Matrix.diagonal ![(l0 : ℂ), (l1 : ℂ)])).re =
      a0 * l0 + a1 * l1 := by
    have h3 : Matrix.trace (At * Matrix.diagonal ![(l0 : ℂ), (l1 : ℂ)]) =
        ((a0 * l0 + a1 * l1 : ℝ) : ℂ) := by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        hAt00, hAt11]
      push_cast
      ring
    rw [h3, Complex.ofReal_re]
  have hsos : (a0 * l0 + a1 * l1) ^ 3 ≤ (a0 ^ 3 + a1 ^ 3) * (l0 + l1) ^ 3 := by
    have hid : (a0 ^ 3 + a1 ^ 3) * (l0 + l1) ^ 3 - (a0 * l0 + a1 * l1) ^ 3 =
        a0 ^ 3 * l1 ^ 3 + a1 ^ 3 * l0 ^ 3 +
        3 * l0 ^ 2 * l1 * ((a0 - a1) ^ 2 * (a0 + a1) + a0 * a1 ^ 2) +
        3 * l0 * l1 ^ 2 * ((a0 - a1) ^ 2 * (a0 + a1) + a0 ^ 2 * a1) := by ring
    have hgap : 0 ≤ (a0 ^ 3 + a1 ^ 3) * (l0 + l1) ^ 3 - (a0 * l0 + a1 * l1) ^ 3 := by
      rw [hid]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · exact mul_nonneg (pow_nonneg ha0 3) (pow_nonneg hl1 3)
      · exact mul_nonneg (pow_nonneg ha1 3) (pow_nonneg hl0 3)
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg l0)) hl1)
          (add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg ha0 ha1)) (mul_nonneg ha0 (sq_nonneg a1)))
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl0) (sq_nonneg l1))
          (add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg ha0 ha1)) (mul_nonneg (sq_nonneg a0) ha1))
    linarith
  have hl_sum_nn : 0 ≤ (l0 + l1) ^ 3 := pow_nonneg (add_nonneg hl0 hl1) 3
  rw [htr_prod]
  refine ⟨add_nonneg (mul_nonneg ha0 hl0) (mul_nonneg ha1 hl1), ?_⟩
  exact hsos.trans (mul_le_mul_of_nonneg_right hAt3_ge hl_sum_nn)

lemma block_offdiag_cubic_bound {M A : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef) :
    0 ≤ (Matrix.trace (M * A * Aᴴ)).re ∧
    ((Matrix.trace (M * A * Aᴴ)).re) ^ 3 ≤
      (Matrix.trace (M ^ 3)).re * ((Matrix.trace (Aᴴ * A)).re) ^ 3 := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := A * Aᴴ
  have hPpsd : P.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
  have hP := hPpsd.isHermitian
  let l0 : ℝ := hP.eigenvalues 0
  let l1 : ℝ := hP.eigenvalues 1
  have hl0 : 0 ≤ l0 := hPpsd.eigenvalues_nonneg 0
  have hl1 : 0 ≤ l1 := hPpsd.eigenvalues_nonneg 1
  have hU_ex : ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnitary2 U ∧ P = U * Matrix.diagonal ![(l0 : ℂ), (l1 : ℂ)] * Uᴴ := by
    refine ⟨(hP.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ),
      isUnitary2_of_eigenvectorUnitary hP, ?_⟩
    have hdiag : (Complex.ofReal ∘ hP.eigenvalues : Fin 2 → ℂ) = ![(l0 : ℂ), (l1 : ℂ)] := by
      ext k; fin_cases k <;> rfl
    rw [← hdiag]
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hP.spectral_theorem
  obtain ⟨U, hU, hP_spec⟩ := hU_ex
  let At : Matrix (Fin 2) (Fin 2) ℂ := Uᴴ * M * U
  have hAt_psd : At.PosSemidef := hM.conjTranspose_mul_mul_same U
  have hM3_eq : Matrix.trace (M ^ 3) = Matrix.trace (At ^ 3) := by
    have hMAt : M = U * At * Uᴴ := by
      simp only [At, Matrix.mul_assoc]
      rw [hU.1, mul_one, ← Matrix.mul_assoc U Uᴴ, hU.1, one_mul]
    conv_lhs => rw [hMAt, isUnitary2_trace_cube hU]
  have htr_prod : Matrix.trace (M * A * Aᴴ) =
      Matrix.trace (At * Matrix.diagonal ![(l0 : ℂ), (l1 : ℂ)]) := by
    rw [Matrix.mul_assoc M A Aᴴ]
    change Matrix.trace (M * P) = _
    rw [hP_spec, ← Matrix.mul_assoc M (U * Matrix.diagonal ![(l0 : ℂ), (l1 : ℂ)]) Uᴴ,
      Matrix.trace_mul_comm _ Uᴴ, ← Matrix.mul_assoc Uᴴ M (U * _),
      ← Matrix.mul_assoc (Uᴴ * M) U _]
  have htr_AA : (Matrix.trace (Aᴴ * A)).re = l0 + l1 := by
    have hcyc : Matrix.trace (Aᴴ * A) = Matrix.trace P := Matrix.trace_mul_comm Aᴴ A
    have hP_tr : Matrix.trace P = ((l0 + l1 : ℝ) : ℂ) := by
      rw [hP_spec, Matrix.trace_mul_cycle, hU.2, one_mul]
      simp only [Matrix.trace_fin_two, Matrix.diagonal_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    rw [hcyc, hP_tr, Complex.ofReal_re]
  rw [htr_prod, hM3_eq, htr_AA]
  exact block_offdiag_cubic_diag_bound At hAt_psd l0 l1 hl0 hl1

lemma real_le_of_pow_three_le {x y : ℝ} (h : x ^ 3 ≤ y ^ 3) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  have hq : 0 < (x + y / 2) ^ 2 + 3 * y ^ 2 / 4 := by
    by_cases hy : y = 0
    · subst hy; positivity
    · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      linarith [sq_nonneg (x + y / 2)]
  have hpos : 0 < (x - y) * ((x + y / 2) ^ 2 + 3 * y ^ 2 / 4) :=
    mul_pos (sub_pos.mpr hlt) hq
  linarith [show (x - y) * ((x + y / 2) ^ 2 + 3 * y ^ 2 / 4) = x ^ 3 - y ^ 3 by ring]

/-! ## Module 4: Aligned eigenbasis block bounds and shift cancellation in M_01 -/

lemma isQubitCPTP_id : IsQubitCPTP (LinearMap.id : QubitMap) := by
  refine (isQubitCPTP_iff_hasQubitKrausCPTP _).mpr ⟨1, fun _ => 1, ?_, ?_⟩
  · intro X; simp
  · simp

lemma block2x2_add (M N : Matrix (Fin 4) (Fin 4) ℂ) (α β : Fin 2) :
    block2x2 (M + N) α β = block2x2 M α β + block2x2 N α β := by
  ext i j; simp [block2x2]

lemma block2x2_sub (M N : Matrix (Fin 4) (Fin 4) ℂ) (α β : Fin 2) :
    block2x2 (M - N) α β = block2x2 M α β - block2x2 N α β := by
  ext i j; simp [block2x2]

lemma block2x2_smul (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) (α β : Fin 2) :
    block2x2 (c • M) α β = c • block2x2 M α β := by
  ext i j; simp [block2x2]

lemma block2x2_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 4) (Fin 4) ℂ) (α β : Fin 2) :
    block2x2 (∑ i ∈ s, f i) α β = ∑ i ∈ s, block2x2 (f i) α β := by
  ext i j; simp [block2x2]

lemma block2x2_kronQubit (A B : Matrix (Fin 2) (Fin 2) ℂ) (α β : Fin 2) :
    block2x2 (kronQubit A B) α β = A α β • B := by
  ext i j
  simp [block2x2, kronQubit]

lemma block2x2_tensorChannel_right (Φ Ω : QubitMap) (X : Matrix (Fin 4) (Fin 4) ℂ) (α β : Fin 2) :
    block2x2 (tensorChannel Φ Ω X) α β = Ω (block2x2 (tensorChannel Φ LinearMap.id X) α β) := by
  have hX := matrix4_eq_sum_kronQubit_basis X
  have hbasis : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      block2x2 (tensorChannel Φ Ω (kronQubit A B)) α β =
        Ω (block2x2 (tensorChannel Φ LinearMap.id (kronQubit A B)) α β) := by
    intro A B
    rw [tensorChannel_kronQubit, tensorChannel_kronQubit, block2x2_kronQubit, block2x2_kronQubit]
    simp
  calc
    block2x2 (tensorChannel Φ Ω X) α β
        = block2x2 (tensorChannel Φ Ω
            (∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
              X (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
                kronQubit (qubitBasisElem iA jA) (qubitBasisElem iB jB))) α β := by
          nth_rw 1 [hX]
    _ = ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
          X (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
            block2x2 (tensorChannel Φ Ω (kronQubit (qubitBasisElem iA jA) (qubitBasisElem iB jB))) α β := by
          simp only [map_sum, map_smul, block2x2_sum, block2x2_smul]
    _ = ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
          X (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
            Ω (block2x2 (tensorChannel Φ LinearMap.id
              (kronQubit (qubitBasisElem iA jA) (qubitBasisElem iB jB))) α β) := by
          refine Finset.sum_congr rfl fun iA _ => Finset.sum_congr rfl fun jA _ =>
            Finset.sum_congr rfl fun iB _ => Finset.sum_congr rfl fun jB _ => ?_
          rw [hbasis]
    _ = Ω (block2x2 (tensorChannel Φ LinearMap.id X) α β) := by
          nth_rw 2 [hX]
          simp only [map_sum, map_smul, block2x2_sum, block2x2_smul]

lemma traceless_pauli_frobenius (w : Fin 3 → ℂ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • ∑ a : Fin 3, w a • pauli a
    (Matrix.trace (Mᴴ * M)).re = (1 / 2 : ℝ) * ∑ a : Fin 3, Complex.normSq (w a) := by
  intro M
  simp [M, pauli, Fin.sum_univ_three, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Complex.normSq_apply]
  ring

noncomputable def alignedY01 (Φ' : QubitMap) (q : ℝ) : Fin 3 → ℂ :=
  let x := 1 - 2 * q
  let η := Real.sqrt (1 - x ^ 2)
  ![((η / 2 : ℝ) : ℂ) * (Φ' (pauli 0)) 0 1,
    ((-η / 2 : ℝ) : ℂ) * (Φ' (pauli 1)) 0 1,
    (((1 - x ^ 2) / 2 : ℝ) : ℂ) * (Φ' (pauli 2)) 0 1]

lemma blochAffine_of_diag {Φ' : QubitMap} (hΦ' : IsQubitCPTP Φ') (x : ℝ)
    (μ : Fin 2 → ℝ) (_hμsum : μ 0 + μ 1 = 1)
    (hdiag : Φ' (blochMat ![0, 0, x]) = Matrix.diagonal ![(μ 0 : ℂ), (μ 1 : ℂ)]) :
    blochAffine Φ' ![0, 0, x] = ![0, 0, μ 0 - μ 1] := by
  have heq : blochMat (blochAffine Φ' ![0, 0, x]) = Matrix.diagonal ![(μ 0 : ℂ), (μ 1 : ℂ)] := by
    rw [← cptp_apply_blochMat hΦ', hdiag]
  have h01 := congr_fun (congr_fun heq 0) 1
  have h00 := congr_fun (congr_fun heq 0) 0
  have h01_re := congr_arg Complex.re h01
  have h01_im := congr_arg Complex.im h01
  have h00_re := congr_arg Complex.re h00
  simp [blochMat, pauli, Fin.sum_univ_three] at h01_re h01_im h00_re
  have hw0 : blochAffine Φ' ![0, 0, x] 0 = 0 := by linarith
  have hw1 : blochAffine Φ' ![0, 0, x] 1 = 0 := by linarith
  have hw2 : blochAffine Φ' ![0, 0, x] 2 = μ 0 - μ 1 := by linarith
  ext k
  fin_cases k
  · exact hw0
  · exact hw1
  · exact hw2

private lemma diag_block_cubic_bound {Ω' : QubitMap} (hΩ' : IsQubitCPTP Ω')
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT_psd : T.PosSemidef)
    {μ : ℝ} (hμ_nn : 0 ≤ μ) (hT_tr : Matrix.trace T = (μ : ℂ)) :
    (Matrix.trace ((Ω' T) ^ 3)).re ≤ μ ^ 3 * nu3Cubed Ω' := by
  by_cases hμ0 : μ = 0
  · have htr0 : Matrix.trace T = 0 := by rw [hT_tr, hμ0]; simp
    have hT0 : T = 0 := hT_psd.trace_eq_zero_iff.mp htr0
    rw [hT0, map_zero, hμ0]
    simp
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
    let ρ_sub : Matrix (Fin 2) (Fin 2) ℂ := ((μ⁻¹ : ℝ) : ℂ) • T
    have hρ_psd : ρ_sub.PosSemidef := posSemidef_real_smul hT_psd (inv_nonneg.mpr hμ_nn)
    have hρ_tr : Matrix.trace ρ_sub = 1 := by
      simp only [ρ_sub, Matrix.trace_smul, smul_eq_mul, hT_tr]
      have hC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hμ_pos)
      push_cast
      exact inv_mul_cancel₀ hC
    have hρ_dm : IsDensityMatrix ρ_sub := ⟨hρ_psd.isHermitian, hρ_psd, hρ_tr⟩
    have hsub_le : (Matrix.trace ((Ω' ρ_sub) ^ 3)).re ≤ nu3Cubed Ω' :=
      le_csSup (outputCubicTraceSet_bddAbove hΩ') ⟨ρ_sub, hρ_dm, rfl⟩
    have hscale : Ω' T = (μ : ℂ) • Ω' ρ_sub := by
      rw [← map_smul]
      congr 1
      simp only [ρ_sub, smul_smul]
      have hC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hμ_pos)
      push_cast
      rw [mul_inv_cancel₀ hC, one_smul]
    have hcube : (Matrix.trace ((Ω' T) ^ 3)).re =
        μ ^ 3 * (Matrix.trace ((Ω' ρ_sub) ^ 3)).re := by
      rw [hscale]
      have hp : ((μ : ℂ) • Ω' ρ_sub) ^ 3 = ((μ ^ 3 : ℝ) : ℂ) • (Ω' ρ_sub) ^ 3 := by
        simp only [pow_succ, pow_zero, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1; push_cast; ring
      rw [hp, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [hcube]
    exact mul_le_mul_of_nonneg_left hsub_le (pow_nonneg hμ_nn 3)

private lemma aligned_offdiag_step {M00 M01 : Matrix (Fin 2) (Fin 2) ℂ}
    (hM00 : M00.PosSemidef) {μ0 ySq nuΩ : ℝ} (hμ0 : 0 ≤ μ0) (_hySq : 0 ≤ ySq) (hnuΩ : 0 ≤ nuΩ)
    (hdiag : (Matrix.trace (M00 ^ 3)).re ≤ μ0 ^ 3 * nuΩ)
    (hoff : ((Matrix.trace (M01ᴴ * M01)).re) ^ 3 ≤ (ySq / 2) ^ 3 * nuΩ ^ 2) :
    (Matrix.trace (M00 * M01 * M01ᴴ)).re ≤ μ0 * (ySq / 2) * nuΩ := by
  have hbo := block_offdiag_cubic_bound hM00 (A := M01)
  have hM01_nn : 0 ≤ (Matrix.trace (M01ᴴ * M01)).re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self M01).trace_nonneg).1
  have h1 : (Matrix.trace (M00 ^ 3)).re * ((Matrix.trace (M01ᴴ * M01)).re) ^ 3 ≤
      (μ0 ^ 3 * nuΩ) * ((Matrix.trace (M01ᴴ * M01)).re) ^ 3 :=
    mul_le_mul_of_nonneg_right hdiag (pow_nonneg hM01_nn 3)
  have h2 : (μ0 ^ 3 * nuΩ) * ((Matrix.trace (M01ᴴ * M01)).re) ^ 3 ≤
      (μ0 ^ 3 * nuΩ) * ((ySq / 2) ^ 3 * nuΩ ^ 2) :=
    mul_le_mul_of_nonneg_left hoff (mul_nonneg (pow_nonneg hμ0 3) hnuΩ)
  have h3 : (μ0 ^ 3 * nuΩ) * ((ySq / 2) ^ 3 * nuΩ ^ 2) = (μ0 * (ySq / 2) * nuΩ) ^ 3 := by ring
  exact real_le_of_pow_three_le (hbo.2.trans ((h1.trans h2).trans (le_of_eq h3)))

lemma aligned_block_bounds {Φ' Ω' : QubitMap} (hΦ' : IsQubitCPTP Φ') (hΩ' : IsQubitCPTP Ω')
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (μ : Fin 2 → ℝ) (hμ0 : 0 ≤ μ 0) (hμ1 : 0 ≤ μ 1) (_hμsum : μ 0 + μ 1 = 1)
    (hdiag : Φ' (blochMat ![0, 0, 1 - 2 * q]) = Matrix.diagonal ![(μ 0 : ℂ), (μ 1 : ℂ)]) :
    let σ := tensorChannel Φ' Ω' (canonPure q)
    let ySq := ∑ k : Fin 3, Complex.normSq (alignedY01 Φ' q k)
    (Matrix.trace ((block2x2 σ 0 0) ^ 3)).re ≤ μ 0 ^ 3 * nu3Cubed Ω' ∧
    (Matrix.trace ((block2x2 σ 1 1) ^ 3)).re ≤ μ 1 ^ 3 * nu3Cubed Ω' ∧
    (Matrix.trace (block2x2 σ 0 0 * block2x2 σ 0 1 * (block2x2 σ 0 1)ᴴ)).re ≤
      μ 0 * (ySq / 2) * nu3Cubed Ω' ∧
    (Matrix.trace (block2x2 σ 1 1 * (block2x2 σ 0 1)ᴴ * block2x2 σ 0 1)).re ≤
      μ 1 * (ySq / 2) * nu3Cubed Ω' := by
  intro σ ySq
  let x : ℝ := 1 - 2 * q
  let η : ℝ := Real.sqrt (1 - x ^ 2)
  let τ : Matrix (Fin 4) (Fin 4) ℂ := tensorChannel Φ' LinearMap.id (canonPure q)
  have hτ_exp : τ =
      kronQubit (Matrix.diagonal ![(μ 0 : ℂ), (μ 1 : ℂ)]) (blochMat ![0, 0, x]) +
      ((1 / 4 : ℝ) : ℂ) • ((η : ℂ) • kronQubit (Φ' (pauli 0)) (pauli 0) -
        (η : ℂ) • kronQubit (Φ' (pauli 1)) (pauli 1) +
        ((1 - x ^ 2 : ℝ) : ℂ) • kronQubit (Φ' (pauli 2)) (pauli 2)) := by
    dsimp [τ]
    rw [canonPure_pauli_expansion hq0 hq1]
    simp only [map_add, map_sub, map_smul, tensorChannel_kronQubit, LinearMap.id_apply]
    rw [show Φ' (blochMat ![0, 0, x]) = Matrix.diagonal ![(μ 0 : ℂ), (μ 1 : ℂ)] from hdiag]
    rfl
  have hτ_psd : τ.PosSemidef :=
    tensorChannel_posSemidef hΦ' isQubitCPTP_id (pureState_posSemidef _)
  have hτ_diag_psd : ∀ α : Fin 2, (block2x2 τ α α).PosSemidef := fun α =>
    hτ_psd.submatrix (qubitPairIdx α)
  have hτ_diag_tr : ∀ α : Fin 2, Matrix.trace (block2x2 τ α α) = (μ α : ℂ) := by
    intro α
    rw [hτ_exp, block2x2_add, block2x2_smul, block2x2_add, block2x2_sub,
      block2x2_smul, block2x2_smul, block2x2_smul]
    simp only [block2x2_kronQubit, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, blochMat_trace]
    have htrp : ∀ k : Fin 3, Matrix.trace (pauli k) = 0 := fun k => by
      fin_cases k <;> simp [pauli, Matrix.trace_fin_two]
    simp only [htrp, mul_zero, sub_zero, add_zero]
    fin_cases α <;> simp
  have hσ_diag_psd : ∀ α : Fin 2, (block2x2 σ α α).PosSemidef := fun α =>
    (tensorChannel_posSemidef hΦ' hΩ' (pureState_posSemidef _)).submatrix (qubitPairIdx α)
  have hσ_diag_bound : ∀ α : Fin 2,
      (Matrix.trace ((block2x2 σ α α) ^ 3)).re ≤ μ α ^ 3 * nu3Cubed Ω' := by
    intro α
    rw [block2x2_tensorChannel_right Φ' Ω' (canonPure q) α α]
    have hμα_nn : 0 ≤ μ α := by fin_cases α <;> assumption
    exact diag_block_cubic_bound hΩ' (hτ_diag_psd α) hμα_nn (hτ_diag_tr α)
  have hτ01 : block2x2 τ 0 1 = ((1 / 2 : ℝ) : ℂ) • ∑ k : Fin 3, alignedY01 Φ' q k • pauli k := by
    rw [hτ_exp, block2x2_add, block2x2_smul, block2x2_add, block2x2_sub,
      block2x2_smul, block2x2_smul, block2x2_smul]
    simp only [block2x2_kronQubit, Matrix.diagonal_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
      zero_smul, zero_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_three, alignedY01, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp [x, η]
    push_cast
    ring
  let w : Fin 3 → ℂ := fun a => ∑ k : Fin 3, (blochTrans Ω' a k : ℂ) * alignedY01 Φ' q k
  have hσ01 : block2x2 σ 0 1 = ((1 / 2 : ℝ) : ℂ) • ∑ a : Fin 3, w a • pauli a := by
    rw [block2x2_tensorChannel_right Φ' Ω' (canonPure q) 0 1, hτ01]
    exact cptp_apply_traceless_complex hΩ' (alignedY01 Φ' q)
  have hM01_norm : (Matrix.trace ((block2x2 σ 0 1)ᴴ * block2x2 σ 0 1)).re ≤
      blochUpper Ω' * (ySq / 2) := by
    rw [hσ01, traceless_pauli_frobenius w]
    have hbu_le := blochTrans_complex_normSq_le hΩ' (alignedY01 Φ' q)
    change (1 / 2 : ℝ) * ∑ a : Fin 3, Complex.normSq (w a) ≤ blochUpper Ω' * (ySq / 2)
    linarith
  have hM01_norm_nn : 0 ≤ (Matrix.trace ((block2x2 σ 0 1)ᴴ * block2x2 σ 0 1)).re := by
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self (block2x2 σ 0 1)
    exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  have hbu_props := blochUpper_props hΩ'
  have hySq_nn : 0 ≤ ySq := Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have hnuΩ_nn : 0 ≤ nu3Cubed Ω' := nu3Cubed_nonneg hΩ'
  have hM01_cube : ((Matrix.trace ((block2x2 σ 0 1)ᴴ * block2x2 σ 0 1)).re) ^ 3 ≤
      (ySq / 2) ^ 3 * (nu3Cubed Ω') ^ 2 := by
    calc
      ((Matrix.trace ((block2x2 σ 0 1)ᴴ * block2x2 σ 0 1)).re) ^ 3
          ≤ (blochUpper Ω' * (ySq / 2)) ^ 3 :=
        pow_le_pow_left₀ hM01_norm_nn hM01_norm 3
      _ = (ySq / 2) ^ 3 * (blochUpper Ω') ^ 3 := by ring
      _ ≤ (ySq / 2) ^ 3 * (nu3Cubed Ω') ^ 2 :=
        mul_le_mul_of_nonneg_left hbu_props.2.2 (pow_nonneg (by linarith) 3)
  have h01_bound :
      (Matrix.trace (block2x2 σ 0 0 * block2x2 σ 0 1 * (block2x2 σ 0 1)ᴴ)).re ≤
        μ 0 * (ySq / 2) * nu3Cubed Ω' :=
    aligned_offdiag_step (hσ_diag_psd 0) hμ0 hySq_nn hnuΩ_nn (hσ_diag_bound 0) hM01_cube
  have h10_bound :
      (Matrix.trace (block2x2 σ 1 1 * (block2x2 σ 0 1)ᴴ * block2x2 σ 0 1)).re ≤
        μ 1 * (ySq / 2) * nu3Cubed Ω' := by
    have hM01_cube' : ((Matrix.trace (((block2x2 σ 0 1)ᴴ)ᴴ * (block2x2 σ 0 1)ᴴ)).re) ^ 3 ≤
        (ySq / 2) ^ 3 * (nu3Cubed Ω') ^ 2 := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm (block2x2 σ 0 1) _]
      exact hM01_cube
    have hres := aligned_offdiag_step (hσ_diag_psd 1) hμ1 hySq_nn hnuΩ_nn (hσ_diag_bound 1) hM01_cube'
    simpa [Matrix.conjTranspose_conjTranspose] using hres
  exact ⟨hσ_diag_bound 0, hσ_diag_bound 1, h01_bound, h10_bound⟩

/-! ## Module 5: 2D ONB, 2x2 Cholesky chord bound, and end-to-end assembly -/

noncomputable def sigma0Bilin (x : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  ((1 - x ^ 2) / 2) * (u 0 * v 0 + u 1 * v 1 + (1 - x ^ 2) * u 2 * v 2)

lemma alignedY01_normSq_eq {Φ' : QubitMap} (hΦ' : IsQubitCPTP Φ')
    {q : ℝ} (_hq0 : 0 ≤ q) (_hq1 : q ≤ 1 / 2) :
    2 * ∑ k : Fin 3, Complex.normSq (alignedY01 Φ' q k) =
      sigma0Bilin (1 - 2 * q) (blochTrans Φ' 0) (blochTrans Φ' 0) +
      sigma0Bilin (1 - 2 * q) (blochTrans Φ' 1) (blochTrans Φ' 1) := by
  have hx_sq : 0 ≤ 1 - (1 - 2 * q) ^ 2 := by nlinarith
  have hΦk : ∀ k : Fin 3,
      Complex.normSq ((Φ' (pauli k)) 0 1) =
        blochTrans Φ' 0 k ^ 2 + blochTrans Φ' 1 k ^ 2 := by
    intro k
    rw [cptp_apply_pauli hΦ' k]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauli, Fin.sum_univ_three,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_apply]
    norm_num
    ring
  simp only [Fin.sum_univ_three, alignedY01, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.normSq_mul, Complex.normSq_ofReal, hΦk]
  have hη_mul : Real.sqrt (1 - (1 - 2 * q) ^ 2) * Real.sqrt (1 - (1 - 2 * q) ^ 2) =
      1 - (1 - 2 * q) ^ 2 := Real.mul_self_sqrt hx_sq
  have hη_pos : (Real.sqrt (1 - (1 - 2 * q) ^ 2) / 2) * (Real.sqrt (1 - (1 - 2 * q) ^ 2) / 2) =
      (1 - (1 - 2 * q) ^ 2) / 4 := by nlinarith [hη_mul]
  have hη_neg : (-Real.sqrt (1 - (1 - 2 * q) ^ 2) / 2) * (-Real.sqrt (1 - (1 - 2 * q) ^ 2) / 2) =
      (1 - (1 - 2 * q) ^ 2) / 4 := by nlinarith [hη_mul]
  rw [hη_pos, hη_neg]
  dsimp [sigma0Bilin]
  ring

private lemma unitPerp3 (w : Fin 3 → ℝ) (_hw : dot3 w w = 1) :
    ∃ v : Fin 3 → ℝ, dot3 v v = 1 ∧ dot3 w v = 0 := by
  by_cases h01 : w 0 ^ 2 + w 1 ^ 2 = 0
  · have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 1)]
    have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0)]
    refine ⟨![1, 0, 0], ?_, ?_⟩
    · simp [dot3]
    · simp [dot3, hw0, hw1]
  · have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h01)
    let d := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hpos
    have hd_sq : d ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    refine ⟨![-w 1 / d, w 0 / d, 0], ?_, ?_⟩
    · dsimp [dot3]
      field_simp [ne_of_gt hd_pos]
      linarith
    · dsimp [dot3]
      ring

private lemma exists_unit_spanning1 (g : Fin 3 → ℝ) :
    ∃ w : Fin 3 → ℝ, dot3 w w = 1 ∧ ∀ k : Fin 3, g k = dot3 w g * w k := by
  by_cases hg : dot3 g g = 0
  · have hg0 : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 := by
      dsimp [dot3] at hg
      exact ⟨by nlinarith [sq_nonneg (g 1), sq_nonneg (g 2)],
             by nlinarith [sq_nonneg (g 0), sq_nonneg (g 2)],
             by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]⟩
    refine ⟨![1, 0, 0], by simp [dot3], fun k => ?_⟩
    fin_cases k <;> simp [dot3, hg0.1, hg0.2.1, hg0.2.2]
  · have hg_nn : 0 ≤ dot3 g g := by
      dsimp [dot3]; nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
    have hg_pos : 0 < dot3 g g := lt_of_le_of_ne hg_nn (Ne.symm hg)
    let s := Real.sqrt (dot3 g g)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hg_pos
    have hs_sq : s ^ 2 = dot3 g g := Real.sq_sqrt hg_nn
    let w : Fin 3 → ℝ := fun k => g k / s
    refine ⟨w, ?_, ?_⟩
    · dsimp [w, dot3] at hs_sq ⊢
      field_simp [ne_of_gt hs_pos]
      linarith
    · intro k
      have hdot : dot3 w g = s := by
        dsimp [w, dot3] at hs_sq ⊢
        field_simp [ne_of_gt hs_pos]
        linarith
      rw [hdot]
      dsimp [w]
      field_simp [ne_of_gt hs_pos]

private lemma exists_onb2_spanning (g0 g1 : Fin 3 → ℝ) :
    ∃ w1 w2 : Fin 3 → ℝ,
      dot3 w1 w1 = 1 ∧ dot3 w2 w2 = 1 ∧ dot3 w1 w2 = 0 ∧
      (∀ k : Fin 3, g0 k = dot3 w1 g0 * w1 k + dot3 w2 g0 * w2 k) ∧
      (∀ k : Fin 3, g1 k = dot3 w1 g1 * w1 k + dot3 w2 g1 * w2 k) := by
  obtain ⟨w1, hw1_norm, hw1_g0⟩ := exists_unit_spanning1 g0
  let r : Fin 3 → ℝ := fun k => g1 k - dot3 w1 g1 * w1 k
  have hr_orth : dot3 w1 r = 0 := by
    have hw1' : w1 0 * w1 0 + w1 1 * w1 1 + w1 2 * w1 2 = 1 := hw1_norm
    dsimp [r, dot3]
    linear_combination -(w1 0 * g1 0 + w1 1 * g1 1 + w1 2 * g1 2) * hw1'
  by_cases hr0 : dot3 r r = 0
  · have hr_zero : r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 0 := by
      dsimp [dot3] at hr0
      exact ⟨by nlinarith [sq_nonneg (r 1), sq_nonneg (r 2)],
             by nlinarith [sq_nonneg (r 0), sq_nonneg (r 2)],
             by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]⟩
    obtain ⟨w2, hw2_norm, hw12⟩ := unitPerp3 w1 hw1_norm
    have hw2_g0 : dot3 w2 g0 = 0 := by
      let c0 := dot3 w1 g0
      dsimp [dot3] at hw12 ⊢
      rw [hw1_g0 0, hw1_g0 1, hw1_g0 2]
      linear_combination c0 * hw12
    have hw2_g1 : dot3 w2 g1 = 0 := by
      let c1 := dot3 w1 g1
      have hg1_eq : ∀ k, g1 k = c1 * w1 k := fun k => by
        have hk : r k = 0 := by fin_cases k <;> simp [hr_zero.1, hr_zero.2.1, hr_zero.2.2]
        dsimp [r] at hk
        linarith
      dsimp [dot3] at hw12 ⊢
      rw [hg1_eq 0, hg1_eq 1, hg1_eq 2]
      linear_combination c1 * hw12
    refine ⟨w1, w2, hw1_norm, hw2_norm, hw12, ?_, ?_⟩
    · intro k; rw [hw2_g0, zero_mul, add_zero]; exact hw1_g0 k
    · intro k
      have hk : r k = 0 := by fin_cases k <;> simp [hr_zero.1, hr_zero.2.1, hr_zero.2.2]
      dsimp [r] at hk
      rw [hw2_g1, zero_mul, add_zero]
      linarith
  · have hr_nn : 0 ≤ dot3 r r := by
      dsimp [dot3]; nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
    have hr_pos : 0 < dot3 r r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    let s := Real.sqrt (dot3 r r)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
    have hs_sq : s ^ 2 = dot3 r r := Real.sq_sqrt hr_nn
    let w2 : Fin 3 → ℝ := fun k => r k / s
    have hw2_norm : dot3 w2 w2 = 1 := by
      dsimp [w2, dot3] at hs_sq ⊢
      field_simp [ne_of_gt hs_pos]
      linarith
    have hw12 : dot3 w1 w2 = 0 := by
      dsimp [w2, dot3] at hr_orth ⊢
      field_simp [ne_of_gt hs_pos]
      linarith
    have hw2_g0 : dot3 w2 g0 = 0 := by
      let c0 := dot3 w1 g0
      dsimp [dot3] at hw12 ⊢
      rw [hw1_g0 0, hw1_g0 1, hw1_g0 2]
      linear_combination c0 * hw12
    have hw2_g1 : dot3 w2 g1 = s := by
      have hr_sq : dot3 r g1 = dot3 r r := by
        let c1 := dot3 w1 g1
        have hrg : dot3 r g1 = dot3 r r + c1 * dot3 w1 r := by
          dsimp [r, c1, dot3]
          ring
        rw [hrg, hr_orth, mul_zero, add_zero]
      dsimp [w2, dot3] at hr_sq hs_sq ⊢
      field_simp [ne_of_gt hs_pos]
      linarith
    refine ⟨w1, w2, hw1_norm, hw2_norm, hw12, ?_, ?_⟩
    · intro k; rw [hw2_g0, zero_mul, add_zero]; exact hw1_g0 k
    · intro k
      rw [hw2_g1]
      dsimp [w2, r]
      field_simp [ne_of_gt hs_pos]
      ring

private lemma sigma0Bilin_psd_and_trace {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {w1 w2 : Fin 3 → ℝ} (hw1 : dot3 w1 w1 = 1) (hw2 : dot3 w2 w2 = 1) (hw12 : dot3 w1 w2 = 0) :
    0 ≤ sigma0Bilin x w1 w1 ∧
    0 ≤ sigma0Bilin x w2 w2 ∧
    sigma0Bilin x w1 w2 ^ 2 ≤ sigma0Bilin x w1 w1 * sigma0Bilin x w2 w2 ∧
    sigma0Bilin x w1 w1 + sigma0Bilin x w2 w2 ≤ 1 - x ^ 2 := by
  have hx_sq : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hw1_nn : 0 ≤ sigma0Bilin x w1 w1 := by
    dsimp [sigma0Bilin]
    exact mul_nonneg (by linarith) (by nlinarith [sq_nonneg (w1 0), sq_nonneg (w1 1), sq_nonneg (w1 2)])
  have hw2_nn : 0 ≤ sigma0Bilin x w2 w2 := by
    dsimp [sigma0Bilin]
    exact mul_nonneg (by linarith) (by nlinarith [sq_nonneg (w2 0), sq_nonneg (w2 1), sq_nonneg (w2 2)])
  have hdet : 0 ≤ sigma0Bilin x w1 w1 * sigma0Bilin x w2 w2 - sigma0Bilin x w1 w2 ^ 2 := by
    have hid : sigma0Bilin x w1 w1 * sigma0Bilin x w2 w2 - sigma0Bilin x w1 w2 ^ 2 =
        ((1 - x ^ 2) / 2) ^ 2 *
          ((w1 0 * w2 1 - w1 1 * w2 0) ^ 2 +
           (1 - x ^ 2) * (w1 0 * w2 2 - w1 2 * w2 0) ^ 2 +
           (1 - x ^ 2) * (w1 1 * w2 2 - w1 2 * w2 1) ^ 2) := by
      dsimp [sigma0Bilin]; ring
    rw [hid]
    exact mul_nonneg (sq_nonneg _)
      (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hx_sq (sq_nonneg _)))
        (mul_nonneg hx_sq (sq_nonneg _)))
  have hz_le : w1 2 ^ 2 + w2 2 ^ 2 ≤ 1 := by
    dsimp [dot3] at hw1 hw2 hw12
    have hid : (w1 0 ^ 2 + w1 1 ^ 2) * (w2 0 ^ 2 + w2 1 ^ 2) =
        (w1 0 * w2 0 + w1 1 * w2 1) ^ 2 + (w1 0 * w2 1 - w1 1 * w2 0) ^ 2 := by ring
    have h1 : w1 0 ^ 2 + w1 1 ^ 2 = 1 - w1 2 ^ 2 := by linarith
    have h2 : w2 0 ^ 2 + w2 1 ^ 2 = 1 - w2 2 ^ 2 := by linarith
    have h3 : w1 0 * w2 0 + w1 1 * w2 1 = -(w1 2 * w2 2) := by linarith
    rw [h1, h2, h3] at hid
    have hnn : 0 ≤ (w1 0 * w2 1 - w1 1 * w2 0) ^ 2 := sq_nonneg _
    linarith
  have hz_nn : 0 ≤ w1 2 ^ 2 + w2 2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have htr_eq : sigma0Bilin x w1 w1 + sigma0Bilin x w2 w2 =
      ((1 - x ^ 2) / 2) * (2 - x ^ 2 * (w1 2 ^ 2 + w2 2 ^ 2)) := by
    dsimp [sigma0Bilin, dot3] at hw1 hw2 ⊢
    linear_combination ((1 - x ^ 2) / 2) * (hw1 + hw2)
  have htr_le : sigma0Bilin x w1 w1 + sigma0Bilin x w2 w2 ≤ 1 - x ^ 2 := by
    rw [htr_eq]
    have hle2 : 2 - x ^ 2 * (w1 2 ^ 2 + w2 2 ^ 2) ≤ 2 := by
      nlinarith [sq_nonneg x]
    have hmul := mul_le_mul_of_nonneg_left hle2 (by linarith : 0 ≤ (1 - x ^ 2) / 2)
    linarith
  exact ⟨hw1_nn, hw2_nn, by linarith, htr_le⟩

private lemma sigma0Bilin_cholesky {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (g0 g1 : Fin 3 → ℝ) :
    ∃ (v1 v2 : Fin 3 → ℝ) (l1 l2 : ℝ),
      dot3 v1 v1 = 1 ∧ dot3 v2 v2 = 1 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧ l1 + l2 ≤ 1 - x ^ 2 ∧
      sigma0Bilin x g0 g0 + sigma0Bilin x g1 g1 =
        l1 * (dot3 v1 g0 ^ 2 + dot3 v1 g1 ^ 2) +
        l2 * (dot3 v2 g0 ^ 2 + dot3 v2 g1 ^ 2) := by
  obtain ⟨w1, w2, hw1, hw2, hw12, hg0, hg1⟩ := exists_onb2_spanning g0 g1
  obtain ⟨hα, hγ, hdet, htr⟩ := sigma0Bilin_psd_and_trace hx0 hx1 hw1 hw2 hw12
  let α := sigma0Bilin x w1 w1
  let β := sigma0Bilin x w1 w2
  let γ := sigma0Bilin x w2 w2
  let c00 := dot3 w1 g0
  let c01 := dot3 w2 g0
  let c10 := dot3 w1 g1
  let c11 := dot3 w2 g1
  have hquad : sigma0Bilin x g0 g0 + sigma0Bilin x g1 g1 =
      α * (c00 ^ 2 + c10 ^ 2) + 2 * β * (c00 * c01 + c10 * c11) + γ * (c01 ^ 2 + c11 ^ 2) := by
    dsimp [α, β, γ, sigma0Bilin]
    rw [hg0 0, hg0 1, hg0 2, hg1 0, hg1 1, hg1 2]
    dsimp [c00, c01, c10, c11]
    ring
  by_cases hα0 : α = 0
  · have hβ0 : β = 0 := by
      have hsq : β ^ 2 ≤ 0 := by
        calc β ^ 2 ≤ α * γ := hdet
        _ = 0 := by rw [hα0, zero_mul]
      nlinarith [sq_nonneg β]
    refine ⟨w1, w2, 0, γ, hw1, hw2, le_rfl, hγ, by linarith, ?_⟩
    rw [hquad, hα0, hβ0]
    simp [c01, c11]
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hd_pos : 0 < α ^ 2 + β ^ 2 := by nlinarith [sq_nonneg β]
    let d := Real.sqrt (α ^ 2 + β ^ 2)
    have hd_gt : 0 < d := Real.sqrt_pos.mpr hd_pos
    have hd_sq : d ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (le_of_lt hd_pos)
    let v1 : Fin 3 → ℝ := fun k => (α * w1 k + β * w2 k) / d
    have hv1_norm : dot3 v1 v1 = 1 := by
      dsimp [v1, dot3] at hw1 hw2 hw12 ⊢
      field_simp [ne_of_gt hd_gt]
      rw [hd_sq]
      linear_combination (α ^ 2) * hw1 + (β ^ 2) * hw2 + (2 * α * β) * hw12
    let l1 := (α ^ 2 + β ^ 2) / α
    let l2 := γ - β ^ 2 / α
    have hl1_nn : 0 ≤ l1 := div_nonneg (le_of_lt hd_pos) hα
    have hl2_nn : 0 ≤ l2 := by
      dsimp [l2]
      rw [sub_nonneg, div_le_iff₀ hα_pos]
      linarith
    have hl_sum : l1 + l2 ≤ 1 - x ^ 2 := by
      have heq : l1 + l2 = α + γ := by
        dsimp [l1, l2]; field_simp [ne_of_gt hα_pos]; ring
      rw [heq]; exact htr
    have hv1_g0 : dot3 v1 g0 = (α * c00 + β * c01) / d := by
      dsimp [v1, c00, c01, dot3]; ring
    have hv1_g1 : dot3 v1 g1 = (α * c10 + β * c11) / d := by
      dsimp [v1, c10, c11, dot3]; ring
    refine ⟨v1, w2, l1, l2, hv1_norm, hw2, hl1_nn, hl2_nn, hl_sum, ?_⟩
    rw [hquad, hv1_g0, hv1_g1]
    dsimp [l1, l2, c01, c11]
    field_simp [ne_of_gt hα_pos, ne_of_gt hd_gt]
    rw [hd_sq]
    ring

private lemma single_chord_bound {Φ' : QubitMap} (hΦ' : IsQubitCPTP Φ')
    {x : ℝ} (hx0 : 0 ≤ x) (hx_lt : x < 1)
    (μ : Fin 2 → ℝ) (haff : blochAffine Φ' ![0, 0, x] = ![0, 0, μ 0 - μ 1])
    {v : Fin 3 → ℝ} (hv : dot3 v v = 1) :
    (μ 0 - μ 1) ^ 2 + (1 - x ^ 2) * (dot3 (blochTrans Φ' 0) v ^ 2 + dot3 (blochTrans Φ' 1) v ^ 2) ≤
      blochUpper Φ' := by
  have hx_sq : 0 < 1 - x ^ 2 := by nlinarith
  let b := x * v 2
  have hdisc_pos : 0 < b ^ 2 + (1 - x ^ 2) := by nlinarith [sq_nonneg b]
  let Δ := Real.sqrt (b ^ 2 + (1 - x ^ 2))
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc_pos
  have hΔ_sq : Δ ^ 2 = b ^ 2 + (1 - x ^ 2) := Real.sq_sqrt (le_of_lt hdisc_pos)
  let tp := -b + Δ
  let tm := -b - Δ
  let pp := (-tm) / (2 * Δ)
  let pm := tp / (2 * Δ)
  have hpp_nn : 0 ≤ pp := by
    have htm_le : tm ≤ 0 := by
      have hb_le : b ^ 2 ≤ Δ ^ 2 := by linarith
      have h1 : -b ≤ Δ := by nlinarith [hΔ_pos]
      dsimp [tm]; linarith
    exact div_nonneg (neg_nonneg.mpr htm_le) (by linarith)
  have hpm_nn : 0 ≤ pm := by
    have htp_nn : 0 ≤ tp := by
      have hb_le : b ^ 2 ≤ Δ ^ 2 := by linarith
      have h1 : b ≤ Δ := by nlinarith [hΔ_pos]
      dsimp [tp]; linarith
    exact div_nonneg htp_nn (by linarith)
  have hp_sum : pp + pm = 1 := by
    dsimp [pp, pm, tp, tm]; field_simp [ne_of_gt hΔ_pos]; ring
  have hp_mean : pp * tp + pm * tm = 0 := by
    dsimp [pp, pm, tp, tm]; field_simp [ne_of_gt hΔ_pos]; ring
  have hp_var : pp * tp ^ 2 + pm * tm ^ 2 = 1 - x ^ 2 := by
    dsimp [pp, pm, tp, tm]
    field_simp [ne_of_gt hΔ_pos]
    linear_combination (2 * Δ) * hΔ_sq
  let rp : Fin 3 → ℝ := fun k => ![0, 0, x] k + tp * v k
  let rm : Fin 3 → ℝ := fun k => ![0, 0, x] k + tm * v k
  have hrp_norm : dot3 rp rp = 1 := by
    have htp_root : tp ^ 2 + 2 * b * tp - (1 - x ^ 2) = 0 := by
      dsimp [tp]; rw [show (-b + Δ) ^ 2 = b ^ 2 - 2 * b * Δ + Δ ^ 2 by ring, hΔ_sq]; ring
    dsimp [rp, dot3, b] at hv htp_root ⊢
    linear_combination (tp ^ 2) * hv + htp_root
  have hrm_norm : dot3 rm rm = 1 := by
    have htm_root : tm ^ 2 + 2 * b * tm - (1 - x ^ 2) = 0 := by
      dsimp [tm]; rw [show (-b - Δ) ^ 2 = b ^ 2 + 2 * b * Δ + Δ ^ 2 by ring, hΔ_sq]; ring
    dsimp [rm, dot3, b] at hv htm_root ⊢
    linear_combination (tm ^ 2) * hv + htm_root
  have hbp := blochAffine_normSq_le_blochUpper hΦ' (le_of_eq hrp_norm)
  have hbm := blochAffine_normSq_le_blochUpper hΦ' (le_of_eq hrm_norm)
  have haff_lin : ∀ (t : ℝ) (a : Fin 3),
      blochAffine Φ' (fun k => ![0, 0, x] k + t * v k) a =
        blochAffine Φ' ![0, 0, x] a + t * dot3 (blochTrans Φ' a) v := by
    intro t a
    simp only [blochAffine, dot3, Fin.sum_univ_three]
    ring
  have ha0 : blochAffine Φ' ![0, 0, x] 0 = 0 := by rw [haff]; simp
  have ha1 : blochAffine Φ' ![0, 0, x] 1 = 0 := by rw [haff]; simp
  have ha2 : blochAffine Φ' ![0, 0, x] 2 = μ 0 - μ 1 := by rw [haff]; simp
  have havg_eq : pp * dot3 (blochAffine Φ' rp) (blochAffine Φ' rp) +
      pm * dot3 (blochAffine Φ' rm) (blochAffine Φ' rm) =
      (μ 0 - μ 1) ^ 2 + (1 - x ^ 2) *
        (dot3 (blochTrans Φ' 0) v ^ 2 + dot3 (blochTrans Φ' 1) v ^ 2 +
         dot3 (blochTrans Φ' 2) v ^ 2) := by
    have hdot_sq : ∀ w : Fin 3 → ℝ, dot3 w w = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := fun w => by
      dsimp [dot3]; ring
    rw [hdot_sq (blochAffine Φ' rp), hdot_sq (blochAffine Φ' rm),
        haff_lin tp 0, haff_lin tp 1, haff_lin tp 2,
        haff_lin tm 0, haff_lin tm 1, haff_lin tm 2,
        ha0, ha1, ha2]
    linear_combination (dot3 (blochTrans Φ' 0) v ^ 2 + dot3 (blochTrans Φ' 1) v ^ 2 +
        dot3 (blochTrans Φ' 2) v ^ 2) * hp_var +
      (2 * (μ 0 - μ 1) * dot3 (blochTrans Φ' 2) v) * hp_mean +
      ((μ 0 - μ 1) ^ 2) * hp_sum
  have havg_le : pp * dot3 (blochAffine Φ' rp) (blochAffine Φ' rp) +
      pm * dot3 (blochAffine Φ' rm) (blochAffine Φ' rm) ≤ blochUpper Φ' := by
    calc
      pp * dot3 (blochAffine Φ' rp) (blochAffine Φ' rp) +
          pm * dot3 (blochAffine Φ' rm) (blochAffine Φ' rm)
          ≤ pp * blochUpper Φ' + pm * blochUpper Φ' :=
        add_le_add (mul_le_mul_of_nonneg_left hbp hpp_nn) (mul_le_mul_of_nonneg_left hbm hpm_nn)
      _ = (pp + pm) * blochUpper Φ' := by ring
      _ = blochUpper Φ' := by rw [hp_sum, one_mul]
  have hz_nn : 0 ≤ (1 - x ^ 2) * dot3 (blochTrans Φ' 2) v ^ 2 :=
    mul_nonneg (le_of_lt hx_sq) (sq_nonneg _)
  linarith

lemma aligned_subspace_bound {Φ' : QubitMap} (hΦ' : IsQubitCPTP Φ')
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (μ : Fin 2 → ℝ) (hμsum : μ 0 + μ 1 = 1)
    (hdiag : Φ' (blochMat ![0, 0, 1 - 2 * q]) = Matrix.diagonal ![(μ 0 : ℂ), (μ 1 : ℂ)]) :
    (μ 0 - μ 1) ^ 2 + 2 * ∑ k : Fin 3, Complex.normSq (alignedY01 Φ' q k) ≤ blochUpper Φ' := by
  let x : ℝ := 1 - 2 * q
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have haff := blochAffine_of_diag hΦ' x μ hμsum hdiag
  rw [alignedY01_normSq_eq hΦ' hq0 hq1]
  by_cases hx_eq : x = 1
  · have hq_zero : q = 0 := by dsimp [x] at hx_eq; linarith
    have hsb0 : sigma0Bilin x (blochTrans Φ' 0) (blochTrans Φ' 0) +
        sigma0Bilin x (blochTrans Φ' 1) (blochTrans Φ' 1) = 0 := by
      dsimp [sigma0Bilin]; rw [hx_eq]; norm_num
    have hball : dot3 ![0, 0, x] ![0, 0, x] ≤ 1 := by simp [dot3, hx_eq]
    have hcenter := blochAffine_normSq_le_blochUpper hΦ' hball
    rw [haff] at hcenter
    simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcenter
    linarith
  · have hx_lt : x < 1 := lt_of_le_of_ne hx1 hx_eq
    have hx_sq : 0 < 1 - x ^ 2 := by nlinarith
    obtain ⟨v1, v2, l1, l2, hv1, hv2, hl1_nn, hl2_nn, hl_sum, hchol⟩ :=
      sigma0Bilin_cholesky hx0 hx1 (blochTrans Φ' 0) (blochTrans Φ' 1)
    rw [hchol]
    have hball : dot3 ![0, 0, x] ![0, 0, x] ≤ 1 := by
      simp [dot3]; nlinarith
    have hcenter := blochAffine_normSq_le_blochUpper hΦ' hball
    rw [haff] at hcenter
    simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcenter
    have hc0 : (μ 0 - μ 1) ^ 2 ≤ blochUpper Φ' := by linarith
    have hc1 := single_chord_bound hΦ' hx0 hx_lt μ haff hv1
    have hc2 := single_chord_bound hΦ' hx0 hx_lt μ haff hv2
    let q1 := l1 / (1 - x ^ 2)
    let q2 := l2 / (1 - x ^ 2)
    let q0 := 1 - q1 - q2
    have hq1_nn : 0 ≤ q1 := div_nonneg hl1_nn (le_of_lt hx_sq)
    have hq2_nn : 0 ≤ q2 := div_nonneg hl2_nn (le_of_lt hx_sq)
    have hq0_nn : 0 ≤ q0 := by
      dsimp [q0, q1, q2]
      rw [sub_sub, sub_nonneg, ← add_div, div_le_one hx_sq]
      exact hl_sum
    have hid : (μ 0 - μ 1) ^ 2 +
        (l1 * (dot3 v1 (blochTrans Φ' 0) ^ 2 + dot3 v1 (blochTrans Φ' 1) ^ 2) +
         l2 * (dot3 v2 (blochTrans Φ' 0) ^ 2 + dot3 v2 (blochTrans Φ' 1) ^ 2)) =
        q0 * (μ 0 - μ 1) ^ 2 +
        q1 * ((μ 0 - μ 1) ^ 2 + (1 - x ^ 2) *
          (dot3 (blochTrans Φ' 0) v1 ^ 2 + dot3 (blochTrans Φ' 1) v1 ^ 2)) +
        q2 * ((μ 0 - μ 1) ^ 2 + (1 - x ^ 2) *
          (dot3 (blochTrans Φ' 0) v2 ^ 2 + dot3 (blochTrans Φ' 1) v2 ^ 2)) := by
      have hsym10 : dot3 v1 (blochTrans Φ' 0) = dot3 (blochTrans Φ' 0) v1 := by
        dsimp [dot3]; ring
      have hsym11 : dot3 v1 (blochTrans Φ' 1) = dot3 (blochTrans Φ' 1) v1 := by
        dsimp [dot3]; ring
      have hsym20 : dot3 v2 (blochTrans Φ' 0) = dot3 (blochTrans Φ' 0) v2 := by
        dsimp [dot3]; ring
      have hsym21 : dot3 v2 (blochTrans Φ' 1) = dot3 (blochTrans Φ' 1) v2 := by
        dsimp [dot3]; ring
      rw [hsym10, hsym11, hsym20, hsym21]
      dsimp [q0, q1, q2]
      field_simp [ne_of_gt hx_sq]
      ring
    rw [hid]
    calc
      q0 * (μ 0 - μ 1) ^ 2 +
          q1 * ((μ 0 - μ 1) ^ 2 + (1 - x ^ 2) *
            (dot3 (blochTrans Φ' 0) v1 ^ 2 + dot3 (blochTrans Φ' 1) v1 ^ 2)) +
          q2 * ((μ 0 - μ 1) ^ 2 + (1 - x ^ 2) *
            (dot3 (blochTrans Φ' 0) v2 ^ 2 + dot3 (blochTrans Φ' 1) v2 ^ 2))
          ≤ q0 * blochUpper Φ' + q1 * blochUpper Φ' + q2 * blochUpper Φ' :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc0 hq0_nn)
          (mul_le_mul_of_nonneg_left hc1 hq1_nn))
          (mul_le_mul_of_nonneg_left hc2 hq2_nn)
      _ = (q0 + q1 + q2) * blochUpper Φ' := by ring
      _ = blochUpper Φ' := by dsimp [q0]; ring

private lemma aligned_pure_state_real_bound
    {t t00 t11 t01 t10 μ0 μ1 ySq nuΦ nuΩ bUΦ : ℝ}
    (ht : t = t00 + t11 + (3 * t01 - 0) + (3 * t10 - 0))
    (hμsum : μ0 + μ1 = 1)
    (hnuΩ_nn : 0 ≤ nuΩ)
    (hnuΦ_eq : nuΦ = (1 + 3 * bUΦ) / 4)
    (hsub : (μ0 - μ1) ^ 2 + 2 * ySq ≤ bUΦ)
    (h00 : t00 ≤ μ0 ^ 3 * nuΩ)
    (h11 : t11 ≤ μ1 ^ 3 * nuΩ)
    (h01 : t01 ≤ μ0 * (ySq / 2) * nuΩ)
    (h10 : t10 ≤ μ1 * (ySq / 2) * nuΩ) :
    t ≤ nuΦ * nuΩ := by
  have hstep1 : t ≤ nuΩ * (μ0 ^ 3 + μ1 ^ 3 + 3 * (μ0 + μ1) * (ySq / 2)) := by
    linarith
  have hid_μ : μ0 ^ 3 + μ1 ^ 3 + 3 * (μ0 + μ1) * (ySq / 2) =
      (1 + 3 * ((μ0 - μ1) ^ 2 + 2 * ySq)) / 4 := by
    have hμ1 : μ1 = 1 - μ0 := by linarith
    rw [hμ1]
    ring
  have hstep2 : nuΩ * ((1 + 3 * ((μ0 - μ1) ^ 2 + 2 * ySq)) / 4) ≤ nuΩ * ((1 + 3 * bUΦ) / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hnuΩ_nn
  rw [hid_μ] at hstep1
  rw [hnuΦ_eq]
  linarith [hstep1, hstep2]

private lemma aligned_pure_state_assemble
    {σ : Matrix (Fin 4) (Fin 4) ℂ} (hσ_psd : σ.PosSemidef)
    {μ : Fin 2 → ℝ} (hμsum : μ 0 + μ 1 = 1)
    {ySq nuΦ nuΩ bUΦ : ℝ} (hnuΩ_nn : 0 ≤ nuΩ)
    (hnuΦ_eq : nuΦ = (1 + 3 * bUΦ) / 4)
    (hsub : (μ 0 - μ 1) ^ 2 + 2 * ySq ≤ bUΦ)
    (h00 : (Matrix.trace ((block2x2 σ 0 0) ^ 3)).re ≤ μ 0 ^ 3 * nuΩ)
    (h11 : (Matrix.trace ((block2x2 σ 1 1) ^ 3)).re ≤ μ 1 ^ 3 * nuΩ)
    (h01 : (Matrix.trace (block2x2 σ 0 0 * block2x2 σ 0 1 * (block2x2 σ 0 1)ᴴ)).re ≤
      μ 0 * (ySq / 2) * nuΩ)
    (h10 : (Matrix.trace (block2x2 σ 1 1 * (block2x2 σ 0 1)ᴴ * block2x2 σ 0 1)).re ≤
      μ 1 * (ySq / 2) * nuΩ) :
    (Matrix.trace (σ ^ 3)).re ≤ nuΦ * nuΩ := by
  have htr3 := congr_arg Complex.re (trace_cube_block2x2 hσ_psd.isHermitian)
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul] at htr3
  exact aligned_pure_state_real_bound htr3 hμsum hnuΩ_nn hnuΦ_eq hsub h00 h11 h01 h10

lemma aligned_pure_state_bound {Φ' Ω' : QubitMap} (hΦ' : IsQubitCPTP Φ') (hΩ' : IsQubitCPTP Ω')
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (μ : Fin 2 → ℝ) (hμ0 : 0 ≤ μ 0) (hμ1 : 0 ≤ μ 1) (hμsum : μ 0 + μ 1 = 1)
    (hdiag : Φ' (blochMat ![0, 0, 1 - 2 * q]) = Matrix.diagonal ![(μ 0 : ℂ), (μ 1 : ℂ)]) :
    (Matrix.trace ((tensorChannel Φ' Ω' (canonPure q)) ^ 3)).re ≤
      nu3Cubed Φ' * nu3Cubed Ω' := by
  have hσ_psd : (tensorChannel Φ' Ω' (canonPure q)).PosSemidef :=
    tensorChannel_posSemidef hΦ' hΩ' (pureState_posSemidef _)
  have hblk := aligned_block_bounds hΦ' hΩ' hq0 hq1 μ hμ0 hμ1 hμsum hdiag
  have hsub := aligned_subspace_bound hΦ' hq0 hq1 μ hμsum hdiag
  have hnuΦ_eq : nu3Cubed Φ' = (1 + 3 * blochUpper Φ') / 4 := by
    dsimp [blochUpper]; ring
  exact aligned_pure_state_assemble hσ_psd hμsum (nu3Cubed_nonneg hΩ') hnuΦ_eq hsub
    hblk.1 hblk.2.1 hblk.2.2.1 hblk.2.2.2

lemma pure_state_p3_bound {Φ Ω : QubitMap} (hΦ : IsQubitCPTP Φ) (hΩ : IsQubitCPTP Ω)
    {ψ : Fin 4 → ℂ} (hψ : ∑ r : Fin 4, Complex.normSq (ψ r) = 1) :
    (Matrix.trace ((tensorChannel Φ Ω (pureState ψ)) ^ 3)).re ≤ nu3Cubed Φ * nu3Cubed Ω := by
  obtain ⟨UA, UB, q, hUA, hUB, hq0, hq1, hsch⟩ := pureState_schmidt hψ
  let ΦA := inConjMap Φ UA
  let ΩB := inConjMap Ω UB
  have hΦA : IsQubitCPTP ΦA := isQubitCPTP_inConjMap hΦ hUA
  have hΩB : IsQubitCPTP ΩB := isQubitCPTP_inConjMap hΩ hUB
  have hnuΦA : nu3Cubed ΦA = nu3Cubed Φ := nu3Cubed_inConjMap hUA
  have hnuΩB : nu3Cubed ΩB = nu3Cubed Ω := nu3Cubed_inConjMap hUB
  have hrot1 : tensorChannel Φ Ω (pureState ψ) = tensorChannel ΦA ΩB (canonPure q) := by
    rw [hsch, tensorChannel_inConjMap]
  let x : ℝ := 1 - 2 * q
  have hx_ball : dot3 ![0, 0, x] ![0, 0, x] ≤ 1 := by
    simp [dot3, x]; nlinarith
  let σA : Matrix (Fin 2) (Fin 2) ℂ := ΦA (blochMat ![0, 0, x])
  have hσA_dm : IsDensityMatrix σA :=
    (cptp_output_cubicTrace_props hΦA (isDensityMatrix_blochMat hx_ball)).1
  rcases hσA_dm with ⟨hσAH, hσApsd, hσAtr⟩
  have hspec_ex : ∃ (Ueig : Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin 2 → ℝ),
      IsUnitary2 Ueig ∧ 0 ≤ μ 0 ∧ 0 ≤ μ 1 ∧ μ 0 + μ 1 = 1 ∧
      Ueigᴴ * σA * Ueig = Matrix.diagonal ![(μ 0 : ℂ), (μ 1 : ℂ)] := by
    let Ueig : Matrix (Fin 2) (Fin 2) ℂ := (hσAH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
    have hUeig : IsUnitary2 Ueig := isUnitary2_of_eigenvectorUnitary hσAH
    let μ : Fin 2 → ℝ := hσAH.eigenvalues
    refine ⟨Ueig, μ, hUeig, hσApsd.eigenvalues_nonneg 0, hσApsd.eigenvalues_nonneg 1, ?_, ?_⟩
    · have htr_diag : Matrix.trace σA = (μ 0 : ℂ) + (μ 1 : ℂ) := by
        conv_lhs => rw [hσAH.spectral_theorem]
        rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
        have hUU : star (hσAH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
            (hσAH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
          Unitary.coe_star_mul_self hσAH.eigenvectorUnitary
        rw [hUU, one_mul]
        simp [μ]
      have hre := congr_arg Complex.re (htr_diag.symm.trans hσAtr)
      simpa using hre
    · have hspec := hσAH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
      have hdiag' : (Complex.ofReal ∘ hσAH.eigenvalues : Fin 2 → ℂ) = ![(μ 0 : ℂ), (μ 1 : ℂ)] := by
        ext k; fin_cases k <;> rfl
      calc
        Ueigᴴ * σA * Ueig
            = Ueigᴴ * (Ueig * Matrix.diagonal (Complex.ofReal ∘ hσAH.eigenvalues) * Ueigᴴ) * Ueig := by
              conv_lhs => arg 1; arg 2; rw [hspec]
              rfl
        _ = (Ueigᴴ * Ueig) * Matrix.diagonal (Complex.ofReal ∘ hσAH.eigenvalues) * (Ueigᴴ * Ueig) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal ![(μ 0 : ℂ), (μ 1 : ℂ)] := by
              rw [hUeig.2, one_mul, mul_one, hdiag']
  obtain ⟨Ueig, μ, hUeig, hμ0, hμ1, hμsum, hdiag_eq⟩ := hspec_ex
  let Φ' := outConjMap ΦA Ueigᴴ
  have hΦ' : IsQubitCPTP Φ' := isQubitCPTP_outConjMap hΦA (isUnitary2_conjTranspose hUeig)
  have hnuΦ' : nu3Cubed Φ' = nu3Cubed ΦA := nu3Cubed_outConjMap (isUnitary2_conjTranspose hUeig)
  have hdiag : Φ' (blochMat ![0, 0, 1 - 2 * q]) = Matrix.diagonal ![(μ 0 : ℂ), (μ 1 : ℂ)] := by
    have h1 : Φ' (blochMat ![0, 0, 1 - 2 * q]) = Ueigᴴ * σA * Ueig := by
      dsimp [Φ', outConjMap, σA, x]
      rw [Matrix.conjTranspose_conjTranspose]
    rw [h1, hdiag_eq]
  have hrot2 : Matrix.trace ((tensorChannel Φ' ΩB (canonPure q)) ^ 3) =
      Matrix.trace ((tensorChannel ΦA ΩB (canonPure q)) ^ 3) := by
    rw [tensorChannel_outConjMap]
    exact isUnitary2_trace_cube (isUnitary2_kronQubit (isUnitary2_conjTranspose hUeig) isUnitary2_one)
  have hmain := aligned_pure_state_bound hΦ' hΩB hq0 hq1 μ hμ0 hμ1 hμsum hdiag
  rw [congr_arg Complex.re hrot2, ← hrot1, hnuΦ', hnuΦA, hnuΩB] at hmain
  exact hmain

end KingKoldanProof

private lemma convex_sum_cubic_le_const
    (p : Fin 4 → ℝ) (M : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (C : ℝ)
    (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin 4, p k = 1)
    (hM_psd : ∀ k, (M k).PosSemidef)
    (hM_le : ∀ k, (Matrix.trace ((M k) ^ 3)).re ≤ C) :
    (Matrix.trace ((∑ k : Fin 4, (p k : ℂ) • M k) ^ 3)).re ≤ C := by
  have hconv := KingKoldanProof.cubic_trace_convex_finset Finset.univ p M
    (fun k _ => hp_nn k) hp_sum (fun k _ => hM_psd k)
  have hsum_le : ∑ k : Fin 4, p k * (Matrix.trace ((M k) ^ 3)).re ≤ ∑ k : Fin 4, p k * C :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM_le k) (hp_nn k)
  have hsum_eq : ∑ k : Fin 4, p k * C = C := by
    rw [← Finset.sum_mul, hp_sum, one_mul]
  exact hconv.trans (hsum_le.trans (le_of_eq hsum_eq))

theorem unrestricted_qubit_p3_multiplicativity : UnrestrictedQubitP3Multiplicativity := by
  intro Φ Ω hΦ hΩ ρAB hρ
  refine ⟨KingKoldanProof.tensorChannel_cube_im_zero hΦ hΩ hρ.2.1, ?_⟩
  obtain ⟨p, ψ, hp_nn, hp_sum, hψ_norm, hρ_eq⟩ :=
    KingKoldanProof.densityMatrix_eq_sum_pureState hρ
  have hT_eq : tensorChannel Φ Ω ρAB =
      ∑ k : Fin 4, (p k : ℂ) • tensorChannel Φ Ω (KingKoldanProof.pureState (ψ k)) := by
    rw [hρ_eq, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact LinearMap.map_smul (tensorChannel Φ Ω) (p k : ℂ) (KingKoldanProof.pureState (ψ k))
  rw [hT_eq]
  exact convex_sum_cubic_le_const p
    (fun k => tensorChannel Φ Ω (KingKoldanProof.pureState (ψ k)))
    (nu3Cubed Φ * nu3Cubed Ω)
    hp_nn hp_sum
    (fun k => KingKoldanProof.tensorChannel_posSemidef hΦ hΩ
      (KingKoldanProof.pureState_posSemidef (ψ k)))
    (fun k => KingKoldanProof.pure_state_p3_bound hΦ hΩ (hψ_norm k))

theorem main_proof : TargetStatement :=
  unrestricted_implies_target unrestricted_qubit_p3_multiplicativity
