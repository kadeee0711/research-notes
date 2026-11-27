import Mathlib.Analysis.Matrix.PosDef

open Matrix
open scoped ComplexOrder

/-!
# Formal Lean 4 Specification: Two-Qubit CPTP `p = 3` Multiplicativity

Standalone specification defining:
- `QubitMap`: `ℂ`-linear superoperators `M_2(ℂ) →ₗ[ℂ] M_2(ℂ)`;
- `choiMatrix`, `partialTraceB`, `IsQubitCPTP`, and the kernel-verified Choi–Kraus equivalence
  `isQubitCPTP_iff_hasQubitKrausCPTP`;
- `kronQubit`, `tensorChannel`, `IsDensityMatrix`, `IsNonUnitalQubitMap`, and `nu3Cubed`;
- `UnrestrictedQubitP3Multiplicativity` (covering all unital and non-unital CPTP qubit pairs);
- `TargetStatement` (restricted to strictly non-unital CPTP qubit pairs) and
  `unrestricted_implies_target`.
-/

/-- A `ℂ`-linear superoperator `Ψ : M_2(ℂ) →ₗ[ℂ] M_2(ℂ)` on single-qubit matrices. -/
abbrev QubitMap : Type :=
  Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ

/-- Computational-basis index `2 * i + α ∈ Fin 4` for `|i, α⟩ ∈ ℂ² ⊗ ℂ²`
ordered as `|00⟩, |01⟩, |10⟩, |11⟩`. -/
def qubitPairIdx (i α : Fin 2) : Fin 4 :=
  ⟨2 * i.val + α.val, by omega⟩

/-- First-qubit index `r / 2 ∈ Fin 2` of `r ∈ Fin 4` in `{|00⟩, |01⟩, |10⟩, |11⟩}` ordering. -/
def qubitSplitA (r : Fin 4) : Fin 2 :=
  ⟨r.val / 2, by omega⟩

/-- Second-qubit index `r % 2 ∈ Fin 2` of `r ∈ Fin 4` in `{|00⟩, |01⟩, |10⟩, |11⟩}` ordering. -/
def qubitSplitB (r : Fin 4) : Fin 2 :=
  ⟨r.val % 2, by omega⟩

@[simp] lemma qubitSplitA_pair (i α : Fin 2) : qubitSplitA (qubitPairIdx i α) = i := by
  ext; simp [qubitSplitA, qubitPairIdx]; omega

@[simp] lemma qubitSplitB_pair (i α : Fin 2) : qubitSplitB (qubitPairIdx i α) = α := by
  ext; simp [qubitSplitB, qubitPairIdx]; omega

@[simp] lemma qubitPairIdx_split (r : Fin 4) :
    qubitPairIdx (qubitSplitA r) (qubitSplitB r) = r := by
  ext; simp [qubitPairIdx, qubitSplitA, qubitSplitB]; omega

/-- Standard matrix unit `|i⟩⟨j| ∈ M_2(ℂ)` with `1` at `(i, j)` and `0` elsewhere. -/
def qubitBasisElem (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

lemma matrix_eq_sum_qubitBasisElem (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X = ∑ i : Fin 2, ∑ j : Fin 2, X i j • qubitBasisElem i j := by
  ext r c
  simp [qubitBasisElem, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c <;> simp

/-- Unnormalized Choi matrix `J(Ψ) ∈ M_4(ℂ)` of `Ψ : M_2(ℂ) →ₗ[ℂ] M_2(ℂ)` in computational basis
`|00⟩, |01⟩, |10⟩, |11⟩`: `J(Ψ)_{2i+α, 2j+β} = ⟨α | Ψ(|i⟩⟨j|) | β⟩`. -/
def choiMatrix (Ψ : QubitMap) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r c =>
    (Ψ (qubitBasisElem (qubitSplitA r) (qubitSplitA c))) (qubitSplitB r) (qubitSplitB c)

/-- Partial trace `Tr_B : M_4(ℂ) → M_2(ℂ)` over the second qubit subsystem `B`:
`(Tr_B J)_{i, j} = J_{2i, 2j} + J_{2i+1, 2j+1}`. -/
def partialTraceB (J : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ∑ α : Fin 2, J (qubitPairIdx i α) (qubitPairIdx j α)

/-- Kronecker tensor product `A ⊗ B ∈ M_4(ℂ)` of two `2 × 2` matrices in `{|00⟩, |01⟩, |10⟩, |11⟩}`
computational-basis ordering. -/
def kronQubit (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r c =>
    A (qubitSplitA r) (qubitSplitA c) * B (qubitSplitB r) (qubitSplitB c)

/-- Tensor-product superoperator `Φ ⊗ Ω : M_4(ℂ) →ₗ[ℂ] M_4(ℂ)` determined uniquely by `ℂ`-linearity
and `(Φ ⊗ Ω)(A ⊗ B) = Φ(A) ⊗ Ω(B)`. -/
def tensorChannel (Φ Ω : QubitMap) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun ρAB :=
    ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
      ρAB (qubitPairIdx iA iB) (qubitPairIdx jA jB) •
        kronQubit (Φ (qubitBasisElem iA jA)) (Ω (qubitBasisElem iB jB))
  map_add' x y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum]

/-- Kernel-verified tensor-product factorization `(Φ ⊗ Ω)(A ⊗ B) = Φ(A) ⊗ Ω(B)`. -/
lemma tensorChannel_kronQubit (Φ Ω : QubitMap) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorChannel Φ Ω (kronQubit A B) = kronQubit (Φ A) (Ω B) := by
  ext r c
  have hA := congr_arg Φ (matrix_eq_sum_qubitBasisElem A)
  have hB := congr_arg Ω (matrix_eq_sum_qubitBasisElem B)
  simp only [map_sum, map_smul] at hA hB
  rw [tensorChannel, LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [kronQubit, Matrix.of_apply, hA, hB]
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, kronQubit, Matrix.of_apply,
    qubitSplitA_pair, qubitSplitB_pair, smul_eq_mul]
  ring

/-- Kernel-verified exact entrywise match with the Choi tensor-product formula. -/
lemma tensorChannel_apply_choi (Φ Ω : QubitMap) (ρAB : Matrix (Fin 4) (Fin 4) ℂ)
    (αA αB βA βB : Fin 2) :
    (tensorChannel Φ Ω ρAB) (qubitPairIdx αA αB) (qubitPairIdx βA βB) =
      ∑ iA : Fin 2, ∑ jA : Fin 2, ∑ iB : Fin 2, ∑ jB : Fin 2,
        ρAB (qubitPairIdx iA iB) (qubitPairIdx jA jB) *
          choiMatrix Φ (qubitPairIdx iA αA) (qubitPairIdx jA βA) *
          choiMatrix Ω (qubitPairIdx iB αB) (qubitPairIdx jB βB) := by
  simp [tensorChannel, kronQubit, choiMatrix, mul_assoc]

/-- Physical quantum state (density matrix) on `ℂ^n`: Hermitian (`ρ = ρ†`), positive semidefinite
(`ρ ≥ 0` over `ℂ`), and unit trace (`Tr(ρ) = 1`). -/
def IsDensityMatrix {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.IsHermitian ∧ ρ.PosSemidef ∧ Matrix.trace ρ = 1

/-- Physical completely positive trace-preserving (CPTP) qubit channel via its unnormalized Choi
matrix: `J(Ψ) = J(Ψ)†`, `J(Ψ) ≥ 0`, and `Tr_B(J(Ψ)) = I_2`. -/
def IsQubitCPTP (Ψ : QubitMap) : Prop :=
  (choiMatrix Ψ).IsHermitian ∧ (choiMatrix Ψ).PosSemidef ∧ partialTraceB (choiMatrix Ψ) = 1

/-- Equivalent Kraus-operator characterization of a physical CPTP qubit channel:
`Ψ(X) = ∑ k, K_k X K_k†` for all `X ∈ M_2(ℂ)` and `∑ k, K_k† K_k = I_2`. -/
def HasQubitKrausCPTP (Ψ : QubitMap) : Prop :=
  ∃ (m : ℕ) (K : Fin m → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, Ψ X = ∑ k : Fin m, K k * X * (K k).conjTranspose) ∧
    (∑ k : Fin m, (K k).conjTranspose * K k) = 1

/-- Kernel-verified Choi–Kraus equivalence: `IsQubitCPTP Ψ ↔ HasQubitKrausCPTP Ψ`. -/
theorem isQubitCPTP_iff_hasQubitKrausCPTP (Ψ : QubitMap) :
    IsQubitCPTP Ψ ↔ HasQubitKrausCPTP Ψ := by
  constructor
  · rintro ⟨_, hJpsd, hTrB⟩
    let U : Matrix (Fin 4) (Fin 4) ℂ :=
      (hJpsd.isHermitian.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)
    let d : Fin 4 → ℂ := fun k => ((Real.sqrt (hJpsd.isHermitian.eigenvalues k) : ℝ) : ℂ)
    let S : Matrix (Fin 4) (Fin 4) ℂ := U * Matrix.diagonal d
    have hSS : S * S.conjTranspose = choiMatrix Ψ := by
      have hspec := hJpsd.isHermitian.spectral_theorem
      have hdd : Matrix.diagonal d * (Matrix.diagonal d).conjTranspose =
          Matrix.diagonal (RCLike.ofReal ∘ hJpsd.isHermitian.eigenvalues) := by
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        ext k r
        by_cases hkr : k = r
        · subst hkr
          have hnn : 0 ≤ hJpsd.isHermitian.eigenvalues k := hJpsd.eigenvalues_nonneg k
          simp [d, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
        · simp [Matrix.diagonal, hkr]
      have hstep : S * S.conjTranspose =
          U * (Matrix.diagonal d * (Matrix.diagonal d).conjTranspose) * U.conjTranspose := by
        simp only [S, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hstep, hdd]
      simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.mul_assoc] using hspec.symm
    let K : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
      Matrix.of fun α i => S (qubitPairIdx i α) k
    refine ⟨4, K, ?_, ?_⟩
    · intro X
      ext α β
      conv_lhs => rw [matrix_eq_sum_qubitBasisElem X]
      simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hchoi : ∀ i j : Fin 2,
          (Ψ (qubitBasisElem i j)) α β =
            ∑ k : Fin 4, S (qubitPairIdx i α) k * star (S (qubitPairIdx j β) k) := by
        intro i j
        have hij := congr_fun (congr_fun hSS (qubitPairIdx i α)) (qubitPairIdx j β)
        simpa [Matrix.mul_apply, choiMatrix] using hij.symm
      simp only [hchoi, K, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.sum_univ_four]
      ring
    · ext i j
      have hij := congr_fun (congr_fun hTrB j) i
      have hsum : (partialTraceB (choiMatrix Ψ)) j i =
          (∑ k : Fin 4, (K k).conjTranspose * K k) i j := by
        rw [partialTraceB, Matrix.of_apply, ← hSS]
        simp only [K, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_four]
        ring
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) j i = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
        fin_cases i <;> fin_cases j <;> rfl
      rw [hsum, h1] at hij
      exact hij
  · rintro ⟨m, K, hΨ, hTP⟩
    let M : Fin m → Matrix (Fin 4) (Fin 4) ℂ := fun k =>
      Matrix.of fun r c => K k (qubitSplitB r) (qubitSplitA r) *
        star (K k (qubitSplitB c) (qubitSplitA c))
    have hJ : choiMatrix Ψ = ∑ k : Fin m, M k := by
      ext r c
      rw [choiMatrix, Matrix.of_apply, hΨ]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        qubitBasisElem, Matrix.of_apply, M, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;> simp [qubitSplitA, qubitSplitB]
    have hMpsd : ∀ k : Fin m, (M k).PosSemidef := by
      intro k
      let V : Matrix (Fin 4) (Fin 1) ℂ :=
        Matrix.of fun r _ => K k (qubitSplitB r) (qubitSplitA r)
      have hVV : M k = V * V.conjTranspose := by
        ext r c
        simp [M, V, Matrix.mul_apply]
      rw [hVV]
      exact Matrix.posSemidef_self_mul_conjTranspose V
    have hJpsd : (choiMatrix Ψ).PosSemidef := by
      rw [hJ]
      exact Matrix.posSemidef_sum Finset.univ fun k _ => hMpsd k
    refine ⟨hJpsd.isHermitian, hJpsd, ?_⟩
    ext i j
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) j i = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
      fin_cases i <;> fin_cases j <;> rfl
    have hsum : (partialTraceB (choiMatrix Ψ)) i j =
        (∑ k : Fin m, (K k).conjTranspose * K k) j i := by
      rw [partialTraceB, Matrix.of_apply, hJ]
      simp only [Matrix.sum_apply, Fin.sum_univ_two]
      rw [← Finset.sum_add_distrib]
      symm
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [M]
      simp only [qubitSplitA_pair, qubitSplitB_pair]
      ring
    rw [hsum, congr_fun (congr_fun hTP j) i]
    exact h1

/-- Strict non-unitality of a qubit map: `Ψ(I_2) ≠ I_2`. -/
def IsNonUnitalQubitMap (Ψ : QubitMap) : Prop :=
  Ψ 1 ≠ 1

/-- Reset-to-`|0⟩⟨0|` channel `Ψ_0(X) = Tr(X) |0⟩⟨0|`, witnessing non-vacuity of non-unital CPTP. -/
def resetZeroChannel : QubitMap where
  toFun X := Matrix.trace X • qubitBasisElem 0 0
  map_add' X Y := by simp [Matrix.trace_add, add_smul]
  map_smul' c X := by simp [Matrix.trace_smul, mul_smul]

/-- Kernel-verified non-vacuity of physical non-unital CPTP qubit channels. -/
theorem exists_nonUnital_qubitCPTP :
    ∃ Ψ : QubitMap, IsQubitCPTP Ψ ∧ IsNonUnitalQubitMap Ψ := by
  have hdiag : choiMatrix resetZeroChannel =
      Matrix.diagonal (fun r : Fin 4 => if qubitSplitB r = 0 then (1 : ℂ) else 0) := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [choiMatrix, resetZeroChannel, qubitBasisElem, qubitSplitA, qubitSplitB,
        Matrix.trace_fin_two]
  have hpsd : (choiMatrix resetZeroChannel).PosSemidef := by
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun r => by split_ifs <;> simp
  refine ⟨resetZeroChannel, ⟨hpsd.isHermitian, hpsd, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [partialTraceB, choiMatrix, resetZeroChannel, qubitBasisElem,
        qubitPairIdx, qubitSplitA, qubitSplitB, Fin.sum_univ_two, Matrix.trace_fin_two]
  · intro h
    have h11 := congr_fun (congr_fun h 1) 1
    simp [resetZeroChannel, qubitBasisElem, Matrix.trace_fin_two] at h11

/-- Kernel-verified non-vacuity of two-qubit density matrices `ρAB ∈ D(ℂ⁴)`. -/
theorem exists_twoQubit_densityMatrix :
    ∃ ρAB : Matrix (Fin 4) (Fin 4) ℂ, IsDensityMatrix ρAB := by
  have hpsd : (Matrix.diagonal (fun r : Fin 4 => if r = 0 then (1 : ℂ) else 0)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun r => by split_ifs <;> simp
  exact ⟨_, hpsd.isHermitian, hpsd, by simp [Matrix.trace]⟩

/-- Set of real output cubic traces `{ Re Tr(Ψ(ρ)^3) | ρ ∈ D(ℂ²) }` over all single-qubit
density matrices `ρ`. -/
def outputCubicTraceSet (Ψ : QubitMap) : Set ℝ :=
  { x : ℝ | ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      IsDensityMatrix ρ ∧ x = (Matrix.trace ((Ψ ρ) ^ 3)).re }

/-- Cubed maximal output Schatten `3`-norm `ν_3(Ψ)^3 := sup_{ρ ∈ D(ℂ²)} Tr(Ψ(ρ)^3)`. -/
noncomputable def nu3Cubed (Ψ : QubitMap) : ℝ :=
  sSup (outputCubicTraceSet Ψ)

/-- Kernel-verified nonemptiness of `outputCubicTraceSet Ψ` (eliminating empty-`sSup` junk values). -/
theorem outputCubicTraceSet_nonempty (Ψ : QubitMap) :
    (outputCubicTraceSet Ψ).Nonempty := by
  let ρ0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i : Fin 2 => if i = 0 then 1 else 0)
  have hpsd : ρ0.PosSemidef := Matrix.PosSemidef.diagonal fun i => by split_ifs <;> simp
  have htr : Matrix.trace ρ0 = 1 := by simp [ρ0]
  exact ⟨(Matrix.trace ((Ψ ρ0) ^ 3)).re, ρ0, ⟨hpsd.isHermitian, hpsd, htr⟩, rfl⟩

/-- Kernel-verified output state preservation, real cubic trace (`Im = 0`), nonnegativity, and
unit upper bound `Tr(Ψ(ρ)^3) ≤ 1` for every physical CPTP qubit channel `Ψ` and qubit state `ρ`. -/
theorem cptp_output_cubicTrace_props {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Ψ ρ) ∧
    (Matrix.trace ((Ψ ρ) ^ 3)).im = 0 ∧
    0 ≤ (Matrix.trace ((Ψ ρ) ^ 3)).re ∧
    (Matrix.trace ((Ψ ρ) ^ 3)).re ≤ 1 := by
  obtain ⟨m, K, hKraus, hTP⟩ := (isQubitCPTP_iff_hasQubitKrausCPTP Ψ).mp hΨ
  rcases hρ with ⟨_, hρpsd, hρtr⟩
  let σ : Matrix (Fin 2) (Fin 2) ℂ := Ψ ρ
  have hσpsd : σ.PosSemidef := by
    dsimp [σ]
    rw [hKraus ρ]
    exact Matrix.posSemidef_sum Finset.univ fun k _ => hρpsd.mul_mul_conjTranspose_same (K k)
  have hσtr : Matrix.trace σ = 1 := by
    dsimp [σ]
    rw [hKraus ρ, Matrix.trace_sum]
    have hcyc : ∀ k : Fin m,
        Matrix.trace (K k * ρ * (K k).conjTranspose) =
          Matrix.trace (((K k).conjTranspose * K k) * ρ) := by
      intro k
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, hTP, one_mul, hρtr]
  have htr3_nn := Complex.nonneg_iff.mp (hσpsd.pow 3).trace_nonneg
  have hdet : 0 ≤ (σ.det).re := (Complex.nonneg_iff.mp hσpsd.det_nonneg).1
  have hcube : Matrix.trace (σ ^ 3) = (Matrix.trace σ) ^ 3 - 3 * Matrix.trace σ * σ.det := by
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_apply, Matrix.trace_fin_two,
      Matrix.det_fin_two, Fin.sum_univ_two]
    ring
  have hre : (Matrix.trace (σ ^ 3)).re = 1 - 3 * (σ.det).re := by
    rw [hcube, hσtr]
    simp
  refine ⟨⟨hσpsd.isHermitian, hσpsd, hσtr⟩, htr3_nn.2.symm, htr3_nn.1, ?_⟩
  change (Matrix.trace (σ ^ 3)).re ≤ 1
  linarith

/-- Kernel-verified `BddAbove` of `outputCubicTraceSet Ψ` for CPTP `Ψ`
(eliminating unbounded-`sSup` junk values on `ℝ`). -/
theorem outputCubicTraceSet_bddAbove {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ) :
    BddAbove (outputCubicTraceSet Ψ) :=
  ⟨1, fun _ ⟨_, hρ, hx⟩ => hx ▸ (cptp_output_cubicTrace_props hΨ hρ).2.2.2⟩

theorem nu3Cubed_nonneg {Ψ : QubitMap} (hΨ : IsQubitCPTP Ψ) :
    0 ≤ nu3Cubed Ψ :=
  Real.sSup_nonneg fun _ ⟨_, hρ, hx⟩ => hx ▸ (cptp_output_cubicTrace_props hΨ hρ).2.2.1

/-- Kernel-verified equivalence between `x ≤ ν_3(Φ)^3 * ν_3(Ω)^3` (`sSup` form) and universal
upper-bound quantification over all single-qubit output cubic-trace upper bounds `(UΦ, UΩ)`. -/
theorem le_nu3Cubed_mul_iff_forall_upperBounds {Φ Ω : QubitMap}
    (hΦ : IsQubitCPTP Φ) (hΩ : IsQubitCPTP Ω) (x : ℝ) :
    x ≤ nu3Cubed Φ * nu3Cubed Ω ↔
      ∀ UΦ UΩ : ℝ,
        (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, IsDensityMatrix ρ → (Matrix.trace ((Φ ρ) ^ 3)).re ≤ UΦ) →
        (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, IsDensityMatrix ρ → (Matrix.trace ((Ω ρ) ^ 3)).re ≤ UΩ) →
        x ≤ UΦ * UΩ := by
  constructor
  · intro hx UΦ UΩ hUΦ hUΩ
    have hleΦ : nu3Cubed Φ ≤ UΦ :=
      csSup_le (outputCubicTraceSet_nonempty Φ) fun _ ⟨ρ, hρ, hy⟩ => hy ▸ hUΦ ρ hρ
    have hleΩ : nu3Cubed Ω ≤ UΩ :=
      csSup_le (outputCubicTraceSet_nonempty Ω) fun _ ⟨ρ, hρ, hy⟩ => hy ▸ hUΩ ρ hρ
    exact hx.trans (mul_le_mul hleΦ hleΩ (nu3Cubed_nonneg hΩ) ((nu3Cubed_nonneg hΦ).trans hleΦ))
  · intro hforall
    exact hforall (nu3Cubed Φ) (nu3Cubed Ω)
      (fun ρ hρ => le_csSup (outputCubicTraceSet_bddAbove hΦ) ⟨ρ, hρ, rfl⟩)
      (fun ρ hρ => le_csSup (outputCubicTraceSet_bddAbove hΩ) ⟨ρ, hρ, rfl⟩)

/-- Unrestricted physical CPTP two-qubit `p = 3` multiplicativity (covering both unital and
non-unital CPTP qubit channels `Φ, Ω`). -/
def UnrestrictedQubitP3Multiplicativity : Prop :=
  ∀ (Φ Ω : QubitMap),
    IsQubitCPTP Φ →
    IsQubitCPTP Ω →
    ∀ (ρAB : Matrix (Fin 4) (Fin 4) ℂ),
      IsDensityMatrix ρAB →
      (Matrix.trace ((tensorChannel Φ Ω ρAB) ^ 3)).im = 0 ∧
      (Matrix.trace ((tensorChannel Φ Ω ρAB) ^ 3)).re ≤ nu3Cubed Φ * nu3Cubed Ω

/-- Target conjecture (King–Ruskai 2001 / King–Koldan 2006 `p = 3 ∈ (2, 4)` open gap on the
physical two-qubit non-unital CPTP slice):
for all physical non-unital CPTP qubit channels `Φ, Ω : M_2(ℂ) →ₗ[ℂ] M_2(ℂ)`
(`Φ(I_2) ≠ I_2` and `Ω(I_2) ≠ I_2`) and all two-qubit density matrices `ρAB ∈ M_4(ℂ)`
(`ρAB = ρAB†`, `ρAB ≥ 0`, `Tr(ρAB) = 1`), `Tr(((Φ ⊗ Ω)(ρAB))^3)` has zero imaginary part and
satisfies `Tr(((Φ ⊗ Ω)(ρAB))^3) ≤ ν_3(Φ)^3 * ν_3(Ω)^3`. -/
def TargetStatement : Prop :=
  ∀ (Φ Ω : QubitMap),
    IsQubitCPTP Φ →
    IsQubitCPTP Ω →
    IsNonUnitalQubitMap Φ →
    IsNonUnitalQubitMap Ω →
    ∀ (ρAB : Matrix (Fin 4) (Fin 4) ℂ),
      IsDensityMatrix ρAB →
      (Matrix.trace ((tensorChannel Φ Ω ρAB) ^ 3)).im = 0 ∧
      (Matrix.trace ((tensorChannel Φ Ω ρAB) ^ 3)).re ≤ nu3Cubed Φ * nu3Cubed Ω

/-- Kernel-verified implication: unrestricted physical CPTP multiplicativity implies `TargetStatement`. -/
theorem unrestricted_implies_target :
    UnrestrictedQubitP3Multiplicativity → TargetStatement := by
  intro h Φ Ω hΦ hΩ _ _ ρAB hρ
  exact h Φ Ω hΦ hΩ ρAB hρ
