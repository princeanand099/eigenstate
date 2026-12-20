import ChallengeDefs

open scoped BigOperators Matrix ComplexConjugate

namespace StrongETHCircuits.DimerScars

/-! ## 1. Basic Inner Product, Norm, and Pauli Helpers -/

lemma innerProd_conj_symm {L : ℕ} (ψ φ : Config L → ℂ) :
    conj (innerProd ψ φ) = innerProd φ ψ := by
  simp only [innerProd, map_sum, map_mul, starRingEnd_self_apply]
  congr 1; ext s; ring

lemma innerProd_add_left {L : ℕ} (ψ₁ ψ₂ φ : Config L → ℂ) :
    innerProd (ψ₁ + ψ₂) φ = innerProd ψ₁ φ + innerProd ψ₂ φ := by
  simp only [innerProd, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma innerProd_add_right {L : ℕ} (ψ φ₁ φ₂ : Config L → ℂ) :
    innerProd ψ (φ₁ + φ₂) = innerProd ψ φ₁ + innerProd ψ φ₂ := by
  simp only [innerProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma innerProd_sub_left {L : ℕ} (ψ₁ ψ₂ φ : Config L → ℂ) :
    innerProd (ψ₁ - ψ₂) φ = innerProd ψ₁ φ - innerProd ψ₂ φ := by
  simp only [innerProd, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

lemma innerProd_sub_right {L : ℕ} (ψ φ₁ φ₂ : Config L → ℂ) :
    innerProd ψ (φ₁ - φ₂) = innerProd ψ φ₁ - innerProd ψ φ₂ := by
  simp only [innerProd, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma innerProd_smul_left {L : ℕ} (c : ℂ) (ψ φ : Config L → ℂ) :
    innerProd (c • ψ) φ = conj c * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  congr 1; ext s; ring

lemma innerProd_smul_right {L : ℕ} (c : ℂ) (ψ φ : Config L → ℂ) :
    innerProd ψ (c • φ) = c * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; ext s; ring

lemma innerProd_self_eq_vecNormSq {L : ℕ} (φ : Config L → ℂ) :
    innerProd φ φ = (vecNormSq φ : ℂ) := by
  simp only [innerProd, vecNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
  congr 1; ext s
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma vecNormSq_nonneg {L : ℕ} (φ : Config L → ℂ) : 0 ≤ vecNormSq φ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNormSq_eq_zero_iff {L : ℕ} (φ : Config L → ℂ) :
    vecNormSq φ = 0 ↔ φ = 0 := by
  constructor
  · intro h
    funext s
    have hmem : s ∈ Finset.univ := Finset.mem_univ s
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg ‖φ t‖)).mp h s hmem
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rintro rfl
    simp [vecNormSq]

lemma vecNormSq_smul {L : ℕ} (c : ℂ) (φ : Config L → ℂ) :
    vecNormSq (c • φ) = ‖c‖ ^ 2 * vecNormSq φ := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma vecNormSq_add_of_orth {L : ℕ} (ψ φ : Config L → ℂ) (h : innerProd ψ φ = 0) :
    vecNormSq (ψ + φ) = vecNormSq ψ + vecNormSq φ := by
  have h' : innerProd φ ψ = 0 := by rw [← innerProd_conj_symm, h, map_zero]
  have hc : ((vecNormSq (ψ + φ) : ℝ) : ℂ) = ((vecNormSq ψ + vecNormSq φ : ℝ) : ℂ) := by
    rw [← innerProd_self_eq_vecNormSq, innerProd_add_left, innerProd_add_right, innerProd_add_right,
      h, h', add_zero, zero_add, innerProd_self_eq_vecNormSq, innerProd_self_eq_vecNormSq]
    push_cast; ring
  exact_mod_cast hc

lemma innerProd_mulVec_conjTranspose {L : ℕ} (A : QubitOp L) (ψ φ : Config L → ℂ) :
    innerProd (A.mulVec ψ) φ = innerProd ψ (Aᴴ.mulVec φ) := by
  simp only [innerProd, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  congr 1; ext t; congr 1; ext s
  rw [Complex.star_def]; ring

lemma innerProd_unitary {L : ℕ} (U : QubitOp L) (hU : Uᴴ * U = 1) (ψ φ : Config L → ℂ) :
    innerProd (U.mulVec ψ) (U.mulVec φ) = innerProd ψ φ := by
  rw [innerProd_mulVec_conjTranspose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma expectVal_conj_unitary {L : ℕ} (U A : QubitOp L) (φ : Config L → ℂ) :
    expectVal (U.mulVec φ) A = expectVal φ (Uᴴ * A * U) := by
  simp only [expectVal, innerProd_mulVec_conjTranspose, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma innerProd_orth_of_unitary_eigenvecs {L : ℕ} (U : QubitOp L) (hU : Uᴴ * U = 1)
    {ψ φ : Config L → ℂ} {μ ν : ℂ}
    (hψ : U.mulVec ψ = μ • ψ) (hφ : U.mulVec φ = ν • φ) (hne : μ ≠ ν) (hμ : ‖μ‖ = 1) :
    innerProd ψ φ = 0 := by
  have h1 : innerProd (U.mulVec ψ) (U.mulVec φ) = innerProd ψ φ := innerProd_unitary U hU ψ φ
  rw [hψ, hφ, innerProd_smul_left, innerProd_smul_right] at h1
  have hμc : conj μ * μ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have h2 : (conj μ * ν - 1) * innerProd ψ φ = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with hsub | h0
  · exfalso
    apply hne
    have : μ * (conj μ * ν) = μ * 1 := by rw [sub_eq_zero.mp hsub]
    calc μ = μ * 1 := by ring
      _ = μ * (conj μ * ν) := this.symm
      _ = (conj μ * μ) * ν := by ring
      _ = ν := by rw [hμc, one_mul]
  · exact h0

lemma innerProd_comm_unitary_eigenvecs {L : ℕ} (U A : QubitOp L) (hU : Uᴴ * U = 1)
    (hcomm : A * U = U * A) {ψ φ : Config L → ℂ} {μ ν : ℂ}
    (hψ : U.mulVec ψ = μ • ψ) (hφ : U.mulVec φ = ν • φ) (hne : μ ≠ ν) (hμ : ‖μ‖ = 1) :
    innerProd ψ (A.mulVec φ) = 0 := by
  have hAφ : U.mulVec (A.mulVec φ) = ν • A.mulVec φ := by
    rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hφ, Matrix.mulVec_smul]
  exact innerProd_orth_of_unitary_eigenvecs U hU hψ hAφ hne hμ

lemma isNormalized_inv_sqrt_smul {L : ℕ} {v : Config L → ℂ} (hv : 0 < vecNormSq v) :
    isNormalized (((1 / Real.sqrt (vecNormSq v) : ℝ) : ℂ) • v) := by
  unfold isNormalized
  rw [vecNormSq_smul]
  have h1 : ‖((1 / Real.sqrt (vecNormSq v) : ℝ) : ℂ)‖ = 1 / Real.sqrt (vecNormSq v) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h1, div_pow, one_pow, Real.sq_sqrt (le_of_lt hv)]
  field_simp [ne_of_gt hv]

lemma expectVal_smul {L : ℕ} (c : ℂ) (φ : Config L → ℂ) (O : QubitOp L) :
    expectVal (c • φ) O = ((‖c‖ ^ 2 : ℝ) : ℂ) * expectVal φ O := by
  simp only [expectVal, Matrix.mulVec_smul, innerProd_smul_left, innerProd_smul_right]
  rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma expectVal_add {L : ℕ} (ψ φ : Config L → ℂ) (O : QubitOp L) :
    expectVal (ψ + φ) O = expectVal ψ O + innerProd ψ (O.mulVec φ) +
      innerProd φ (O.mulVec ψ) + expectVal φ O := by
  simp only [expectVal, Matrix.mulVec_add, innerProd_add_left, innerProd_add_right]
  ring

/-! ## 2. Pauli Identities and Single-Qubit Gates -/

lemma pauliI_isHermitian : pauliI.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, Matrix.conjTranspose_apply]

lemma pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

lemma pauliY_isHermitian : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

lemma pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

lemma twoSiteKron_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoSiteKron A B)ᴴ = twoSiteKron Aᴴ Bᴴ := by
  ext p q; simp [twoSiteKron, Matrix.conjTranspose_apply]

lemma twoSiteKron_isHermitian {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (twoSiteKron A B).IsHermitian := by
  rw [Matrix.IsHermitian, twoSiteKron_conjTranspose, hA.eq, hB.eq]

lemma twoSiteKron_trace (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoSiteKron A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, twoSiteKron, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma pauliX_trace : pauliX.trace = 0 := by simp [Matrix.trace, pauliX, Fin.sum_univ_two]
lemma pauliY_trace : pauliY.trace = 0 := by simp [Matrix.trace, pauliY, Fin.sum_univ_two]
lemma pauliZ_trace : pauliZ.trace = 0 := by simp [Matrix.trace, pauliZ, Fin.sum_univ_two]

lemma opNormLe_two_of_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (hsq : A * A = 1) :
    OpNormLe A 2 := by
  refine ⟨by norm_num, fun ψ => ?_⟩
  have h1 : (∑ s, ‖A.mulVec ψ s‖ ^ 2 : ℂ) = ∑ s, ‖ψ s‖ ^ 2 := by
    have hd : ∀ (v : α → ℂ), (∑ s, (‖v s‖ ^ 2 : ℂ)) = star v ⬝ᵥ v := by
      intro v; simp only [dotProduct, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Complex.ofReal_sum]
    rw [show (∑ s, ((‖ψ s‖ ^ 2 : ℝ) : ℂ)) = ∑ s, (‖ψ s‖ : ℂ) ^ 2 by simp]
    rw [hd, hd, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      show Aᴴ = A from hA.eq, hsq, Matrix.vecMul_one]
  have hr : ∑ s, ‖A.mulVec ψ s‖ ^ 2 = ∑ s, ‖ψ s‖ ^ 2 := by
    have := congr_arg Complex.re h1
    simpa only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using this
  rw [hr]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun (p : α) _ => sq_nonneg ‖ψ p‖]

lemma opNormLe_two_XX : OpNormLe (twoSiteKron pauliX pauliX) 2 := by
  refine opNormLe_two_of_sq_eq_one _ (twoSiteKron_isHermitian pauliX_isHermitian pauliX_isHermitian) ?_
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, twoSiteKron, pauliX, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma opNormLe_two_XY : OpNormLe (twoSiteKron pauliX pauliY) 2 := by
  refine opNormLe_two_of_sq_eq_one _ (twoSiteKron_isHermitian pauliX_isHermitian pauliY_isHermitian) ?_
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, twoSiteKron, pauliX, pauliY, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma opNormLe_two_ZZ : OpNormLe (twoSiteKron pauliZ pauliZ) 2 := by
  refine opNormLe_two_of_sq_eq_one _ (twoSiteKron_isHermitian pauliZ_isHermitian pauliZ_isHermitian) ?_
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, twoSiteKron, pauliZ, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma opNormLe_two_XX_sub_YY :
    OpNormLe (twoSiteKron pauliX pauliX - twoSiteKron pauliY pauliY) 2 := by
  refine ⟨by norm_num, fun ψ => ?_⟩
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    Matrix.sub_apply, twoSiteKron, pauliX, pauliY]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, mul_one, neg_mul, neg_neg, sub_self,
    zero_add, add_zero, Complex.I_mul_I]
  norm_num [norm_mul, mul_pow]
  nlinarith [sq_nonneg ‖ψ (0, 1)‖, sq_nonneg ‖ψ (1, 0)‖]

lemma opNormLe_two_XX_add_YY :
    OpNormLe (twoSiteKron pauliX pauliX + twoSiteKron pauliY pauliY) 2 := by
  refine ⟨by norm_num, fun ψ => ?_⟩
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    Matrix.add_apply, twoSiteKron, pauliX, pauliY]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, mul_one, neg_mul, neg_neg,
    zero_add, add_zero, Complex.I_mul_I]
  norm_num [norm_mul, mul_pow]
  nlinarith [sq_nonneg ‖ψ (0, 0)‖, sq_nonneg ‖ψ (1, 1)‖]

lemma fieldGate_add (h₁ h₂ : ℝ) : fieldGate (h₁ + h₂) = fieldGate h₁ * fieldGate h₂ := by
  ext i j
  have hc : (Real.cos (h₁ + h₂) : ℂ) =
      Real.cos h₁ * Real.cos h₂ - Real.sin h₁ * Real.sin h₂ := by
    exact_mod_cast Real.cos_add h₁ h₂
  have hs : (Real.sin (h₁ + h₂) : ℂ) =
      Real.sin h₁ * Real.cos h₂ + Real.cos h₁ * Real.sin h₂ := by
    exact_mod_cast Real.sin_add h₁ h₂
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, fieldGate, pauliI, pauliZ, Fin.sum_univ_two, hc, hs] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma fieldGate_zero : fieldGate 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fieldGate, pauliI, pauliZ]

lemma fieldGate_conjTranspose (h : ℝ) : (fieldGate h)ᴴ = fieldGate (-h) := by
  have hc : (starRingEnd ℂ) (Complex.cos (h : ℂ)) = Complex.cos (h : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hs : (starRingEnd ℂ) (Complex.sin (h : ℂ)) = Complex.sin (h : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, fieldGate, pauliI, pauliZ, sub_eq_add_neg, hc, hs]

lemma fieldGate_unitary (h : ℝ) : fieldGate h ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, fieldGate_conjTranspose,
    ← fieldGate_add, neg_add_cancel, fieldGate_zero]

lemma kickGate_add' (b₁ b₂ : ℝ) : kickGate (b₁ + b₂) = kickGate b₁ * kickGate b₂ := by
  ext i j
  have hc : (Real.cos (b₁ + b₂) : ℂ) =
      Real.cos b₁ * Real.cos b₂ - Real.sin b₁ * Real.sin b₂ := by
    exact_mod_cast Real.cos_add b₁ b₂
  have hs : (Real.sin (b₁ + b₂) : ℂ) =
      Real.sin b₁ * Real.cos b₂ + Real.cos b₁ * Real.sin b₂ := by
    exact_mod_cast Real.sin_add b₁ b₂
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, kickGate, pauliI, pauliX, Fin.sum_univ_two, hc, hs] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma kickGate_zero' : kickGate 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kickGate, pauliI, pauliX]

lemma kickGate_conjTranspose' (b : ℝ) : (kickGate b)ᴴ = kickGate (-b) := by
  have hc : (starRingEnd ℂ) (Complex.cos (b : ℂ)) = Complex.cos (b : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hs : (starRingEnd ℂ) (Complex.sin (b : ℂ)) = Complex.sin (b : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, kickGate, pauliI, pauliX, sub_eq_add_neg, hc, hs]

lemma kickGate_unitary (b : ℝ) : kickGate b ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, kickGate_conjTranspose',
    ← kickGate_add', neg_add_cancel, kickGate_zero']

lemma kickGate_add (b₁ b₂ : ℝ) : kickGate (b₁ + b₂) = kickGate b₁ * kickGate b₂ := by
  ext i j
  have hc : (Real.cos (b₁ + b₂) : ℂ) =
      Real.cos b₁ * Real.cos b₂ - Real.sin b₁ * Real.sin b₂ := by
    exact_mod_cast Real.cos_add b₁ b₂
  have hs : (Real.sin (b₁ + b₂) : ℂ) =
      Real.sin b₁ * Real.cos b₂ + Real.cos b₁ * Real.sin b₂ := by
    exact_mod_cast Real.sin_add b₁ b₂
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, kickGate, pauliI, pauliX, Fin.sum_univ_two, hc, hs] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma kickGate_neg_mul_Z (b : ℝ) : pauliZ * kickGate b * pauliZ = kickGate (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, kickGate, pauliI, pauliX, pauliZ, Fin.sum_univ_two]

/-! ## 3. Shift Operator, Tensor Power, and Ising Layer Properties -/

def prevSite (L : ℕ) (j : Fin L) : Fin L :=
  ⟨(j.val + L - 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0)⟩

lemma nextSite_prevSite (L : ℕ) (j : Fin L) : nextSite L (prevSite L j) = j := by
  apply Fin.ext
  have hj := j.isLt
  simp only [nextSite, prevSite]
  by_cases h0 : j.val = 0
  · simp only [h0, zero_add]
    have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show L - 1 + 1 = L by omega, Nat.mod_self]
  · have h1 : j.val + L - 1 = (j.val - 1) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show j.val - 1 < L by omega),
      show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]

lemma prevSite_nextSite (L : ℕ) (j : Fin L) : prevSite L (nextSite L j) = j := by
  apply Fin.ext
  have hj := j.isLt
  simp only [nextSite, prevSite]
  by_cases hlast : j.val + 1 = L
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have hlt : j.val + 1 < L := by omega
    rw [Nat.mod_eq_of_lt hlt, show j.val + 1 + L - 1 = j.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]

def shiftEquiv (L : ℕ) : Fin L ≃ Fin L where
  toFun := nextSite L
  invFun := prevSite L
  left_inv := prevSite_nextSite L
  right_inv := nextSite_prevSite L

def shiftConfig (L : ℕ) (s : Config L) : Config L := fun j => s (nextSite L j)

def shiftConfigEquiv (L : ℕ) : Config L ≃ Config L where
  toFun := shiftConfig L
  invFun := fun s j => s (prevSite L j)
  left_inv := fun s => by funext j; simp [shiftConfig, nextSite_prevSite]
  right_inv := fun s => by funext j; simp [shiftConfig, prevSite_nextSite]

lemma shiftOp_mulVec {L : ℕ} (φ : Config L → ℂ) (s : Config L) :
    (shiftOp L).mulVec φ s = φ (shiftConfig L s) := by
  simp only [Matrix.mulVec, dotProduct, shiftOp]
  have h : ∀ t : Config L, (∀ j : Fin L, t j = s (nextSite L j)) ↔ t = shiftConfig L s :=
    fun t => ⟨fun ht => funext ht, fun ht j => congr_fun ht j⟩
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma shiftOp_conjTranspose_mulVec {L : ℕ} (φ : Config L → ℂ) (s : Config L) :
    (shiftOp L)ᴴ.mulVec φ s = φ (fun j => s (prevSite L j)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, shiftOp]
  have h : ∀ t : Config L, (∀ j : Fin L, s j = t (nextSite L j)) ↔ t = fun j => s (prevSite L j) := by
    intro t
    constructor
    · intro ht; funext j; simpa [nextSite_prevSite] using (ht (prevSite L j)).symm
    · rintro rfl j; simp [prevSite_nextSite]
  simp only [h, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma shiftOp_unitary (L : ℕ) : (shiftOp L)ᴴ * shiftOp L = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro t; funext s
  rw [← Matrix.mulVec_mulVec, shiftOp_conjTranspose_mulVec, shiftOp_mulVec, Matrix.one_mulVec]
  exact congr_arg (Pi.single t 1) (funext fun j => by simp [shiftConfig, prevSite_nextSite])

lemma shiftOp_mul_conjTranspose (L : ℕ) : shiftOp L * (shiftOp L)ᴴ = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro t; funext s
  rw [← Matrix.mulVec_mulVec, shiftOp_mulVec, shiftOp_conjTranspose_mulVec, Matrix.one_mulVec]
  exact congr_arg (Pi.single t 1) (funext fun j => by simp [shiftConfig, nextSite_prevSite])

lemma tensorPow_mul (L : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPow L (A * B) = tensorPow L A * tensorPow L B := by
  ext s t
  simp only [tensorPow, Matrix.mul_apply]
  trans ∑ u : Config L, ∏ j : Fin L, A (s j) (u j) * B (u j) (t j)
  · rw [Fintype.prod_sum]
  · congr 1; ext u; rw [Finset.prod_mul_distrib]

lemma tensorPow_one (L : ℕ) : tensorPow L 1 = 1 := by
  ext s t
  simp only [tensorPow, Matrix.one_apply]
  by_cases h : s = t
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

lemma tensorPow_conjTranspose (L : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorPow L V)ᴴ = tensorPow L Vᴴ := by
  ext s t; simp [tensorPow, Matrix.conjTranspose_apply]

lemma tensorPow_unitary (L : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (tensorPow L V)ᴴ * tensorPow L V = 1 := by
  have hV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [tensorPow_conjTranspose, ← tensorPow_mul, hV', tensorPow_one]

lemma tensorPow_mul_conjTranspose (L : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    tensorPow L V * (tensorPow L V)ᴴ = 1 := by
  have hV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  rw [tensorPow_conjTranspose, ← tensorPow_mul, hV', tensorPow_one]

lemma shiftOp_comm_tensorPow (L : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    shiftOp L * tensorPow L V = tensorPow L V * shiftOp L := by
  apply Matrix.ext_of_mulVec_single
  intro u; funext s
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, shiftOp_mulVec]
  change ∑ t : Config L, tensorPow L V (shiftConfig L s) t * (Pi.single u (1 : ℂ) : Config L → ℂ) t =
    ∑ t : Config L, tensorPow L V s t * (shiftOp L).mulVec (Pi.single u (1 : ℂ)) t
  simp_rw [shiftOp_mulVec]
  refine (Equiv.sum_comp (shiftConfigEquiv L)
    (fun t => tensorPow L V (shiftConfig L s) t * (Pi.single u (1 : ℂ) : Config L → ℂ) t)).symm.trans ?_
  congr 1; ext t
  simp only [tensorPow, shiftConfigEquiv, Equiv.coe_fn_mk, shiftConfig]
  congr 1
  exact Equiv.prod_comp (shiftEquiv L) (fun j => V (s j) (t j))

lemma isingDLayer_mulVec {L : ℕ} (φ : Config L → ℂ) (s : Config L) :
    (isingDLayer L).mulVec φ s =
      (∏ j : Fin L, Complex.exp (-Complex.I * (Real.pi / 4) *
        (zSign (s j) * zSign (s (nextSite L j))))) * φ s := by
  simp [Matrix.mulVec, dotProduct, isingDLayer]

lemma isingDLayer_unitary (L : ℕ) : (isingDLayer L)ᴴ * isingDLayer L = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isingDLayer, Matrix.one_apply]
  by_cases h : s = t
  · subst h
    simp only [ite_true, apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have harg : conj (-Complex.I * (Real.pi / 4 : ℂ) * (zSign (s j) * zSign (s (nextSite L j)) : ℂ)) +
        -Complex.I * (Real.pi / 4 : ℂ) * (zSign (s j) * zSign (s (nextSite L j)) : ℂ) = 0 := by
      simp [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat]
    rw [harg, Complex.exp_zero]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = s
    · subst hk; simp [h]
    · simp [hk]

lemma isingDLayer_mul_conjTranspose (L : ℕ) : isingDLayer L * (isingDLayer L)ᴴ = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isingDLayer, Matrix.one_apply]
  by_cases h : s = t
  · subst h
    simp only [ite_true, apply_ite star, star_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have harg : -Complex.I * (Real.pi / 4 : ℂ) * (zSign (s j) * zSign (s (nextSite L j)) : ℂ) +
        conj (-Complex.I * (Real.pi / 4 : ℂ) * (zSign (s j) * zSign (s (nextSite L j)) : ℂ)) = 0 := by
      simp [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat]
    rw [harg, Complex.exp_zero]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : s = k
    · subst hk; simp [Ne.symm h]
    · simp [hk]

lemma shiftOp_comm_isingDLayer (L : ℕ) :
    shiftOp L * isingDLayer L = isingDLayer L * shiftOp L := by
  apply Matrix.ext_of_mulVec_single
  intro u; funext s
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, shiftOp_mulVec, isingDLayer_mulVec,
    isingDLayer_mulVec, shiftOp_mulVec]
  congr 1
  exact Equiv.prod_comp (shiftEquiv L) (fun j =>
    Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j)))))

lemma circuitUbh_unitary (L : ℕ) (b h : ℝ) :
    (circuitUbh L b h)ᴴ * circuitUbh L b h = 1 := by
  unfold circuitUbh
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tensorPow L (kickGate b))ᴴ,
    tensorPow_unitary L (kickGate b) (kickGate_unitary b), Matrix.one_mul,
    ← Matrix.mul_assoc (isingDLayer L)ᴴ,
    isingDLayer_unitary L, Matrix.one_mul,
    tensorPow_unitary L (fieldGate h) (fieldGate_unitary h)]

lemma shiftOp_comm_circuitUbh (L : ℕ) (b h : ℝ) :
    shiftOp L * circuitUbh L b h = circuitUbh L b h * shiftOp L := by
  unfold circuitUbh
  calc shiftOp L * (tensorPow L (kickGate b) * isingDLayer L * tensorPow L (fieldGate h))
      = (shiftOp L * tensorPow L (kickGate b)) * isingDLayer L * tensorPow L (fieldGate h) := by
          simp only [Matrix.mul_assoc]
    _ = (tensorPow L (kickGate b) * shiftOp L) * isingDLayer L * tensorPow L (fieldGate h) := by
          rw [shiftOp_comm_tensorPow]
    _ = tensorPow L (kickGate b) * (shiftOp L * isingDLayer L) * tensorPow L (fieldGate h) := by
          simp only [Matrix.mul_assoc]
    _ = tensorPow L (kickGate b) * (isingDLayer L * shiftOp L) * tensorPow L (fieldGate h) := by
          rw [shiftOp_comm_isingDLayer]
    _ = tensorPow L (kickGate b) * isingDLayer L * (shiftOp L * tensorPow L (fieldGate h)) := by
          simp only [Matrix.mul_assoc]
    _ = tensorPow L (kickGate b) * isingDLayer L * (tensorPow L (fieldGate h) * shiftOp L) := by
          rw [shiftOp_comm_tensorPow]
    _ = tensorPow L (kickGate b) * isingDLayer L * tensorPow L (fieldGate h) * shiftOp L := by
          simp only [Matrix.mul_assoc]

lemma shiftOp_comm_embedTwoSite {L : ℕ} (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (j k : Fin L) :
    shiftOp L * embedTwoSite L O j k =
      embedTwoSite L O (nextSite L j) (nextSite L k) * shiftOp L := by
  apply Matrix.ext_of_mulVec_single
  intro u; funext s
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, shiftOp_mulVec]
  change ∑ t : Config L, embedTwoSite L O j k (shiftConfig L s) t * (Pi.single u (1 : ℂ) : Config L → ℂ) t =
    ∑ t : Config L, embedTwoSite L O (nextSite L j) (nextSite L k) s t *
      (shiftOp L).mulVec (Pi.single u (1 : ℂ)) t
  simp_rw [shiftOp_mulVec]
  refine (Equiv.sum_comp (shiftConfigEquiv L)
    (fun t => embedTwoSite L O j k (shiftConfig L s) t * (Pi.single u (1 : ℂ) : Config L → ℂ) t)).symm.trans ?_
  congr 1; ext t
  congr 1
  simp only [embedTwoSite, shiftConfigEquiv, Equiv.coe_fn_mk, shiftConfig]
  have hiff : (∀ m : Fin L, m ≠ j → m ≠ k → s (nextSite L m) = t (nextSite L m)) ↔
      (∀ m : Fin L, m ≠ nextSite L j → m ≠ nextSite L k → s m = t m) := by
    constructor
    · intro h m h1 h2
      have hm1 : prevSite L m ≠ j := fun heq => h1 (by rw [← heq, nextSite_prevSite])
      have hm2 : prevSite L m ≠ k := fun heq => h2 (by rw [← heq, nextSite_prevSite])
      simpa [nextSite_prevSite] using h (prevSite L m) hm1 hm2
    · intro h m h1 h2
      exact h (nextSite L m)
        (fun heq => h1 (by simpa [prevSite_nextSite] using congr_arg (prevSite L) heq))
        (fun heq => h2 (by simpa [prevSite_nextSite] using congr_arg (prevSite L) heq))
  have hite : ∀ (p q : Prop) [Decidable p] [Decidable q] (a : ℂ),
      (p ↔ q) → (if p then a else 0) = (if q then a else 0) := by
    intro p q _ _ a hpq; split_ifs <;> tauto
  exact hite _ _ _ hiff

/-! ## 4. Four-Vector Joint Eigenvector Extraction (`cor:scar`) -/

noncomputable def bondAvg (L : ℕ) (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : QubitOp L :=
  ((1 / (L : ℝ) : ℝ) : ℂ) • ∑ j : Fin L, embedTwoSite L O j (nextSite L j)

lemma embedTwoSite_conjTranspose {L : ℕ} (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (j k : Fin L) : (embedTwoSite L O j k)ᴴ = embedTwoSite L Oᴴ j k := by
  ext s t
  simp only [Matrix.conjTranspose_apply, embedTwoSite]
  have hiff : (∀ m : Fin L, m ≠ j → m ≠ k → t m = s m) ↔
      (∀ m : Fin L, m ≠ j → m ≠ k → s m = t m) :=
    ⟨fun h m h1 h2 => (h m h1 h2).symm, fun h m h1 h2 => (h m h1 h2).symm⟩
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · simp

lemma bondAvg_isHermitian (L : ℕ) {O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hO : O.IsHermitian) : (bondAvg L O).IsHermitian := by
  rw [Matrix.IsHermitian, bondAvg, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [embedTwoSite_conjTranspose, hO.eq, Complex.star_def, Complex.conj_ofReal]

lemma shiftOp_comm_bondAvg (L : ℕ) (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    shiftOp L * bondAvg L O = bondAvg L O * shiftOp L := by
  simp only [bondAvg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    shiftOp_comm_embedTwoSite]
  congr 1
  exact Equiv.sum_comp (shiftEquiv L) (fun j => embedTwoSite L O j (nextSite L j) * shiftOp L)

lemma expectVal_embedTwoSite_eq_bondAvg_of_shift_eigenvec {L : ℕ} (hL : 0 < L)
    (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) {φ : Config L → ℂ} {ν : ℂ}
    (hφ : (shiftOp L).mulVec φ = ν • φ) (hν : ‖ν‖ = 1) :
    expectVal φ (embedTwoSite L O ⟨0, hL⟩ (nextSite L ⟨0, hL⟩)) = expectVal φ (bondAvg L O) := by
  have hstep : ∀ j : Fin L,
      expectVal φ (embedTwoSite L O (nextSite L j) (nextSite L (nextSite L j))) =
      expectVal φ (embedTwoSite L O j (nextSite L j)) := by
    intro j
    have h1 := expectVal_conj_unitary (shiftOp L)
      (embedTwoSite L O (nextSite L j) (nextSite L (nextSite L j))) φ
    rw [hφ, expectVal_smul, hν] at h1; norm_num at h1
    have h2 : (shiftOp L)ᴴ * embedTwoSite L O (nextSite L j) (nextSite L (nextSite L j)) * shiftOp L =
        embedTwoSite L O j (nextSite L j) := by
      rw [Matrix.mul_assoc, ← shiftOp_comm_embedTwoSite, ← Matrix.mul_assoc, shiftOp_unitary,
        Matrix.one_mul]
    rw [h2] at h1; exact h1
  have hall : ∀ n : ℕ, ∀ j : Fin L,
      expectVal φ (embedTwoSite L O ((shiftEquiv L)^[n] j)
        (nextSite L ((shiftEquiv L)^[n] j))) =
      expectVal φ (embedTwoSite L O j (nextSite L j)) := by
    intro n; induction n with
    | zero => intro j; rfl
    | succ n ih =>
      intro j
      rw [Function.iterate_succ_apply', ← ih j]
      exact hstep ((shiftEquiv L)^[n] j)
  have hiter : ∀ k : ℕ, ((shiftEquiv L)^[k] ⟨0, hL⟩).val = k % L := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change (((shiftEquiv L)^[k] ⟨0, hL⟩).val + 1) % L = (k + 1) % L
      rw [ih, Nat.mod_add_mod]
  have hconst : ∀ j : Fin L,
      expectVal φ (embedTwoSite L O j (nextSite L j)) =
      expectVal φ (embedTwoSite L O ⟨0, hL⟩ (nextSite L ⟨0, hL⟩)) := by
    intro j
    have h0 := hall j.val ⟨0, hL⟩
    have heq : (shiftEquiv L)^[j.val] ⟨0, hL⟩ = j := by
      apply Fin.ext; rw [hiter, Nat.mod_eq_of_lt j.isLt]
    rw [heq] at h0; exact h0
  have hsum_inner : ∀ (s : Finset (Fin L)) (f : Fin L → Config L → ℂ),
      innerProd φ (∑ j ∈ s, f j) = ∑ j ∈ s, innerProd φ (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [innerProd]
    | insert a s ha ih => simp [Finset.sum_insert ha, innerProd_add_right, ih]
  unfold expectVal bondAvg
  rw [Matrix.smul_mulVec, innerProd_smul_right, Matrix.sum_mulVec, hsum_inner]
  have hsum : ∑ j : Fin L, innerProd φ ((embedTwoSite L O j (nextSite L j)).mulVec φ) =
      (L : ℂ) * innerProd φ ((embedTwoSite L O ⟨0, hL⟩ (nextSite L ⟨0, hL⟩)).mulVec φ) := by
    have : ∀ j : Fin L, innerProd φ ((embedTwoSite L O j (nextSite L j)).mulVec φ) =
        innerProd φ ((embedTwoSite L O ⟨0, hL⟩ (nextSite L ⟨0, hL⟩)).mulVec φ) := hconst
    simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, ← mul_assoc]
  have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hL)
  push_cast; field_simp [hLne]


end StrongETHCircuits.DimerScars
