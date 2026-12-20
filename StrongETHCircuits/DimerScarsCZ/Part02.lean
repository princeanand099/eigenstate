import ChallengeDefs
import StrongETHCircuits.DimerScarsCZ.Part01

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.DimerScars
theorem exists_jointEigenvec_of_period_two {L : ℕ} (hL : 0 < L)
    (U : QubitOp L) (hU : Uᴴ * U = 1) (hUS : U * shiftOp L = shiftOp L * U)
    (ψ : Config L → ℂ) (hψ_norm : isNormalized ψ)
    (hS2 : (shiftOp L).mulVec ((shiftOp L).mulVec ψ) = ψ)
    (c : ℂ) (hc_norm : ‖c‖ = 1) (hU2 : U.mulVec (U.mulVec ψ) = c • ψ)
    (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (b : ℝ) (hb : b ≤ ‖((1 / 2 : ℂ) * (expectVal ψ (bondAvg L O) +
      expectVal (U.mulVec ψ) (bondAvg L O)))‖) :
    ∃ φ : Config L → ℂ,
      isJointEigenvec U (shiftOp L) φ ∧
      b ≤ ‖expectVal φ (embedTwoSite L O ⟨0, hL⟩ (nextSite L ⟨0, hL⟩))‖ := by
  let S := shiftOp L
  have hS : Sᴴ * S = 1 := shiftOp_unitary L
  -- Choose square root lam of c with ‖lam‖ = 1
  let lam : ℂ := Complex.exp ((c.arg / 2 : ℝ) * Complex.I)
  have hlam_norm : ‖lam‖ = 1 := Complex.norm_exp_ofReal_mul_I (c.arg / 2)
  have hlam_sq : lam ^ 2 = c := by
    calc lam ^ 2 = Complex.exp ((c.arg / 2 : ℝ) * Complex.I + (c.arg / 2 : ℝ) * Complex.I) := by
          rw [sq, ← Complex.exp_add]
      _ = Complex.exp (c.arg * Complex.I) := by congr 1; push_cast; ring
      _ = (‖c‖ : ℂ) * Complex.exp (c.arg * Complex.I) := by rw [hc_norm, Complex.ofReal_one, one_mul]
      _ = c := Complex.norm_mul_exp_arg_mul_I c
  have hlam_ne : lam ≠ 0 := by intro h; simp [h] at hlam_norm
  have hlam_neg_ne : lam ≠ -lam := by
    intro h; apply hlam_ne; linear_combination h / 2
  -- Define ψ+ and ψ-
  let ψp : Config L → ℂ := (1 / 2 : ℂ) • (ψ + lam⁻¹ • U.mulVec ψ)
  let ψm : Config L → ℂ := (1 / 2 : ℂ) • (ψ - lam⁻¹ • U.mulVec ψ)
  have hψ_split : ψp + ψm = ψ := by
    funext s; simp only [ψp, ψm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hU_ψp : U.mulVec ψp = lam • ψp := by
    funext s
    simp only [ψp, Matrix.mulVec_smul, Matrix.mulVec_add, hU2, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    rw [← hlam_sq]; field_simp [hlam_ne]; ring
  have hU_ψm : U.mulVec ψm = (-lam) • ψm := by
    funext s
    simp only [ψm, Matrix.mulVec_smul, Matrix.mulVec_sub, hU2, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    rw [← hlam_sq]; field_simp [hlam_ne]; ring
  -- Define the four joint eigenvectors
  let v : Bool → Bool → Config L → ℂ := fun su ss =>
    let w := if su then ψp else ψm
    (1 / 2 : ℂ) • (w + (if ss then (1 : ℂ) else -1) • S.mulVec w)
  have hv_U : ∀ su ss, U.mulVec (v su ss) = (if su then lam else -lam) • v su ss := by
    intro su ss
    have hUSv : ∀ w, U.mulVec (S.mulVec w) = S.mulVec (U.mulVec w) := fun w => by
      rw [Matrix.mulVec_mulVec, hUS, ← Matrix.mulVec_mulVec]
    cases su
    · funext s
      simp only [v, Bool.false_eq_true, ite_false, Matrix.mulVec_smul, Matrix.mulVec_add,
        hUSv, hU_ψm, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    · funext s
      simp only [v, ite_true, Matrix.mulVec_smul, Matrix.mulVec_add,
        hUSv, hU_ψp, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hv_S : ∀ su ss, S.mulVec (v su ss) = (if ss then (1 : ℂ) else -1) • v su ss := by
    intro su ss
    have hSU2 : S.mulVec (S.mulVec (U.mulVec ψ)) = U.mulVec ψ := by
      have hcomm2 : S * S * U = U * (S * S) := by
        rw [Matrix.mul_assoc, ← hUS, ← Matrix.mul_assoc, ← hUS, Matrix.mul_assoc]
      calc S.mulVec (S.mulVec (U.mulVec ψ))
          = (S * (S * U)).mulVec ψ := by simp only [Matrix.mulVec_mulVec]
        _ = (S * S * U).mulVec ψ := by rw [← Matrix.mul_assoc]
        _ = (U * (S * S)).mulVec ψ := by rw [hcomm2]
        _ = U.mulVec (S.mulVec (S.mulVec ψ)) := by simp only [Matrix.mulVec_mulVec]
        _ = U.mulVec ψ := by rw [hS2]
    have hw2 : S.mulVec (S.mulVec (if su then ψp else ψm)) = (if su then ψp else ψm) := by
      cases su <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, ψm, ψp, Matrix.mulVec_smul,
          Matrix.mulVec_sub, Matrix.mulVec_add, hSU2, show S.mulVec (S.mulVec ψ) = ψ from hS2]
    cases ss
    · funext s
      simp only [v, Bool.false_eq_true, ite_false, Matrix.mulVec_smul, Matrix.mulVec_add, hw2,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    · funext s
      simp only [v, ite_true, Matrix.mulVec_smul, Matrix.mulVec_add, hw2,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hv_sum_S : ∀ su, v su true + v su false = (if su then ψp else ψm) := by
    intro su; funext s
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_true, Bool.false_eq_true, ite_false]; ring
  have hv_sum : (v true true + v true false) + (v false true + v false false) = ψ := by
    rw [hv_sum_S true, hv_sum_S false]; exact hψ_split
  -- Orthogonality of norms
  have hnorm_sum :
      vecNormSq (v true true) + vecNormSq (v true false) +
      vecNormSq (v false true) + vecNormSq (v false false) = 1 := by
    have h1 := innerProd_orth_of_unitary_eigenvecs S hS (hv_S true true) (hv_S true false)
      (by norm_num) (by simp)
    have h2 := innerProd_orth_of_unitary_eigenvecs S hS (hv_S false true) (hv_S false false)
      (by norm_num) (by simp)
    have h3 : innerProd (v true true + v true false) (v false true + v false false) = 0 := by
      rw [hv_sum_S true, hv_sum_S false]
      exact innerProd_orth_of_unitary_eigenvecs U hU hU_ψp hU_ψm hlam_neg_ne hlam_norm
    calc vecNormSq (v true true) + vecNormSq (v true false) +
          vecNormSq (v false true) + vecNormSq (v false false)
        = (vecNormSq (v true true) + vecNormSq (v true false)) +
          (vecNormSq (v false true) + vecNormSq (v false false)) := by ring
      _ = vecNormSq (v true true + v true false) +
          vecNormSq (v false true + v false false) := by
            rw [← vecNormSq_add_of_orth _ _ h1, ← vecNormSq_add_of_orth _ _ h2]
      _ = vecNormSq ((v true true + v true false) + (v false true + v false false)) := by
            rw [← vecNormSq_add_of_orth _ _ h3]
      _ = vecNormSq ψ := by rw [hv_sum]
      _ = 1 := hψ_norm
  -- Averaged operator Abar = (1/2) (A + Uᴴ A U)
  let A := bondAvg L O
  let Abar : QubitOp L := (1 / 2 : ℂ) • (A + Uᴴ * A * U)
  have hA_comm_S : A * S = S * A := (shiftOp_comm_bondAvg L O).symm
  have hU_mul_Uh : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hAbar_comm_S : Abar * S = S * Abar := by
    simp only [Abar, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hA_comm_S]
    congr 1; congr 1
    have hUHS : Uᴴ * S = S * Uᴴ := by
      have h1 : Uᴴ * (U * S) * Uᴴ = Uᴴ * (S * U) * Uᴴ := by rw [hUS]
      simp only [Matrix.mul_assoc] at h1
      rw [hU_mul_Uh, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul] at h1
      exact h1.symm
    calc Uᴴ * A * U * S = Uᴴ * A * (U * S) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * A * (S * U) := by rw [hUS]
      _ = Uᴴ * (A * S) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (S * A) * U := by rw [hA_comm_S]
      _ = (Uᴴ * S) * A * U := by simp only [Matrix.mul_assoc]
      _ = (S * Uᴴ) * A * U := by rw [hUHS]
      _ = S * (Uᴴ * A * U) := by simp only [Matrix.mul_assoc]
  have hcross_pm : innerProd ψp (Abar.mulVec ψm) = 0 := by
    simp only [Abar, Matrix.smul_mulVec, innerProd_smul_right, Matrix.add_mulVec, innerProd_add_right]
    have h2 : innerProd ψp ((Uᴴ * A * U).mulVec ψm) = -innerProd ψp (A.mulVec ψm) := by
      calc innerProd ψp ((Uᴴ * A * U).mulVec ψm)
          = innerProd ψp (Uᴴ.mulVec (A.mulVec (U.mulVec ψm))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = innerProd (U.mulVec ψp) (A.mulVec (U.mulVec ψm)) :=
              (innerProd_mulVec_conjTranspose U ψp _).symm
        _ = conj lam * (-lam) * innerProd ψp (A.mulVec ψm) := by
              rw [hU_ψp, hU_ψm, Matrix.mulVec_smul, innerProd_smul_left, innerProd_smul_right]; ring
        _ = -innerProd ψp (A.mulVec ψm) := by
              have hlamc : conj lam * lam = 1 := by
                rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]; norm_num
              linear_combination -hlamc * innerProd ψp (A.mulVec ψm)
    rw [h2]; ring
  have hcross_mp : innerProd ψm (Abar.mulVec ψp) = 0 := by
    simp only [Abar, Matrix.smul_mulVec, innerProd_smul_right, Matrix.add_mulVec, innerProd_add_right]
    have h2 : innerProd ψm ((Uᴴ * A * U).mulVec ψp) = -innerProd ψm (A.mulVec ψp) := by
      calc innerProd ψm ((Uᴴ * A * U).mulVec ψp)
          = innerProd ψm (Uᴴ.mulVec (A.mulVec (U.mulVec ψp))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = innerProd (U.mulVec ψm) (A.mulVec (U.mulVec ψp)) :=
              (innerProd_mulVec_conjTranspose U ψm _).symm
        _ = conj (-lam) * lam * innerProd ψm (A.mulVec ψp) := by
              rw [hU_ψm, hU_ψp, Matrix.mulVec_smul, innerProd_smul_left, innerProd_smul_right]; ring
        _ = -innerProd ψm (A.mulVec ψp) := by
              have hlamc : conj lam * lam = 1 := by
                rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]; norm_num
              rw [map_neg]; linear_combination -hlamc * innerProd ψm (A.mulVec ψp)
    rw [h2]; ring
  have hcross_S : ∀ su, innerProd (v su true) (Abar.mulVec (v su false)) = 0 ∧
      innerProd (v su false) (Abar.mulVec (v su true)) = 0 := by
    intro su
    exact ⟨innerProd_comm_unitary_eigenvecs S Abar hS hAbar_comm_S (hv_S su true) (hv_S su false)
        (by norm_num) (by simp),
      innerProd_comm_unitary_eigenvecs S Abar hS hAbar_comm_S (hv_S su false) (hv_S su true)
        (by norm_num) (by simp)⟩
  have hdiag_eq : ∀ su ss, expectVal (v su ss) Abar = expectVal (v su ss) A := by
    intro su ss
    simp only [expectVal, Abar, Matrix.smul_mulVec, innerProd_smul_right, Matrix.add_mulVec,
      innerProd_add_right]
    have h2 : innerProd (v su ss) ((Uᴴ * A * U).mulVec (v su ss)) =
        innerProd (v su ss) (A.mulVec (v su ss)) := by
      have := expectVal_conj_unitary U A (v su ss)
      rw [hv_U, expectVal_smul] at this
      have hn : ‖if su then lam else -lam‖ = 1 := by cases su <;> simp [hlam_norm]
      rw [hn] at this; norm_num at this
      exact this.symm
    rw [h2]; ring
  have hsum_exp :
      expectVal (v true true) A + expectVal (v true false) A +
      expectVal (v false true) A + expectVal (v false false) A =
      (1 / 2 : ℂ) * (expectVal ψ A + expectVal (U.mulVec ψ) A) := by
    have hRHS : expectVal ψ Abar = (1 / 2 : ℂ) * (expectVal ψ A + expectVal (U.mulVec ψ) A) := by
      simp only [expectVal, Abar, Matrix.smul_mulVec, innerProd_smul_right, Matrix.add_mulVec,
        innerProd_add_right]
      congr 1; congr 1
      have := expectVal_conj_unitary U A ψ
      simpa [expectVal] using this.symm
    rw [← hRHS, ← hv_sum, expectVal_add]
    have hcp : innerProd (v true true + v true false) (Abar.mulVec (v false true + v false false)) = 0 := by
      rw [hv_sum_S true, hv_sum_S false]; exact hcross_pm
    have hcm : innerProd (v false true + v false false) (Abar.mulVec (v true true + v true false)) = 0 := by
      rw [hv_sum_S true, hv_sum_S false]; exact hcross_mp
    rw [hcp, hcm, add_zero, add_zero,
      expectVal_add, (hcross_S true).1, (hcross_S true).2, add_zero, add_zero,
      expectVal_add, (hcross_S false).1, (hcross_S false).2, add_zero, add_zero,
      hdiag_eq, hdiag_eq, hdiag_eq, hdiag_eq]
    ring
  -- Pigeonhole over the four vectors
  by_contra hnot
  push Not at hnot
  have hlt : ∀ su ss, ‖expectVal (v su ss) A‖ < b * vecNormSq (v su ss) ∨ vecNormSq (v su ss) = 0 := by
    intro su ss
    by_cases hz : vecNormSq (v su ss) = 0
    · exact Or.inr hz
    · apply Or.inl
      have hpos : 0 < vecNormSq (v su ss) := lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm hz)
      have hnsq : ‖((1 / Real.sqrt (vecNormSq (v su ss)) : ℝ) : ℂ)‖ ^ 2 = 1 / vecNormSq (v su ss) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
          Real.sq_sqrt (le_of_lt hpos)]
      let φ := ((1 / Real.sqrt (vecNormSq (v su ss)) : ℝ) : ℂ) • v su ss
      have hφS : S.mulVec φ = (if ss then (1 : ℂ) else -1) • φ := by
        funext s; simp only [φ, Matrix.mulVec_smul, hv_S, Pi.smul_apply, smul_eq_mul]; ring
      have hje : isJointEigenvec U S φ := by
        refine ⟨isNormalized_inv_sqrt_smul hpos, ?_, ⟨if ss then 1 else -1, hφS⟩⟩
        exact ⟨if su then lam else -lam, by
          funext s; simp only [φ, Matrix.mulVec_smul, hv_U, Pi.smul_apply, smul_eq_mul]; ring⟩
      have hlt_φ := hnot φ hje
      rw [expectVal_embedTwoSite_eq_bondAvg_of_shift_eigenvec hL O hφS
        (by cases ss <;> simp)] at hlt_φ
      have hexp_φ : expectVal φ A = ((1 / vecNormSq (v su ss) : ℝ) : ℂ) * expectVal (v su ss) A := by
        simp only [φ, expectVal_smul, hnsq]
      rw [hexp_φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hlt_φ
      have hmul := mul_lt_mul_of_pos_right hlt_φ hpos
      have hcancel : (1 / vecNormSq (v su ss)) * ‖expectVal (v su ss) A‖ * vecNormSq (v su ss) =
          ‖expectVal (v su ss) A‖ := by
        field_simp [ne_of_gt hpos]
      linarith
  have hle_each : ∀ su ss, ‖expectVal (v su ss) A‖ ≤ b * vecNormSq (v su ss) := by
    intro su ss
    rcases hlt su ss with h | hz
    · exact le_of_lt h
    · rw [hz, (vecNormSq_eq_zero_iff _).mp hz, mul_zero]
      simp [expectVal, innerProd]
  have hstrict : ∃ su ss, ‖expectVal (v su ss) A‖ < b * vecNormSq (v su ss) := by
    by_contra hall
    push Not at hall
    have hzall : ∀ su ss, vecNormSq (v su ss) = 0 := by
      intro su ss
      rcases hlt su ss with h | hz
      · linarith [hall su ss]
      · exact hz
    have hns := hnorm_sum
    rw [hzall true true, hzall true false, hzall false true, hzall false false] at hns
    norm_num at hns
  have htot : ‖expectVal (v true true) A‖ + ‖expectVal (v true false) A‖ +
      ‖expectVal (v false true) A‖ + ‖expectVal (v false false) A‖ <
      b * (vecNormSq (v true true) + vecNormSq (v true false) +
      vecNormSq (v false true) + vecNormSq (v false false)) := by
    obtain ⟨su, ss, hst⟩ := hstrict
    cases su <;> cases ss <;>
      linarith [hle_each true true, hle_each true false, hle_each false true, hle_each false false]
  rw [hnorm_sum, mul_one] at htot
  have htri : ‖(1 / 2 : ℂ) * (expectVal ψ A + expectVal (U.mulVec ψ) A)‖ ≤
      ‖expectVal (v true true) A‖ + ‖expectVal (v true false) A‖ +
      ‖expectVal (v false true) A‖ + ‖expectVal (v false false) A‖ := by
    rw [← hsum_exp]
    calc ‖expectVal (v true true) A + expectVal (v true false) A +
            expectVal (v false true) A + expectVal (v false false) A‖
        ≤ ‖expectVal (v true true) A + expectVal (v true false) A +
            expectVal (v false true) A‖ + ‖expectVal (v false false) A‖ := norm_add_le _ _
      _ ≤ (‖expectVal (v true true) A + expectVal (v true false) A‖ +
            ‖expectVal (v false true) A‖) + ‖expectVal (v false false) A‖ := by
          linarith [norm_add_le (expectVal (v true true) A + expectVal (v true false) A)
            (expectVal (v false true) A)]
      _ ≤ (‖expectVal (v true true) A‖ + ‖expectVal (v true false) A‖ +
            ‖expectVal (v false true) A‖) + ‖expectVal (v false false) A‖ := by
          linarith [norm_add_le (expectVal (v true true) A) (expectVal (v true false) A)]
  linarith

/-! ## 5. Dimer States and One-Step Transition (`lem:twosite`, `lem:onestep`) -/

noncomputable def isingPhase (a b : Fin 2) : ℂ :=
  Complex.exp (-Complex.I * (Real.pi / 4) * (zSign a * zSign b))

lemma isingPhase_conj (a b : Fin 2) : conj (isingPhase a b) =
    Complex.exp (Complex.I * (Real.pi / 4) * (zSign a * zSign b)) := by
  simp only [isingPhase, ← Complex.exp_conj, map_mul, map_neg, map_div₀, Complex.conj_I,
    Complex.conj_ofReal, map_ofNat, neg_neg]

lemma isingPhase_norm (a b : Fin 2) : ‖isingPhase a b‖ = 1 := by
  rw [isingPhase, show -Complex.I * ((Real.pi : ℂ) / 4) * ((zSign a : ℂ) * (zSign b : ℂ)) =
      ((-(Real.pi / 4) * (zSign a * zSign b) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma isingPhase_mul_conj (a b : Fin 2) : isingPhase a b * conj (isingPhase a b) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, isingPhase_norm]; norm_num

lemma isingPhase_conj_mul (a b : Fin 2) : conj (isingPhase a b) * isingPhase a b = 1 := by
  rw [mul_comm, isingPhase_mul_conj]

lemma isingPhase_eq_of_eq (a b : Fin 2) (h : a = b) :
    isingPhase a b = Complex.exp (-Complex.I * (Real.pi / 4)) := by
  subst h; fin_cases a <;> simp [isingPhase, zSign]

lemma isingPhase_eq_of_ne (a b : Fin 2) (h : a ≠ b) :
    isingPhase a b = Complex.exp (Complex.I * (Real.pi / 4)) := by
  fin_cases a <;> fin_cases b <;> simp_all [isingPhase, zSign]

/-- Single-qubit squared norm. -/
noncomputable def vecNormSq1 (u : Fin 2 → ℂ) : ℝ :=
  ∑ a : Fin 2, ‖u a‖ ^ 2

/-- Two-site Ising gate `D₂ = exp(i (π/4) Z ⊗ Z)`. -/
noncomputable def isingD2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p = q then isingPhase p.1 p.2 else 0

lemma isingD2_conjTranspose : isingD2ᴴ =
    fun p q => if p = q then conj (isingPhase p.1 p.2) else 0 := by
  ext p q; simp only [Matrix.conjTranspose_apply, isingD2, Complex.star_def]
  by_cases h : q = p
  · subst h; simp
  · simp [h, Ne.symm h]

lemma isingD2_mul_conjTranspose : isingD2 * isingD2ᴴ = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [isingD2, isingD2_conjTranspose]
  rw [Finset.sum_eq_single p]
  · by_cases h : p = q
    · subst h; simp [isingPhase_mul_conj]
    · simp [h]
  · intro r _ hr; simp [Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- Two-site dimer vector `D₂ᴴ (u ⊗ v)` (matches paper's `A(u, v) = D^* (u ⊗ v)`). -/
noncomputable def dimerVecStar (u v : Fin 2 → ℂ) (a b : Fin 2) : ℂ :=
  conj (isingPhase a b) * u a * v b

lemma dimerVecStar_normSq (u v : Fin 2 → ℂ) (hu : vecNormSq1 u = 1) (hv : vecNormSq1 v = 1) :
    ∑ a : Fin 2, ∑ b : Fin 2, ‖dimerVecStar u v a b‖ ^ 2 = 1 := by
  have h1 : ∀ a b : Fin 2, ‖dimerVecStar u v a b‖ ^ 2 = ‖u a‖ ^ 2 * ‖v b‖ ^ 2 := by
    intro a b
    simp only [dimerVecStar, norm_mul, Complex.norm_conj, isingPhase_norm, one_mul, mul_pow]
  simp_rw [h1, ← Finset.mul_sum]
  rw [show (∑ b : Fin 2, ‖v b‖ ^ 2) = 1 from hv]
  simp_rw [mul_one]
  exact hu

/-- Product of two-site dimers on even bonds `(2m, 2m+1)`. -/
noncomputable def dimerEvenStar (L : ℕ) (u v : Fin 2 → ℂ) : Config L → ℂ :=
  fun s =>
    ∏ m : Fin (L / 2),
      if h : 2 * m.val + 1 < L then
        dimerVecStar u v (s ⟨2 * m.val, by omega⟩) (s ⟨2 * m.val + 1, h⟩)
      else 1

/-- Product of two-site dimers on odd bonds `(2m+1, 2m+2 mod L)`. -/
noncomputable def dimerOddStar (L : ℕ) (u v : Fin 2 → ℂ) : Config L → ℂ :=
  (shiftOp L).mulVec (dimerEvenStar L u v)

/-- Equivalence splitting `Config L` (for even `L`) into `L/2` pairs `(Fin (L/2) → Fin 2 × Fin 2)`. -/
def configPairEquiv {L : ℕ} (hEven : Even L) : Config L ≃ (Fin (L / 2) → Fin 2 × Fin 2) where
  toFun s m :=
    (s ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩,
     s ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)
  invFun p j :=
    if j.val % 2 = 0 then
      (p ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩).1
    else
      (p ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩).2
  left_inv s := by
    funext j
    by_cases he : j.val % 2 = 0
    · simp only [he, ite_true]
      congr 1; apply Fin.ext; dsimp; omega
    · simp only [he, ite_false]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    funext m
    ext
    · have h2 : (2 * m.val) / 2 = m.val := by omega
      simp [h2]
    · have h2 : (2 * m.val + 1) / 2 = m.val := by omega
      simp [h2]

lemma dimerEvenStar_normSq {L : ℕ} (hEven : Even L) (u v : Fin 2 → ℂ)
    (hu : vecNormSq1 u = 1) (hv : vecNormSq1 v = 1) :
    vecNormSq (dimerEvenStar L u v) = 1 := by
  have h1 : ∀ s : Config L, ‖dimerEvenStar L u v s‖ ^ 2 =
      ∏ m : Fin (L / 2), ‖dimerVecStar u v ((configPairEquiv hEven s m).1)
        ((configPairEquiv hEven s m).2)‖ ^ 2 := by
    intro s
    simp only [dimerEvenStar, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun m _ => ?_
    have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
    simp [hm, configPairEquiv]
  unfold vecNormSq
  simp_rw [h1]
  rw [← (configPairEquiv hEven).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  have hprod := (Fintype.prod_sum (fun (_ : Fin (L / 2)) (q : Fin 2 × Fin 2) =>
      ‖dimerVecStar u v q.1 q.2‖ ^ 2)).symm
  rw [hprod]
  have hpair : ∑ q : Fin 2 × Fin 2, ‖dimerVecStar u v q.1 q.2‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact dimerVecStar_normSq u v hu hv
  simp [hpair]

lemma shiftOp_sq_dimerEvenStar {L : ℕ} (_hL : 4 ≤ L) (hEven : Even L) (u v : Fin 2 → ℂ) :
    (shiftOp L).mulVec ((shiftOp L).mulVec (dimerEvenStar L u v)) = dimerEvenStar L u v := by
  funext s
  rw [shiftOp_mulVec, shiftOp_mulVec]
  simp only [dimerEvenStar]
  have h2 : ∀ (j : Fin L), nextSite L (nextSite L j) =
      ⟨(j.val + 2) % L, Nat.mod_lt _ (by obtain ⟨k, hk⟩ := hEven; omega)⟩ := by
    intro j; apply Fin.ext; dsimp [nextSite]
    have hj : j.val < L := j.isLt
    have hLpos : 0 < L := by omega
    by_cases h1 : j.val + 1 < L
    · rw [Nat.mod_eq_of_lt h1]
    · have : j.val + 1 = L := by omega
      rw [this, Nat.mod_self]
      have h2eq : j.val + 2 = L + 1 := by omega
      rw [h2eq, Nat.add_mod_left]
  obtain ⟨K, hKeq⟩ := hEven
  have hKL : L / 2 = K := by omega
  have hKpos : 0 < L / 2 := by omega
  let e : Fin (L / 2) ≃ Fin (L / 2) :=
    { toFun := fun m => if h : m.val + 1 < L / 2 then ⟨m.val + 1, h⟩ else ⟨0, hKpos⟩
      invFun := fun m => if h : 0 < m.val then ⟨m.val - 1, by omega⟩ else ⟨L / 2 - 1, by omega⟩
      left_inv := fun m => by
        by_cases h : m.val + 1 < L / 2
        · simp [h]
        · simp [h]; apply Fin.ext; dsimp; omega
      right_inv := fun m => by
        by_cases h : 0 < m.val
        · simp [h, show m.val - 1 + 1 < L / 2 by omega]; apply Fin.ext; dsimp; omega
        · simp [h, show ¬(L / 2 - 1 + 1 < L / 2) by omega]; apply Fin.ext; dsimp; omega }
  refine Fintype.prod_equiv e _ _ fun m => ?_
  have hm1 : 2 * m.val + 1 < L := by omega
  have hm2 : 2 * (e m).val + 1 < L := by omega
  simp only [hm1, hm2, dite_true, shiftConfig]
  have ha : nextSite L (nextSite L ⟨2 * m.val, by omega⟩) = ⟨2 * (e m).val, by omega⟩ := by
    rw [h2]; apply Fin.ext; dsimp [e]
    by_cases h : m.val + 1 < L / 2
    · simp only [h, dite_true]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [h, dite_false]
      have : 2 * m.val + 2 = L := by omega
      rw [this, Nat.mod_self]
  have hb : nextSite L (nextSite L ⟨2 * m.val + 1, hm1⟩) = ⟨2 * (e m).val + 1, hm2⟩ := by
    rw [h2]; apply Fin.ext; dsimp [e]
    by_cases h : m.val + 1 < L / 2
    · simp only [h, dite_true]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [h, dite_false]
      have : 2 * m.val + 1 + 2 = L + 1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  simp only [ha, hb]

lemma dimerOddStar_apply {L : ℕ} (_hL : 4 ≤ L) (hEven : Even L) (u v : Fin 2 → ℂ) (s : Config L) :
    dimerOddStar L u v s =
      ∏ m : Fin (L / 2),
        dimerVecStar u v
          (s ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)
          (s (nextSite L ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)) := by
  simp only [dimerOddStar, shiftOp_mulVec, dimerEvenStar]
  refine Finset.prod_congr rfl fun m _ => ?_
  have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
  simp only [hm, dite_true, shiftConfig]
  have ha : nextSite L ⟨2 * m.val, by omega⟩ = ⟨2 * m.val + 1, hm⟩ := by
    apply Fin.ext; dsimp [nextSite]; exact Nat.mod_eq_of_lt hm
  simp only [ha]

/-- Even/odd decomposition of the ring Ising phase product. -/
lemma prod_isingPhase_split {L : ℕ} (hEven : Even L) (s : Config L) :
    ∏ j : Fin L, isingPhase (s j) (s (nextSite L j)) =
      (∏ m : Fin (L / 2),
        isingPhase (s ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩)
          (s ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)) *
      (∏ m : Fin (L / 2),
        isingPhase (s ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)
          (s (nextSite L ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩))) := by
  let f : Fin L → ℂ := fun j => isingPhase (s j) (s (nextSite L j))
  let e : Fin (L / 2) ⊕ Fin (L / 2) ≃ Fin L :=
    { toFun := fun x => match x with
        | Sum.inl m => ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩
        | Sum.inr m => ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩
      invFun := fun j =>
        if j.val % 2 = 0 then
          Sum.inl ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩
        else
          Sum.inr ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩
      left_inv := fun x => by
        cases x with
        | inl m => dsimp; simp [show (2 * m.val) % 2 = 0 by omega, show (2 * m.val) / 2 = m.val by omega]
        | inr m => dsimp; simp [show (2 * m.val + 1) / 2 = m.val by omega]
      right_inv := fun j => by
        by_cases he : j.val % 2 = 0 <;> simp [he] <;> apply Fin.ext <;> dsimp <;> omega }
  have h1 := (Fintype.prod_equiv e (fun x => f (e x)) f (fun _ => rfl)).symm
  rw [h1, Fintype.prod_sum_type]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  dsimp [f, e]
  congr 1; congr 1; ext; simp [nextSite]
  have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
  exact Nat.mod_eq_of_lt hm

/-- General one-step dimer transition (`lem:onestep`, generalized to arbitrary `b, h`).
If `D₂ * (K_b ⊗ K_b) * D₂ * (F_h v ⊗ F_h u) = γ • (a ⊗ c)`, then
`circuitUbh L b h *ᵥ dimerEvenStar L u v = (γ ^ (L / 2)) • dimerOddStar L a c`. -/
lemma dimerEvenStar_step {L : ℕ} (hL : 4 ≤ L) (hEven : Even L) (b h : ℝ)
    (u v a c : Fin 2 → ℂ) (γ : ℂ)
    (htwo : ∀ x y : Fin 2,
      isingPhase x y *
        (∑ r : Fin 2, ∑ t : Fin 2,
          kickGate b x r * kickGate b y t * isingPhase r t *
            (fieldGate h).mulVec v r * (fieldGate h).mulVec u t) =
      γ * a x * c y) :
    (circuitUbh L b h).mulVec (dimerEvenStar L u v) =
      (γ ^ (L / 2)) • dimerOddStar L a c := by
  have hK : 0 < L / 2 := by omega
  let prevM : Fin (L / 2) → Fin L := fun m => ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩
  let oddPairEquiv : Config L ≃ (Fin (L / 2) → Fin 2 × Fin 2) :=
    (shiftConfigEquiv L).trans (configPairEquiv hEven)
  -- Action of fieldGate layer on dimerEvenStar
  have hF : (tensorPow L (fieldGate h)).mulVec (dimerEvenStar L u v) =
      dimerEvenStar L ((fieldGate h).mulVec u) ((fieldGate h).mulVec v) := by
    funext s
    rw [Matrix.mulVec, dotProduct]
    have hdiag : ∀ r : Config L,
        tensorPow L (fieldGate h) s r =
          if r = s then ∏ j : Fin L, fieldGate h (s j) (s j) else 0 := by
      intro r
      by_cases hrs : r = s
      · subst hrs; simp [tensorPow]
      · simp only [hrs, ite_false, tensorPow]
        have ⟨j, hj⟩ : ∃ j : Fin L, s j ≠ r j := by
          by_contra hall; push Not at hall; exact hrs (funext (fun j => (hall j).symm))
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        generalize s j = x at hj ⊢
        generalize r j = y at hj ⊢
        fin_cases x <;> fin_cases y <;> simp_all [fieldGate, pauliI, pauliZ]
    simp_rw [hdiag, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    -- Factor ∏ j, F_h(s j, s j) into even pairs
    let e : Fin (L / 2) ⊕ Fin (L / 2) ≃ Fin L :=
      { toFun := fun x => match x with
          | Sum.inl m => ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩
          | Sum.inr m => ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩
        invFun := fun j =>
          if j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩
          else Sum.inr ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩
        left_inv := fun x => by
          cases x with
          | inl m => dsimp; simp [show (2 * m.val) % 2 = 0 by omega, show (2 * m.val) / 2 = m.val by omega]
          | inr m => dsimp; simp [show (2 * m.val + 1) / 2 = m.val by omega]
        right_inv := fun j => by
          by_cases he : j.val % 2 = 0 <;> simp [he] <;> apply Fin.ext <;> dsimp <;> omega }
    have hFprod : ∏ j : Fin L, fieldGate h (s j) (s j) =
        ∏ m : Fin (L / 2),
          fieldGate h (s ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩)
                      (s ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩) *
          fieldGate h (s ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)
                      (s ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩) := by
      have := (Fintype.prod_equiv e (fun x => fieldGate h (s (e x)) (s (e x)))
        (fun j => fieldGate h (s j) (s j)) (fun _ => rfl)).symm
      rw [this, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      rfl
    have hFmul : ∀ (w : Fin 2 → ℂ) (x : Fin 2),
        fieldGate h x x * w x = (fieldGate h).mulVec w x := by
      intro w x; fin_cases x <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fieldGate, pauliI, pauliZ]
    rw [hFprod]; simp only [dimerEvenStar, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
    simp only [hm, dite_true, dimerVecStar]
    have h1 := hFmul u (s ⟨2 * m.val, by omega⟩)
    have h2 := hFmul v (s ⟨2 * m.val + 1, hm⟩)
    calc fieldGate h (s ⟨2 * m.val, by omega⟩) (s ⟨2 * m.val, by omega⟩) *
            fieldGate h (s ⟨2 * m.val + 1, hm⟩) (s ⟨2 * m.val + 1, hm⟩) *
            (conj (isingPhase (s ⟨2 * m.val, by omega⟩) (s ⟨2 * m.val + 1, hm⟩)) *
              u (s ⟨2 * m.val, by omega⟩) * v (s ⟨2 * m.val + 1, hm⟩))
        = conj (isingPhase (s ⟨2 * m.val, by omega⟩) (s ⟨2 * m.val + 1, hm⟩)) *
            (fieldGate h (s ⟨2 * m.val, by omega⟩) (s ⟨2 * m.val, by omega⟩) *
              u (s ⟨2 * m.val, by omega⟩)) *
            (fieldGate h (s ⟨2 * m.val + 1, hm⟩) (s ⟨2 * m.val + 1, hm⟩) *
              v (s ⟨2 * m.val + 1, hm⟩)) := by ring
      _ = _ := by rw [h1, h2]
  -- Action of isingDLayer on dimerEvenStar (F_h u) (F_h v)
  have hDF : (isingDLayer L).mulVec
      (dimerEvenStar L ((fieldGate h).mulVec u) ((fieldGate h).mulVec v)) =
      fun r => ∏ m : Fin (L / 2),
        isingPhase (r (prevM m)) (r (nextSite L (prevM m))) *
        (fieldGate h).mulVec v (r (prevM m)) *
        (fieldGate h).mulVec u (r (nextSite L (prevM m))) := by
    funext r
    rw [isingDLayer_mulVec]
    change (∏ j : Fin L, isingPhase (r j) (r (nextSite L j))) *
        dimerEvenStar L ((fieldGate h).mulVec u) ((fieldGate h).mulVec v) r = _
    rw [prod_isingPhase_split hEven r]
    simp only [dimerEvenStar]
    have hcancel : (∏ m : Fin (L / 2),
          isingPhase (r ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩)
            (r ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)) *
        (∏ m : Fin (L / 2),
          if hm : 2 * m.val + 1 < L then
            dimerVecStar ((fieldGate h).mulVec u) ((fieldGate h).mulVec v)
              (r ⟨2 * m.val, by omega⟩) (r ⟨2 * m.val + 1, hm⟩)
          else 1) =
        ∏ m : Fin (L / 2),
          (fieldGate h).mulVec u (r ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩) *
          (fieldGate h).mulVec v (r ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
      simp only [hm, dite_true, dimerVecStar]
      rw [← mul_assoc, ← mul_assoc, isingPhase_mul_conj, one_mul]
    rw [mul_comm (∏ m, _), mul_assoc, hcancel]
    -- Re-index u(r(2m)) to u(r(nextSite(prevM m)))
    have hu_shift : (∏ m : Fin (L / 2),
          (fieldGate h).mulVec u (r ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩) *
          (fieldGate h).mulVec v (r ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)) =
        ∏ m : Fin (L / 2),
          (fieldGate h).mulVec v (r (prevM m)) *
          (fieldGate h).mulVec u (r (nextSite L (prevM m))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_comm]
      congr 1
      let e : Fin (L / 2) ≃ Fin (L / 2) :=
        { toFun := fun m => if h : m.val + 1 < L / 2 then ⟨m.val + 1, h⟩ else ⟨0, hK⟩
          invFun := fun m => if h : 0 < m.val then ⟨m.val - 1, by omega⟩ else ⟨L / 2 - 1, by omega⟩
          left_inv := fun m => by
            by_cases h : m.val + 1 < L / 2
            · simp [h]
            · simp [h]; apply Fin.ext; dsimp; omega
          right_inv := fun m => by
            by_cases h : 0 < m.val
            · simp [h, show m.val - 1 + 1 < L / 2 by omega]; apply Fin.ext; dsimp; omega
            · simp [h, show ¬(L / 2 - 1 + 1 < L / 2) by omega]; apply Fin.ext; dsimp; omega }
      refine (Fintype.prod_equiv e _ _ fun m => ?_).symm
      congr 1; congr 1; apply Fin.ext; dsimp [prevM, nextSite, e]; obtain ⟨k, hk⟩ := hEven
      by_cases h : m.val + 1 < L / 2
      · simp only [h, dite_true]
        rw [show 2 * m.val + 1 + 1 = 2 * (m.val + 1) by omega, Nat.mod_eq_of_lt (by omega)]
      · simp only [h, dite_false]
        have : 2 * m.val + 1 + 1 = L := by omega
        rw [this, Nat.mod_self]
    rw [hu_shift, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => by ring
  -- Combine with tensorPow L (kickGate b)
  simp only [circuitUbh, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [hF, hDF]
  funext s
  rw [Matrix.mulVec, dotProduct]
  simp only [dimerOddStar_apply hL hEven, Pi.smul_apply, smul_eq_mul]
  -- Rewrite LHS as sum over odd-bond pairs
  have hL_eq : ∑ r : Config L, tensorPow L (kickGate b) s r *
        ∏ m : Fin (L / 2),
          isingPhase (r (prevM m)) (r (nextSite L (prevM m))) *
          (fieldGate h).mulVec v (r (prevM m)) *
          (fieldGate h).mulVec u (r (nextSite L (prevM m))) =
      ∏ m : Fin (L / 2),
        ∑ p : Fin 2 × Fin 2,
          kickGate b (s (prevM m)) p.1 *
          kickGate b (s (nextSite L (prevM m))) p.2 *
          isingPhase p.1 p.2 *
          (fieldGate h).mulVec v p.1 *
          (fieldGate h).mulVec u p.2 := by
    let e : Fin (L / 2) ⊕ Fin (L / 2) ≃ Fin L :=
      { toFun := fun x => match x with
          | Sum.inl m => prevM m
          | Sum.inr m => nextSite L (prevM m)
        invFun := fun j =>
          if j.val % 2 = 1 then Sum.inl ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩
          else if j.val = 0 then Sum.inr ⟨L / 2 - 1, by omega⟩
          else Sum.inr ⟨j.val / 2 - 1, by obtain ⟨k, hk⟩ := hEven; omega⟩
        left_inv := fun x => by
          cases x with
          | inl m =>
              dsimp [prevM]
              simp [show (2 * m.val + 1) / 2 = m.val by omega]
          | inr m =>
              dsimp [prevM, nextSite]
              obtain ⟨k, hk⟩ := hEven
              by_cases hm : 2 * m.val + 2 < L
              · have hmod : (2 * m.val + 1 + 1) % L = 2 * m.val + 2 := Nat.mod_eq_of_lt hm
                simp only [hmod, show (2 * m.val + 2) % 2 ≠ 1 by omega, ite_false,
                  show 2 * m.val + 2 ≠ 0 by omega]
                congr 1; apply Fin.ext; dsimp; omega
              · have heq : 2 * m.val + 1 + 1 = L := by omega
                simp only [heq, Nat.mod_self, show (0 : ℕ) % 2 ≠ 1 by omega, ite_false, ite_true]
                congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun j => by
          obtain ⟨k, hk⟩ := hEven
          by_cases ho : j.val % 2 = 1
          · simp only [ho, ite_true, prevM]; apply Fin.ext; dsimp; omega
          · by_cases h0 : j.val = 0
            · simp only [h0, ite_true, prevM, nextSite]; apply Fin.ext; dsimp
              have : 2 * (L / 2 - 1) + 1 + 1 = L := by omega
              rw [this, Nat.mod_self, h0]
            · simp only [ho, ite_false, h0, prevM, nextSite]; apply Fin.ext; dsimp
              rw [show 2 * (j.val / 2 - 1) + 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt] }
    have hKprod : ∀ r : Config L, tensorPow L (kickGate b) s r =
        ∏ m : Fin (L / 2),
          kickGate b (s (prevM m)) (r (prevM m)) *
          kickGate b (s (nextSite L (prevM m))) (r (nextSite L (prevM m))) := by
      intro r
      simp only [tensorPow]
      have := (Fintype.prod_equiv e (fun x => kickGate b (s (e x)) (r (e x)))
        (fun j => kickGate b (s j) (r j)) (fun _ => rfl)).symm
      rw [this, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      rfl
    simp_rw [hKprod, ← Finset.prod_mul_distrib]
    have hpair : ∀ (r : Config L) (m : Fin (L / 2)),
        (oddPairEquiv r m).1 = r (prevM m) ∧
        (oddPairEquiv r m).2 = r (nextSite L (prevM m)) := by
      intro r m
      constructor
      · dsimp [oddPairEquiv, configPairEquiv, shiftConfigEquiv, shiftConfig, prevM]
        congr 1; apply Fin.ext; dsimp [nextSite]
        exact Nat.mod_eq_of_lt (by obtain ⟨k, hk⟩ := hEven; omega)
      · dsimp [oddPairEquiv, configPairEquiv, shiftConfigEquiv, shiftConfig, prevM]
    have hrw := (Equiv.sum_comp oddPairEquiv.symm (fun r =>
        ∏ m : Fin (L / 2),
          kickGate b (s (prevM m)) (r (prevM m)) *
          kickGate b (s (nextSite L (prevM m))) (r (nextSite L (prevM m))) *
          (isingPhase (r (prevM m)) (r (nextSite L (prevM m))) *
            (fieldGate h).mulVec v (r (prevM m)) *
            (fieldGate h).mulVec u (r (nextSite L (prevM m)))))).symm
    rw [hrw]
    simp_rw [show ∀ (q : Fin (L / 2) → Fin 2 × Fin 2) (m : Fin (L / 2)),
        oddPairEquiv.symm q (prevM m) = (q m).1 ∧
        oddPairEquiv.symm q (nextSite L (prevM m)) = (q m).2 from fun q m => by
      have hp := hpair (oddPairEquiv.symm q) m
      simp only [Equiv.apply_symm_apply] at hp
      exact ⟨hp.1.symm, hp.2.symm⟩]
    rw [Fintype.prod_sum (fun (m : Fin (L / 2)) (p : Fin 2 × Fin 2) =>
      kickGate b (s (prevM m)) p.1 *
      kickGate b (s (nextSite L (prevM m))) p.2 *
      isingPhase p.1 p.2 *
      (fieldGate h).mulVec v p.1 *
      (fieldGate h).mulVec u p.2)]
    refine Finset.sum_congr rfl fun q _ =>
      Finset.prod_congr rfl fun m _ => by ring
  rw [hL_eq]
  have hRHS_eq : γ ^ (L / 2) *
      ∏ m : Fin (L / 2), dimerVecStar a c (s (prevM m)) (s (nextSite L (prevM m))) =
      ∏ m : Fin (L / 2), γ * dimerVecStar a c (s (prevM m)) (s (nextSite L (prevM m))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hRHS_eq]
  refine Finset.prod_congr rfl fun m _ => ?_
  have hstep := htwo (s (prevM m)) (s (nextSite L (prevM m)))
  rw [Fintype.sum_prod_type]
  have hc := congr_arg (fun z => conj (isingPhase (s (prevM m)) (s (nextSite L (prevM m)))) * z) hstep
  simp only [← mul_assoc, isingPhase_conj_mul, one_mul] at hc
  simp only [dimerVecStar]
  calc ∑ x : Fin 2, ∑ y : Fin 2,
          kickGate b (s (prevM m)) x * kickGate b (s (nextSite L (prevM m))) y *
          isingPhase x y * (fieldGate h).mulVec v x * (fieldGate h).mulVec u y
      = conj (isingPhase (s (prevM m)) (s (nextSite L (prevM m)))) * γ *
          a (s (prevM m)) * c (s (nextSite L (prevM m))) := hc
    _ = γ * (conj (isingPhase (s (prevM m)) (s (nextSite L (prevM m)))) *
          a (s (prevM m)) * c (s (nextSite L (prevM m)))) := by ring

/-- Odd-bond one-step dimer transition (corollary of `dimerEvenStar_step` via shift invariance). -/
lemma dimerOddStar_step {L : ℕ} (hL : 4 ≤ L) (hEven : Even L) (b h : ℝ)
    (u v a c : Fin 2 → ℂ) (γ : ℂ)
    (htwo : ∀ x y : Fin 2,
      isingPhase x y *
        (∑ r : Fin 2, ∑ t : Fin 2,
          kickGate b x r * kickGate b y t * isingPhase r t *
            (fieldGate h).mulVec v r * (fieldGate h).mulVec u t) =
      γ * a x * c y) :
    (circuitUbh L b h).mulVec (dimerOddStar L u v) =
      (γ ^ (L / 2)) • dimerEvenStar L a c := by
  have hcomm := shiftOp_comm_circuitUbh L b h
  calc (circuitUbh L b h).mulVec (dimerOddStar L u v)
      = (circuitUbh L b h * shiftOp L).mulVec (dimerEvenStar L u v) := by
          simp only [dimerOddStar, Matrix.mulVec_mulVec]
    _ = (shiftOp L * circuitUbh L b h).mulVec (dimerEvenStar L u v) := by rw [← hcomm]
    _ = (shiftOp L).mulVec ((circuitUbh L b h).mulVec (dimerEvenStar L u v)) := by
          simp only [Matrix.mulVec_mulVec]
    _ = (γ ^ (L / 2)) • (shiftOp L).mulVec (dimerOddStar L a c) := by
          rw [dimerEvenStar_step hL hEven b h u v a c γ htwo, Matrix.mulVec_smul]
    _ = (γ ^ (L / 2)) • dimerEvenStar L a c := by
          rw [dimerOddStar, shiftOp_sq_dimerEvenStar hL hEven a c]

/-- Two-site expectation value of `O` in `dimerVecStar u v`. -/
noncomputable def dimerExpect2 (u v : Fin 2 → ℂ)
    (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℂ :=
  ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
    conj (dimerVecStar u v p.1 p.2) * O p q * dimerVecStar u v q.1 q.2

/-- Single-site expectation value in `dimerVecStar u v` on the left or right qubit. -/
noncomputable def dimerExpectLeft (u v : Fin 2 → ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  dimerExpect2 u v (twoSiteKron A pauliI)

noncomputable def dimerExpectRight (u v : Fin 2 → ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  dimerExpect2 u v (twoSiteKron pauliI B)


end StrongETHCircuits.DimerScars
