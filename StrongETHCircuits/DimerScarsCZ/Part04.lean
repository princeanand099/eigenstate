import ChallengeDefs
import StrongETHCircuits.DimerScarsCZ.Part03

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.DimerScars
/-- Explicit formula for `dimerVecStar ketMinus (fieldGate (-h) *ᵥ ketMinus)`. -/
lemma sdki_dimerVec_even_val (h : ℝ) :
    let v := (fieldGate (-h)).mulVec ketMinus
    let e := Complex.exp (Complex.I * (h : ℂ))
    let em := Complex.exp (-(Complex.I * (h : ℂ)))
    dimerVecStar ketMinus v 0 0 =
      (1 / 2 : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * e ∧
    dimerVecStar ketMinus v 0 1 =
      -(1 / 2 : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * em ∧
    dimerVecStar ketMinus v 1 0 =
      -(1 / 2 : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * e ∧
    dimerVecStar ketMinus v 1 1 =
      (1 / 2 : ℂ) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * em := by
  have hsq : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hv0 : (fieldGate (-h)).mulVec ketMinus 0 =
      (1 / Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * (h : ℂ)) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      fieldGate_apply_00, fieldGate_apply_01, ketMinus,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    rw [show Complex.I * (h : ℂ) = (h : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    ring
  have hv1 : (fieldGate (-h)).mulVec ketMinus 1 =
      -(1 / Real.sqrt 2 : ℂ) * Complex.exp (-(Complex.I * (h : ℂ))) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      fieldGate_apply_10, fieldGate_apply_11, ketMinus,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    rw [show -(Complex.I * (h : ℂ)) = ((-h : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  have h0 : ketMinus 0 = (1 / Real.sqrt 2 : ℂ) := by
    simp [ketMinus]
  have h1 : ketMinus 1 = -(1 / Real.sqrt 2 : ℂ) := by
    simp [ketMinus]
  have hs : (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = 1 / 2 := by
    field_simp [hsq_ne]; rw [sq]; exact hsq.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [dimerVecStar]; rw [isingPhase_00, h0, hv0]
    simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    linear_combination (((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (h : ℂ)) * hs
  · dsimp only [dimerVecStar]; rw [isingPhase_01, h0, hv1]
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    linear_combination -(((Real.sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * (h : ℂ))) * hs
  · dsimp only [dimerVecStar]; rw [isingPhase_10, h1, hv0]
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    linear_combination -(((Real.sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (h : ℂ)) * hs
  · dsimp only [dimerVecStar]; rw [isingPhase_11, h1, hv1]
    simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    linear_combination (((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * (h : ℂ))) * hs

lemma conj_exp_I_mul (h : ℝ) :
    conj (Complex.exp (Complex.I * (h : ℂ))) = Complex.exp (-(Complex.I * (h : ℂ))) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf

lemma conj_exp_neg_I_mul (h : ℝ) :
    conj (Complex.exp (-(Complex.I * (h : ℂ)))) = Complex.exp (Complex.I * (h : ℂ)) := by
  rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf

lemma sq_exp_I_mul (h : ℝ) :
    Complex.exp (Complex.I * (h : ℂ)) ^ 2 = Complex.exp (((2 * h : ℝ) : ℂ) * Complex.I) := by
  rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring

lemma sq_exp_neg_I_mul (h : ℝ) :
    Complex.exp (-(Complex.I * (h : ℂ))) ^ 2 = Complex.exp (((-(2 * h) : ℝ) : ℂ) * Complex.I) := by
  rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring

lemma sdki_dimerExpect_right_X (h : ℝ) :
    dimerExpectRight ketMinus ((fieldGate (-h)).mulVec ketMinus) pauliX = 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := sdki_dimerVec_even_val h
  simp only [dimerExpectRight, dimerExpect2, Fintype.sum_prod_type, Fin.sum_univ_two,
    twoSiteKron, pauliI, pauliX, h00, h01, h10, h11,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, zero_add, mul_one]
  simp only [map_mul, map_neg, map_add, map_sub, map_div₀, map_one, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal, conj_exp_I_mul, conj_exp_neg_I_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma sdki_dimerExpect_left_X (h : ℝ) :
    dimerExpectLeft ((fieldGate (-h)).mulVec ketMinus) ketMinus pauliX = 0 := by
  have hswap : ∀ a b : Fin 2,
      dimerVecStar ((fieldGate (-h)).mulVec ketMinus) ketMinus a b =
      dimerVecStar ketMinus ((fieldGate (-h)).mulVec ketMinus) b a := fun a b => by
    simp only [dimerVecStar, isingPhase_comm a b]; ring
  have hEq : dimerExpectLeft ((fieldGate (-h)).mulVec ketMinus) ketMinus pauliX =
      dimerExpectRight ketMinus ((fieldGate (-h)).mulVec ketMinus) pauliX := by
    simp only [dimerExpectLeft, dimerExpectRight, dimerExpect2, Fintype.sum_prod_type,
      Fin.sum_univ_two, twoSiteKron, pauliI, pauliX, hswap]
    ring
  rw [hEq, sdki_dimerExpect_right_X]

lemma sdki_dimerExpect_left_Y (h : ℝ) :
    dimerExpectLeft ((fieldGate (-h)).mulVec ketMinus) ketMinus pauliY = 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := sdki_dimerVec_even_val h
  have hswap : ∀ a b : Fin 2,
      dimerVecStar ((fieldGate (-h)).mulVec ketMinus) ketMinus a b =
      dimerVecStar ketMinus ((fieldGate (-h)).mulVec ketMinus) b a := fun a b => by
    simp only [dimerVecStar, isingPhase_comm a b]; ring
  simp only [dimerExpectLeft, dimerExpect2, Fintype.sum_prod_type, Fin.sum_univ_two,
    twoSiteKron, pauliI, pauliY, hswap, h00, h01, h10, h11,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, zero_add, mul_one]
  simp only [map_mul, map_neg, map_add, map_sub, map_div₀, map_one, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal, conj_exp_I_mul, conj_exp_neg_I_mul]
  ring_nf
  simp only [Complex.I_pow_three]
  ring

lemma sdki_dimerExpect_XX_even (h : ℝ) :
    dimerExpect2 ketMinus ((fieldGate (-h)).mulVec ketMinus) (twoSiteKron pauliX pauliX) =
      (Real.cos (2 * h) : ℂ) := by
  obtain ⟨h00, h01, h10, h11⟩ := sdki_dimerVec_even_val h
  have hsum_exp : Complex.exp (((2 * h : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((-(2 * h) : ℝ) : ℂ) * Complex.I) = 2 * (Real.cos (2 * h) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hs2 : ((Real.sqrt 2 * (1 / 2) : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    have : (Real.sqrt 2 * (1 / 2) : ℝ) ^ 2 = 1 / 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [← Complex.ofReal_pow, this]; push_cast; rfl
  simp only [dimerExpect2, Fintype.sum_prod_type, Fin.sum_univ_two,
    twoSiteKron, pauliX, h00, h01, h10, h11,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, zero_add, mul_one]
  simp only [map_mul, map_neg, map_add, map_sub, map_div₀, map_one, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal, conj_exp_I_mul, conj_exp_neg_I_mul]
  rw [show (Real.cos (2 * h) : ℂ) = (Real.cos (2 * h) : ℂ) from rfl]
  ring_nf
  simp only [Complex.I_sq, sq_exp_I_mul, sq_exp_neg_I_mul, hs2]
  rw [show h * 2 = 2 * h by ring]
  linear_combination (1 / 2 : ℂ) * hsum_exp

lemma sdki_dimerExpect_XX_odd (h : ℝ) :
    dimerExpect2 ((fieldGate (-h)).mulVec ketMinus) ketMinus (twoSiteKron pauliX pauliX) =
      (Real.cos (2 * h) : ℂ) := by
  have hswap : ∀ a b : Fin 2,
      dimerVecStar ((fieldGate (-h)).mulVec ketMinus) ketMinus a b =
      dimerVecStar ketMinus ((fieldGate (-h)).mulVec ketMinus) b a := fun a b => by
    simp only [dimerVecStar, isingPhase_comm a b]; ring
  have hEq : dimerExpect2 ((fieldGate (-h)).mulVec ketMinus) ketMinus (twoSiteKron pauliX pauliX) =
      dimerExpect2 ketMinus ((fieldGate (-h)).mulVec ketMinus) (twoSiteKron pauliX pauliX) := by
    simp only [dimerExpect2, Fintype.sum_prod_type, Fin.sum_univ_two, twoSiteKron, pauliX, hswap]
    ring
  rw [hEq, sdki_dimerExpect_XX_even]

lemma sdki_dimerExpect_XY_even (h : ℝ) :
    dimerExpect2 ketMinus ((fieldGate (-h)).mulVec ketMinus) (twoSiteKron pauliX pauliY) =
      -(Real.sin (2 * h) : ℂ) := by
  obtain ⟨h00, h01, h10, h11⟩ := sdki_dimerVec_even_val h
  have hdiff_exp : Complex.exp (((2 * h : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(2 * h) : ℝ) : ℂ) * Complex.I) = 2 * Complex.I * (Real.sin (2 * h) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hs2 : ((Real.sqrt 2 * (1 / 2) : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    have : (Real.sqrt 2 * (1 / 2) : ℝ) ^ 2 = 1 / 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [← Complex.ofReal_pow, this]; push_cast; rfl
  simp only [dimerExpect2, Fintype.sum_prod_type, Fin.sum_univ_two,
    twoSiteKron, pauliX, pauliY, h00, h01, h10, h11,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, zero_add, one_mul]
  simp only [map_mul, map_neg, map_add, map_sub, map_div₀, map_one, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal, conj_exp_I_mul, conj_exp_neg_I_mul]
  ring_nf
  simp only [Complex.I_pow_three, sq_exp_I_mul, sq_exp_neg_I_mul, hs2]
  rw [show h * 2 = 2 * h by ring]
  linear_combination (Complex.I / 2 : ℂ) * hdiff_exp + (Real.sin (2 * h) : ℂ) * Complex.I_sq

lemma sdki_dimerExpect_XY_odd (h : ℝ) :
    dimerExpect2 ((fieldGate (-h)).mulVec ketMinus) ketMinus (twoSiteKron pauliX pauliY) = 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := sdki_dimerVec_even_val h
  have hswap : ∀ a b : Fin 2,
      dimerVecStar ((fieldGate (-h)).mulVec ketMinus) ketMinus a b =
      dimerVecStar ketMinus ((fieldGate (-h)).mulVec ketMinus) b a := fun a b => by
    simp only [dimerVecStar, isingPhase_comm a b]; ring
  simp only [dimerExpect2, Fintype.sum_prod_type, Fin.sum_univ_two,
    twoSiteKron, pauliX, pauliY, hswap, h00, h01, h10, h11,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, zero_add, one_mul]
  simp only [map_mul, map_neg, map_add, map_sub, map_div₀, map_one, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal, conj_exp_I_mul, conj_exp_neg_I_mul]
  ring_nf

theorem main1_part1b_sdki (h : ℝ) (L : ℕ) (hL : 4 ≤ L) (hEven : Even L) :
    (∃ φ : Config L → ℂ,
      isJointEigenvec (circuitUh L h) (shiftOp L) φ ∧
      (1 / 2 : ℝ) * |Real.cos (2 * h)| ≤
        ‖expectVal φ (embedTwoSite L (twoSiteKron pauliX pauliX) ⟨0, by omega⟩ ⟨1, by omega⟩)‖) ∧
    (∃ φ : Config L → ℂ,
      isJointEigenvec (circuitUh L h) (shiftOp L) φ ∧
      (1 / 4 : ℝ) * |Real.sin (2 * h)| ≤
        ‖expectVal φ (embedTwoSite L (twoSiteKron pauliX pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩)‖) := by
  let u := ketMinus
  let v := (fieldGate (-h)).mulVec ketMinus
  have hu : vecNormSq1 u = 1 := ketMinus_normSq
  have hv : vecNormSq1 v = 1 := by
    simpa [v] using (fieldGate_mulVec_normSq (-h) ketMinus).trans ketMinus_normSq
  let ψ := dimerEvenStar L u v
  have hψ_norm : isNormalized ψ := dimerEvenStar_normSq hEven u v hu hv
  have hS2 : (shiftOp L).mulVec ((shiftOp L).mulVec ψ) = ψ :=
    shiftOp_sq_dimerEvenStar hL hEven u v
  have hFv : (fieldGate h).mulVec v = ketMinus := by
    simp only [v, Matrix.mulVec_mulVec, ← fieldGate_add, add_neg_cancel, fieldGate_zero,
      Matrix.one_mulVec]
  have hXFu : pauliX.mulVec ((fieldGate h).mulVec u) = -v := pauliX_mulVec_fieldGate_ketMinus h
  have hstep1 : (circuitUh L h).mulVec ψ = (Complex.I ^ (L / 2)) • dimerOddStar L v u := by
    refine dimerEvenStar_step hL hEven (Real.pi / 4) h u v v u Complex.I ?_
    intro x y
    rw [hFv]
    have hs := sdki_two_site_left ((fieldGate h).mulVec u) x y
    rw [hXFu] at hs
    simp only [Pi.neg_apply] at hs
    linear_combination hs
  have hstep2 : (circuitUh L h).mulVec (dimerOddStar L v u) =
      (Complex.I ^ (L / 2)) • ψ := by
    refine dimerOddStar_step hL hEven (Real.pi / 4) h v u u v Complex.I ?_
    intro x y
    rw [hFv]
    have hs := sdki_two_site_right ((fieldGate h).mulVec u) x y
    rw [hXFu] at hs
    simp only [Pi.neg_apply] at hs
    linear_combination hs
  have hU2 : (circuitUh L h).mulVec ((circuitUh L h).mulVec ψ) =
      (Complex.I ^ (L / 2) * Complex.I ^ (L / 2)) • ψ := by
    rw [hstep1, Matrix.mulVec_smul, hstep2, smul_smul]
  have hc_norm : ‖Complex.I ^ (L / 2) * Complex.I ^ (L / 2)‖ = 1 := by
    simp [norm_pow]
  have hU : (circuitUh L h)ᴴ * circuitUh L h = 1 := circuitUbh_unitary L (Real.pi / 4) h
  have hUS : circuitUh L h * shiftOp L = shiftOp L * circuitUh L h :=
    (shiftOp_comm_circuitUbh L (Real.pi / 4) h).symm
  have hnext0 : nextSite L ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext; dsimp [nextSite]; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · have havg : ((1 / 2 : ℂ) * (expectVal ψ (bondAvg L (twoSiteKron pauliX pauliX)) +
        expectVal ((circuitUh L h).mulVec ψ) (bondAvg L (twoSiteKron pauliX pauliX)))) =
        ((1 / 2 : ℝ) * Real.cos (2 * h) : ℝ) := by
      rw [hstep1, expectVal_smul, show ‖Complex.I ^ (L / 2)‖ = 1 by simp [norm_pow],
        one_pow, Complex.ofReal_one, one_mul]
      rw [expectVal_bondAvg_dimerEvenStar hL hEven u v hu hv pauliX pauliX
            (Or.inl (sdki_dimerExpect_right_X h)),
          expectVal_bondAvg_dimerOddStar hL hEven v u hv hu pauliX pauliX
            (Or.inr (sdki_dimerExpect_left_X h)),
          sdki_dimerExpect_XX_even h, sdki_dimerExpect_XX_odd h]
      push_cast; ring
    have hb : (1 / 2 : ℝ) * |Real.cos (2 * h)| ≤
        ‖((1 / 2 : ℂ) * (expectVal ψ (bondAvg L (twoSiteKron pauliX pauliX)) +
          expectVal ((circuitUh L h).mulVec ψ) (bondAvg L (twoSiteKron pauliX pauliX))))‖ := by
      rw [havg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    obtain ⟨φ, hφ_e, hφ_b⟩ := exists_jointEigenvec_of_period_two (by omega : 0 < L)
      (circuitUh L h) hU hUS ψ hψ_norm hS2 _ hc_norm hU2 (twoSiteKron pauliX pauliX) _ hb
    exact ⟨φ, hφ_e, by simpa [hnext0] using hφ_b⟩
  · have havg : ((1 / 2 : ℂ) * (expectVal ψ (bondAvg L (twoSiteKron pauliX pauliY)) +
        expectVal ((circuitUh L h).mulVec ψ) (bondAvg L (twoSiteKron pauliX pauliY)))) =
        (-(1 / 4 : ℝ) * Real.sin (2 * h) : ℝ) := by
      rw [hstep1, expectVal_smul, show ‖Complex.I ^ (L / 2)‖ = 1 by simp [norm_pow],
        one_pow, Complex.ofReal_one, one_mul]
      rw [expectVal_bondAvg_dimerEvenStar hL hEven u v hu hv pauliX pauliY
            (Or.inl (sdki_dimerExpect_right_X h)),
          expectVal_bondAvg_dimerOddStar hL hEven v u hv hu pauliX pauliY
            (Or.inr (sdki_dimerExpect_left_Y h)),
          sdki_dimerExpect_XY_even h, sdki_dimerExpect_XY_odd h]
      push_cast; ring
    have hb : (1 / 4 : ℝ) * |Real.sin (2 * h)| ≤
        ‖((1 / 2 : ℂ) * (expectVal ψ (bondAvg L (twoSiteKron pauliX pauliY)) +
          expectVal ((circuitUh L h).mulVec ψ) (bondAvg L (twoSiteKron pauliX pauliY))))‖ := by
      rw [havg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    obtain ⟨φ, hφ_e, hφ_b⟩ := exists_jointEigenvec_of_period_two (by omega : 0 < L)
      (circuitUh L h) hU hUS ψ hψ_norm hS2 _ hc_norm hU2 (twoSiteKron pauliX pauliY) _ hb
    exact ⟨φ, hφ_e, by simpa [hnext0] using hφ_b⟩

end StrongETHCircuits.DimerScars
