import ChallengeDefs
import StrongETHCircuits.DimerScarsCZ
import StrongETHCircuits.GeneralCZScars.Part03

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.DimerScars
/-- Full theorem `cor:scarb`: for every `(b, h) ∈ ℝ²`, there exist a traceless Hermitian two-site
operator `O` with `OpNormLe O 2` and a constant `c > 0` independent of `L` witnessing failure of
strong ETH for `circuitUbh L b h` on all even rings `L ≥ 4`. -/
theorem cor_scarb (b h : ℝ) :
    ∃ (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (c : ℝ),
      O.IsHermitian ∧ O.trace = 0 ∧ OpNormLe O 2 ∧ 0 < c ∧
      ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
        ∃ φ : Config L → ℂ,
          isJointEigenvec (circuitUbh L b h) (shiftOp L) φ ∧
          c ≤ ‖expectVal φ (embedTwoSite L O ⟨0, by omega⟩ ⟨1, by omega⟩)‖ := by
  by_cases hcos2b : Real.cos (2 * b) = 0
  · exact cor_scarb_case_cos2b_zero b h hcos2b
  by_cases hcb : Real.cos b = 0
  · exact cor_scarb_case_cos_b_zero b h hcb
  by_cases hch : Real.cos h = 0
  · exact cor_scarb_case_cos_h_zero b h hch
  have hadd_ne : Real.cos b + Real.sin b ≠ 0 := by
    intro h0; apply hcos2b; rw [Real.cos_two_mul]
    have hsb : Real.sin b = -Real.cos b := by linarith
    have hcs := Real.cos_sq_add_sin_sq b; rw [hsb] at hcs; linarith
  have hsub_ne : Real.cos b - Real.sin b ≠ 0 := by
    intro h0; apply hcos2b; rw [Real.cos_two_mul]
    have hsb : Real.sin b = Real.cos b := by linarith
    have hcs := Real.cos_sq_add_sin_sq b; rw [hsb] at hcs; linarith
  have hT_eq : T_param b = (Real.cos b - Real.sin b) / (Real.cos b + Real.sin b) := by
    rw [T_param, Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq, hadd_ne]
  have hT_ne : T_param b ≠ 0 := by rw [hT_eq]; exact div_ne_zero hsub_ne hadd_ne
  -- Case 2: T > 0 and 4T > β_h²
  by_cases hcase2 : 0 < T_param b ∧ (beta_h b h) ^ 2 < 4 * T_param b
  · obtain ⟨hTpos, hdisc⟩ := hcase2
    let D : ℝ := 4 * T_param b - (beta_h b h) ^ 2
    have hDpos : 0 < D := by dsimp [D]; linarith
    let c : ℝ := D / (1 + T_param b) ^ 2
    have hcpos : 0 < c := by dsimp [c]; positivity
    let x := dimerRatioX b h
    let y := dimerRatioY b h
    have hx_norm_sq : ‖x‖ ^ 2 = T_param b := by
      have : x = ((Real.sqrt D / 2 : ℝ) : ℂ) + ((beta_h b h / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp [x, dimerRatioX, D]; push_cast; ring
      rw [this, Complex.sq_norm, Complex.normSq_add_mul_I]
      rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hDpos)]; dsimp [D]; ring
    have hx_ne : x ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at hx_norm_sq; linarith
    have hquad : x ^ 2 - Complex.I * (beta_h b h : ℂ) * x - (T_param b : ℂ) = 0 := by
      dsimp [x, dimerRatioX]; ring_nf; simp only [Complex.I_sq]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith : 0 ≤ T_param b * 4 - beta_h b h ^ 2)]
      push_cast; ring
    obtain ⟨hdx, hdy, hdnx, hdny, hprod_m⟩ := scarb_quad_mobius b h hcb hcos2b hch x hx_ne hquad
    obtain ⟨γ1, hγ1_norm, hγ1⟩ := scarb_step_of_prod b h hadd_ne x y hdx hdy hprod_m
    have hback_x : -mobius h (-mobius h x) = x := neg_mobius_neg_mobius h x hdx hdnx
    have hback_y : -mobius h (-mobius h y) = y := neg_mobius_neg_mobius h y hdy hdny
    have hprod_2 : mobius h (-mobius h x) * mobius h (-mobius h y) = -(T_param b : ℂ) := by
      have hxy : x * y = -(T_param b : ℂ) := by
        dsimp [x, y, dimerRatioY]; rw [mul_div_assoc', mul_neg, neg_div, mul_div_cancel_left₀ _ hx_ne]
      rw [show mobius h (-mobius h x) = -x by linear_combination -hback_x,
        show mobius h (-mobius h y) = -y by linear_combination -hback_y]
      simpa using hxy
    obtain ⟨γ2, hγ2_norm, hγ2⟩ := scarb_step_of_prod b h hadd_ne (-mobius h x) (-mobius h y) hdnx hdny hprod_2
    rw [hback_x, hback_y] at hγ2
    let u := qubitFromRatio x
    let v := qubitFromRatio y
    let a := qubitFromRatio (-mobius h x)
    let cv := qubitFromRatio (-mobius h y)
    have hZZ_even : expectVal1 u pauliZ * expectVal1 v pauliZ = (-(c : ℝ) : ℂ) := by
      have hux : x.re = Real.sqrt D / 2 := by
        have : x = ((Real.sqrt D / 2 : ℝ) : ℂ) + ((beta_h b h / 2 : ℝ) : ℂ) * Complex.I := by
          dsimp [x, dimerRatioX, D]; push_cast; ring
        rw [this]; simp
      have hy_conj : y = -conj x := by
        dsimp [y, dimerRatioY]
        have hxconj : x * conj x = (T_param b : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx_norm_sq]
        rw [div_eq_iff hx_ne]; linear_combination hxconj
      have hvy : y.re = -(Real.sqrt D / 2) := by rw [hy_conj]; simp [hux]
      have hy_norm : ‖y‖ ^ 2 = T_param b := by rw [hy_conj, norm_neg, Complex.norm_conj, hx_norm_sq]
      rw [show expectVal1 u pauliZ = _ from expectVal1_qubitFromRatio_Z x,
        show expectVal1 v pauliZ = _ from expectVal1_qubitFromRatio_Z y,
        hux, hvy, hx_norm_sq, hy_norm]
      have hden_ne : (1 + T_param b) ≠ 0 := by linarith
      have : (2 * (Real.sqrt D / 2) / (1 + T_param b)) * (2 * -(Real.sqrt D / 2) / (1 + T_param b)) = -c := by
        dsimp [c]; field_simp [hden_ne]; nlinarith [Real.sq_sqrt (le_of_lt hDpos)]
      exact_mod_cast this
    have hZZ_odd : expectVal1 a pauliZ * expectVal1 cv pauliZ = (-(c : ℝ) : ℂ) := by
      rw [show expectVal1 a pauliZ = -expectVal1 (qubitFromRatio (mobius h x)) pauliZ from (expectVal1_neg_ratio _).1,
        show expectVal1 cv pauliZ = -expectVal1 (qubitFromRatio (mobius h y)) pauliZ from (expectVal1_neg_ratio _).1,
        expectVal1_mobius_Z h x hdx, expectVal1_mobius_Z h y hdy]
      simpa using hZZ_even
    refine ⟨twoSiteKron pauliZ pauliZ, c,
      twoSiteKron_isHermitian pauliZ_isHermitian pauliZ_isHermitian,
      by rw [twoSiteKron_trace, pauliZ_trace, zero_mul],
      opNormLe_two_ZZ, hcpos, fun L hL hEven => ?_⟩
    have hstep1 : (circuitUbh L b h).mulVec (dimerEvenStar L u v) =
        (γ1 ^ (L / 2)) • dimerOddStar L a cv :=
      dimerEvenStar_step hL hEven b h u v a cv γ1 hγ1
    have hstep2 : (circuitUbh L b h).mulVec (dimerOddStar L a cv) =
        (γ2 ^ (L / 2)) • dimerEvenStar L u v :=
      dimerOddStar_step hL hEven b h a cv u v γ2 hγ2
    have hU2 : (circuitUbh L b h).mulVec ((circuitUbh L b h).mulVec (dimerEvenStar L u v)) =
        (γ1 ^ (L / 2) * γ2 ^ (L / 2)) • dimerEvenStar L u v := by
      rw [hstep1, Matrix.mulVec_smul, hstep2, smul_smul]
    have havg : ((1 / 2 : ℂ) * (expectVal (dimerEvenStar L u v) (bondAvg L (twoSiteKron pauliZ pauliZ)) +
        expectVal ((circuitUbh L b h).mulVec (dimerEvenStar L u v)) (bondAvg L (twoSiteKron pauliZ pauliZ)))) =
        (-(c : ℝ) : ℂ) := by
      rw [hstep1, expectVal_smul, show ‖γ1 ^ (L / 2)‖ = 1 by simp [norm_pow, hγ1_norm],
        one_pow, Complex.ofReal_one, one_mul,
        expectVal_bondAvg_ZZ_dimerEvenStar hL hEven u v (qubitFromRatio_normSq x) (qubitFromRatio_normSq y),
        expectVal_bondAvg_ZZ_dimerOddStar hL hEven a cv (qubitFromRatio_normSq _) (qubitFromRatio_normSq _),
        hZZ_even, hZZ_odd]
      ring
    have hnext0 : nextSite L ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      apply Fin.ext; dsimp [nextSite]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨φ, hφ_e, hφ_b⟩ := exists_jointEigenvec_of_period_two (by omega : 0 < L)
      (circuitUbh L b h) (circuitUbh_unitary L b h) (shiftOp_comm_circuitUbh L b h).symm
      (dimerEvenStar L u v) (dimerEvenStar_normSq hEven u v (qubitFromRatio_normSq x) (qubitFromRatio_normSq y))
      (shiftOp_sq_dimerEvenStar hL hEven u v)
      (γ1 ^ (L / 2) * γ2 ^ (L / 2)) (by simp [norm_pow, hγ1_norm, hγ2_norm]) hU2
      (twoSiteKron pauliZ pauliZ) c
      (by rw [havg, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hcpos)])
    exact ⟨φ, hφ_e, by simpa [hnext0] using hφ_b⟩
  -- Case 3: 4T ≤ β_h²
  · have hD3_nn : 0 ≤ (beta_h b h) ^ 2 - 4 * T_param b := by
      push Not at hcase2
      by_cases hTp : 0 < T_param b
      · linarith [hcase2 hTp]
      · linarith [sq_nonneg (beta_h b h)]
    let D3 : ℝ := (beta_h b h) ^ 2 - 4 * T_param b
    let qp : ℝ := (beta_h b h + Real.sqrt D3) / 2
    let qm : ℝ := (beta_h b h - Real.sqrt D3) / 2
    have hq_prod : qp * qm = T_param b := by
      dsimp [qp, qm]; nlinarith [Real.sq_sqrt hD3_nn]
    have hq_sum : qp + qm = beta_h b h := by dsimp [qp, qm]; ring
    let x : ℂ := Complex.I * (qp : ℂ)
    let y : ℂ := Complex.I * (qm : ℂ)
    have hqp_ne : qp ≠ 0 := fun h0 => hT_ne (by rw [← hq_prod, h0, zero_mul])
    have hx_ne : x ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hqp_ne)
    have hquad : x ^ 2 - Complex.I * (beta_h b h : ℂ) * x - (T_param b : ℂ) = 0 := by
      dsimp [x]; ring_nf; simp only [Complex.I_sq]
      have : -((qp : ℂ) ^ 2) + (beta_h b h : ℂ) * (qp : ℂ) - (T_param b : ℂ) = 0 := by
        rw [← hq_sum, ← hq_prod]; push_cast; ring
      linear_combination this
    have hy_eq : -(T_param b : ℂ) / x = y := by
      dsimp [x, y]; rw [← hq_prod]
      field_simp [Complex.I_ne_zero, (by exact_mod_cast hqp_ne : (qp : ℂ) ≠ 0)]
      simp only [Complex.I_sq]; push_cast; ring
    obtain ⟨hdx, hdy, hdnx, hdny, hprod_m⟩ := scarb_quad_mobius b h hcb hcos2b hch x hx_ne hquad
    rw [hy_eq] at hdy hdny hprod_m
    obtain ⟨γ1, hγ1_norm, hγ1⟩ := scarb_step_of_prod b h hadd_ne x y hdx hdy hprod_m
    have hback_x : -mobius h (-mobius h x) = x := neg_mobius_neg_mobius h x hdx hdnx
    have hback_y : -mobius h (-mobius h y) = y := neg_mobius_neg_mobius h y hdy hdny
    have hprod_2 : mobius h (-mobius h x) * mobius h (-mobius h y) = -(T_param b : ℂ) := by
      have hxy : x * y = -(T_param b : ℂ) := by
        dsimp [x, y]; rw [← hq_prod]; ring_nf; simp
      rw [show mobius h (-mobius h x) = -x by linear_combination -hback_x,
        show mobius h (-mobius h y) = -y by linear_combination -hback_y]
      simpa using hxy
    obtain ⟨γ2, hγ2_norm, hγ2⟩ := scarb_step_of_prod b h hadd_ne (-mobius h x) (-mobius h y) hdnx hdny hprod_2
    rw [hback_x, hback_y] at hγ2
    let d : ℝ := ((1 + T_param b) ^ 2 + 4 * T_param b - (beta_h b h) ^ 2) /
      ((1 - T_param b) ^ 2 + (beta_h b h) ^ 2)
    have hnot_both : Real.cos (2 * h) ≠ 0 ∨ d ≠ 0 := by
      by_contra hboth; push Not at hboth
      obtain ⟨hcos2h, hd0⟩ := hboth
      have hsin_sq : Real.sin h ^ 2 = Real.cos h ^ 2 := by
        have := Real.cos_two_mul h; rw [hcos2h] at this; linarith [Real.cos_sq_add_sin_sq h]
      have htan_sq : Real.tan h ^ 2 = 1 := by
        rw [Real.tan_eq_sin_div_cos, div_pow, hsin_sq, div_self (pow_ne_zero 2 hch)]
      have hbh_sq : (beta_h b h) ^ 2 = (1 - T_param b) ^ 2 := by
        rw [beta_h, mul_pow, htan_sq, one_mul]
      have hden_pos : 0 < (1 - T_param b) ^ 2 + (beta_h b h) ^ 2 := by
        by_contra h0; push Not at h0
        have h1 : 1 - T_param b = 0 := by nlinarith [sq_nonneg (1 - T_param b), sq_nonneg (beta_h b h)]
        have h2 : beta_h b h = 0 := by nlinarith [sq_nonneg (1 - T_param b), sq_nonneg (beta_h b h)]
        have hT1 : T_param b = 1 := by linarith
        exact hcase2 ⟨by rw [hT1]; norm_num, by rw [h2, hT1]; norm_num⟩
      have hnum0 : (1 + T_param b) ^ 2 + 4 * T_param b - (beta_h b h) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hd0).resolve_right (ne_of_gt hden_pos)
      exact hT_ne (by nlinarith [hbh_sq])
    let u := qubitFromRatio x
    let v := qubitFromRatio y
    let a := qubitFromRatio (-mobius h x)
    let cv := qubitFromRatio (-mobius h y)
    have hz_u : expectVal1 u pauliZ = 0 := by simp [u, expectVal1_qubitFromRatio_Z, x]
    have hz_v : expectVal1 v pauliZ = 0 := by simp [v, expectVal1_qubitFromRatio_Z, y]
    have hz_a : expectVal1 a pauliZ = 0 := by
      rw [show expectVal1 a pauliZ = -expectVal1 (qubitFromRatio (mobius h x)) pauliZ from (expectVal1_neg_ratio _).1,
        expectVal1_mobius_Z h x hdx, hz_u, neg_zero]
    have hz_c : expectVal1 cv pauliZ = 0 := by
      rw [show expectVal1 cv pauliZ = -expectVal1 (qubitFromRatio (mobius h y)) pauliZ from (expectVal1_neg_ratio _).1,
        expectVal1_mobius_Z h y hdy, hz_v, neg_zero]
    have hden_eq : (1 + qp ^ 2) * (1 + qm ^ 2) = (1 - T_param b) ^ 2 + (beta_h b h) ^ 2 := by
      have hq2 : qp ^ 2 + qm ^ 2 = (beta_h b h) ^ 2 - 2 * T_param b := by
        linear_combination (qp + qm + beta_h b h) * hq_sum - 2 * hq_prod
      linear_combination hq2 + (qp * qm + T_param b) * hq_prod
    have hXX_sub_YY_even : expectVal1 u pauliX * expectVal1 v pauliX -
        expectVal1 u pauliY * expectVal1 v pauliY = (Real.cos (2 * h) : ℂ) := by
      rw [show expectVal1 u pauliX = _ from expectVal1_qubitFromRatio_X_imag qp,
        show expectVal1 v pauliX = _ from expectVal1_qubitFromRatio_X_imag qm,
        show expectVal1 u pauliY = _ from expectVal1_qubitFromRatio_Y_imag qp,
        show expectVal1 v pauliY = _ from expectVal1_qubitFromRatio_Y_imag qm]
      have hreal : ((qp ^ 2 - 1) / (1 + qp ^ 2)) * ((qm ^ 2 - 1) / (1 + qm ^ 2)) -
          (2 * qp / (1 + qp ^ 2)) * (2 * qm / (1 + qm ^ 2)) = Real.cos (2 * h) := by
        have hq2 : qp ^ 2 + qm ^ 2 = (beta_h b h) ^ 2 - 2 * T_param b := by
          linear_combination (qp + qm + beta_h b h) * hq_sum - 2 * hq_prod
        have hnum : (qp ^ 2 - 1) * (qm ^ 2 - 1) - 4 * (qp * qm) = (1 - T_param b) ^ 2 - (beta_h b h) ^ 2 := by
          nlinarith [hq_prod, hq2]
        have hcos_rat : ((1 - T_param b) ^ 2 - (beta_h b h) ^ 2) /
            ((1 - T_param b) ^ 2 + (beta_h b h) ^ 2) = Real.cos (2 * h) := by
          rw [beta_h, Real.tan_eq_sin_div_cos, Real.cos_two_mul]
          have h1T : 1 - T_param b ≠ 0 := by
            intro h0
            have hT1 : T_param b = 1 := by linarith
            have hbh0 : beta_h b h = 0 := by rw [beta_h, h0, mul_zero]
            exact hcase2 ⟨by linarith, by rw [hbh0, hT1]; norm_num⟩
          have hcs := Real.cos_sq_add_sin_sq h
          field_simp [hch, h1T]
          linear_combination -(Real.cos h ^ 2 - Real.sin h ^ 2) * hcs - (Real.cos h ^ 2 + Real.sin h ^ 2) * hcs
        rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, hden_eq,
          show (qp ^ 2 - 1) * (qm ^ 2 - 1) - 2 * qp * (2 * qm) =
            (qp ^ 2 - 1) * (qm ^ 2 - 1) - 4 * (qp * qm) by ring, hnum, hcos_rat]
      exact_mod_cast hreal
    have hXY_add_YX_even : expectVal1 u pauliX * expectVal1 v pauliY +
        expectVal1 u pauliY * expectVal1 v pauliX = -(Real.sin (2 * h) : ℂ) := by
      rw [show expectVal1 u pauliX = _ from expectVal1_qubitFromRatio_X_imag qp,
        show expectVal1 v pauliX = _ from expectVal1_qubitFromRatio_X_imag qm,
        show expectVal1 u pauliY = _ from expectVal1_qubitFromRatio_Y_imag qp,
        show expectVal1 v pauliY = _ from expectVal1_qubitFromRatio_Y_imag qm]
      have hreal : ((qp ^ 2 - 1) / (1 + qp ^ 2)) * (2 * qm / (1 + qm ^ 2)) +
          (2 * qp / (1 + qp ^ 2)) * ((qm ^ 2 - 1) / (1 + qm ^ 2)) = -Real.sin (2 * h) := by
        have hnum : (qp ^ 2 - 1) * (2 * qm) + (2 * qp) * (qm ^ 2 - 1) = -2 * beta_h b h * (1 - T_param b) := by
          linear_combination -2 * (1 - T_param b) * hq_sum + 2 * (qp + qm) * hq_prod
        have hsin_rat : -2 * beta_h b h * (1 - T_param b) /
            ((1 - T_param b) ^ 2 + (beta_h b h) ^ 2) = -Real.sin (2 * h) := by
          rw [beta_h, Real.tan_eq_sin_div_cos, Real.sin_two_mul]
          have h1T : 1 - T_param b ≠ 0 := by
            intro h0
            have hT1 : T_param b = 1 := by linarith
            have hbh0 : beta_h b h = 0 := by rw [beta_h, h0, mul_zero]
            exact hcase2 ⟨by linarith, by rw [hbh0, hT1]; norm_num⟩
          have hcs := Real.cos_sq_add_sin_sq h
          field_simp [hch, h1T]
          linear_combination Real.sin h * hcs
        rw [div_mul_div_comm, div_mul_div_comm, ← add_div, hden_eq, hnum, hsin_rat]
      exact_mod_cast hreal
    have hXX_add_YY_even : expectVal1 u pauliX * expectVal1 v pauliX +
        expectVal1 u pauliY * expectVal1 v pauliY = (d : ℂ) := by
      rw [show expectVal1 u pauliX = _ from expectVal1_qubitFromRatio_X_imag qp,
        show expectVal1 v pauliX = _ from expectVal1_qubitFromRatio_X_imag qm,
        show expectVal1 u pauliY = _ from expectVal1_qubitFromRatio_Y_imag qp,
        show expectVal1 v pauliY = _ from expectVal1_qubitFromRatio_Y_imag qm]
      have hreal : ((qp ^ 2 - 1) / (1 + qp ^ 2)) * ((qm ^ 2 - 1) / (1 + qm ^ 2)) +
          (2 * qp / (1 + qp ^ 2)) * (2 * qm / (1 + qm ^ 2)) = d := by
        have hq2 : qp ^ 2 + qm ^ 2 = (beta_h b h) ^ 2 - 2 * T_param b := by nlinarith [hq_sum, hq_prod]
        have hnum : (qp ^ 2 - 1) * (qm ^ 2 - 1) + 4 * (qp * qm) =
            (1 + T_param b) ^ 2 + 4 * T_param b - (beta_h b h) ^ 2 := by
          nlinarith [hq_prod, hq2]
        rw [div_mul_div_comm, div_mul_div_comm, ← add_div, hden_eq,
          show (qp ^ 2 - 1) * (qm ^ 2 - 1) + 2 * qp * (2 * qm) =
            (qp ^ 2 - 1) * (qm ^ 2 - 1) + 4 * (qp * qm) by ring, hnum]
      exact_mod_cast hreal
    have hXX_sub_YY_odd : expectVal1 a pauliX * expectVal1 cv pauliX -
        expectVal1 a pauliY * expectVal1 cv pauliY = (Real.cos (2 * h) : ℂ) := by
      rw [show expectVal1 a pauliX = expectVal1 (qubitFromRatio (mobius h x)) pauliX from (expectVal1_neg_ratio _).2.1,
        show expectVal1 cv pauliX = expectVal1 (qubitFromRatio (mobius h y)) pauliX from (expectVal1_neg_ratio _).2.1,
        show expectVal1 a pauliY = -expectVal1 (qubitFromRatio (mobius h x)) pauliY from (expectVal1_neg_ratio _).2.2,
        show expectVal1 cv pauliY = -expectVal1 (qubitFromRatio (mobius h y)) pauliY from (expectVal1_neg_ratio _).2.2,
        (expectVal1_mobius_XY h x hdx).1, (expectVal1_mobius_XY h y hdy).1,
        (expectVal1_mobius_XY h x hdx).2, (expectVal1_mobius_XY h y hdy).2]
      have hcs : (Real.cos (2 * h) : ℂ) ^ 2 + (Real.sin (2 * h) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (2 * h)
      have heq :
          ((Real.cos (2 * h) : ℂ) * expectVal1 u pauliX - (Real.sin (2 * h) : ℂ) * expectVal1 u pauliY) *
            ((Real.cos (2 * h) : ℂ) * expectVal1 v pauliX - (Real.sin (2 * h) : ℂ) * expectVal1 v pauliY) -
          (-((Real.sin (2 * h) : ℂ) * expectVal1 u pauliX + (Real.cos (2 * h) : ℂ) * expectVal1 u pauliY)) *
            (-((Real.sin (2 * h) : ℂ) * expectVal1 v pauliX + (Real.cos (2 * h) : ℂ) * expectVal1 v pauliY)) =
          ((Real.cos (2 * h) : ℂ) ^ 2 - (Real.sin (2 * h) : ℂ) ^ 2) *
            (expectVal1 u pauliX * expectVal1 v pauliX - expectVal1 u pauliY * expectVal1 v pauliY) -
          2 * (Real.sin (2 * h) : ℂ) * (Real.cos (2 * h) : ℂ) *
            (expectVal1 u pauliX * expectVal1 v pauliY + expectVal1 u pauliY * expectVal1 v pauliX) := by ring
      rw [heq, hXX_sub_YY_even, hXY_add_YX_even]
      linear_combination (Real.cos (2 * h) : ℂ) * hcs
    have hXX_add_YY_odd : expectVal1 a pauliX * expectVal1 cv pauliX +
        expectVal1 a pauliY * expectVal1 cv pauliY = (d : ℂ) := by
      rw [show expectVal1 a pauliX = expectVal1 (qubitFromRatio (mobius h x)) pauliX from (expectVal1_neg_ratio _).2.1,
        show expectVal1 cv pauliX = expectVal1 (qubitFromRatio (mobius h y)) pauliX from (expectVal1_neg_ratio _).2.1,
        show expectVal1 a pauliY = -expectVal1 (qubitFromRatio (mobius h x)) pauliY from (expectVal1_neg_ratio _).2.2,
        show expectVal1 cv pauliY = -expectVal1 (qubitFromRatio (mobius h y)) pauliY from (expectVal1_neg_ratio _).2.2,
        (expectVal1_mobius_XY h x hdx).1, (expectVal1_mobius_XY h y hdy).1,
        (expectVal1_mobius_XY h x hdx).2, (expectVal1_mobius_XY h y hdy).2]
      have hcs : (Real.cos (2 * h) : ℂ) ^ 2 + (Real.sin (2 * h) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (2 * h)
      have heq :
          ((Real.cos (2 * h) : ℂ) * expectVal1 u pauliX - (Real.sin (2 * h) : ℂ) * expectVal1 u pauliY) *
            ((Real.cos (2 * h) : ℂ) * expectVal1 v pauliX - (Real.sin (2 * h) : ℂ) * expectVal1 v pauliY) +
          (-((Real.sin (2 * h) : ℂ) * expectVal1 u pauliX + (Real.cos (2 * h) : ℂ) * expectVal1 u pauliY)) *
            (-((Real.sin (2 * h) : ℂ) * expectVal1 v pauliX + (Real.cos (2 * h) : ℂ) * expectVal1 v pauliY)) =
          ((Real.cos (2 * h) : ℂ) ^ 2 + (Real.sin (2 * h) : ℂ) ^ 2) *
            (expectVal1 u pauliX * expectVal1 v pauliX + expectVal1 u pauliY * expectVal1 v pauliY) := by ring
      rw [heq, hcs, one_mul, hXX_add_YY_even]
    rcases hnot_both with hcos2h | hd_ne
    · refine ⟨twoSiteKron pauliX pauliX - twoSiteKron pauliY pauliY, (1 / 2 : ℝ) * |Real.cos (2 * h)|,
        (twoSiteKron_isHermitian pauliX_isHermitian pauliX_isHermitian).sub
          (twoSiteKron_isHermitian pauliY_isHermitian pauliY_isHermitian),
        by rw [Matrix.trace_sub, twoSiteKron_trace, twoSiteKron_trace, pauliX_trace, pauliY_trace]; simp,
        opNormLe_two_XX_sub_YY, by positivity, fun L hL hEven => ?_⟩
      have hstep1 : (circuitUbh L b h).mulVec (dimerEvenStar L u v) =
          (γ1 ^ (L / 2)) • dimerOddStar L a cv :=
        dimerEvenStar_step hL hEven b h u v a cv γ1 hγ1
      have hstep2 : (circuitUbh L b h).mulVec (dimerOddStar L a cv) =
          (γ2 ^ (L / 2)) • dimerEvenStar L u v :=
        dimerOddStar_step hL hEven b h a cv u v γ2 hγ2
      have hU2 : (circuitUbh L b h).mulVec ((circuitUbh L b h).mulVec (dimerEvenStar L u v)) =
          (γ1 ^ (L / 2) * γ2 ^ (L / 2)) • dimerEvenStar L u v := by
        rw [hstep1, Matrix.mulVec_smul, hstep2, smul_smul]
      have hsub_avg : ∀ (φ : Config L → ℂ),
          expectVal φ (bondAvg L (twoSiteKron pauliX pauliX - twoSiteKron pauliY pauliY)) =
          expectVal φ (bondAvg L (twoSiteKron pauliX pauliX)) -
          expectVal φ (bondAvg L (twoSiteKron pauliY pauliY)) := by
        intro φ
        have hsplit : ∀ j : Fin L,
            embedTwoSite L (twoSiteKron pauliX pauliX - twoSiteKron pauliY pauliY) j (nextSite L j) =
            embedTwoSite L (twoSiteKron pauliX pauliX) j (nextSite L j) -
            embedTwoSite L (twoSiteKron pauliY pauliY) j (nextSite L j) := by
          intro j; ext s t; simp only [embedTwoSite, Matrix.sub_apply]; split_ifs <;> ring
        simp only [bondAvg, expectVal, innerProd, Matrix.smul_mulVec, Matrix.sum_mulVec,
          Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hsplit, Matrix.sub_mulVec, Pi.sub_apply,
          Finset.sum_sub_distrib, mul_sub]
      have havg : ((1 / 2 : ℂ) * (expectVal (dimerEvenStar L u v) (bondAvg L (twoSiteKron pauliX pauliX - twoSiteKron pauliY pauliY)) +
          expectVal ((circuitUbh L b h).mulVec (dimerEvenStar L u v)) (bondAvg L (twoSiteKron pauliX pauliX - twoSiteKron pauliY pauliY)))) =
          ((1 / 2 : ℝ) * Real.cos (2 * h) : ℝ) := by
        rw [hstep1, expectVal_smul, show ‖γ1 ^ (L / 2)‖ = 1 by simp [norm_pow, hγ1_norm],
          one_pow, Complex.ofReal_one, one_mul, hsub_avg, hsub_avg,
          expectVal_bondAvg_dimerEvenStar hL hEven u v (qubitFromRatio_normSq x) (qubitFromRatio_normSq y) pauliX pauliX
            (Or.inl (dimerExpectRight_X_of_Z_zero u v hz_u)),
          expectVal_bondAvg_dimerEvenStar hL hEven u v (qubitFromRatio_normSq x) (qubitFromRatio_normSq y) pauliY pauliY
            (Or.inl (dimerExpectRight_Y_of_Z_zero u v hz_u)),
          expectVal_bondAvg_dimerOddStar hL hEven a cv (qubitFromRatio_normSq _) (qubitFromRatio_normSq _) pauliX pauliX
            (Or.inr (dimerExpectLeft_X_of_Z_zero a cv hz_c)),
          expectVal_bondAvg_dimerOddStar hL hEven a cv (qubitFromRatio_normSq _) (qubitFromRatio_normSq _) pauliY pauliY
            (Or.inr (dimerExpectLeft_Y_of_Z_zero a cv hz_c)),
          dimerExpect2_XX, dimerExpect2_YY, dimerExpect2_XX, dimerExpect2_YY]
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        linear_combination (1 / 4 : ℂ) * (hXX_sub_YY_even + hXX_sub_YY_odd)
      have hnext0 : nextSite L ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        apply Fin.ext; dsimp [nextSite]; exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨φ, hφ_e, hφ_b⟩ := exists_jointEigenvec_of_period_two (by omega : 0 < L)
        (circuitUbh L b h) (circuitUbh_unitary L b h) (shiftOp_comm_circuitUbh L b h).symm
        (dimerEvenStar L u v) (dimerEvenStar_normSq hEven u v (qubitFromRatio_normSq x) (qubitFromRatio_normSq y))
        (shiftOp_sq_dimerEvenStar hL hEven u v)
        (γ1 ^ (L / 2) * γ2 ^ (L / 2)) (by simp [norm_pow, hγ1_norm, hγ2_norm]) hU2
        (twoSiteKron pauliX pauliX - twoSiteKron pauliY pauliY) ((1 / 2 : ℝ) * |Real.cos (2 * h)|)
        (by rw [havg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
      exact ⟨φ, hφ_e, by simpa [hnext0] using hφ_b⟩
    · refine ⟨twoSiteKron pauliX pauliX + twoSiteKron pauliY pauliY, (1 / 2 : ℝ) * |d|,
        (twoSiteKron_isHermitian pauliX_isHermitian pauliX_isHermitian).add
          (twoSiteKron_isHermitian pauliY_isHermitian pauliY_isHermitian),
        by rw [Matrix.trace_add, twoSiteKron_trace, twoSiteKron_trace, pauliX_trace, pauliY_trace]; simp,
        opNormLe_two_XX_add_YY, by positivity, fun L hL hEven => ?_⟩
      have hstep1 : (circuitUbh L b h).mulVec (dimerEvenStar L u v) =
          (γ1 ^ (L / 2)) • dimerOddStar L a cv :=
        dimerEvenStar_step hL hEven b h u v a cv γ1 hγ1
      have hstep2 : (circuitUbh L b h).mulVec (dimerOddStar L a cv) =
          (γ2 ^ (L / 2)) • dimerEvenStar L u v :=
        dimerOddStar_step hL hEven b h a cv u v γ2 hγ2
      have hU2 : (circuitUbh L b h).mulVec ((circuitUbh L b h).mulVec (dimerEvenStar L u v)) =
          (γ1 ^ (L / 2) * γ2 ^ (L / 2)) • dimerEvenStar L u v := by
        rw [hstep1, Matrix.mulVec_smul, hstep2, smul_smul]
      have hadd_avg : ∀ (φ : Config L → ℂ),
          expectVal φ (bondAvg L (twoSiteKron pauliX pauliX + twoSiteKron pauliY pauliY)) =
          expectVal φ (bondAvg L (twoSiteKron pauliX pauliX)) +
          expectVal φ (bondAvg L (twoSiteKron pauliY pauliY)) := by
        intro φ
        have hsplit : ∀ j : Fin L,
            embedTwoSite L (twoSiteKron pauliX pauliX + twoSiteKron pauliY pauliY) j (nextSite L j) =
            embedTwoSite L (twoSiteKron pauliX pauliX) j (nextSite L j) +
            embedTwoSite L (twoSiteKron pauliY pauliY) j (nextSite L j) := by
          intro j; ext s t; simp only [embedTwoSite, Matrix.add_apply]; split_ifs <;> ring
        simp only [bondAvg, expectVal, innerProd, Matrix.smul_mulVec, Matrix.sum_mulVec,
          Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hsplit, Matrix.add_mulVec, Pi.add_apply,
          Finset.sum_add_distrib, mul_add]
      have havg : ((1 / 2 : ℂ) * (expectVal (dimerEvenStar L u v) (bondAvg L (twoSiteKron pauliX pauliX + twoSiteKron pauliY pauliY)) +
          expectVal ((circuitUbh L b h).mulVec (dimerEvenStar L u v)) (bondAvg L (twoSiteKron pauliX pauliX + twoSiteKron pauliY pauliY)))) =
          ((1 / 2 : ℝ) * d : ℝ) := by
        rw [hstep1, expectVal_smul, show ‖γ1 ^ (L / 2)‖ = 1 by simp [norm_pow, hγ1_norm],
          one_pow, Complex.ofReal_one, one_mul, hadd_avg, hadd_avg,
          expectVal_bondAvg_dimerEvenStar hL hEven u v (qubitFromRatio_normSq x) (qubitFromRatio_normSq y) pauliX pauliX
            (Or.inl (dimerExpectRight_X_of_Z_zero u v hz_u)),
          expectVal_bondAvg_dimerEvenStar hL hEven u v (qubitFromRatio_normSq x) (qubitFromRatio_normSq y) pauliY pauliY
            (Or.inl (dimerExpectRight_Y_of_Z_zero u v hz_u)),
          expectVal_bondAvg_dimerOddStar hL hEven a cv (qubitFromRatio_normSq _) (qubitFromRatio_normSq _) pauliX pauliX
            (Or.inr (dimerExpectLeft_X_of_Z_zero a cv hz_c)),
          expectVal_bondAvg_dimerOddStar hL hEven a cv (qubitFromRatio_normSq _) (qubitFromRatio_normSq _) pauliY pauliY
            (Or.inr (dimerExpectLeft_Y_of_Z_zero a cv hz_c)),
          dimerExpect2_XX, dimerExpect2_YY, dimerExpect2_XX, dimerExpect2_YY]
        push_cast; linear_combination (1 / 4 : ℂ) * (hXX_add_YY_even + hXX_add_YY_odd)
      have hnext0 : nextSite L ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        apply Fin.ext; dsimp [nextSite]; exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨φ, hφ_e, hφ_b⟩ := exists_jointEigenvec_of_period_two (by omega : 0 < L)
        (circuitUbh L b h) (circuitUbh_unitary L b h) (shiftOp_comm_circuitUbh L b h).symm
        (dimerEvenStar L u v) (dimerEvenStar_normSq hEven u v (qubitFromRatio_normSq x) (qubitFromRatio_normSq y))
        (shiftOp_sq_dimerEvenStar hL hEven u v)
        (γ1 ^ (L / 2) * γ2 ^ (L / 2)) (by simp [norm_pow, hγ1_norm, hγ2_norm]) hU2
        (twoSiteKron pauliX pauliX + twoSiteKron pauliY pauliY) ((1 / 2 : ℝ) * |d|)
        (by rw [havg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
      exact ⟨φ, hφ_e, by simpa [hnext0] using hφ_b⟩

/-! ## 6. Main Theorem 1(1a): Every Uniform Controlled-`Z` Circuit (`thm:cz`) -/

theorem main1_part1a_cz :
    ∀ (V : Matrix (Fin 2) (Fin 2) ℂ), V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      ∃ (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (c : ℝ),
        O.IsHermitian ∧ O.trace = 0 ∧ OpNormLe O 2 ∧ 0 < c ∧
        ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
          ∃ φ : Config L → ℂ,
            isJointEigenvec (circuitUV L V) (shiftOp L) φ ∧
            c ≤ ‖expectVal φ (embedTwoSite L O ⟨0, by omega⟩ ⟨1, by omega⟩)‖ := by
  intro V hV
  have hZ_unit : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliZ_isHermitian.eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliZ, Fin.sum_univ_two]
  let W : Matrix (Fin 2) (Fin 2) ℂ := V * pauliZ
  have hW_unit : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := mul_mem hV hZ_unit
  have hdet_norm : ‖W.det‖ = 1 := by
    have h1 : W * Wᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW_unit
    have hd := congr_arg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
    have hre : ‖W.det‖ ^ 2 = 1 := by
      have := congr_arg Complex.re hd
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
      exact_mod_cast this
    nlinarith [norm_nonneg W.det]
  let θ : ℝ := W.det.arg / 2
  let phase : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hphase_norm : ‖phase‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hphase_sq : phase ^ 2 = W.det := by
    calc phase ^ 2 = Complex.exp ((θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I) := by rw [sq, ← Complex.exp_add]
      _ = Complex.exp ((W.det.arg : ℂ) * Complex.I) := by congr 1; simp only [θ]; push_cast; ring
      _ = (‖W.det‖ : ℂ) * Complex.exp ((W.det.arg : ℂ) * Complex.I) := by rw [hdet_norm, Complex.ofReal_one, one_mul]
      _ = W.det := Complex.norm_mul_exp_arg_mul_I W.det
  have hphase_ne : phase ≠ 0 := by intro h; simp [h] at hphase_norm
  let W' : Matrix (Fin 2) (Fin 2) ℂ := phase⁻¹ • W
  have hW'_unit : W' ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    have hW'u : Wᴴ * W = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW_unit
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hW'u]
    have : star phase⁻¹ * phase⁻¹ = 1 := by
      rw [star_inv₀, Complex.star_def, ← mul_inv, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hphase_norm]; norm_num
    rw [this, one_smul]
  have hW'_det : W'.det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, ← hphase_sq]
    field_simp [hphase_ne]
  obtain ⟨a, b, c_ang, hEuler⟩ := su2_euler_decomp W' hW'_unit hW'_det
  have hW_eq : W = phase • (fieldGate a * kickGate b * fieldGate c_ang) := by
    rw [← hEuler]; simp [W', smul_smul, hphase_ne]
  obtain ⟨O, c_val, hO_herm, hO_tr, hO_norm, hc_pos, hO_ex⟩ := cor_scarb b (c_ang + a)
  let Fa : Matrix (Fin 2) (Fin 2) ℂ := fieldGate a
  have hFa_unit : Fa ∈ Matrix.unitaryGroup (Fin 2) ℂ := fieldGate_unitary a
  let O' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    twoSiteKron Fa Fa * O * (twoSiteKron Fa Fa)ᴴ
  have hFa_kron_unit : (twoSiteKron Fa Fa)ᴴ ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (twoSiteKron_unitary hFa_unit)
  refine ⟨O', c_val, ?_, ?_, ?_, hc_pos, fun L hL hEven => ?_⟩
  · have h := isHermitian_conj_unitary (twoSiteKron Fa Fa)ᴴ O hO_herm
    simpa [Matrix.conjTranspose_conjTranspose, O'] using h
  · have h := trace_conj_unitary_eq_zero (twoSiteKron Fa Fa)ᴴ O hFa_kron_unit hO_tr
    simpa [Matrix.conjTranspose_conjTranspose, O'] using h
  · have h := opNormLe_conj_unitary (twoSiteKron Fa Fa)ᴴ O hFa_kron_unit hO_norm
    simpa [Matrix.conjTranspose_conjTranspose, O'] using h
  · obtain ⟨φ, hφ_je, hφ_b⟩ := hO_ex L hL hEven
    let UFa := tensorPow L Fa
    have hUFa_unit : UFaᴴ * UFa = 1 := tensorPow_unitary L Fa hFa_unit
    let globalPhase : ℂ := Complex.exp (Complex.I * (Real.pi / 4)) ^ L * phase ^ L
    have hgp_ne : globalPhase ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero L (Complex.exp_ne_zero _)) (pow_ne_zero L hphase_ne)
    have hconj : UFaᴴ * circuitUV L V * UFa = globalPhase • circuitUbh L b (c_ang + a) := by
      have hcommZ : tensorPow L pauliZ * isingDLayer L = isingDLayer L * tensorPow L pauliZ :=
        (isingDLayer_comm_tensorPow_diag L pauliZ (fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp [pauliZ] at hij ⊢)).symm
      unfold circuitUV circuitUbh
      rw [czLayer_eq_isingDLayer_mul_Z L, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_assoc (tensorPow L V), ← hcommZ, ← Matrix.mul_assoc, ← tensorPow_mul]
      change UFaᴴ * (Complex.exp (Complex.I * (Real.pi / 4)) ^ L • (tensorPow L W * isingDLayer L)) * UFa = _
      rw [hW_eq]
      have htp_smul : tensorPow L (phase • (fieldGate a * kickGate b * fieldGate c_ang)) =
          (phase ^ L) • tensorPow L (fieldGate a * kickGate b * fieldGate c_ang) := by
        ext s t; simp [tensorPow, Finset.prod_mul_distrib, Finset.prod_const]
      rw [htp_smul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, tensorPow_mul]
      congr 1
      have hF_comm_D : ∀ x : ℝ, tensorPow L (fieldGate x) * isingDLayer L =
          isingDLayer L * tensorPow L (fieldGate x) := fun x =>
        (isingDLayer_comm_tensorPow_diag L (fieldGate x) (fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp [fieldGate_apply_01, fieldGate_apply_10] at hij ⊢)).symm
      calc UFaᴴ * (UFa * tensorPow L (kickGate b) * tensorPow L (fieldGate c_ang) * isingDLayer L) * UFa
          = (UFaᴴ * UFa) * tensorPow L (kickGate b) * (tensorPow L (fieldGate c_ang) * isingDLayer L) * UFa := by
              simp only [Matrix.mul_assoc]
        _ = tensorPow L (kickGate b) * isingDLayer L * (tensorPow L (fieldGate c_ang) * tensorPow L (fieldGate a)) := by
              rw [hUFa_unit, Matrix.one_mul, hF_comm_D c_ang]; simp only [Matrix.mul_assoc, UFa, Fa]
        _ = tensorPow L (kickGate b) * isingDLayer L * tensorPow L (fieldGate (c_ang + a)) := by
              rw [← tensorPow_mul, ← fieldGate_add]
    have hψ_je : isJointEigenvec (circuitUV L V) (shiftOp L) (UFa.mulVec φ) := by
      apply isJointEigenvec_of_conj_unitary (circuitUV L V) UFa hUFa_unit
        (shiftOp_comm_tensorPow L Fa).symm
      rw [hconj, isJointEigenvec_smul_iff globalPhase hgp_ne]
      exact hφ_je
    have hO_conj : (twoSiteKron Fa Fa)ᴴ * O' * twoSiteKron Fa Fa = O := by
      have h1 : (twoSiteKron Fa Fa)ᴴ * twoSiteKron Fa Fa = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (twoSiteKron_unitary hFa_unit)
      simp only [O', Matrix.mul_assoc, h1, Matrix.mul_one]
      rw [← Matrix.mul_assoc (twoSiteKron Fa Fa)ᴴ, h1, Matrix.one_mul]
    have h01ne : (⟨0, by omega⟩ : Fin L) ≠ ⟨1, by omega⟩ := by
      intro he; have := congr_arg Fin.val he; norm_num at this
    refine ⟨UFa.mulVec φ, hψ_je, ?_⟩
    rw [expectVal_conj_unitary,
      embedTwoSite_conj_tensorPow Fa hFa_unit O' ⟨0, by omega⟩ ⟨1, by omega⟩ h01ne,
      hO_conj]
    exact hφ_b

end StrongETHCircuits.DimerScars
