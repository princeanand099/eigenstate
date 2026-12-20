import ChallengeDefs
import StrongETHCircuits.DimerScarsCZ
import StrongETHCircuits.GeneralCZScars.Part02

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.DimerScars
/-- Case 1 (`cos (2 * b) = 0`): reduce to `main1_part1b_sdki` (conjugating by `Z^{⊗ L}` when `sin(2b) = -1`). -/
lemma cor_scarb_case_cos2b_zero (b h : ℝ) (hcos2b : Real.cos (2 * b) = 0) :
    ∃ (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (c : ℝ),
      O.IsHermitian ∧ O.trace = 0 ∧ OpNormLe O 2 ∧ 0 < c ∧
      ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
        ∃ φ : Config L → ℂ,
          isJointEigenvec (circuitUbh L b h) (shiftOp L) φ ∧
          c ≤ ‖expectVal φ (embedTwoSite L O ⟨0, by omega⟩ ⟨1, by omega⟩)‖ := by
  have htrig : Real.cos b ^ 2 = Real.sin b ^ 2 := by
    have h1 := Real.cos_two_mul b
    have h2 := Real.cos_sq_add_sin_sq b
    rw [hcos2b] at h1; linarith
  have hcs : Real.cos b ^ 2 + Real.sin b ^ 2 = 1 := Real.cos_sq_add_sin_sq b
  have hcb_sq : Real.cos b ^ 2 = 1 / 2 := by linarith
  have hsign : Real.cos b = Real.sin b ∨ Real.cos b = -Real.sin b :=
    sq_eq_sq_iff_eq_or_eq_neg.mp htrig
  have hscale : (Real.sqrt 2 * Real.cos b) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hcb_sq]; norm_num
  have hpos_c : 0 < max ((1 / 2 : ℝ) * |Real.cos (2 * h)|) ((1 / 4 : ℝ) * |Real.sin (2 * h)|) := by
    by_contra hn; push Not at hn
    have h1 : |Real.cos (2 * h)| = 0 := by linarith [le_trans (le_max_left _ _) hn, abs_nonneg (Real.cos (2 * h))]
    have h2 : |Real.sin (2 * h)| = 0 := by linarith [le_trans (le_max_right _ _) hn, abs_nonneg (Real.sin (2 * h))]
    have hc0 : Real.cos (2 * h) = 0 := abs_eq_zero.mp h1
    have hs0 : Real.sin (2 * h) = 0 := abs_eq_zero.mp h2
    have := Real.cos_sq_add_sin_sq (2 * h); rw [hc0, hs0] at this; norm_num at this
  let μ : ℂ := ((Real.sqrt 2 * Real.cos b : ℝ) : ℂ)
  have hμ_norm : ‖μ‖ = 1 := by
    simp only [μ, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [sq_abs (Real.sqrt 2 * Real.cos b), abs_nonneg (Real.sqrt 2 * Real.cos b)]
  have hμ_ne : μ ≠ 0 := by intro he; simp [he] at hμ_norm
  have hsq2 : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 := by
    have : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    exact_mod_cast this
  have helper : ∀ (L : ℕ) (hL : 4 ≤ L) (hEven : Even L) (φ : Config L → ℂ),
      isJointEigenvec (circuitUh L h) (shiftOp L) φ →
      ∃ ψ : Config L → ℂ,
        isJointEigenvec (circuitUbh L b h) (shiftOp L) ψ ∧
        expectVal ψ (embedTwoSite L (twoSiteKron pauliX pauliX) ⟨0, by omega⟩ ⟨1, by omega⟩) =
        expectVal φ (embedTwoSite L (twoSiteKron pauliX pauliX) ⟨0, by omega⟩ ⟨1, by omega⟩) ∧
        expectVal ψ (embedTwoSite L (twoSiteKron pauliX pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩) =
        expectVal φ (embedTwoSite L (twoSiteKron pauliX pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    intro L hL hEven φ hφ
    rcases hsign with hpos | hneg
    · have hK : kickGate b = μ • kickGate (Real.pi / 4) := by
        have hsq2c : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) = 1 := by
          exact_mod_cast (by
            have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            linarith : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1)
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul,
            kickGate_apply_00, kickGate_apply_01, kickGate_apply_10, kickGate_apply_11,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
            μ, hpos] <;>
          simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        · linear_combination -(Real.sin b : ℂ) * hsq2c
        · linear_combination Complex.I * (Real.sin b : ℂ) * hsq2c
        · linear_combination Complex.I * (Real.sin b : ℂ) * hsq2c
        · linear_combination -(Real.sin b : ℂ) * hsq2c
      have hU_eq : circuitUbh L b h = (μ ^ L) • circuitUh L h := by
        unfold circuitUbh circuitUh
        have htp : tensorPow L (μ • kickGate (Real.pi / 4)) = (μ ^ L) • tensorPow L (kickGate (Real.pi / 4)) := by
          ext s t; simp [tensorPow, Finset.prod_mul_distrib, Finset.prod_const]
        rw [hK, htp, Matrix.smul_mul, Matrix.smul_mul]
        rfl
      refine ⟨φ, ?_, rfl, rfl⟩
      rw [hU_eq, isJointEigenvec_smul_iff (μ ^ L) (pow_ne_zero L hμ_ne)]
      exact hφ
    · have hK : kickGate b = μ • (pauliZ * kickGate (Real.pi / 4) * pauliZ) := by
        have hsq2c : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) = 1 := by
          exact_mod_cast (by
            have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            linarith : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1)
        rw [kickGate_neg_mul_Z]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul,
            kickGate_apply_00, kickGate_apply_01, kickGate_apply_10, kickGate_apply_11,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
            μ, hneg] <;>
          simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg]
        · linear_combination (Real.sin b : ℂ) * hsq2c
        · linear_combination Complex.I * (Real.sin b : ℂ) * hsq2c
        · linear_combination Complex.I * (Real.sin b : ℂ) * hsq2c
        · linear_combination (Real.sin b : ℂ) * hsq2c
      have hZ_unit : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliZ_isHermitian.eq]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pauliZ, Fin.sum_univ_two]
      have hU_eq : (tensorPow L pauliZ)ᴴ * circuitUbh L b h * tensorPow L pauliZ = (μ ^ L) • circuitUh L h := by
        have htpZ : (tensorPow L pauliZ)ᴴ = tensorPow L pauliZ := by
          rw [tensorPow_conjTranspose, pauliZ_isHermitian.eq]
        have htp : tensorPow L (μ • (pauliZ * kickGate (Real.pi / 4) * pauliZ)) =
            (μ ^ L) • (tensorPow L pauliZ * tensorPow L (kickGate (Real.pi / 4)) * tensorPow L pauliZ) := by
          have : tensorPow L (μ • (pauliZ * kickGate (Real.pi / 4) * pauliZ)) =
              (μ ^ L) • tensorPow L (pauliZ * kickGate (Real.pi / 4) * pauliZ) := by
            ext s t; simp [tensorPow, Finset.prod_mul_distrib, Finset.prod_const]
          rw [this, tensorPow_mul, tensorPow_mul]
        have hZ_comm_D : tensorPow L pauliZ * isingDLayer L = isingDLayer L * tensorPow L pauliZ :=
          (isingDLayer_comm_tensorPow_diag L pauliZ (fun i j hij => by
            fin_cases i <;> fin_cases j <;> simp_all [pauliZ])).symm
        have hZ_comm_F : tensorPow L pauliZ * tensorPow L (fieldGate h) =
            tensorPow L (fieldGate h) * tensorPow L pauliZ := by
          rw [← tensorPow_mul, ← tensorPow_mul]; congr 1
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, fieldGate_apply_00, fieldGate_apply_01,
              fieldGate_apply_10, fieldGate_apply_11]
        have hZZ : tensorPow L pauliZ * tensorPow L pauliZ = 1 := by
          have hu := tensorPow_unitary L pauliZ hZ_unit
          rwa [htpZ] at hu
        unfold circuitUbh circuitUh
        rw [hK, htp, htpZ]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        congr 1
        calc tensorPow L pauliZ * (tensorPow L pauliZ * (tensorPow L (kickGate (Real.pi / 4)) *
                (tensorPow L pauliZ * (isingDLayer L * (tensorPow L (fieldGate h) * tensorPow L pauliZ)))))
            = (tensorPow L pauliZ * tensorPow L pauliZ) * tensorPow L (kickGate (Real.pi / 4)) *
                (isingDLayer L * (tensorPow L (fieldGate h) * (tensorPow L pauliZ * tensorPow L pauliZ))) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (tensorPow L pauliZ) (isingDLayer L), hZ_comm_D,
                  Matrix.mul_assoc (isingDLayer L),
                  ← Matrix.mul_assoc (tensorPow L pauliZ) (tensorPow L (fieldGate h)), hZ_comm_F]
                simp only [Matrix.mul_assoc]
          _ = tensorPow L (kickGate (Real.pi / 4)) * isingDLayer L * tensorPow L (fieldGate h) := by
                rw [hZZ, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hψ_je : isJointEigenvec (circuitUbh L b h) (shiftOp L) ((tensorPow L pauliZ).mulVec φ) := by
        apply isJointEigenvec_of_conj_unitary (circuitUbh L b h) (tensorPow L pauliZ)
          (tensorPow_unitary L pauliZ hZ_unit) (shiftOp_comm_tensorPow L pauliZ).symm
        rw [hU_eq, isJointEigenvec_smul_iff (μ ^ L) (pow_ne_zero L hμ_ne)]
        exact hφ
      have hZXX : (twoSiteKron pauliZ pauliZ)ᴴ * twoSiteKron pauliX pauliX * twoSiteKron pauliZ pauliZ =
          twoSiteKron pauliX pauliX := by
        ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          simp [Matrix.mul_apply, twoSiteKron_conjTranspose, twoSiteKron, pauliZ, pauliX,
            Fintype.sum_prod_type, Fin.sum_univ_two]
      have hZXY : (twoSiteKron pauliZ pauliZ)ᴴ * twoSiteKron pauliX pauliY * twoSiteKron pauliZ pauliZ =
          twoSiteKron pauliX pauliY := by
        ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          simp [Matrix.mul_apply, twoSiteKron_conjTranspose, twoSiteKron, pauliZ, pauliX, pauliY,
            Fintype.sum_prod_type, Fin.sum_univ_two]
      have h01ne : (⟨0, by omega⟩ : Fin L) ≠ ⟨1, by omega⟩ := by
        intro he; have := congr_arg Fin.val he; norm_num at this
      refine ⟨(tensorPow L pauliZ).mulVec φ, hψ_je, ?_, ?_⟩
      · rw [expectVal_conj_unitary, embedTwoSite_conj_tensorPow pauliZ hZ_unit _ _ _ h01ne, hZXX]
      · rw [expectVal_conj_unitary, embedTwoSite_conj_tensorPow pauliZ hZ_unit _ _ _ h01ne, hZXY]
  by_cases hcmp : (1 / 4 : ℝ) * |Real.sin (2 * h)| ≤ (1 / 2 : ℝ) * |Real.cos (2 * h)|
  · refine ⟨twoSiteKron pauliX pauliX, (1 / 2 : ℝ) * |Real.cos (2 * h)|,
      twoSiteKron_isHermitian pauliX_isHermitian pauliX_isHermitian,
      by rw [twoSiteKron_trace, pauliX_trace, zero_mul],
      opNormLe_two_XX, by rwa [max_eq_left hcmp] at hpos_c, fun L hL hEven => ?_⟩
    obtain ⟨⟨φ, hφ_je, hφ_b⟩, _⟩ := main1_part1b_sdki h L hL hEven
    obtain ⟨ψ, hψ_je, hψ_xx, _⟩ := helper L hL hEven φ hφ_je
    exact ⟨ψ, hψ_je, by rwa [hψ_xx]⟩
  · push Not at hcmp
    refine ⟨twoSiteKron pauliX pauliY, (1 / 4 : ℝ) * |Real.sin (2 * h)|,
      twoSiteKron_isHermitian pauliX_isHermitian pauliY_isHermitian,
      by rw [twoSiteKron_trace, pauliX_trace, zero_mul],
      opNormLe_two_XY, by rwa [max_eq_right (le_of_lt hcmp)] at hpos_c, fun L hL hEven => ?_⟩
    obtain ⟨_, ⟨φ, hφ_je, hφ_b⟩⟩ := main1_part1b_sdki h L hL hEven
    obtain ⟨ψ, hψ_je, _, hψ_xy⟩ := helper L hL hEven φ hφ_je
    exact ⟨ψ, hψ_je, by rwa [hψ_xy]⟩

/-- Case 4 (`cos h = 0`): `u = |−⟩, v = |+⟩`, `O = X⊗X - Y⊗Y`, bound `1/2`. -/
lemma cor_scarb_case_cos_h_zero (b h : ℝ) (hch : Real.cos h = 0) :
    ∃ (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (c : ℝ),
      O.IsHermitian ∧ O.trace = 0 ∧ OpNormLe O 2 ∧ 0 < c ∧
      ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
        ∃ φ : Config L → ℂ,
          isJointEigenvec (circuitUbh L b h) (shiftOp L) φ ∧
          c ≤ ‖expectVal φ (embedTwoSite L O ⟨0, by omega⟩ ⟨1, by omega⟩)‖ := by
  let ketPlus : Fin 2 → ℂ := ![(1 / Real.sqrt 2 : ℝ), (1 / Real.sqrt 2 : ℝ)]
  have hplus_norm : vecNormSq1 ketPlus = 1 := by
    simp only [vecNormSq1, Fin.sum_univ_two, ketPlus, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hminus_norm : vecNormSq1 ketMinus = 1 := ketMinus_normSq
  have hsin_abs : |Real.sin h| = 1 := by
    have := Real.cos_sq_add_sin_sq h; rw [hch] at this
    nlinarith [sq_abs (Real.sin h), abs_nonneg (Real.sin h)]
  have hFp : (fieldGate h).mulVec ketPlus = (-Complex.I * (Real.sin h : ℂ)) • ketMinus := by
    funext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fieldGate_apply_00, fieldGate_apply_01,
        fieldGate_apply_10, fieldGate_apply_11, ketPlus, ketMinus,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hch]
  have hFm : (fieldGate h).mulVec ketMinus = (-Complex.I * (Real.sin h : ℂ)) • ketPlus := by
    funext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fieldGate_apply_00, fieldGate_apply_01,
        fieldGate_apply_10, fieldGate_apply_11, ketPlus, ketMinus,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hch]
  have htwo_mp : ∀ x y : Fin 2,
      isingPhase x y * (∑ r : Fin 2, ∑ t : Fin 2,
        kickGate b x r * kickGate b y t * isingPhase r t * ketMinus r * ketPlus t) =
      (-Complex.I) * ketPlus x * ketMinus y := by
    have hs : ((Real.sqrt 2 * (1 / 2) : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; norm_num
    have hcs : (Real.cos b : ℂ) ^ 2 + (Real.sin b : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq b
    have hsq_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    intro x y; fin_cases x <;> fin_cases y <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two,
        kickGate_apply_00, kickGate_apply_01, kickGate_apply_10, kickGate_apply_11,
        isingPhase_00, isingPhase_01, isingPhase_10, isingPhase_11,
        ketMinus, ketPlus, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_one] <;>
      (field_simp [hsq_ne]; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three, hI4, hs2])
    · have hcs_c : Complex.cos (b : ℂ) ^ 2 + Complex.sin (b : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq b
      push_cast; linear_combination -4 * Complex.I * hcs_c
    · have hcs_c : Complex.cos (b : ℂ) ^ 2 + Complex.sin (b : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq b
      push_cast; linear_combination 4 * Complex.I * hcs_c
    · have hcs_c : Complex.cos (b : ℂ) ^ 2 + Complex.sin (b : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq b
      push_cast; linear_combination -4 * Complex.I * hcs_c
    · have hcs_c : Complex.cos (b : ℂ) ^ 2 + Complex.sin (b : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq b
      push_cast; linear_combination 4 * Complex.I * hcs_c
  have htwo_pm : ∀ x y : Fin 2,
      isingPhase x y * (∑ r : Fin 2, ∑ t : Fin 2,
        kickGate b x r * kickGate b y t * isingPhase r t * ketPlus r * ketMinus t) =
      (-Complex.I) * ketMinus x * ketPlus y := by
    intro x y
    have hswap : ∑ r : Fin 2, ∑ t : Fin 2,
        kickGate b x r * kickGate b y t * isingPhase r t * ketPlus r * ketMinus t =
      ∑ r : Fin 2, ∑ t : Fin 2,
        kickGate b y r * kickGate b x t * isingPhase r t * ketMinus r * ketPlus t := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by
        rw [isingPhase_comm t r]; ring
    rw [isingPhase_comm x y, hswap, htwo_mp y x]; ring
  let γ : ℂ := (-Complex.I * (Real.sin h : ℂ)) ^ 2 * (-Complex.I)
  have hγ_norm : ‖γ‖ = 1 := by
    dsimp [γ]; rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hsin_abs]
    norm_num
  have hpm_Z : expectVal1 ketMinus pauliZ = 0 ∧ expectVal1 ketPlus pauliZ = 0 := by
    constructor <;> simp [expectVal1, Fin.sum_univ_two, Matrix.mulVec, dotProduct, pauliZ,
      ketMinus, ketPlus]
  have hpm_X : expectVal1 ketMinus pauliX = -1 ∧ expectVal1 ketPlus pauliX = 1 := by
    have hs : (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = 1 / 2 := by
      have hsq : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hsq_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hsq_ne]; rw [sq]; exact hsq.symm
    constructor
    · simp only [expectVal1, Fin.sum_univ_two, Matrix.mulVec, dotProduct, pauliX, ketMinus,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
        zero_mul, add_zero, zero_add, one_mul, map_neg, Complex.conj_ofReal]
      push_cast; linear_combination -2 * hs
    · simp only [expectVal1, Fin.sum_univ_two, Matrix.mulVec, dotProduct, pauliX, ketPlus,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
        zero_mul, add_zero, zero_add, one_mul, Complex.conj_ofReal]
      push_cast; linear_combination 2 * hs
  have hpm_Y : expectVal1 ketMinus pauliY = 0 ∧ expectVal1 ketPlus pauliY = 0 := by
    constructor <;> simp [expectVal1, Fin.sum_univ_two, Matrix.mulVec, dotProduct, pauliY,
      ketMinus, ketPlus]
  refine ⟨twoSiteKron pauliX pauliX - twoSiteKron pauliY pauliY, 1 / 2,
    (twoSiteKron_isHermitian pauliX_isHermitian pauliX_isHermitian).sub
      (twoSiteKron_isHermitian pauliY_isHermitian pauliY_isHermitian),
    by rw [Matrix.trace_sub, twoSiteKron_trace, twoSiteKron_trace, pauliX_trace, pauliY_trace]; simp,
    opNormLe_two_XX_sub_YY, by norm_num, fun L hL hEven => ?_⟩
  let ψ := dimerEvenStar L ketMinus ketPlus
  have hstep1 : (circuitUbh L b h).mulVec ψ = (γ ^ (L / 2)) • dimerOddStar L ketPlus ketMinus := by
    refine dimerEvenStar_step hL hEven b h ketMinus ketPlus ketPlus ketMinus γ ?_
    intro x y; rw [hFp, hFm]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpull : ∑ r : Fin 2, ∑ t : Fin 2,
        kickGate b x r * kickGate b y t * isingPhase r t *
          ((-Complex.I * (Real.sin h : ℂ)) * ketMinus r) *
          ((-Complex.I * (Real.sin h : ℂ)) * ketPlus t) =
      (-Complex.I * (Real.sin h : ℂ)) ^ 2 *
        ∑ r : Fin 2, ∑ t : Fin 2,
          kickGate b x r * kickGate b y t * isingPhase r t * ketMinus r * ketPlus t := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun t _ => by ring
    rw [hpull, mul_left_comm, htwo_mp x y]
    simp only [γ]; ring
  have hstep2 : (circuitUbh L b h).mulVec (dimerOddStar L ketPlus ketMinus) =
      (γ ^ (L / 2)) • ψ := by
    refine dimerOddStar_step hL hEven b h ketPlus ketMinus ketMinus ketPlus γ ?_
    intro x y; rw [hFp, hFm]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpull : ∑ r : Fin 2, ∑ t : Fin 2,
        kickGate b x r * kickGate b y t * isingPhase r t *
          ((-Complex.I * (Real.sin h : ℂ)) * ketPlus r) *
          ((-Complex.I * (Real.sin h : ℂ)) * ketMinus t) =
      (-Complex.I * (Real.sin h : ℂ)) ^ 2 *
        ∑ r : Fin 2, ∑ t : Fin 2,
          kickGate b x r * kickGate b y t * isingPhase r t * ketPlus r * ketMinus t := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun t _ => by ring
    rw [hpull, mul_left_comm, htwo_pm x y]
    simp only [γ]; ring
  have hU2 : (circuitUbh L b h).mulVec ((circuitUbh L b h).mulVec ψ) =
      (γ ^ (L / 2) * γ ^ (L / 2)) • ψ := by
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
      Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  have havg : ((1 / 2 : ℂ) * (expectVal ψ (bondAvg L (twoSiteKron pauliX pauliX - twoSiteKron pauliY pauliY)) +
      expectVal ((circuitUbh L b h).mulVec ψ) (bondAvg L (twoSiteKron pauliX pauliX - twoSiteKron pauliY pauliY)))) =
      (-1 / 2 : ℂ) := by
    rw [hstep1, expectVal_smul, show ‖γ ^ (L / 2)‖ = 1 by simp [norm_pow, hγ_norm],
      one_pow, Complex.ofReal_one, one_mul, hsub_avg, hsub_avg,
      expectVal_bondAvg_dimerEvenStar hL hEven ketMinus ketPlus hminus_norm hplus_norm pauliX pauliX
        (Or.inl (dimerExpectRight_X_of_Z_zero ketMinus ketPlus hpm_Z.1)),
      expectVal_bondAvg_dimerEvenStar hL hEven ketMinus ketPlus hminus_norm hplus_norm pauliY pauliY
        (Or.inl (dimerExpectRight_Y_of_Z_zero ketMinus ketPlus hpm_Z.1)),
      expectVal_bondAvg_dimerOddStar hL hEven ketPlus ketMinus hplus_norm hminus_norm pauliX pauliX
        (Or.inr (dimerExpectLeft_X_of_Z_zero ketPlus ketMinus hpm_Z.1)),
      expectVal_bondAvg_dimerOddStar hL hEven ketPlus ketMinus hplus_norm hminus_norm pauliY pauliY
        (Or.inr (dimerExpectLeft_Y_of_Z_zero ketPlus ketMinus hpm_Z.1)),
      dimerExpect2_XX, dimerExpect2_YY, dimerExpect2_XX, dimerExpect2_YY,
      hpm_X.1, hpm_X.2, hpm_Y.1, hpm_Y.2]
    norm_num
  have hnext0 : nextSite L ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext; dsimp [nextSite]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨φ, hφ_e, hφ_b⟩ := exists_jointEigenvec_of_period_two (by omega : 0 < L)
    (circuitUbh L b h) (circuitUbh_unitary L b h) (shiftOp_comm_circuitUbh L b h).symm
    ψ (dimerEvenStar_normSq hEven ketMinus ketPlus hminus_norm hplus_norm)
    (shiftOp_sq_dimerEvenStar hL hEven ketMinus ketPlus)
    (γ ^ (L / 2) * γ ^ (L / 2)) (by simp [norm_pow, hγ_norm]) hU2
    (twoSiteKron pauliX pauliX - twoSiteKron pauliY pauliY) (1 / 2)
    (by rw [havg]; norm_num)
  exact ⟨φ, hφ_e, by simpa [hnext0] using hφ_b⟩


end StrongETHCircuits.DimerScars
