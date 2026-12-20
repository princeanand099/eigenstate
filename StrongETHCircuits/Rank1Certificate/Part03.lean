import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder
import StrongETHCircuits.Rank1Certificate.Part02

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits
lemma rank1_case_sin_nonzero (h : ℝ) (hs_ne : Real.sin h ≠ 0) (ω : InfChainState)
    (hinv : isTauShiftInvariant h ω) :
    ‖ω.toFun pauliZ0‖ ≤ lambdaBound h := by
  set s : ℝ := |Real.sin h|
  have hs_pos : 0 < s := abs_pos.mpr hs_ne
  have hs_le1 : s ≤ 1 := Real.abs_sin_le_one h
  set u : ℝ := Real.sqrt ((1 + 3 * s) / (2 * (1 + s)))
  have hu_sq : u ^ 2 = (1 + 3 * s) / (2 * (1 + s)) :=
    Real.sq_sqrt (by positivity)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_le1 : u ^ 2 ≤ 1 := by
    rw [hu_sq, div_le_one (by positivity)]; linarith
  have hlam : lambdaBound h = 1 / (2 * Real.sqrt 2 * u) := by
    unfold lambdaBound
    have : (1 + s) / (1 + 3 * s) = (2 * u ^ 2)⁻¹ := by
      rw [hu_sq]; field_simp [show (1 + 3 * s) ≠ 0 by positivity, show (1 + s) ≠ 0 by positivity]
    rw [show |Real.sin h| = s from rfl, this, Real.sqrt_inv,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (le_of_lt hu_pos)]
    field_simp [hu_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  set η : ℝ := if 0 ≤ Real.sin h * Real.cos h then -1 else 1
  set σ : ℝ := if 0 ≤ Real.sin h then 1 else -1
  have hη_sq : η ^ 2 = 1 := by unfold η; split_ifs <;> norm_num
  have hη_cos : η * |Real.cos h| = -σ * Real.cos h := by
    unfold η σ
    by_cases hsin : 0 ≤ Real.sin h <;> by_cases hcos : 0 ≤ Real.cos h
    · have hp : 0 ≤ Real.sin h * Real.cos h := mul_nonneg hsin hcos
      simp [hsin, hp, abs_of_nonneg hcos]
    · have hcos_lt : Real.cos h < 0 := lt_of_not_ge hcos
      have hn : ¬(0 ≤ Real.sin h * Real.cos h) :=
        not_le.mpr (mul_neg_of_pos_of_neg (lt_of_le_of_ne hsin hs_ne.symm) hcos_lt)
      simp [hsin, hn, abs_of_neg hcos_lt]
    · have hsin_lt : Real.sin h < 0 := lt_of_not_ge hsin
      by_cases hc0 : Real.cos h = 0
      · simp [hsin, hc0]
      · have hcos_pos : 0 < Real.cos h := lt_of_le_of_ne hcos (Ne.symm hc0)
        have hn : ¬(0 ≤ Real.sin h * Real.cos h) := not_le.mpr (mul_neg_of_neg_of_pos hsin_lt hcos_pos)
        simp [hsin, hn, abs_of_pos hcos_pos]
    · have hsin_lt : Real.sin h < 0 := lt_of_not_ge hsin
      have hcos_lt : Real.cos h < 0 := lt_of_not_ge hcos
      have hp : 0 ≤ Real.sin h * Real.cos h := mul_nonneg_of_nonpos_of_nonpos hsin_lt.le hcos_lt.le
      simp [hsin, hp, abs_of_neg hcos_lt]
  have hs_sig : s = σ * Real.sin h := by
    unfold σ s
    by_cases hsin : 0 ≤ Real.sin h
    · simp [hsin, abs_of_nonneg hsin]
    · simp [hsin, abs_of_neg (lt_of_not_ge hsin)]
  have hsqrt_rel_real : Real.sqrt (1 - u ^ 2) / Real.sqrt 2 = |Real.cos h| / (2 * (1 + s)) := by
    have hsq1 : (1 - u ^ 2) / 2 = Real.cos h ^ 2 / (4 * (1 + s) ^ 2) := by
      have hcs : Real.cos h ^ 2 = 1 - s ^ 2 := by
        simp only [s, sq_abs]; linarith [Real.sin_sq_add_cos_sq h]
      rw [hu_sq, hcs]
      field_simp [show (1 + s) ≠ 0 by positivity]
      ring
    rw [← Real.sqrt_div (by linarith), hsq1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
        show (4 * (1 + s) ^ 2 : ℝ) = (2 * (1 + s)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
  have h12_u : (1 / 2 : ℝ) - u ^ 2 = -s / (1 + s) := by
    rw [hu_sq]; field_simp [show (1 + s) ≠ 0 by positivity]; ring
  have hX0 : ω.toFun pauliX0 = 0 := omega_X0_eq_zero h ω hinv
  have hX1 : ω.toFun (Finsupp.single (pauliSite 1 1) 1) = 0 := by
    rw [omega_shift_site ω hinv.2 1 1]; exact hX0
  have hY0 : ω.toFun pauliY0 = -ω.toFun pauliZ0 := omega_Y0_eq_neg_Z0 h ω hinv
  have hZ1 : ω.toFun (Finsupp.single (pauliSite 1 3) 1) = ω.toFun pauliZ0 :=
    omega_shift_site ω hinv.2 3 1
  have hY1 : ω.toFun (Finsupp.single (pauliSite 1 2) 1) = -ω.toFun pauliZ0 := by
    rw [omega_shift_site ω hinv.2 2 1]; exact hY0
  have hZZ : ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 3) 1) = 0 :=
    omega_Z0Z1_eq_zero h ω hinv
  have hYY : ω.toFun (Finsupp.single (pauliSite 0 2 + pauliSite 1 2) 1) = 0 :=
    omega_Y0Y1_eq_zero h ω hinv
  obtain ⟨hN5, hN6⟩ := omega_null_N5_N6 h hs_ne ω hinv
  have hZ_im : (ω.toFun pauliZ0).im = 0 :=
    state_real_of_hermitian ω (pauli_single_hermitian (pauliSite 0 3))
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    norm_cast; exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hη_sq_c : (η : ℂ) ^ 2 = 1 := by norm_cast
  have hsign : ∀ sg : ℝ, sg = 1 ∨ sg = -1 →
      sg * (ω.toFun pauliZ0).re ≤ 1 / (2 * Real.sqrt 2 * u) := by
    intro sg hsg
    set us : ℝ := sg * u
    have hus_sq : us ^ 2 = u ^ 2 := by
      simp only [us, mul_pow]; rcases hsg with rfl | rfl <;> norm_num
    set a : ℝ := (1 + us) / 2
    set c : ℝ := (1 - us) / 2
    set b : ℝ := Real.sqrt ((1 - u ^ 2) / 2)
    have hb_sq_c : (b : ℂ) ^ 2 = (1 - (u : ℂ) ^ 2) / 2 := by
      norm_cast; exact Real.sq_sqrt (by linarith)
    have hus_sq_c : (us : ℂ) ^ 2 = (u : ℂ) ^ 2 := by norm_cast
    have hsqrt_rel : ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) = (b : ℂ) * (Real.sqrt 2 : ℂ) := by
      norm_cast
      have : 1 - u ^ 2 = (1 - u ^ 2) / 2 * 2 := by ring
      rw [this, Real.sqrt_mul (by linarith)]
    let φ : Fin 2 × Fin 2 → ℂ := fun p =>
      match p with
      | (0, 0) => (2 * a : ℂ)
      | (0, 1) => Complex.I * (η : ℂ) * ((2 * b / Real.sqrt 2 : ℝ) : ℂ)
      | (1, 0) => Complex.I * (η : ℂ) * ((2 * b / Real.sqrt 2 : ℝ) : ℂ)
      | (1, 1) => (2 * c : ℂ)
    have hnonneg : 0 ≤ (ω.toFun (rotTwoSiteOp (fun i j => φ i * conj (φ j)))).re :=
      omega_rotTwoSiteOp_rank1_nonneg ω φ
    have heval : ∀ (p q : Fin 4),
        pauliCoeff2 (fun i j => φ i * conj (φ j)) p q =
        match p, q with
        | 0, 0 => 1
        | 0, 2 => (η : ℂ) * (us : ℂ) * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ)
        | 2, 0 => (η : ℂ) * (us : ℂ) * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ)
        | 0, 3 => (us : ℂ)
        | 3, 0 => (us : ℂ)
        | 1, 1 => 1 - (u : ℂ) ^ 2
        | 2, 3 => (η : ℂ) * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ)
        | 3, 2 => (η : ℂ) * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ)
        | 3, 3 => (u : ℂ) ^ 2
        | _, _ => 0 := by
      have hconj2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
      intro p q
      simp only [pauliCoeff2, twoSiteMatMul, Fintype.sum_prod_type, Fin.sum_univ_two, φ]
      fin_cases p <;> fin_cases q <;>
        simp [pauliMat, pauliI, pauliX, pauliY, pauliZ, a, c, Complex.conj_ofReal, hsqrt_rel, hconj2] <;>
        (try field_simp [hsqrt2_ne]; try ring_nf;
         try simp [Complex.I_sq, hη_sq_c, hsqrt2_sq];
         try rw [hb_sq_c]; try rw [hus_sq_c]; try ring) <;> ring
    have hexpand : rotTwoSiteOp (fun i j => φ i * conj (φ j)) =
        rotPauli2 0 0 +
        ((η : ℂ) * (us : ℂ) * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ)) • (rotPauli2 0 2 + rotPauli2 2 0) +
        (us : ℂ) • (rotPauli2 0 3 + rotPauli2 3 0) +
        (1 - (u : ℂ) ^ 2) • rotPauli2 1 1 +
        ((u : ℂ) ^ 2) • rotPauli2 3 3 +
        ((η : ℂ) * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ)) • (rotPauli2 2 3 + rotPauli2 3 2) := by
      unfold rotTwoSiteOp
      simp only [Fin.sum_univ_four, heval, zero_smul, one_smul, add_zero, zero_add]
      module
    have hr00 : ω.toFun (rotPauli2 0 0) = 1 := by
      simp [rotPauli2, rotPauli1, localMul_one_left, ω.map_one]
    have hr02 : ω.toFun (rotPauli2 0 2 + rotPauli2 2 0) = 0 := by
      rw [map_add]
      simp [rotPauli2, rotPauli1, localMul_one_left, localMul_one_right, hX1,
        show Finsupp.single (pauliSite 0 1) 1 = pauliX0 from rfl, hX0]
    have hr03 : ω.toFun (rotPauli2 0 3 + rotPauli2 3 0) = -2 * (Real.sqrt 2 : ℂ) * ω.toFun pauliZ0 := by
      have h1 : rotPauli2 0 3 = (((1 / Real.sqrt 2 : ℝ) : ℂ)) •
          (Finsupp.single (pauliSite 1 2) 1 - Finsupp.single (pauliSite 1 3) 1) := by
        simp [rotPauli2, rotPauli1, localMul_one_left]
      have h2 : rotPauli2 3 0 = (((1 / Real.sqrt 2 : ℝ) : ℂ)) •
          (pauliY0 - pauliZ0) := by
        simp [rotPauli2, rotPauli1, localMul_one_right, pauliY0, pauliZ0]
      rw [map_add, h1, h2, map_smul, map_smul, map_sub, map_sub, hY0, hY1, hZ1]
      simp only [smul_eq_mul, one_div, Complex.ofReal_inv]
      field_simp [hsqrt2_ne]; ring_nf; rw [hsqrt2_sq]; ring
    have hmul_pair : ∀ (p q : Fin 4),
        localMul (Finsupp.single (pauliSite 0 p) 1) (Finsupp.single (pauliSite 1 q) 1) =
        Finsupp.single (pauliSite 0 p + pauliSite 1 q) 1 := fun p q => by
      by_cases hp : p = 0
      · subst hp; simp [pauliSite, localMul_one_left]
      · by_cases hq : q = 0
        · subst hq; simp [pauliSite, localMul_one_right]
        · rw [localMul_single]
          have hd := pauliStringMul_pair_disj (by omega : (0 : ℤ) ≠ 1) hp hq
          rw [hd.1, hd.2]; simp
    have hr11 : ω.toFun (rotPauli2 1 1) =
        (1 / 2 : ℂ) * (ω.toFun (Finsupp.single (pauliSite 0 2 + pauliSite 1 3) 1) +
                       ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 2) 1)) := by
      simp only [rotPauli2, rotPauli1, localMul_smul_left, localMul_smul_right,
        localMul_add_left, localMul_add_right, hmul_pair,
        map_smul, map_add, smul_eq_mul, hYY, hZZ, zero_add, add_zero,
        one_div, Complex.ofReal_inv]
      field_simp [hsqrt2_ne]; rw [hsqrt2_sq]; ring
    have hr33 : ω.toFun (rotPauli2 3 3) =
        -(1 / 2 : ℂ) * (ω.toFun (Finsupp.single (pauliSite 0 2 + pauliSite 1 3) 1) +
                        ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 2) 1)) := by
      simp only [rotPauli2, rotPauli1, localMul_smul_left, localMul_smul_right,
        localMul_sub_left, localMul_sub_right, hmul_pair,
        map_smul, map_sub, smul_eq_mul, hYY, hZZ, zero_sub, sub_zero,
        one_div, Complex.ofReal_inv]
      field_simp [hsqrt2_ne]; rw [hsqrt2_sq]; ring
    have hr23_32 : ω.toFun (rotPauli2 2 3 + rotPauli2 3 2) =
        (-2 / (Real.sqrt 2 : ℂ)) * (ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 1) 1) +
                                    ω.toFun (Finsupp.single (pauliSite 0 1 + pauliSite 1 3) 1)) := by
      simp only [rotPauli2, rotPauli1, localMul_smul_left, localMul_smul_right,
        localMul_sub_left, localMul_sub_right, hmul_pair,
        map_add, map_smul, map_sub, smul_eq_mul,
        one_div, Complex.ofReal_inv]
      linear_combination (Real.sqrt 2 : ℂ)⁻¹ * hN6
    have hrem :
        ((1 - (u : ℂ) ^ 2) * ω.toFun (rotPauli2 1 1) + (u : ℂ) ^ 2 * ω.toFun (rotPauli2 3 3)) +
        ((η : ℂ) * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ)) * ω.toFun (rotPauli2 2 3 + rotPauli2 3 2) = 0 := by
      rw [hr11, hr33, hr23_32]
      have h12_c : (1 / 2 : ℂ) - (u : ℂ) ^ 2 = -(s : ℂ) / (1 + (s : ℂ)) := by
        have := congrArg (fun x : ℝ => (x : ℂ)) h12_u
        simpa using this
      have hrel_c : ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) =
          ((|Real.cos h| : ℝ) : ℂ) / (2 * (1 + (s : ℂ))) := by
        have := congrArg (fun x : ℝ => (x : ℂ)) hsqrt_rel_real
        simpa using this
      have hη_cos_c : (η : ℂ) * ((|Real.cos h| : ℝ) : ℂ) = -(σ : ℂ) * (Real.cos h : ℂ) := by
        have := congrArg (fun x : ℝ => (x : ℂ)) hη_cos
        simpa using this
      have hs_sig_c : (s : ℂ) = (σ : ℂ) * (Real.sin h : ℂ) := by
        have := congrArg (fun x : ℝ => (x : ℂ)) hs_sig
        simpa using this
      have hden_c : (1 : ℂ) + (s : ℂ) ≠ 0 := by
        have : (1 : ℝ) + s ≠ 0 := by positivity
        exact_mod_cast this
      set zy := ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 2) 1)
      set yz := ω.toFun (Finsupp.single (pauliSite 0 2 + pauliSite 1 3) 1)
      set zx := ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 1) 1)
      set xz := ω.toFun (Finsupp.single (pauliSite 0 1 + pauliSite 1 3) 1)
      calc ((1 - (u : ℂ) ^ 2) * ((1 / 2 : ℂ) * (yz + zy)) + (u : ℂ) ^ 2 * (-(1 / 2 : ℂ) * (yz + zy))) +
            (η : ℂ) * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) * ((-2 / (Real.sqrt 2 : ℂ)) * (zx + xz))
          = ((1 / 2 : ℂ) - (u : ℂ) ^ 2) * (zy + yz) -
            2 * (η : ℂ) * (((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)) * (zx + xz) := by ring
        _ = (-(s : ℂ) / (1 + (s : ℂ))) * (zy + yz) -
            2 * (η : ℂ) * (((|Real.cos h| : ℝ) : ℂ) / (2 * (1 + (s : ℂ)))) * (zx + xz) := by
              rw [h12_c, hrel_c]
        _ = (-(s : ℂ) * (zy + yz) - ((η : ℂ) * ((|Real.cos h| : ℝ) : ℂ)) * (zx + xz)) / (1 + (s : ℂ)) := by
              field_simp [hden_c]
        _ = (-(σ : ℂ) / (1 + (s : ℂ))) * ((Real.sin h : ℂ) * (zy + yz) - (Real.cos h : ℂ) * (zx + xz)) := by
              rw [hs_sig_c, hη_cos_c]; field_simp [hden_c]; ring
        _ = 0 := by rw [hN5, mul_zero]
    rw [hexpand, map_add, map_add, map_add, map_add, map_add,
        map_smul, map_smul, map_smul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hr00, hr02, mul_zero, add_zero, hr03] at hnonneg
    have heq_main :
        (1 + (us : ℂ) * (-2 * (Real.sqrt 2 : ℂ) * ω.toFun pauliZ0)) +
          ((1 - (u : ℂ) ^ 2) * ω.toFun (rotPauli2 1 1) + (u : ℂ) ^ 2 * ω.toFun (rotPauli2 3 3)) +
          ((η : ℂ) * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ)) * ω.toFun (rotPauli2 2 3 + rotPauli2 3 2) =
        1 - 2 * (Real.sqrt 2 : ℂ) * (us : ℂ) * ω.toFun pauliZ0 := by
      linear_combination hrem
    rw [show 1 + (us : ℂ) * (-2 * (Real.sqrt 2 : ℂ) * ω.toFun pauliZ0) +
          (1 - (u : ℂ) ^ 2) * ω.toFun (rotPauli2 1 1) + (u : ℂ) ^ 2 * ω.toFun (rotPauli2 3 3) +
          (η : ℂ) * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) * ω.toFun (rotPauli2 2 3 + rotPauli2 3 2) =
        1 - 2 * (Real.sqrt 2 : ℂ) * (us : ℂ) * ω.toFun pauliZ0 by linear_combination heq_main] at hnonneg
    have hre_eval : (1 - 2 * (Real.sqrt 2 : ℂ) * (us : ℂ) * ω.toFun pauliZ0).re =
        1 - 2 * Real.sqrt 2 * us * (ω.toFun pauliZ0).re := by
      have : ω.toFun pauliZ0 = ((ω.toFun pauliZ0).re : ℂ) := Complex.ext rfl (by simp [hZ_im])
      rw [this]
      have : (1 - 2 * (Real.sqrt 2 : ℂ) * (us : ℂ) * ((ω.toFun pauliZ0).re : ℂ)) =
          ((1 - 2 * Real.sqrt 2 * us * (ω.toFun pauliZ0).re : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re, Complex.ofReal_re]
    rw [hre_eval] at hnonneg
    have hden_pos : 0 < 2 * Real.sqrt 2 * u := by positivity
    rw [le_div_iff₀ hden_pos]
    simp only [us] at hnonneg
    linarith
  have h1 := hsign 1 (Or.inl rfl)
  have h2 := hsign (-1) (Or.inr rfl)
  rw [hlam]
  have hnorm : ‖ω.toFun pauliZ0‖ = |(ω.toFun pauliZ0).re| := by
    have : ω.toFun pauliZ0 = ((ω.toFun pauliZ0).re : ℂ) :=
      Complex.ext rfl (by simp [hZ_im])
    calc ‖ω.toFun pauliZ0‖ = ‖((ω.toFun pauliZ0).re : ℂ)‖ := congrArg norm this
      _ = |(ω.toFun pauliZ0).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, abs_le]
  exact ⟨by linarith, by linarith⟩

theorem thm_rank1_bound :
    ∀ (h : ℝ) (ω : InfChainState), isTauShiftInvariant h ω →
      ‖ω.toFun pauliZ0‖ ≤ lambdaBound h ∧ lambdaBound h ≤ 1 / 2 := by
  intro h ω hinv
  refine ⟨?_, lambdaBound_le_half h⟩
  by_cases hs : Real.sin h = 0
  · rw [lambdaBound_eq_half_of_sin_zero hs]
    exact rank1_case_sin_zero h hs ω hinv
  · exact rank1_case_sin_nonzero h hs ω hinv

end StrongETHCircuits
