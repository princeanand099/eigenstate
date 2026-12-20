import ChallengeDefs
import StrongETHCircuits.DimerScarsCZ

open scoped BigOperators Matrix ComplexConjugate

namespace StrongETHCircuits.DimerScars

/-! ## 1. General Unitary Conjugation and Euler Decomposition Helpers -/

lemma twoSiteKron_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    twoSiteKron A₁ B₁ * twoSiteKron A₂ B₂ = twoSiteKron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, twoSiteKron, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma twoSiteKron_one : twoSiteKron (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [twoSiteKron]

lemma twoSiteKron_unitary {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    twoSiteKron W W ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  have hW' : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, twoSiteKron_conjTranspose,
    twoSiteKron_mul, hW', twoSiteKron_one]

lemma opNormLe_conj_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (U O : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ) {C : ℝ} (hO : OpNormLe O C) :
    OpNormLe (Uᴴ * O * U) C := by
  have hnorm_U : ∀ (M : Matrix α α ℂ) (v : α → ℂ),
      Mᴴ * M = 1 → ∑ s, ‖M.mulVec v s‖ ^ 2 = ∑ s, ‖v s‖ ^ 2 := by
    intro M v hM
    have hd : ∀ w : α → ℂ, (∑ s, (‖w s‖ ^ 2 : ℂ)) = star w ⬝ᵥ w := by
      intro w; simp only [dotProduct, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hc : (∑ s, (‖M.mulVec v s‖ ^ 2 : ℂ)) = ∑ s, (‖v s‖ ^ 2 : ℂ) := by
      rw [hd, hd, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hM, Matrix.vecMul_one]
    have hr := congr_arg Complex.re hc
    simpa only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using hr
  have hU1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hU2 : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  refine ⟨hO.1, fun ψ => ?_⟩
  rw [show (Uᴴ * O * U).mulVec ψ = Uᴴ.mulVec (O.mulVec (U.mulVec ψ)) by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc],
    hnorm_U Uᴴ _ hU2, ← hnorm_U U ψ hU1]
  exact hO.2 (U.mulVec ψ)

lemma isHermitian_conj_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (U O : Matrix α α ℂ) (hO : O.IsHermitian) :
    (Uᴴ * O * U).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hO.eq, Matrix.mul_assoc]

lemma trace_conj_unitary_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (U O : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ) (hO : O.trace = 0) :
    (Uᴴ * O * U).trace = 0 := by
  have hU2 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, hO]

lemma embedTwoSite_conj_tensorPow {L : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (j k : Fin L) (hjk : j ≠ k) :
    (tensorPow L W)ᴴ * embedTwoSite L O j k * tensorPow L W =
      embedTwoSite L ((twoSiteKron W W)ᴴ * O * twoSiteKron W W) j k := by
  have hWW : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  ext s t
  rw [tensorPow_conjTranspose]
  simp only [Matrix.mul_apply, tensorPow, embedTwoSite]
  have hsum :
      ∑ v : Config L, (∑ u : Config L, (∏ m : Fin L, Wᴴ (s m) (u m)) *
        (if ∀ m : Fin L, m ≠ j → m ≠ k → u m = v m then O (u j, u k) (v j, v k) else 0)) *
        (∏ m : Fin L, W (v m) (t m)) =
      ∑ u : Config L, ∑ v : Config L,
        (if ∀ m : Fin L, m ≠ j → m ≠ k → u m = v m then O (u j, u k) (v j, v k) else 0) *
        (∏ m : Fin L, Wᴴ (s m) (u m) * W (v m) (t m)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  rw [hsum]
  have hjk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  let S := (Finset.univ.erase j).erase k
  have hS_iff : ∀ u v : Config L,
      (∀ m : Fin L, m ≠ j → m ≠ k → u m = v m) ↔ (∀ m ∈ S, u m = v m) := by
    intro u v; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hprod_split : ∀ (f : Fin L → ℂ),
      ∏ m : Fin L, f m = f j * f k * ∏ m ∈ S, f m := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) f hjk_mem, mul_assoc]
  let e : Config L ≃ (Fin 2 × Fin 2) × ({m : Fin L // m ∈ S} → Fin 2) :=
    { toFun := fun u => ((u j, u k), fun m => u m.1)
      invFun := fun x m =>
        if h1 : m = j then x.1.1
        else if h2 : m = k then x.1.2
        else x.2 ⟨m, by
          simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨h2, h1⟩⟩
      left_inv := fun u => funext fun m => by
        by_cases h1 : m = j
        · subst h1; simp
        · by_cases h2 : m = k
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨⟨a, b⟩, r⟩ => by
        apply Prod.ext
        · apply Prod.ext <;> simp [hjk.symm]
        · funext ⟨m, hm⟩
          have hm' := Finset.mem_erase.mp hm
          have h1 : m ≠ j := (Finset.mem_erase.mp hm'.2).1
          have h2 : m ≠ k := hm'.1
          simp [h1, h2] }
  rw [← e.symm.sum_comp]
  have hinner : ∀ x : (Fin 2 × Fin 2) × ({m : Fin L // m ∈ S} → Fin 2),
      ∑ v : Config L,
        (if ∀ m : Fin L, m ≠ j → m ≠ k → e.symm x m = v m then
          O (e.symm x j, e.symm x k) (v j, v k) else 0) *
        (∏ m : Fin L, Wᴴ (s m) (e.symm x m) * W (v m) (t m)) =
      (∑ q : Fin 2 × Fin 2,
        O x.1 q * (Wᴴ (s j) x.1.1 * W q.1 (t j)) * (Wᴴ (s k) x.1.2 * W q.2 (t k))) *
      (∏ m : {m : Fin L // m ∈ S}, Wᴴ (s m.1) (x.2 m) * W (x.2 m) (t m.1)) := by
    intro ⟨p, r⟩
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hdiag : ∀ r' : {m : Fin L // m ∈ S} → Fin 2,
        (∀ m : Fin L, m ≠ j → m ≠ k → e.symm (p, r) m = e.symm (q, r') m) ↔ r' = r := by
      intro r'
      rw [hS_iff]
      constructor
      · intro h; funext ⟨m, hm⟩
        have hm' := Finset.mem_erase.mp hm
        have h1 : m ≠ j := (Finset.mem_erase.mp hm'.2).1
        have h2 : m ≠ k := hm'.1
        simpa [e, h1, h2] using (h m hm).symm
      · rintro rfl m hm
        have hm' := Finset.mem_erase.mp hm
        have h1 : m ≠ j := (Finset.mem_erase.mp hm'.2).1
        have h2 : m ≠ k := hm'.1
        simp [e, h1, h2]
    simp_rw [hdiag, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hpx : e.symm (p, r) j = p.1 ∧ e.symm (p, r) k = p.2 := by simp [e, hjk.symm]
    have hqx : e.symm (q, r) j = q.1 ∧ e.symm (q, r) k = q.2 := by simp [e, hjk.symm]
    rw [hprod_split, hpx.1, hpx.2, hqx.1, hqx.2]
    have hSprod : ∏ m ∈ S, Wᴴ (s m) (e.symm (p, r) m) * W (e.symm (q, r) m) (t m) =
        ∏ m : {m : Fin L // m ∈ S}, Wᴴ (s m.1) (r m) * W (r m) (t m.1) := by
      refine Finset.prod_bij (fun m hm => ⟨m, hm⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun ⟨m, hm⟩ _ => ⟨m, hm, rfl⟩) fun m hm => ?_
      have hm' := Finset.mem_erase.mp hm
      have h1 : m ≠ j := (Finset.mem_erase.mp hm'.2).1
      have h2 : m ≠ k := hm'.1
      simp [e, h1, h2]
    rw [hSprod]; ring
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hsum_r : ∑ r : {m : Fin L // m ∈ S} → Fin 2,
      ∏ m : {m : Fin L // m ∈ S}, Wᴴ (s m.1) (r m) * W (r m) (t m.1) =
      if ∀ m : Fin L, m ≠ j → m ≠ k → s m = t m then 1 else 0 := by
    rw [← Fintype.prod_sum (fun (m : {m : Fin L // m ∈ S}) (a : Fin 2) => Wᴴ (s m.1) a * W a (t m.1))]
    have hentry : ∀ m : {m : Fin L // m ∈ S},
        ∑ a : Fin 2, Wᴴ (s m.1) a * W a (t m.1) = if s m.1 = t m.1 then 1 else 0 := fun m => by
      have := congr_fun (congr_fun hWW (s m.1)) (t m.1)
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    simp_rw [hentry]
    by_cases h : ∀ m : Fin L, m ≠ j → m ≠ k → s m = t m
    · rw [ite_eq_left h]
      refine Finset.prod_eq_one fun ⟨m, hm⟩ _ => ?_
      have hm' := Finset.mem_erase.mp hm
      simp [h m (Finset.mem_erase.mp hm'.2).1 hm'.1]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨m, h1, h2, hne⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨m, by
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; exact ⟨h2, h1⟩⟩) (by simp [hne])
  rw [hsum_r]
  by_cases h : ∀ m : Fin L, m ≠ j → m ≠ k → s m = t m
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
    simp only [twoSiteKron_conjTranspose, twoSiteKron, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

lemma isJointEigenvec_of_conj_unitary {L : ℕ} (U W : QubitOp L)
    (hW : Wᴴ * W = 1) (hWS : W * shiftOp L = shiftOp L * W)
    {φ : Config L → ℂ} (hφ : isJointEigenvec (Wᴴ * U * W) (shiftOp L) φ) :
    isJointEigenvec U (shiftOp L) (W.mulVec φ) := by
  have hWW : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  obtain ⟨hnorm, ⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := hφ
  refine ⟨?_, ⟨μ, ?_⟩, ⟨ν, ?_⟩⟩
  · unfold isNormalized
    have hc : ((vecNormSq (W.mulVec φ) : ℝ) : ℂ) = ((vecNormSq φ : ℝ) : ℂ) := by
      rw [← innerProd_self_eq_vecNormSq, ← innerProd_self_eq_vecNormSq]
      exact innerProd_unitary W hW φ φ
    have : vecNormSq (W.mulVec φ) = vecNormSq φ := by exact_mod_cast hc
    rw [this, hnorm]
  · calc U.mulVec (W.mulVec φ) = (U * W).mulVec φ := Matrix.mulVec_mulVec _ _ _
      _ = (W * (Wᴴ * U * W)).mulVec φ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc W Wᴴ, hWW, Matrix.one_mul]
      _ = W.mulVec ((Wᴴ * U * W).mulVec φ) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = μ • W.mulVec φ := by rw [hμ, Matrix.mulVec_smul]
  · rw [Matrix.mulVec_mulVec, ← hWS, ← Matrix.mulVec_mulVec, hν, Matrix.mulVec_smul]

lemma isJointEigenvec_smul_iff {L : ℕ} (μ : ℂ) (hμ : μ ≠ 0) (U S : QubitOp L) (φ : Config L → ℂ) :
    isJointEigenvec (μ • U) S φ ↔ isJointEigenvec U S φ := by
  constructor
  · rintro ⟨hn, ⟨lam, hU⟩, hS⟩
    refine ⟨hn, ⟨μ⁻¹ * lam, ?_⟩, hS⟩
    rw [Matrix.smul_mulVec] at hU
    have := congr_arg (fun v => μ⁻¹ • v) hU
    simpa [smul_smul, hμ] using this
  · rintro ⟨hn, ⟨lam, hU⟩, hS⟩
    refine ⟨hn, ⟨μ * lam, ?_⟩, hS⟩
    rw [Matrix.smul_mulVec, hU, smul_smul]

/-- Every `W ∈ SU(2)` decomposes as `fieldGate a * kickGate b * fieldGate c`. -/
lemma su2_euler_decomp (W : Matrix (Fin 2) (Fin 2) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : W.det = 1) :
    ∃ a b c : ℝ, W = fieldGate a * kickGate b * fieldGate c := by
  have h1 : W * Wᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
  have h00 : W 0 0 * conj (W 0 0) + W 0 1 * conj (W 0 1) = 1 := by
    have := congr_fun (congr_fun h1 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def] using this
  have hnorm_sq_0 : ‖W 0 0‖ ^ 2 + ‖W 0 1‖ ^ 2 = 1 := by
    have := congr_arg Complex.re h00
    simp only [Complex.add_re, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re, Complex.one_re] at this
    exact this
  have hinv : W⁻¹ = Wᴴ := Matrix.inv_eq_right_inv h1
  have hadj : Wᴴ = !![W 1 1, -W 0 1; -W 1 0, W 0 0] := by
    rw [← hinv, Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  have hW11 : W 1 1 = conj (W 0 0) := by
    have := congr_fun (congr_fun hadj 0) 0
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
  have hW01 : W 0 1 = -conj (W 1 0) := by
    have := congr_fun (congr_fun hadj 0) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at this
    have h1 := congr_arg (starRingEnd ℂ) this
    simp only [starRingEnd_self_apply, map_neg] at h1
    have h2 : -W 0 1 = conj (W 1 0) := by
      simpa [map_neg, starRingEnd_self_apply] using (congr_arg (starRingEnd ℂ) h1).symm
    rw [← h2, neg_neg]
  have hnorm_sq : ‖W 0 0‖ ^ 2 + ‖W 1 0‖ ^ 2 = 1 := by
    rw [hW01, norm_neg, Complex.norm_conj] at hnorm_sq_0
    exact hnorm_sq_0
  have hα_le : ‖W 0 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖W 0 0‖, sq_nonneg ‖W 1 0‖, norm_nonneg (W 0 0)]
  let b : ℝ := Real.arccos ‖W 0 0‖
  have hcos_b : Real.cos b = ‖W 0 0‖ := Real.cos_arccos (by linarith [norm_nonneg (W 0 0)]) hα_le
  have hsin_b : Real.sin b = ‖W 1 0‖ := by
    rw [Real.sin_arccos]
    have : 1 - ‖W 0 0‖ ^ 2 = ‖W 1 0‖ ^ 2 := by linarith
    rw [this, Real.sqrt_sq (norm_nonneg _)]
  let φ₁ : ℝ := (W 0 0).arg
  let φ₂ : ℝ := (W 1 0).arg
  let a : ℝ := (φ₂ + Real.pi / 2 - φ₁) / 2
  let c : ℝ := (-φ₁ - φ₂ - Real.pi / 2) / 2
  refine ⟨a, b, c, ?_⟩
  have hfa : ∀ (x : ℝ), fieldGate x 0 0 = Complex.exp (-(x : ℂ) * Complex.I) ∧
      fieldGate x 1 1 = Complex.exp ((x : ℂ) * Complex.I) ∧
      fieldGate x 0 1 = 0 ∧ fieldGate x 1 0 = 0 := fun x => by
    refine ⟨?_, ?_, fieldGate_apply_01 x, fieldGate_apply_10 x⟩
    · rw [fieldGate_apply_00, show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring
    · rw [fieldGate_apply_11, Complex.exp_mul_I]; ring
  have hW00_eq : Complex.exp (-(a : ℂ) * Complex.I) * (Real.cos b : ℂ) *
      Complex.exp (-(c : ℂ) * Complex.I) = W 0 0 := by
    rw [hcos_b, show Complex.exp (-(a : ℂ) * Complex.I) * (‖W 0 0‖ : ℂ) *
          Complex.exp (-(c : ℂ) * Complex.I) =
        (‖W 0 0‖ : ℂ) * (Complex.exp (-(a : ℂ) * Complex.I) * Complex.exp (-(c : ℂ) * Complex.I)) by ring,
      ← Complex.exp_add, show -(a : ℂ) * Complex.I + -(c : ℂ) * Complex.I = (φ₁ : ℂ) * Complex.I by
        simp only [a, c]; push_cast; ring]
    exact Complex.norm_mul_exp_arg_mul_I (W 0 0)
  have hW10_eq : Complex.exp ((a : ℂ) * Complex.I) * (-Complex.I * (Real.sin b : ℂ)) *
      Complex.exp (-(c : ℂ) * Complex.I) = W 1 0 := by
    have hnegI : -Complex.I = Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hsin_b, hnegI,
      show Complex.exp ((a : ℂ) * Complex.I) *
          (Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) * (‖W 1 0‖ : ℂ)) *
          Complex.exp (-(c : ℂ) * Complex.I) =
        (‖W 1 0‖ : ℂ) * (Complex.exp ((a : ℂ) * Complex.I) *
          Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) *
          Complex.exp (-(c : ℂ) * Complex.I)) by ring,
      ← Complex.exp_add, ← Complex.exp_add,
      show (a : ℂ) * Complex.I + (-(Real.pi / 2) : ℝ) * Complex.I + -(c : ℂ) * Complex.I =
          (φ₂ : ℂ) * Complex.I by simp only [a, c]; push_cast; ring]
    exact Complex.norm_mul_exp_arg_mul_I (W 1 0)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      (hfa a).1, (hfa a).2.1, (hfa a).2.2.1, (hfa a).2.2.2,
      (hfa c).1, (hfa c).2.1, (hfa c).2.2.1, (hfa c).2.2.2,
      kickGate_apply_00, kickGate_apply_01, kickGate_apply_10, kickGate_apply_11,
      mul_zero, zero_mul, add_zero, zero_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · exact hW00_eq.symm
  · rw [hW01, ← hW10_eq]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj]
    ring_nf
  · exact hW10_eq.symm
  · rw [hW11, ← hW00_eq]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj]
    ring_nf

/-- Relation between `czLayer L` and `isingDLayer L * tensorPow L pauliZ`. -/
lemma czLayer_eq_isingDLayer_mul_Z (L : ℕ) :
    czLayer L = (Complex.exp (Complex.I * (Real.pi / 4)) ^ L) •
      (isingDLayer L * tensorPow L pauliZ) := by
  have hs : ∀ (a : Fin 2), (if a = 1 then -Complex.I else (1 : ℂ)) *
      (if a = 1 then -Complex.I else (1 : ℂ)) = pauliZ a a := by
    intro a; fin_cases a <;> simp [pauliZ]
  have hpair : ∀ (a b : Fin 2),
      (if a = 1 ∧ b = 1 then (-1 : ℂ) else 1) =
      Complex.exp (Complex.I * (Real.pi / 4)) * isingPhase a b *
        (if a = 1 then -Complex.I else 1) * (if b = 1 then -Complex.I else 1) := by
    intro a b
    have he1 : Complex.exp (Complex.I * (Real.pi / 4)) *
        Complex.exp (-Complex.I * (Real.pi / 4)) = 1 := by
      rw [← Complex.exp_add]; simp
    have he2 : Complex.exp (Complex.I * (Real.pi / 4)) *
        Complex.exp (Complex.I * (Real.pi / 4)) = Complex.I := by
      rw [← Complex.exp_add, show Complex.I * ((Real.pi : ℂ) / 4) + Complex.I * ((Real.pi : ℂ) / 4) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, zero_ne_one, and_self, ite_false, isingPhase_eq_of_eq 0 0 rfl, mul_one]
      exact he1.symm
    · simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, false_and, ite_false, ite_true,
        isingPhase_eq_of_ne 0 1 (by decide), mul_one]
      rw [he2]; simp
    · simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, and_false, ite_false, ite_true,
        isingPhase_eq_of_ne 1 0 (by decide), mul_one]
      rw [he2]; simp
    · simp only [Fin.mk_one, and_self, ite_true, isingPhase_eq_of_eq 1 1 rfl]
      rw [he1]; simp
  ext s t
  simp only [czLayer, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, isingDLayer, tensorPow]
  by_cases h : s = t
  · subst h
    simp only [ite_true, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    have hprod_Z : ∏ j : Fin L, pauliZ (s j) (s j) =
        (∏ j : Fin L, if s j = 1 then -Complex.I else (1 : ℂ)) *
        (∏ j : Fin L, if s (nextSite L j) = 1 then -Complex.I else (1 : ℂ)) := by
      have hsh : (∏ j : Fin L, if s (nextSite L j) = 1 then -Complex.I else (1 : ℂ)) =
          ∏ j : Fin L, if s j = 1 then -Complex.I else (1 : ℂ) :=
        Equiv.prod_comp (shiftEquiv L) (fun j => if s j = 1 then -Complex.I else (1 : ℂ))
      rw [hsh, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => (hs (s j)).symm
    rw [hprod_Z]
    have hconst : Complex.exp (Complex.I * (Real.pi / 4)) ^ L =
        ∏ _j : Fin L, Complex.exp (Complex.I * (Real.pi / 4)) := by
      rw [Finset.prod_const, Finset.card_fin]
    rw [hconst, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by
      simpa only [isingPhase, mul_assoc] using hpair (s j) (s (nextSite L j))
  · simp only [ite_eq_right h, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have ⟨j, hj⟩ : ∃ j : Fin L, s j ≠ t j := Function.ne_iff.mp h
    have h0 : ∏ m : Fin L, pauliZ (s m) (t m) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by
        generalize s j = x at hj ⊢; generalize t j = y at hj ⊢
        fin_cases x <;> fin_cases y <;> simp_all [pauliZ])
    rw [h0, mul_zero, mul_zero]

lemma isingDLayer_comm_tensorPow_diag (L : ℕ) (D : Matrix (Fin 2) (Fin 2) ℂ)
    (hD : ∀ i j : Fin 2, i ≠ j → D i j = 0) :
    isingDLayer L * tensorPow L D = tensorPow L D * isingDLayer L := by
  ext s t
  simp only [Matrix.mul_apply, isingDLayer, tensorPow]
  by_cases h : s = t
  · subst h
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]
  · have ⟨j, hj⟩ : ∃ j : Fin L, s j ≠ t j := Function.ne_iff.mp h
    have h0 : ∏ m : Fin L, D (s m) (t m) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hD _ _ hj)
    simp [h0]

/-! ## 2. Projective Ratio and Bloch Vector Identities -/

lemma qubitFromRatio_normSq (r : ℂ) : vecNormSq1 (qubitFromRatio r) = 1 := by
  have hd : 0 < 2 * (1 + ‖r‖ ^ 2) := by positivity
  have h1 : ‖r + 1‖ ^ 2 + ‖r - 1‖ ^ 2 = 2 * (1 + ‖r‖ ^ 2) := by
    have : ((‖r + 1‖ ^ 2 + ‖r - 1‖ ^ 2 : ℝ) : ℂ) = ((2 * (1 + ‖r‖ ^ 2) : ℝ) : ℂ) := by
      have hn : ∀ z : ℂ, (↑‖z‖ : ℂ) ^ 2 = z * conj z := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      push_cast; rw [hn, hn, hn]; simp only [map_add, map_sub, map_one]; ring
    exact_mod_cast this
  simp only [vecNormSq1, Fin.sum_univ_two, qubitFromRatio, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2))),
    div_pow, one_pow, Real.sq_sqrt (le_of_lt hd)]
  rw [← mul_add, h1]
  field_simp [ne_of_gt hd]

lemma expectVal1_qubitFromRatio_Z (r : ℂ) :
    expectVal1 (qubitFromRatio r) pauliZ = ((2 * r.re / (1 + ‖r‖ ^ 2) : ℝ) : ℂ) := by
  have hd : 0 < 1 + ‖r‖ ^ 2 := by positivity
  have hd2 : 0 < 2 * (1 + ‖r‖ ^ 2) := by positivity
  have hc : conj (r + 1) * (r + 1) - conj (r - 1) * (r - 1) = (4 * r.re : ℂ) := by
    have hre : r + conj r = 2 * (r.re : ℂ) := by simpa using Complex.add_conj r
    simp only [map_add, map_sub, map_one]
    linear_combination 2 * hre
  have hsq : ((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) ^ 2 = (1 / (2 * (1 + ‖r‖ ^ 2)) : ℂ) := by
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hd2)]; push_cast; rfl
  simp only [expectVal1, Fin.sum_univ_two, qubitFromRatio, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, pauliZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
    zero_mul, add_zero, zero_add, one_mul, neg_mul, map_mul, Complex.conj_ofReal]
  have hfac :
      ((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) * conj (r + 1) *
        (((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) * (r + 1)) +
      ((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) * conj (r - 1) *
        (-(((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) * (r - 1))) =
      ((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) ^ 2 *
        (conj (r + 1) * (r + 1) - conj (r - 1) * (r - 1)) := by ring
  rw [hfac, hsq, hc]
  have hd_ne : (1 + (‖r‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  push_cast; field_simp [hd_ne]; ring

lemma expectVal1_qubitFromRatio_X_imag (q : ℝ) :
    expectVal1 (qubitFromRatio (Complex.I * (q : ℂ))) pauliX =
      (((q ^ 2 - 1) / (1 + q ^ 2) : ℝ) : ℂ) := by
  have hnorm : ‖Complex.I * (q : ℂ)‖ = |q| := by simp
  have hd : 0 < 1 + q ^ 2 := by positivity
  have hd2 : 0 < 2 * (1 + q ^ 2) := by positivity
  simp only [expectVal1, Fin.sum_univ_two, qubitFromRatio, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, pauliX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
    zero_mul, add_zero, zero_add, one_mul, map_mul, Complex.conj_ofReal, hnorm, sq_abs]
  have hsq : ((1 / Real.sqrt (2 * (1 + q ^ 2)) : ℝ) : ℂ) ^ 2 = (1 / (2 * (1 + q ^ 2)) : ℂ) := by
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hd2)]; push_cast; rfl
  have hnum : conj (Complex.I * (q : ℂ) + 1) * (Complex.I * (q : ℂ) - 1) +
      conj (Complex.I * (q : ℂ) - 1) * (Complex.I * (q : ℂ) + 1) =
      (2 * ((q : ℂ) ^ 2 - 1)) := by
    simp only [map_add, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, map_one]
    ring_nf; simp
  have hfactor : ((1 / Real.sqrt (2 * (1 + q ^ 2)) : ℝ) : ℂ) * conj (Complex.I * (q : ℂ) + 1) *
        (((1 / Real.sqrt (2 * (1 + q ^ 2)) : ℝ) : ℂ) * (Complex.I * (q : ℂ) - 1)) +
      ((1 / Real.sqrt (2 * (1 + q ^ 2)) : ℝ) : ℂ) * conj (Complex.I * (q : ℂ) - 1) *
        (((1 / Real.sqrt (2 * (1 + q ^ 2)) : ℝ) : ℂ) * (Complex.I * (q : ℂ) + 1)) =
      ((1 / Real.sqrt (2 * (1 + q ^ 2)) : ℝ) : ℂ) ^ 2 *
        (conj (Complex.I * (q : ℂ) + 1) * (Complex.I * (q : ℂ) - 1) +
         conj (Complex.I * (q : ℂ) - 1) * (Complex.I * (q : ℂ) + 1)) := by ring
  rw [hfactor, hsq, hnum]
  have hd_ne : (1 + (q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  push_cast; field_simp [hd_ne]

lemma expectVal1_qubitFromRatio_Y_imag (q : ℝ) :
    expectVal1 (qubitFromRatio (Complex.I * (q : ℂ))) pauliY =
      ((2 * q / (1 + q ^ 2) : ℝ) : ℂ) := by
  have hnorm : ‖Complex.I * (q : ℂ)‖ = |q| := by simp
  have hd : 0 < 1 + q ^ 2 := by positivity
  have hd2 : 0 < 2 * (1 + q ^ 2) := by positivity
  simp only [expectVal1, Fin.sum_univ_two, qubitFromRatio, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, pauliY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
    zero_mul, add_zero, zero_add, map_mul, Complex.conj_ofReal, hnorm, sq_abs]
  have hsq : ((1 / Real.sqrt (2 * (1 + q ^ 2)) : ℝ) : ℂ) ^ 2 = (1 / (2 * (1 + q ^ 2)) : ℂ) := by
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hd2)]; push_cast; rfl
  have hnum : -Complex.I * (conj (Complex.I * (q : ℂ) + 1) * (Complex.I * (q : ℂ) - 1)) +
      Complex.I * (conj (Complex.I * (q : ℂ) - 1) * (Complex.I * (q : ℂ) + 1)) =
      (4 * (q : ℂ)) := by
    simp only [map_add, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, map_one]
    ring_nf; simp
  have hfactor : ((1 / Real.sqrt (2 * (1 + q ^ 2)) : ℝ) : ℂ) * conj (Complex.I * (q : ℂ) + 1) *
        (-Complex.I * (((1 / Real.sqrt (2 * (1 + q ^ 2)) : ℝ) : ℂ) * (Complex.I * (q : ℂ) - 1))) +
      ((1 / Real.sqrt (2 * (1 + q ^ 2)) : ℝ) : ℂ) * conj (Complex.I * (q : ℂ) - 1) *
        (Complex.I * (((1 / Real.sqrt (2 * (1 + q ^ 2)) : ℝ) : ℂ) * (Complex.I * (q : ℂ) + 1))) =
      ((1 / Real.sqrt (2 * (1 + q ^ 2)) : ℝ) : ℂ) ^ 2 *
        (-Complex.I * (conj (Complex.I * (q : ℂ) + 1) * (Complex.I * (q : ℂ) - 1)) +
         Complex.I * (conj (Complex.I * (q : ℂ) - 1) * (Complex.I * (q : ℂ) + 1))) := by ring
  rw [hfactor, hsq, hnum]
  have hd_ne : (1 + (q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  push_cast; field_simp [hd_ne]; ring

lemma expectVal1_smul (c : ℂ) (w : Fin 2 → ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    expectVal1 (c • w) A = ((‖c‖ ^ 2 : ℝ) : ℂ) * expectVal1 w A := by
  simp only [expectVal1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show conj c * conj (w i) * (c * A.mulVec w i) = (c * conj c) * (conj (w i) * A.mulVec w i) by ring,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- `fieldGate h` sends `qubitFromRatio r` to a unit scalar multiple of `qubitFromRatio (mobius h r)`. -/
lemma fieldGate_mulVec_qubitFromRatio (h : ℝ) (r : ℂ)
    (hden : (Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ) ≠ 0) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ (fieldGate h).mulVec (qubitFromRatio r) = γ • qubitFromRatio (mobius h r) := by
  have hraw : ∀ i : Fin 2,
      (fieldGate h).mulVec ![r + 1, r - 1] i =
      ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ)) * ![mobius h r + 1, mobius h r - 1] i := by
    have hmul : ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ)) * mobius h r =
        r * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ) := by
      unfold mobius; exact mul_div_cancel₀ _ hden
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        fieldGate_apply_00, fieldGate_apply_01, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      linear_combination -hmul
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        fieldGate_apply_10, fieldGate_apply_11, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, zero_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      linear_combination -hmul
  let c : ℂ := ((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) *
    ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ)) *
    ((Real.sqrt (2 * (1 + ‖mobius h r‖ ^ 2)) : ℝ) : ℂ)
  have hEq : (fieldGate h).mulVec (qubitFromRatio r) = c • qubitFromRatio (mobius h r) := by
    funext i
    simp only [qubitFromRatio, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hraw i, c]
    have hsq_pos : 0 < Real.sqrt (2 * (1 + ‖mobius h r‖ ^ 2)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hsq_ne : ((Real.sqrt (2 * (1 + ‖mobius h r‖ ^ 2)) : ℝ) : ℂ) ≠ 0 :=
      by exact_mod_cast (ne_of_gt hsq_pos)
    push_cast; field_simp [hsq_ne]
  have hn : ‖c‖ = 1 := by
    have h1 : vecNormSq1 ((fieldGate h).mulVec (qubitFromRatio r)) = 1 := by
      rw [fieldGate_mulVec_normSq, qubitFromRatio_normSq]
    rw [hEq] at h1
    simp only [vecNormSq1, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum] at h1
    rw [show (∑ a : Fin 2, ‖qubitFromRatio (mobius h r) a‖ ^ 2) = 1 from qubitFromRatio_normSq _] at h1
    rw [mul_one] at h1
    nlinarith [norm_nonneg c]
  exact ⟨c, hn, hEq⟩

lemma expectVal1_mobius_Z (h : ℝ) (r : ℂ)
    (hden : (Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ) ≠ 0) :
    expectVal1 (qubitFromRatio (mobius h r)) pauliZ = expectVal1 (qubitFromRatio r) pauliZ := by
  obtain ⟨γ, hγ, hEq⟩ := fieldGate_mulVec_qubitFromRatio h r hden
  have h1 : expectVal1 ((fieldGate h).mulVec (qubitFromRatio r)) pauliZ =
      expectVal1 (qubitFromRatio (mobius h r)) pauliZ := by
    rw [hEq, expectVal1_smul, hγ]; norm_num
  rw [← h1]
  simp only [expectVal1, Fin.sum_univ_two, Matrix.mulVec, dotProduct, pauliZ,
    fieldGate_apply_00, fieldGate_apply_01, fieldGate_apply_10, fieldGate_apply_11,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
    zero_mul, add_zero, zero_add, one_mul, neg_mul, map_mul]
  have h0 : ‖Complex.cos (h : ℂ) - Complex.I * Complex.sin (h : ℂ)‖ = 1 := by
    rw [show Complex.cos (h : ℂ) - Complex.I * Complex.sin (h : ℂ) =
        Complex.exp ((-h : ℝ) * Complex.I) by
      rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring]
    exact Complex.norm_exp_ofReal_mul_I (-h)
  have h1n : ‖Complex.cos (h : ℂ) + Complex.I * Complex.sin (h : ℂ)‖ = 1 := by
    rw [show Complex.cos (h : ℂ) + Complex.I * Complex.sin (h : ℂ) =
        Complex.exp ((h : ℝ) * Complex.I) by rw [Complex.exp_mul_I]; ring]
    exact Complex.norm_exp_ofReal_mul_I h
  have hc0 : conj (Complex.cos (h : ℂ) - Complex.I * Complex.sin (h : ℂ)) *
      (Complex.cos (h : ℂ) - Complex.I * Complex.sin (h : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h0]; norm_num
  have hc1 : conj (Complex.cos (h : ℂ) + Complex.I * Complex.sin (h : ℂ)) *
      (Complex.cos (h : ℂ) + Complex.I * Complex.sin (h : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1n]; norm_num
  linear_combination
    (conj (qubitFromRatio r 0) * qubitFromRatio r 0) * hc0 -
    (conj (qubitFromRatio r 1) * qubitFromRatio r 1) * hc1

lemma expectVal1_neg_ratio (r : ℂ) :
    expectVal1 (qubitFromRatio (-r)) pauliZ = -expectVal1 (qubitFromRatio r) pauliZ ∧
    expectVal1 (qubitFromRatio (-r)) pauliX = expectVal1 (qubitFromRatio r) pauliX ∧
    expectVal1 (qubitFromRatio (-r)) pauliY = -expectVal1 (qubitFromRatio r) pauliY := by
  have hn : ‖-r‖ = ‖r‖ := norm_neg r
  have hswap : ∀ i : Fin 2, qubitFromRatio (-r) i = -qubitFromRatio r (1 - i) := by
    intro i; fin_cases i <;> simp [qubitFromRatio, hn] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [expectVal1_qubitFromRatio_Z, Complex.neg_re, hn]; push_cast; ring
  · simp only [expectVal1, Fin.sum_univ_two, Matrix.mulVec, dotProduct, pauliX,
      hswap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      zero_mul, add_zero, zero_add, one_mul, map_neg, Fin.sub_self, sub_zero]
    ring
  · simp only [expectVal1, Fin.sum_univ_two, Matrix.mulVec, dotProduct, pauliY,
      hswap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      zero_mul, add_zero, zero_add, map_neg, Fin.sub_self, sub_zero]
    ring

lemma expectVal1_mobius_XY (h : ℝ) (r : ℂ)
    (hden : (Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ) ≠ 0) :
    expectVal1 (qubitFromRatio (mobius h r)) pauliX =
      (Real.cos (2 * h) : ℂ) * expectVal1 (qubitFromRatio r) pauliX -
      (Real.sin (2 * h) : ℂ) * expectVal1 (qubitFromRatio r) pauliY ∧
    expectVal1 (qubitFromRatio (mobius h r)) pauliY =
      (Real.sin (2 * h) : ℂ) * expectVal1 (qubitFromRatio r) pauliX +
      (Real.cos (2 * h) : ℂ) * expectVal1 (qubitFromRatio r) pauliY := by
  obtain ⟨γ, hγ, hEq⟩ := fieldGate_mulVec_qubitFromRatio h r hden
  have hred : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      expectVal1 (qubitFromRatio (mobius h r)) A =
      expectVal1 (qubitFromRatio r) ((fieldGate h)ᴴ * A * fieldGate h) := by
    intro A
    have h1 : expectVal1 ((fieldGate h).mulVec (qubitFromRatio r)) A =
        expectVal1 (qubitFromRatio (mobius h r)) A := by
      rw [hEq, expectVal1_smul, hγ]; norm_num
    rw [← h1]
    simp only [expectVal1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.mul_apply, map_add, map_mul, Complex.star_def]
    ring
  have hc : (Real.cos (2 * h) : ℂ) = (Real.cos h : ℂ) ^ 2 - (Real.sin h : ℂ) ^ 2 := by
    exact_mod_cast (by rw [Real.cos_two_mul]; linarith [Real.cos_sq_add_sin_sq h] :
      Real.cos (2 * h) = Real.cos h ^ 2 - Real.sin h ^ 2)
  have hs : (Real.sin (2 * h) : ℂ) = 2 * (Real.sin h : ℂ) * (Real.cos h : ℂ) := by
    exact_mod_cast Real.sin_two_mul h
  have hX : (fieldGate h)ᴴ * pauliX * fieldGate h =
      (Real.cos (2 * h) : ℂ) • pauliX - (Real.sin (2 * h) : ℂ) • pauliY := by
    rw [fieldGate_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        fieldGate_apply_00, fieldGate_apply_01, fieldGate_apply_10, fieldGate_apply_11,
        pauliX, pauliY, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
        Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs,
        mul_zero, zero_mul, add_zero, zero_add, sub_self] <;>
      try (ring_nf; simp only [Complex.I_sq]; ring)
  have hY : (fieldGate h)ᴴ * pauliY * fieldGate h =
      (Real.sin (2 * h) : ℂ) • pauliX + (Real.cos (2 * h) : ℂ) • pauliY := by
    rw [fieldGate_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        fieldGate_apply_00, fieldGate_apply_01, fieldGate_apply_10, fieldGate_apply_11,
        pauliX, pauliY, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
        Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs,
        mul_zero, zero_mul, add_zero, zero_add] <;>
      try (ring_nf; simp only [Complex.I_sq, Complex.I_pow_three]; ring)
  constructor
  · rw [hred pauliX, hX]
    simp only [expectVal1, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
  · rw [hred pauliY, hY]
    simp only [expectVal1, Matrix.add_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring

/-! ## 3. Dimer Expectation Lemmas for `Z⊗Z`, `X⊗X`, `Y⊗Y` -/

lemma dimerExpect2_ZZ (u v : Fin 2 → ℂ) :
    dimerExpect2 u v (twoSiteKron pauliZ pauliZ) = expectVal1 u pauliZ * expectVal1 v pauliZ := by
  simp only [dimerExpect2, Fintype.sum_prod_type, Fin.sum_univ_two, dimerVecStar,
    twoSiteKron, pauliZ, expectVal1, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, neg_mul, map_mul, starRingEnd_self_apply]
  have h00' := isingPhase_mul_conj 0 0
  have h01' := isingPhase_mul_conj 0 1
  have h10' := isingPhase_mul_conj 1 0
  have h11' := isingPhase_mul_conj 1 1
  linear_combination
    (conj (u 0) * u 0 * (conj (v 0) * v 0)) * h00' -
    (conj (u 0) * u 0 * (conj (v 1) * v 1)) * h01' -
    (conj (u 1) * u 1 * (conj (v 0) * v 0)) * h10' +
    (conj (u 1) * u 1 * (conj (v 1) * v 1)) * h11'

lemma dimerExpectRight_Z (u v : Fin 2 → ℂ) (hu : vecNormSq1 u = 1) :
    dimerExpectRight u v pauliZ = expectVal1 v pauliZ := by
  have hu' : conj (u 0) * u 0 + conj (u 1) * u 1 = 1 := by
    have : ∀ a : Fin 2, conj (u a) * u a = ((‖u a‖ ^ 2 : ℝ) : ℂ) := fun a => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [this 0, this 1]; exact_mod_cast (by simpa [vecNormSq1, Fin.sum_univ_two] using hu)
  simp only [dimerExpectRight, dimerExpect2, Fintype.sum_prod_type, Fin.sum_univ_two, dimerVecStar,
    twoSiteKron, pauliI, pauliZ, expectVal1, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, neg_mul, map_mul, starRingEnd_self_apply]
  have h00' := isingPhase_mul_conj 0 0
  have h01' := isingPhase_mul_conj 0 1
  have h10' := isingPhase_mul_conj 1 0
  have h11' := isingPhase_mul_conj 1 1
  linear_combination
    (conj (u 0) * u 0 * (conj (v 0) * v 0)) * h00' -
    (conj (u 0) * u 0 * (conj (v 1) * v 1)) * h01' +
    (conj (u 1) * u 1 * (conj (v 0) * v 0)) * h10' -
    (conj (u 1) * u 1 * (conj (v 1) * v 1)) * h11' +
    (conj (v 0) * v 0 - conj (v 1) * v 1) * hu'

lemma dimerExpectLeft_Z (u v : Fin 2 → ℂ) (hv : vecNormSq1 v = 1) :
    dimerExpectLeft u v pauliZ = expectVal1 u pauliZ := by
  have hswap : ∀ a b : Fin 2, dimerVecStar u v a b = dimerVecStar v u b a := fun a b => by
    simp only [dimerVecStar, isingPhase_comm a b]; ring
  have hEq : dimerExpectLeft u v pauliZ = dimerExpectRight v u pauliZ := by
    simp only [dimerExpectLeft, dimerExpectRight, dimerExpect2, Fintype.sum_prod_type,
      Fin.sum_univ_two, twoSiteKron, pauliI, pauliZ, hswap]; ring
  rw [hEq, dimerExpectRight_Z v u hv]

lemma dimerExpect2_XX (u v : Fin 2 → ℂ) :
    dimerExpect2 u v (twoSiteKron pauliX pauliX) = expectVal1 u pauliX * expectVal1 v pauliX := by
  have h00_11 : isingPhase 0 0 * conj (isingPhase 1 1) = 1 := by
    rw [isingPhase_eq_of_eq 0 0 rfl, ← isingPhase_eq_of_eq 1 1 rfl, isingPhase_mul_conj]
  have h01_10 : isingPhase 0 1 * conj (isingPhase 1 0) = 1 := by
    rw [isingPhase_eq_of_ne 0 1 (by decide), ← isingPhase_eq_of_ne 1 0 (by decide), isingPhase_mul_conj]
  have h10_01 : isingPhase 1 0 * conj (isingPhase 0 1) = 1 := by
    rw [isingPhase_comm 1 0, isingPhase_mul_conj]
  have h11_00 : isingPhase 1 1 * conj (isingPhase 0 0) = 1 := by
    rw [isingPhase_eq_of_eq 1 1 rfl, ← isingPhase_eq_of_eq 0 0 rfl, isingPhase_mul_conj]
  simp only [dimerExpect2, Fintype.sum_prod_type, Fin.sum_univ_two, dimerVecStar,
    twoSiteKron, pauliX, expectVal1, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, map_mul, starRingEnd_self_apply]
  linear_combination
    (conj (u 0) * u 1 * (conj (v 0) * v 1)) * h00_11 +
    (conj (u 0) * u 1 * (conj (v 1) * v 0)) * h01_10 +
    (conj (u 1) * u 0 * (conj (v 0) * v 1)) * h10_01 +
    (conj (u 1) * u 0 * (conj (v 1) * v 0)) * h11_00

lemma dimerExpect2_YY (u v : Fin 2 → ℂ) :
    dimerExpect2 u v (twoSiteKron pauliY pauliY) = expectVal1 u pauliY * expectVal1 v pauliY := by
  have h00_11 : isingPhase 0 0 * conj (isingPhase 1 1) = 1 := by
    rw [isingPhase_eq_of_eq 0 0 rfl, ← isingPhase_eq_of_eq 1 1 rfl, isingPhase_mul_conj]
  have h01_10 : isingPhase 0 1 * conj (isingPhase 1 0) = 1 := by
    rw [isingPhase_eq_of_ne 0 1 (by decide), ← isingPhase_eq_of_ne 1 0 (by decide), isingPhase_mul_conj]
  have h10_01 : isingPhase 1 0 * conj (isingPhase 0 1) = 1 := by
    rw [isingPhase_comm 1 0, isingPhase_mul_conj]
  have h11_00 : isingPhase 1 1 * conj (isingPhase 0 0) = 1 := by
    rw [isingPhase_eq_of_eq 1 1 rfl, ← isingPhase_eq_of_eq 0 0 rfl, isingPhase_mul_conj]
  simp only [dimerExpect2, Fintype.sum_prod_type, Fin.sum_univ_two, dimerVecStar,
    twoSiteKron, pauliY, expectVal1, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, zero_add, map_mul, starRingEnd_self_apply]
  have t00 : isingPhase 0 0 * conj (u 0) * conj (v 0) * (-Complex.I * -Complex.I) * (conj (isingPhase 1 1) * u 1 * v 1) =
      (conj (u 0) * (-Complex.I * u 1)) * (conj (v 0) * (-Complex.I * v 1)) := by
    calc _ = (isingPhase 0 0 * conj (isingPhase 1 1)) * ((conj (u 0) * (-Complex.I * u 1)) * (conj (v 0) * (-Complex.I * v 1))) := by ring
      _ = _ := by rw [h00_11, one_mul]
  have t01 : isingPhase 0 1 * conj (u 0) * conj (v 1) * (-Complex.I * Complex.I) * (conj (isingPhase 1 0) * u 1 * v 0) =
      (conj (u 0) * (-Complex.I * u 1)) * (conj (v 1) * (Complex.I * v 0)) := by
    calc _ = (isingPhase 0 1 * conj (isingPhase 1 0)) * ((conj (u 0) * (-Complex.I * u 1)) * (conj (v 1) * (Complex.I * v 0))) := by ring
      _ = _ := by rw [h01_10, one_mul]
  have t10 : isingPhase 1 0 * conj (u 1) * conj (v 0) * (Complex.I * -Complex.I) * (conj (isingPhase 0 1) * u 0 * v 1) =
      (conj (u 1) * (Complex.I * u 0)) * (conj (v 0) * (-Complex.I * v 1)) := by
    calc _ = (isingPhase 1 0 * conj (isingPhase 0 1)) * ((conj (u 1) * (Complex.I * u 0)) * (conj (v 0) * (-Complex.I * v 1))) := by ring
      _ = _ := by rw [h10_01, one_mul]
  have t11 : isingPhase 1 1 * conj (u 1) * conj (v 1) * (Complex.I * Complex.I) * (conj (isingPhase 0 0) * u 0 * v 0) =
      (conj (u 1) * (Complex.I * u 0)) * (conj (v 1) * (Complex.I * v 0)) := by
    calc _ = (isingPhase 1 1 * conj (isingPhase 0 0)) * ((conj (u 1) * (Complex.I * u 0)) * (conj (v 1) * (Complex.I * v 0))) := by ring
      _ = _ := by rw [h11_00, one_mul]
  rw [t00, t01, t10, t11]; ring

lemma isingPhase_00_conj_01 : isingPhase 0 0 * conj (isingPhase 0 1) = -Complex.I := by
  rw [isingPhase_00, isingPhase_01]
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hs : ((Real.sqrt 2 * (1 / 2) : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; norm_num
  ring_nf; simp only [Complex.I_sq, hs]; ring

lemma isingPhase_01_conj_00 : isingPhase 0 1 * conj (isingPhase 0 0) = Complex.I := by
  rw [isingPhase_00, isingPhase_01]
  simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hs : ((Real.sqrt 2 * (1 / 2) : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; norm_num
  ring_nf; simp only [Complex.I_sq, hs]; ring


end StrongETHCircuits.DimerScars
