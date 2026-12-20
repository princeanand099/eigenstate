import ChallengeDefs
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecificLimits.Normed
import StrongETHCircuits.PerturbationAndStrict.Part01

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.Perturbation
section Helpers
lemma perturbation_diag_condition {L : ℕ} (hL : 2 ≤ L) (b h : ℝ)
    {φ : ℝ → Fin (2 ^ L) → Config L → ℂ} {lam : ℝ → Fin (2 ^ L) → ℂ} {ε : ℝ}
    (hε : 0 < ε)
    (hφ_an : ∀ i, AnalyticAt ℝ (fun δ => φ δ i) 0)
    (hlam_an : ∀ i, AnalyticAt ℝ (fun δ => lam δ i) 0)
    (hONB : ∀ δ, |δ| < ε → isOrthonormalBasis (φ δ))
    (heig : ∀ δ, |δ| < ε → ∀ i,
      (circuitUbhDelta L b h δ).mulVec (φ δ i) = lam δ i • φ δ i)
    {i j : Fin (2 ^ L)} (hdeg : lam 0 j = lam 0 i) (hne : j ≠ i) :
    innerProd (φ 0 j) ((H1Op L).mulVec (φ 0 i)) = 0 := by
  let U0 := circuitUbh L b h
  have hU0_left : U0ᴴ * U0 = 1 := circuitUbh_unitary L b h
  have hD0 : diagZZExp L 0 = 1 := by
    ext s t; simp [diagZZExp, Matrix.one_apply]
  have hφ0_eig : ∀ k, U0.mulVec (φ 0 k) = lam 0 k • φ 0 k := fun k => by
    simpa [circuitUbhDelta, hD0, U0] using heig 0 (by simpa using hε) k
  have hφ0_norm : ∀ k, isNormalized (φ 0 k) := fun k => by
    have := hONB 0 (by simpa using hε) k k
    simp only [↓reduceIte, innerProd_self_eq_vecNormSq'] at this
    exact_mod_cast this
  have hφ'_at : HasDerivAt (fun δ => φ δ i) (deriv (fun δ => φ δ i) 0) 0 :=
    (hφ_an i).differentiableAt.hasDerivAt
  have hlam'_at : HasDerivAt (fun δ => lam δ i) (deriv (fun δ => lam δ i) 0) 0 :=
    (hlam_an i).differentiableAt.hasDerivAt
  set φ' : Config L → ℂ := deriv (fun δ => φ δ i) 0
  set lam' : ℂ := deriv (fun δ => lam δ i) 0
  have hφ'_entry : ∀ r : Config L, HasDerivAt (fun δ => φ δ i r) (φ' r) 0 := fun r =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Config L => ℂ) r).hasFDerivAt.comp_hasDerivAt
      0 hφ'_at)
  have hLHS : ∀ s : Config L,
      HasDerivAt (fun δ => (circuitUbhDelta L b h δ).mulVec (φ δ i) s)
        (((-Complex.I • (U0 * H1Op L)).mulVec (φ 0 i)) s + (U0.mulVec φ') s) 0 := by
    intro s
    have hsum : ∀ δ, (circuitUbhDelta L b h δ).mulVec (φ δ i) s =
        ∑ r, circuitUbhDelta L b h δ s r * φ δ i r := fun δ => by simp [Matrix.mulVec, dotProduct]
    simp_rw [hsum]
    have hterm : ∀ r,
        HasDerivAt (fun δ => circuitUbhDelta L b h δ s r * φ δ i r)
          ((-Complex.I • (U0 * H1Op L)) s r * φ 0 i r + U0 s r * φ' r) 0 := by
      intro r
      have hU_r := hasDerivAt_circuitUbhDelta_entry L hL b h s r
      have hval : circuitUbhDelta L b h 0 s r = U0 s r := by simp [circuitUbhDelta, hD0, U0]
      convert hU_r.mul (hφ'_entry r) using 1
      simp [hval, U0]
    have htot := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) => hterm r
    have hval' : ((-Complex.I • (U0 * H1Op L)).mulVec (φ 0 i)) s + (U0.mulVec φ') s =
        ∑ r : Config L, ((-Complex.I • (U0 * H1Op L)) s r * φ 0 i r + U0 s r * φ' r) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
    rw [hval']
    exact htot
  have hRHS : ∀ s : Config L,
      HasDerivAt (fun δ => (lam δ i • φ δ i) s)
        (lam' * φ 0 i s + lam 0 i * φ' s) 0 := fun s =>
    hlam'_at.mul (hφ'_entry s)
  have heq_vec : (-Complex.I • (U0 * H1Op L)).mulVec (φ 0 i) + U0.mulVec φ' =
      lam' • φ 0 i + lam 0 i • φ' := by
    funext s
    have hev : (fun δ => (circuitUbhDelta L b h δ).mulVec (φ δ i) s) =ᶠ[nhds 0]
        (fun δ => (lam δ i • φ δ i) s) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with δ hδ
      have hlt : |δ| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hδ
      exact congrFun (heig δ hlt i) s
    exact ((hLHS s).congr_of_eventuallyEq hev.symm).unique (hRHS s)
  have hip : innerProd (φ 0 j) ((-Complex.I • (U0 * H1Op L)).mulVec (φ 0 i) + U0.mulVec φ') =
      innerProd (φ 0 j) (lam' • φ 0 i + lam 0 i • φ') := congrArg (innerProd (φ 0 j)) heq_vec
  rw [innerProd_add_right', innerProd_add_right', innerProd_smul_right', innerProd_smul_right',
    Matrix.smul_mulVec, innerProd_smul_right'] at hip
  have horth : innerProd (φ 0 j) (φ 0 i) = 0 := by
    simpa [hne] using hONB 0 (by simpa using hε) j i
  have hUφ' : innerProd (φ 0 j) (U0.mulVec φ') = lam 0 i * innerProd (φ 0 j) φ' := by
    rw [innerProd_mulVec_conjTranspose',
      conjTranspose_mulVec_of_unitary_eigenvec U0 hU0_left (hφ0_norm j) (hφ0_eig j),
      innerProd_smul_left', starRingEnd_self_apply, hdeg]
  have hUH1 : innerProd (φ 0 j) ((U0 * H1Op L).mulVec (φ 0 i)) =
      lam 0 i * innerProd (φ 0 j) ((H1Op L).mulVec (φ 0 i)) := by
    rw [← Matrix.mulVec_mulVec, innerProd_mulVec_conjTranspose',
      conjTranspose_mulVec_of_unitary_eigenvec U0 hU0_left (hφ0_norm j) (hφ0_eig j),
      innerProd_smul_left', starRingEnd_self_apply, hdeg]
  rw [horth, mul_zero, zero_add, hUφ', hUH1] at hip
  have hcancel : -Complex.I * lam 0 i * innerProd (φ 0 j) ((H1Op L).mulVec (φ 0 i)) = 0 := by
    linear_combination hip
  have hlam_ne : lam 0 i ≠ 0 := by
    intro h0
    have := eigenval_norm_one U0 hU0_left (hφ0_norm i) (hφ0_eig i)
    simp [h0] at this
  have hc_ne : -Complex.I * lam 0 i ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hlam_ne
  exact (mul_eq_zero.mp hcancel).resolve_left hc_ne

/-- If `U_{b,h}` has a normalized joint eigenvector `Ψ` with `S` whose `Z_0 Z_1` expectation
has real part `≤ -c`, then every analytic eigenbasis limit of `U_{b,h,δ}` contains a
joint eigenvector with `(expectVal (φ 0 i) Z_0 Z_1).re ≤ -c`. -/
lemma perturbation_selects_bound {L : ℕ} (hL : 2 ≤ L) (b h : ℝ) (c : ℝ)
    (hΨ : ∃ Ψ : Config L → ℂ,
      isJointEigenvec (circuitUbh L b h) (shiftOp L) Ψ ∧
      (expectVal Ψ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re ≤ -c)
    {φ : ℝ → Fin (2 ^ L) → Config L → ℂ} {lam : ℝ → Fin (2 ^ L) → ℂ} {ε : ℝ}
    (hε : 0 < ε)
    (hφ_an : ∀ i, AnalyticAt ℝ (fun δ => φ δ i) 0)
    (hlam_an : ∀ i, AnalyticAt ℝ (fun δ => lam δ i) 0)
    (hONB : ∀ δ, |δ| < ε → isOrthonormalBasis (φ δ))
    (heig : ∀ δ, |δ| < ε → ∀ i,
      (circuitUbhDelta L b h δ).mulVec (φ δ i) = lam δ i • φ δ i)
    (hsh : ∀ δ, |δ| < ε → ∀ i, ∃ ν : ℂ, (shiftOp L).mulVec (φ δ i) = ν • φ δ i) :
    ∃ i : Fin (2 ^ L),
      isJointEigenvec (circuitUbh L b h) (shiftOp L) (φ 0 i) ∧
      (expectVal (φ 0 i) (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re ≤ -c := by
  obtain ⟨Ψ, ⟨hΨ_norm, ⟨μ, hΨ_U⟩, ⟨νΨ, hΨ_S⟩⟩, hΨ_val⟩ := hΨ
  let U0 := circuitUbh L b h
  have hU0_left : U0ᴴ * U0 = 1 := circuitUbh_unitary L b h
  have hD0 : diagZZExp L 0 = 1 := by ext a d; simp [diagZZExp, Matrix.one_apply]
  have hφ0_onb : isOrthonormalBasis (φ 0) := hONB 0 (by simpa using hε)
  have hφ0_eig : ∀ i, U0.mulVec (φ 0 i) = lam 0 i • φ 0 i := fun i => by
    simpa [circuitUbhDelta, hD0, U0] using heig 0 (by simpa using hε) i
  have hφ0_norm : ∀ i, isNormalized (φ 0 i) := fun i => by
    have := hφ0_onb i i; simp only [↓reduceIte, innerProd_self_eq_vecNormSq'] at this
    exact_mod_cast this
  have hφ0_sh : ∀ i, ∃ ν : ℂ, (shiftOp L).mulVec (φ 0 i) = ν • φ 0 i :=
    hsh 0 (by simpa using hε)
  let I : Finset (Fin (2 ^ L)) := Finset.univ.filter fun i => lam 0 i = μ
  let coef : Fin (2 ^ L) → ℂ := fun i => innerProd (φ 0 i) Ψ
  have hcoef_zero : ∀ i, i ∉ I → coef i = 0 := by
    intro i hi
    have hne : lam 0 i ≠ μ := by simpa [I] using hi
    exact innerProd_orth_of_unitary_eigenvecs' U0 hU0_left (hφ0_eig i) hΨ_U hne
  have hΨ_exp : Ψ = ∑ i ∈ I, coef i • φ 0 i := by
    have h := orthonormalBasis_expansion hφ0_onb Ψ
    rw [h]
    exact (Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by
      exact smul_eq_zero.mpr (Or.inl (hcoef_zero i hi))).symm
  have hsum_w : ∑ i ∈ I, ‖coef i‖ ^ 2 = 1 := by
    have h := orthonormalBasis_parseval hφ0_onb Ψ
    rw [hΨ_norm] at h
    rw [← h]
    exact Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by
      simp [hcoef_zero i hi]
  have hexp_H1 : expectVal Ψ (H1Op L) =
      ∑ i ∈ I, ((‖coef i‖ ^ 2 : ℝ) : ℂ) * expectVal (φ 0 i) (H1Op L) := by
    simp only [expectVal]
    conv_lhs => rw [hΨ_exp]
    rw [Matrix.mulVec_sum, innerProd_sum_left']
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [innerProd_smul_left', innerProd_sum_right']
    simp_rw [Matrix.mulVec_smul, innerProd_smul_right']
    rw [Finset.sum_eq_single j]
    · rw [← mul_assoc, mul_comm (conj (coef j)) (coef j), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    · intro i hi hne
      have hdeg : lam 0 j = lam 0 i := by
        have hj' : lam 0 j = μ := (Finset.mem_filter.mp hj).2
        have hi' : lam 0 i = μ := (Finset.mem_filter.mp hi).2
        rw [hj', hi']
      rw [perturbation_diag_condition hL b h hε hφ_an hlam_an hONB heig hdeg hne.symm, mul_zero]
    · intro h; exact absurd hj h
  have hH1_eq : ∀ {w : Config L → ℂ}, isNormalized w →
      (∃ ν : ℂ, (shiftOp L).mulVec w = ν • w) →
      expectVal w (H1Op L) =
        (L : ℂ) * expectVal w (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    intro w hw ⟨ν, hν⟩
    simp only [expectVal, H1Op, Matrix.sum_mulVec, innerProd_sum_right']
    have : ∀ j : Fin L,
        innerProd w ((embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j)).mulVec w) =
        expectVal w (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩) :=
      fun j => expectVal_ZZ_eq_of_shift_eigenvec hL hw hν j
    simp_rw [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rfl
  have hsum_re : ∑ i ∈ I, ‖coef i‖ ^ 2 *
      (expectVal (φ 0 i) (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re =
      (expectVal Ψ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re := by
    have h1 := hexp_H1
    rw [hH1_eq hΨ_norm ⟨νΨ, hΨ_S⟩] at h1
    have h2 : ∑ i ∈ I, ((‖coef i‖ ^ 2 : ℝ) : ℂ) * expectVal (φ 0 i) (H1Op L) =
        (L : ℂ) * ∑ i ∈ I, ((‖coef i‖ ^ 2 : ℝ) : ℂ) *
          expectVal (φ 0 i) (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hH1_eq (hφ0_norm i) (hφ0_sh i)]; ring
    rw [h2] at h1
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h3 := mul_left_cancel₀ hL_ne h1
    have hre := congrArg Complex.re h3
    simpa [Complex.re_sum, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im] using hre.symm
  by_contra hall
  push Not at hall
  have hstrict : ∑ i ∈ I, ‖coef i‖ ^ 2 * (-c) <
      ∑ i ∈ I, ‖coef i‖ ^ 2 *
        (expectVal (φ 0 i) (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re := by
    have hneI : I.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hsum_w
    have hex_pos : ∃ i ∈ I, 0 < ‖coef i‖ ^ 2 := by
      by_contra hno; push Not at hno
      have h0 : ∑ i ∈ I, ‖coef i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => le_antisymm (hno i hi) (sq_nonneg _)
      linarith [hsum_w]
    obtain ⟨i₀, hi₀, hpos⟩ := hex_pos
    refine Finset.sum_lt_sum (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
    · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact le_of_lt (hall i ⟨hφ0_norm i, ⟨lam 0 i, hφ0_eig i⟩, hφ0_sh i⟩)
    · exact mul_lt_mul_of_pos_left
        (hall i₀ ⟨hφ0_norm i₀, ⟨lam 0 i₀, hφ0_eig i₀⟩, hφ0_sh i₀⟩) hpos
  rw [← Finset.sum_mul, hsum_w, one_mul, hsum_re] at hstrict
  linarith [hΨ_val]

end Helpers

/-! ## Section 5: Dimer Scar States, Period-2 Orbit, and Part (1) -/

section DimerScars

noncomputable def vecNormSq1 (w : Fin 2 → ℂ) : ℝ :=
  ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2

lemma vecNormSq1_eq_sum (w : Fin 2 → ℂ) :
    vecNormSq1 w = ∑ a : Fin 2, ‖w a‖ ^ 2 := by
  simp [vecNormSq1, Fin.sum_univ_two]

lemma T_param_pos {b : ℝ} (hb : |b| < Real.pi / 4) : 0 < T_param b := by
  unfold T_param
  have h1 : 0 < Real.pi / 4 - b := by linarith [(abs_lt.mp hb).2]
  have h2 : Real.pi / 4 - b < Real.pi / 2 := by linarith [(abs_lt.mp hb).1]
  exact Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2

lemma T_param_eq_cos_sub_sin {b : ℝ} (hb : |b| < Real.pi / 4) :
    T_param b = (Real.cos b - Real.sin b) / (Real.cos b + Real.sin b) := by
  have h1 : 0 < Real.pi / 4 - b := by linarith [(abs_lt.mp hb).2]
  have h2 : Real.pi / 4 - b < Real.pi / 2 := by linarith [(abs_lt.mp hb).1]
  unfold T_param
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 / 2 ≠ 0 := by positivity
  have hden : Real.cos b + Real.sin b ≠ 0 := by
    have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
    rw [Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at this
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  field_simp [hsq, hden]

lemma dimerRatioX_quad (b h : ℝ) (hd : 4 * T_param b > (beta_h b h) ^ 2) :
    dimerRatioX b h ^ 2 - Complex.I * (beta_h b h : ℂ) * dimerRatioX b h - (T_param b : ℂ) = 0 := by
  unfold dimerRatioX
  have hsq : ((Real.sqrt (4 * T_param b - (beta_h b h) ^ 2) : ℂ)) ^ 2 =
      ((4 * T_param b - (beta_h b h) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  push_cast at hsq ⊢
  ring_nf
  rw [mul_comm (T_param b) 4]
  simp only [Complex.I_sq]
  linear_combination hsq / 4

lemma dimerRatioX_ne_zero (b h : ℝ) (hd : 4 * T_param b > (beta_h b h) ^ 2) :
    dimerRatioX b h ≠ 0 := by
  intro h0
  have hq := dimerRatioX_quad b h hd
  rw [h0] at hq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    zero_sub, neg_eq_zero] at hq
  have hT0 : T_param b = 0 := by exact_mod_cast hq
  nlinarith [sq_nonneg (beta_h b h)]

lemma dimerRatioX_norm_sq (b h : ℝ) (hd : 4 * T_param b > (beta_h b h) ^ 2) :
    ‖dimerRatioX b h‖ ^ 2 = T_param b := by
  unfold dimerRatioX
  rw [← Complex.normSq_eq_norm_sq]
  have hre : (((Real.sqrt (4 * T_param b - (beta_h b h) ^ 2) : ℂ) +
      Complex.I * (beta_h b h : ℂ)) / 2).re =
      Real.sqrt (4 * T_param b - (beta_h b h) ^ 2) / 2 := by
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
  have him : (((Real.sqrt (4 * T_param b - (beta_h b h) ^ 2) : ℂ) +
      Complex.I * (beta_h b h : ℂ)) / 2).im =
      beta_h b h / 2 := by
    simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
  rw [Complex.normSq_apply, hre, him]
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 4 * T_param b - (beta_h b h) ^ 2)]

lemma dimerRatioY_eq_neg_conj (b h : ℝ) (_hT : 0 < T_param b)
    (hd : 4 * T_param b > (beta_h b h) ^ 2) :
    dimerRatioY b h = -conj (dimerRatioX b h) := by
  have hx0 : dimerRatioX b h ≠ 0 := dimerRatioX_ne_zero b h hd
  have hmul : dimerRatioX b h * conj (dimerRatioX b h) = (T_param b : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, dimerRatioX_norm_sq b h hd]
  unfold dimerRatioY
  rw [div_eq_iff hx0]
  linear_combination hmul

lemma dimerRatioY_norm_sq (b h : ℝ) (hT : 0 < T_param b)
    (hd : 4 * T_param b > (beta_h b h) ^ 2) :
    ‖dimerRatioY b h‖ ^ 2 = T_param b := by
  rw [dimerRatioY_eq_neg_conj b h hT hd, norm_neg, Complex.norm_conj,
    dimerRatioX_norm_sq b h hd]

lemma dimerRatioY_quad (b h : ℝ) (hT : 0 < T_param b)
    (hd : 4 * T_param b > (beta_h b h) ^ 2) :
    dimerRatioY b h ^ 2 - Complex.I * (beta_h b h : ℂ) * dimerRatioY b h - (T_param b : ℂ) = 0 := by
  have hx := congrArg conj (dimerRatioX_quad b h hd)
  simp only [map_sub, map_pow, map_mul, map_zero, Complex.conj_I, Complex.conj_ofReal] at hx
  rw [dimerRatioY_eq_neg_conj b h hT hd]
  linear_combination hx

lemma qubitFromRatio_normSq (r : ℂ) : vecNormSq1 (qubitFromRatio r) = 1 := by
  unfold vecNormSq1 qubitFromRatio
  have hden_pos : 0 < 2 * (1 + ‖r‖ ^ 2) := by positivity
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_mul, mul_pow]
  have hscal : ‖((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ)‖ ^ 2 = 1 / (2 * (1 + ‖r‖ ^ 2)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
      Real.sq_sqrt (le_of_lt hden_pos)]
  rw [hscal, ← mul_add]
  have hsum : ‖r + 1‖ ^ 2 + ‖r - 1‖ ^ 2 = 2 * (1 + ‖r‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [hsum]
  field_simp [ne_of_gt hden_pos]

lemma expectVal1_pauliZ_qubitFromRatio (r : ℂ) :
    expectVal1 (qubitFromRatio r) pauliZ = ((2 * r.re / (1 + ‖r‖ ^ 2) : ℝ) : ℂ) := by
  have hden_pos : 0 < 2 * (1 + ‖r‖ ^ 2) := by positivity
  unfold expectVal1 qubitFromRatio
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, pauliZ,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
    zero_mul, add_zero, zero_add, neg_mul, one_mul]
  have h0 : conj (r + 1) * (r + 1) = ((‖r + 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : conj (r - 1) * (r - 1) = ((‖r - 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hscal : (1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) ^ 2 = 1 / (2 * (1 + ‖r‖ ^ 2)) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hden_pos)]
  have hdiff : ‖r + 1‖ ^ 2 - ‖r - 1‖ ^ 2 = 4 * r.re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  calc ((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) * conj (r + 1) *
          (((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) * (r + 1)) +
        ((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) * conj (r - 1) *
          -(((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) * (r - 1))
      = (((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) ^ 2 : ℝ) : ℂ) *
          (conj (r + 1) * (r + 1) - conj (r - 1) * (r - 1)) := by push_cast; ring
    _ = ((1 / (2 * (1 + ‖r‖ ^ 2)) * (‖r + 1‖ ^ 2 - ‖r - 1‖ ^ 2) : ℝ) : ℂ) := by
          rw [hscal, h0, h1]; push_cast; ring
    _ = ((2 * r.re / (1 + ‖r‖ ^ 2) : ℝ) : ℂ) := by
          rw [hdiff]; push_cast; field_simp [show (1 + ‖r‖ ^ 2) ≠ 0 by positivity]; ring

def configPairEquiv' {L : ℕ} (hEven : Even L) :
    Config L ≃ (Fin (L / 2) → Fin 2 × Fin 2) where
  toFun s m := (s ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩,
                s ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)
  invFun p j :=
    if j.val % 2 = 0 then (p ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩).1
    else (p ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩).2
  left_inv s := funext fun j => by
    by_cases he : j.val % 2 = 0
    · simp only [he, ↓reduceIte]; congr 1; apply Fin.ext; dsimp; omega
    · simp only [he, ↓reduceIte]; congr 1; apply Fin.ext; dsimp; omega
  right_inv p := funext fun m => by
    apply Prod.ext
    · dsimp; simp [show (2 * m.val) % 2 = 0 by omega, show (2 * m.val) / 2 = m.val by omega]
    · dsimp; simp [show (2 * m.val + 1) / 2 = m.val by omega]

lemma dimerVec_norm_sq (u v : Fin 2 → ℂ) (a b : Fin 2) :
    ‖dimerVec u v a b‖ ^ 2 = ‖u a‖ ^ 2 * ‖v b‖ ^ 2 := by
  unfold dimerVec
  have hph : ‖Complex.exp (Complex.I * (↑Real.pi / 4) * (↑(zSign a) * ↑(zSign b)))‖ = 1 := by
    rw [show Complex.I * (↑Real.pi / 4) * (↑(zSign a) * ↑(zSign b)) =
        (((Real.pi / 4) * (zSign a * zSign b) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  simp [hph, mul_pow]

lemma dimerVec_sum_normSq (u v : Fin 2 → ℂ)
    (hu : vecNormSq1 u = 1) (hv : vecNormSq1 v = 1) :
    ∑ p : Fin 2 × Fin 2, ‖dimerVec u v p.1 p.2‖ ^ 2 = 1 := by
  simp only [Fintype.sum_prod_type, dimerVec_norm_sq, ← Finset.mul_sum, ← vecNormSq1_eq_sum,
    hu, hv, mul_one]

lemma dimerEvenState_normSq {L : ℕ} (hEven : Even L) (u v : Fin 2 → ℂ)
    (hu : vecNormSq1 u = 1) (hv : vecNormSq1 v = 1) :
    isNormalized (dimerEvenState L u v) := by
  unfold isNormalized vecNormSq
  have hterm : ∀ s : Config L, ‖dimerEvenState L u v s‖ ^ 2 =
      ∏ m : Fin (L / 2), ‖dimerVec u v (configPairEquiv' hEven s m).1
        (configPairEquiv' hEven s m).2‖ ^ 2 := by
    intro s
    simp only [dimerEvenState, norm_prod]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun m _ => ?_
    have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
    simp only [hm, dite_true, configPairEquiv']
    rfl
  simp_rw [hterm]
  rw [Equiv.sum_comp (configPairEquiv' hEven)
    (fun p : Fin (L / 2) → Fin 2 × Fin 2 =>
      ∏ m : Fin (L / 2), ‖dimerVec u v (p m).1 (p m).2‖ ^ 2)]
  rw [(Fintype.prod_sum fun (_ : Fin (L / 2)) (q : Fin 2 × Fin 2) =>
      ‖dimerVec u v q.1 q.2‖ ^ 2).symm]
  simp [dimerVec_sum_normSq u v hu hv]

lemma scarStateEven_isNormalized {L : ℕ} (hEven : Even L) (b h : ℝ) :
    isNormalized (scarStateEven L b h) :=
  dimerEvenState_normSq hEven _ _ (qubitFromRatio_normSq _) (qubitFromRatio_normSq _)

lemma shiftOp_sq_dimerEvenState {L : ℕ} (hL : 4 ≤ L) (hEven : Even L) (u v : Fin 2 → ℂ) :
    (shiftOp L * shiftOp L).mulVec (dimerEvenState L u v) = dimerEvenState L u v := by
  funext s
  rw [← Matrix.mulVec_mulVec, shiftOp_mulVec, shiftOp_mulVec]
  simp only [dimerEvenState]
  have hK : 0 < L / 2 := by omega
  let e : Fin (L / 2) ≃ Fin (L / 2) :=
    { toFun := fun m => ⟨(m.val + 1) % (L / 2), Nat.mod_lt _ hK⟩
      invFun := fun m => ⟨(m.val + (L / 2) - 1) % (L / 2), Nat.mod_lt _ hK⟩
      left_inv := fun m => Fin.ext (by
        dsimp only
        have hm := m.isLt
        by_cases hlast : m.val + 1 = L / 2
        · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : m.val + 1 < L / 2)]
          have : m.val + 1 + L / 2 - 1 = m.val + L / 2 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm])
      right_inv := fun m => Fin.ext (by
        dsimp only
        have hm := m.isLt
        by_cases h0 : m.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L / 2 - 1 < L / 2)]
          have : L / 2 - 1 + 1 = L / 2 := by omega
          rw [this, Nat.mod_self]
        · have : m.val + L / 2 - 1 = (m.val - 1) + L / 2 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m.val - 1 < L / 2)]
          have : m.val - 1 + 1 = m.val := by omega
          rw [this, Nat.mod_eq_of_lt hm]) }
  refine Fintype.prod_equiv e _ _ fun m => ?_
  have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
  have he : 2 * (e m).val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
  simp only [hm, he, dite_true, shiftConfig]
  have h1 : nextSite L (nextSite L ⟨2 * m.val, by omega⟩) = ⟨2 * (e m).val, by omega⟩ := by
    apply Fin.ext
    show ((2 * m.val + 1) % L + 1) % L = 2 * ((m.val + 1) % (L / 2))
    obtain ⟨k, hk⟩ := hEven
    have hdiv : L / 2 = k := by omega
    have hm_lt : m.val < k := by omega
    by_cases hlast : m.val + 1 = k
    · have hmod : (m.val + 1) % (L / 2) = 0 := by
        calc (m.val + 1) % (L / 2) = (L / 2) % (L / 2) := by congr 1; omega
          _ = 0 := Nat.mod_self _
      simp only [hmod, mul_zero]
      rw [Nat.mod_eq_of_lt (by omega : 2 * m.val + 1 < L),
        show 2 * m.val + 1 + 1 = L by omega, Nat.mod_self]
    · have hmod : (m.val + 1) % (L / 2) = m.val + 1 :=
        Nat.mod_eq_of_lt (by omega : m.val + 1 < L / 2)
      simp only [hmod]
      rw [Nat.mod_eq_of_lt (by omega : 2 * m.val + 1 < L),
        Nat.mod_eq_of_lt (by omega : 2 * m.val + 1 + 1 < L)]
      omega
  have h2 : nextSite L (nextSite L ⟨2 * m.val + 1, hm⟩) = ⟨2 * (e m).val + 1, he⟩ := by
    apply Fin.ext
    show ((2 * m.val + 1 + 1) % L + 1) % L = 2 * ((m.val + 1) % (L / 2)) + 1
    obtain ⟨k, hk⟩ := hEven
    have hdiv : L / 2 = k := by omega
    have hm_lt : m.val < k := by omega
    by_cases hlast : m.val + 1 = k
    · have hmod : (m.val + 1) % (L / 2) = 0 := by
        calc (m.val + 1) % (L / 2) = (L / 2) % (L / 2) := by congr 1; omega
          _ = 0 := Nat.mod_self _
      simp only [hmod, mul_zero, zero_add]
      rw [show 2 * m.val + 1 + 1 = L by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < L)]
    · have hmod : (m.val + 1) % (L / 2) = m.val + 1 :=
        Nat.mod_eq_of_lt (by omega : m.val + 1 < L / 2)
      simp only [hmod]
      rw [Nat.mod_eq_of_lt (by omega : 2 * m.val + 1 + 1 < L),
        Nat.mod_eq_of_lt (by omega : 2 * m.val + 1 + 1 + 1 < L)]
      omega
  rw [h1, h2]

lemma expectVal_Z0_dimerEvenState {L : ℕ} (hL : 4 ≤ L) (hEven : Even L)
    (u v : Fin 2 → ℂ) (hu : vecNormSq1 u = 1) (hv : vecNormSq1 v = 1) :
    expectVal (dimerEvenState L u v) (embedOneSite L pauliZ ⟨0, by omega⟩) =
      expectVal1 u pauliZ := by
  have hK : 0 < L / 2 := by omega
  let m0 : Fin (L / 2) := ⟨0, hK⟩
  have hdiag : ∀ s : Config L,
      (embedOneSite L pauliZ ⟨0, by omega⟩).mulVec (dimerEvenState L u v) s =
        (zSign (s ⟨0, by omega⟩) : ℂ) * dimerEvenState L u v s := by
    intro s
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s]
    · simp only [embedOneSite, implies_true, ↓reduceIte]
      have : pauliZ (s ⟨0, by omega⟩) (s ⟨0, by omega⟩) = (zSign (s ⟨0, by omega⟩) : ℂ) := by
        generalize s ⟨0, by omega⟩ = a; fin_cases a <;> simp [pauliZ, zSign]
      rw [this]
    · intro r _ hr
      simp only [embedOneSite]
      split_ifs with hrest
      · have hne : s ⟨0, by omega⟩ ≠ r ⟨0, by omega⟩ := by
          intro heq; apply hr; funext j
          by_cases hj : j = ⟨0, by omega⟩
          · subst hj; exact heq.symm
          · exact (hrest j hj).symm
        have : pauliZ (s ⟨0, by omega⟩) (r ⟨0, by omega⟩) = 0 := by
          generalize s ⟨0, by omega⟩ = a at hne ⊢; generalize r ⟨0, by omega⟩ = b at hne ⊢
          fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
        rw [this, zero_mul]
      · rw [zero_mul]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hsum_eq : expectVal (dimerEvenState L u v) (embedOneSite L pauliZ ⟨0, by omega⟩) =
      ∑ s : Config L, conj (dimerEvenState L u v s) *
        ((zSign (s ⟨0, by omega⟩) : ℂ) * dimerEvenState L u v s) := by
    unfold expectVal
    exact Finset.sum_congr rfl fun s _ => by rw [hdiag]
  rw [hsum_eq]
  have hterm : ∀ s : Config L,
      conj (dimerEvenState L u v s) * ((zSign (s ⟨0, by omega⟩) : ℂ) * dimerEvenState L u v s) =
        (zSign ((configPairEquiv' hEven s m0).1) : ℂ) *
          ∏ m : Fin (L / 2), ((‖dimerVec u v (configPairEquiv' hEven s m).1
            (configPairEquiv' hEven s m).2‖ ^ 2 : ℝ) : ℂ) := by
    intro s
    have hmul : conj (dimerEvenState L u v s) * ((zSign (s ⟨0, by omega⟩) : ℂ) * dimerEvenState L u v s) =
        (zSign (s ⟨0, by omega⟩) : ℂ) * ((‖dimerEvenState L u v s‖ ^ 2 : ℝ) : ℂ) := by
      have : conj (dimerEvenState L u v s) * dimerEvenState L u v s =
          ((‖dimerEvenState L u v s‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      linear_combination (zSign (s ⟨0, by omega⟩) : ℂ) * this
    rw [hmul]
    congr 1
    simp only [dimerEvenState, norm_prod, ← Finset.prod_pow, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
    simp only [hm, dite_true, configPairEquiv']
    rfl
  simp_rw [hterm]
  rw [Equiv.sum_comp (configPairEquiv' hEven) (fun p : Fin (L / 2) → Fin 2 × Fin 2 =>
    (zSign (p m0).1 : ℂ) *
      ∏ m : Fin (L / 2), ((‖dimerVec u v (p m).1 (p m).2‖ ^ 2 : ℝ) : ℂ))]
  have hfac : ∀ p : Fin (L / 2) → Fin 2 × Fin 2,
      (zSign (p m0).1 : ℂ) *
        ∏ m : Fin (L / 2), ((‖dimerVec u v (p m).1 (p m).2‖ ^ 2 : ℝ) : ℂ) =
      ∏ m : Fin (L / 2),
        (if m = m0 then (zSign (p m).1 : ℂ) else 1) *
          ((‖dimerVec u v (p m).1 (p m).2‖ ^ 2 : ℝ) : ℂ) := by
    intro p
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single m0 (fun m _ hm => by simp [hm]) (fun h => absurd (Finset.mem_univ m0) h)]
    simp
  rw [Finset.sum_congr rfl fun p _ => hfac p]
  rw [(Fintype.prod_sum fun (m : Fin (L / 2)) (q : Fin 2 × Fin 2) =>
      (if m = m0 then (zSign q.1 : ℂ) else 1) * ((‖dimerVec u v q.1 q.2‖ ^ 2 : ℝ) : ℂ)).symm]
  rw [Finset.prod_eq_single m0]
  · simp only [↓reduceIte, Fintype.sum_prod_type, dimerVec_norm_sq, Complex.ofReal_mul]
    simp only [expectVal1, pauliZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zSign,
      zero_mul, add_zero, zero_add, mul_neg, neg_mul, one_mul]
    have hu0 : conj (u 0) * u 0 = ((‖u 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hu1 : conj (u 1) * u 1 = ((‖u 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hv' : ((‖v 0‖ ^ 2 : ℝ) : ℂ) + ((‖v 1‖ ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by simpa [vecNormSq1] using hv)
    rw [hu0, hu1]
    push_cast at hv' ⊢
    linear_combination (((‖u 0‖ : ℂ) ^ 2) - ((‖u 1‖ : ℂ) ^ 2)) * hv'
  · intro m _ hm
    simp only [hm, ↓reduceIte, one_mul]
    exact_mod_cast dimerVec_sum_normSq u v hu hv
  · intro h; exact absurd (Finset.mem_univ m0) h

lemma expectVal_Z0Z1_dimerEvenState {L : ℕ} (hL : 4 ≤ L) (hEven : Even L)
    (u v : Fin 2 → ℂ) (hu : vecNormSq1 u = 1) (hv : vecNormSq1 v = 1) :
    expectVal (dimerEvenState L u v)
        (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩) =
      expectVal1 u pauliZ * expectVal1 v pauliZ := by
  have hK : 0 < L / 2 := by omega
  let m0 : Fin (L / 2) := ⟨0, hK⟩
  have hdiag : ∀ s : Config L,
      (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩).mulVec
        (dimerEvenState L u v) s =
        ((zSign (s ⟨0, by omega⟩) * zSign (s ⟨1, by omega⟩) : ℝ) : ℂ) * dimerEvenState L u v s := by
    intro s
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s]
    · simp only [embedTwoSite, twoSiteKron, implies_true, ↓reduceIte]
      have hz : ∀ a : Fin 2, pauliZ a a = (zSign a : ℂ) := fun a => by
        fin_cases a <;> simp [pauliZ, zSign]
      rw [hz, hz]; push_cast; ring
    · intro r _ hr
      simp only [embedTwoSite, twoSiteKron]
      split_ifs with hrest
      · have hne : s ⟨0, by omega⟩ ≠ r ⟨0, by omega⟩ ∨ s ⟨1, by omega⟩ ≠ r ⟨1, by omega⟩ := by
          by_contra hall; push Not at hall; apply hr; funext j
          by_cases h0 : j = ⟨0, by omega⟩
          · subst h0; exact hall.1.symm
          · by_cases h1 : j = ⟨1, by omega⟩
            · subst h1; exact hall.2.symm
            · exact (hrest j h0 h1).symm
        rcases hne with h0 | h1
        · have : pauliZ (s ⟨0, by omega⟩) (r ⟨0, by omega⟩) = 0 := by
            generalize s ⟨0, by omega⟩ = a at h0 ⊢; generalize r ⟨0, by omega⟩ = b at h0 ⊢
            fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
          rw [this, zero_mul, zero_mul]
        · have : pauliZ (s ⟨1, by omega⟩) (r ⟨1, by omega⟩) = 0 := by
            generalize s ⟨1, by omega⟩ = a at h1 ⊢; generalize r ⟨1, by omega⟩ = b at h1 ⊢
            fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
          rw [this, mul_zero, zero_mul]
      · rw [zero_mul]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hsum_eq : expectVal (dimerEvenState L u v)
        (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩) =
      ∑ s : Config L, conj (dimerEvenState L u v s) *
        (((zSign (s ⟨0, by omega⟩) * zSign (s ⟨1, by omega⟩) : ℝ) : ℂ) *
          dimerEvenState L u v s) := by
    unfold expectVal
    exact Finset.sum_congr rfl fun s _ => by rw [hdiag]
  rw [hsum_eq]
  have hterm : ∀ s : Config L,
      conj (dimerEvenState L u v s) *
        (((zSign (s ⟨0, by omega⟩) * zSign (s ⟨1, by omega⟩) : ℝ) : ℂ) * dimerEvenState L u v s) =
      ((zSign (configPairEquiv' hEven s m0).1 * zSign (configPairEquiv' hEven s m0).2 : ℝ) : ℂ) *
        ∏ m : Fin (L / 2), ((‖dimerVec u v (configPairEquiv' hEven s m).1
          (configPairEquiv' hEven s m).2‖ ^ 2 : ℝ) : ℂ) := by
    intro s
    have hmul : conj (dimerEvenState L u v s) *
          (((zSign (s ⟨0, by omega⟩) * zSign (s ⟨1, by omega⟩) : ℝ) : ℂ) * dimerEvenState L u v s) =
        ((zSign (s ⟨0, by omega⟩) * zSign (s ⟨1, by omega⟩) : ℝ) : ℂ) *
          ((‖dimerEvenState L u v s‖ ^ 2 : ℝ) : ℂ) := by
      have : conj (dimerEvenState L u v s) * dimerEvenState L u v s =
          ((‖dimerEvenState L u v s‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      linear_combination ((zSign (s ⟨0, by omega⟩) * zSign (s ⟨1, by omega⟩) : ℝ) : ℂ) * this
    rw [hmul]
    congr 1
    simp only [dimerEvenState, norm_prod, ← Finset.prod_pow, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
    simp only [hm, dite_true, configPairEquiv']
    rfl
  simp_rw [hterm]
  rw [Equiv.sum_comp (configPairEquiv' hEven) (fun p : Fin (L / 2) → Fin 2 × Fin 2 =>
    ((zSign (p m0).1 * zSign (p m0).2 : ℝ) : ℂ) *
      ∏ m : Fin (L / 2), ((‖dimerVec u v (p m).1 (p m).2‖ ^ 2 : ℝ) : ℂ))]
  have hfac : ∀ p : Fin (L / 2) → Fin 2 × Fin 2,
      ((zSign (p m0).1 * zSign (p m0).2 : ℝ) : ℂ) *
        ∏ m : Fin (L / 2), ((‖dimerVec u v (p m).1 (p m).2‖ ^ 2 : ℝ) : ℂ) =
      ∏ m : Fin (L / 2),
        (if m = m0 then ((zSign (p m).1 * zSign (p m).2 : ℝ) : ℂ) else 1) *
          ((‖dimerVec u v (p m).1 (p m).2‖ ^ 2 : ℝ) : ℂ) := by
    intro p
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single m0 (fun m _ hm => by simp [hm]) (fun h => absurd (Finset.mem_univ m0) h)]
    simp
  rw [Finset.sum_congr rfl fun p _ => hfac p]
  rw [(Fintype.prod_sum fun (m : Fin (L / 2)) (q : Fin 2 × Fin 2) =>
      (if m = m0 then ((zSign q.1 * zSign q.2 : ℝ) : ℂ) else 1) *
        ((‖dimerVec u v q.1 q.2‖ ^ 2 : ℝ) : ℂ)).symm]
  rw [Finset.prod_eq_single m0]
  · simp only [↓reduceIte, Fintype.sum_prod_type, dimerVec_norm_sq, Complex.ofReal_mul]
    simp only [expectVal1, pauliZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zSign,
      zero_mul, add_zero, zero_add, mul_neg, neg_mul, one_mul,
      Fin.isValue, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]
    have hu0 : conj (u 0) * u 0 = ((‖u 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hu1 : conj (u 1) * u 1 = ((‖u 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hv0 : conj (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hv1 : conj (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hu0, hu1, hv0, hv1]
    push_cast; ring
  · intro m _ hm
    simp only [hm, ↓reduceIte, one_mul]
    exact_mod_cast dimerVec_sum_normSq u v hu hv
  · intro h; exact absurd (Finset.mem_univ m0) h

lemma expectVal_Z0_scarStateEven {L : ℕ} (hL : 4 ≤ L) (hEven : Even L)
    (b h : ℝ) (_hT : 0 < T_param b) (hd : 4 * T_param b > (beta_h b h) ^ 2) :
    expectVal (scarStateEven L b h) (embedOneSite L pauliZ ⟨0, by omega⟩) =
      ((Real.sqrt (4 * T_param b - (beta_h b h) ^ 2) / (1 + T_param b) : ℝ) : ℂ) := by
  rw [scarStateEven, expectVal_Z0_dimerEvenState hL hEven _ _
    (qubitFromRatio_normSq _) (qubitFromRatio_normSq _),
    expectVal1_pauliZ_qubitFromRatio, dimerRatioX_norm_sq b h hd]
  congr 1
  have hre : (dimerRatioX b h).re = Real.sqrt (4 * T_param b - (beta_h b h) ^ 2) / 2 := by
    unfold dimerRatioX
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  rw [hre]; ring

lemma expectVal_Z0Z1_scarStateEven {L : ℕ} (hL : 4 ≤ L) (hEven : Even L)
    (b h : ℝ) (hT : 0 < T_param b) (hd : 4 * T_param b > (beta_h b h) ^ 2) :
    expectVal (scarStateEven L b h)
        (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩) =
      ((-(4 * T_param b - (beta_h b h) ^ 2) / (1 + T_param b) ^ 2 : ℝ) : ℂ) := by
  rw [scarStateEven, expectVal_Z0Z1_dimerEvenState hL hEven _ _
    (qubitFromRatio_normSq _) (qubitFromRatio_normSq _),
    expectVal1_pauliZ_qubitFromRatio, expectVal1_pauliZ_qubitFromRatio,
    dimerRatioX_norm_sq b h hd, dimerRatioY_norm_sq b h hT hd]
  have hrex : (dimerRatioX b h).re = Real.sqrt (4 * T_param b - (beta_h b h) ^ 2) / 2 := by
    unfold dimerRatioX
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  have hrey : (dimerRatioY b h).re = -(dimerRatioX b h).re := by
    rw [dimerRatioY_eq_neg_conj b h hT hd]
    simp [Complex.neg_re, Complex.conj_re]
  rw [hrey, hrex, ← Complex.ofReal_mul]
  congr 1
  have hsq : Real.sqrt (4 * T_param b - (beta_h b h) ^ 2) ^ 2 =
      4 * T_param b - (beta_h b h) ^ 2 := Real.sq_sqrt (by linarith)
  have hden : (1 + T_param b) ≠ 0 := by linarith
  field_simp [hden]
  nlinarith [hsq]

lemma params_at_witness {b h : ℝ} (hb : Real.tan b = 3 / 5) (hh : Real.tan h = 3 / 4) :
    T_param b = 1 / 4 ∧ beta_h b h = 9 / 16 := by
  have hcosb : Real.cos b ≠ 0 := by
    intro h0; rw [Real.tan_eq_sin_div_cos, h0, div_zero] at hb; norm_num at hb
  have hT : T_param b = 1 / 4 := by
    unfold T_param
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsinb : Real.sin b = (3 / 5) * Real.cos b := by
      rw [Real.tan_eq_sin_div_cos] at hb
      exact (div_eq_iff hcosb).mp hb
    rw [hsinb]
    have hsq : Real.sqrt 2 / 2 ≠ 0 := by positivity
    field_simp [hsq, hcosb]
    norm_num
  refine ⟨hT, ?_⟩
  unfold beta_h
  rw [hh, hT]; norm_num


end DimerScars
end StrongETHCircuits.Perturbation
