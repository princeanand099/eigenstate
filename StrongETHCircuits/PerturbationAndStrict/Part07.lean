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
import StrongETHCircuits.PerturbationAndStrict.Part06

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.Perturbation
section StrictCounterexample
lemma part2_strict_counterexample (b h : ℝ)
    (hb : Real.tan b = 3 / 5) (hh : Real.tan h = 3 / 4)
    (L : ℕ) (hL : 4 ≤ L) (hEven : Even L) :
    let U := circuitU2 L b h (1 / 3) * circuitU1 L b h (1 / 3)
    let ψ := scarStateEven L b h
    U * (shiftOp L * shiftOp L) = (shiftOp L * shiftOp L) * U ∧
    ∃ lam : ℂ,
      Polynomial.rootMultiplicity lam U.charpoly = 1 ∧
      isNormalized ψ ∧
      U.mulVec ψ = lam • ψ ∧
      ‖expectVal ψ (embedOneSite L pauliZ ⟨0, by omega⟩)‖ = Real.sqrt 7 / 4 ∧
      (expectVal ψ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re = -(7 / 16 : ℝ) ∧
      (∀ e : Fin (2 ^ L) → Config L → ℂ, isEigenbasis U e →
        ∃ k : Fin (2 ^ L),
          ‖expectVal (e k) (embedOneSite L pauliZ ⟨0, by omega⟩)‖ = Real.sqrt 7 / 4 ∧
          (expectVal (e k) (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re = -(7 / 16 : ℝ)) := by
  intro U ψ
  have hcomm : U * (shiftOp L * shiftOp L) = (shiftOp L * shiftOp L) * U :=
    shiftOp_sq_comm_circuitU1_U2 hEven b h (1 / 3)
  refine ⟨hcomm, ?_⟩
  -- Reduce to principal branch (b₀, h₀)
  let b₀ := Real.arctan (3 / 5)
  let h₀ := Real.arctan (3 / 4)
  obtain ⟨hb₀_abs, hh₀_cos_pos, hb₀_tan, hh₀_tan, hU1_eq, hU2_eq, hψ_eq⟩ :=
    witness_principal_branch hb hh hEven (1 / 3)
  have hU_eq : U = circuitU2 L b₀ h₀ (1 / 3) * circuitU1 L b₀ h₀ (1 / 3) := by
    change circuitU2 L b h (1 / 3) * circuitU1 L b h (1 / 3) = _
    rw [hU1_eq, hU2_eq]
  rw [hU_eq]
  dsimp only [ψ]
  rw [hψ_eq]
  clear hU_eq hψ_eq hU1_eq hU2_eq hcomm U ψ hb hh b h
  obtain ⟨hT, hbeta⟩ := params_at_witness hb₀_tan hh₀_tan
  have hTpos : 0 < T_param b₀ := by rw [hT]; norm_num
  have hd : 4 * T_param b₀ > (beta_h b₀ h₀) ^ 2 := by rw [hT, hbeta]; norm_num
  have hdisc : 4 * T_param b₀ - (beta_h b₀ h₀) ^ 2 = 175 / 256 := by rw [hT, hbeta]; norm_num
  have hsqrt_disc : Real.sqrt (4 * T_param b₀ - (beta_h b₀ h₀) ^ 2) = 5 * Real.sqrt 7 / 16 := by
    rw [hdisc]
    have h1 : (175 / 256 : ℝ) = (5 / 16 : ℝ) ^ 2 * 7 := by norm_num
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  let x := dimerRatioX b₀ h₀
  let y := dimerRatioY b₀ h₀
  let u := qubitFromRatio x
  let v := qubitFromRatio y
  let F := fieldGate h₀
  let K := kickGate b₀
  let Fu := F.mulVec u
  let Fv := F.mulVec v
  let ψ := scarStateEven L b₀ h₀
  let ψ' := dimerEvenState L v u
  let U1 := circuitU1 L b₀ h₀ (1 / 3)
  let U2 := circuitU2 L b₀ h₀ (1 / 3)
  let U := U2 * U1
  let μ₀ : ℂ := Complex.I ^ L
  let φ : ℝ := 1 / 3
  let z₀ : ℂ := Complex.exp (2 * Complex.I / 3)
  let lam : ℂ := μ₀ * Complex.exp (-2 * Complex.I * (L : ℂ) * (1 / 3 : ℂ))
  have hmob := mobius_witness hb₀_tan hh₀_tan
  have hR2_eq_R1 : rotLayer2 L b₀ h₀ φ = rotLayer1 L b₀ h₀ φ := by
    unfold rotLayer2 rotLayer1
    rw [hmob.1, hmob.2]
  have hu_norm : vecNormSq1 u = 1 := qubitFromRatio_normSq x
  have hv_norm : vecNormSq1 v = 1 := qubitFromRatio_normSq y
  have hFu_norm : vecNormSq1 Fu = 1 := fieldGate_mulVec_normSq h₀ u hu_norm
  have hFv_norm : vecNormSq1 Fv = 1 := fieldGate_mulVec_normSq h₀ v hv_norm
  let w₁ : Config L → ℂ := altProdState L Fu Fv
  have hDeF_ψ : (isingDEvenLayer L * tensorPow L F).mulVec ψ = w₁ := by
    rw [← fieldGate_comm_isingDEvenLayer, ← Matrix.mulVec_mulVec]
    change (tensorPow L F).mulVec ((isingDEvenLayer L).mulVec (dimerEvenState L u v)) = w₁
    rw [isingDEvenLayer_mulVec_dimerEvenState hEven u v, tensorPow_mulVec_altProdState]
  have hDeF_ψ' : (isingDEvenLayer L * tensorPow L F).mulVec ψ' = altProdState L Fv Fu := by
    rw [← fieldGate_comm_isingDEvenLayer, ← Matrix.mulVec_mulVec]
    rw [isingDEvenLayer_mulVec_dimerEvenState hEven v u, tensorPow_mulVec_altProdState]
  have hDoF_Sψ' : (isingDOddLayer L * tensorPow L F).mulVec ((shiftOp L).mulVec ψ') = w₁ := by
    rw [← fieldGate_comm_isingDOddLayer, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec ψ' (isingDOddLayer L) (shiftOp L), ← shiftOp_mul_isingDEvenLayer hEven,
      ← Matrix.mulVec_mulVec, isingDEvenLayer_mulVec_dimerEvenState hEven v u,
      show (shiftOp L).mulVec (altProdState L v u) = altProdState L u v by
        funext s; rw [shiftOp_mulVec]; unfold altProdState
        let e : Fin L ≃ Fin L := Equiv.ofBijective (nextSite L)
          ⟨nextSite_injective L, Finite.injective_iff_surjective.mp (nextSite_injective L)⟩
        refine Fintype.prod_equiv e _ _ fun j => ?_
        obtain ⟨k, hk⟩ := hEven
        have hjlt : j.val < L := j.isLt
        have hp : (nextSite L j).val % 2 = 0 ↔ j.val % 2 = 1 := by
          simp only [nextSite]
          by_cases hlast : j.val + 1 = L
          · rw [hlast, Nat.mod_self]; omega
          · have hlt : j.val + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt]; omega
        have he_eq : e j = nextSite L j := rfl
        have hsc : shiftConfig L s j = s (nextSite L j) := rfl
        rw [he_eq, hsc]
        by_cases hj : j.val % 2 = 0
        · have hne0 : (nextSite L j).val % 2 ≠ 0 := by intro h0; have := hp.mp h0; omega
          simp [hj, hne0]
        · have hj1 : j.val % 2 = 1 := by omega
          simp [hj1, hp.mpr hj1],
      tensorPow_mulVec_altProdState]
  have hKDo_w₁ : (tensorPow L K * isingDOddLayer L).mulVec w₁ =
      (Complex.I ^ (L / 2)) • (shiftOp L).mulVec ψ' := by
    have hx_norm : ‖x‖ ^ 2 = T_param b₀ := dimerRatioX_norm_sq b₀ h₀ hd
    have hx_quad : x ^ 2 - Complex.I * (beta_h b₀ h₀ : ℂ) * x - (T_param b₀ : ℂ) = 0 :=
      dimerRatioX_quad b₀ h₀ hd
    have hstep := dimerEvenState_step hL hEven b₀ h₀ u v v u Complex.I (by
      intro a c
      have := twoSite_Ubh_action b₀ h₀ hb₀_abs (ne_of_gt hh₀_cos_pos) x hx_norm hx_quad a c
      simpa only [← show y = -(T_param b₀ : ℂ) / x from rfl] using this)
    rw [← hDeF_ψ, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc (tensorPow L K),
      isingDOddLayer_mul_isingDEvenLayer]
    exact hstep
  have hKDe_w₁ : (tensorPow L K * isingDEvenLayer L).mulVec w₁ =
      (Complex.I ^ (L / 2)) • ψ := by
    have hy_norm : ‖y‖ ^ 2 = T_param b₀ := dimerRatioY_norm_sq b₀ h₀ hTpos hd
    have hy_quad : y ^ 2 - Complex.I * (beta_h b₀ h₀ : ℂ) * y - (T_param b₀ : ℂ) = 0 :=
      dimerRatioY_quad b₀ h₀ hTpos hd
    have hx_ne : x ≠ 0 := dimerRatioX_ne_zero b₀ h₀ hd
    have hx_def : x = -(T_param b₀ : ℂ) / y := by
      have hy_def : y = -(T_param b₀ : ℂ) / x := rfl
      have hy_ne : y ≠ 0 := by rw [hy_def]; exact div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ne_of_gt hTpos)) hx_ne
      exact (eq_div_iff hy_ne).mpr (by rw [hy_def]; field_simp [hx_ne])
    have hstep := dimerEvenState_step hL hEven b₀ h₀ v u u v Complex.I (by
      intro a c
      have := twoSite_Ubh_action b₀ h₀ hb₀_abs (ne_of_gt hh₀_cos_pos) y hy_norm hy_quad a c
      simpa only [← hx_def] using this)
    rw [← hDoF_Sψ', Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_assoc (tensorPow L K),
      isingDEvenLayer_mul_isingDOddLayer]
    change (circuitUbh L b₀ h₀).mulVec ((shiftOp L).mulVec ψ') = _
    rw [Matrix.mulVec_mulVec, ← shiftOp_comm_circuitUbh L b₀ h₀, ← Matrix.mulVec_mulVec,
      hstep, Matrix.mulVec_smul, Matrix.mulVec_mulVec, shiftOp_sq_dimerEvenState hL hEven]
    rfl
  have hR1_w₁ : (rotLayer1 L b₀ h₀ φ).mulVec w₁ = Complex.exp (-Complex.I * (L : ℂ) * (φ : ℂ)) • w₁ := by
    have := siteLayer_mulVec_altProdState L
      (fun j => if j.val % 2 = 0 then rotGate φ (blochVec Fu) else rotGate φ (blochVec Fv))
      Fu Fv (Complex.exp (-Complex.I * φ) • Fu) (Complex.exp (-Complex.I * φ) • Fv)
      (fun j hj => by simp [hj, rotGate_mulVec_self hFu_norm φ])
      (fun j hj => by simp [show j.val % 2 ≠ 0 by omega, rotGate_mulVec_self hFv_norm φ])
    change (siteLayer L _).mulVec w₁ = _
    rw [this]
    funext s
    simp only [altProdState, Pi.smul_apply, smul_eq_mul]
    have : (∏ j : Fin L, if j.val % 2 = 0 then Complex.exp (-Complex.I * φ) * Fu (s j)
            else Complex.exp (-Complex.I * φ) * Fv (s j)) =
        (∏ j : Fin L, Complex.exp (-Complex.I * φ)) *
        (∏ j : Fin L, if j.val % 2 = 0 then Fu (s j) else Fv (s j)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => by split_ifs <;> rfl
    rw [this, Finset.prod_const, Finset.card_fin, ← Complex.exp_nat_mul]
    congr 2; ring
  have hU1_ψ : U1.mulVec ψ =
      (Complex.I ^ (L / 2) * Complex.exp (-Complex.I * (L : ℂ) * (φ : ℂ))) • (shiftOp L).mulVec ψ' := by
    change (tensorPow L K * isingDOddLayer L * rotLayer1 L b₀ h₀ φ *
      isingDEvenLayer L * tensorPow L F).mulVec ψ = _
    rw [Matrix.mul_assoc (tensorPow L K * isingDOddLayer L * rotLayer1 L b₀ h₀ φ),
      ← Matrix.mulVec_mulVec, hDeF_ψ,
      ← Matrix.mulVec_mulVec, hR1_w₁, Matrix.mulVec_smul, hKDo_w₁, smul_smul, mul_comm]
  have hU2_Sψ' : U2.mulVec ((shiftOp L).mulVec ψ') =
      (Complex.I ^ (L / 2) * Complex.exp (-Complex.I * (L : ℂ) * (φ : ℂ))) • ψ := by
    change (tensorPow L K * isingDEvenLayer L * rotLayer2 L b₀ h₀ φ *
      isingDOddLayer L * tensorPow L F).mulVec ((shiftOp L).mulVec ψ') = _
    rw [hR2_eq_R1, Matrix.mul_assoc (tensorPow L K * isingDEvenLayer L * rotLayer1 L b₀ h₀ φ),
      ← Matrix.mulVec_mulVec, hDoF_Sψ',
      ← Matrix.mulVec_mulVec, hR1_w₁, Matrix.mulVec_smul, hKDe_w₁, smul_smul, mul_comm]
  have hU_ψ : U.mulVec ψ = lam • ψ := by
    change (U2 * U1).mulVec ψ = _
    rw [← Matrix.mulVec_mulVec, hU1_ψ, Matrix.mulVec_smul, hU2_Sψ', smul_smul]
    congr 1
    have hpow : Complex.I ^ (L / 2) * Complex.I ^ (L / 2) = μ₀ := by
      change _ = Complex.I ^ L
      rw [← pow_add, show L / 2 + L / 2 = L by obtain ⟨k, hk⟩ := hEven; omega]
    have hexp : Complex.exp (-Complex.I * (L : ℂ) * (φ : ℂ)) *
        Complex.exp (-Complex.I * (L : ℂ) * (φ : ℂ)) =
        Complex.exp (-2 * Complex.I * (L : ℂ) * (1 / 3 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp [φ]; ring
    calc (Complex.I ^ (L / 2) * Complex.exp (-Complex.I * (L : ℂ) * (φ : ℂ))) *
          (Complex.I ^ (L / 2) * Complex.exp (-Complex.I * (L : ℂ) * (φ : ℂ)))
        = (Complex.I ^ (L / 2) * Complex.I ^ (L / 2)) *
          (Complex.exp (-Complex.I * (L : ℂ) * (φ : ℂ)) *
           Complex.exp (-Complex.I * (L : ℂ) * (φ : ℂ))) := by ring
      _ = lam := by rw [hpow, hexp]
  have hψ_norm : isNormalized ψ := scarStateEven_isNormalized hEven b₀ h₀
  have hZ0 : ‖expectVal ψ (embedOneSite L pauliZ ⟨0, by omega⟩)‖ = Real.sqrt 7 / 4 := by
    rw [expectVal_Z0_scarStateEven hL hEven b₀ h₀ hTpos hd, hsqrt_disc, hT]
    have hval : (5 * Real.sqrt 7 / 16 : ℝ) / (1 + 1 / 4) = Real.sqrt 7 / 4 := by ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hZ0Z1 : (expectVal ψ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re =
      -(7 / 16 : ℝ) := by
    rw [expectVal_Z0Z1_scarStateEven hL hEven b₀ h₀ hTpos hd, Complex.ofReal_re, hdisc, hT]
    norm_num
  -- Now prove `Polynomial.rootMultiplicity lam U.charpoly = 1` via the matrix polynomial `M(z)`.
  let rotGateP (w : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
    fun a c => Polynomial.C (proj1 w a c) + Polynomial.X * Polynomial.C ((1 - proj1 w) a c)
  let siteLayerP (f : Fin L → Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) :
      Matrix (Config L) (Config L) (Polynomial ℂ) :=
    fun s t => ∏ j : Fin L, f j (s j) (t j)
  let rotLayerP : Matrix (Config L) (Config L) (Polynomial ℂ) :=
    siteLayerP fun j => if j.val % 2 = 0 then rotGateP Fu else rotGateP Fv
  let liftM (A : QubitOp L) : Matrix (Config L) (Config L) (Polynomial ℂ) :=
    A.map Polynomial.C
  let M : Matrix (Config L) (Config L) (Polynomial ℂ) :=
    (liftM (tensorPow L K) * liftM (isingDEvenLayer L) * rotLayerP *
      liftM (isingDOddLayer L) * liftM (tensorPow L F)) *
    (liftM (tensorPow L K) * liftM (isingDOddLayer L) * rotLayerP *
      liftM (isingDEvenLayer L) * liftM (tensorPow L F))
  have hmap_lift : ∀ (c : ℂ) (A : QubitOp L),
      (liftM A).map (Polynomial.evalRingHom c) = A := by
    intro c A; ext s t; simp [liftM, Matrix.map_apply]
  have hmap_siteLayerP : ∀ (c : ℂ) (f : Fin L → Matrix (Fin 2) (Fin 2) (Polynomial ℂ)),
      (siteLayerP f).map (Polynomial.evalRingHom c) =
        siteLayer L (fun j => (f j).map (Polynomial.evalRingHom c)) := by
    intro c f; ext s t
    simp only [siteLayerP, siteLayer, Matrix.map_apply]
    exact map_prod (Polynomial.evalRingHom c) _ _
  have hmap_rotGateP : ∀ (c : ℂ) (w : Fin 2 → ℂ),
      (rotGateP w).map (Polynomial.evalRingHom c) = proj1 w + c • (1 - proj1 w) := by
    intro c w; ext a c'
    change (Polynomial.eval c) (rotGateP w a c') = _
    simp [rotGateP]
  -- Evaluate M at z₀ = exp(2i/3)
  have hM_z₀ : M.map (Polynomial.evalRingHom z₀) =
      Complex.exp (2 * Complex.I * (L : ℂ) * (1 / 3 : ℂ)) • U := by
    have hrot_z₀ : rotLayerP.map (Polynomial.evalRingHom z₀) =
        Complex.exp (Complex.I * (L : ℂ) * (φ : ℂ)) • rotLayer1 L b₀ h₀ φ := by
      rw [hmap_siteLayerP]
      have hsite : ∀ j : Fin L,
          ((if j.val % 2 = 0 then rotGateP Fu else rotGateP Fv).map (Polynomial.evalRingHom z₀)) =
          Complex.exp (Complex.I * φ) •
            (if j.val % 2 = 0 then rotGate φ (blochVec Fu) else rotGate φ (blochVec Fv)) := by
        intro j
        by_cases hp : j.val % 2 = 0
        · simp only [hp, ite_true, hmap_rotGateP]
          rw [show z₀ = Complex.exp (2 * Complex.I * φ) by simp [z₀, φ]; ring_nf]
          exact (exp_smul_rotGate_eq_proj hFu_norm φ).symm
        · simp only [hp, ite_false, hmap_rotGateP]
          rw [show z₀ = Complex.exp (2 * Complex.I * φ) by simp [z₀, φ]; ring_nf]
          exact (exp_smul_rotGate_eq_proj hFv_norm φ).symm
      ext s t
      simp only [siteLayer, hsite, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin, ← Complex.exp_nat_mul]
      congr 2; ring
    have hM_eval : M.map (Polynomial.evalRingHom z₀) =
        (tensorPow L K * isingDEvenLayer L * (rotLayerP.map (Polynomial.evalRingHom z₀)) *
          isingDOddLayer L * tensorPow L F) *
        (tensorPow L K * isingDOddLayer L * (rotLayerP.map (Polynomial.evalRingHom z₀)) *
          isingDEvenLayer L * tensorPow L F) := by
      simp only [M, Matrix.map_mul, hmap_lift]
    rw [hM_eval, hrot_z₀]
    change _ = _ • (U2 * U1)
    rw [show U2 = tensorPow L K * isingDEvenLayer L * rotLayer1 L b₀ h₀ φ *
        isingDOddLayer L * tensorPow L F by unfold U2 circuitU2; rw [hR2_eq_R1]]
    simp only [U1, circuitU1, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.exp_add]
    congr 2; simp [φ]; ring
  -- Evaluate M at 0
  have hM_0 : M.map (Polynomial.evalRingHom 0) = μ₀ • Matrix.vecMulVec ψ (star ψ) := by
    have hrot_0 : rotLayerP.map (Polynomial.evalRingHom 0) =
        Matrix.vecMulVec w₁ (star w₁) := by
      rw [hmap_siteLayerP, ← proj1_altProdState_eq_vecMulVec]
      congr 1; funext j
      split_ifs <;> simpa using hmap_rotGateP 0 _
    have hM_eval : M.map (Polynomial.evalRingHom 0) =
        (tensorPow L K * isingDEvenLayer L * Matrix.vecMulVec w₁ (star w₁) *
          isingDOddLayer L * tensorPow L F) *
        (tensorPow L K * isingDOddLayer L * Matrix.vecMulVec w₁ (star w₁) *
          isingDEvenLayer L * tensorPow L F) := by
      simp only [M, Matrix.map_mul, hmap_lift, hrot_0]
    rw [hM_eval]
    have hleft_mul : ∀ (A : QubitOp L) (v w : Config L → ℂ),
        A * Matrix.vecMulVec v w = Matrix.vecMulVec (A.mulVec v) w := by
      intro A v w; ext s t
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hright_mul : ∀ (B : QubitOp L) (v w : Config L → ℂ),
        Matrix.vecMulVec v (star w) * B = Matrix.vecMulVec v (star (Bᴴ.mulVec w)) := by
      intro B v w; ext s t
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Pi.star_apply, RCLike.star_def, Matrix.conjTranspose_apply, map_sum, map_mul,
        Finset.mul_sum, Complex.conj_conj]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hvec_mul : ∀ (a b c d : Config L → ℂ),
        Matrix.vecMulVec a (star b) * Matrix.vecMulVec c d =
          innerProd b c • Matrix.vecMulVec a d := by
      intro a b c d; ext s t
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
        innerProd, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hadj_DeF : (isingDEvenLayer L * tensorPow L F)ᴴ.mulVec w₁ = ψ := by
      rw [← hDeF_ψ, Matrix.mulVec_mulVec, Matrix.conjTranspose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc (isingDEvenLayer L)ᴴ,
        isingDEvenLayer_unitary, Matrix.one_mul,
        show (tensorPow L F)ᴴ * tensorPow L F = 1 from
          tensorPow_unitary L (fieldGate_unitary h₀), Matrix.one_mulVec]
    have hadj_DoF : (isingDOddLayer L * tensorPow L F)ᴴ.mulVec w₁ = (shiftOp L).mulVec ψ' := by
      rw [← hDoF_Sψ', Matrix.mulVec_mulVec, Matrix.conjTranspose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc (isingDOddLayer L)ᴴ,
        isingDOddLayer_unitary, Matrix.one_mul,
        show (tensorPow L F)ᴴ * tensorPow L F = 1 from
          tensorPow_unitary L (fieldGate_unitary h₀), Matrix.one_mulVec]
    have hSψ'_norm : innerProd ((shiftOp L).mulVec ψ') ((shiftOp L).mulVec ψ') = 1 := by
      rw [innerProd_unitary' _ (shiftOp_unitary L), innerProd_self_eq_vecNormSq',
        dimerEvenState_normSq hEven v u hv_norm hu_norm]; norm_num
    have hfactor : ∀ (A B : QubitOp L),
        A * Matrix.vecMulVec w₁ (star w₁) * B =
          Matrix.vecMulVec (A.mulVec w₁) (star (Bᴴ.mulVec w₁)) := by
      intro A B
      rw [hleft_mul, hright_mul]
    rw [show tensorPow L K * isingDEvenLayer L * Matrix.vecMulVec w₁ (star w₁) *
          isingDOddLayer L * tensorPow L F =
          (tensorPow L K * isingDEvenLayer L) * Matrix.vecMulVec w₁ (star w₁) *
          (isingDOddLayer L * tensorPow L F) by simp only [Matrix.mul_assoc],
      show tensorPow L K * isingDOddLayer L * Matrix.vecMulVec w₁ (star w₁) *
          isingDEvenLayer L * tensorPow L F =
          (tensorPow L K * isingDOddLayer L) * Matrix.vecMulVec w₁ (star w₁) *
          (isingDEvenLayer L * tensorPow L F) by simp only [Matrix.mul_assoc],
      hfactor, hfactor, hKDe_w₁, hKDo_w₁, hadj_DoF, hadj_DeF]
    ext s t
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.smul_apply, Pi.star_apply]
    have hsum : ∑ r : Config L,
        (Complex.I ^ (L / 2) * ψ s * star ((shiftOp L).mulVec ψ' r)) *
        (Complex.I ^ (L / 2) * (shiftOp L).mulVec ψ' r * star (ψ t)) =
        (Complex.I ^ (L / 2) * Complex.I ^ (L / 2)) *
        innerProd ((shiftOp L).mulVec ψ') ((shiftOp L).mulVec ψ') *
        (ψ s * star (ψ t)) := by
      simp only [innerProd, RCLike.star_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsum, hSψ'_norm, mul_one, ← pow_add,
      show L / 2 + L / 2 = L by obtain ⟨k, hk⟩ := hEven; omega]
  -- Algebraicity of all entries of `M`
  have halg_cosb : IsAlgebraic ℚ (Real.cos b₀ : ℂ) := by
    have hpos : 0 < Real.cos b₀ := Real.cos_pos_of_mem_Ioo
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hsq : Real.cos b₀ ^ 2 = (25 / 34 : ℚ) := by
      have h1 : Real.cos b₀ ^ 2 * (1 + Real.tan b₀ ^ 2) = 1 := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [ne_of_gt hpos]
        linarith [Real.cos_sq_add_sin_sq b₀]
      rw [hb₀_tan] at h1; push_cast; linarith
    have heq : Real.cos b₀ = Real.sqrt ((25 / 34 : ℚ) : ℝ) := by
      rw [← hsq, Real.sqrt_sq (le_of_lt hpos)]
    rw [heq]; exact isAlgQ_sqrt_of_nonneg_rat (by norm_num)
  have halg_sinb : IsAlgebraic ℚ (Real.sin b₀ : ℂ) := by
    have hpos : 0 < Real.cos b₀ := Real.cos_pos_of_mem_Ioo
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have : (Real.sin b₀ : ℂ) = ((3 / 5 : ℚ) : ℂ) * (Real.cos b₀ : ℂ) := by
      have h1 : Real.sin b₀ = (3 / 5 : ℝ) * Real.cos b₀ := by
        rw [Real.tan_eq_sin_div_cos] at hb₀_tan
        exact (div_eq_iff (ne_of_gt hpos)).mp hb₀_tan
      push_cast [h1]; ring
    rw [this]; exact (isAlgQ_of_rat (3 / 5)).mul halg_cosb
  have halg_cosh : IsAlgebraic ℚ (Real.cos h₀ : ℂ) := by
    have hsq : Real.cos h₀ ^ 2 = (16 / 25 : ℚ) := by
      have h1 : Real.cos h₀ ^ 2 * (1 + Real.tan h₀ ^ 2) = 1 := by
        rw [Real.tan_eq_sin_div_cos, div_pow, mul_add, mul_one,
          mul_div_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hh₀_cos_pos))]
        exact Real.cos_sq_add_sin_sq h₀
      rw [hh₀_tan] at h1; push_cast; linarith
    have heq : Real.cos h₀ = 4 / 5 := by
      have : Real.cos h₀ ^ 2 = (4 / 5 : ℝ) ^ 2 := by push_cast at hsq; linarith
      nlinarith
    rw [heq]; simpa using isAlgQ_of_rat (4 / 5)
  have halg_sinh : IsAlgebraic ℚ (Real.sin h₀ : ℂ) := by
    have h1 : Real.sin h₀ = (3 / 4 : ℝ) * Real.cos h₀ := by
      rw [Real.tan_eq_sin_div_cos] at hh₀_tan
      exact (div_eq_iff (ne_of_gt hh₀_cos_pos)).mp hh₀_tan
    have : (Real.sin h₀ : ℂ) = ((3 / 4 : ℚ) : ℂ) * (Real.cos h₀ : ℂ) := by
      push_cast [h1]; ring
    rw [this]; exact (isAlgQ_of_rat (3 / 4)).mul halg_cosh
  have halg_K : ∀ a c : Fin 2, IsAlgebraic ℚ (K a c) := by
    intro a c; fin_cases a <;> fin_cases c <;>
      simp [K, kickGate, pauliI, pauliX, -Complex.ofReal_cos, -Complex.ofReal_sin,
        halg_cosb, (isAlgQ_I.mul halg_sinb).neg]
  have halg_F : ∀ a c : Fin 2, IsAlgebraic ℚ (F a c) := by
    intro a c; fin_cases a <;> fin_cases c
    · simpa [F, fieldGate, pauliI, pauliZ] using halg_cosh.sub (isAlgQ_I.mul halg_sinh)
    · simpa [F, fieldGate, pauliI, pauliZ] using isAlgebraic_zero (R := ℚ) (A := ℂ)
    · simpa [F, fieldGate, pauliI, pauliZ] using isAlgebraic_zero (R := ℚ) (A := ℂ)
    · simpa [F, fieldGate, pauliI, pauliZ] using halg_cosh.add (isAlgQ_I.mul halg_sinh)
  have halg_x : IsAlgebraic ℚ x := by
    change IsAlgebraic ℚ (dimerRatioX b₀ h₀)
    unfold dimerRatioX
    rw [hsqrt_disc, hbeta]
    have hsq7 : IsAlgebraic ℚ ((Real.sqrt 7 : ℝ) : ℂ) := by
      simpa using isAlgQ_sqrt_of_nonneg_rat (by norm_num : (0 : ℚ) ≤ 7)
    have h1 : IsAlgebraic ℚ (((5 * Real.sqrt 7 / 16 : ℝ) : ℂ)) := by
      have : ((5 * Real.sqrt 7 / 16 : ℝ) : ℂ) = ((5 / 16 : ℚ) : ℂ) * (Real.sqrt 7 : ℂ) := by
        push_cast; ring
      rw [this]; exact (isAlgQ_of_rat (5 / 16)).mul hsq7
    have h2 : IsAlgebraic ℚ (Complex.I * ((9 / 16 : ℝ) : ℂ)) :=
      isAlgQ_I.mul (by simpa using isAlgQ_of_rat (9 / 16))
    exact isAlgQ_div (h1.add h2) (isAlgQ_of_nat 2)
  have halg_y : IsAlgebraic ℚ y := by
    change IsAlgebraic ℚ (dimerRatioY b₀ h₀)
    unfold dimerRatioY
    rw [hT]
    exact isAlgQ_div (by simpa using (isAlgQ_of_rat (1 / 4)).neg) halg_x
  have halg_qubit : ∀ r : ℂ, IsAlgebraic ℚ r → ‖r‖ ^ 2 = 1 / 4 →
      ∀ a : Fin 2, IsAlgebraic ℚ (qubitFromRatio r a) := by
    intro r hr hnr a
    have hnorm : ((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) =
        ((Real.sqrt ((5 / 2 : ℚ) : ℝ) : ℝ) : ℂ)⁻¹ := by
      rw [hnr]; push_cast; norm_num
    have hpref : IsAlgebraic ℚ ((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) := by
      rw [hnorm]; exact isAlgQ_inv (isAlgQ_sqrt_of_nonneg_rat (by norm_num))
    fin_cases a
    · simp only [qubitFromRatio, Pi.smul_apply, smul_eq_mul]
      exact hpref.mul (hr.add (by simpa using isAlgQ_of_int 1))
    · simp only [qubitFromRatio, Pi.smul_apply, smul_eq_mul]
      exact hpref.mul (hr.sub (by simpa using isAlgQ_of_int 1))
  have halg_u : ∀ a : Fin 2, IsAlgebraic ℚ (u a) :=
    halg_qubit x halg_x (by rw [dimerRatioX_norm_sq b₀ h₀ hd, hT])
  have halg_v : ∀ a : Fin 2, IsAlgebraic ℚ (v a) :=
    halg_qubit y halg_y (by rw [dimerRatioY_norm_sq b₀ h₀ hTpos hd, hT])
  have halg_Fu : ∀ a : Fin 2, IsAlgebraic ℚ (Fu a) := by
    intro a; simp only [Fu, Matrix.mulVec, dotProduct, ← isAlgQ_iff]
    exact AlgQ.sum_mem fun c _ => AlgQ.mul_mem ((isAlgQ_iff _).mpr (halg_F a c)) ((isAlgQ_iff _).mpr (halg_u c))
  have halg_Fv : ∀ a : Fin 2, IsAlgebraic ℚ (Fv a) := by
    intro a; simp only [Fv, Matrix.mulVec, dotProduct, ← isAlgQ_iff]
    exact AlgQ.sum_mem fun c _ => AlgQ.mul_mem ((isAlgQ_iff _).mpr (halg_F a c)) ((isAlgQ_iff _).mpr (halg_v c))
  have halg_rotGateP : ∀ w : Fin 2 → ℂ, (∀ a, IsAlgebraic ℚ (w a)) →
      ∀ a c n, IsAlgebraic ℚ ((rotGateP w a c).coeff n) := by
    intro w hw a c
    have hp : IsAlgebraic ℚ (proj1 w a c) := (hw a).mul (isAlgQ_conj (hw c))
    have hq : IsAlgebraic ℚ ((1 - proj1 w) a c) := by
      simp only [Matrix.sub_apply, Matrix.one_apply]
      split_ifs
      · rw [← isAlgQ_iff]; exact AlgQ.sub_mem ((isAlgQ_iff _).mpr (by simpa using isAlgQ_of_int 1)) ((isAlgQ_iff _).mpr hp)
      · rw [← isAlgQ_iff]; exact AlgQ.sub_mem (AlgQ.zero_mem) ((isAlgQ_iff _).mpr hp)
    have hterm : ∀ n, IsAlgebraic ℚ ((Polynomial.X * Polynomial.C ((1 - proj1 w) a c)).coeff n) := by
      intro n
      rw [mul_comm, Polynomial.coeff_C_mul]
      cases n with
      | zero => simp [isAlgebraic_zero]
      | succ m =>
        by_cases hm : m = 0
        · subst hm; simpa [Polynomial.coeff_X] using hq
        · simp [Polynomial.coeff_X, hm, isAlgebraic_zero]
    exact isAlgQ_poly_add (isAlgQ_poly_C hp) hterm
  have halg_lift : ∀ A : QubitOp L, (∀ s t, IsAlgebraic ℚ (A s t)) →
      ∀ s t n, IsAlgebraic ℚ ((liftM A s t).coeff n) := fun A hA s t n =>
    isAlgQ_poly_C (hA s t) n
  have halg_mat_mul : ∀ A B : Matrix (Config L) (Config L) (Polynomial ℂ),
      (∀ s t n, IsAlgebraic ℚ ((A s t).coeff n)) →
      (∀ s t n, IsAlgebraic ℚ ((B s t).coeff n)) →
      ∀ s t n, IsAlgebraic ℚ (((A * B) s t).coeff n) := by
    intro A B hA hB s t
    rw [Matrix.mul_apply]
    exact isAlgQ_poly_sum _ _ fun r _ => isAlgQ_poly_mul (hA s r) (hB r t)
  have halg_tensorPow : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, (∀ a c, IsAlgebraic ℚ (V a c)) →
      ∀ s t, IsAlgebraic ℚ (tensorPow L V s t) := by
    intro V hV s t
    rw [tensorPow, ← isAlgQ_iff]
    exact AlgQ.prod_mem fun j _ => (isAlgQ_iff _).mpr (hV (s j) (t j))
  have halg_isingPhase : ∀ a c : Fin 2,
      IsAlgebraic ℚ (Complex.exp (-Complex.I * (Real.pi / 4) * (zSign a * zSign c))) := by
    intro a c
    fin_cases a <;> fin_cases c
    · simpa [zSign] using isAlgQ_exp_neg_pi_div_four
    · simpa [zSign, mul_neg] using isAlgQ_exp_pi_div_four
    · simpa [zSign, mul_neg] using isAlgQ_exp_pi_div_four
    · simpa [zSign] using isAlgQ_exp_neg_pi_div_four
  have halg_De : ∀ s t, IsAlgebraic ℚ (isingDEvenLayer L s t) := by
    intro s t; unfold isingDEvenLayer
    split_ifs
    · rw [← isAlgQ_iff]
      refine AlgQ.prod_mem fun j _ => (isAlgQ_iff _).mpr ?_
      split_ifs
      · exact halg_isingPhase _ _
      · simpa using isAlgQ_of_int 1
    · exact isAlgebraic_zero
  have halg_Do : ∀ s t, IsAlgebraic ℚ (isingDOddLayer L s t) := by
    intro s t; unfold isingDOddLayer
    split_ifs
    · rw [← isAlgQ_iff]
      refine AlgQ.prod_mem fun j _ => (isAlgQ_iff _).mpr ?_
      split_ifs
      · exact halg_isingPhase _ _
      · simpa using isAlgQ_of_int 1
    · exact isAlgebraic_zero
  have halg_rotLayerP : ∀ s t n, IsAlgebraic ℚ ((rotLayerP s t).coeff n) := by
    intro s t
    exact isAlgQ_poly_prod Finset.univ _ fun j _ => by
      by_cases hp : j.val % 2 = 0
      · simp [hp]; exact halg_rotGateP Fu halg_Fu _ _
      · simp [hp]; exact halg_rotGateP Fv halg_Fv _ _
  have halg_M : ∀ s t n, IsAlgebraic ℚ ((M s t).coeff n) := by
    have hK := halg_lift _ (halg_tensorPow K halg_K)
    have hF := halg_lift _ (halg_tensorPow F halg_F)
    have hDe := halg_lift _ halg_De
    have hDo := halg_lift _ halg_Do
    exact halg_mat_mul _ _
      (halg_mat_mul _ _ (halg_mat_mul _ _ (halg_mat_mul _ _ (halg_mat_mul _ _ hK hDe) halg_rotLayerP) hDo) hF)
      (halg_mat_mul _ _ (halg_mat_mul _ _ (halg_mat_mul _ _ (halg_mat_mul _ _ hK hDo) halg_rotLayerP) hDe) hF)
  have halg_μ₀ : IsAlgebraic ℚ μ₀ := by
    rw [← isAlgQ_iff]; exact AlgQ.pow_mem ((isAlgQ_iff _).mpr isAlgQ_I) L
  let g : Polynomial ℂ := M.charpoly.derivative.eval (Polynomial.C μ₀)
  have hg_alg : ∀ n, IsAlgebraic ℚ (g.coeff n) :=
    isAlgQ_charpoly_deriv_eval M μ₀ halg_M halg_μ₀
  have heval_comm : ∀ c : ℂ, g.eval c =
      (M.map (Polynomial.evalRingHom c)).charpoly.derivative.eval μ₀ := by
    intro c
    have h1 : (M.charpoly.map (Polynomial.evalRingHom c)).derivative =
        M.charpoly.derivative.map (Polynomial.evalRingHom c) :=
      Polynomial.derivative_map M.charpoly (Polynomial.evalRingHom c)
    have h2 : M.charpoly.map (Polynomial.evalRingHom c) =
        (M.map (Polynomial.evalRingHom c)).charpoly :=
      (Matrix.charpoly_map M (Polynomial.evalRingHom c)).symm
    have h3 : (M.charpoly.derivative.eval (Polynomial.C μ₀)).eval c =
        (M.charpoly.derivative.map (Polynomial.evalRingHom c)).eval μ₀ := by
      have h := Polynomial.hom_eval₂ M.charpoly.derivative (RingHom.id (Polynomial ℂ))
        (Polynomial.evalRingHom c) (Polynomial.C μ₀)
      simpa [Polynomial.eval_map, Polynomial.eval₂_id, Polynomial.evalRingHom] using h
    rw [← h2, h1]
    exact h3
  -- Show `g.eval 0 ≠ 0`, hence `g ≠ 0`.
  have hg_0_ne : g.eval 0 ≠ 0 := by
    rw [heval_comm 0, hM_0, charpoly_rank1_unit hψ_norm μ₀]
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
      mul_zero, zero_add, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_pow, Polynomial.eval_one]
    exact pow_ne_zero _ (pow_ne_zero L Complex.I_ne_zero)
  have hg_ne : g ≠ 0 := fun h0 => hg_0_ne (by simp [h0])
  have hg_z₀_ne : g.eval z₀ ≠ 0 :=
    poly_eval_ne_zero_of_isAlgebraic_coeffs hg_ne hg_alg transcendental_exp_two_I_div_3
  have hU_deriv_ne : U.charpoly.derivative.eval lam ≠ 0 := by
    let α : ℂ := Complex.exp (2 * Complex.I * (L : ℂ) * (1 / 3 : ℂ))
    have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
    have hlam_eq : μ₀ = α * lam := by
      simp only [lam, α]
      rw [mul_left_comm, ← Complex.exp_add]
      have : 2 * Complex.I * (L : ℂ) * (1 / 3 : ℂ) +
          -2 * Complex.I * (L : ℂ) * (1 / 3 : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero, mul_one]
    have hscaled_deriv : ((α • U).charpoly).derivative.eval μ₀ = g.eval z₀ := by
      rw [heval_comm z₀, hM_z₀]
    have hscale_cp : (α • U).charpoly =
        (Polynomial.C α) ^ Fintype.card (Config L) *
          U.charpoly.comp (Polynomial.C α⁻¹ * Polynomial.X) := by
      rw [Matrix.charpoly, Matrix.charpoly, Matrix.det_apply, Matrix.det_apply,
        Polynomial.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Polynomial.comp_eq_aeval, Units.smul_def, map_zsmul, map_prod, mul_smul_comm]
      congr 1
      rw [← Finset.card_univ (α := Config L), ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      by_cases hst : σ s = s
      · simp [hst, Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_sub,
          Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hα_ne, map_one, one_mul]
      · simp [hst, Matrix.charmatrix_apply_ne, Matrix.smul_apply, smul_eq_mul,
          Polynomial.aeval_C, Polynomial.algebraMap_eq]
    intro h0
    have hres : ((α • U).charpoly).derivative.eval μ₀ = 0 := by
      rw [hscale_cp, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_comp, Polynomial.derivative_C]
      simp [hlam_eq, hα_ne, h0]
    exact hg_z₀_ne (hscaled_deriv.symm.trans hres)
  have hU_root : U.charpoly.eval lam = 0 := by
    have hψ_ne : ψ ≠ 0 := by
      intro h0; have := hψ_norm; unfold isNormalized vecNormSq at this; simp [h0] at this
    have hdet0 : (lam • (1 : QubitOp L) - U).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨ψ, hψ_ne, ?_⟩
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hU_ψ]
    have hev : U.charpoly.eval lam = (lam • (1 : QubitOp L) - U).det := by
      change (Polynomial.evalRingHom lam) U.charmatrix.det = _
      rw [RingHom.map_det]
      congr 1; ext s t
      simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases h : s = t <;> simp [h, Matrix.one_apply]
    rw [hev, hdet0]
  have hmult : Polynomial.rootMultiplicity lam U.charpoly = 1 :=
    rootMultiplicity_eq_one_of_deriv_ne_zero hU_root hU_deriv_ne
  refine ⟨lam, hmult, hψ_norm, hU_ψ, hZ0, hZ0Z1, ?_⟩
  intro e he
  obtain ⟨k, c, hc_norm, hek⟩ := eigenbasis_contains_unique_simple hψ_norm hU_ψ hmult e he
  refine ⟨k, ?_, ?_⟩
  · rw [hek, expectVal_smul', hc_norm]
    simpa using hZ0
  · rw [hek, expectVal_smul', hc_norm]
    simpa using hZ0Z1

end StrictCounterexample

/-- **Main Theorem 2 (`thm:main2`) — Lifting degeneracy and a strict counterexample.** -/
theorem main_theorem_degeneracy_lifted_proved :
    -- (1) Perturbation-selected eigenbases
    (∀ (b h : ℝ),
      |b| < Real.pi / 4 →
      4 * T_param b > (beta_h b h) ^ 2 →
      Real.cos h ≠ 0 →
      ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
      ∀ (φ : ℝ → Fin (2 ^ L) → Config L → ℂ) (lam : ℝ → Fin (2 ^ L) → ℂ) (ε : ℝ),
        0 < ε →
        (∀ i, AnalyticAt ℝ (fun δ => φ δ i) 0) →
        (∀ i, AnalyticAt ℝ (fun δ => lam δ i) 0) →
        (∀ δ, |δ| < ε → isOrthonormalBasis (φ δ)) →
        (∀ δ, |δ| < ε → ∀ i,
          (circuitUbhDelta L b h δ).mulVec (φ δ i) = lam δ i • φ δ i) →
        (∀ δ, |δ| < ε → ∀ i, ∃ ν : ℂ, (shiftOp L).mulVec (φ δ i) = ν • φ δ i) →
        ∃ i : Fin (2 ^ L),
          isJointEigenvec (circuitUbh L b h) (shiftOp L) (φ 0 i) ∧
          (expectVal (φ 0 i) (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re ≤
            -(4 * T_param b - (beta_h b h) ^ 2) / (1 + T_param b) ^ 2) ∧
    -- (2) Certified simple-eigenvalue strict counterexample
    (∀ (b h : ℝ),
      Real.tan b = 3 / 5 →
      Real.tan h = 3 / 4 →
      ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
        let U := circuitU2 L b h (1 / 3) * circuitU1 L b h (1 / 3)
        let ψ := scarStateEven L b h
        U * (shiftOp L * shiftOp L) = (shiftOp L * shiftOp L) * U ∧
        ∃ lam : ℂ,
          Polynomial.rootMultiplicity lam U.charpoly = 1 ∧
          isNormalized ψ ∧
          U.mulVec ψ = lam • ψ ∧
          ‖expectVal ψ (embedOneSite L pauliZ ⟨0, by omega⟩)‖ = Real.sqrt 7 / 4 ∧
          (expectVal ψ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re = -(7 / 16 : ℝ) ∧
          (∀ e : Fin (2 ^ L) → Config L → ℂ, isEigenbasis U e →
            ∃ k : Fin (2 ^ L),
              ‖expectVal (e k) (embedOneSite L pauliZ ⟨0, by omega⟩)‖ = Real.sqrt 7 / 4 ∧
              (expectVal (e k) (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re = -(7 / 16 : ℝ))) :=
  ⟨part1_degeneracy_lifted, part2_strict_counterexample⟩

end StrongETHCircuits.Perturbation
