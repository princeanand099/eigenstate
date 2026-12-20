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
import StrongETHCircuits.PerturbationAndStrict.Part03

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.Perturbation
section DimerScars
lemma exists_jointEigenvec_of_period_two_re {L : ℕ} (hL : 4 ≤ L)
    (U : QubitOp L) (hU : Uᴴ * U = 1) (hUS : U * shiftOp L = shiftOp L * U)
    (ψ : Config L → ℂ) (hψ_norm : isNormalized ψ)
    (hS2 : (shiftOp L).mulVec ((shiftOp L).mulVec ψ) = ψ)
    (c_eig : ℂ) (hc_norm : ‖c_eig‖ = 1) (hU2 : U.mulVec (U.mulVec ψ) = c_eig • ψ)
    (val : ℝ)
    (hH1_ψ : (expectVal ψ (H1Op L)).re = (L : ℝ) * val)
    (hH1_Uψ : (expectVal (U.mulVec ψ) (H1Op L)).re = (L : ℝ) * val) :
    ∃ Ψ : Config L → ℂ,
      isJointEigenvec U (shiftOp L) Ψ ∧
      (expectVal Ψ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re ≤ val := by
  let S := shiftOp L
  have hS : Sᴴ * S = 1 := shiftOp_unitary L
  have hH1_S : ∀ w : Config L → ℂ, expectVal (S.mulVec w) (H1Op L) = expectVal w (H1Op L) := by
    intro w; rw [expectVal_shift_conj, shiftOp_comm_H1Op hL]
  let lam : ℂ := Complex.exp ((c_eig.arg / 2 : ℝ) * Complex.I)
  have hlam_norm : ‖lam‖ = 1 := Complex.norm_exp_ofReal_mul_I (c_eig.arg / 2)
  have hlam_sq : lam ^ 2 = c_eig := by
    calc lam ^ 2 = Complex.exp ((c_eig.arg / 2 : ℝ) * Complex.I + (c_eig.arg / 2 : ℝ) * Complex.I) := by
          rw [sq, ← Complex.exp_add]
      _ = Complex.exp (c_eig.arg * Complex.I) := by congr 1; push_cast; ring
      _ = (‖c_eig‖ : ℂ) * Complex.exp (c_eig.arg * Complex.I) := by rw [hc_norm, Complex.ofReal_one, one_mul]
      _ = c_eig := Complex.norm_mul_exp_arg_mul_I c_eig
  have hlam_ne : lam ≠ 0 := by intro h; simp [h] at hlam_norm
  have hU_unit : ∀ v w, innerProd (U.mulVec v) (U.mulVec w) = innerProd v w :=
    fun v w => innerProd_unitary' U hU v w
  have hS_unit : ∀ v w, innerProd (S.mulVec v) (S.mulVec w) = innerProd v w :=
    fun v w => innerProd_unitary' S hS v w
  have hvn_nonneg : ∀ w : Config L → ℂ, 0 ≤ vecNormSq w :=
    fun w => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvn_zero : ∀ w : Config L → ℂ, vecNormSq w = 0 → w = 0 := by
    intro w hw; funext s
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg ‖w r‖).mp hw s (Finset.mem_univ s)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hsub_left : ∀ (a b c : Config L → ℂ), innerProd (a - b) c = innerProd a c - innerProd b c := by
    intro a b c; simp only [innerProd, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  have hsub_right : ∀ (a b c : Config L → ℂ), innerProd a (b - c) = innerProd a b - innerProd a c := by
    intro a b c; simp only [innerProd, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  let ψp : Config L → ℂ := (1 / 2 : ℂ) • (ψ + lam⁻¹ • U.mulVec ψ)
  let ψm : Config L → ℂ := (1 / 2 : ℂ) • (ψ - lam⁻¹ • U.mulVec ψ)
  have hU_ψp : U.mulVec ψp = lam • ψp := by
    funext s; simp only [ψp, Matrix.mulVec_smul, Matrix.mulVec_add, hU2, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← hlam_sq]; field_simp [hlam_ne]; ring
  have hU_ψm : U.mulVec ψm = (-lam) • ψm := by
    funext s; simp only [ψm, Matrix.mulVec_smul, Matrix.mulVec_sub, hU2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← hlam_sq]; field_simp [hlam_ne]; ring
  let v : Bool → Bool → Config L → ℂ := fun su ss =>
    let w := if su then ψp else ψm
    (1 / 2 : ℂ) • (w + (if ss then (1 : ℂ) else -1) • S.mulVec w)
  have hv_U : ∀ su ss, U.mulVec (v su ss) = (if su then lam else -lam) • v su ss := by
    intro su ss
    have hUSv : ∀ w, U.mulVec (S.mulVec w) = S.mulVec (U.mulVec w) := fun w => by
      rw [Matrix.mulVec_mulVec, hUS, ← Matrix.mulVec_mulVec]
    cases su
    · funext s; simp only [v, Bool.false_eq_true, ite_false, Matrix.mulVec_smul, Matrix.mulVec_add,
        hUSv, hU_ψm, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    · funext s; simp only [v, ite_true, Matrix.mulVec_smul, Matrix.mulVec_add,
        hUSv, hU_ψp, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hv_S : ∀ su ss, S.mulVec (v su ss) = (if ss then (1 : ℂ) else -1) • v su ss := by
    intro su ss
    have hSU2 : S.mulVec (S.mulVec (U.mulVec ψ)) = U.mulVec ψ := by
      have hcomm2 : S * S * U = U * (S * S) := by
        rw [Matrix.mul_assoc, ← hUS, ← Matrix.mul_assoc, ← hUS, Matrix.mul_assoc]
      calc S.mulVec (S.mulVec (U.mulVec ψ)) = (S * (S * U)).mulVec ψ := by simp only [Matrix.mulVec_mulVec]
        _ = (S * S * U).mulVec ψ := by rw [← Matrix.mul_assoc]
        _ = (U * (S * S)).mulVec ψ := by rw [hcomm2]
        _ = U.mulVec (S.mulVec (S.mulVec ψ)) := by simp only [Matrix.mulVec_mulVec]
        _ = U.mulVec ψ := by rw [hS2]
    have hw2 : S.mulVec (S.mulVec (if su then ψp else ψm)) = (if su then ψp else ψm) := by
      cases su <;> (simp only [Bool.false_eq_true, ite_false, ite_true, ψm, ψp, Matrix.mulVec_smul,
        Matrix.mulVec_sub, Matrix.mulVec_add, hSU2]; exact congrArg _ (by rw [hS2]))
    cases ss
    · funext s; simp only [v, Bool.false_eq_true, ite_false, Matrix.mulVec_smul, Matrix.mulVec_add,
        hw2, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    · funext s; simp only [v, ite_true, Matrix.mulVec_smul, Matrix.mulVec_add,
        hw2, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  -- Parallelogram identities for normSq and expectVal (H1Op L)
  have hnorm_sum : ∑ su : Bool, ∑ ss : Bool, vecNormSq (v su ss) = 1 := by
    have hS_para : ∀ w : Config L → ℂ,
        vecNormSq ((1 / 2 : ℂ) • (w + (1 : ℂ) • S.mulVec w)) +
        vecNormSq ((1 / 2 : ℂ) • (w + (-1 : ℂ) • S.mulVec w)) = vecNormSq w := by
      intro w
      have h1 : innerProd ((1 / 2 : ℂ) • (w + (1 : ℂ) • S.mulVec w))
            ((1 / 2 : ℂ) • (w + (1 : ℂ) • S.mulVec w)) +
          innerProd ((1 / 2 : ℂ) • (w + (-1 : ℂ) • S.mulVec w))
            ((1 / 2 : ℂ) • (w + (-1 : ℂ) • S.mulVec w)) =
          (1 / 2 : ℂ) * (innerProd w w + innerProd (S.mulVec w) (S.mulVec w)) := by
        simp only [innerProd_smul_left', innerProd_smul_right', innerProd_add_left',
          innerProd_add_right', map_div₀, map_one, map_ofNat, map_neg]
        ring
      rw [hS_unit] at h1
      have hre := congrArg Complex.re h1
      simp only [innerProd_self_eq_vecNormSq', Complex.add_re] at hre
      rw [Complex.ofReal_re, Complex.ofReal_re] at hre
      have : ((1 / 2 : ℂ) * ((vecNormSq w : ℂ) + (vecNormSq w : ℂ))).re = vecNormSq w := by
        rw [show (1 / 2 : ℂ) * ((vecNormSq w : ℂ) + (vecNormSq w : ℂ)) = (vecNormSq w : ℂ) by ring,
          Complex.ofReal_re]
      linarith
    have hU_para : vecNormSq ψp + vecNormSq ψm = vecNormSq ψ := by
      have h1 : innerProd ψp ψp + innerProd ψm ψm =
          (1 / 2 : ℂ) * (innerProd ψ ψ + conj lam⁻¹ * lam⁻¹ * innerProd (U.mulVec ψ) (U.mulVec ψ)) := by
        simp only [ψp, ψm, innerProd_smul_left', innerProd_smul_right', innerProd_add_left',
          innerProd_add_right', hsub_left, hsub_right, map_div₀, map_one, map_ofNat]
        ring
      have hlinv : conj lam⁻¹ * lam⁻¹ = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, hlam_norm]; norm_num
      rw [hlinv, one_mul, hU_unit] at h1
      have hre := congrArg Complex.re h1
      simp only [innerProd_self_eq_vecNormSq', Complex.add_re] at hre
      rw [Complex.ofReal_re, Complex.ofReal_re] at hre
      have : ((1 / 2 : ℂ) * ((vecNormSq ψ : ℂ) + (vecNormSq ψ : ℂ))).re = vecNormSq ψ := by
        rw [show (1 / 2 : ℂ) * ((vecNormSq ψ : ℂ) + (vecNormSq ψ : ℂ)) = (vecNormSq ψ : ℂ) by ring,
          Complex.ofReal_re]
      linarith
    simp only [Fintype.sum_bool, v, ↓reduceIte, Bool.false_eq_true]
    rw [hS_para ψp, hS_para ψm, hU_para, hψ_norm]
  have hH1_sum : ∑ su : Bool, ∑ ss : Bool, (expectVal (v su ss) (H1Op L)).re = (L : ℝ) * val := by
    have hS_para : ∀ w : Config L → ℂ,
        expectVal ((1 / 2 : ℂ) • (w + (1 : ℂ) • S.mulVec w)) (H1Op L) +
        expectVal ((1 / 2 : ℂ) • (w + (-1 : ℂ) • S.mulVec w)) (H1Op L) = expectVal w (H1Op L) := by
      intro w
      have h1 : expectVal ((1 / 2 : ℂ) • (w + (1 : ℂ) • S.mulVec w)) (H1Op L) +
          expectVal ((1 / 2 : ℂ) • (w + (-1 : ℂ) • S.mulVec w)) (H1Op L) =
          (1 / 2 : ℂ) * (expectVal w (H1Op L) + expectVal (S.mulVec w) (H1Op L)) := by
        simp only [expectVal, Matrix.mulVec_smul, Matrix.mulVec_add,
          innerProd_smul_left', innerProd_smul_right', innerProd_add_left', innerProd_add_right',
          map_div₀, map_one, map_ofNat, map_neg]
        ring
      rw [h1, hH1_S]; ring
    have hU_para : expectVal ψp (H1Op L) + expectVal ψm (H1Op L) =
        (1 / 2 : ℂ) * (expectVal ψ (H1Op L) + expectVal (U.mulVec ψ) (H1Op L)) := by
      have h1 : expectVal ψp (H1Op L) + expectVal ψm (H1Op L) =
          (1 / 2 : ℂ) * (expectVal ψ (H1Op L) +
            conj lam⁻¹ * lam⁻¹ * expectVal (U.mulVec ψ) (H1Op L)) := by
        simp only [expectVal, ψp, ψm, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub,
          innerProd_smul_left', innerProd_smul_right', innerProd_add_left', innerProd_add_right',
          hsub_left, hsub_right, map_div₀, map_one, map_ofNat]
        ring
      have hlinv : conj lam⁻¹ * lam⁻¹ = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, hlam_norm]; norm_num
      rw [h1, hlinv, one_mul]
    simp only [Fintype.sum_bool, v, ↓reduceIte, Bool.false_eq_true]
    rw [show (expectVal ((1 / 2 : ℂ) • (ψp + (1 : ℂ) • S.mulVec ψp)) (H1Op L)).re +
            (expectVal ((1 / 2 : ℂ) • (ψp + (-1 : ℂ) • S.mulVec ψp)) (H1Op L)).re =
            (expectVal ψp (H1Op L)).re by rw [← Complex.add_re, hS_para ψp],
        show (expectVal ((1 / 2 : ℂ) • (ψm + (1 : ℂ) • S.mulVec ψm)) (H1Op L)).re +
            (expectVal ((1 / 2 : ℂ) • (ψm + (-1 : ℂ) • S.mulVec ψm)) (H1Op L)).re =
            (expectVal ψm (H1Op L)).re by rw [← Complex.add_re, hS_para ψm],
        ← Complex.add_re, hU_para]
    have : ((1 / 2 : ℂ) * (expectVal ψ (H1Op L) + expectVal (U.mulVec ψ) (H1Op L))).re =
        (1 / 2 : ℝ) * ((expectVal ψ (H1Op L)).re + (expectVal (U.mulVec ψ) (H1Op L)).re) := by
      simp [Complex.mul_re]
    rw [this, hH1_ψ, hH1_Uψ]; ring
  -- Pigeonhole over the 4 pairs (su, ss)
  have hex : ∃ p : Bool × Bool, 0 < vecNormSq (v p.1 p.2) ∧
      (expectVal (v p.1 p.2) (H1Op L)).re ≤ vecNormSq (v p.1 p.2) * ((L : ℝ) * val) := by
    by_contra hall; push Not at hall
    have hgt : ∑ p : Bool × Bool, vecNormSq (v p.1 p.2) * ((L : ℝ) * val) <
        ∑ p : Bool × Bool, (expectVal (v p.1 p.2) (H1Op L)).re := by
      have hex_pos : ∃ p : Bool × Bool, 0 < vecNormSq (v p.1 p.2) := by
        by_contra hno; push Not at hno
        have h0 : ∑ p : Bool × Bool, vecNormSq (v p.1 p.2) = 0 :=
          Finset.sum_eq_zero fun p _ => le_antisymm (hno p) (hvn_nonneg _)
        rw [Fintype.sum_prod_type] at h0; linarith [hnorm_sum]
      obtain ⟨p₀, hp₀⟩ := hex_pos
      refine Finset.sum_lt_sum (fun p _ => ?_) ⟨p₀, Finset.mem_univ _, hall p₀ hp₀⟩
      by_cases hp : 0 < vecNormSq (v p.1 p.2)
      · exact le_of_lt (hall p hp)
      · have hzero : vecNormSq (v p.1 p.2) = 0 :=
          le_antisymm (not_lt.mp hp) (hvn_nonneg _)
        have hv0 : v p.1 p.2 = 0 := hvn_zero _ hzero
        rw [hzero, hv0]; simp [expectVal, innerProd]
    rw [← Finset.sum_mul, Fintype.sum_prod_type, hnorm_sum, one_mul,
      Fintype.sum_prod_type, hH1_sum] at hgt
    linarith
  obtain ⟨⟨su, ss⟩, hpos, hle⟩ := hex
  let Ψ : Config L → ℂ := ((Real.sqrt (vecNormSq (v su ss)))⁻¹ : ℝ) • v su ss
  have hΨ_norm : isNormalized Ψ := by
    unfold isNormalized
    rw [show vecNormSq Ψ = ((Real.sqrt (vecNormSq (v su ss)))⁻¹) ^ 2 * vecNormSq (v su ss) by
      simp only [Ψ, vecNormSq, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, ← Finset.mul_sum]]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
  have hΨ_U : U.mulVec Ψ = (if su then lam else -lam) • Ψ := by
    funext s
    simp only [Ψ, Complex.real_smul, Matrix.mulVec_smul, hv_U, Pi.smul_apply, smul_eq_mul]; ring
  have hΨ_S : S.mulVec Ψ = (if ss then (1 : ℂ) else -1) • Ψ := by
    funext s
    simp only [Ψ, Complex.real_smul, Matrix.mulVec_smul, hv_S, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨Ψ, ⟨hΨ_norm, ⟨_, hΨ_U⟩, ⟨_, hΨ_S⟩⟩, ?_⟩
  have hH1_Ψ : expectVal Ψ (H1Op L) =
      (L : ℂ) * expectVal Ψ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    simp only [expectVal, H1Op, Matrix.sum_mulVec, innerProd_sum_right']
    have : ∀ j : Fin L,
        innerProd Ψ ((embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j)).mulVec Ψ) =
        expectVal Ψ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩) :=
      fun j => expectVal_ZZ_eq_of_shift_eigenvec (by omega) hΨ_norm hΨ_S j
    simp_rw [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; rfl
  have hH1_Ψ_re : (expectVal Ψ (H1Op L)).re =
      (expectVal (v su ss) (H1Op L)).re / vecNormSq (v su ss) := by
    have : expectVal Ψ (H1Op L) =
        (((vecNormSq (v su ss))⁻¹ : ℝ) : ℂ) * expectVal (v su ss) (H1Op L) := by
      have hsm : ∀ (r : ℝ) (w : Config L → ℂ),
          expectVal (r • w) (H1Op L) = ((r ^ 2 : ℝ) : ℂ) * expectVal w (H1Op L) := by
        intro r w
        calc expectVal (r • w) (H1Op L)
            = expectVal (((r : ℂ)) • w) (H1Op L) := by
              congr 1
          _ = conj (r : ℂ) * ((r : ℂ) * expectVal w (H1Op L)) := by
              simp only [expectVal, Matrix.mulVec_smul, innerProd_smul_left', innerProd_smul_right']
              ring
          _ = ((r ^ 2 : ℝ) : ℂ) * expectVal w (H1Op L) := by
              rw [Complex.conj_ofReal, ← mul_assoc]; congr 1; push_cast; ring
      rw [hsm, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      div_eq_inv_mul]
  have hZZ_re : (L : ℝ) * (expectVal Ψ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re =
      (expectVal (v su ss) (H1Op L)).re / vecNormSq (v su ss) := by
    rw [← hH1_Ψ_re, hH1_Ψ]; simp [Complex.mul_re]
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hdiv : (expectVal (v su ss) (H1Op L)).re / vecNormSq (v su ss) ≤ (L : ℝ) * val :=
    (div_le_iff₀ hpos).mpr (by linarith)
  nlinarith

lemma part1_degeneracy_lifted (b h : ℝ)
    (hb : |b| < Real.pi / 4) (hd : 4 * T_param b > (beta_h b h) ^ 2) (hcos : Real.cos h ≠ 0)
    (L : ℕ) (hL : 4 ≤ L) (hEven : Even L)
    (φ : ℝ → Fin (2 ^ L) → Config L → ℂ) (lam : ℝ → Fin (2 ^ L) → ℂ) (ε : ℝ)
    (hε : 0 < ε)
    (hφ_an : ∀ i, AnalyticAt ℝ (fun δ => φ δ i) 0)
    (hlam_an : ∀ i, AnalyticAt ℝ (fun δ => lam δ i) 0)
    (hONB : ∀ δ, |δ| < ε → isOrthonormalBasis (φ δ))
    (heig : ∀ δ, |δ| < ε → ∀ i, (circuitUbhDelta L b h δ).mulVec (φ δ i) = lam δ i • φ δ i)
    (hsh : ∀ δ, |δ| < ε → ∀ i, ∃ ν : ℂ, (shiftOp L).mulVec (φ δ i) = ν • φ δ i) :
    ∃ i : Fin (2 ^ L),
      isJointEigenvec (circuitUbh L b h) (shiftOp L) (φ 0 i) ∧
      (expectVal (φ 0 i) (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re ≤
        -(4 * T_param b - (beta_h b h) ^ 2) / (1 + T_param b) ^ 2 := by
  let x := dimerRatioX b h
  let y := dimerRatioY b h
  let ux := qubitFromRatio x
  let uy := qubitFromRatio y
  let ψ := scarStateEven L b h
  have hT : 0 < T_param b := T_param_pos hb
  have hx_norm : ‖x‖ ^ 2 = T_param b := dimerRatioX_norm_sq b h hd
  have hy_norm : ‖y‖ ^ 2 = T_param b := dimerRatioY_norm_sq b h hT hd
  have hx_quad : x ^ 2 - Complex.I * (beta_h b h : ℂ) * x - (T_param b : ℂ) = 0 :=
    dimerRatioX_quad b h hd
  have hy_quad : y ^ 2 - Complex.I * (beta_h b h : ℂ) * y - (T_param b : ℂ) = 0 :=
    dimerRatioY_quad b h hT hd
  have hx_ne : x ≠ 0 := dimerRatioX_ne_zero b h hd
  have hy_def : y = -(T_param b : ℂ) / x := by
    unfold x y dimerRatioY; ring
  have hx_def : x = -(T_param b : ℂ) / y := by
    have hy_ne : y ≠ 0 := by rw [hy_def]; exact div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ne_of_gt hT)) hx_ne
    have : y * x = -(T_param b : ℂ) := by
      rw [hy_def]; field_simp [hx_ne]
    exact (eq_div_iff hy_ne).mpr (by linear_combination this)
  have hstep1 : (circuitUbh L b h).mulVec (dimerEvenState L ux uy) =
      (Complex.I ^ (L / 2)) • (shiftOp L).mulVec (dimerEvenState L uy ux) :=
    dimerEvenState_step hL hEven b h ux uy uy ux Complex.I (by
      intro a c
      have := twoSite_Ubh_action b h hb hcos x hx_norm hx_quad a c
      simpa only [← hy_def, uy, ux] using this)
  have hstep2 : (circuitUbh L b h).mulVec (dimerEvenState L uy ux) =
      (Complex.I ^ (L / 2)) • (shiftOp L).mulVec (dimerEvenState L ux uy) :=
    dimerEvenState_step hL hEven b h uy ux ux uy Complex.I (by
      intro a c
      have := twoSite_Ubh_action b h hb hcos y hy_norm hy_quad a c
      simpa only [← hx_def, uy, ux] using this)
  have hU2 : (circuitUbh L b h).mulVec ((circuitUbh L b h).mulVec ψ) =
      (Complex.I ^ L) • ψ := by
    change (circuitUbh L b h).mulVec ((circuitUbh L b h).mulVec (dimerEvenState L ux uy)) =
      (Complex.I ^ L) • dimerEvenState L ux uy
    rw [hstep1, Matrix.mulVec_smul,
      show (circuitUbh L b h).mulVec ((shiftOp L).mulVec (dimerEvenState L uy ux)) =
        (shiftOp L).mulVec ((circuitUbh L b h).mulVec (dimerEvenState L uy ux)) by
          rw [Matrix.mulVec_mulVec, ← shiftOp_comm_circuitUbh L b h, ← Matrix.mulVec_mulVec],
      hstep2, Matrix.mulVec_smul, smul_smul,
      show (shiftOp L).mulVec ((shiftOp L).mulVec (dimerEvenState L ux uy)) =
        dimerEvenState L ux uy by rw [Matrix.mulVec_mulVec, shiftOp_sq_dimerEvenState hL hEven]]
    congr 1
    rw [← pow_add, show L / 2 + L / 2 = L by obtain ⟨k, hk⟩ := hEven; omega]
  have hH1_ψ : (expectVal ψ (H1Op L)).re =
      (L : ℝ) * (-(4 * T_param b - (beta_h b h) ^ 2) / (1 + T_param b) ^ 2) := by
    have h1 := expectVal_H1_dimerEvenState hL hEven ux uy (qubitFromRatio_normSq _) (qubitFromRatio_normSq _)
    have h2 := expectVal_Z0Z1_scarStateEven hL hEven b h hT hd
    have h3 := expectVal_Z0Z1_dimerEvenState hL hEven ux uy (qubitFromRatio_normSq _) (qubitFromRatio_normSq _)
    change expectVal (dimerEvenState L ux uy) (H1Op L) = _ at h1
    rw [← h3] at h1
    change expectVal ψ (H1Op L) = (L : ℂ) * expectVal ψ _ at h1
    rw [h1, h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hH1_Uψ : (expectVal ((circuitUbh L b h).mulVec ψ) (H1Op L)).re =
      (L : ℝ) * (-(4 * T_param b - (beta_h b h) ^ 2) / (1 + T_param b) ^ 2) := by
    change (expectVal ((circuitUbh L b h).mulVec (dimerEvenState L ux uy)) (H1Op L)).re = _
    rw [hstep1]
    have hsc : expectVal ((Complex.I ^ (L / 2)) • (shiftOp L).mulVec (dimerEvenState L uy ux)) (H1Op L) =
        expectVal (dimerEvenState L uy ux) (H1Op L) := by
      calc expectVal ((Complex.I ^ (L / 2)) • (shiftOp L).mulVec (dimerEvenState L uy ux)) (H1Op L)
          = (Complex.I ^ (L / 2) * conj (Complex.I ^ (L / 2))) *
              expectVal ((shiftOp L).mulVec (dimerEvenState L uy ux)) (H1Op L) := by
              simp only [expectVal, Matrix.mulVec_smul, innerProd_smul_left', innerProd_smul_right']
              ring
        _ = expectVal ((shiftOp L).mulVec (dimerEvenState L uy ux)) (H1Op L) := by
              have h1 : Complex.I ^ (L / 2) * conj (Complex.I ^ (L / 2)) = 1 := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, Complex.norm_I]; norm_num
              rw [h1, one_mul]
        _ = expectVal (dimerEvenState L uy ux) (H1Op L) := by
              rw [expectVal_shift_conj, shiftOp_comm_H1Op hL]
    rw [hsc, expectVal_H1_dimerEvenState hL hEven uy ux (qubitFromRatio_normSq _) (qubitFromRatio_normSq _),
      mul_comm (expectVal1 uy pauliZ) (expectVal1 ux pauliZ)]
    have h2 := expectVal_Z0Z1_scarStateEven hL hEven b h hT hd
    have h3 := expectVal_Z0Z1_dimerEvenState hL hEven ux uy (qubitFromRatio_normSq _) (qubitFromRatio_normSq _)
    rw [← h3]
    change ((L : ℂ) * expectVal ψ _).re = _
    rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  obtain ⟨Ψ, hΨ_je, hΨ_val⟩ := exists_jointEigenvec_of_period_two_re hL (circuitUbh L b h)
    (circuitUbh_unitary L b h) (shiftOp_comm_circuitUbh L b h).symm
    ψ (scarStateEven_isNormalized hEven b h)
    (by rw [Matrix.mulVec_mulVec]; exact shiftOp_sq_dimerEvenState hL hEven _ _)
    (Complex.I ^ L) (by rw [norm_pow, Complex.norm_I, one_pow]) hU2
    (-(4 * T_param b - (beta_h b h) ^ 2) / (1 + T_param b) ^ 2)
    hH1_ψ hH1_Uψ
  simpa only [neg_div] using perturbation_selects_bound (by omega : 2 ≤ L) b h
    ((4 * T_param b - (beta_h b h) ^ 2) / (1 + T_param b) ^ 2)
    ⟨Ψ, hΨ_je, by rwa [← neg_div]⟩ hε hφ_an hlam_an hONB heig hsh

end DimerScars

/-! ## Section 6: Certified Simple-Eigenvalue Strict Counterexample (Part 2) -/

section StrictCounterexample

/-- Transcendence of `exp (2 I / 3)` over `ℚ`, derived from `transcendental_exp_neg_I_div_3`. -/
lemma transcendental_exp_two_I_div_3 :
    ¬ IsAlgebraic ℚ (Complex.exp (2 * Complex.I / 3)) := by
  intro halg
  obtain ⟨p, hp_ne, hp_root⟩ := halg
  let w : ℂ := Complex.exp (-Complex.I / 3)
  have hw_sq_mul : w ^ 2 * Complex.exp (2 * Complex.I / 3) = 1 := by
    change Complex.exp (-Complex.I / 3) ^ 2 * Complex.exp (2 * Complex.I / 3) = 1
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    have hsum : -Complex.I / 3 + -Complex.I / 3 + 2 * Complex.I / 3 = 0 := by ring
    rw [hsum, Complex.exp_zero]
  let d := p.natDegree
  let q : Polynomial ℚ :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (2 * (d - i))
  have hq_ne : q ≠ 0 := by
    intro h0
    have hcoeff0 : q.coeff 0 = 0 := by simp [h0]
    have hsum0 : q.coeff 0 = p.coeff d := by
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single d]
      · simp
      · intro i hi hne
        have hid : i < d := by
          have := Finset.mem_range.mp hi; omega
        have : 0 ≠ 2 * (d - i) := by omega
        simp [this]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hlc : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    exact hlc (hsum0.symm.trans hcoeff0)
  have hq_root : Polynomial.aeval w q = 0 := by
    have hp_eval : ∑ i ∈ Finset.range (d + 1),
        (algebraMap ℚ ℂ (p.coeff i)) * Complex.exp (2 * Complex.I / 3) ^ i = 0 := by
      rw [← hp_root, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    have hmul : w ^ (2 * d) * (∑ i ∈ Finset.range (d + 1),
        (algebraMap ℚ ℂ (p.coeff i)) * Complex.exp (2 * Complex.I / 3) ^ i) = 0 := by
      rw [hp_eval, mul_zero]
    rw [Finset.mul_sum] at hmul
    simp only [q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    convert hmul using 2 with i hi
    have hid : i ≤ d := by have := Finset.mem_range.mp hi; omega
    have hcancel : w ^ (2 * i) * Complex.exp (2 * Complex.I / 3) ^ i = 1 := by
      rw [pow_mul, ← mul_pow, hw_sq_mul, one_pow]
    calc (algebraMap ℚ ℂ (p.coeff i)) * w ^ (2 * (d - i))
        = (algebraMap ℚ ℂ (p.coeff i)) * w ^ (2 * (d - i)) *
            (w ^ (2 * i) * Complex.exp (2 * Complex.I / 3) ^ i) := by rw [hcancel, mul_one]
      _ = w ^ (2 * (d - i) + 2 * i) *
            ((algebraMap ℚ ℂ (p.coeff i)) * Complex.exp (2 * Complex.I / 3) ^ i) := by
          rw [pow_add]; ring
      _ = w ^ (2 * d) *
            ((algebraMap ℚ ℂ (p.coeff i)) * Complex.exp (2 * Complex.I / 3) ^ i) := by
          congr 2; omega
  exact transcendental_exp_neg_I_div_3 ⟨q, hq_ne, hq_root⟩

/-- The `ℚ`-subalgebra of `ℂ` consisting of algebraic (equivalently integral) numbers over `ℚ`. -/
noncomputable def AlgQ : Subalgebra ℚ ℂ :=
  integralClosure ℚ ℂ

lemma isAlgQ_iff (c : ℂ) : c ∈ AlgQ ↔ IsAlgebraic ℚ c := by
  change IsIntegral ℚ c ↔ IsAlgebraic ℚ c
  exact isAlgebraic_iff_isIntegral.symm

lemma isAlgQ_of_int (n : ℤ) : IsAlgebraic ℚ (n : ℂ) := by
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (n : ℚ))

lemma isAlgQ_of_nat (n : ℕ) : IsAlgebraic ℚ (n : ℂ) := by
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (n : ℚ))

lemma isAlgQ_of_rat (q : ℚ) : IsAlgebraic ℚ (q : ℂ) := by
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q)

lemma isAlgQ_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have := congrArg (fun p => Polynomial.coeff p 2) h
    simp [Polynomial.coeff_one] at this
  · simp [sq]

lemma isAlgQ_sqrt_of_nonneg_rat {q : ℚ} (hq : 0 ≤ q) :
    IsAlgebraic ℚ ((Real.sqrt (q : ℝ) : ℝ) : ℂ) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C q, ?_, ?_⟩
  · intro h
    have := congrArg (fun p => Polynomial.coeff p 2) h
    simp at this
  · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast hq)]
    simp

lemma isAlgQ_inv {c : ℂ} (hc : IsAlgebraic ℚ c) : IsAlgebraic ℚ c⁻¹ := by
  by_cases h0 : c = 0
  · subst h0; simp [isAlgebraic_zero]
  · obtain ⟨p, hp_ne, hp_root⟩ := hc
    let d := p.natDegree
    let q : Polynomial ℚ :=
      ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (d - i)
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hcoeff0 : q.coeff 0 = 0 := by simp [hq0]
      have hsum0 : q.coeff 0 = p.coeff d := by
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single d]
        · simp
        · intro i hi hne
          have hid : i < d := by have := Finset.mem_range.mp hi; omega
          simp [show 0 ≠ d - i by omega]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      exact (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) (hsum0.symm.trans hcoeff0)
    have hq_root : Polynomial.aeval c⁻¹ q = 0 := by
      have hp_eval : ∑ i ∈ Finset.range (d + 1),
          (algebraMap ℚ ℂ (p.coeff i)) * c ^ i = 0 := by
        rw [← hp_root, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      have hmul : c⁻¹ ^ d * (∑ i ∈ Finset.range (d + 1),
          (algebraMap ℚ ℂ (p.coeff i)) * c ^ i) = 0 := by rw [hp_eval, mul_zero]
      rw [Finset.mul_sum] at hmul
      simp only [q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      convert hmul using 2 with i hi
      have hid : i ≤ d := by have := Finset.mem_range.mp hi; omega
      have hcancel : c⁻¹ ^ i * c ^ i = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
      calc (algebraMap ℚ ℂ (p.coeff i)) * c⁻¹ ^ (d - i)
          = (algebraMap ℚ ℂ (p.coeff i)) * c⁻¹ ^ (d - i) * (c⁻¹ ^ i * c ^ i) := by
            rw [hcancel, mul_one]
        _ = c⁻¹ ^ (d - i + i) * ((algebraMap ℚ ℂ (p.coeff i)) * c ^ i) := by rw [pow_add]; ring
        _ = c⁻¹ ^ d * ((algebraMap ℚ ℂ (p.coeff i)) * c ^ i) := by congr 2; omega
    exact ⟨q, hq_ne, hq_root⟩

/-- If a nonzero polynomial `g : Polynomial ℂ` has all coefficients algebraic over `ℚ`,
then it cannot vanish at a transcendental number `z₀`. -/
lemma poly_eval_ne_zero_of_isAlgebraic_coeffs {g : Polynomial ℂ} {z₀ : ℂ}
    (hg_ne : g ≠ 0) (hg_alg : ∀ n, IsAlgebraic ℚ (g.coeff n))
    (hz₀ : ¬ IsAlgebraic ℚ z₀) :
    g.eval z₀ ≠ 0 := by
  intro heval
  have hmem : ∀ n, g.coeff n ∈ AlgQ := fun n => (isAlgQ_iff _).mpr (hg_alg n)
  let g' : Polynomial AlgQ :=
    ∑ i ∈ Finset.range (g.natDegree + 1),
      Polynomial.C ⟨g.coeff i, hmem i⟩ * Polynomial.X ^ i
  have hmap : g'.map (AlgQ.val.toRingHom) = g := by
    ext n
    simp only [g', Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hn : n ≤ g.natDegree
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro i hi
        have : n ≠ i := by have := Finset.mem_range.mp hi; omega
        simp [this]
  have hg'_ne : g' ≠ 0 := by
    intro h0; apply hg_ne; rw [← hmap, h0, Polynomial.map_zero]
  have hg'_root : Polynomial.aeval z₀ g' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    change (g'.map AlgQ.val.toRingHom).eval z₀ = 0
    rw [hmap, heval]
  have halg_over : IsAlgebraic AlgQ z₀ := ⟨g', hg'_ne, hg'_root⟩
  have hint_over : IsIntegral AlgQ z₀ := by
    let lc : AlgQ := g'.leadingCoeff
    have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg'_ne
    have hlc_inv_mem : lc.1⁻¹ ∈ AlgQ := (isAlgQ_iff _).mpr (isAlgQ_inv ((isAlgQ_iff _).mp lc.2))
    let lc_inv : AlgQ := ⟨lc.1⁻¹, hlc_inv_mem⟩
    have hmul : lc_inv * lc = 1 := Subtype.ext (inv_mul_cancel₀ fun h0 => hlc_ne (Subtype.ext h0))
    refine ⟨Polynomial.C lc_inv * g', ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul]
      · simp [Polynomial.leadingCoeff_C, lc, hmul]
    · simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have : Polynomial.eval₂ (algebraMap AlgQ ℂ) z₀ g' = 0 := hg'_root
      rw [this, mul_zero]
  have : Algebra.IsIntegral ℚ AlgQ :=
    ⟨fun x => by
      have hx : IsIntegral ℚ x.1 := x.2
      obtain ⟨p, hp_monic, hp_eval⟩ := hx
      refine ⟨p, hp_monic, Subtype.ext ?_⟩
      simpa [Polynomial.eval₂_eq_sum_range] using hp_eval⟩
  have hint : IsIntegral ℚ z₀ := isIntegral_trans (A := AlgQ) z₀ hint_over
  exact hz₀ ((isAlgQ_iff z₀).mp hint)

lemma isAlgQ_div {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul (isAlgQ_inv hb)

lemma isAlgQ_conj {c : ℂ} (hc : IsAlgebraic ℚ c) : IsAlgebraic ℚ (conj c) := by
  obtain ⟨p, hp_ne, hp_root⟩ := hc
  refine ⟨p, hp_ne, ?_⟩
  have h1 : conj (Polynomial.aeval c p) = 0 := by rw [hp_root, map_zero]
  rw [← h1, Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  congr 1
  simp [eq_ratCast]

lemma isAlgQ_exp_pi_div_four :
    IsAlgebraic ℚ (Complex.exp (Complex.I * (Real.pi / 4))) := by
  have heq : Complex.exp (Complex.I * (Real.pi / 4)) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (1 + Complex.I) := by
    rw [show Complex.I * (Real.pi / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    have hsqC : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq
    field_simp [hsqC]
    have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]
      norm_num
    linear_combination (1 + Complex.I) * hhalf
  rw [heq]
  have h1 : IsAlgebraic ℚ (1 : ℂ) := by simpa using isAlgQ_of_int 1
  exact (isAlgQ_inv (by simpa using isAlgQ_sqrt_of_nonneg_rat (by norm_num : (0 : ℚ) ≤ 2))).mul
    (h1.add isAlgQ_I)

lemma isAlgQ_exp_neg_pi_div_four :
    IsAlgebraic ℚ (Complex.exp (-Complex.I * (Real.pi / 4))) := by
  have : Complex.exp (-Complex.I * (Real.pi / 4)) =
      (Complex.exp (Complex.I * (Real.pi / 4)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [this]
  exact isAlgQ_inv isAlgQ_exp_pi_div_four

lemma isAlgQ_poly_add {p q : Polynomial ℂ}
    (hp : ∀ n, IsAlgebraic ℚ (p.coeff n)) (hq : ∀ n, IsAlgebraic ℚ (q.coeff n)) :
    ∀ n, IsAlgebraic ℚ ((p + q).coeff n) := by
  intro n; rw [Polynomial.coeff_add]; exact (hp n).add (hq n)

lemma isAlgQ_poly_sub {p q : Polynomial ℂ}
    (hp : ∀ n, IsAlgebraic ℚ (p.coeff n)) (hq : ∀ n, IsAlgebraic ℚ (q.coeff n)) :
    ∀ n, IsAlgebraic ℚ ((p - q).coeff n) := by
  intro n; rw [Polynomial.coeff_sub]; exact (hp n).sub (hq n)

lemma isAlgQ_poly_neg {p : Polynomial ℂ}
    (hp : ∀ n, IsAlgebraic ℚ (p.coeff n)) :
    ∀ n, IsAlgebraic ℚ ((-p).coeff n) := by
  intro n; rw [Polynomial.coeff_neg]; exact (hp n).neg

lemma isAlgQ_poly_C {c : ℂ} (hc : IsAlgebraic ℚ c) :
    ∀ n, IsAlgebraic ℚ ((Polynomial.C c).coeff n) := by
  intro n
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · exact isAlgebraic_zero

lemma isAlgQ_poly_zero : ∀ n, IsAlgebraic ℚ ((0 : Polynomial ℂ).coeff n) := by
  intro n; simp [isAlgebraic_zero]

lemma isAlgQ_poly_one : ∀ n, IsAlgebraic ℚ ((1 : Polynomial ℂ).coeff n) := by
  simpa using isAlgQ_poly_C (isAlgebraic_one (R := ℚ) (A := ℂ))

lemma isAlgQ_poly_mul {p q : Polynomial ℂ}
    (hp : ∀ n, IsAlgebraic ℚ (p.coeff n)) (hq : ∀ n, IsAlgebraic ℚ (q.coeff n)) :
    ∀ n, IsAlgebraic ℚ ((p * q).coeff n) := by
  intro n
  rw [Polynomial.coeff_mul, ← isAlgQ_iff]
  refine AlgQ.sum_mem fun x _ => AlgQ.mul_mem ?_ ?_
  · exact (isAlgQ_iff _).mpr (hp x.1)
  · exact (isAlgQ_iff _).mpr (hq x.2)

lemma isAlgQ_poly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ)
    (hf : ∀ i ∈ s, ∀ n, IsAlgebraic ℚ ((f i).coeff n)) :
    ∀ n, IsAlgebraic ℚ ((∑ i ∈ s, f i).coeff n) := by
  intro n
  rw [Polynomial.finsetSum_coeff, ← isAlgQ_iff]
  exact AlgQ.sum_mem fun i hi => (isAlgQ_iff _).mpr (hf i hi n)

lemma isAlgQ_poly_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ)
    (hf : ∀ i ∈ s, ∀ n, IsAlgebraic ℚ ((f i).coeff n)) :
    ∀ n, IsAlgebraic ℚ ((∏ i ∈ s, f i).coeff n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlgQ_poly_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isAlgQ_poly_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isAlgQ_poly_derivative {p : Polynomial ℂ}
    (hp : ∀ n, IsAlgebraic ℚ (p.coeff n)) :
    ∀ n, IsAlgebraic ℚ (p.derivative.coeff n) := by
  intro n
  rw [Polynomial.coeff_derivative]
  exact (hp (n + 1)).mul (by simpa [Nat.cast_add, Nat.cast_one] using isAlgQ_of_nat (n + 1))

lemma isAlgQ_poly_eval {p : Polynomial ℂ} {c : ℂ}
    (hp : ∀ n, IsAlgebraic ℚ (p.coeff n)) (hc : IsAlgebraic ℚ c) :
    IsAlgebraic ℚ (p.eval c) := by
  rw [Polynomial.eval_eq_sum_range, ← isAlgQ_iff]
  refine AlgQ.sum_mem fun i _ => AlgQ.mul_mem ?_ ?_
  · exact (isAlgQ_iff _).mpr (hp i)
  · exact AlgQ.pow_mem ((isAlgQ_iff _).mpr hc) i

lemma isAlgQ_matrix_det {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α (Polynomial ℂ))
    (hA : ∀ i j n, IsAlgebraic ℚ ((A i j).coeff n)) :
    ∀ n, IsAlgebraic ℚ (A.det.coeff n) := by
  rw [Matrix.det_apply]
  refine isAlgQ_poly_sum _ _ fun σ _ => ?_
  have hprod := isAlgQ_poly_prod Finset.univ (fun i => A (σ i) i) fun i _ => hA (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · intro n; simpa [h] using hprod n
  · intro n; simpa [h] using (hprod n).neg

/-- For any matrix `M` over `Polynomial ℂ` with algebraic-over-`ℚ` coefficients,
and any algebraic `μ₀ : ℂ`, every coefficient of `M.charpoly.derivative.eval (C μ₀)`
is algebraic over `ℚ`. -/
lemma isAlgQ_charpoly_deriv_eval {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α (Polynomial ℂ)) (μ₀ : ℂ)
    (hM : ∀ i j n, IsAlgebraic ℚ ((M i j).coeff n))
    (hμ₀ : IsAlgebraic ℚ μ₀) :
    ∀ n, IsAlgebraic ℚ ((M.charpoly.derivative.eval (Polynomial.C μ₀)).coeff n) := by
  have hmem : ∀ i j n, (M i j).coeff n ∈ AlgQ := fun i j n => (isAlgQ_iff _).mpr (hM i j n)
  let f : AlgQ →+* ℂ := AlgQ.val.toRingHom
  let liftPoly (p : Polynomial ℂ) (hp : ∀ n, p.coeff n ∈ AlgQ) : Polynomial AlgQ :=
    ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C ⟨p.coeff i, hp i⟩ * Polynomial.X ^ i
  have hlift_map : ∀ p hp, (liftPoly p hp).map f = p := by
    intro p hp; ext n
    simp only [liftPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hn : n ≤ p.natDegree
    · rw [Finset.sum_eq_single n]
      · simp [f]
      · intro i _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro i hi
        have : n ≠ i := by have := Finset.mem_range.mp hi; omega
        simp [this]
  let M' : Matrix α α (Polynomial AlgQ) := fun i j => liftPoly (M i j) (hmem i j)
  have hM'_map : M'.map (Polynomial.mapRingHom f) = M := by
    ext i j n
    change ((liftPoly (M i j) (hmem i j)).map f).coeff n = (M i j).coeff n
    rw [hlift_map]
  let μ₀' : AlgQ := ⟨μ₀, (isAlgQ_iff _).mpr hμ₀⟩
  let g' : Polynomial AlgQ := M'.charpoly.derivative.eval (Polynomial.C μ₀')
  have hg_eq : g'.map f = M.charpoly.derivative.eval (Polynomial.C μ₀) := by
    change (Polynomial.eval (Polynomial.C μ₀') M'.charpoly.derivative).map f = _
    have h1 : (M'.charpoly.derivative.eval (Polynomial.C μ₀')).map f =
        (M'.charpoly.derivative.map (Polynomial.mapRingHom f)).eval
          ((Polynomial.C μ₀').map f) := by
      change (Polynomial.mapRingHom f) (M'.charpoly.derivative.eval (Polynomial.C μ₀')) = _
      have hf_inj : Function.Injective (Polynomial.mapRingHom f) := fun p q hpq =>
        Polynomial.ext fun n => Subtype.val_injective (by
          simpa [f, Polynomial.coeff_map] using congrArg (fun r => r.coeff n) hpq)
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum,
        Polynomial.natDegree_map_eq_of_injective hf_inj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, Polynomial.coeff_map, Polynomial.map_C]
      simp [Polynomial.coe_mapRingHom, Polynomial.map_C]
    rw [h1, ← Polynomial.derivative_map, ← Matrix.charpoly_map, hM'_map]
    simp [μ₀', f]
  intro n
  rw [← hg_eq, Polynomial.coeff_map, ← isAlgQ_iff]
  exact (g'.coeff n).2

/-- Rank-1 projection `|w⟩⟨w|` for a single-qubit state `w`. -/
def proj1 (w : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a c => w a * conj (w c)


end StrictCounterexample
end StrongETHCircuits.Perturbation
