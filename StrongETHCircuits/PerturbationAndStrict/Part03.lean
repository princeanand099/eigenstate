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
import StrongETHCircuits.PerturbationAndStrict.Part02

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.Perturbation
section DimerScars
lemma twoSite_Ubh_action (b h : ℝ) (hb : |b| < Real.pi / 4)
    (hcos : Real.cos h ≠ 0) (r : ℂ) (hT_norm : ‖r‖ ^ 2 = T_param b)
    (hquad : r ^ 2 - Complex.I * (beta_h b h : ℂ) * r - (T_param b : ℂ) = 0) :
    ∀ x y : Fin 2,
      Complex.exp (-Complex.I * (Real.pi / 4) * (zSign x * zSign y)) *
        (∑ p : Fin 2, ∑ q : Fin 2,
          kickGate b x p * kickGate b y q *
            Complex.exp (-Complex.I * (Real.pi / 4) * (zSign p * zSign q)) *
            (fieldGate h).mulVec (qubitFromRatio (-(T_param b : ℂ) / r)) p *
            (fieldGate h).mulVec (qubitFromRatio r) q) =
      Complex.I * (qubitFromRatio (-(T_param b : ℂ) / r) x) * (qubitFromRatio r y) := by
  have hT : 0 < T_param b := T_param_pos hb
  have hT_eq : T_param b = (Real.cos b - Real.sin b) / (Real.cos b + Real.sin b) :=
    T_param_eq_cos_sub_sin hb
  have hcb_pos : 0 < Real.cos b + Real.sin b := by
    have h1 : 0 < Real.pi / 4 - b := by linarith [(abs_lt.mp hb).2]
    have h2 : Real.pi / 4 - b < Real.pi / 2 := by linarith [(abs_lt.mp hb).1]
    have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
    rw [Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at this
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hcb_ne : (Real.cos b + Real.sin b : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hcb_pos
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0] at hquad
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      zero_sub, neg_eq_zero] at hquad
    have : T_param b = 0 := by exact_mod_cast hquad
    linarith
  have hnorm_y : ‖-(T_param b : ℂ) / r‖ ^ 2 = T_param b := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hT),
      div_pow, hT_norm]
    field_simp [ne_of_gt hT]
  -- Now factor out the identical normalization scalar!
  have he_pos : Complex.exp (Complex.I * (↑Real.pi / 4)) =
      (Real.sqrt 2 / 2 : ℂ) + (Real.sqrt 2 / 2 : ℂ) * Complex.I := by
    rw [show Complex.I * (↑Real.pi / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have he_neg : Complex.exp (-Complex.I * (↑Real.pi / 4)) =
      (Real.sqrt 2 / 2 : ℂ) - (Real.sqrt 2 / 2 : ℂ) * Complex.I := by
    rw [show -Complex.I * (↑Real.pi / 4) = (-(Real.pi / 4) : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hD2 : ∀ a b : Fin 2,
      Complex.exp (-Complex.I * (↑Real.pi / 4) * (↑(zSign a) * ↑(zSign b))) =
        if a = b then (Real.sqrt 2 / 2 : ℂ) - (Real.sqrt 2 / 2 : ℂ) * Complex.I
        else (Real.sqrt 2 / 2 : ℂ) + (Real.sqrt 2 / 2 : ℂ) * Complex.I := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [zSign, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_neg]
    · simpa only [neg_mul] using he_neg
    · simpa only [neg_mul, neg_neg] using he_pos
    · simpa only [neg_mul, neg_neg] using he_pos
    · simpa only [neg_mul] using he_neg
  have hsqrt2 : ((Real.sqrt 2 / 2 : ℂ)) ^ 2 = 1 / 2 := by
    have : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    linear_combination this / 4
  have hcos_ne : (Real.cos h : ℂ) ≠ 0 := by exact_mod_cast hcos
  have hbeta_eq : (beta_h b h : ℂ) =
      (Real.sin h / Real.cos h) * (1 - (T_param b : ℂ)) := by
    simp [beta_h, Real.tan_eq_sin_div_cos]
  have hT_c : (T_param b : ℂ) =
      ((Real.cos b : ℂ) - (Real.sin b : ℂ)) / ((Real.cos b : ℂ) + (Real.sin b : ℂ)) := by
    exact_mod_cast hT_eq
  have hq' : r ^ 2 * ((Real.cos b : ℂ) + (Real.sin b : ℂ)) * (Real.cos h : ℂ) -
      Complex.I * (Real.sin h : ℂ) * (2 * (Real.sin b : ℂ)) * r -
      ((Real.cos b : ℂ) - (Real.sin b : ℂ)) * (Real.cos h : ℂ) = 0 := by
    rw [hbeta_eq, hT_c] at hquad
    have hq2 := congrArg (· * (((Real.cos b : ℂ) + (Real.sin b : ℂ)) * (Real.cos h : ℂ))) hquad
    simp only [zero_mul] at hq2
    field_simp [hcb_ne, hcos_ne] at hq2
    linear_combination hq2
  intro x y
  simp only [qubitFromRatio, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    hT_norm, hnorm_y]
  have hscal_pull : ∀ (s1 s2 : ℂ) (a c : Fin 2 → ℂ),
      Complex.exp (-Complex.I * (↑Real.pi / 4) * (↑(zSign x) * ↑(zSign y))) *
        (∑ p : Fin 2, ∑ q : Fin 2,
          kickGate b x p * kickGate b y q *
            Complex.exp (-Complex.I * (↑Real.pi / 4) * (↑(zSign p) * ↑(zSign q))) *
            (s1 * (fieldGate h).mulVec a p) * (s2 * (fieldGate h).mulVec c q)) =
      (s1 * s2) * (Complex.exp (-Complex.I * (↑Real.pi / 4) * (↑(zSign x) * ↑(zSign y))) *
        (∑ p : Fin 2, ∑ q : Fin 2,
          kickGate b x p * kickGate b y q *
            Complex.exp (-Complex.I * (↑Real.pi / 4) * (↑(zSign p) * ↑(zSign q))) *
            (fieldGate h).mulVec a p * (fieldGate h).mulVec c q)) := by
    intro s1 s2 a c
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hscal_pull]
  suffices hcore :
      Complex.exp (-Complex.I * (↑Real.pi / 4) * (↑(zSign x) * ↑(zSign y))) *
        (∑ p : Fin 2, ∑ q : Fin 2,
          kickGate b x p * kickGate b y q *
            Complex.exp (-Complex.I * (↑Real.pi / 4) * (↑(zSign p) * ↑(zSign q))) *
            (fieldGate h).mulVec ![-(T_param b : ℂ) / r + 1, -(T_param b : ℂ) / r - 1] p *
            (fieldGate h).mulVec ![r + 1, r - 1] q) =
      Complex.I * (![-(T_param b : ℂ) / r + 1, -(T_param b : ℂ) / r - 1] x) *
        (![r + 1, r - 1] y) by
    rw [hcore]; ring
  have hre : r ^ 2 = (Complex.I * (Real.sin h : ℂ) * (2 * (Real.sin b : ℂ)) * r +
      ((Real.cos b : ℂ) - (Real.sin b : ℂ)) * (Real.cos h : ℂ)) /
      (((Real.cos b : ℂ) + (Real.sin b : ℂ)) * (Real.cos h : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero hcb_ne hcos_ne)]; linear_combination hq'
  have hcosb_sq : (Real.cos b : ℂ) ^ 2 + (Real.sin b : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq b] : Real.cos b ^ 2 + Real.sin b ^ 2 = 1)
  have hcosh_sq : (Real.cos h : ℂ) ^ 2 + (Real.sin h : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq h] : Real.cos h ^ 2 + Real.sin h ^ 2 = 1)
  have hsqrt2' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp_rw [hD2]
  fin_cases x <;> fin_cases y <;>
    (simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, kickGate, fieldGate,
      pauliI, pauliX, pauliZ, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      mul_one, mul_neg, mul_zero, hT_c]
     field_simp [hr_ne, hcb_ne]
     ring_nf
     simp only [Complex.I_sq, Complex.I_pow_three, hsqrt2']
     rw [hre]
     field_simp [hcb_ne, hcos_ne]
     ring_nf
     have hsb2 : (Real.sin b : ℂ) ^ 2 = 1 - (Real.cos b : ℂ) ^ 2 := by linear_combination hcosb_sq
     have hsh2 : (Real.sin h : ℂ) ^ 2 = 1 - (Real.cos h : ℂ) ^ 2 := by linear_combination hcosh_sq
     have hsb3 : (Real.sin b : ℂ) ^ 3 = (Real.sin b : ℂ) * (1 - (Real.cos b : ℂ) ^ 2) := by
       rw [pow_succ, hsb2]; ring
     have hsb4 : (Real.sin b : ℂ) ^ 4 = (1 - (Real.cos b : ℂ) ^ 2) ^ 2 := by
       rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsb2]
     have hsh3 : (Real.sin h : ℂ) ^ 3 = (Real.sin h : ℂ) * (1 - (Real.cos h : ℂ) ^ 2) := by
       rw [pow_succ, hsh2]; ring
     have hI4 : Complex.I ^ 4 = 1 := by
       rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num
     have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4, one_mul]
     have hI6 : Complex.I ^ 6 = -1 := by rw [pow_succ, hI5, ← sq, Complex.I_sq]
     have hI7 : Complex.I ^ 7 = -Complex.I := by rw [pow_succ, hI6, neg_one_mul]
     simp only [Complex.I_sq, hI4, hI5, hI6, hI7, hsb4, hsb3, hsb2, hsh3, hsh2]
     ring)

lemma isingPhase_mul_conj_local (a b : Fin 2) :
    Complex.exp (Complex.I * (Real.pi / 4) * (zSign a * zSign b)) *
      Complex.exp (-Complex.I * (Real.pi / 4) * (zSign a * zSign b)) = 1 := by
  rw [← Complex.exp_add]
  have : Complex.I * (↑Real.pi / 4) * (↑(zSign a) * ↑(zSign b)) +
      -Complex.I * (↑Real.pi / 4) * (↑(zSign a) * ↑(zSign b)) = 0 := by ring
  rw [this, Complex.exp_zero]

lemma isingPhase_conj_mul_local (a b : Fin 2) :
    Complex.exp (-Complex.I * (Real.pi / 4) * (zSign a * zSign b)) *
      Complex.exp (Complex.I * (Real.pi / 4) * (zSign a * zSign b)) = 1 := by
  rw [mul_comm]; exact isingPhase_mul_conj_local a b

lemma prod_isingPhase_split_local {L : ℕ} (hEven : Even L) (s : Config L) :
    ∏ j : Fin L, Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j)))) =
      (∏ m : Fin (L / 2),
        Complex.exp (-Complex.I * (Real.pi / 4) *
          (zSign (s ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩) *
           zSign (s ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)))) *
      (∏ m : Fin (L / 2),
        Complex.exp (-Complex.I * (Real.pi / 4) *
          (zSign (s ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩) *
           zSign (s (nextSite L ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩))))) := by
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
  have := (Fintype.prod_equiv e
    (fun x => Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s (e x)) * zSign (s (nextSite L (e x))))))
    (fun j => Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j)))))
    (fun _ => rfl)).symm
  rw [this, Fintype.prod_sum_type]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  dsimp [e]
  have hnx : nextSite L ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩ =
      ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩ := by
    apply Fin.ext; dsimp [nextSite]
    exact Nat.mod_eq_of_lt (by obtain ⟨k, hk⟩ := hEven; omega)
  rw [hnx]

lemma isingDLayer_mulVec_local (L : ℕ) (ψ : Config L → ℂ) (s : Config L) :
    (isingDLayer L).mulVec ψ s =
      (∏ j : Fin L, Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j))))) * ψ s := by
  simp only [Matrix.mulVec, dotProduct, isingDLayer,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma dimerEvenState_step {L : ℕ} (hL : 4 ≤ L) (hEven : Even L) (b h : ℝ)
    (u v a c : Fin 2 → ℂ) (γ : ℂ)
    (htwo : ∀ x y : Fin 2,
      Complex.exp (-Complex.I * (Real.pi / 4) * (zSign x * zSign y)) *
        (∑ p : Fin 2, ∑ q : Fin 2,
          kickGate b x p * kickGate b y q *
            Complex.exp (-Complex.I * (Real.pi / 4) * (zSign p * zSign q)) *
            (fieldGate h).mulVec v p * (fieldGate h).mulVec u q) =
      γ * a x * c y) :
    (circuitUbh L b h).mulVec (dimerEvenState L u v) =
      (γ ^ (L / 2)) • (shiftOp L).mulVec (dimerEvenState L a c) := by
  have hK : 0 < L / 2 := by omega
  let prevM : Fin (L / 2) → Fin L := fun m => ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩
  let oddPairEquiv : Config L ≃ (Fin (L / 2) → Fin 2 × Fin 2) :=
    (shiftConfigEquiv L).trans (configPairEquiv' hEven)
  -- Action of fieldGate layer on dimerEvenState
  have hF : (tensorPow L (fieldGate h)).mulVec (dimerEvenState L u v) =
      dimerEvenState L ((fieldGate h).mulVec u) ((fieldGate h).mulVec v) := by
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
      rw [this, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]; rfl
    have hFmul : ∀ (w : Fin 2 → ℂ) (x : Fin 2),
        fieldGate h x x * w x = (fieldGate h).mulVec w x := by
      intro w x; fin_cases x <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fieldGate, pauliI, pauliZ]
    rw [hFprod]; simp only [dimerEvenState, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
    simp only [hm, dite_true, dimerVec]
    have h1 := hFmul u (s ⟨2 * m.val, by omega⟩)
    have h2 := hFmul v (s ⟨2 * m.val + 1, hm⟩)
    calc fieldGate h (s ⟨2 * m.val, by omega⟩) (s ⟨2 * m.val, by omega⟩) *
            fieldGate h (s ⟨2 * m.val + 1, hm⟩) (s ⟨2 * m.val + 1, hm⟩) *
            (Complex.exp (Complex.I * (Real.pi / 4) *
                (zSign (s ⟨2 * m.val, by omega⟩) * zSign (s ⟨2 * m.val + 1, hm⟩))) *
              u (s ⟨2 * m.val, by omega⟩) * v (s ⟨2 * m.val + 1, hm⟩))
        = Complex.exp (Complex.I * (Real.pi / 4) *
              (zSign (s ⟨2 * m.val, by omega⟩) * zSign (s ⟨2 * m.val + 1, hm⟩))) *
            (fieldGate h (s ⟨2 * m.val, by omega⟩) (s ⟨2 * m.val, by omega⟩) *
              u (s ⟨2 * m.val, by omega⟩)) *
            (fieldGate h (s ⟨2 * m.val + 1, hm⟩) (s ⟨2 * m.val + 1, hm⟩) *
              v (s ⟨2 * m.val + 1, hm⟩)) := by ring
      _ = _ := by rw [h1, h2]
  -- Action of isingDLayer
  have hDF : (isingDLayer L).mulVec
      (dimerEvenState L ((fieldGate h).mulVec u) ((fieldGate h).mulVec v)) =
      fun r => ∏ m : Fin (L / 2),
        Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (r (prevM m)) * zSign (r (nextSite L (prevM m))))) *
        (fieldGate h).mulVec v (r (prevM m)) *
        (fieldGate h).mulVec u (r (nextSite L (prevM m))) := by
    funext r
    rw [isingDLayer_mulVec_local, prod_isingPhase_split_local hEven r]
    simp only [dimerEvenState]
    have hcancel : (∏ m : Fin (L / 2),
          Complex.exp (-Complex.I * (Real.pi / 4) *
            (zSign (r ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩) *
             zSign (r ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)))) *
        (∏ m : Fin (L / 2),
          if hm : 2 * m.val + 1 < L then
            dimerVec ((fieldGate h).mulVec u) ((fieldGate h).mulVec v)
              (r ⟨2 * m.val, by omega⟩) (r ⟨2 * m.val + 1, hm⟩)
          else 1) =
        ∏ m : Fin (L / 2),
          (fieldGate h).mulVec u (r ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩) *
          (fieldGate h).mulVec v (r ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
      simp only [hm, dite_true, dimerVec]
      rw [← mul_assoc, ← mul_assoc, isingPhase_conj_mul_local, one_mul]
    rw [mul_comm (∏ m, _), mul_assoc, hcancel]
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
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct, shiftOp_mulVec]
  simp only [dimerEvenState]
  have hS_prod : ∏ m : Fin (L / 2),
      (if hm : 2 * m.val + 1 < L then
        dimerVec a c (shiftConfig L s ⟨2 * m.val, by omega⟩) (shiftConfig L s ⟨2 * m.val + 1, hm⟩)
      else 1) =
      ∏ m : Fin (L / 2), dimerVec a c (s (prevM m)) (s (nextSite L (prevM m))) := by
    refine Finset.prod_congr rfl fun m _ => ?_
    have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
    simp only [hm, dite_true, shiftConfig, prevM]
    have h1 : nextSite L ⟨2 * m.val, by omega⟩ = ⟨2 * m.val + 1, hm⟩ := by
      apply Fin.ext; dsimp [nextSite]; exact Nat.mod_eq_of_lt hm
    rw [h1]
  rw [hS_prod]
  have hL_eq : ∑ r : Config L, tensorPow L (kickGate b) s r *
        ∏ m : Fin (L / 2),
          Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (r (prevM m)) * zSign (r (nextSite L (prevM m))))) *
          (fieldGate h).mulVec v (r (prevM m)) *
          (fieldGate h).mulVec u (r (nextSite L (prevM m))) =
      ∏ m : Fin (L / 2),
        ∑ p : Fin 2 × Fin 2,
          kickGate b (s (prevM m)) p.1 *
          kickGate b (s (nextSite L (prevM m))) p.2 *
          Complex.exp (-Complex.I * (Real.pi / 4) * (zSign p.1 * zSign p.2)) *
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
          | inl m => dsimp [prevM]; simp [show (2 * m.val + 1) / 2 = m.val by omega]
          | inr m =>
              dsimp [prevM, nextSite]; obtain ⟨k, hk⟩ := hEven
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
      intro r; simp only [tensorPow]
      have := (Fintype.prod_equiv e (fun x => kickGate b (s (e x)) (r (e x)))
        (fun j => kickGate b (s j) (r j)) (fun _ => rfl)).symm
      rw [this, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]; rfl
    simp_rw [hKprod, ← Finset.prod_mul_distrib]
    have hpair : ∀ (r : Config L) (m : Fin (L / 2)),
        (oddPairEquiv r m).1 = r (prevM m) ∧
        (oddPairEquiv r m).2 = r (nextSite L (prevM m)) := by
      intro r m; constructor
      · dsimp [oddPairEquiv, configPairEquiv', shiftConfigEquiv, shiftConfig, prevM]
        congr 1; apply Fin.ext; dsimp [nextSite]
        exact Nat.mod_eq_of_lt (by obtain ⟨k, hk⟩ := hEven; omega)
      · dsimp [oddPairEquiv, configPairEquiv', shiftConfigEquiv, shiftConfig, prevM]
    have hrw := (Equiv.sum_comp oddPairEquiv.symm (fun r =>
        ∏ m : Fin (L / 2),
          kickGate b (s (prevM m)) (r (prevM m)) *
          kickGate b (s (nextSite L (prevM m))) (r (nextSite L (prevM m))) *
          (Complex.exp (-Complex.I * (Real.pi / 4) *
              (zSign (r (prevM m)) * zSign (r (nextSite L (prevM m))))) *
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
      Complex.exp (-Complex.I * (Real.pi / 4) * (zSign p.1 * zSign p.2)) *
      (fieldGate h).mulVec v p.1 *
      (fieldGate h).mulVec u p.2)]
    refine Finset.sum_congr rfl fun q _ =>
      Finset.prod_congr rfl fun m _ => by ring
  rw [hL_eq]
  have hRHS_eq : γ ^ (L / 2) *
      ∏ m : Fin (L / 2), dimerVec a c (s (prevM m)) (s (nextSite L (prevM m))) =
      ∏ m : Fin (L / 2), γ * dimerVec a c (s (prevM m)) (s (nextSite L (prevM m))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hRHS_eq]
  refine Finset.prod_congr rfl fun m _ => ?_
  have hstep := htwo (s (prevM m)) (s (nextSite L (prevM m)))
  rw [Fintype.sum_prod_type]
  have hc := congr_arg
    (fun z => Complex.exp (Complex.I * (Real.pi / 4) *
      (zSign (s (prevM m)) * zSign (s (nextSite L (prevM m))))) * z) hstep
  have hcancel' :
      Complex.exp (Complex.I * (Real.pi / 4) *
        (zSign (s (prevM m)) * zSign (s (nextSite L (prevM m))))) *
      (Complex.exp (-Complex.I * (Real.pi / 4) *
        (zSign (s (prevM m)) * zSign (s (nextSite L (prevM m))))) *
        ∑ p : Fin 2, ∑ q : Fin 2,
          kickGate b (s (prevM m)) p * kickGate b (s (nextSite L (prevM m))) q *
            Complex.exp (-Complex.I * (Real.pi / 4) * (zSign p * zSign q)) *
            (fieldGate h).mulVec v p * (fieldGate h).mulVec u q) =
      ∑ p : Fin 2, ∑ q : Fin 2,
        kickGate b (s (prevM m)) p * kickGate b (s (nextSite L (prevM m))) q *
          Complex.exp (-Complex.I * (Real.pi / 4) * (zSign p * zSign q)) *
          (fieldGate h).mulVec v p * (fieldGate h).mulVec u q := by
    rw [← mul_assoc, isingPhase_mul_conj_local, one_mul]
  rw [hcancel'] at hc
  simp only [dimerVec]
  calc ∑ p : Fin 2, ∑ q : Fin 2,
          kickGate b (s (prevM m)) p * kickGate b (s (nextSite L (prevM m))) q *
          Complex.exp (-Complex.I * (Real.pi / 4) * (zSign p * zSign q)) *
          (fieldGate h).mulVec v p * (fieldGate h).mulVec u q
      = Complex.exp (Complex.I * (Real.pi / 4) *
            (zSign (s (prevM m)) * zSign (s (nextSite L (prevM m))))) * γ *
          a (s (prevM m)) * c (s (nextSite L (prevM m))) := by
        simpa only [mul_assoc] using hc
    _ = γ * (Complex.exp (Complex.I * (Real.pi / 4) *
            (zSign (s (prevM m)) * zSign (s (nextSite L (prevM m))))) *
          a (s (prevM m)) * c (s (nextSite L (prevM m)))) := by ring

lemma dimerEvenState_odd_ZZ {L : ℕ} (hL : 4 ≤ L) (hEven : Even L)
    (u v : Fin 2 → ℂ) (hu : vecNormSq1 u = 1) (hv : vecNormSq1 v = 1) :
    expectVal (dimerEvenState L u v)
      (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨1, by omega⟩ (nextSite L ⟨1, by omega⟩)) =
    expectVal1 v pauliZ * expectVal1 u pauliZ := by
  have hK : 2 ≤ L / 2 := by omega
  let m0 : Fin (L / 2) := ⟨0, by omega⟩
  let m1 : Fin (L / 2) := ⟨1, by omega⟩
  have hm01 : m0 ≠ m1 := by intro h; have := congrArg Fin.val h; simp [m0, m1] at this
  have hnx1 : nextSite L ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    apply Fin.ext; dsimp [nextSite]; exact Nat.mod_eq_of_lt (by omega)
  have hdiag : ∀ s : Config L,
      (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨1, by omega⟩ (nextSite L ⟨1, by omega⟩)).mulVec
        (dimerEvenState L u v) s =
      ((zSign (s ⟨1, by omega⟩) * zSign (s (nextSite L ⟨1, by omega⟩)) : ℝ) : ℂ) *
        dimerEvenState L u v s := by
    intro s
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s]
    · simp only [embedTwoSite, twoSiteKron, implies_true, ↓reduceIte]
      have h0 : pauliZ (s ⟨1, by omega⟩) (s ⟨1, by omega⟩) = (zSign (s ⟨1, by omega⟩) : ℂ) := by
        generalize s ⟨1, by omega⟩ = a; fin_cases a <;> simp [pauliZ, zSign]
      have h1 : pauliZ (s (nextSite L ⟨1, by omega⟩)) (s (nextSite L ⟨1, by omega⟩)) =
          (zSign (s (nextSite L ⟨1, by omega⟩)) : ℂ) := by
        generalize s (nextSite L ⟨1, by omega⟩) = a; fin_cases a <;> simp [pauliZ, zSign]
      rw [h0, h1, Complex.ofReal_mul]
    · intro r _ hr
      simp only [embedTwoSite, twoSiteKron]
      split_ifs with hrest
      · have hne : s ⟨1, by omega⟩ ≠ r ⟨1, by omega⟩ ∨
            s (nextSite L ⟨1, by omega⟩) ≠ r (nextSite L ⟨1, by omega⟩) := by
          by_contra hall; push Not at hall; apply hr; funext j
          by_cases hj0 : j = ⟨1, by omega⟩
          · subst hj0; exact hall.1.symm
          · by_cases hj1 : j = nextSite L ⟨1, by omega⟩
            · subst hj1; exact hall.2.symm
            · exact (hrest j hj0 hj1).symm
        rcases hne with h0 | h1
        · have : pauliZ (s ⟨1, by omega⟩) (r ⟨1, by omega⟩) = 0 := by
            generalize s ⟨1, by omega⟩ = a at h0 ⊢; generalize r ⟨1, by omega⟩ = b at h0 ⊢
            fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
          rw [this, zero_mul, zero_mul]
        · have : pauliZ (s (nextSite L ⟨1, by omega⟩)) (r (nextSite L ⟨1, by omega⟩)) = 0 := by
            generalize s (nextSite L ⟨1, by omega⟩) = a at h1 ⊢
            generalize r (nextSite L ⟨1, by omega⟩) = b at h1 ⊢
            fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
          rw [this, mul_zero, zero_mul]
      · rw [zero_mul]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hsum_eq : expectVal (dimerEvenState L u v)
        (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨1, by omega⟩ (nextSite L ⟨1, by omega⟩)) =
      ∑ s : Config L, conj (dimerEvenState L u v s) *
        (((zSign (s ⟨1, by omega⟩) * zSign (s (nextSite L ⟨1, by omega⟩)) : ℝ) : ℂ) *
          dimerEvenState L u v s) := by
    unfold expectVal
    exact Finset.sum_congr rfl fun s _ => by rw [hdiag]
  rw [hsum_eq]
  have hterm : ∀ s : Config L,
      conj (dimerEvenState L u v s) *
        (((zSign (s ⟨1, by omega⟩) * zSign (s (nextSite L ⟨1, by omega⟩)) : ℝ) : ℂ) *
          dimerEvenState L u v s) =
      (zSign (configPairEquiv' hEven s m0).2 : ℂ) * (zSign (configPairEquiv' hEven s m1).1 : ℂ) *
        ∏ m : Fin (L / 2), ((‖dimerVec u v (configPairEquiv' hEven s m).1
          (configPairEquiv' hEven s m).2‖ ^ 2 : ℝ) : ℂ) := by
    intro s
    have hmul : conj (dimerEvenState L u v s) *
          (((zSign (s ⟨1, by omega⟩) * zSign (s (nextSite L ⟨1, by omega⟩)) : ℝ) : ℂ) *
            dimerEvenState L u v s) =
        ((zSign (s ⟨1, by omega⟩) * zSign (s (nextSite L ⟨1, by omega⟩)) : ℝ) : ℂ) *
          ((‖dimerEvenState L u v s‖ ^ 2 : ℝ) : ℂ) := by
      have : conj (dimerEvenState L u v s) * dimerEvenState L u v s =
          ((‖dimerEvenState L u v s‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      linear_combination ((zSign (s ⟨1, by omega⟩) * zSign (s (nextSite L ⟨1, by omega⟩)) : ℝ) : ℂ) * this
    rw [hmul, hnx1, Complex.ofReal_mul]
    congr 1
    simp only [dimerEvenState, norm_prod, ← Finset.prod_pow, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
    simp only [hm, dite_true, configPairEquiv']
    rfl
  simp_rw [hterm]
  rw [Equiv.sum_comp (configPairEquiv' hEven) (fun p : Fin (L / 2) → Fin 2 × Fin 2 =>
    (zSign (p m0).2 : ℂ) * (zSign (p m1).1 : ℂ) *
      ∏ m : Fin (L / 2), ((‖dimerVec u v (p m).1 (p m).2‖ ^ 2 : ℝ) : ℂ))]
  have hfac : ∀ p : Fin (L / 2) → Fin 2 × Fin 2,
      (zSign (p m0).2 : ℂ) * (zSign (p m1).1 : ℂ) *
        ∏ m : Fin (L / 2), ((‖dimerVec u v (p m).1 (p m).2‖ ^ 2 : ℝ) : ℂ) =
      ∏ m : Fin (L / 2),
        (if m = m0 then (zSign (p m).2 : ℂ) else if m = m1 then (zSign (p m).1 : ℂ) else 1) *
          ((‖dimerVec u v (p m).1 (p m).2‖ ^ 2 : ℝ) : ℂ) := by
    intro p; rw [Finset.prod_mul_distrib]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m0),
        ← Finset.mul_prod_erase (Finset.univ.erase m0) _ (Finset.mem_erase.mpr ⟨hm01.symm, Finset.mem_univ m1⟩)]
    have hrest : ∏ m ∈ (Finset.univ.erase m0).erase m1,
        (if m = m0 then (zSign (p m).2 : ℂ) else if m = m1 then (zSign (p m).1 : ℂ) else 1) = 1 :=
      Finset.prod_eq_one fun m hm => by
        simp only [Finset.mem_erase] at hm
        simp [hm.1, hm.2.1]
    rw [hrest, mul_one]; simp [hm01.symm]
  rw [Finset.sum_congr rfl fun p _ => hfac p]
  rw [(Fintype.prod_sum fun (m : Fin (L / 2)) (q : Fin 2 × Fin 2) =>
      (if m = m0 then (zSign q.2 : ℂ) else if m = m1 then (zSign q.1 : ℂ) else 1) *
        ((‖dimerVec u v q.1 q.2‖ ^ 2 : ℝ) : ℂ)).symm]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m0),
      ← Finset.mul_prod_erase (Finset.univ.erase m0) _ (Finset.mem_erase.mpr ⟨hm01.symm, Finset.mem_univ m1⟩)]
  have hrest : ∏ m ∈ (Finset.univ.erase m0).erase m1,
      ∑ q : Fin 2 × Fin 2,
        (if m = m0 then (zSign q.2 : ℂ) else if m = m1 then (zSign q.1 : ℂ) else 1) *
          ((‖dimerVec u v q.1 q.2‖ ^ 2 : ℝ) : ℂ) = 1 :=
    Finset.prod_eq_one fun m hm => by
      simp only [Finset.mem_erase] at hm
      simp only [hm.1, hm.2.1, ↓reduceIte, one_mul]
      exact_mod_cast dimerVec_sum_normSq u v hu hv
  rw [hrest, mul_one]
  have hsum_m0 : ∑ q : Fin 2 × Fin 2,
      (zSign q.2 : ℂ) * ((‖dimerVec u v q.1 q.2‖ ^ 2 : ℝ) : ℂ) = expectVal1 v pauliZ := by
    simp only [Fintype.sum_prod_type, dimerVec_norm_sq, Complex.ofReal_mul]
    simp only [expectVal1, pauliZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zSign,
      zero_mul, add_zero, zero_add, mul_neg, neg_mul, one_mul,
      Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    have hv0 : conj (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hv1 : conj (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hu' : ((‖u 0‖ ^ 2 : ℝ) : ℂ) + ((‖u 1‖ ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by simpa [vecNormSq1] using hu)
    rw [hv0, hv1]; push_cast at hu' ⊢
    linear_combination (((‖v 0‖ : ℂ) ^ 2) - ((‖v 1‖ : ℂ) ^ 2)) * hu'
  have hsum_m1 : ∑ q : Fin 2 × Fin 2,
      (zSign q.1 : ℂ) * ((‖dimerVec u v q.1 q.2‖ ^ 2 : ℝ) : ℂ) = expectVal1 u pauliZ := by
    simp only [Fintype.sum_prod_type, dimerVec_norm_sq, Complex.ofReal_mul]
    simp only [expectVal1, pauliZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zSign,
      zero_mul, add_zero, zero_add, mul_neg, neg_mul, one_mul,
      Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    have hu0 : conj (u 0) * u 0 = ((‖u 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hu1 : conj (u 1) * u 1 = ((‖u 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hv' : ((‖v 0‖ ^ 2 : ℝ) : ℂ) + ((‖v 1‖ ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by simpa [vecNormSq1] using hv)
    rw [hu0, hu1]; push_cast at hv' ⊢
    linear_combination (((‖u 0‖ : ℂ) ^ 2) - ((‖u 1‖ : ℂ) ^ 2)) * hv'
  simp only [↓reduceIte, hm01.symm, hsum_m0, hsum_m1]

lemma expectVal_shift_conj {L : ℕ} (O : QubitOp L) (ψ : Config L → ℂ) :
    expectVal ((shiftOp L).mulVec ψ) O =
      expectVal ψ ((shiftOp L)ᴴ * O * shiftOp L) := by
  simp only [expectVal, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have h := innerProd_mulVec_conjTranspose' (shiftOp L)ᴴ ψ (O.mulVec ((shiftOp L).mulVec ψ))
  simpa only [Matrix.conjTranspose_conjTranspose] using h.symm

lemma shiftOp_conj_embedTwoSite_ZZ_adj {L : ℕ} (j : Fin L) :
    (shiftOp L)ᴴ * embedTwoSite L (twoSiteKron pauliZ pauliZ) (nextSite L j) (nextSite L (nextSite L j)) *
        shiftOp L =
      embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j) := by
  rw [← shiftOp_conj_embedTwoSite_ZZ j]
  simp only [Matrix.mul_assoc]
  rw [shiftOp_unitary L, Matrix.mul_one, ← Matrix.mul_assoc, shiftOp_unitary L, Matrix.one_mul]

lemma expectVal_ZZ_shift_sq {L : ℕ} (hL : 4 ≤ L) (hEven : Even L)
    (u v : Fin 2 → ℂ) (j : Fin L) :
    expectVal (dimerEvenState L u v)
      (embedTwoSite L (twoSiteKron pauliZ pauliZ) (nextSite L (nextSite L j))
        (nextSite L (nextSite L (nextSite L j)))) =
    expectVal (dimerEvenState L u v)
      (embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j)) := by
  have h1 := expectVal_shift_conj
    (embedTwoSite L (twoSiteKron pauliZ pauliZ) (nextSite L (nextSite L j))
      (nextSite L (nextSite L (nextSite L j))))
    ((shiftOp L).mulVec (dimerEvenState L u v))
  rw [Matrix.mulVec_mulVec, shiftOp_sq_dimerEvenState hL hEven u v] at h1
  rw [shiftOp_conj_embedTwoSite_ZZ_adj (nextSite L j)] at h1
  have h2 := expectVal_shift_conj
    (embedTwoSite L (twoSiteKron pauliZ pauliZ) (nextSite L j) (nextSite L (nextSite L j)))
    (dimerEvenState L u v)
  rw [shiftOp_conj_embedTwoSite_ZZ_adj j] at h2
  rw [h1, h2]

lemma expectVal_H1_dimerEvenState {L : ℕ} (hL : 4 ≤ L) (hEven : Even L)
    (u v : Fin 2 → ℂ) (hu : vecNormSq1 u = 1) (hv : vecNormSq1 v = 1) :
    expectVal (dimerEvenState L u v) (H1Op L) =
      (L : ℂ) * (expectVal1 u pauliZ * expectVal1 v pauliZ) := by
  have hev : ∀ m : ℕ, (hm : 2 * m + 1 < L) →
      expectVal (dimerEvenState L u v)
        (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨2 * m, by omega⟩
          (nextSite L ⟨2 * m, by omega⟩)) =
      expectVal1 u pauliZ * expectVal1 v pauliZ := by
    intro m; induction m with
    | zero =>
        intro _
        have hnx0 : nextSite L ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
          apply Fin.ext; dsimp [nextSite]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx0]; exact expectVal_Z0Z1_dimerEvenState hL hEven u v hu hv
    | succ m ih =>
        intro hm
        have hnx1 : nextSite L (nextSite L ⟨2 * m, by omega⟩) = ⟨2 * (m + 1), by omega⟩ := by
          apply Fin.ext; dsimp [nextSite]
          rw [Nat.mod_eq_of_lt (by omega : 2 * m + 1 < L),
              Nat.mod_eq_of_lt (by omega : 2 * m + 1 + 1 < L)]
          omega
        rw [← hnx1, expectVal_ZZ_shift_sq hL hEven u v]
        exact ih (by omega)
  have hod : ∀ m : ℕ, (hm : 2 * m + 1 < L) →
      expectVal (dimerEvenState L u v)
        (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨2 * m + 1, hm⟩
          (nextSite L ⟨2 * m + 1, hm⟩)) =
      expectVal1 u pauliZ * expectVal1 v pauliZ := by
    intro m; induction m with
    | zero =>
        intro _
        rw [dimerEvenState_odd_ZZ hL hEven u v hu hv, mul_comm]
    | succ m ih =>
        intro hm
        have hnx1 : nextSite L (nextSite L ⟨2 * m + 1, by omega⟩) = ⟨2 * (m + 1) + 1, hm⟩ := by
          apply Fin.ext; dsimp [nextSite]
          rw [Nat.mod_eq_of_lt (by omega : 2 * m + 1 + 1 < L),
              Nat.mod_eq_of_lt (by omega : 2 * m + 1 + 1 + 1 < L)]
          omega
        rw [← hnx1, expectVal_ZZ_shift_sq hL hEven u v]
        exact ih (by omega)
  simp only [expectVal, H1Op, Matrix.sum_mulVec, innerProd_sum_right']
  have hall : ∀ j : Fin L,
      innerProd (dimerEvenState L u v)
        ((embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j)).mulVec (dimerEvenState L u v)) =
      expectVal1 u pauliZ * expectVal1 v pauliZ := by
    intro j
    by_cases hj : j.val % 2 = 0
    · have heq : j = ⟨2 * (j.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hev (j.val / 2) (by obtain ⟨k, hk⟩ := hEven; omega)
    · have heq : j = ⟨2 * (j.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hod (j.val / 2) (by omega)
  simp_rw [hall, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

lemma shiftOp_comm_H1Op {L : ℕ} (_hL : 4 ≤ L) :
    (shiftOp L)ᴴ * H1Op L * shiftOp L = H1Op L := by
  simp only [H1Op, Matrix.mul_sum, Matrix.sum_mul]
  rw [← Equiv.sum_comp (nextSiteEquiv L)
    (fun j => (shiftOp L)ᴴ * embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j) * shiftOp L)]
  refine Finset.sum_congr rfl fun j _ => shiftOp_conj_embedTwoSite_ZZ_adj j


end DimerScars
end StrongETHCircuits.Perturbation
