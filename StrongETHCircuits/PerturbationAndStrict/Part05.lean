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
import StrongETHCircuits.PerturbationAndStrict.Part04

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.Perturbation
section StrictCounterexample
/-- Single-qubit rotation matrix identity:
`exp (i φ) • rotGate φ (blochVec w) = |w⟩⟨w| + exp (2 i φ) • (I - |w⟩⟨w|)` for normalized `w`. -/
lemma exp_smul_rotGate_eq_proj {w : Fin 2 → ℂ} (hw : vecNormSq1 w = 1) (φ : ℝ) :
    Complex.exp (Complex.I * φ) • rotGate φ (blochVec w) =
      proj1 w + Complex.exp (2 * Complex.I * φ) • (1 - proj1 w) := by
  have hnorm : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by
    rw [← Fin.sum_univ_two (fun a => ‖w a‖ ^ 2), ← vecNormSq1_eq_sum]; exact hw
  have h00 : conj (w 0) * w 0 = ((‖w 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h11 : conj (w 1) * w 1 = ((‖w 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h00' : w 0 * conj (w 0) = ((‖w 0‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, h00]
  have h11' : w 1 * conj (w 1) = ((‖w 1‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, h11]
  have hbx : (blochVec w).1 = 2 * (conj (w 0) * w 1).re := by
    simp only [blochVec, expectVal1, pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_mul, zero_add, add_zero, Complex.add_re]
    have : conj (w 1) * w 0 = conj (conj (w 0) * w 1) := by simp [mul_comm]
    rw [this, Complex.conj_re]; ring
  have hby : (blochVec w).2.1 = 2 * (conj (w 0) * w 1).im := by
    simp only [blochVec, expectVal1, pauliY, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero, zero_add, Complex.add_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hbz : (blochVec w).2.2 = ‖w 0‖ ^ 2 - ‖w 1‖ ^ 2 := by
    simp only [blochVec, expectVal1, pauliZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_mul, neg_one_mul, add_zero, zero_add, mul_neg, h00, h11,
      Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    ring
  have hexp1 : Complex.exp (Complex.I * φ) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [show Complex.I * φ = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp2 : Complex.exp (2 * Complex.I * φ) =
      (Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2 +
        2 * (Real.cos φ : ℂ) * (Real.sin φ : ℂ) * Complex.I := by
    have : 2 * Complex.I * φ = Complex.I * φ + Complex.I * φ := by ring
    rw [this, Complex.exp_add, hexp1]; ring_nf; simp [Complex.I_sq]; ring
  have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    have := Real.cos_sq_add_sin_sq φ; exact_mod_cast this
  have hnormC : ((‖w 0‖ ^ 2 : ℝ) : ℂ) + ((‖w 1‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hnorm
  ext a c
  fin_cases a <;> fin_cases c
  · -- (0, 0)
    simp [rotGate, pauliI, pauliX, pauliY, pauliZ, proj1, h00', hbz]
    rw [hexp1, hexp2, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h1w : (1 : ℂ) - ((‖w 0‖ ^ 2 : ℝ) : ℂ) = ((‖w 1‖ ^ 2 : ℝ) : ℂ) := by
      linear_combination -hnormC
    have h0' : (↑(‖w 0‖) : ℂ) ^ 2 = ((‖w 0‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have h1' : (↑(‖w 1‖) : ℂ) ^ 2 = ((‖w 1‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h0', h1', h1w]
    calc ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) *
          ((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) *
            (((‖w 0‖ ^ 2 : ℝ) : ℂ) - ((‖w 1‖ ^ 2 : ℝ) : ℂ)))
        = ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) *
          ((Real.cos φ : ℂ) * (((‖w 0‖ ^ 2 : ℝ) : ℂ) + ((‖w 1‖ ^ 2 : ℝ) : ℂ)) -
            Complex.I * (Real.sin φ : ℂ) * (((‖w 0‖ ^ 2 : ℝ) : ℂ) - ((‖w 1‖ ^ 2 : ℝ) : ℂ))) := by
          rw [hnormC, mul_one]
      _ = ((Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2) * ((‖w 0‖ ^ 2 : ℝ) : ℂ) +
          ((Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2 +
            2 * (Real.cos φ : ℂ) * (Real.sin φ : ℂ) * Complex.I) * ((‖w 1‖ ^ 2 : ℝ) : ℂ) := by
          ring_nf; simp [Complex.I_sq]; ring
      _ = ((‖w 0‖ ^ 2 : ℝ) : ℂ) +
          ((Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2 +
            2 * (Real.cos φ : ℂ) * (Real.sin φ : ℂ) * Complex.I) * ((‖w 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [hcs, one_mul]
  · -- (0, 1)
    simp [rotGate, pauliI, pauliX, pauliY, pauliZ, proj1]
    rw [hexp1, hexp2, hbx, hby, ← Complex.ofReal_sin]
    have h01 : w 0 * conj (w 1) = conj (conj (w 0) * w 1) := by simp
    rw [h01]
    have hreim : ((conj (w 0) * w 1).re : ℂ) - Complex.I * ((conj (w 0) * w 1).im : ℂ) =
        conj (conj (w 0) * w 1) := by
      apply Complex.ext <;> simp; ring
    rw [show ((2 * (conj (w 0) * w 1).re : ℝ) : ℂ) +
          -(((2 * (conj (w 0) * w 1).im : ℝ) : ℂ) * Complex.I) =
        2 * conj (conj (w 0) * w 1) by push_cast; linear_combination 2 * hreim]
    ring_nf; simp only [Complex.I_sq]; linear_combination conj (conj (w 0) * w 1) * hcs
  · -- (1, 0)
    simp [rotGate, pauliI, pauliX, pauliY, pauliZ, proj1]
    rw [hexp1, hexp2, hbx, hby, ← Complex.ofReal_sin]
    have h10 : w 1 * conj (w 0) = conj (w 0) * w 1 := by ring
    rw [h10]
    have hreim : ((conj (w 0) * w 1).re : ℂ) + Complex.I * ((conj (w 0) * w 1).im : ℂ) =
        conj (w 0) * w 1 := by
      apply Complex.ext <;> simp
    rw [show ((2 * (conj (w 0) * w 1).re : ℝ) : ℂ) +
          ((2 * (conj (w 0) * w 1).im : ℝ) : ℂ) * Complex.I =
        2 * (conj (w 0) * w 1) by push_cast; linear_combination 2 * hreim]
    ring_nf; simp only [Complex.I_sq]; linear_combination (conj (w 0) * w 1) * hcs
  · -- (1, 1)
    simp [rotGate, pauliI, pauliX, pauliY, pauliZ, proj1, h11', hbz]
    rw [hexp1, hexp2, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h1w : (1 : ℂ) - ((‖w 1‖ ^ 2 : ℝ) : ℂ) = ((‖w 0‖ ^ 2 : ℝ) : ℂ) := by
      linear_combination -hnormC
    have h0' : (↑(‖w 0‖) : ℂ) ^ 2 = ((‖w 0‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have h1' : (↑(‖w 1‖) : ℂ) ^ 2 = ((‖w 1‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h0', h1', h1w]
    calc ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) *
          ((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) *
            (((‖w 1‖ ^ 2 : ℝ) : ℂ) - ((‖w 0‖ ^ 2 : ℝ) : ℂ)))
        = ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) *
          ((Real.cos φ : ℂ) * (((‖w 0‖ ^ 2 : ℝ) : ℂ) + ((‖w 1‖ ^ 2 : ℝ) : ℂ)) +
            Complex.I * (Real.sin φ : ℂ) * (((‖w 0‖ ^ 2 : ℝ) : ℂ) - ((‖w 1‖ ^ 2 : ℝ) : ℂ))) := by
          rw [hnormC, mul_one]; ring
      _ = ((Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2) * ((‖w 1‖ ^ 2 : ℝ) : ℂ) +
          ((Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2 +
            2 * (Real.cos φ : ℂ) * (Real.sin φ : ℂ) * Complex.I) * ((‖w 0‖ ^ 2 : ℝ) : ℂ) := by
          ring_nf; simp [Complex.I_sq]; ring
      _ = ((‖w 1‖ ^ 2 : ℝ) : ℂ) +
          ((Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2 +
            2 * (Real.cos φ : ℂ) * (Real.sin φ : ℂ) * Complex.I) * ((‖w 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [hcs, one_mul]

lemma proj1_mulVec_self {w : Fin 2 → ℂ} (hw : vecNormSq1 w = 1) :
    (proj1 w).mulVec w = w := by
  ext a
  simp only [Matrix.mulVec, dotProduct, proj1, Fin.sum_univ_two]
  have h1 : w a * conj (w 0) * w 0 + w a * conj (w 1) * w 1 =
      w a * ((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ) := by
    have h00 : conj (w 0) * w 0 = ((‖w 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h11 : conj (w 1) * w 1 = ((‖w 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_add]
    linear_combination w a * h00 + w a * h11
  rw [h1, ← Fin.sum_univ_two (fun i => ‖w i‖ ^ 2), ← vecNormSq1_eq_sum, hw]; simp

lemma rotGate_mulVec_self {w : Fin 2 → ℂ} (hw : vecNormSq1 w = 1) (φ : ℝ) :
    (rotGate φ (blochVec w)).mulVec w = Complex.exp (-Complex.I * φ) • w := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.mulVec w)
    (exp_smul_rotGate_eq_proj hw φ)
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    proj1_mulVec_self hw, sub_self, smul_zero, add_zero] at h
  have := congrArg (fun v => Complex.exp (-Complex.I * φ) • v) h
  simp only [smul_smul, ← Complex.exp_add] at this
  have h0 : -Complex.I * φ + Complex.I * φ = 0 := by ring
  rw [h0, Complex.exp_zero, one_smul] at this
  exact this

lemma mobius_witness {b h : ℝ} (hb : Real.tan b = 3 / 5) (hh : Real.tan h = 3 / 4) :
    -mobius h (dimerRatioX b h) = dimerRatioY b h ∧
    -mobius h (dimerRatioY b h) = dimerRatioX b h := by
  obtain ⟨hT, hbeta⟩ := params_at_witness hb hh
  have hd : 4 * T_param b > (beta_h b h) ^ 2 := by rw [hT, hbeta]; norm_num
  have hTpos : 0 < T_param b := by rw [hT]; norm_num
  have hcosh : Real.cos h ≠ 0 := by
    intro h0; rw [Real.tan_eq_sin_div_cos, h0, div_zero] at hh; norm_num at hh
  have hsinh : Real.sin h = (3 / 4 : ℝ) * Real.cos h := by
    rw [Real.tan_eq_sin_div_cos] at hh
    exact (div_eq_iff hcosh).mp hh
  have hcoshC : (Real.cos h : ℂ) ≠ 0 := by exact_mod_cast hcosh
  have hsinhC : (Real.sin h : ℂ) = (3 / 4 : ℂ) * (Real.cos h : ℂ) := by
    rw [hsinh]; simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hmob_eq : ∀ r : ℂ, r ^ 2 - Complex.I * (9 / 16 : ℂ) * r - (1 / 4 : ℂ) = 0 →
      -mobius h r = -(1 / 4 : ℂ) / r := by
    intro r hr
    have hr_ne : r ≠ 0 := by
      intro h0; rw [h0] at hr; norm_num at hr
    have hden_ne : (Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ) ≠ 0 := by
      rw [hsinhC]
      intro h0
      have : (Real.cos h : ℂ) * (1 - Complex.I * (3 / 4 : ℂ) * r) = 0 := by
        linear_combination h0
      have h1 : 1 - Complex.I * (3 / 4 : ℂ) * r = 0 :=
        (mul_eq_zero.mp this).resolve_left hcoshC
      have hrval : r = -Complex.I * (4 / 3 : ℂ) := by
        have : Complex.I * (3 / 4 : ℂ) * r = 1 := by linear_combination -h1
        calc r = (-Complex.I * (4 / 3 : ℂ)) * (Complex.I * (3 / 4 : ℂ) * r) := by
              ring_nf; simp [Complex.I_sq]
          _ = -Complex.I * (4 / 3 : ℂ) := by rw [this, mul_one]
      rw [hrval] at hr
      ring_nf at hr
      simp [Complex.I_sq] at hr
      norm_num at hr
    unfold mobius
    rw [neg_div, neg_inj, div_eq_div_iff hden_ne hr_ne, hsinhC]
    linear_combination (Real.cos h : ℂ) * hr
  have hx_q : (dimerRatioX b h) ^ 2 - Complex.I * (9 / 16 : ℂ) * dimerRatioX b h - (1 / 4 : ℂ) = 0 := by
    have := dimerRatioX_quad b h hd
    rw [hbeta, hT] at this; simpa using this
  have hy_q : (dimerRatioY b h) ^ 2 - Complex.I * (9 / 16 : ℂ) * dimerRatioY b h - (1 / 4 : ℂ) = 0 := by
    have := dimerRatioY_quad b h hTpos hd
    rw [hbeta, hT] at this; simpa using this
  have h1 : -mobius h (dimerRatioX b h) = dimerRatioY b h := by
    rw [hmob_eq _ hx_q, dimerRatioY, hT]; push_cast; rfl
  refine ⟨h1, ?_⟩
  rw [hmob_eq _ hy_q]
  have hx_ne : dimerRatioX b h ≠ 0 := dimerRatioX_ne_zero b h hd
  have hy_def : dimerRatioY b h = -(1 / 4 : ℂ) / dimerRatioX b h := by
    rw [dimerRatioY, hT]; push_cast; rfl
  rw [hy_def]; field_simp [hx_ne]

lemma mobius_neg_pi_shift (h : ℝ) (r : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (r * (s * Real.cos h) - Complex.I * (s * Real.sin h)) /
      ((s * Real.cos h) - Complex.I * r * (s * Real.sin h)) = mobius h r := by
  unfold mobius
  rcases hs with rfl | rfl
  · simp
  · simp only [Complex.ofReal_neg, Complex.ofReal_one]
    have : (r * (-1 * (Real.cos h : ℂ)) - Complex.I * (-1 * (Real.sin h : ℂ))) /
        ((-1 * (Real.cos h : ℂ)) - Complex.I * r * (-1 * (Real.sin h : ℂ))) =
        (-(r * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ))) /
        (-((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ))) := by congr 1 <;> ring
    simpa only [neg_div_neg_eq] using this

lemma blochVec_smul_sign (w : Fin 2 → ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    blochVec ((s : ℂ) • w) = blochVec w := by
  have hss : conj (s : ℂ) * (s : ℂ) = 1 := by
    rw [Complex.conj_ofReal]; rcases hs with rfl | rfl <;> norm_num
  have hA : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, expectVal1 ((s : ℂ) • w) A = expectVal1 w A := by
    intro A
    simp only [expectVal1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    calc ∑ a : Fin 2, conj ((s : ℂ) * w a) * ((s : ℂ) * A.mulVec w a)
        = (conj (s : ℂ) * (s : ℂ)) * ∑ a : Fin 2, conj (w a) * A.mulVec w a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; rw [map_mul]; ring
      _ = ∑ a : Fin 2, conj (w a) * A.mulVec w a := by rw [hss, one_mul]
  simp only [blochVec, hA]

lemma witness_principal_branch {b h : ℝ} (hb : Real.tan b = 3 / 5) (hh : Real.tan h = 3 / 4)
    {L : ℕ} (hEven : Even L) (φ : ℝ) :
    let b₀ := Real.arctan (3 / 5)
    let h₀ := Real.arctan (3 / 4)
    |b₀| < Real.pi / 4 ∧ 0 < Real.cos h₀ ∧
    Real.tan b₀ = 3 / 5 ∧ Real.tan h₀ = 3 / 4 ∧
    circuitU1 L b h φ = circuitU1 L b₀ h₀ φ ∧
    circuitU2 L b h φ = circuitU2 L b₀ h₀ φ ∧
    scarStateEven L b h = scarStateEven L b₀ h₀ := by
  intro b₀ h₀
  have hb₀_tan : Real.tan b₀ = 3 / 5 := Real.tan_arctan _
  have hh₀_tan : Real.tan h₀ = 3 / 4 := Real.tan_arctan _
  have hb₀_abs : |b₀| < Real.pi / 4 := by
    have hlt : b₀ < Real.pi / 4 := by
      have : Real.arctan (3 / 5) < Real.arctan 1 := Real.arctan_strictMono (by norm_num)
      rwa [Real.arctan_one] at this
    have hgt : -Real.pi / 4 < b₀ := by
      have : 0 < Real.arctan (3 / 5) := Real.arctan_pos.mpr (by norm_num)
      linarith [Real.pi_pos]
    exact abs_lt.mpr ⟨by linarith, hlt⟩
  have hh₀_cos_pos : 0 < Real.cos h₀ := Real.cos_pos_of_mem_Ioo
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hcos_sign : ∀ (x x₀ : ℝ), Real.tan x = Real.tan x₀ → 0 < Real.cos x₀ → Real.tan x₀ ≠ 0 →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Real.cos x = s * Real.cos x₀ ∧ Real.sin x = s * Real.sin x₀ := by
    intro x x₀ htan hc₀ ht₀
    have hcx : Real.cos x ≠ 0 := by
      intro h0
      rw [Real.tan_eq_sin_div_cos, h0, div_zero] at htan
      exact ht₀ htan.symm
    -- Simpler: use `Real.cos_sq_eq_one_div_one_add_tan_sq` (or direct algebraic identity).
    have hsq : Real.cos x ^ 2 = Real.cos x₀ ^ 2 := by
      have h1 : Real.cos x ^ 2 * (1 + Real.tan x ^ 2) = 1 := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcx]
        linarith [Real.cos_sq_add_sin_sq x]
      have h2 : Real.cos x₀ ^ 2 * (1 + Real.tan x₀ ^ 2) = 1 := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [ne_of_gt hc₀]
        linarith [Real.cos_sq_add_sin_sq x₀]
      rw [htan] at h1
      have hpos : 0 < 1 + Real.tan x₀ ^ 2 := by positivity
      nlinarith
    have hsin_eq : ∀ s : ℝ, Real.cos x = s * Real.cos x₀ → Real.sin x = s * Real.sin x₀ := by
      intro s hs
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at htan
      have hsx : Real.sin x = Real.sin x₀ / Real.cos x₀ * Real.cos x :=
        (div_eq_iff hcx).mp htan
      rw [hsx, hs]; field_simp [ne_of_gt hc₀]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨1, Or.inl rfl, by linarith, hsin_eq 1 (by linarith)⟩
    · exact ⟨-1, Or.inr rfl, by linarith, hsin_eq (-1) (by linarith)⟩
  have hb₀_cos_pos : 0 < Real.cos b₀ := Real.cos_pos_of_mem_Ioo
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  obtain ⟨sb, hsb, hcb, hsb_sin⟩ := hcos_sign b b₀ (by rw [hb, hb₀_tan]) hb₀_cos_pos (by rw [hb₀_tan]; norm_num)
  obtain ⟨sh, hsh, hch, hsh_sin⟩ := hcos_sign h h₀ (by rw [hh, hh₀_tan]) hh₀_cos_pos (by rw [hh₀_tan]; norm_num)
  have hkick : kickGate b = (sb : ℂ) • kickGate b₀ := by
    unfold kickGate; rw [hcb, hsb_sin]; push_cast; ext a c; simp; ring
  have hfield : fieldGate h = (sh : ℂ) • fieldGate h₀ := by
    unfold fieldGate; rw [hch, hsh_sin]; push_cast; ext a c; simp; ring
  have htensor_smul : ∀ (s : ℝ), (s = 1 ∨ s = -1) → ∀ (V : Matrix (Fin 2) (Fin 2) ℂ),
      tensorPow L ((s : ℂ) • V) = tensorPow L V := by
    intro s hs V; ext p q
    simp only [tensorPow, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_fin]
    have hpow : (s : ℂ) ^ L = 1 := by
      obtain ⟨k, rfl⟩ := hEven
      rw [show k + k = 2 * k by ring, pow_mul]
      rcases hs with rfl | rfl <;> norm_num
    rw [hpow, one_mul]
  have hT_eq : T_param b = T_param b₀ := by
    have hcosb : Real.cos b ≠ 0 := by rw [hcb]; rcases hsb with rfl | rfl <;> linarith
    have := (params_at_witness hb hh).1
    have h0 := (params_at_witness hb₀_tan hh₀_tan).1
    rw [this, h0]
  have hbeta_eq : beta_h b h = beta_h b₀ h₀ := by
    unfold beta_h; rw [hh, hh₀_tan, hT_eq]
  have hX_eq : dimerRatioX b h = dimerRatioX b₀ h₀ := by
    unfold dimerRatioX; rw [hT_eq, hbeta_eq]
  have hY_eq : dimerRatioY b h = dimerRatioY b₀ h₀ := by
    unfold dimerRatioY; rw [hT_eq, hX_eq]
  have hmob_eq : ∀ r : ℂ, mobius h r = mobius h₀ r := by
    intro r
    unfold mobius; rw [hch, hsh_sin]
    simp only [Complex.ofReal_mul]
    exact mobius_neg_pi_shift h₀ r hsh
  have hR1 : rotLayer1 L b h φ = rotLayer1 L b₀ h₀ φ := by
    simp only [rotLayer1, hX_eq, hY_eq, hfield, Matrix.smul_mulVec, blochVec_smul_sign _ hsh]
  have hR2 : rotLayer2 L b h φ = rotLayer2 L b₀ h₀ φ := by
    simp only [rotLayer2, hmob_eq, hX_eq, hY_eq, hfield, Matrix.smul_mulVec, blochVec_smul_sign _ hsh]
  refine ⟨hb₀_abs, hh₀_cos_pos, hb₀_tan, hh₀_tan, ?_, ?_, ?_⟩
  · unfold circuitU1; rw [hkick, hfield, htensor_smul sb hsb, htensor_smul sh hsh, hR1]
  · unfold circuitU2; rw [hkick, hfield, htensor_smul sb hsb, htensor_smul sh hsh, hR2]
  · unfold scarStateEven; rw [hX_eq, hY_eq]

lemma fieldGate_mulVec_normSq (h : ℝ) (w : Fin 2 → ℂ) (hw : vecNormSq1 w = 1) :
    vecNormSq1 ((fieldGate h).mulVec w) = 1 := by
  have hunit := fieldGate_unitary h
  have : vecNormSq1 ((fieldGate h).mulVec w) =
      (∑ a : Fin 2, conj ((fieldGate h).mulVec w a) * (fieldGate h).mulVec w a).re := by
    rw [vecNormSq1_eq_sum]
    have hsum : ∑ a : Fin 2, conj ((fieldGate h).mulVec w a) * (fieldGate h).mulVec w a =
        ((‖(fieldGate h).mulVec w 0‖ ^ 2 + ‖(fieldGate h).mulVec w 1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Fin.sum_univ_two, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [hsum, Complex.ofReal_re, Fin.sum_univ_two]
  rw [this]
  have hmat : ∑ a : Fin 2, conj ((fieldGate h).mulVec w a) * (fieldGate h).mulVec w a =
      ∑ a : Fin 2, conj (w a) * w a := by
    have : ∀ (v : Fin 2 → ℂ), ∑ a : Fin 2, conj (v a) * v a = dotProduct (star v) v := by
      intro v; rfl
    rw [this, this, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]
  rw [hmat]
  simp only [Fin.sum_univ_two, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_add, Complex.ofReal_re,
    ← Fin.sum_univ_two (fun a => ‖w a‖ ^ 2), ← vecNormSq1_eq_sum, hw]

lemma isingDEvenLayer_mulVec_local (L : ℕ) (ψ : Config L → ℂ) (s : Config L) :
    (isingDEvenLayer L).mulVec ψ s =
      (∏ j : Fin L, if j.val % 2 = 0 then
          Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j))))
        else 1) * ψ s := by
  simp only [Matrix.mulVec, dotProduct, isingDEvenLayer, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma isingDOddLayer_mulVec_local (L : ℕ) (ψ : Config L → ℂ) (s : Config L) :
    (isingDOddLayer L).mulVec ψ s =
      (∏ j : Fin L, if j.val % 2 = 1 then
          Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j))))
        else 1) * ψ s := by
  simp only [Matrix.mulVec, dotProduct, isingDOddLayer, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma isingDEvenLayer_mul_isingDOddLayer (L : ℕ) :
    isingDEvenLayer L * isingDOddLayer L = isingDLayer L := by
  ext s t
  simp only [Matrix.mul_apply, isingDEvenLayer, isingDOddLayer, isingDLayer,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  split_ifs with h
  · subst h
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hp : j.val % 2 = 0
    · simp [hp]
    · have : j.val % 2 = 1 := by omega
      simp [this]
  · simp

lemma isingDOddLayer_mul_isingDEvenLayer (L : ℕ) :
    isingDOddLayer L * isingDEvenLayer L = isingDLayer L := by
  ext s t
  simp only [Matrix.mul_apply, isingDEvenLayer, isingDOddLayer, isingDLayer,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  split_ifs with h
  · subst h
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hp : j.val % 2 = 0
    · simp [hp]
    · have : j.val % 2 = 1 := by omega
      simp [this]
  · simp

lemma fieldGate_comm_isingDEvenLayer (L : ℕ) (h : ℝ) :
    tensorPow L (fieldGate h) * isingDEvenLayer L =
      isingDEvenLayer L * tensorPow L (fieldGate h) := by
  have hdiag : ∀ a c : Fin 2, a ≠ c → fieldGate h a c = 0 := by
    intro a c hac; fin_cases a <;> fin_cases c <;> simp_all [fieldGate, pauliI, pauliZ]
  have htp_diag : ∀ s t : Config L, s ≠ t → tensorPow L (fieldGate h) s t = 0 := by
    intro s t hst
    have hex : ∃ j : Fin L, s j ≠ t j := by
      by_contra hall; push Not at hall; exact hst (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hdiag _ _ hj)
  ext s t
  simp only [Matrix.mul_apply, isingDEvenLayer, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hst : s = t
  · subst hst; ring
  · rw [htp_diag s t hst]; ring

lemma fieldGate_comm_isingDOddLayer (L : ℕ) (h : ℝ) :
    tensorPow L (fieldGate h) * isingDOddLayer L =
      isingDOddLayer L * tensorPow L (fieldGate h) := by
  have hdiag : ∀ a c : Fin 2, a ≠ c → fieldGate h a c = 0 := by
    intro a c hac; fin_cases a <;> fin_cases c <;> simp_all [fieldGate, pauliI, pauliZ]
  have htp_diag : ∀ s t : Config L, s ≠ t → tensorPow L (fieldGate h) s t = 0 := by
    intro s t hst
    have hex : ∃ j : Fin L, s j ≠ t j := by
      by_contra hall; push Not at hall; exact hst (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hdiag _ _ hj)
  ext s t
  simp only [Matrix.mul_apply, isingDOddLayer, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hst : s = t
  · subst hst; ring
  · rw [htp_diag s t hst]; ring

lemma isingDEvenLayer_unitary (L : ℕ) :
    (isingDEvenLayer L)ᴴ * isingDEvenLayer L = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isingDEvenLayer, Matrix.one_apply]
  rw [Finset.sum_eq_single s]
  · by_cases h : s = t
    · subst h
      simp only [↓reduceIte, star_prod, RCLike.star_def]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      split_ifs
      · rw [mul_comm, ← Complex.exp_conj, ← Complex.exp_add]
        have : -Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j)) : ℂ) +
            conj (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j)) : ℂ)) = 0 := by
          simp [map_mul, map_div₀, map_neg, Complex.conj_ofReal, map_ofNat]
        rw [this, Complex.exp_zero]
      · simp
    · simp [h]
  · intro u _ hus; simp [hus]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma isingDOddLayer_unitary (L : ℕ) :
    (isingDOddLayer L)ᴴ * isingDOddLayer L = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isingDOddLayer, Matrix.one_apply]
  rw [Finset.sum_eq_single s]
  · by_cases h : s = t
    · subst h
      simp only [↓reduceIte, star_prod, RCLike.star_def]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      split_ifs
      · rw [mul_comm, ← Complex.exp_conj, ← Complex.exp_add]
        have : -Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j)) : ℂ) +
            conj (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j)) : ℂ)) = 0 := by
          simp [map_mul, map_div₀, map_neg, Complex.conj_ofReal, map_ofNat]
        rw [this, Complex.exp_zero]
      · simp
    · simp [h]
  · intro u _ hus; simp [hus]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma shiftOp_mul_isingDEvenLayer {L : ℕ} (hEven : Even L) :
    shiftOp L * isingDEvenLayer L = isingDOddLayer L * shiftOp L := by
  let e : Fin L ≃ Fin L := Equiv.ofBijective (nextSite L)
    ⟨nextSite_injective L, Finite.injective_iff_surjective.mp (nextSite_injective L)⟩
  ext s t
  simp only [Matrix.mul_apply, shiftOp_eq_ite, isingDEvenLayer, isingDOddLayer,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hst : t = shiftConfig L s
  · subst hst
    rw [Finset.sum_eq_single s]
    · simp only [ite_true]
      have hbij : ∀ j : Fin L, (nextSite L j).val % 2 = 1 ↔ j.val % 2 = 0 := by
        intro j
        obtain ⟨k, hk⟩ := hEven
        have hpos : 0 < L := Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0
        simp only [nextSite]
        by_cases hlast : j.val + 1 = L
        · rw [hlast, Nat.mod_self]; omega
        · have : j.val + 1 < L := by omega
          rw [Nat.mod_eq_of_lt this]; omega
      exact Fintype.prod_equiv e _ _ fun j => by
        change (if j.val % 2 = 0 then
            Complex.exp (-Complex.I * (Real.pi / 4) *
              (zSign (s (nextSite L j)) * zSign (s (nextSite L (nextSite L j)))))
          else 1) =
          (if (nextSite L j).val % 2 = 1 then
            Complex.exp (-Complex.I * (Real.pi / 4) *
              (zSign (s (nextSite L j)) * zSign (s (nextSite L (nextSite L j)))))
          else 1)
        simp [hbij j]
    · intro x _ hxs; simp [Ne.symm hxs]
    · intro h; exact absurd (Finset.mem_univ s) h
  · rw [Finset.sum_eq_single s]
    · simp [hst]
    · intro x _ hxs; simp [Ne.symm hxs]
    · intro h; exact absurd (Finset.mem_univ s) h

lemma shiftOp_sq_comm_siteLayer' {L : ℕ}
    (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ j : Fin L, f (nextSite L (nextSite L j)) = f j) :
    siteLayer L f * (shiftOp L * shiftOp L) = (shiftOp L * shiftOp L) * siteLayer L f := by
  let s2 : Config L ≃ Config L := (shiftConfigEquiv L).trans (shiftConfigEquiv L)
  have hS2_eq : ∀ s t : Config L, (shiftOp L * shiftOp L) s t = if s2 s = t then 1 else 0 := by
    intro s t
    simp only [Matrix.mul_apply, shiftOp_eq_ite, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (if t = s2 s then (1 : ℂ) else 0) = if s2 s = t then 1 else 0
    simp [eq_comm]
  let e : Fin L ≃ Fin L :=
    Equiv.ofBijective (nextSite L)
      ⟨nextSite_injective L, Finite.injective_iff_surjective.mp (nextSite_injective L)⟩
  let e2 : Fin L ≃ Fin L := e.trans e
  have hinv_eq : ∀ u v : Config L, siteLayer L f (s2 u) (s2 v) = siteLayer L f u v := by
    intro u v
    unfold siteLayer
    exact Fintype.prod_equiv e2 _ _ fun j => by
      change f j (u (e2 j)) (v (e2 j)) = f (e2 j) (u (e2 j)) (v (e2 j))
      rw [show e2 j = nextSite L (nextSite L j) from rfl, hf j]
  ext s t
  simp only [Matrix.mul_apply, hS2_eq, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsum : ∑ x : Config L, (if s2 x = t then siteLayer L f s x else 0) =
      siteLayer L f s (s2.symm t) := by
    rw [Finset.sum_eq_single (s2.symm t)]
    · simp
    · intro x _ hx; simp [show s2 x ≠ t from fun h => hx (s2.symm_apply_eq.mpr h.symm).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, ← hinv_eq s (s2.symm t), Equiv.apply_symm_apply]

lemma shiftOp_mul_isingDOddLayer {L : ℕ} (hEven : Even L) :
    shiftOp L * isingDOddLayer L = isingDEvenLayer L * shiftOp L := by
  let e : Fin L ≃ Fin L := Equiv.ofBijective (nextSite L)
    ⟨nextSite_injective L, Finite.injective_iff_surjective.mp (nextSite_injective L)⟩
  ext s t
  simp only [Matrix.mul_apply, shiftOp_eq_ite, isingDEvenLayer, isingDOddLayer,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hst : t = shiftConfig L s
  · subst hst
    rw [Finset.sum_eq_single s]
    · simp only [ite_true]
      have hbij : ∀ j : Fin L, (nextSite L j).val % 2 = 0 ↔ j.val % 2 = 1 := by
        intro j
        obtain ⟨k, hk⟩ := hEven
        have hpos : 0 < L := Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0
        simp only [nextSite]
        by_cases hlast : j.val + 1 = L
        · rw [hlast, Nat.mod_self]; omega
        · have : j.val + 1 < L := by omega
          rw [Nat.mod_eq_of_lt this]; omega
      exact Fintype.prod_equiv e _ _ fun j => by
        change (if j.val % 2 = 1 then
            Complex.exp (-Complex.I * (Real.pi / 4) *
              (zSign (s (nextSite L j)) * zSign (s (nextSite L (nextSite L j)))))
          else 1) =
          (if (nextSite L j).val % 2 = 0 then
            Complex.exp (-Complex.I * (Real.pi / 4) *
              (zSign (s (nextSite L j)) * zSign (s (nextSite L (nextSite L j)))))
          else 1)
        simp [hbij j]
    · intro x _ hxs; simp [Ne.symm hxs]
    · intro h; exact absurd (Finset.mem_univ s) h
  · rw [Finset.sum_eq_single s]
    · simp [hst]
    · intro x _ hxs; simp [Ne.symm hxs]
    · intro h; exact absurd (Finset.mem_univ s) h

lemma shiftOp_sq_comm_isingDEvenLayer {L : ℕ} (hEven : Even L) :
    isingDEvenLayer L * (shiftOp L * shiftOp L) = (shiftOp L * shiftOp L) * isingDEvenLayer L := by
  calc isingDEvenLayer L * (shiftOp L * shiftOp L)
      = (isingDEvenLayer L * shiftOp L) * shiftOp L := by rw [Matrix.mul_assoc]
    _ = (shiftOp L * isingDOddLayer L) * shiftOp L := by rw [← shiftOp_mul_isingDOddLayer hEven]
    _ = shiftOp L * (isingDOddLayer L * shiftOp L) := by rw [Matrix.mul_assoc]
    _ = shiftOp L * (shiftOp L * isingDEvenLayer L) := by rw [← shiftOp_mul_isingDEvenLayer hEven]
    _ = (shiftOp L * shiftOp L) * isingDEvenLayer L := by rw [← Matrix.mul_assoc]

lemma shiftOp_sq_comm_isingDOddLayer {L : ℕ} (hEven : Even L) :
    isingDOddLayer L * (shiftOp L * shiftOp L) = (shiftOp L * shiftOp L) * isingDOddLayer L := by
  calc isingDOddLayer L * (shiftOp L * shiftOp L)
      = (isingDOddLayer L * shiftOp L) * shiftOp L := by rw [Matrix.mul_assoc]
    _ = (shiftOp L * isingDEvenLayer L) * shiftOp L := by rw [← shiftOp_mul_isingDEvenLayer hEven]
    _ = shiftOp L * (isingDEvenLayer L * shiftOp L) := by rw [Matrix.mul_assoc]
    _ = shiftOp L * (shiftOp L * isingDOddLayer L) := by rw [← shiftOp_mul_isingDOddLayer hEven]
    _ = (shiftOp L * shiftOp L) * isingDOddLayer L := by rw [← Matrix.mul_assoc]

lemma nextSite_sq_parity {L : ℕ} (hEven : Even L) (j : Fin L) :
    (nextSite L (nextSite L j)).val % 2 = j.val % 2 := by
  obtain ⟨k, hk⟩ := hEven
  have hpos : 0 < L := Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0
  have h1 : ∀ i : Fin L, (nextSite L i).val % 2 = (i.val + 1) % 2 := by
    intro i; simp only [nextSite]
    by_cases hlast : i.val + 1 = L
    · rw [hlast, Nat.mod_self]; omega
    · have hlt : i.val + 1 < L := by omega
      rw [Nat.mod_eq_of_lt hlt]
  rw [h1 (nextSite L j), Nat.add_mod, h1 j]; omega

lemma shiftOp_sq_comm_circuitU1_U2 {L : ℕ} (hEven : Even L) (b h φ : ℝ) :
    (circuitU2 L b h φ * circuitU1 L b h φ) * (shiftOp L * shiftOp L) =
      (shiftOp L * shiftOp L) * (circuitU2 L b h φ * circuitU1 L b h φ) := by
  have hcomm_K : tensorPow L (kickGate b) * (shiftOp L * shiftOp L) =
      (shiftOp L * shiftOp L) * tensorPow L (kickGate b) := by
    rw [← Matrix.mul_assoc, ← shiftOp_comm_tensorPow, Matrix.mul_assoc,
      ← shiftOp_comm_tensorPow, ← Matrix.mul_assoc]
  have hcomm_F : tensorPow L (fieldGate h) * (shiftOp L * shiftOp L) =
      (shiftOp L * shiftOp L) * tensorPow L (fieldGate h) := by
    rw [← Matrix.mul_assoc, ← shiftOp_comm_tensorPow, Matrix.mul_assoc,
      ← shiftOp_comm_tensorPow, ← Matrix.mul_assoc]
  have hcomm_R1 : rotLayer1 L b h φ * (shiftOp L * shiftOp L) =
      (shiftOp L * shiftOp L) * rotLayer1 L b h φ :=
    shiftOp_sq_comm_siteLayer' _ fun j => by simp [nextSite_sq_parity hEven j]
  have hcomm_R2 : rotLayer2 L b h φ * (shiftOp L * shiftOp L) =
      (shiftOp L * shiftOp L) * rotLayer2 L b h φ :=
    shiftOp_sq_comm_siteLayer' _ fun j => by simp [nextSite_sq_parity hEven j]
  have hcomm_De := shiftOp_sq_comm_isingDEvenLayer hEven
  have hcomm_Do := shiftOp_sq_comm_isingDOddLayer hEven
  have hU1 : circuitU1 L b h φ * (shiftOp L * shiftOp L) =
      (shiftOp L * shiftOp L) * circuitU1 L b h φ := by
    unfold circuitU1
    calc tensorPow L (kickGate b) * isingDOddLayer L * rotLayer1 L b h φ * isingDEvenLayer L *
          tensorPow L (fieldGate h) * (shiftOp L * shiftOp L)
        = tensorPow L (kickGate b) * isingDOddLayer L * rotLayer1 L b h φ * isingDEvenLayer L *
          (tensorPow L (fieldGate h) * (shiftOp L * shiftOp L)) := by simp only [Matrix.mul_assoc]
      _ = tensorPow L (kickGate b) * isingDOddLayer L * rotLayer1 L b h φ * isingDEvenLayer L *
          ((shiftOp L * shiftOp L) * tensorPow L (fieldGate h)) := by rw [hcomm_F]
      _ = tensorPow L (kickGate b) * isingDOddLayer L * rotLayer1 L b h φ *
          (isingDEvenLayer L * (shiftOp L * shiftOp L)) * tensorPow L (fieldGate h) := by
          simp only [Matrix.mul_assoc]
      _ = tensorPow L (kickGate b) * isingDOddLayer L * rotLayer1 L b h φ *
          ((shiftOp L * shiftOp L) * isingDEvenLayer L) * tensorPow L (fieldGate h) := by rw [hcomm_De]
      _ = tensorPow L (kickGate b) * isingDOddLayer L *
          (rotLayer1 L b h φ * (shiftOp L * shiftOp L)) * isingDEvenLayer L *
          tensorPow L (fieldGate h) := by simp only [Matrix.mul_assoc]
      _ = tensorPow L (kickGate b) * isingDOddLayer L *
          ((shiftOp L * shiftOp L) * rotLayer1 L b h φ) * isingDEvenLayer L *
          tensorPow L (fieldGate h) := by rw [hcomm_R1]
      _ = tensorPow L (kickGate b) * (isingDOddLayer L * (shiftOp L * shiftOp L)) *
          rotLayer1 L b h φ * isingDEvenLayer L * tensorPow L (fieldGate h) := by
          simp only [Matrix.mul_assoc]
      _ = tensorPow L (kickGate b) * ((shiftOp L * shiftOp L) * isingDOddLayer L) *
          rotLayer1 L b h φ * isingDEvenLayer L * tensorPow L (fieldGate h) := by rw [hcomm_Do]
      _ = (tensorPow L (kickGate b) * (shiftOp L * shiftOp L)) * isingDOddLayer L *
          rotLayer1 L b h φ * isingDEvenLayer L * tensorPow L (fieldGate h) := by
          simp only [Matrix.mul_assoc]
      _ = ((shiftOp L * shiftOp L) * tensorPow L (kickGate b)) * isingDOddLayer L *
          rotLayer1 L b h φ * isingDEvenLayer L * tensorPow L (fieldGate h) := by rw [hcomm_K]
      _ = (shiftOp L * shiftOp L) * (tensorPow L (kickGate b) * isingDOddLayer L *
          rotLayer1 L b h φ * isingDEvenLayer L * tensorPow L (fieldGate h)) := by
          simp only [Matrix.mul_assoc]
  have hU2 : circuitU2 L b h φ * (shiftOp L * shiftOp L) =
      (shiftOp L * shiftOp L) * circuitU2 L b h φ := by
    unfold circuitU2
    calc tensorPow L (kickGate b) * isingDEvenLayer L * rotLayer2 L b h φ * isingDOddLayer L *
          tensorPow L (fieldGate h) * (shiftOp L * shiftOp L)
        = tensorPow L (kickGate b) * isingDEvenLayer L * rotLayer2 L b h φ * isingDOddLayer L *
          (tensorPow L (fieldGate h) * (shiftOp L * shiftOp L)) := by simp only [Matrix.mul_assoc]
      _ = tensorPow L (kickGate b) * isingDEvenLayer L * rotLayer2 L b h φ * isingDOddLayer L *
          ((shiftOp L * shiftOp L) * tensorPow L (fieldGate h)) := by rw [hcomm_F]
      _ = tensorPow L (kickGate b) * isingDEvenLayer L * rotLayer2 L b h φ *
          (isingDOddLayer L * (shiftOp L * shiftOp L)) * tensorPow L (fieldGate h) := by
          simp only [Matrix.mul_assoc]
      _ = tensorPow L (kickGate b) * isingDEvenLayer L * rotLayer2 L b h φ *
          ((shiftOp L * shiftOp L) * isingDOddLayer L) * tensorPow L (fieldGate h) := by rw [hcomm_Do]
      _ = tensorPow L (kickGate b) * isingDEvenLayer L *
          (rotLayer2 L b h φ * (shiftOp L * shiftOp L)) * isingDOddLayer L *
          tensorPow L (fieldGate h) := by simp only [Matrix.mul_assoc]
      _ = tensorPow L (kickGate b) * isingDEvenLayer L *
          ((shiftOp L * shiftOp L) * rotLayer2 L b h φ) * isingDOddLayer L *
          tensorPow L (fieldGate h) := by rw [hcomm_R2]
      _ = tensorPow L (kickGate b) * (isingDEvenLayer L * (shiftOp L * shiftOp L)) *
          rotLayer2 L b h φ * isingDOddLayer L * tensorPow L (fieldGate h) := by
          simp only [Matrix.mul_assoc]
      _ = tensorPow L (kickGate b) * ((shiftOp L * shiftOp L) * isingDEvenLayer L) *
          rotLayer2 L b h φ * isingDOddLayer L * tensorPow L (fieldGate h) := by rw [hcomm_De]
      _ = (tensorPow L (kickGate b) * (shiftOp L * shiftOp L)) * isingDEvenLayer L *
          rotLayer2 L b h φ * isingDOddLayer L * tensorPow L (fieldGate h) := by
          simp only [Matrix.mul_assoc]
      _ = ((shiftOp L * shiftOp L) * tensorPow L (kickGate b)) * isingDEvenLayer L *
          rotLayer2 L b h φ * isingDOddLayer L * tensorPow L (fieldGate h) := by rw [hcomm_K]
      _ = (shiftOp L * shiftOp L) * (tensorPow L (kickGate b) * isingDEvenLayer L *
          rotLayer2 L b h φ * isingDOddLayer L * tensorPow L (fieldGate h)) := by
          simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, hU1, ← Matrix.mul_assoc, hU2, Matrix.mul_assoc]

/-- Alternating product state `|u, v, u, v, ...⟩`. -/
noncomputable def altProdState (L : ℕ) (u v : Fin 2 → ℂ) : Config L → ℂ :=
  fun s => ∏ j : Fin L, if j.val % 2 = 0 then u (s j) else v (s j)

lemma isingDEvenLayer_mulVec_dimerEvenState {L : ℕ} (hEven : Even L)
    (u v : Fin 2 → ℂ) :
    (isingDEvenLayer L).mulVec (dimerEvenState L u v) = altProdState L u v := by
  let e : (Fin (L / 2) ⊕ Fin (L / 2)) ≃ Fin L :=
    { toFun := Sum.elim
        (fun m => ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩)
        (fun m => ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)
      invFun := fun j =>
        if j.val % 2 = 0 then
          Sum.inl ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩
        else
          Sum.inr ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩
      left_inv := fun x => by
        cases x with
        | inl m => simp [show (2 * m.val) % 2 = 0 by omega]
        | inr m =>
          simp only [Sum.elim_inr, show (2 * m.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]
          congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun j => by
        dsimp only
        split_ifs with hp
        · ext; simp; omega
        · ext; simp; omega }
  funext s
  rw [isingDEvenLayer_mulVec_local]
  unfold dimerEvenState altProdState
  have hphase : (∏ j : Fin L, if j.val % 2 = 0 then
        Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j))))
      else 1) =
      ∏ m : Fin (L / 2),
        if hm : 2 * m.val + 1 < L then
          Complex.exp (-Complex.I * (Real.pi / 4) *
            (zSign (s ⟨2 * m.val, by omega⟩) * zSign (s ⟨2 * m.val + 1, hm⟩)))
        else 1 := by
    rw [← Fintype.prod_equiv e _ _ (fun _ => rfl), Fintype.prod_sum_type]
    have hright : (∏ m : Fin (L / 2), if (e (Sum.inr m)).val % 2 = 0 then
          Complex.exp (-Complex.I * (Real.pi / 4) *
            (zSign (s (e (Sum.inr m))) * zSign (s (nextSite L (e (Sum.inr m))))))
        else 1) = 1 :=
      Finset.prod_eq_one fun m _ => by
        simp [e]
    rw [hright, mul_one]
    refine Finset.prod_congr rfl fun m _ => ?_
    obtain ⟨k, hk⟩ := hEven
    have hm : 2 * m.val + 1 < L := by omega
    have hnext : nextSite L ⟨2 * m.val, by omega⟩ = ⟨2 * m.val + 1, hm⟩ := by
      ext; simp [nextSite, Nat.mod_eq_of_lt hm]
    simp [e, hm, hnext]
  rw [hphase, ← Finset.prod_mul_distrib]
  have hpair : (∏ m : Fin (L / 2),
        (if hm : 2 * m.val + 1 < L then
          Complex.exp (-Complex.I * (Real.pi / 4) *
            (zSign (s ⟨2 * m.val, by omega⟩) * zSign (s ⟨2 * m.val + 1, hm⟩)))
        else 1) *
        (if hm : 2 * m.val + 1 < L then
          dimerVec u v (s ⟨2 * m.val, by omega⟩) (s ⟨2 * m.val + 1, hm⟩)
        else 1)) =
      ∏ m : Fin (L / 2),
        u (s ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩) *
        v (s ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩) := by
    refine Finset.prod_congr rfl fun m _ => ?_
    obtain ⟨k, hk⟩ := hEven
    have hm : 2 * m.val + 1 < L := by omega
    simp only [hm, dite_eq_left, dimerVec]
    rw [show Complex.exp (-Complex.I * (Real.pi / 4) *
          (zSign (s ⟨2 * m.val, by omega⟩) * zSign (s ⟨2 * m.val + 1, hm⟩))) *
        (Complex.exp (Complex.I * (Real.pi / 4) *
          (zSign (s ⟨2 * m.val, by omega⟩) * zSign (s ⟨2 * m.val + 1, hm⟩))) *
          u (s ⟨2 * m.val, by omega⟩) * v (s ⟨2 * m.val + 1, hm⟩)) =
        (Complex.exp (-Complex.I * (Real.pi / 4) *
          (zSign (s ⟨2 * m.val, by omega⟩) * zSign (s ⟨2 * m.val + 1, hm⟩))) *
         Complex.exp (Complex.I * (Real.pi / 4) *
          (zSign (s ⟨2 * m.val, by omega⟩) * zSign (s ⟨2 * m.val + 1, hm⟩)))) *
        (u (s ⟨2 * m.val, by omega⟩) * v (s ⟨2 * m.val + 1, hm⟩)) by ring]
    rw [← Complex.exp_add, show _ + _ = (0 : ℂ) by ring, Complex.exp_zero, one_mul]
  rw [hpair, ← Fintype.prod_equiv e _ _ (fun _ => rfl), Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp [e]

lemma siteLayer_mulVec_altProdState (L : ℕ)
    (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ)
    (g₁ g₂ : Fin 2 → ℂ)
    (heven : ∀ j : Fin L, j.val % 2 = 0 → (f j).mulVec u = g₁)
    (hodd : ∀ j : Fin L, j.val % 2 = 1 → (f j).mulVec v = g₂) :
    (siteLayer L f).mulVec (altProdState L u v) = altProdState L g₁ g₂ := by
  funext s
  simp only [Matrix.mulVec, dotProduct, siteLayer, altProdState, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j a => f j (s j) a * if j.val % 2 = 0 then u a else v a)]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hp : j.val % 2 = 0
  · simp only [hp, ite_true]
    simpa [Matrix.mulVec, dotProduct] using congrFun (heven j hp) (s j)
  · have hp1 : j.val % 2 = 1 := by omega
    simp only [hp, ite_false]
    simpa [Matrix.mulVec, dotProduct] using congrFun (hodd j hp1) (s j)

lemma tensorPow_mulVec_altProdState (L : ℕ)
    (V : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    (tensorPow L V).mulVec (altProdState L u v) = altProdState L (V.mulVec u) (V.mulVec v) :=
  siteLayer_mulVec_altProdState L (fun _ => V) u v _ _ (fun _ _ => rfl) (fun _ _ => rfl)


end StrictCounterexample
end StrongETHCircuits.Perturbation
