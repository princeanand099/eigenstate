import ChallengeDefs
import CliffordETH.CartierChevalley
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace CliffordETH
open scoped Matrix ComplexOrder

/-! ## 1. Roots of Unity, Single-Qudit Weyl Matrices, and Cocycles -/

section SingleQudit

variable {ℓ : ℕ}

lemma omega_eq_exp (ℓ : ℕ) :
    omega ℓ = Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ)) := rfl

lemma omega_norm (ℓ : ℕ) : ‖omega ℓ‖ = 1 := by
  unfold omega
  rw [show (2 * (Real.pi : ℂ) * Complex.I / (ℓ : ℂ)) =
    ((2 * Real.pi / (ℓ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma omega_ne_zero (ℓ : ℕ) : omega ℓ ≠ 0 := by
  unfold omega
  exact Complex.exp_ne_zero _

lemma omega_pow_self (ℓ : ℕ) (hℓ : ℓ ≠ 0) : omega ℓ ^ ℓ = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  have hℓc : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  rw [show (ℓ : ℂ) * (2 * Real.pi * Complex.I / (ℓ : ℂ)) = 2 * Real.pi * Complex.I by
    field_simp [hℓc]]
  exact Complex.exp_two_pi_mul_I

lemma omega_star (ℓ : ℕ) : starRingEnd ℂ (omega ℓ) = (omega ℓ)⁻¹ := by
  have hnorm : ‖omega ℓ‖ = 1 := omega_norm ℓ
  have hmul : omega ℓ * starRingEnd ℂ (omega ℓ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  exact (eq_inv_of_mul_eq_one_right hmul)

lemma omega_pow_zmod_add [NeZero ℓ] (a b : ZMod ℓ) :
    omega ℓ ^ (a + b).val = omega ℓ ^ a.val * omega ℓ ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  have h := Nat.div_add_mod (a.val + b.val) ℓ
  conv_rhs => rw [← h, pow_add, pow_mul, omega_pow_self ℓ (NeZero.ne ℓ), one_pow, one_mul]

lemma omega_pow_zmod_natMul [NeZero ℓ] (n : ℕ) (a : ZMod ℓ) :
    omega ℓ ^ ((n : ZMod ℓ) * a).val = (omega ℓ ^ a.val) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, omega_pow_zmod_add, ih, pow_succ]

lemma omega_pow_zmod_mul [NeZero ℓ] (a b : ZMod ℓ) :
    omega ℓ ^ (a * b).val = (omega ℓ ^ a.val) ^ b.val := by
  have hb : (b.val : ZMod ℓ) = b := ZMod.natCast_zmod_val b
  conv_lhs => rw [mul_comm, ← hb]
  exact omega_pow_zmod_natMul b.val a

lemma omega_pow_zmod_neg [NeZero ℓ] (a : ZMod ℓ) :
    omega ℓ ^ (-a).val = (omega ℓ ^ a.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← omega_pow_zmod_add, neg_add_cancel, ZMod.val_zero, pow_zero]

lemma omega_pow_zmod_sub [NeZero ℓ] (a b : ZMod ℓ) :
    omega ℓ ^ (a - b).val = omega ℓ ^ a.val * (omega ℓ ^ b.val)⁻¹ := by
  rw [sub_eq_add_neg, omega_pow_zmod_add, omega_pow_zmod_neg]

lemma omega_pow_zmod_eq_one_iff [NeZero ℓ] (a : ZMod ℓ) :
    omega ℓ ^ a.val = 1 ↔ a = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < a.val := Nat.pos_of_ne_zero fun hz => hne ((ZMod.val_eq_zero a).mp hz)
    have hlt : a.val < ℓ := ZMod.val_lt a
    unfold omega at h
    rw [← Complex.exp_nat_mul] at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hℓc : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrat : (a.val : ℂ) / (ℓ : ℂ) = (n : ℂ) := by
      have : (a.val : ℂ) / (ℓ : ℂ) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        calc
          (a.val : ℂ) / (ℓ : ℂ) * (2 * Real.pi * Complex.I)
            = (a.val : ℂ) * (2 * Real.pi * Complex.I / (ℓ : ℂ)) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      exact mul_right_cancel₀ hpi this
    have heq : (a.val : ℤ) = n * (ℓ : ℤ) := by
      have : (a.val : ℂ) = (n : ℂ) * (ℓ : ℂ) := (div_eq_iff hℓc).mp hrat
      exact_mod_cast this
    have : (ℓ : ℤ) ∣ (a.val : ℤ) := ⟨n, by linarith⟩
    have hdvd : ℓ ∣ a.val := Int.natCast_dvd_natCast.mp this
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hlt)
  · intro h; subst h; simp

lemma omega_two : omega 2 = -1 := by
  unfold omega
  rw [show (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

lemma two_inv_mul_two_zmod [Fact (Nat.Prime ℓ)] (hℓ : ℓ ≠ 2) :
    (2 : ZMod ℓ)⁻¹ * 2 = 1 := by
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h
    have hprime : Nat.Prime ℓ := Fact.out
    have := (Nat.dvd_prime Nat.prime_two).mp hdvd
    rcases this with rfl | rfl
    · exact hprime.ne_one rfl
    · exact hℓ rfl
  exact inv_mul_cancel₀ h2ne

lemma singleWeylCocycle_zero_left (ℓ : ℕ) [NeZero ℓ] (x z : ZMod ℓ) :
    singleWeylCocycle ℓ 0 0 x z = 1 := by
  unfold singleWeylCocycle
  split_ifs with h2
  · subst h2
    simp only [ZMod.val_zero, zero_mul, zero_add, mul_zero]
    have : Complex.I ^ (x.val * z.val) * (-Complex.I) ^ (x.val * z.val) = 1 := by
      rw [← mul_pow]; norm_num
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  · simp

lemma singleWeylCocycle_zero_right (ℓ : ℕ) [NeZero ℓ] (x z : ZMod ℓ) :
    singleWeylCocycle ℓ x z 0 0 = 1 := by
  unfold singleWeylCocycle
  split_ifs with h2
  · subst h2
    simp only [ZMod.val_zero, add_zero, mul_zero, pow_zero, mul_one]
    rw [← mul_pow]; norm_num
  · simp

lemma singleWeylCocycle_norm (ℓ : ℕ) [NeZero ℓ] (x1 z1 x2 z2 : ZMod ℓ) :
    ‖singleWeylCocycle ℓ x1 z1 x2 z2‖ = 1 := by
  unfold singleWeylCocycle
  split_ifs with h2
  · simp [norm_pow, Complex.norm_I]
  · simp [norm_pow, omega_norm]

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_val_zero : ((0 : ZMod 2).val) = 0 := rfl
lemma zmod2_val_one : ((1 : ZMod 2).val) = 1 := rfl
lemma zmod2_neg_zero : (-(0 : ZMod 2)) = 0 := rfl
lemma zmod2_neg_one : (-(1 : ZMod 2)) = 1 := rfl
lemma zmod2_add_00 : ((0 : ZMod 2) + 0) = 0 := rfl
lemma zmod2_add_01 : ((0 : ZMod 2) + 1) = 1 := rfl
lemma zmod2_add_10 : ((1 : ZMod 2) + 0) = 1 := rfl
lemma zmod2_add_11 : ((1 : ZMod 2) + 1) = 0 := rfl
lemma zmod2_sub_00 : ((0 : ZMod 2) - 0) = 0 := rfl
lemma zmod2_sub_01 : ((0 : ZMod 2) - 1) = 1 := rfl
lemma zmod2_sub_10 : ((1 : ZMod 2) - 0) = 1 := rfl
lemma zmod2_sub_11 : ((1 : ZMod 2) - 1) = 0 := rfl
lemma zmod2_mul_00 : ((0 : ZMod 2) * 0) = 0 := rfl
lemma zmod2_mul_01 : ((0 : ZMod 2) * 1) = 0 := rfl
lemma zmod2_mul_10 : ((1 : ZMod 2) * 0) = 0 := rfl
lemma zmod2_mul_11 : ((1 : ZMod 2) * 1) = 1 := rfl

local macro "zmod2_simp" : tactic =>
  `(tactic| (simp only [zmod2_neg_zero, zmod2_neg_one, zmod2_add_00, zmod2_add_01, zmod2_add_10,
    zmod2_add_11, zmod2_sub_00, zmod2_sub_01, zmod2_sub_10, zmod2_sub_11, zmod2_mul_00,
    zmod2_mul_01, zmod2_mul_10, zmod2_mul_11, zmod2_val_zero, zmod2_val_one,
    Complex.conj_I, map_neg, map_one, map_pow, map_mul]; norm_num))

lemma singleWeylCocycle_neg_self (ℓ : ℕ) [NeZero ℓ] (x z : ZMod ℓ) :
    singleWeylCocycle ℓ (-x) (-z) x z = 1 := by
  unfold singleWeylCocycle
  split_ifs with h2
  · subst h2
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one z with rfl | rfl <;> zmod2_simp
  · simp [mul_comm, sub_self]

lemma singleWeylCocycle_comm_ratio [Fact (Nat.Prime ℓ)] (x1 z1 x2 z2 : ZMod ℓ) :
    singleWeylCocycle ℓ x1 z1 x2 z2 =
      omega ℓ ^ (z1 * x2 - x1 * z2).val * singleWeylCocycle ℓ x2 z2 x1 z1 := by
  by_cases h2 : ℓ = 2
  · subst h2
    rw [omega_two]
    simp only [singleWeylCocycle, ↓reduceIte]
    rcases zmod2_eq_zero_or_one x1 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one z1 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one x2 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one z2 with rfl | rfl <;> zmod2_simp
  · simp only [singleWeylCocycle, ite_eq_right h2]
    rw [← omega_pow_zmod_add]
    congr 2
    have hinv : (2 : ZMod ℓ)⁻¹ * 2 = 1 := two_inv_mul_two_zmod h2
    linear_combination (z1 * x2 - x1 * z2) * hinv

lemma singleWeylCocycle_comm [Fact (Nat.Prime ℓ)] {x1 z1 x2 z2 : ZMod ℓ}
    (h : z1 * x2 - x1 * z2 = 0) :
    singleWeylCocycle ℓ x1 z1 x2 z2 = singleWeylCocycle ℓ x2 z2 x1 z1 := by
  rw [singleWeylCocycle_comm_ratio, h, ZMod.val_zero, pow_zero, one_mul]

lemma singleWeylCocycle_star (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (x1 z1 x2 z2 : ZMod ℓ) :
    starRingEnd ℂ (singleWeylCocycle ℓ x1 z1 x2 z2) =
      singleWeylCocycle ℓ (-x2) (-z2) (-x1) (-z1) := by
  by_cases h2 : ℓ = 2
  · subst h2
    simp only [singleWeylCocycle, ↓reduceIte]
    rcases zmod2_eq_zero_or_one x1 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one z1 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one x2 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one z2 with rfl | rfl <;> zmod2_simp
  · simp only [singleWeylCocycle, ite_eq_right h2, map_pow, omega_star, inv_pow,
      ← omega_pow_zmod_neg]
    congr 2
    ring

lemma singleQuditWeyl_mul [Fact (Nat.Prime ℓ)] (x1 z1 x2 z2 : ZMod ℓ) :
    singleQuditWeyl ℓ x1 z1 * singleQuditWeyl ℓ x2 z2 =
      singleWeylCocycle ℓ x1 z1 x2 z2 • singleQuditWeyl ℓ (x1 + x2) (z1 + z2) := by
  ext j k
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (k + x2)]
  · by_cases hjk : j = k + (x1 + x2)
    · have hj : j = k + x2 + x1 := by rw [hjk]; ring
      simp only [singleQuditWeyl, singleWeylCocycle, hj, ↓reduceIte,
        show k + x2 + x1 = k + (x1 + x2) by ring]
      split_ifs with h2
      · subst h2
        have hI : (-Complex.I) ^ ((x1 + x2).val * (z1 + z2).val) *
            Complex.I ^ ((x1 + x2).val * (z1 + z2).val) = 1 := by
          rw [← mul_pow]; norm_num
        have hm1_add : ∀ a b : ZMod 2, (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
          intro a b; rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b with rfl | rfl <;> zmod2_simp
        have hm1_mul : ∀ a b : ZMod 2, (-1 : ℂ) ^ (a * b).val = (-1 : ℂ) ^ (a.val * b.val) := by
          intro a b; rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
            simp only [zmod2_mul_00, zmod2_mul_01, zmod2_mul_10, zmod2_mul_11,
              zmod2_val_zero, zmod2_val_one]
        have hpow_z : (-1 : ℂ) ^ (z1.val * (k + x2).val) =
            (-1 : ℂ) ^ (z1.val * k.val) * (-1 : ℂ) ^ (z1.val * x2.val) := by
          rw [← hm1_mul, ← hm1_mul, ← hm1_mul, mul_add, hm1_add]
        have hpow_k : (-1 : ℂ) ^ ((z1 + z2).val * k.val) =
            (-1 : ℂ) ^ (z1.val * k.val) * (-1 : ℂ) ^ (z2.val * k.val) := by
          rw [← hm1_mul, ← hm1_mul, ← hm1_mul, add_mul, hm1_add]
        rw [hpow_z, hpow_k, pow_add]
        calc
          Complex.I ^ (x1.val * z1.val) *
              ((-1 : ℂ) ^ (z1.val * k.val) * (-1 : ℂ) ^ (z1.val * x2.val)) *
              (Complex.I ^ (x2.val * z2.val) * (-1 : ℂ) ^ (z2.val * k.val))
            = Complex.I ^ (x1.val * z1.val) * Complex.I ^ (x2.val * z2.val) *
                (-1 : ℂ) ^ (z1.val * x2.val) *
                ((-1 : ℂ) ^ (z1.val * k.val) * (-1 : ℂ) ^ (z2.val * k.val)) *
                ((-Complex.I) ^ ((x1 + x2).val * (z1 + z2).val) *
                  Complex.I ^ ((x1 + x2).val * (z1 + z2).val)) := by rw [hI, mul_one]; ring
          _ = _ := by ring
      · rw [← omega_pow_zmod_add, ← omega_pow_zmod_add]
        congr 2
        have hinv : (2 : ZMod ℓ)⁻¹ * 2 = 1 := two_inv_mul_two_zmod h2
        linear_combination -(z1 * x2) * hinv
    · have hj : j ≠ k + x2 + x1 := fun h => hjk (by rw [h]; ring)
      simp [singleQuditWeyl, hj, hjk]
  · intro r _ hr
    simp [singleQuditWeyl, hr]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma singleQuditWeyl_ne_zero [Fact (Nat.Prime ℓ)] (x z : ZMod ℓ) :
    singleQuditWeyl ℓ x z ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_fun h x) 0
  simp only [singleQuditWeyl, zero_add, ↓reduceIte, Matrix.zero_apply] at h0
  split_ifs at h0 with h2
  · have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    exact mul_ne_zero (pow_ne_zero _ hI) (pow_ne_zero _ (by norm_num)) h0
  · exact pow_ne_zero _ (omega_ne_zero ℓ) h0

lemma singleWeylCocycle_cocycle [Fact (Nat.Prime ℓ)] (x1 z1 x2 z2 x3 z3 : ZMod ℓ) :
    singleWeylCocycle ℓ x1 z1 x2 z2 * singleWeylCocycle ℓ (x1 + x2) (z1 + z2) x3 z3 =
      singleWeylCocycle ℓ x2 z2 x3 z3 * singleWeylCocycle ℓ x1 z1 (x2 + x3) (z2 + z3) := by
  have hlhs : (singleQuditWeyl ℓ x1 z1 * singleQuditWeyl ℓ x2 z2) * singleQuditWeyl ℓ x3 z3 =
      (singleWeylCocycle ℓ x1 z1 x2 z2 * singleWeylCocycle ℓ (x1 + x2) (z1 + z2) x3 z3) •
        singleQuditWeyl ℓ (x1 + x2 + x3) (z1 + z2 + z3) := by
    rw [singleQuditWeyl_mul, Matrix.smul_mul, singleQuditWeyl_mul, smul_smul]
  have hrhs : singleQuditWeyl ℓ x1 z1 * (singleQuditWeyl ℓ x2 z2 * singleQuditWeyl ℓ x3 z3) =
      (singleWeylCocycle ℓ x2 z2 x3 z3 * singleWeylCocycle ℓ x1 z1 (x2 + x3) (z2 + z3)) •
        singleQuditWeyl ℓ (x1 + x2 + x3) (z1 + z2 + z3) := by
    rw [singleQuditWeyl_mul, Matrix.mul_smul, singleQuditWeyl_mul, smul_smul,
      add_assoc x1 x2 x3, add_assoc z1 z2 z3]
  rw [Matrix.mul_assoc] at hlhs
  have heq := hlhs.symm.trans hrhs
  exact smul_left_injective ℂ (singleQuditWeyl_ne_zero _ _) heq

lemma singleQuditWeyl_zero (ℓ : ℕ) [NeZero ℓ] :
    singleQuditWeyl ℓ 0 0 = 1 := by
  ext j k
  unfold singleQuditWeyl
  by_cases h : j = k
  · subst h
    simp [Matrix.one_apply_eq]
  · simp [Matrix.one_apply_ne h, h]

lemma singleQuditWeyl_conjTranspose [Fact (Nat.Prime ℓ)] (x z : ZMod ℓ) :
    (singleQuditWeyl ℓ x z)ᴴ = singleQuditWeyl ℓ (-x) (-z) := by
  ext j k
  rw [Matrix.conjTranspose_apply]
  change starRingEnd ℂ (singleQuditWeyl ℓ x z k j) = singleQuditWeyl ℓ (-x) (-z) j k
  unfold singleQuditWeyl
  by_cases h : k = j + x
  · have h' : j = k + -x := by rw [h]; ring
    rw [ite_eq_left h, ite_eq_left h']
    subst h
    split_ifs with h2
    · subst h2
      rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one z with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one j with rfl | rfl <;> zmod2_simp
    · simp only [map_pow, omega_star, inv_pow, ← omega_pow_zmod_neg]
      congr 2
      have hinv : (2 : ZMod ℓ)⁻¹ * 2 = 1 := two_inv_mul_two_zmod h2
      linear_combination -(x * z) * hinv
  · have h' : j ≠ k + -x := fun heq => h (by rw [heq]; ring)
    simp [h, h']

lemma singleQuditWeyl_trace [Fact (Nat.Prime ℓ)] (x z : ZMod ℓ) :
    Matrix.trace (singleQuditWeyl ℓ x z) = if x = 0 ∧ z = 0 then (ℓ : ℂ) else 0 := by
  unfold Matrix.trace Matrix.diag singleQuditWeyl
  by_cases hx : x = 0
  · subst hx
    simp only [add_zero, ↓reduceIte, zero_mul, ZMod.val_zero, pow_zero, one_mul, true_and,
      mul_zero, zero_add]
    by_cases hz : z = 0
    · subst hz; simp [ZMod.card]
    · simp only [hz, ↓reduceIte]
      split_ifs with h2
      · subst h2
        have hz1 : z = 1 := by fin_cases z; exact absurd rfl hz; rfl
        rw [hz1]
        change ∑ k : Fin 2, (-1 : ℂ) ^ (1 * k.val) = 0
        norm_num [Fin.sum_univ_two]
      · have hsum : ∑ k : ZMod ℓ, omega ℓ ^ (z * k).val =
            ∑ k : ZMod ℓ, (omega ℓ ^ z.val) ^ k.val := by
          apply Finset.sum_congr rfl; intro k _
          exact omega_pow_zmod_mul z k
        rw [hsum]
        have hfin : ∑ k : ZMod ℓ, (omega ℓ ^ z.val) ^ k.val =
            ∑ k ∈ Finset.range ℓ, (omega ℓ ^ z.val) ^ k := by
          refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
          · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
          · intro k1 _ k2 _ h; exact ZMod.val_injective ℓ h
          · intro n hn; exact ⟨(n : ZMod ℓ), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩
          · intro _ _; rfl
        rw [hfin, geom_sum_eq (by intro h; exact hz ((omega_pow_zmod_eq_one_iff z).mp h)),
          ← pow_mul, mul_comm z.val ℓ, pow_mul, omega_pow_self ℓ (NeZero.ne ℓ), one_pow,
          sub_self, zero_div]
  · simp [hx]

end SingleQudit

/-! ## 2. Multi-Qudit Weyl Cocycle Algebra -/

section MultiQuditCocycle

variable {ℓ d m : ℕ}

lemma weylCocycle_eq_prod_of_subset [NeZero ℓ] {u w : PauliVec ℓ d m}
    {S : Finset (Fin d → ℤ)} (hS : pairSupport u w ⊆ S) :
    weylCocycle u w =
      ∏ a ∈ S, ∏ q : Fin m,
        singleWeylCocycle ℓ
          ((u (Sum.inl q)).coeff a) ((u (Sum.inr q)).coeff a)
          ((w (Sum.inl q)).coeff a) ((w (Sum.inr q)).coeff a) := by
  unfold weylCocycle
  apply Finset.prod_subset hS
  intro a _ ha
  apply Finset.prod_eq_one
  intro q _
  have hzero : ∀ i : Fin m ⊕ Fin m, (u i).coeff a = 0 ∧ (w i).coeff a = 0 := by
    intro i
    have hnot : a ∉ (u i).coeff.support ∪ (w i).coeff.support := fun hm =>
      ha (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)
    rw [Finset.mem_union, not_or] at hnot
    exact ⟨Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2⟩
  rw [(hzero (Sum.inl q)).1, (hzero (Sum.inr q)).1, (hzero (Sum.inl q)).2, (hzero (Sum.inr q)).2]
  exact singleWeylCocycle_zero_left ℓ 0 0

@[simp]
lemma weylCocycle_zero_left [NeZero ℓ] (w : PauliVec ℓ d m) :
    weylCocycle 0 w = 1 := by
  unfold weylCocycle
  apply Finset.prod_eq_one; intro a _
  apply Finset.prod_eq_one; intro q _
  exact singleWeylCocycle_zero_left ℓ _ _

@[simp]
lemma weylCocycle_zero_right [NeZero ℓ] (u : PauliVec ℓ d m) :
    weylCocycle u 0 = 1 := by
  unfold weylCocycle
  apply Finset.prod_eq_one; intro a _
  apply Finset.prod_eq_one; intro q _
  exact singleWeylCocycle_zero_right ℓ _ _

lemma weylCocycle_norm [NeZero ℓ] (u w : PauliVec ℓ d m) :
    ‖weylCocycle u w‖ = 1 := by
  unfold weylCocycle
  rw [norm_prod]
  apply Finset.prod_eq_one; intro a _
  rw [norm_prod]
  apply Finset.prod_eq_one; intro q _
  exact singleWeylCocycle_norm ℓ _ _ _ _

lemma weylCocycle_neg_self [NeZero ℓ] (u : PauliVec ℓ d m) :
    weylCocycle (-u) u = 1 := by
  unfold weylCocycle
  apply Finset.prod_eq_one; intro a _
  apply Finset.prod_eq_one; intro q _
  change singleWeylCocycle ℓ (-(u (Sum.inl q)).coeff a) (-(u (Sum.inr q)).coeff a)
    ((u (Sum.inl q)).coeff a) ((u (Sum.inr q)).coeff a) = 1
  exact singleWeylCocycle_neg_self ℓ _ _

lemma weylCocycle_star [Fact (Nat.Prime ℓ)] (u w : PauliVec ℓ d m) :
    starRingEnd ℂ (weylCocycle u w) = weylCocycle (-w) (-u) := by
  let S := pairSupport u w ∪ pairSupport (-w) (-u)
  rw [weylCocycle_eq_prod_of_subset (Finset.subset_union_left : pairSupport u w ⊆ S),
    weylCocycle_eq_prod_of_subset (Finset.subset_union_right : pairSupport (-w) (-u) ⊆ S)]
  simp only [map_prod]
  apply Finset.prod_congr rfl; intro a _
  apply Finset.prod_congr rfl; intro q _
  exact singleWeylCocycle_star ℓ _ _ _ _

lemma weylCocycle_cocycle [Fact (Nat.Prime ℓ)] (u v w : PauliVec ℓ d m) :
    weylCocycle u v * weylCocycle (u + v) w =
      weylCocycle v w * weylCocycle u (v + w) := by
  let S := pairSupport u v ∪ pairSupport (u + v) w ∪ pairSupport v w ∪ pairSupport u (v + w)
  have h1 : pairSupport u v ⊆ S := by intro a ha; simp [S, ha]
  have h2 : pairSupport (u + v) w ⊆ S := by intro a ha; simp [S, ha]
  have h3 : pairSupport v w ⊆ S := by intro a ha; simp [S, ha]
  have h4 : pairSupport u (v + w) ⊆ S := by intro a ha; simp [S, ha]
  rw [weylCocycle_eq_prod_of_subset h1, weylCocycle_eq_prod_of_subset h2,
    weylCocycle_eq_prod_of_subset h3, weylCocycle_eq_prod_of_subset h4,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro a _
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro q _
  exact singleWeylCocycle_cocycle _ _ _ _ _ _

lemma symplecticPairing_eq_sum_support (u w : PauliVec ℓ d m) :
    symplecticPairing u w =
      ∑ a ∈ pairSupport u w, ∑ q : Fin m,
        ((u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a -
         (u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a) := by
  unfold symplecticPairing
  have hcoeff : ∀ (f g : LaurentPoly ℓ d),
      (antipode f * g).coeff 0 =
        ∑ a ∈ f.coeff.support ∪ g.coeff.support, f.coeff a * g.coeff a := by
    intro f g
    have h1 : (antipode f * g).coeff 0 = ∑ a ∈ f.coeff.support, f.coeff a * g.coeff a := by
      conv_lhs => rw [laurent_eq_sum_support f]
      rw [map_sum, Finset.sum_mul, laurent_coeff_sum]
      apply Finset.sum_congr rfl; intro a _
      have hant : antipode (f.coeff a • shiftMonomial (ℓ := ℓ) a) =
          f.coeff a • shiftMonomial (-a) := by
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro b
        rw [antipode_apply_coeff]
        change (f.coeff a) * (shiftMonomial a).coeff (-b) = (f.coeff a) * (shiftMonomial (-a)).coeff b
        congr 1
        change Finsupp.single a (1 : ZMod ℓ) (-b) = Finsupp.single (-a) (1 : ZMod ℓ) b
        simp only [Finsupp.single_apply]
        by_cases h : a = -b
        · subst h; simp
        · have h' : -a ≠ b := fun heq => h (by simpa using congr_arg Neg.neg heq)
          simp [h, h']
      rw [hant, smul_mul_assoc]
      change f.coeff a * (shiftMonomial (-a) * g).coeff 0 = f.coeff a * g.coeff a
      rw [shiftMonomial_mul_coeff]
      simp
    rw [h1]
    apply Finset.sum_subset Finset.subset_union_left
    intro a _ ha
    rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
  have hsum_J :
      (∑ i : Fin m ⊕ Fin m, ∑ j : Fin m ⊕ Fin m,
        antipode (u i) * Matrix.J (Fin m) (LaurentPoly ℓ d) i j * w j).coeff 0 =
      ∑ q : Fin m,
        ((antipode (u (Sum.inr q)) * w (Sum.inl q)).coeff 0 -
         (antipode (u (Sum.inl q)) * w (Sum.inr q)).coeff 0) := by
    rw [laurent_coeff_sum]
    simp_rw [Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    simp only [Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      Matrix.neg_apply, Matrix.one_apply, mul_ite, mul_neg, mul_one, ite_mul, neg_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, laurent_coeff_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _
    have hneg_sum : ∑ x : Fin m, (-if q = x then antipode (u (Sum.inl q)) * w (Sum.inr x) else 0).coeff 0 =
        -((antipode (u (Sum.inl q)) * w (Sum.inr q)).coeff 0) := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [hneg_sum]
    ring
  rw [hsum_J]
  have hsub : ∀ q : Fin m,
      (antipode (u (Sum.inr q)) * w (Sum.inl q)).coeff 0 -
        (antipode (u (Sum.inl q)) * w (Sum.inr q)).coeff 0 =
      ∑ a ∈ pairSupport u w,
        ((u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a -
         (u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a) := by
    intro q
    rw [hcoeff, hcoeff]
    have hs1 : (u (Sum.inr q)).coeff.support ∪ (w (Sum.inl q)).coeff.support ⊆ pairSupport u w := by
      intro a ha
      rw [Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact Finset.mem_biUnion.mpr ⟨Sum.inr q, Finset.mem_univ _, Finset.mem_union_left _ ha⟩
      · exact Finset.mem_biUnion.mpr ⟨Sum.inl q, Finset.mem_univ _, Finset.mem_union_right _ ha⟩
    have hs2 : (u (Sum.inl q)).coeff.support ∪ (w (Sum.inr q)).coeff.support ⊆ pairSupport u w := by
      intro a ha
      rw [Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact Finset.mem_biUnion.mpr ⟨Sum.inl q, Finset.mem_univ _, Finset.mem_union_left _ ha⟩
      · exact Finset.mem_biUnion.mpr ⟨Sum.inr q, Finset.mem_univ _, Finset.mem_union_right _ ha⟩
    have he1 : ∑ a ∈ (u (Sum.inr q)).coeff.support ∪ (w (Sum.inl q)).coeff.support,
        (u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a =
      ∑ a ∈ pairSupport u w, (u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a := by
      apply Finset.sum_subset hs1
      intro a _ ha
      rw [Finset.mem_union, not_or] at ha
      rw [Finsupp.notMem_support_iff.mp ha.1, zero_mul]
    have he2 : ∑ a ∈ (u (Sum.inl q)).coeff.support ∪ (w (Sum.inr q)).coeff.support,
        (u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a =
      ∑ a ∈ pairSupport u w, (u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a := by
      apply Finset.sum_subset hs2
      intro a _ ha
      rw [Finset.mem_union, not_or] at ha
      rw [Finsupp.notMem_support_iff.mp ha.1, zero_mul]
    rw [he1, he2, ← Finset.sum_sub_distrib]
  simp_rw [hsub]
  exact Finset.sum_comm

lemma omega_pow_zmod_sum {α : Type} [NeZero ℓ] (s : Finset α) (f : α → ZMod ℓ) :
    omega ℓ ^ (∑ x ∈ s, f x).val = ∏ x ∈ s, omega ℓ ^ (f x).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, omega_pow_zmod_add, ih]

lemma weylCocycle_comm_ratio [Fact (Nat.Prime ℓ)] (u w : PauliVec ℓ d m) :
    weylCocycle u w = omega ℓ ^ (symplecticPairing u w).val * weylCocycle w u := by
  have hps : pairSupport w u = pairSupport u w := by
    unfold pairSupport
    apply Finset.biUnion_congr rfl
    intro i _
    exact Finset.union_comm _ _
  rw [weylCocycle, weylCocycle, hps, symplecticPairing_eq_sum_support]
  have hpo : omega ℓ ^
      (∑ a ∈ pairSupport u w, ∑ q : Fin m,
        ((u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a -
         (u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a)).val =
      ∏ a ∈ pairSupport u w, ∏ q : Fin m,
        omega ℓ ^
          ((u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a -
           (u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a).val := by
    rw [omega_pow_zmod_sum]
    apply Finset.prod_congr rfl; intro a _
    exact omega_pow_zmod_sum _ _
  rw [hpo, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro a _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro q _
  exact singleWeylCocycle_comm_ratio _ _ _ _

lemma weylCocycle_comm [Fact (Nat.Prime ℓ)] {u w : PauliVec ℓ d m}
    (h : symplecticPairing u w = 0) :
    weylCocycle u w = weylCocycle w u := by
  rw [weylCocycle_comm_ratio, h, ZMod.val_zero, pow_zero, one_mul]

lemma weylCocycle_shiftVec [NeZero ℓ] (a : Fin d → ℤ) (u w : PauliVec ℓ d m) :
    weylCocycle (shiftVec a u) (shiftVec a w) = weylCocycle u w := by
  let S := (pairSupport u w).image (· + a)
  have hS : pairSupport (shiftVec a u) (shiftVec a w) ⊆ S := by
    intro b hb
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
    refine Finset.mem_image.mpr ⟨b - a, ?_, sub_add_cancel b a⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_union] at hi ⊢
    rcases hi with hi | hi
    · left; simpa [shiftVec, shiftMonomial_mul_coeff, Finsupp.mem_support_iff] using hi
    · right; simpa [shiftVec, shiftMonomial_mul_coeff, Finsupp.mem_support_iff] using hi
  rw [weylCocycle_eq_prod_of_subset hS, weylCocycle]
  rw [Finset.prod_image (fun x _ y _ h => add_right_cancel h)]
  apply Finset.prod_congr rfl; intro b _
  apply Finset.prod_congr rfl; intro q _
  simp [shiftVec, shiftMonomial_mul_coeff]

lemma weylCocycle_disjoint [NeZero ℓ] {u w : PauliVec ℓ d m}
    (hdisj : ∀ a : Fin d → ℤ, (∃ i, (u i).coeff a ≠ 0) → (∀ i, (w i).coeff a = 0)) :
    weylCocycle u w = 1 := by
  unfold weylCocycle
  apply Finset.prod_eq_one; intro a _
  apply Finset.prod_eq_one; intro q _
  by_cases hu : ∃ i, (u i).coeff a ≠ 0
  · have hw := hdisj a hu
    rw [hw (Sum.inl q), hw (Sum.inr q)]
    exact singleWeylCocycle_zero_right ℓ _ _
  · push Not at hu
    rw [hu (Sum.inl q), hu (Sum.inr q)]
    exact singleWeylCocycle_zero_left ℓ _ _

lemma weylCocycle_eq_inv_star [NeZero ℓ] (u w : PauliVec ℓ d m) :
    (weylCocycle u w)⁻¹ = starRingEnd ℂ (weylCocycle u w) := by
  have hmul : weylCocycle u w * starRingEnd ℂ (weylCocycle u w) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, weylCocycle_norm]
    norm_num
  exact (eq_inv_of_mul_eq_one_right hmul).symm

/-- Key cocycle factorization identity used in the positive-definiteness proof of
stabilizer states (`lem:chainstab`). -/
lemma weylCocycle_shift_factor [Fact (Nat.Prime ℓ)] (u₀ a b : PauliVec ℓ d m) :
    weylCocycle (-(u₀ + a)) (u₀ + b) =
      weylCocycle u₀ a * starRingEnd ℂ (weylCocycle u₀ b) * weylCocycle (-a) b := by
  have hsingle : ∀ (x0 z0 xa za xb zb : ZMod ℓ),
      singleWeylCocycle ℓ (-(x0 + xa)) (-(z0 + za)) (x0 + xb) (z0 + zb) =
        singleWeylCocycle ℓ x0 z0 xa za *
          starRingEnd ℂ (singleWeylCocycle ℓ x0 z0 xb zb) *
          singleWeylCocycle ℓ (-xa) (-za) xb zb := by
    intro x0 z0 xa za xb zb
    have hconj : singleQuditWeyl ℓ (x0 + xa) (z0 + za) =
        (singleWeylCocycle ℓ x0 z0 xa za)⁻¹ •
          (singleQuditWeyl ℓ x0 z0 * singleQuditWeyl ℓ xa za) := by
      rw [singleQuditWeyl_mul, smul_smul, inv_mul_cancel₀ (by
        intro h; have := singleWeylCocycle_norm ℓ x0 z0 xa za; simp [h] at this), one_smul]
    have hconj2 : singleQuditWeyl ℓ (x0 + xb) (z0 + zb) =
        (singleWeylCocycle ℓ x0 z0 xb zb)⁻¹ •
          (singleQuditWeyl ℓ x0 z0 * singleQuditWeyl ℓ xb zb) := by
      rw [singleQuditWeyl_mul, smul_smul, inv_mul_cancel₀ (by
        intro h; have := singleWeylCocycle_norm ℓ x0 z0 xb zb; simp [h] at this), one_smul]
    have hinv_eq : ∀ x1 z1 x2 z2 : ZMod ℓ,
        starRingEnd ℂ (singleWeylCocycle ℓ x1 z1 x2 z2)⁻¹ = singleWeylCocycle ℓ x1 z1 x2 z2 := by
      intro x1 z1 x2 z2
      have hmul : singleWeylCocycle ℓ x1 z1 x2 z2 *
          starRingEnd ℂ (singleWeylCocycle ℓ x1 z1 x2 z2) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, singleWeylCocycle_norm]; norm_num
      rw [map_inv₀, eq_inv_of_mul_eq_one_right hmul, inv_inv]
    have hstar_inv : (singleWeylCocycle ℓ x0 z0 xb zb)⁻¹ =
        starRingEnd ℂ (singleWeylCocycle ℓ x0 z0 xb zb) := by
      have hmul : singleWeylCocycle ℓ x0 z0 xb zb *
          starRingEnd ℂ (singleWeylCocycle ℓ x0 z0 xb zb) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, singleWeylCocycle_norm]; norm_num
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    have hunit : (singleQuditWeyl ℓ x0 z0)ᴴ * singleQuditWeyl ℓ x0 z0 = 1 := by
      rw [singleQuditWeyl_conjTranspose, singleQuditWeyl_mul, singleWeylCocycle_neg_self,
        one_smul, neg_add_cancel, neg_add_cancel, singleQuditWeyl_zero]
    have hlhs : (singleQuditWeyl ℓ (x0 + xa) (z0 + za))ᴴ *
        singleQuditWeyl ℓ (x0 + xb) (z0 + zb) =
        singleWeylCocycle ℓ (-(x0 + xa)) (-(z0 + za)) (x0 + xb) (z0 + zb) •
          singleQuditWeyl ℓ (xb - xa) (zb - za) := by
      rw [singleQuditWeyl_conjTranspose, singleQuditWeyl_mul]
      congr 2 <;> ring
    have hrhs : (singleQuditWeyl ℓ (x0 + xa) (z0 + za))ᴴ *
        singleQuditWeyl ℓ (x0 + xb) (z0 + zb) =
        (singleWeylCocycle ℓ x0 z0 xa za *
          starRingEnd ℂ (singleWeylCocycle ℓ x0 z0 xb zb) *
          singleWeylCocycle ℓ (-xa) (-za) xb zb) •
          singleQuditWeyl ℓ (xb - xa) (zb - za) := by
      conv_lhs => rw [hconj, hconj2]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show star (singleWeylCocycle ℓ x0 z0 xa za)⁻¹ =
          starRingEnd ℂ (singleWeylCocycle ℓ x0 z0 xa za)⁻¹ from rfl,
        hinv_eq, hstar_inv, Matrix.conjTranspose_mul]
      rw [show (singleQuditWeyl ℓ xa za)ᴴ * (singleQuditWeyl ℓ x0 z0)ᴴ *
          (singleQuditWeyl ℓ x0 z0 * singleQuditWeyl ℓ xb zb) =
        (singleQuditWeyl ℓ xa za)ᴴ * ((singleQuditWeyl ℓ x0 z0)ᴴ * singleQuditWeyl ℓ x0 z0) *
          singleQuditWeyl ℓ xb zb by simp [Matrix.mul_assoc]]
      rw [hunit, Matrix.mul_one, singleQuditWeyl_conjTranspose, singleQuditWeyl_mul, smul_smul]
      congr 2 <;> ring
    exact smul_left_injective ℂ (singleQuditWeyl_ne_zero _ _) (hlhs.symm.trans hrhs)
  let S := pairSupport (-(u₀ + a)) (u₀ + b) ∪ pairSupport u₀ a ∪ pairSupport u₀ b ∪ pairSupport (-a) b
  have hs1 : pairSupport (-(u₀ + a)) (u₀ + b) ⊆ S :=
    Finset.Subset.trans Finset.subset_union_left
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have hs2 : pairSupport u₀ a ⊆ S :=
    Finset.Subset.trans Finset.subset_union_right
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have hs3 : pairSupport u₀ b ⊆ S :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hs4 : pairSupport (-a) b ⊆ S := Finset.subset_union_right
  rw [weylCocycle_eq_prod_of_subset hs1, weylCocycle_eq_prod_of_subset hs2,
    weylCocycle_eq_prod_of_subset hs3, weylCocycle_eq_prod_of_subset hs4]
  simp only [map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro x _
  apply Finset.prod_congr rfl; intro q _
  exact hsingle _ _ _ _ _ _

end MultiQuditCocycle

/-! ## 3. Infinite-Lattice Stabilizer State Lemma (`lem:chainstab`) -/

section StabilizerState

variable {ℓ d m : ℕ}

/-- **Lemma 3.3 (`lem:chainstab`)**: Given an abelian subgroup `S` of `PauliVec ℓ d m`
and a unit-modulus Weyl character `χ` on `S`, extending `χ` by `0` outside `S` defines
a valid positive-definite normalized `WeylState ℓ d m`. -/
noncomputable def stabilizerState [Fact (Nat.Prime ℓ)]
    (S : AddSubgroup (PauliVec ℓ d m))
    (χ : PauliVec ℓ d m → ℂ)
    (hχ_zero : χ 0 = 1)
    (hχ_star : ∀ u ∈ S, χ (-u) = starRingEnd ℂ (χ u))
    (hχ_hom : ∀ u ∈ S, ∀ w ∈ S, χ u * χ w = weylCocycle u w * χ (u + w)) :
    WeylState ℓ d m where
  val u := by
    letI := Classical.dec (u ∈ S)
    exact if u ∈ S then χ u else 0
  val_zero := by simp [S.zero_mem, hχ_zero]
  pos s c := by
    classical
    let q : ℂ := ∑ u ∈ s, ∑ w ∈ s,
      starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (if w - u ∈ S then χ (w - u) else 0)
    change q.im = 0 ∧ 0 ≤ q.re
    let π : PauliVec ℓ d m → PauliVec ℓ d m ⧸ S := QuotientAddGroup.mk
    let cosets : Finset (PauliVec ℓ d m ⧸ S) := s.image π
    have hq_split : q = ∑ r ∈ cosets, ∑ u ∈ s.filter (fun x => π x = r),
        ∑ w ∈ s.filter (fun x => π x = r),
          starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * χ (w - u) := by
      have h1 : q = ∑ r ∈ cosets, ∑ u ∈ s.filter (fun x => π x = r),
          ∑ w ∈ s,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
              (if w - u ∈ S then χ (w - u) else 0) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem π hx) _
      rw [h1]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro u hu
      have hu_eq : π u = r := (Finset.mem_filter.mp hu).2
      symm
      calc
        ∑ w ∈ s.filter (fun x => π x = r),
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * χ (w - u)
          = ∑ w ∈ s.filter (fun x => π x = r),
              starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
                (if w - u ∈ S then χ (w - u) else 0) := by
            apply Finset.sum_congr rfl; intro w hw
            have hw_eq : π w = r := (Finset.mem_filter.mp hw).2
            have hmem : w - u ∈ S := by
              have h1 : π w = π u := hw_eq.trans hu_eq.symm
              simpa [sub_eq_add_neg, add_comm] using QuotientAddGroup.eq_iff_sub_mem.mp h1
            simp [hmem]
        _ = ∑ w ∈ s,
              starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
                (if w - u ∈ S then χ (w - u) else 0) := by
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro w hw hnot
            have hne : π w ≠ r := fun h => hnot (Finset.mem_filter.mpr ⟨hw, h⟩)
            have hnm : w - u ∉ S := by
              intro hmem
              apply hne
              rw [← hu_eq]
              exact QuotientAddGroup.eq_iff_sub_mem.mpr
                (by simpa [sub_eq_add_neg, add_comm] using hmem)
            simp [hnm]
    have hcoset_eq : ∀ r ∈ cosets, ∃ z : ℂ,
        ∑ u ∈ s.filter (fun x => π x = r),
          ∑ w ∈ s.filter (fun x => π x = r),
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * χ (w - u) =
        starRingEnd ℂ z * z := by
      intro r hr
      obtain ⟨u₀, hu₀_s, hu₀_eq⟩ := Finset.mem_image.mp hr
      let f : PauliVec ℓ d m → ℂ := fun u =>
        c u * starRingEnd ℂ (weylCocycle u₀ (u - u₀)) * χ (u - u₀)
      refine ⟨∑ u ∈ s.filter (fun x => π x = r), f u, ?_⟩
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u hu
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w hw
      have hu_mem : u - u₀ ∈ S := by
        have heq : π u = π u₀ := (Finset.mem_filter.mp hu).2.trans hu₀_eq.symm
        simpa [sub_eq_add_neg, add_comm] using QuotientAddGroup.eq_iff_sub_mem.mp heq
      have hw_mem : w - u₀ ∈ S := by
        have heq : π w = π u₀ := (Finset.mem_filter.mp hw).2.trans hu₀_eq.symm
        simpa [sub_eq_add_neg, add_comm] using QuotientAddGroup.eq_iff_sub_mem.mp heq
      have hfac := weylCocycle_shift_factor u₀ (u - u₀) (w - u₀)
      rw [show u₀ + (u - u₀) = u by abel, show u₀ + (w - u₀) = w by abel] at hfac
      have hχ := hχ_hom (-(u - u₀)) (S.neg_mem hu_mem) (w - u₀) hw_mem
      rw [hχ_star (u - u₀) hu_mem, show -(u - u₀) + (w - u₀) = w - u by abel] at hχ
      simp only [f, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [hfac]
      calc
        starRingEnd ℂ (c u) * c w *
            (weylCocycle u₀ (u - u₀) * starRingEnd ℂ (weylCocycle u₀ (w - u₀)) *
              weylCocycle (-(u - u₀)) (w - u₀)) * χ (w - u)
          = starRingEnd ℂ (c u) * c w * weylCocycle u₀ (u - u₀) *
              starRingEnd ℂ (weylCocycle u₀ (w - u₀)) *
              (weylCocycle (-(u - u₀)) (w - u₀) * χ (w - u)) := by ring
        _ = starRingEnd ℂ (c u) * c w * weylCocycle u₀ (u - u₀) *
              starRingEnd ℂ (weylCocycle u₀ (w - u₀)) *
              (starRingEnd ℂ (χ (u - u₀)) * χ (w - u₀)) := by rw [← hχ]
        _ = _ := by ring
    rw [hq_split]
    have hsum_nonneg : ∀ (t : Finset (PauliVec ℓ d m ⧸ S)),
        (∀ r ∈ t, ∃ z : ℂ,
          (∑ u ∈ s.filter (fun x => π x = r),
            ∑ w ∈ s.filter (fun x => π x = r),
              starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * χ (w - u)) =
          starRingEnd ℂ z * z) →
        (∑ r ∈ t, ∑ u ∈ s.filter (fun x => π x = r),
          ∑ w ∈ s.filter (fun x => π x = r),
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * χ (w - u)).im = 0 ∧
        0 ≤ (∑ r ∈ t, ∑ u ∈ s.filter (fun x => π x = r),
          ∑ w ∈ s.filter (fun x => π x = r),
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * χ (w - u)).re := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        obtain ⟨z, hz⟩ := ht a (Finset.mem_insert_self a t)
        have ⟨him, hre⟩ := ih (fun r hr => ht r (Finset.mem_insert_of_mem hr))
        rw [hz, Complex.add_im, Complex.add_re, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj]
        exact ⟨by simp [him], by
          rw [Complex.ofReal_re]
          linarith [Complex.normSq_nonneg z]⟩
    exact hsum_nonneg cosets hcoset_eq

/-- The maximally mixed (tracial) state on `ℤ^d`: `ω(0) = 1`, `ω(u) = 0` for `u ≠ 0`. -/
noncomputable def tracialState [Fact (Nat.Prime ℓ)] : WeylState ℓ d m :=
  stabilizerState ⊥ (fun _ => 1) rfl (fun _ _ => by simp)
    (fun u hu w hw => by
      simp only [AddSubgroup.mem_bot] at hu hw
      subst hu; subst hw; simp)

lemma tracialState_invariant [Fact (Nat.Prime ℓ)] (α : CliffordCircuit ℓ d m) :
    IsCircuitInvariant α (tracialState (ℓ := ℓ) (d := d) (m := m)) := by
  intro u
  have hinj : α.M.mulVec u = 0 ↔ u = 0 := by
    constructor
    · intro h
      have := congr_arg (symplecticInv α.M).mulVec h
      rw [Matrix.mulVec_mulVec, symplecticInv_mul α.symplectic, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    · intro h; subst h; simp
  simp only [tracialState, stabilizerState, AddSubgroup.mem_bot, hinj]
  by_cases hu : u = 0
  · subst hu; simp [α.phase_zero]
  · simp [hu]

end StabilizerState

/-! ## 4. Doubling Construction and Invariant State (`main_nogo` Part (1)) -/

section Doubling

variable {ℓ d m : ℕ}

/-- The `0`-th coordinate axis vector `p • e₀ ∈ ℤ^d`. -/
def axisVec (d : ℕ) (hd : 1 ≤ d) (p : ℕ) : Fin d → ℤ :=
  fun i => if i = ⟨0, hd⟩ then (p : ℤ) else 0

/-- Spatial doubling additive homomorphism `u ↦ u - T_{p e₀} u`. -/
noncomputable def doubleOp (hd : 1 ≤ d) (p : ℕ) : PauliVec ℓ d m →+ PauliVec ℓ d m where
  toFun u := u - shiftVec (axisVec d hd p) u
  map_zero' := by
    funext i
    simp [shiftVec]
  map_add' u w := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, shiftVec, mul_add]
    ring

lemma doubleOp_apply (hd : 1 ≤ d) (p : ℕ) (u : PauliVec ℓ d m) :
    doubleOp hd p u = u - shiftVec (axisVec d hd p) u := rfl

lemma doubleOp_shiftVec (hd : 1 ≤ d) (p : ℕ) (a : Fin d → ℤ) (u : PauliVec ℓ d m) :
    doubleOp hd p (shiftVec a u) = shiftVec a (doubleOp hd p u) := by
  funext i
  simp only [doubleOp_apply, Pi.sub_apply, shiftVec, mul_sub]
  rw [← mul_assoc, ← mul_assoc, shiftMonomial_mul, shiftMonomial_mul, add_comm]

lemma doubleOp_mulVec (hd : 1 ≤ d) (p : ℕ)
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) (u : PauliVec ℓ d m) :
    M.mulVec (doubleOp hd p u) = doubleOp hd p (M.mulVec u) := by
  funext i
  simp only [doubleOp_apply, Pi.sub_apply, Matrix.mulVec_sub, shiftVec_mulVec]

lemma doubleOp_injective (hd : 1 ≤ d) {p : ℕ} (hp : 0 < p) :
    Function.Injective (doubleOp (ℓ := ℓ) (m := m) hd p) := by
  intro u w h
  have hsub : doubleOp hd p (u - w) = 0 := by rw [map_sub, h, sub_self]
  suffices hz : u - w = 0 from sub_eq_zero.mp hz
  set x := u - w
  by_contra hne
  have hi : ∃ i : Fin m ⊕ Fin m, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi_ne⟩ := hi
  have hsupp_ne : (x i).coeff.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hi_ne
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro a
    by_contra ha
    have : a ∈ (x i).coeff.support := Finsupp.mem_support_iff.mpr ha
    rw [hempty] at this
    exact Finset.notMem_empty a this
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image (x i).coeff.support
    (fun b => b ⟨0, hd⟩) hsupp_ne
  have heq : x = shiftVec (axisVec d hd p) x := sub_eq_zero.mp hsub
  have hcoeff := congr_arg (fun f : LaurentPoly ℓ d => f.coeff (a + axisVec d hd p)) (congr_fun heq i)
  simp only [shiftVec, shiftMonomial_mul_coeff, add_sub_cancel_right] at hcoeff
  have ha_nz : (x i).coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha_mem
  have ha_shift_mem : a + axisVec d hd p ∈ (x i).coeff.support := by
    rw [Finsupp.mem_support_iff, hcoeff]; exact ha_nz
  have hle := ha_max (a + axisVec d hd p) ha_shift_mem
  simp only [Pi.add_apply, axisVec, ↓reduceIte] at hle
  omega

/-- Composition of a Clifford circuit `α` with itself `r` times. -/
noncomputable def circuitPow (α : CliffordCircuit ℓ d m) : ℕ → CliffordCircuit ℓ d m
  | 0 =>
    { M := 1
      symplectic := isSymplecticLaurent_one
      phase := fun _ => 1
      phase_zero := rfl
      phase_shift := fun _ _ => rfl
      phase_unit := fun _ => by simp
      phase_star := fun _ => by simp
      phase_hom := fun _ _ => by simp
      phase_order := fun _ => one_pow ℓ }
  | r + 1 =>
    let β := circuitPow α r
    { M := α.M * β.M
      symplectic := isSymplecticLaurent_mul α.symplectic β.symplectic
      phase := fun u => β.phase u * α.phase (β.M.mulVec u)
      phase_zero := by simp [β.phase_zero, α.phase_zero]
      phase_shift := fun a u => by
        rw [β.phase_shift, shiftVec_mulVec, α.phase_shift]
      phase_unit := fun u => by
        rw [norm_mul, β.phase_unit, α.phase_unit, mul_one]
      phase_star := fun u => by
        rw [β.phase_star, Matrix.mulVec_neg, α.phase_star, map_mul]
      phase_hom := fun u w => by
        have h1 := α.phase_hom (β.M.mulVec u) (β.M.mulVec w)
        have h2 := β.phase_hom u w
        rw [← Matrix.mulVec_add] at h1
        rw [show (α.M * β.M).mulVec u = α.M.mulVec (β.M.mulVec u) from (Matrix.mulVec_mulVec u α.M β.M).symm,
            show (α.M * β.M).mulVec w = α.M.mulVec (β.M.mulVec w) from (Matrix.mulVec_mulVec w α.M β.M).symm]
        calc
          β.phase u * α.phase (β.M.mulVec u) * (β.phase w * α.phase (β.M.mulVec w)) *
              weylCocycle (α.M.mulVec (β.M.mulVec u)) (α.M.mulVec (β.M.mulVec w))
            = (β.phase u * β.phase w) *
                (α.phase (β.M.mulVec u) * α.phase (β.M.mulVec w) *
                  weylCocycle (α.M.mulVec (β.M.mulVec u)) (α.M.mulVec (β.M.mulVec w))) := by ring
          _ = (β.phase u * β.phase w * weylCocycle (β.M.mulVec u) (β.M.mulVec w)) *
                α.phase (β.M.mulVec (u + w)) := by rw [h1]; ring
          _ = weylCocycle u w * (β.phase (u + w) * α.phase (β.M.mulVec (u + w))) := by
              rw [h2]; ring
      phase_order := fun u => by
        rw [mul_pow, β.phase_order, α.phase_order, one_mul] }

lemma circuitPow_M (α : CliffordCircuit ℓ d m) :
    ∀ r : ℕ, (circuitPow α r).M = α.M ^ r
  | 0 => rfl
  | r + 1 => by
    change α.M * (circuitPow α r).M = α.M ^ (r + 1)
    rw [circuitPow_M α r, pow_succ']

/-- Exact phase cancellation for doubled operators:
`β.phase (u - T u) * star θ(M u, -T M u) = star θ(u, -T u)`. -/
lemma circuitPow_phase_doubleOp_star [Fact (Nat.Prime ℓ)]
    (β : CliffordCircuit ℓ d m) (hd : 1 ≤ d) (p : ℕ) (u : PauliVec ℓ d m) :
    let s := axisVec d hd p
    β.phase (doubleOp hd p u) *
      starRingEnd ℂ (weylCocycle (β.M.mulVec u) (-shiftVec s (β.M.mulVec u))) =
    starRingEnd ℂ (weylCocycle u (-shiftVec s u)) := by
  intro s
  have hhom := β.phase_hom u (-shiftVec s u)
  rw [Matrix.mulVec_neg, shiftVec_mulVec, β.phase_star, β.phase_shift] at hhom
  have hunit : β.phase u * starRingEnd ℂ (β.phase u) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, β.phase_unit]; norm_num
  rw [hunit, one_mul, ← sub_eq_add_neg, ← doubleOp_apply] at hhom
  have hstar_eq := congr_arg (starRingEnd ℂ) hhom
  simp only [map_mul] at hstar_eq
  have hphase_unit : β.phase (doubleOp hd p u) * starRingEnd ℂ (β.phase (doubleOp hd p u)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, β.phase_unit]; norm_num
  calc
    β.phase (doubleOp hd p u) *
        starRingEnd ℂ (weylCocycle (β.M.mulVec u) (-shiftVec s (β.M.mulVec u)))
      = β.phase (doubleOp hd p u) *
          (starRingEnd ℂ (weylCocycle u (-shiftVec s u)) *
            starRingEnd ℂ (β.phase (doubleOp hd p u))) := by rw [hstar_eq]
    _ = (β.phase (doubleOp hd p u) * starRingEnd ℂ (β.phase (doubleOp hd p u))) *
          starRingEnd ℂ (weylCocycle u (-shiftVec s u)) := by ring
    _ = starRingEnd ℂ (weylCocycle u (-shiftVec s u)) := by rw [hphase_unit, one_mul]


end Doubling
end CliffordETH
