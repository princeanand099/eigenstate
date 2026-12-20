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

open scoped BigOperators Matrix ComplexConjugate

namespace StrongETHCircuits.Perturbation
/-! ## Section 1: Transcendence of `exp (-I / 3)` via `LindemannWeierstrass.exp_polynomial_approx` -/

lemma aeval_int_mul_I_re_int (g : Polynomial ℤ) (k : ℤ) :
    ∃ q : ℤ, (Polynomial.aeval ((k : ℂ) * Complex.I) g).re = q := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    simp [map_add, Complex.add_re, ha, hb]
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    have hpow : ∃ u v : ℤ, ((k : ℂ) * Complex.I) ^ n = (u : ℂ) + (v : ℂ) * Complex.I := by
      induction n with
      | zero => exact ⟨1, 0, by simp⟩
      | succ m ih =>
        obtain ⟨u, v, huv⟩ := ih
        refine ⟨-v * k, u * k, ?_⟩
        rw [pow_succ, huv]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
    obtain ⟨u, v, huv⟩ := hpow
    refine ⟨c * u, ?_⟩
    rw [huv]
    simp [Complex.add_re, Complex.mul_re]

lemma exists_int_poly_eval_zero_ne_zero {z : ℂ} (hz : z ≠ 0) (halg : IsAlgebraic ℚ z) :
    ∃ r : Polynomial ℤ, r.eval 0 ≠ 0 ∧ Polynomial.aeval z r = 0 := by
  obtain ⟨p, hp0, hp⟩ := halg
  let s := p.support
  let D : ℕ := s.prod fun k => (p.coeff k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ => (p.coeff k).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hmul_int : ∀ k ∈ s, ((D : ℚ) * p.coeff k).den = 1 ∧
      (((D : ℚ) * p.coeff k).num : ℚ) = (D : ℚ) * p.coeff k := by
    intro k hk
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun j => (p.coeff j).den) hk
    have hmul : (D : ℚ) * p.coeff k = (((t : ℤ) * (p.coeff k).num : ℤ) : ℚ) := by
      have hne : ((p.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff k).pos.ne'
      have hnd := Rat.num_div_den (p.coeff k)
      calc (D : ℚ) * p.coeff k
        _ = (∏ i ∈ s, (p.coeff i).den : ℕ) * p.coeff k := rfl
        _ = ((p.coeff k).den : ℚ) * (t : ℚ) * ((p.coeff k).num / ((p.coeff k).den : ℚ)) := by
            rw [ht, Nat.cast_mul, hnd]
        _ = (t : ℚ) * (p.coeff k).num := by field_simp [hne]
        _ = (((t : ℤ) * (p.coeff k).num : ℤ) : ℚ) := by push_cast; rfl
    refine ⟨by rw [hmul, Rat.den_intCast], ?_⟩
    have hd : ((D : ℚ) * p.coeff k).den = 1 := by rw [hmul, Rat.den_intCast]
    have hnd := Rat.num_div_den ((D : ℚ) * p.coeff k)
    rw [hd] at hnd
    simpa using hnd
  let q : Polynomial ℤ := s.sum fun k =>
    Polynomial.monomial k (((D : ℚ) * p.coeff k).num)
  have hq0 : q ≠ 0 := by
    intro hq0
    apply hp0
    ext k
    by_cases hk : k ∈ s
    · have hc : q.coeff k = 0 := by simp [hq0]
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hc
      rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (fun h => absurd hk h)] at hc
      simp only [↓reduceIte] at hc
      have hrat : (D : ℚ) * p.coeff k = 0 := by
        rw [← (hmul_int k hk).2, hc]; simp
      exact (mul_eq_zero.mp hrat).resolve_left hD_ne
    · exact Polynomial.notMem_support_iff.mp hk
  have hq : Polynomial.aeval z q = 0 := by
    have hq_eq : Polynomial.map (algebraMap ℤ ℚ) q = Polynomial.C (D : ℚ) * p := by
      ext k
      simp only [q, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Polynomial.coeff_C_mul]
      by_cases hk : k ∈ s
      · rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (fun h => absurd hk h)]
        simp only [↓reduceIte, eq_intCast]
        exact (hmul_int k hk).2
      · rw [Finset.sum_eq_zero fun b hb => by
          have : b ≠ k := fun heq => hk (heq ▸ hb)
          simp [this]]
        simp [Polynomial.notMem_support_iff.mp hk]
    have h1 : Polynomial.aeval z (Polynomial.map (algebraMap ℤ ℚ) q) = 0 := by
      rw [hq_eq, map_mul, hp, mul_zero]
    rw [Polynomial.aeval_map_algebraMap] at h1
    exact h1
  let k := q.rootMultiplicity 0
  have hdvd : Polynomial.X ^ k ∣ q := by
    have h := Polynomial.pow_rootMultiplicity_dvd q 0
    rwa [map_zero, sub_zero] at h
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨r, ?_, ?_⟩
  · intro hr0
    have hr_dvd : Polynomial.X ∣ r := by
      have h := Polynomial.dvd_iff_isRoot.mpr hr0
      rwa [map_zero, sub_zero] at h
    have hdvd' : Polynomial.X ^ (k + 1) ∣ q := by
      rw [hr, pow_succ]
      exact mul_dvd_mul_left (Polynomial.X ^ k) hr_dvd
    have hle : k + 1 ≤ k := (Polynomial.le_rootMultiplicity_iff hq0).mpr (by
      rwa [map_zero, sub_zero])
    omega
  · have hmul : z ^ k * Polynomial.aeval z r = 0 := by
      simpa [hr, map_mul, map_pow] using hq
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k hz)

lemma transcendental_exp_neg_I : ¬ IsAlgebraic ℚ (Complex.exp (-Complex.I)) := by
  intro halg
  obtain ⟨r, hr0, hr⟩ := exists_int_poly_eval_zero_ne_zero (Complex.exp_ne_zero _) halg
  let m := r.natDegree
  have hm_pos : 1 ≤ m := by
    by_contra hm
    have hm0 : m = 0 := by omega
    have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm0
    have hcoeff0 : r.coeff 0 = 0 := by
      have h := hr
      rw [hrC, Polynomial.aeval_C, eq_intCast] at h
      exact_mod_cast h
    apply hr0
    rw [hrC, hcoeff0, map_zero, Polynomial.eval_zero]
  let f : Polynomial ℤ := (Finset.Icc 1 m).prod fun k =>
    Polynomial.X ^ 2 + Polynomial.C ((k : ℤ) ^ 2)
  have hf0 : f.eval 0 ≠ 0 := by
    simp only [f, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, zero_pow (by norm_num : 2 ≠ 0), zero_add]
    exact Finset.prod_ne_zero_iff.mpr fun k hk => by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      positivity
  have hf_ne : f ≠ 0 := fun h => hf0 (by simp [h])
  have hroots : ∀ k ∈ Finset.Icc 1 m, (-(k : ℤ) : ℂ) * Complex.I ∈ f.aroots ℂ := by
    intro k hk
    rw [Polynomial.mem_aroots]
    refine ⟨hf_ne, ?_⟩
    simp only [f, map_prod, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    refine Finset.prod_eq_zero hk ?_
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  let B : ℝ := ∑ k ∈ Finset.Icc 1 m, |(r.coeff k : ℝ)|
  have htend : Filter.Tendsto (fun n : ℕ => |c| ^ (n + 1) / (n.factorial : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := (Real.summable_pow_div_factorial |c|).tendsto_atTop_zero
    have h2 : (fun n : ℕ => |c| ^ (n + 1) / (n.factorial : ℝ)) =
        fun n => |c| * (|c| ^ n / (n.factorial : ℝ)) := by
      ext n; rw [pow_succ]; ring
    rw [h2]
    simpa using h1.const_mul |c|
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop, B * (|c| ^ (n + 1) / (n.factorial : ℝ)) < 1 := by
    have hmul : Filter.Tendsto (fun n : ℕ => B * (|c| ^ (n + 1) / (n.factorial : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using htend.const_mul B
    exact hmul.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hsmall
  obtain ⟨N, hN⟩ := hsmall
  let M : ℕ := max (max (f.eval 0).natAbs (r.coeff 0).natAbs) (N + 1) + 1
  obtain ⟨p, hpM, hp_prime⟩ := Nat.exists_infinite_primes M
  have hp_f0 : p > (f.eval 0).natAbs := by omega
  have hp_r0 : p > (r.coeff 0).natAbs := by omega
  have hp_N : p - 1 ≥ N := by omega
  obtain ⟨np, hnp_ndvd, gp, _, hgp⟩ := hc p hp_f0 hp_prime
  choose qre hqre using fun k : ℕ => aeval_int_mul_I_re_int gp (-(k : ℤ))
  let S_int : ℤ := np * r.coeff 0 + (p : ℤ) * ∑ k ∈ Finset.Icc 1 m, r.coeff k * qre k
  have hS_eq : (S_int : ℝ) =
      -(∑ k ∈ Finset.Icc 1 m,
          (r.coeff k : ℂ) * ((np : ℂ) * Complex.exp ((-(k : ℤ) : ℂ) * Complex.I) -
            (p : ℂ) * Polynomial.aeval ((-(k : ℤ) : ℂ) * Complex.I) gp)).re := by
    have hr_sum : ∑ k ∈ Finset.Icc 1 m, (r.coeff k : ℂ) * Complex.exp ((-(k : ℤ) : ℂ) * Complex.I) =
        -(r.coeff 0 : ℂ) := by
      have h0 : ∑ k ∈ Finset.range (m + 1), (r.coeff k : ℂ) * (Complex.exp (-Complex.I)) ^ k = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hr
      rw [Finset.sum_range_succ'] at h0
      simp only [pow_zero, mul_one] at h0
      have hIcc : ∑ k ∈ Finset.Icc 1 m, (r.coeff k : ℂ) * Complex.exp ((-(k : ℤ) : ℂ) * Complex.I) =
          ∑ k ∈ Finset.range m, (r.coeff (k + 1) : ℂ) * (Complex.exp (-Complex.I)) ^ (k + 1) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
        · intro a ha b hb h
          simp only [Finset.mem_Icc] at ha hb; omega
        · intro b hb; simp only [Finset.mem_range] at hb
          exact ⟨b + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1, ← Complex.exp_nat_mul]
          congr 2; push_cast; ring
      rw [hIcc]
      exact eq_neg_of_add_eq_zero_left h0
    have hre_split :
        (∑ k ∈ Finset.Icc 1 m,
          (r.coeff k : ℂ) * ((np : ℂ) * Complex.exp ((-(k : ℤ) : ℂ) * Complex.I) -
            (p : ℂ) * Polynomial.aeval ((-(k : ℤ) : ℂ) * Complex.I) gp)) =
        -(np : ℂ) * (r.coeff 0 : ℂ) -
          (p : ℂ) * ∑ k ∈ Finset.Icc 1 m,
            (r.coeff k : ℂ) * Polynomial.aeval ((-(k : ℤ) : ℂ) * Complex.I) gp := by
      have : ∀ k, (r.coeff k : ℂ) * ((np : ℂ) * Complex.exp ((-(k : ℤ) : ℂ) * Complex.I) -
            (p : ℂ) * Polynomial.aeval ((-(k : ℤ) : ℂ) * Complex.I) gp) =
          (np : ℂ) * ((r.coeff k : ℂ) * Complex.exp ((-(k : ℤ) : ℂ) * Complex.I)) -
          (p : ℂ) * ((r.coeff k : ℂ) * Polynomial.aeval ((-(k : ℤ) : ℂ) * Complex.I) gp) := by
        intro k; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hr_sum]
      ring
    rw [hre_split]
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
      Complex.re_sum]
    push_cast [S_int]
    have hqre' : ∀ k : ℕ, ((Polynomial.aeval (-(k : ℂ) * Complex.I)) gp).re = (qre k : ℝ) := by
      intro k
      have := hqre k
      simpa only [Int.cast_neg, Int.cast_natCast] using this
    simp_rw [hqre']
    ring_nf
  have hS_lt_one : |(S_int : ℝ)| < 1 := by
    rw [hS_eq, abs_neg]
    calc |(∑ k ∈ Finset.Icc 1 m,
            (r.coeff k : ℂ) * ((np : ℂ) * Complex.exp ((-(k : ℤ) : ℂ) * Complex.I) -
              (p : ℂ) * Polynomial.aeval ((-(k : ℤ) : ℂ) * Complex.I) gp)).re|
      _ ≤ ‖∑ k ∈ Finset.Icc 1 m,
            (r.coeff k : ℂ) * ((np : ℂ) * Complex.exp ((-(k : ℤ) : ℂ) * Complex.I) -
              (p : ℂ) * Polynomial.aeval ((-(k : ℤ) : ℂ) * Complex.I) gp)‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ∑ k ∈ Finset.Icc 1 m,
            ‖(r.coeff k : ℂ) * ((np : ℂ) * Complex.exp ((-(k : ℤ) : ℂ) * Complex.I) -
              (p : ℂ) * Polynomial.aeval ((-(k : ℤ) : ℂ) * Complex.I) gp)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 m, |(r.coeff k : ℝ)| * (|c| ^ p / ((p - 1).factorial : ℝ)) := by
        gcongr with k hk
        rw [norm_mul, Complex.norm_intCast]
        gcongr
        have hbound := hgp (hroots k hk)
        simp only [zsmul_eq_mul, nsmul_eq_mul] at hbound
        calc ‖(np : ℂ) * Complex.exp ((-(k : ℤ) : ℂ) * Complex.I) -
                (p : ℂ) * Polynomial.aeval ((-(k : ℤ) : ℂ) * Complex.I) gp‖
          _ ≤ c ^ p / ((p - 1).factorial : ℝ) := hbound
          _ ≤ |c| ^ p / ((p - 1).factorial : ℝ) := by
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            exact (le_abs_self (c ^ p)).trans_eq (abs_pow c p)
      _ = B * (|c| ^ ((p - 1) + 1) / ((p - 1).factorial : ℝ)) := by
        rw [← Finset.sum_mul, Nat.sub_add_cancel hp_prime.one_le]
      _ < 1 := hN (p - 1) hp_N
  have hS_zero : S_int = 0 := by
    have hlt : S_int.natAbs < 1 := by
      have : ((S_int.natAbs : ℕ) : ℝ) < 1 := by
        simpa [← Int.cast_abs, Int.natAbs_natCast] using hS_lt_one
      exact_mod_cast this
    exact Int.natAbs_eq_zero.mp (by omega)
  have hdvd_prod : (p : ℤ) ∣ np * r.coeff 0 := by
    refine ⟨-(∑ k ∈ Finset.Icc 1 m, r.coeff k * qre k), ?_⟩
    linarith [hS_zero]
  have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  rcases hp_int_prime.dvd_or_dvd hdvd_prod with h1 | h2
  · exact hnp_ndvd h1
  · have hr0_ne : r.coeff 0 ≠ 0 := by
      rwa [Polynomial.coeff_zero_eq_eval_zero]
    have hle : p ≤ (r.coeff 0).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hr0_ne) (Int.natCast_dvd.mp h2)
    omega

lemma transcendental_exp_neg_I_div_3 :
    ¬ IsAlgebraic ℚ (Complex.exp (-Complex.I / 3)) := by
  intro halg
  apply transcendental_exp_neg_I
  have hpow : (Complex.exp (-Complex.I / 3)) ^ 3 = Complex.exp (-Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [← hpow]
  exact halg.pow 3

/-! ## Section 2: Basic Inner Product, Unitary, Orthonormal Basis, and Shift Helpers -/

section Helpers

lemma innerProd_conj_symm' {L : ℕ} (ψ φ : Config L → ℂ) :
    conj (innerProd ψ φ) = innerProd φ ψ := by
  simp only [innerProd, map_sum, map_mul, starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

lemma innerProd_add_left' {L : ℕ} (ψ₁ ψ₂ φ : Config L → ℂ) :
    innerProd (ψ₁ + ψ₂) φ = innerProd ψ₁ φ + innerProd ψ₂ φ := by
  simp only [innerProd, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma innerProd_add_right' {L : ℕ} (ψ φ₁ φ₂ : Config L → ℂ) :
    innerProd ψ (φ₁ + φ₂) = innerProd ψ φ₁ + innerProd ψ φ₂ := by
  simp only [innerProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma innerProd_smul_left' {L : ℕ} (c : ℂ) (ψ φ : Config L → ℂ) :
    innerProd (c • ψ) φ = conj c * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

lemma innerProd_smul_right' {L : ℕ} (c : ℂ) (ψ φ : Config L → ℂ) :
    innerProd ψ (c • φ) = c * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma innerProd_sum_left' {L : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Config L → ℂ) (φ : Config L → ℂ) :
    innerProd (∑ i ∈ s, f i) φ = ∑ i ∈ s, innerProd (f i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerProd]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, innerProd_add_left', ih, Finset.sum_insert ha]

lemma innerProd_sum_right' {L : ℕ} {ι : Type*} (s : Finset ι)
    (ψ : Config L → ℂ) (f : ι → Config L → ℂ) :
    innerProd ψ (∑ i ∈ s, f i) = ∑ i ∈ s, innerProd ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerProd]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, innerProd_add_right', ih, Finset.sum_insert ha]

lemma innerProd_self_eq_vecNormSq' {L : ℕ} (φ : Config L → ℂ) :
    innerProd φ φ = (vecNormSq φ : ℂ) := by
  simp only [innerProd, vecNormSq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun s _ => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma vecNormSq_smul' {L : ℕ} (c : ℂ) (φ : Config L → ℂ) :
    vecNormSq (c • φ) = ‖c‖ ^ 2 * vecNormSq φ := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma innerProd_mulVec_conjTranspose' {L : ℕ} (A : QubitOp L) (ψ φ : Config L → ℂ) :
    innerProd ψ (A.mulVec φ) = innerProd (Aᴴ.mulVec ψ) φ := by
  simp only [innerProd, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum,
    map_mul, Finset.mul_sum, Finset.sum_mul, Complex.star_def, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

lemma innerProd_unitary' {L : ℕ} (U : QubitOp L) (hU : Uᴴ * U = 1) (ψ φ : Config L → ℂ) :
    innerProd (U.mulVec ψ) (U.mulVec φ) = innerProd ψ φ := by
  rw [innerProd_mulVec_conjTranspose', Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma expectVal_smul' {L : ℕ} (c : ℂ) (φ : Config L → ℂ) (O : QubitOp L) :
    expectVal (c • φ) O = ((‖c‖ ^ 2 : ℝ) : ℂ) * expectVal φ O := by
  simp only [expectVal, Matrix.mulVec_smul, innerProd_smul_left', innerProd_smul_right']
  rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma expectVal_conj_unitary' {L : ℕ} (U A : QubitOp L) (φ : Config L → ℂ) :
    expectVal (U.mulVec φ) A = expectVal φ (Uᴴ * A * U) := by
  simp only [expectVal]
  have h := innerProd_mulVec_conjTranspose' Uᴴ φ (A.mulVec (U.mulVec φ))
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [← h, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma eigenval_norm_one {L : ℕ} (U : QubitOp L) (hU : Uᴴ * U = 1)
    {φ : Config L → ℂ} {μ : ℂ} (hnorm : isNormalized φ) (heig : U.mulVec φ = μ • φ) :
    ‖μ‖ = 1 := by
  have h1 : innerProd (U.mulVec φ) (U.mulVec φ) = innerProd φ φ := innerProd_unitary' U hU φ φ
  rw [heig, innerProd_smul_left', innerProd_smul_right', innerProd_self_eq_vecNormSq', hnorm] at h1
  simp only [Complex.ofReal_one, mul_one] at h1
  rw [mul_comm (conj μ) μ, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  have hsq : ‖μ‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg μ]

lemma innerProd_orth_of_unitary_eigenvecs' {L : ℕ} (U : QubitOp L) (hU : Uᴴ * U = 1)
    {ψ φ : Config L → ℂ} {μ ν : ℂ}
    (hψ : U.mulVec ψ = μ • ψ) (hφ : U.mulVec φ = ν • φ) (hne : μ ≠ ν) :
    innerProd ψ φ = 0 := by
  have h1 : innerProd (U.mulVec ψ) (U.mulVec φ) = innerProd ψ φ := innerProd_unitary' U hU ψ φ
  rw [hψ, hφ, innerProd_smul_left', innerProd_smul_right'] at h1
  have h2 : (conj μ * ν - 1) * innerProd ψ φ = 0 := by linear_combination h1
  by_cases hψ0 : vecNormSq ψ = 0
  · have : ψ = 0 := funext fun s => norm_eq_zero.mp (by
      have hle : ‖ψ s‖ ^ 2 ≤ vecNormSq ψ :=
        Finset.single_le_sum (fun t _ => sq_nonneg ‖ψ t‖) (Finset.mem_univ s)
      nlinarith [norm_nonneg (ψ s)])
    simp [this, innerProd]
  · have hμ1 : ‖μ‖ = 1 := by
      have h := innerProd_unitary' U hU ψ ψ
      rw [hψ, innerProd_smul_left', innerProd_smul_right', innerProd_self_eq_vecNormSq'] at h
      have hmul : conj μ * μ * (vecNormSq ψ : ℂ) = (vecNormSq ψ : ℂ) := by linear_combination h
      have hne0 : (vecNormSq ψ : ℂ) ≠ 0 := by exact_mod_cast hψ0
      have h1' : conj μ * μ = 1 := mul_right_cancel₀ hne0 (by simpa using hmul)
      rw [mul_comm (conj μ) μ, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1'
      have hsq : ‖μ‖ ^ 2 = 1 := by exact_mod_cast h1'
      nlinarith [norm_nonneg μ]
    have hconjμ : conj μ * μ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ1]; norm_num
    have hc : conj μ * ν - 1 ≠ 0 := by
      intro h0
      have : conj μ * (μ - ν) = 0 := by linear_combination hconjμ - h0
      have hμne : conj μ ≠ 0 := by
        intro hc0
        rw [hc0, zero_mul] at hconjμ
        exact zero_ne_one hconjμ
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hμne))
    exact (mul_eq_zero.mp h2).resolve_left hc

lemma conjTranspose_mulVec_of_unitary_eigenvec {L : ℕ} (U : QubitOp L)
    (hU_left : Uᴴ * U = 1)
    {φ : Config L → ℂ} {μ : ℂ} (hnorm : isNormalized φ) (heig : U.mulVec φ = μ • φ) :
    Uᴴ.mulVec φ = conj μ • φ := by
  have hμ1 : ‖μ‖ = 1 := eigenval_norm_one U hU_left hnorm heig
  have hμ_inv : conj μ * μ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ1]; norm_num
  have h1 : Uᴴ.mulVec (U.mulVec φ) = μ • Uᴴ.mulVec φ := by
    rw [heig, Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec] at h1
  calc Uᴴ.mulVec φ
    _ = (conj μ * μ) • Uᴴ.mulVec φ := by rw [hμ_inv, one_smul]
    _ = conj μ • (μ • Uᴴ.mulVec φ) := by rw [mul_smul]
    _ = conj μ • φ := by rw [← h1]

lemma orthonormalBasis_expansion {L : ℕ} {b : Fin (2 ^ L) → Config L → ℂ}
    (hb : isOrthonormalBasis b) (ψ : Config L → ℂ) :
    ψ = ∑ i : Fin (2 ^ L), innerProd (b i) ψ • b i := by
  have hli : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : innerProd (b i) (∑ j, g j • b j) = 0 := by rw [hg]; simp [innerProd]
    rw [innerProd_sum_right'] at h0
    simp_rw [innerProd_smul_right', hb i] at h0
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ i) h)] at h0
    simpa using h0
  have hcard : Fintype.card (Fin (2 ^ L)) = Module.finrank ℂ (Config L → ℂ) := by
    simp [Config]
  have hspan : Submodule.span ℂ (Set.range b) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  have hmem : ψ ∈ Submodule.span ℂ (Set.range b) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  suffices hce : ∀ i, c i = innerProd (b i) ψ by
    conv_lhs => rw [← hc]
    exact Finset.sum_congr rfl fun i _ => by rw [hce i]
  intro i
  rw [← hc, innerProd_sum_right']
  simp_rw [innerProd_smul_right', hb i]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ i) h)]
  simp

lemma orthonormalBasis_parseval {L : ℕ} {b : Fin (2 ^ L) → Config L → ℂ}
    (hb : isOrthonormalBasis b) (ψ : Config L → ℂ) :
    ∑ i : Fin (2 ^ L), ‖innerProd (b i) ψ‖ ^ 2 = vecNormSq ψ := by
  have hexp := orthonormalBasis_expansion hb ψ
  have h : innerProd ψ ψ = ∑ i : Fin (2 ^ L), ((‖innerProd (b i) ψ‖ ^ 2 : ℝ) : ℂ) := by
    nth_rw 1 [hexp]
    nth_rw 2 [hexp]
    rw [innerProd_sum_left']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [innerProd_smul_left', innerProd_sum_right']
    simp_rw [innerProd_smul_right', hb i]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (fun h => absurd (Finset.mem_univ i) h)]
    simp only [↓reduceIte, mul_one]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [innerProd_self_eq_vecNormSq'] at h
  exact_mod_cast h.symm

/-! ### Shift Operator and Unitaries -/

def shiftConfig (L : ℕ) (s : Config L) : Config L := fun j => s (nextSite L j)

def shiftConfigEquiv (L : ℕ) : Config L ≃ Config L :=
  { toFun := shiftConfig L
    invFun := fun s j =>
      s ⟨(j.val + L - 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0)⟩
    left_inv := fun s => by
      funext j
      have hj : j.val < L := j.isLt
      simp only [shiftConfig, nextSite]
      congr 1; apply Fin.ext; dsimp
      by_cases h0 : j.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
        have : L - 1 + 1 = L := by omega
        rw [this, Nat.mod_self]
      · have hmod : (j.val + L - 1) % L = j.val - 1 := by
          have : j.val + L - 1 = (j.val - 1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : j.val - 1 + 1 = j.val := by omega
        rw [this, Nat.mod_eq_of_lt hj]
    right_inv := fun s => by
      funext j
      have hj : j.val < L := j.isLt
      simp only [shiftConfig, nextSite]
      congr 1; apply Fin.ext; dsimp
      by_cases hlast : j.val + 1 = L
      · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < L)]
        have : j.val + 1 + L - 1 = j.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }

lemma shiftOp_eq_ite (L : ℕ) (s t : Config L) :
    shiftOp L s t = if t = shiftConfig L s then 1 else 0 := by
  simp only [shiftOp]
  by_cases h : t = shiftConfig L s
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr]
    intro hn; exfalso; apply hn; intro j; exact congrFun h j
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), ite_eq_right_iff.mpr]
    intro hall; exact absurd (funext hall) h

lemma shiftOp_mulVec {L : ℕ} (φ : Config L → ℂ) (s : Config L) :
    (shiftOp L).mulVec φ s = φ (shiftConfig L s) := by
  simp [Matrix.mulVec, dotProduct, shiftOp_eq_ite]

lemma shiftOp_unitary (L : ℕ) : (shiftOp L)ᴴ * shiftOp L = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftOp_eq_ite, Matrix.one_apply,
    Complex.star_def]
  have h : ∑ r : Config L, conj (if s = shiftConfig L r then (1 : ℂ) else 0) *
      (if t = shiftConfig L r then (1 : ℂ) else 0) =
      ∑ r : Config L, (if r = (shiftConfigEquiv L).symm s then (1 : ℂ) else 0) *
        (if r = (shiftConfigEquiv L).symm t then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hs : s = shiftConfig L r ↔ r = (shiftConfigEquiv L).symm s :=
      ⟨fun h => ((shiftConfigEquiv L).symm_apply_eq.mpr h).symm,
       fun h => by subst h; exact ((shiftConfigEquiv L).apply_symm_apply s).symm⟩
    have ht : t = shiftConfig L r ↔ r = (shiftConfigEquiv L).symm t :=
      ⟨fun h => ((shiftConfigEquiv L).symm_apply_eq.mpr h).symm,
       fun h => by subst h; exact ((shiftConfigEquiv L).apply_symm_apply t).symm⟩
    simp only [hs, ht]
    split_ifs <;> simp
  rw [h]
  simp [(shiftConfigEquiv L).symm.injective.eq_iff, eq_comm]

lemma shiftOp_mul_conjTranspose (L : ℕ) : shiftOp L * (shiftOp L)ᴴ = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftOp_eq_ite, Matrix.one_apply,
    Complex.star_def]
  rw [Finset.sum_eq_single (shiftConfig L s)]
  · simp only [↓reduceIte, one_mul]
    have hinj : shiftConfig L s = shiftConfig L t ↔ s = t :=
      (shiftConfigEquiv L).injective.eq_iff
    by_cases h : s = t
    · subst h; simp
    · have hne : shiftConfig L s ≠ shiftConfig L t := fun heq => h (hinj.mp heq)
      simp [hne, h]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma shiftOp_pow_mulVec {L : ℕ} (k : ℕ) (φ : Config L → ℂ) (s : Config L) :
    ((shiftOp L) ^ k).mulVec φ s = φ ((shiftConfig L)^[k] s) := by
  induction k generalizing s with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, shiftOp_mulVec, ih, Function.iterate_succ_apply]

lemma nextSite_injective (L : ℕ) : Function.Injective (nextSite L) := by
  intro j k h
  have hv : (j.val + 1) % L = (k.val + 1) % L := congrArg Fin.val h
  apply Fin.ext
  have hj := j.isLt
  have hk := k.isLt
  by_cases h1 : j.val + 1 < L <;> by_cases h2 : k.val + 1 < L
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · have : k.val + 1 = L := by omega
    rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hv; omega
  · have : j.val + 1 = L := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
  · omega

noncomputable def nextSiteEquiv (L : ℕ) : Fin L ≃ Fin L :=
  Equiv.ofBijective (nextSite L) (Finite.injective_iff_bijective.mp (nextSite_injective L))

lemma shiftOp_comm_tensorPow (L : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    shiftOp L * tensorPow L V = tensorPow L V * shiftOp L := by
  ext s t
  simp only [Matrix.mul_apply, shiftOp_eq_ite, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    tensorPow]
  rw [Finset.sum_eq_single ((shiftConfigEquiv L).symm t)]
  · have hts : t = shiftConfig L ((shiftConfigEquiv L).symm t) :=
      ((shiftConfigEquiv L).apply_symm_apply t).symm
    have ht' : ∀ j, t j = (shiftConfigEquiv L).symm t (nextSite L j) := fun j =>
      congrFun hts j
    rw [ite_eq_left_iff.mpr (fun hn => absurd hts hn)]
    refine Fintype.prod_equiv (nextSiteEquiv L) _ _ fun j => ?_
    exact congrArg (V (s (nextSite L j))) (ht' j)
  · intro r _ hr
    rw [ite_eq_right_iff.mpr]
    intro h; exact absurd (((shiftConfigEquiv L).symm_apply_eq.mpr h).symm) hr
  · intro h; exact absurd (Finset.mem_univ _) h

lemma shiftOp_comm_isingDLayer (L : ℕ) :
    shiftOp L * isingDLayer L = isingDLayer L * shiftOp L := by
  ext s t
  simp only [Matrix.mul_apply, shiftOp_eq_ite, isingDLayer,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single s]
  · simp only [↓reduceIte]
    by_cases h : t = shiftConfig L s
    · subst h
      simp only [↓reduceIte]
      have hprod := Equiv.prod_comp (nextSiteEquiv L)
        (fun j : Fin L => Complex.exp (-Complex.I * (↑Real.pi / 4) *
          (↑(zSign (s j)) * ↑(zSign (s (nextSite L j))))))
      simpa only [shiftConfig, nextSiteEquiv, Equiv.ofBijective_apply] using hprod
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
  · intro r _ hr; simp [hr.symm]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma kickGate_unitary (b : ℝ) : (kickGate b)ᴴ * kickGate b = 1 := by
  have htrig : ((Real.cos b : ℂ) ^ 2 + (Real.sin b : ℂ) ^ 2) = 1 := by
    exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq b] : Real.cos b ^ 2 + Real.sin b ^ 2 = 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [kickGate, pauliI, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
      Complex.star_def, map_sub, map_mul, map_one, map_zero, Complex.conj_I,
      Complex.conj_ofReal]; ring_nf; try (simp only [Complex.I_sq]; linear_combination htrig))

lemma fieldGate_unitary (h : ℝ) : (fieldGate h)ᴴ * fieldGate h = 1 := by
  have htrig : ((Real.cos h : ℂ) ^ 2 + (Real.sin h : ℂ) ^ 2) = 1 := by
    exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq h] : Real.cos h ^ 2 + Real.sin h ^ 2 = 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [fieldGate, pauliI, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
      Complex.star_def, map_sub, map_mul, map_neg, map_one, map_zero, Complex.conj_I,
      Complex.conj_ofReal]; ring_nf; try (simp only [Complex.I_sq]; linear_combination htrig))

lemma tensorPow_conjTranspose (L : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorPow L V)ᴴ = tensorPow L Vᴴ := by
  ext s t
  simp [tensorPow, Matrix.conjTranspose_apply]

lemma tensorPow_mul (L : ℕ) (V W : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPow L V * tensorPow L W = tensorPow L (V * W) := by
  ext s t
  simp only [Matrix.mul_apply, tensorPow]
  have h : (∑ r : Config L, (∏ j : Fin L, V (s j) (r j)) * ∏ j : Fin L, W (r j) (t j)) =
      ∑ r : Config L, ∏ j : Fin L, (V (s j) (r j) * W (r j) (t j)) :=
    Finset.sum_congr rfl fun r _ => (Finset.prod_mul_distrib).symm
  rw [h, (Fintype.prod_sum fun j a => V (s j) a * W a (t j)).symm]

lemma tensorPow_one (L : ℕ) : tensorPow L (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext s t
  simp only [tensorPow, Matrix.one_apply]
  by_cases h : s = t
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
    have ⟨j, hj⟩ : ∃ j, s j ≠ t j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma tensorPow_unitary (L : ℕ) {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1) :
    (tensorPow L V)ᴴ * tensorPow L V = 1 := by
  rw [tensorPow_conjTranspose, tensorPow_mul, hV, tensorPow_one]

lemma isingDLayer_unitary (L : ℕ) : (isingDLayer L)ᴴ * isingDLayer L = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isingDLayer, Matrix.one_apply,
    Complex.star_def]
  rw [Finset.sum_eq_single s]
  · simp only [↓reduceIte]
    by_cases h : s = t
    · subst h
      simp only [↓reduceIte]
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have : conj (-Complex.I * (↑Real.pi / 4) * (↑(zSign (s j)) * ↑(zSign (s (nextSite L j))))) +
          -Complex.I * (↑Real.pi / 4) * (↑(zSign (s j)) * ↑(zSign (s (nextSite L j)))) = 0 := by
        simp [Complex.conj_ofReal, map_ofNat]
      rw [this, Complex.exp_zero]
    · simp [h]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma isingDLayer_mul_conjTranspose (L : ℕ) : isingDLayer L * (isingDLayer L)ᴴ = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isingDLayer, Matrix.one_apply,
    Complex.star_def]
  rw [Finset.sum_eq_single s]
  · simp only [↓reduceIte]
    by_cases h : s = t
    · subst h
      simp only [↓reduceIte]
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have : -Complex.I * (↑Real.pi / 4) * (↑(zSign (s j)) * ↑(zSign (s (nextSite L j)))) +
          conj (-Complex.I * (↑Real.pi / 4) * (↑(zSign (s j)) * ↑(zSign (s (nextSite L j))))) = 0 := by
        simp [Complex.conj_ofReal, map_ofNat]
      rw [this, Complex.exp_zero]
    · simp [h, Ne.symm h]
  · intro r _ hr; simp [Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma circuitUbh_unitary (L : ℕ) (b h : ℝ) :
    (circuitUbh L b h)ᴴ * circuitUbh L b h = 1 := by
  simp only [circuitUbh, Matrix.conjTranspose_mul]
  calc (tensorPow L (fieldGate h))ᴴ * ((isingDLayer L)ᴴ * (tensorPow L (kickGate b))ᴴ) *
        (tensorPow L (kickGate b) * isingDLayer L * tensorPow L (fieldGate h))
    _ = (tensorPow L (fieldGate h))ᴴ * (isingDLayer L)ᴴ *
        ((tensorPow L (kickGate b))ᴴ * tensorPow L (kickGate b)) *
        isingDLayer L * tensorPow L (fieldGate h) := by simp only [Matrix.mul_assoc]
    _ = (tensorPow L (fieldGate h))ᴴ * ((isingDLayer L)ᴴ * isingDLayer L) *
        tensorPow L (fieldGate h) := by
        rw [tensorPow_unitary L (kickGate_unitary b), Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [isingDLayer_unitary, Matrix.mul_one, tensorPow_unitary L (fieldGate_unitary h)]

lemma shiftOp_comm_circuitUbh (L : ℕ) (b h : ℝ) :
    shiftOp L * circuitUbh L b h = circuitUbh L b h * shiftOp L := by
  simp only [circuitUbh]
  calc shiftOp L * (tensorPow L (kickGate b) * isingDLayer L * tensorPow L (fieldGate h))
    _ = (shiftOp L * tensorPow L (kickGate b)) * isingDLayer L * tensorPow L (fieldGate h) := by
        simp only [Matrix.mul_assoc]
    _ = tensorPow L (kickGate b) * (shiftOp L * isingDLayer L) * tensorPow L (fieldGate h) := by
        rw [shiftOp_comm_tensorPow]; simp only [Matrix.mul_assoc]
    _ = tensorPow L (kickGate b) * isingDLayer L * (shiftOp L * tensorPow L (fieldGate h)) := by
        rw [shiftOp_comm_isingDLayer]; simp only [Matrix.mul_assoc]
    _ = tensorPow L (kickGate b) * isingDLayer L * tensorPow L (fieldGate h) * shiftOp L := by
        rw [shiftOp_comm_tensorPow]; simp only [Matrix.mul_assoc]

lemma shiftOp_conj_embedTwoSite_ZZ {L : ℕ} (j : Fin L) :
    shiftOp L * embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j) * (shiftOp L)ᴴ =
      embedTwoSite L (twoSiteKron pauliZ pauliZ) (nextSite L j) (nextSite L (nextSite L j)) := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftOp_eq_ite, Complex.star_def]
  rw [Finset.sum_eq_single (shiftConfig L t)]
  · simp only [↓reduceIte, map_one, mul_one]
    rw [Finset.sum_eq_single (shiftConfig L s)]
    · simp only [↓reduceIte, one_mul, embedTwoSite, twoSiteKron, shiftConfig]
      have hcond : (∀ m, m ≠ j → m ≠ nextSite L j → s (nextSite L m) = t (nextSite L m)) ↔
          (∀ m, m ≠ nextSite L j → m ≠ nextSite L (nextSite L j) → s m = t m) := by
        constructor
        · intro hall m hm1 hm2
          obtain ⟨k, hk⟩ := (nextSiteEquiv L).surjective m
          subst hk
          exact hall k (fun h => hm1 (congrArg (nextSite L) h))
            (fun h => hm2 (congrArg (nextSite L) h))
        · intro hall m hm1 hm2
          exact hall (nextSite L m) (fun h => hm1 (nextSite_injective L h))
            (fun h => hm2 (nextSite_injective L h))
      simp only [hcond]
    · intro r _ hr
      simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma expectVal_ZZ_eq_of_shift_eigenvec {L : ℕ} (hL : 2 ≤ L)
    {φ : Config L → ℂ} {ν : ℂ} (hnorm : isNormalized φ)
    (hshift : (shiftOp L).mulVec φ = ν • φ) (j : Fin L) :
    expectVal φ (embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j)) =
      expectVal φ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  have hν : ‖ν‖ = 1 := eigenval_norm_one (shiftOp L) (shiftOp_unitary L) hnorm hshift
  have hshiftH : (shiftOp L)ᴴ.mulVec φ = conj ν • φ :=
    conjTranspose_mulVec_of_unitary_eigenvec (shiftOp L) (shiftOp_unitary L) hnorm hshift
  have hstep : ∀ k : Fin L,
      expectVal φ (embedTwoSite L (twoSiteKron pauliZ pauliZ) (nextSite L k) (nextSite L (nextSite L k))) =
        expectVal φ (embedTwoSite L (twoSiteKron pauliZ pauliZ) k (nextSite L k)) := by
    intro k
    have hconj : ((shiftOp L)ᴴ)ᴴ * embedTwoSite L (twoSiteKron pauliZ pauliZ) k (nextSite L k) * (shiftOp L)ᴴ =
        embedTwoSite L (twoSiteKron pauliZ pauliZ) (nextSite L k) (nextSite L (nextSite L k)) := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact shiftOp_conj_embedTwoSite_ZZ k
    rw [← hconj, ← expectVal_conj_unitary', hshiftH, expectVal_smul']
    simp [hν]
  have hiter : ∀ n : ℕ,
      expectVal φ (embedTwoSite L (twoSiteKron pauliZ pauliZ)
        ⟨n % L, Nat.mod_lt _ (by omega)⟩
        (nextSite L ⟨n % L, Nat.mod_lt _ (by omega)⟩)) =
      expectVal φ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    intro n
    induction n with
    | zero =>
      congr 2; apply Fin.ext; dsimp [nextSite]
      exact Nat.mod_eq_of_lt (by omega)
    | succ m ih =>
      have hnext : nextSite L ⟨m % L, Nat.mod_lt _ (by omega)⟩ =
          ⟨(m + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [nextSite]
        rw [Nat.mod_add_mod]
      rw [← hnext, hstep, ih]
  have := hiter j.val
  simpa [Nat.mod_eq_of_lt j.isLt] using this

/-! ## Section 3: Diagonal `H_1 = ∑_j Z_j Z_{j+1}` and Dimer Scar Algebra -/

def H1Op (L : ℕ) : QubitOp L :=
  ∑ j : Fin L, embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j)

lemma H1Op_apply_diag {L : ℕ} (_hL : 2 ≤ L) (s t : Config L) :
    H1Op L s t =
      if s = t then
        ∑ j : Fin L, (zSign (s j) * zSign (s (nextSite L j)) : ℂ)
      else 0 := by
  simp only [H1Op, Matrix.sum_apply, embedTwoSite, twoSiteKron]
  by_cases h : s = t
  · subst h
    simp only [↓reduceIte, pauliZ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz : ∀ a : Fin 2, (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) a a = (zSign a : ℂ) := by
      intro a; fin_cases a <;> simp [zSign]
    simp only [implies_true, ↓reduceIte]
    rw [hz (s j), hz (s (nextSite L j))]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hrest
    · have hj_ne : s j ≠ t j ∨ s (nextSite L j) ≠ t (nextSite L j) := by
        by_contra hall; push Not at hall
        apply h; funext m
        by_cases h1 : m = j
        · subst h1; exact hall.1
        · by_cases h2 : m = nextSite L j
          · subst h2; exact hall.2
          · exact hrest m h1 h2
      rcases hj_ne with h1 | h2
      · have : pauliZ (s j) (t j) = 0 := by
          generalize s j = a at h1 ⊢; generalize t j = b at h1 ⊢
          fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
        simp [this]
      · have : pauliZ (s (nextSite L j)) (t (nextSite L j)) = 0 := by
          generalize s (nextSite L j) = a at h2 ⊢; generalize t (nextSite L j) = b at h2 ⊢
          fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
        simp [this]
    · rfl

lemma hasDerivAt_diagZZExp_entry (L : ℕ) (hL : 2 ≤ L) (s t : Config L) :
    HasDerivAt (fun δ : ℝ => diagZZExp L δ s t) ((-Complex.I • H1Op L) s t) 0 := by
  simp only [diagZZExp, Matrix.smul_apply, smul_eq_mul, H1Op_apply_diag hL]
  by_cases h : s = t
  · simp only [h, ↓reduceIte]
    set E : ℂ := ∑ j : Fin L, (zSign (t j) * zSign (t (nextSite L j)) : ℂ)
    have h1 : HasDerivAt (fun δ : ℝ => (-Complex.I * E) * (δ : ℂ)) (-Complex.I * E) 0 := by
      have := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-Complex.I * E)
      simpa using this
    have h2 := h1.cexp
    convert h2 using 1
    · funext δ; congr 1; ring
    · simp
  · simp only [h, ↓reduceIte, mul_zero]
    exact hasDerivAt_const 0 0

lemma hasDerivAt_circuitUbhDelta_entry (L : ℕ) (hL : 2 ≤ L) (b h : ℝ) (s t : Config L) :
    HasDerivAt (fun δ : ℝ => circuitUbhDelta L b h δ s t)
      ((-Complex.I • (circuitUbh L b h * H1Op L)) s t) 0 := by
  have hsum : ∀ δ : ℝ, circuitUbhDelta L b h δ s t =
      ∑ r : Config L, circuitUbh L b h s r * diagZZExp L δ r t := by
    intro δ; simp [circuitUbhDelta, Matrix.mul_apply]
  simp_rw [hsum]
  have hterm : ∀ r : Config L,
      HasDerivAt (fun δ : ℝ => circuitUbh L b h s r * diagZZExp L δ r t)
        (circuitUbh L b h s r * (-Complex.I * H1Op L r t)) 0 := fun r =>
    (hasDerivAt_diagZZExp_entry L hL r t).const_mul (circuitUbh L b h s r)
  have htot := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) => hterm r
  have hval : (-Complex.I • (circuitUbh L b h * H1Op L)) s t =
      ∑ r : Config L, circuitUbh L b h s r * (-Complex.I * H1Op L r t) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hval]
  exact htot

/-! ## Section 4: Part (1) — Perturbation-Selected Eigenbases -/


end Helpers
end StrongETHCircuits.Perturbation
