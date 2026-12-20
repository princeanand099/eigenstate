import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import StrongETHCircuits.GapAndHolder.Part04

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
local instance : IsDomain (ZMod 2) := NoZeroDivisors.to_isDomain _
/-- Master perturbation lemma for even integer times `t : ℤ` on `P ∈ {X_0, Z_0}`. -/
lemma exists_tau_even_approx (s : ℝ) (ω : InfChainState)
    (hinv : isTau2Shift2Invariant (Real.pi / 4 + s) ω)
    (p0 : PauliStringInf)
    (hfwd : ∀ n : ℕ, ∑ k ∈ Finset.range n,
      ((cliffStep^[k + 1] (toSymp p0)).1.support.card : ℝ) ≤ (n : ℝ) ^ 2)
    (hbwd : ∀ n : ℕ, ∑ k ∈ Finset.range n,
      ((cliffStepInv^[k] (toSymp p0)).1.support.card : ℝ) ≤ (n : ℝ) ^ 2)
    (t : ℤ) (ht : Even t) :
    ∃ (q : PauliStringInf) (ph : ℂ),
      ‖ph‖ = 1 ∧
      starRingEnd ℂ ph = ph ∧
      toSymp q = (if 0 ≤ t then cliffStep^[t.natAbs] (toSymp p0)
                  else cliffStepInv^[t.natAbs] (toSymp p0)) ∧
      ‖ω.toFun (Finsupp.single q ph) - ω.toFun (Finsupp.single p0 1)‖ ≤
        2 * |s| * (t : ℝ) ^ 2 := by
  obtain ⟨k0, hk0⟩ := ht
  by_cases ht0 : 0 ≤ t
  · obtain ⟨q, ph, hph, hq_eq, hq_symp⟩ := tauUhInf_pi_4_iter_single t.natAbs p0
    have hreal : starRingEnd ℂ ph = ph := by
      apply phase_real_of_localStar_single (q := q)
      rw [← hq_eq, ← tauUhInf_iter_map_star, pauliString_hermitian_of_real_phase _ _ (by simp)]
    have heven : ∃ r : ℕ, t.natAbs = 2 * r := ⟨k0.natAbs, by omega⟩
    obtain ⟨r, hr⟩ := heven
    have hinv_eq : ω.toFun (Finsupp.single p0 1) =
        ω.toFun ((tauUhInf (Real.pi / 4 + s))^[t.natAbs] (Finsupp.single p0 1)) := by
      rw [hr]; exact (state_tau_even_eq hinv r (Finsupp.single p0 1)).symm
    refine ⟨q, ph, hph, hreal, by simp [ht0, hq_symp], ?_⟩
    rw [norm_sub_rev, hinv_eq, ← hq_eq, ← map_sub]
    calc ‖ω.toFun ((tauUhInf (Real.pi / 4 + s))^[t.natAbs] (Finsupp.single p0 1) -
            (tauUhInf (Real.pi / 4))^[t.natAbs] (Finsupp.single p0 1))‖
        ≤ 2 * |s| * ∑ k ∈ Finset.range t.natAbs,
            ((cliffStep^[k + 1] (toSymp p0)).1.support.card : ℝ) :=
          state_norm_tau_iter_diff_le s t.natAbs ω p0
      _ ≤ 2 * |s| * (t.natAbs : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left (hfwd t.natAbs) (by positivity)
      _ = 2 * |s| * (t : ℝ) ^ 2 := by
          congr 1
          have hcast : ((t.natAbs : ℕ) : ℝ) = (t : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg ht0]
          rw [hcast]
  · obtain ⟨q, hq_symp⟩ := exists_pauliString_of_toSymp (cliffStepInv^[t.natAbs] (toSymp p0))
    obtain ⟨r_p, rh, hrh, hr_eq, hr_symp⟩ := tauUhInf_pi_4_iter_single t.natAbs q
    have hr_eq_p0 : r_p = p0 := pauliString_eq_of_toSymp_eq (by
      rw [hr_symp, hq_symp, cliffStep_iter_comp_inv])
    rw [hr_eq_p0] at hr_eq
    have hrh_real : starRingEnd ℂ rh = rh := by
      have hst_q : localStar (Finsupp.single q 1) = Finsupp.single q 1 :=
        pauliString_hermitian_of_real_phase q 1 (by simp)
      apply phase_real_of_localStar_single (q := p0)
      rw [← hr_eq, ← tauUhInf_iter_map_star, hst_q]
    set ph : ℂ := rh⁻¹
    have hph : ‖ph‖ = 1 := by simp [ph, hrh]
    have hph_real : starRingEnd ℂ ph = ph := by simp [ph, hrh_real]
    have hrh_ne : rh ≠ 0 := by intro h; rw [h, norm_zero] at hrh; norm_num at hrh
    have hiter_q : (tauUhInf (Real.pi / 4))^[t.natAbs] (Finsupp.single q ph) =
        Finsupp.single p0 1 := by
      have hlin_s : ∀ (h' : ℝ) (n : ℕ) (c : ℂ) (X : LocalOpInf),
          (tauUhInf h')^[n] (c • X) = c • (tauUhInf h')^[n] X := by
        intro h' n; induction n with
        | zero => intro c X; rfl
        | succ n ih => intro c X; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
            tauUhInf_smul, ih]
      rw [show Finsupp.single q ph = ph • Finsupp.single q 1 by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          hlin_s, hr_eq, Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hrh_ne]
    have heven : ∃ r : ℕ, t.natAbs = 2 * r := ⟨k0.natAbs, by omega⟩
    obtain ⟨r, hr⟩ := heven
    have hinv_eq : ω.toFun (Finsupp.single q ph) =
        ω.toFun ((tauUhInf (Real.pi / 4 + s))^[t.natAbs] (Finsupp.single q ph)) := by
      rw [hr]; exact (state_tau_even_eq hinv r (Finsupp.single q ph)).symm
    refine ⟨q, ph, hph, hph_real, by simp [ht0, hq_symp], ?_⟩
    rw [hinv_eq, ← hiter_q, ← map_sub]
    have hlin_s : ∀ (h' : ℝ) (n : ℕ) (c : ℂ) (X : LocalOpInf),
        (tauUhInf h')^[n] (c • X) = c • (tauUhInf h')^[n] X := by
      intro h' n; induction n with
      | zero => intro c X; rfl
      | succ n ih => intro c X; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          tauUhInf_smul, ih]
    rw [show Finsupp.single q ph = ph • Finsupp.single q 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        hlin_s, hlin_s, ← smul_sub, map_smul, smul_eq_mul, norm_mul, hph, one_mul]
    have hrev : ∑ k ∈ Finset.range t.natAbs,
        ((cliffStep^[k + 1] (toSymp q)).1.support.card : ℝ) =
        ∑ j ∈ Finset.range t.natAbs,
        ((cliffStepInv^[j] (toSymp p0)).1.support.card : ℝ) := by
      rw [hq_symp]
      have hcongr : ∑ k ∈ Finset.range t.natAbs,
          ((cliffStep^[k + 1] (cliffStepInv^[t.natAbs] (toSymp p0))).1.support.card : ℝ) =
          ∑ k ∈ Finset.range t.natAbs,
          ((cliffStepInv^[t.natAbs - (k + 1)] (toSymp p0)).1.support.card : ℝ) :=
        Finset.sum_congr rfl fun k hk => by
          rw [Finset.mem_range] at hk
          rw [cliffStep_add_comp_inv (k + 1) t.natAbs (by omega)]
      rw [hcongr, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show t.natAbs - (t.natAbs - 1 - j + 1) = j by omega]
    calc ‖ω.toFun ((tauUhInf (Real.pi / 4 + s))^[t.natAbs] (Finsupp.single q 1) -
            (tauUhInf (Real.pi / 4))^[t.natAbs] (Finsupp.single q 1))‖
        ≤ 2 * |s| * ∑ k ∈ Finset.range t.natAbs,
            ((cliffStep^[k + 1] (toSymp q)).1.support.card : ℝ) :=
          state_norm_tau_iter_diff_le s t.natAbs ω q
      _ = 2 * |s| * ∑ j ∈ Finset.range t.natAbs,
            ((cliffStepInv^[j] (toSymp p0)).1.support.card : ℝ) := by rw [hrev]
      _ ≤ 2 * |s| * (t.natAbs : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left (hbwd t.natAbs) (by positivity)
      _ = 2 * |s| * (t : ℝ) ^ 2 := by
          congr 1
          have : (t.natAbs : ℝ) = -(t : ℝ) := by
            have h1 : (t.natAbs : ℤ) = -t := Int.ofNat_natAbs_of_nonpos (by omega)
            have h2 : ((t.natAbs : ℤ) : ℝ) = ((-t : ℤ) : ℝ) := congrArg _ h1
            simpa using h2
          rw [this]; ring

/-- Average bound from a pairwise anticommuting Hermitian Pauli clique approximated in `ω`. -/
lemma clique_avg_bound {N : ℕ} (hN : 0 < N) (ω : InfChainState) (A : LocalOpInf) (eps : Fin N → ℝ)
    (q : Fin N → PauliStringInf) (ph : Fin N → ℂ)
    (hph : ∀ i, ‖ph i‖ = 1)
    (hreal : ∀ i, starRingEnd ℂ (ph i) = ph i)
    (hanti : ∀ i j, i ≠ j →
      localMul (Finsupp.single (q i) (ph i)) (Finsupp.single (q j) (ph j)) =
      -localMul (Finsupp.single (q j) (ph j)) (Finsupp.single (q i) (ph i)))
    (hdiff : ∀ i, ‖ω.toFun (Finsupp.single (q i) (ph i)) - ω.toFun A‖ ≤ eps i) :
    ‖ω.toFun A‖ ≤ 1 / Real.sqrt N + (∑ i : Fin N, eps i) / N := by
  let P : Fin N → LocalOpInf := fun i => Finsupp.single (q i) (ph i)
  have hH : ∀ i, localStar (P i) = P i :=
    fun i => pauliString_hermitian_of_real_phase (q i) (ph i) (hreal i)
  have hsq : ∀ i, localMul (P i) (P i) = Finsupp.single 0 1 := fun i => by
    change localMul (Finsupp.single (q i) (ph i)) (Finsupp.single (q i) (ph i)) = Finsupp.single 0 1
    rw [localMul_single]
    have hself : (pauliStringMul (q i) (q i)).1 = 1 ∧ (pauliStringMul (q i) (q i)).2 = 0 := by
      constructor
      · rw [pauliStringMul_fst_eq_prod _ _ Finset.Subset.rfl]
        refine Finset.prod_eq_one fun m _ => ?_
        have hm : q i m = 0 ∨ q i m = 1 ∨ q i m = 2 ∨ q i m = 3 := by omega
        rcases hm with hm | hm | hm | hm <;> simp [hm, pauliMulPhase]
      · ext m; rw [pauliStringMul_snd_apply]
        have hm : q i m = 0 ∨ q i m = 1 ∨ q i m = 2 ∨ q i m = 3 := by omega
        rcases hm with hm | hm | hm | hm <;> simp [hm, pauliMulIdx]
    rw [hself.1, hself.2, mul_one]
    have hph_sq : ph i * ph i = 1 := by
      have h1 : ph i * starRingEnd ℂ (ph i) = (Complex.normSq (ph i) : ℂ) :=
        Complex.mul_conj (ph i)
      rw [Complex.normSq_eq_norm_sq, hreal i, hph i] at h1
      simpa using h1
    rw [hph_sq]
  -- Prove ‖ω(∑ P_i)‖ ≤ √N directly via (∑ P_i)² = N·1 and positivity of ω
  have hcl : ‖ω.toFun (∑ i : Fin N, P i)‖ ≤ Real.sqrt N := by
    set S : LocalOpInf := ∑ i : Fin N, P i
    have hSH : localStar S = S := by
      rw [localStar_sum]; exact Finset.sum_congr rfl fun i _ => hH i
    have hSsq : localMul S S = (N : ℂ) • Finsupp.single 0 1 := by
      rw [localMul_sum_left]
      have hexp : ∑ i : Fin N, localMul (P i) S = ∑ i : Fin N, ∑ j : Fin N, localMul (P i) (P j) :=
        Finset.sum_congr rfl fun i _ => localMul_sum_right _ _ _
      have hsplit : ∑ i : Fin N, ∑ j : Fin N, localMul (P i) (P j) =
          ∑ _i : Fin N, (Finsupp.single 0 1 : LocalOpInf) +
          ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then localMul (P i) (P j) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdiag : (Finsupp.single 0 1 : LocalOpInf) =
            ∑ j : Fin N, if i = j then localMul (P i) (P j) else 0 := by
          simp [Finset.sum_ite_eq, hsq i]
        rw [hdiag, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
      have hoff : ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then localMul (P i) (P j) else 0) = 0 := by
        have hdup : (2 : ℂ) • ∑ i : Fin N, ∑ j : Fin N,
            (if i ≠ j then localMul (P i) (P j) else 0) = 0 := by
          have hswap : ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then localMul (P i) (P j) else 0) =
              ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then localMul (P j) (P i) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h : i = j <;> simp [h, Ne.symm]
          rw [two_smul]; conv_lhs => rhs; rw [hswap]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_eq_zero; intro i _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_eq_zero; intro j _
          by_cases h : i ≠ j
          · simp only [ite_eq_left h]
            change localMul (Finsupp.single (q i) (ph i)) (Finsupp.single (q j) (ph j)) +
                   localMul (Finsupp.single (q j) (ph j)) (Finsupp.single (q i) (ph i)) = 0
            rw [hanti i j h, neg_add_cancel]
          · simp [h]
        exact (smul_eq_zero.mp hdup).resolve_left two_ne_zero
      rw [hexp, hsplit, hoff, add_zero, Finset.sum_const, Finset.card_fin]
      ext p; simp
    have hS_im : (ω.toFun S).im = 0 := by
      have hpos := (ω.pos (S + Finsupp.single 0 1)).2
      have hexp : localMul (localStar (S + Finsupp.single 0 1)) (S + Finsupp.single 0 1) =
          ((N : ℂ) + 1) • Finsupp.single 0 1 + (2 : ℂ) • S := by
        rw [localStar_add, hSH, localStar_one, localMul_add_left, localMul_add_right,
          localMul_add_right, hSsq, localMul_one_right, localMul_one_left, localMul_one_left,
          two_smul, add_smul, one_smul]; abel
      rw [hexp, map_add, map_smul, map_smul, ω.map_one] at hpos
      simp only [smul_eq_mul, mul_one, Complex.add_im, Complex.natCast_im, Complex.one_im,
        Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, zero_add] at hpos
      linarith
    have hS_re_sq : (ω.toFun S).re ^ 2 ≤ (N : ℝ) := by
      set r : ℝ := (ω.toFun S).re
      have hpos := (ω.pos (S - (r : ℂ) • Finsupp.single 0 1)).1
      have hexp : localMul (localStar (S - (r : ℂ) • Finsupp.single 0 1))
          (S - (r : ℂ) • Finsupp.single 0 1) =
          ((N : ℂ) + (r : ℂ) ^ 2) • Finsupp.single 0 1 - (2 * (r : ℂ)) • S := by
        rw [localStar_sub, hSH, localStar_smul, localStar_one, Complex.conj_ofReal,
          localMul_sub_left, localMul_sub_right, localMul_sub_right, hSsq,
          localMul_smul_right, localMul_smul_left, localMul_smul_left, localMul_smul_right,
          localMul_one_right, localMul_one_left, smul_smul, add_smul, two_mul, add_smul]
        ext p; simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          localMul_one_left]
        ring
      rw [hexp, map_sub, map_smul, map_smul, ω.map_one] at hpos
      have hS_eq : ω.toFun S = (r : ℂ) := Complex.ext rfl hS_im
      rw [hS_eq] at hpos
      simp only [smul_eq_mul, mul_one, Complex.sub_re, Complex.add_re, Complex.natCast_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.re_ofNat, Complex.im_ofNat, pow_two] at hpos
      nlinarith
    have hnorm_eq : ‖ω.toFun S‖ = |(ω.toFun S).re| := by
      conv_lhs => rw [(Complex.ext rfl hS_im : ω.toFun S = ((ω.toFun S).re : ℂ))]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    have : |(ω.toFun S).re| ^ 2 ≤ (N : ℝ) := by rwa [sq_abs]
    exact Real.le_sqrt_of_sq_le this
  have hsum_le : (N : ℝ) * ‖ω.toFun A‖ ≤ Real.sqrt N + ∑ i : Fin N, eps i := by
    have htri : ‖∑ i : Fin N, ω.toFun A‖ ≤
        ‖∑ i : Fin N, ω.toFun (P i)‖ + ‖∑ i : Fin N, (ω.toFun A - ω.toFun (P i))‖ := by
      have : ∑ i : Fin N, ω.toFun A =
          (∑ i : Fin N, ω.toFun (P i)) + ∑ i : Fin N, (ω.toFun A - ω.toFun (P i)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by abel
      rw [this]; exact norm_add_le _ _
    have hN_eq : ‖∑ i : Fin N, ω.toFun A‖ = (N : ℝ) * ‖ω.toFun A‖ := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hP_sum : ‖∑ i : Fin N, ω.toFun (P i)‖ ≤ Real.sqrt N := by
      have : ∑ i : Fin N, ω.toFun (P i) = ω.toFun (∑ i : Fin N, P i) := (map_sum _ _ _).symm
      rw [this]; exact hcl
    have he_sum : ‖∑ i : Fin N, (ω.toFun A - ω.toFun (P i))‖ ≤ ∑ i : Fin N, eps i := by
      calc ‖∑ i : Fin N, (ω.toFun A - ω.toFun (P i))‖
          ≤ ∑ i : Fin N, ‖ω.toFun A - ω.toFun (P i)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin N, eps i := Finset.sum_le_sum fun i _ => by rw [norm_sub_rev]; exact hdiff i
    linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  calc ‖ω.toFun A‖
      = ((N : ℝ) * ‖ω.toFun A‖) / N := by field_simp
    _ ≤ (Real.sqrt N + ∑ i : Fin N, eps i) / N := by gcongr
    _ = Real.sqrt N / N + (∑ i : Fin N, eps i) / N := by rw [add_div]
    _ = 1 / Real.sqrt N + (∑ i : Fin N, eps i) / N := by
        congr 1; field_simp; exact Real.sq_sqrt hNpos.le

/-! ## Section 6: The `X_0` Clique and Hölder Bound -/

/-- `sympForm` of `cliffStep^[k]` vs `cliffStepInv^[k]` gives the same anticommutation bit. -/
lemma sympForm_cliffStep_even_diff (u v : PauliSymp) (t₁ t₂ : ℤ) (a : ℤ) :
    sympForm
      (if 0 ≤ t₁ then cliffStep^[t₁.natAbs] u else cliffStepInv^[t₁.natAbs] u)
      (if 0 ≤ t₂ then cliffStep^[t₂.natAbs] v else cliffStepInv^[t₂.natAbs] v) a =
    sympForm
      (if 0 ≤ t₁ - t₂ then cliffStep^[(t₁ - t₂).natAbs] u else cliffStepInv^[(t₁ - t₂).natAbs] u)
      v a := by
  let cZ : ℤ → PauliSymp → PauliSymp := fun t x =>
    if 0 ≤ t then cliffStep^[t.natAbs] x else cliffStepInv^[t.natAbs] x
  have hiter_symp : ∀ (n : ℕ) (x y : PauliSymp),
      sympForm (cliffStep^[n] x) (cliffStep^[n] y) a = sympForm x y a := by
    intro n; induction n with
    | zero => intro x y; rfl
    | succ n ih => intro x y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        sympForm_cliffStep, ih]
  have hinv_symp : ∀ (n : ℕ) (x y : PauliSymp),
      sympForm (cliffStepInv^[n] x) (cliffStepInv^[n] y) a = sympForm x y a := by
    intro n x y
    have := hiter_symp n (cliffStepInv^[n] x) (cliffStepInv^[n] y)
    rw [cliffStep_iter_comp_inv, cliffStep_iter_comp_inv] at this
    exact this.symm
  have hcZ_symp : ∀ (t : ℤ) (x y : PauliSymp), sympForm (cZ t x) (cZ t y) a = sympForm x y a := by
    intro t x y; dsimp only [cZ]; split_ifs
    · exact hiter_symp _ _ _
    · exact hinv_symp _ _ _
  have hcZ_add : ∀ (s t : ℤ) (x : PauliSymp), cZ (s + t) x = cZ s (cZ t x) := by
    intro s t x
    dsimp only [cZ]
    by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t <;> by_cases hst : 0 ≤ s + t <;>
      simp only [hs, ht, hst, ↓reduceIte]
    · rw [← Function.iterate_add_apply, show s.natAbs + t.natAbs = (s + t).natAbs by omega]
    · omega
    · rw [show s.natAbs = (s + t).natAbs + t.natAbs by omega, Function.iterate_add_apply,
          cliffStep_iter_comp_inv]
    · rw [show t.natAbs = s.natAbs + (s + t).natAbs by omega, Function.iterate_add_apply,
          cliffStep_iter_comp_inv]
    · rw [show t.natAbs = s.natAbs + (s + t).natAbs by omega, Function.iterate_add_apply,
          cliffStepInv_iter_comp]
    · rw [show s.natAbs = (s + t).natAbs + t.natAbs by omega, Function.iterate_add_apply,
          cliffStepInv_iter_comp]
    · omega
    · rw [← Function.iterate_add_apply, show s.natAbs + t.natAbs = (s + t).natAbs by omega]
  have hcZ_zero : ∀ x, cZ 0 x = x := fun x => by simp [cZ]
  change sympForm (cZ t₁ u) (cZ t₂ v) a = sympForm (cZ (t₁ - t₂) u) v a
  rw [← hcZ_symp (-t₂) (cZ t₁ u) (cZ t₂ v), ← hcZ_add, ← hcZ_add,
      neg_add_cancel, hcZ_zero, show -t₂ + t₁ = t₁ - t₂ by ring]

/-- `sympForm` shift symmetry: `sympForm (S^k u) (S^k v) a = sympForm u v a`. -/
lemma f2Pair_shiftF2_add (u v : ℤ →₀ ZMod 2) (k a : ℤ) :
    f2Pair u (shiftF2 k v) a = f2Pair u v (a - k) := by
  unfold f2Pair
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shiftF2_apply]
  congr 2; ring

lemma sympForm_shiftF2 (k : ℤ) (u v : PauliSymp) (a : ℤ) :
    sympForm (shiftF2 k u.1, shiftF2 k u.2) (shiftF2 k v.1, shiftF2 k v.2) a =
      sympForm u v a := by
  have h0 : ∀ w : ℤ →₀ ZMod 2, shiftF2 0 w = w := fun w => by ext j; simp [shiftF2_apply]
  unfold sympForm
  simp only [f2Pair_shiftF2_right, shiftF2_comp, neg_add_cancel, h0]

/-- For `m₁ ≠ m₂`, `S^{2 m₁} τ^{2 m₁}(X_0)` and `S^{2 m₂} τ^{2 m₂}(X_0)` anticommute. -/
lemma X0_clique_sympForm_one {m₁ m₂ : ℤ} (hne : m₁ ≠ m₂) :
    sympForm
      (shiftF2 (2 * m₁) (if 0 ≤ 2 * m₁ then cliffStep^[(2 * m₁).natAbs] (toSymp (pauliSite 0 1))
                          else cliffStepInv^[(2 * m₁).natAbs] (toSymp (pauliSite 0 1))).1,
       shiftF2 (2 * m₁) (if 0 ≤ 2 * m₁ then cliffStep^[(2 * m₁).natAbs] (toSymp (pauliSite 0 1))
                          else cliffStepInv^[(2 * m₁).natAbs] (toSymp (pauliSite 0 1))).2)
      (shiftF2 (2 * m₂) (if 0 ≤ 2 * m₂ then cliffStep^[(2 * m₂).natAbs] (toSymp (pauliSite 0 1))
                          else cliffStepInv^[(2 * m₂).natAbs] (toSymp (pauliSite 0 1))).1,
       shiftF2 (2 * m₂) (if 0 ≤ 2 * m₂ then cliffStep^[(2 * m₂).natAbs] (toSymp (pauliSite 0 1))
                          else cliffStepInv^[(2 * m₂).natAbs] (toSymp (pauliSite 0 1))).2) 0 = 1 := by
  have hgt_case : ∀ {a b : ℤ}, b < a →
      sympForm
        (shiftF2 (2 * a) (if 0 ≤ 2 * a then cliffStep^[(2 * a).natAbs] (toSymp (pauliSite 0 1))
                           else cliffStepInv^[(2 * a).natAbs] (toSymp (pauliSite 0 1))).1,
         shiftF2 (2 * a) (if 0 ≤ 2 * a then cliffStep^[(2 * a).natAbs] (toSymp (pauliSite 0 1))
                           else cliffStepInv^[(2 * a).natAbs] (toSymp (pauliSite 0 1))).2)
        (shiftF2 (2 * b) (if 0 ≤ 2 * b then cliffStep^[(2 * b).natAbs] (toSymp (pauliSite 0 1))
                           else cliffStepInv^[(2 * b).natAbs] (toSymp (pauliSite 0 1))).1,
         shiftF2 (2 * b) (if 0 ≤ 2 * b then cliffStep^[(2 * b).natAbs] (toSymp (pauliSite 0 1))
                           else cliffStepInv^[(2 * b).natAbs] (toSymp (pauliSite 0 1))).2) 0 = 1 := by
    intro a b hba
    let u := if 0 ≤ 2 * a then cliffStep^[(2 * a).natAbs] (toSymp (pauliSite 0 1))
             else cliffStepInv^[(2 * a).natAbs] (toSymp (pauliSite 0 1))
    let v := if 0 ≤ 2 * b then cliffStep^[(2 * b).natAbs] (toSymp (pauliSite 0 1))
             else cliffStepInv^[(2 * b).natAbs] (toSymp (pauliSite 0 1))
    have hshift : sympForm (shiftF2 (2 * a) u.1, shiftF2 (2 * a) u.2)
                           (shiftF2 (2 * b) v.1, shiftF2 (2 * b) v.2) 0 =
                  sympForm u v (2 * a - 2 * b) := by
      have hfL : ∀ (x y : ℤ →₀ ZMod 2) (d c : ℤ), f2Pair (shiftF2 d x) y c = f2Pair x y (c + d) := by
        intro x y d c
        have hsupp : (shiftF2 d x).support = x.support.image (· + d) := by
          ext j; simp only [Finsupp.mem_support_iff, shiftF2_apply, Finset.mem_image]
          exact ⟨fun h => ⟨j - d, h, by omega⟩, fun ⟨i, hi, h⟩ => by subst h; simpa using hi⟩
        unfold f2Pair
        rw [hsupp, Finset.sum_image (fun a _ b _ h => by omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [shiftF2_apply, add_sub_cancel_right]
        congr 1; congr 1; ring
      unfold sympForm
      simp only [f2Pair_shiftF2_right, hfL, zero_add]
      rw [show 2 * a + -(2 * b) = 2 * a - 2 * b by ring]
    change sympForm (shiftF2 (2 * a) u.1, shiftF2 (2 * a) u.2)
                    (shiftF2 (2 * b) v.1, shiftF2 (2 * b) v.2) 0 = 1
    rw [hshift]
    dsimp only [u, v]
    rw [sympForm_cliffStep_even_diff]
    have hpos : 0 ≤ 2 * a - 2 * b := by omega
    simp only [hpos, ↓reduceIte, toSymp_pauliSite, pauliXBit, pauliZBit, Finsupp.single_zero]
    have hlead := (cliffStep_iter_light_cone_X0 (2 * a - 2 * b).natAbs).2.2 (by omega)
    unfold sympForm
    have h1 : f2Pair (cliffStep^[(2 * a - 2 * b).natAbs] (Finsupp.single 0 1, 0)).1 0
        (2 * a - 2 * b) = 0 := by simp [f2Pair]
    have h2 : f2Pair (cliffStep^[(2 * a - 2 * b).natAbs] (Finsupp.single 0 1, 0)).2
        (Finsupp.single 0 1) (2 * a - 2 * b) =
        (cliffStep^[(2 * a - 2 * b).natAbs] (Finsupp.single 0 1, 0)).2 ((2 * a - 2 * b).natAbs : ℤ) := by
      have hsym : ∀ n : ℕ,
          (∀ j : ℤ, (cliffStep^[n] (Finsupp.single 0 1, 0)).1 (-j) =
                    (cliffStep^[n] (Finsupp.single 0 1, 0)).1 j) ∧
          (∀ j : ℤ, (cliffStep^[n] (Finsupp.single 0 1, 0)).2 (-j) =
                    (cliffStep^[n] (Finsupp.single 0 1, 0)).2 j) := by
        intro n; induction n with
        | zero => exact ⟨fun j => by simp [Finsupp.single_apply, eq_comm], fun _ => rfl⟩
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          have hmulT_sym : ∀ v : ℤ →₀ ZMod 2, (∀ j, v (-j) = v j) → ∀ j, mulT v (-j) = mulT v j := by
            intro v hv j; simp only [mulT_apply]
            rw [show -j - 1 = -(j + 1) by ring, show -j + 1 = -(j - 1) by ring, hv, hv, hv]
            abel
          refine ⟨fun j => ?_, fun j => ?_⟩
          · dsimp only [cliffStep]; simp only [Finsupp.add_apply, ih.1 j, ih.2 j]
          · dsimp only [cliffStep]; simp only [Finsupp.add_apply, hmulT_sym _ ih.1 j,
              hmulT_sym _ ih.2 j, ih.2 j]
      have hsw : f2Pair (cliffStep^[(2 * a - 2 * b).natAbs] (Finsupp.single 0 1, 0)).2
          (Finsupp.single 0 1) (2 * a - 2 * b) =
          f2Pair (Finsupp.single 0 1)
            (cliffStep^[(2 * a - 2 * b).natAbs] (Finsupp.single 0 1, 0)).2 (-(2 * a - 2 * b)) := by
        rw [f2Pair_swap]
      rw [hsw]
      unfold f2Pair
      rw [Finsupp.support_single 0 (by decide : (1 : ZMod 2) ≠ 0), Finset.sum_singleton,
          Finsupp.single_eq_same, one_mul, zero_add, (hsym _).2 (2 * a - 2 * b)]
      congr 1; omega
    rw [h1, h2, zero_add, hlead]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hgt_case hlt
    rwa [← sympForm_swap, neg_zero] at this
  · exact hgt_case hgt

/-- `X_0` bound for any `M : ℕ`: `‖ω(X_0)‖ ≤ (2M+1)^{-1/2} + (2/3) |s| ((2M+1)^2 - 1)`. -/
lemma holder_X0_for_M (s : ℝ) (ω : InfChainState)
    (hinv : isTau2Shift2Invariant (Real.pi / 4 + s) ω) (M : ℕ) :
    ‖ω.toFun pauliX0‖ ≤
      1 / Real.sqrt (2 * M + 1) + (2 / 3 : ℝ) * |s| * (((2 * M + 1 : ℕ) : ℝ) ^ 2 - 1) := by
  let N := 2 * M + 1
  let mOf : Fin N → ℤ := fun i => (i.val : ℤ) - (M : ℤ)
  have hhex : ∀ i : Fin N,
      ∃ (q : PauliStringInf) (ph : ℂ),
        ‖ph‖ = 1 ∧ starRingEnd ℂ ph = ph ∧
        toSymp q = (if 0 ≤ 2 * mOf i then cliffStep^[(2 * mOf i).natAbs] (toSymp (pauliSite 0 1))
                    else cliffStepInv^[(2 * mOf i).natAbs] (toSymp (pauliSite 0 1))) ∧
        ‖ω.toFun (Finsupp.single q ph) - ω.toFun pauliX0‖ ≤ 2 * |s| * ((2 * mOf i : ℤ) : ℝ) ^ 2 :=
    fun i => exists_tau_even_approx s ω hinv (pauliSite 0 1)
      sum_light_cone_X0_fwd sum_light_cone_X0_bwd (2 * mOf i) ⟨mOf i, by ring⟩
  choose q0 ph0 hph0 hreal0 hsymp0 hdiff0 using hhex
  let q : Fin N → PauliStringInf := fun i => shiftPauli (2 * mOf i) (q0 i)
  have havg := clique_avg_bound (by omega : 0 < N) ω pauliX0
    (fun i => 2 * |s| * ((2 * mOf i : ℤ) : ℝ) ^ 2) q ph0 hph0 hreal0
    (fun i j hne => by
      have hmi_ne : mOf i ≠ mOf j := by
        intro h; exact hne (Fin.ext (by dsimp [mOf] at h; omega))
      have hsymp : sympForm (toSymp (q i)) (toSymp (q j)) 0 = 1 := by
        have := X0_clique_sympForm_one hmi_ne
        simpa only [q, toSymp_shiftPauli, hsymp0] using this
      have hbase := pauli_single_anticomm_of_sympForm (q i) (q j) 0 hsymp
      rw [neg_zero, shiftPauli_zero_shift] at hbase
      have hs1 : Finsupp.single (q i) (ph0 i) = ph0 i • Finsupp.single (q i) (1 : ℂ) := by
        simp [Finsupp.smul_single]
      have hs2 : Finsupp.single (q j) (ph0 j) = ph0 j • Finsupp.single (q j) (1 : ℂ) := by
        simp [Finsupp.smul_single]
      rw [hs1, hs2, localMul_smul_left, localMul_smul_right, localMul_smul_left,
          localMul_smul_right, smul_smul, smul_smul, mul_comm (ph0 j) (ph0 i)]
      exact eq_neg_of_add_eq_zero_left (by rw [← smul_add, hbase, smul_zero]))
    (fun i => by
      have heq : ω.toFun (Finsupp.single (q i) (ph0 i)) = ω.toFun (Finsupp.single (q0 i) (ph0 i)) := by
        dsimp [q]
        rw [← shiftOpInf_single]
        exact state_shiftInf_even_eq hinv (mOf i) _
      rw [heq]; exact hdiff0 i)
  have hsum_sq : ∑ i : Fin N, ((2 * mOf i : ℤ) : ℝ) ^ 2 =
      (1 / 3 : ℝ) * (N : ℝ) * ((N : ℝ) ^ 2 - 1) := by
    have hlin_zero : ∀ K : ℕ, ∑ i ∈ Finset.range (2 * K + 1), ((i : ℤ) - (K : ℤ)) = 0 := by
      intro K
      induction K with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        have hsh : ∑ x ∈ Finset.range (2 * n + 1), ((x : ℤ) - ((n + 1 : ℕ) : ℤ)) =
            ∑ x ∈ Finset.range (2 * n + 1), ((x : ℤ) - (n : ℤ)) - (2 * n + 1 : ℤ) := by
          have : ∑ x ∈ Finset.range (2 * n + 1), ((x : ℤ) - ((n + 1 : ℕ) : ℤ)) =
              ∑ x ∈ Finset.range (2 * n + 1), (((x : ℤ) - (n : ℤ)) - 1) :=
            Finset.sum_congr rfl fun x _ => by push_cast; ring
          rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
          simp
        rw [hsh, ih]; push_cast; ring
    have hnat : ∀ K : ℕ, 3 * ∑ i ∈ Finset.range (2 * K + 1), (2 * ((i : ℤ) - (K : ℤ))) ^ 2 =
        ((2 * K + 1 : ℕ) : ℤ) * (((2 * K + 1 : ℕ) : ℤ) ^ 2 - 1) := by
      intro K
      induction K with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        have hsh : ∑ x ∈ Finset.range (2 * n + 1), (2 * ((x : ℤ) - ((n + 1 : ℕ) : ℤ))) ^ 2 =
            ∑ x ∈ Finset.range (2 * n + 1), (2 * ((x : ℤ) - (n : ℤ))) ^ 2 +
            4 * (2 * n + 1 : ℤ) := by
          have : ∑ x ∈ Finset.range (2 * n + 1), (2 * ((x : ℤ) - ((n + 1 : ℕ) : ℤ))) ^ 2 =
              ∑ x ∈ Finset.range (2 * n + 1),
                ((2 * ((x : ℤ) - (n : ℤ))) ^ 2 - 8 * ((x : ℤ) - (n : ℤ)) + 4) :=
            Finset.sum_congr rfl fun x _ => by push_cast; ring
          rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hlin_zero n, mul_zero, sub_zero, Finset.sum_const, Finset.card_range]
          simp only [nsmul_eq_mul]; push_cast; ring
        rw [hsh]
        have hexp :
            3 * (∑ x ∈ Finset.range (2 * n + 1), (2 * ((x : ℤ) - (n : ℤ))) ^ 2 +
                 4 * (2 * (n : ℤ) + 1) +
                 (2 * ((2 * (n : ℤ) + 1) - ((n : ℤ) + 1))) ^ 2 +
                 (2 * ((2 * (n : ℤ) + 2) - ((n : ℤ) + 1))) ^ 2) =
            3 * ∑ x ∈ Finset.range (2 * n + 1), (2 * ((x : ℤ) - (n : ℤ))) ^ 2 +
              12 * (2 * (n : ℤ) + 1) + 3 * (2 * (n : ℤ)) ^ 2 + 3 * (2 * (n : ℤ) + 2) ^ 2 := by
          ring
        push_cast at ih ⊢
        rw [show (2 * (n : ℤ) + 1 + 1) = 2 * (n : ℤ) + 2 by ring]
        rw [hexp, ih]; ring
    have hreal : (3 : ℝ) * ∑ i ∈ Finset.range N, ((2 * ((i : ℤ) - (M : ℤ)) : ℤ) : ℝ) ^ 2 =
        (N : ℝ) * ((N : ℝ) ^ 2 - 1) := by
      dsimp only [N]; exact_mod_cast hnat M
    have hfin : ∑ i : Fin N, ((2 * mOf i : ℤ) : ℝ) ^ 2 =
        ∑ i ∈ Finset.range N, ((2 * ((i : ℤ) - (M : ℤ)) : ℤ) : ℝ) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hfin]; linarith
  have hsum_eps : (∑ i : Fin N, 2 * |s| * ((2 * mOf i : ℤ) : ℝ) ^ 2) / (N : ℝ) =
      (2 / 3 : ℝ) * |s| * (((2 * M + 1 : ℕ) : ℝ) ^ 2 - 1) := by
    rw [← Finset.mul_sum, hsum_sq]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    dsimp [N] at hNpos ⊢; field_simp
  rw [hsum_eps] at havg
  refine le_trans havg ?_
  have hN_cast : (N : ℝ) = 2 * (M : ℝ) + 1 := by dsimp [N]; push_cast; ring
  have hN2_cast : ((2 * M + 1 : ℕ) : ℝ) = 2 * (M : ℝ) + 1 := by push_cast; ring
  rw [hN_cast]

/-- Optimization over `M : ℕ`: `‖ω(X_0)‖ ≤ 2 * |s| ^ (1/5)` for `|s| ∈ [0, π/4]`. -/
lemma holder_X0_bound (s : ℝ) (_hs : |s| ≤ Real.pi / 4) (ω : InfChainState)
    (hinv : isTau2Shift2Invariant (Real.pi / 4 + s) ω) :
    ‖ω.toFun pauliX0‖ ≤ 2 * |s| ^ ((1 : ℝ) / 5) := by
  by_cases h0 : |s| = 0
  · rw [h0, Real.zero_rpow (by norm_num : ((1 : ℝ) / 5) ≠ 0), mul_zero]
    by_contra hpos; push Not at hpos
    obtain ⟨M, hM⟩ := exists_nat_gt ((1 / ‖ω.toFun pauliX0‖) ^ 2)
    have hb := holder_X0_for_M s ω hinv M
    rw [h0, mul_zero, zero_mul, add_zero] at hb
    have hN_gt : (1 / ‖ω.toFun pauliX0‖) ^ 2 < (2 * M + 1 : ℝ) := by linarith
    have hsqrt_gt : 1 / ‖ω.toFun pauliX0‖ < Real.sqrt (2 * M + 1) := by
      have := Real.sqrt_lt_sqrt (by positivity) hN_gt
      rwa [Real.sqrt_sq (by positivity)] at this
    have : 1 / Real.sqrt (2 * M + 1) < ‖ω.toFun pauliX0‖ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hsqrt_gt
      linarith
    linarith
  have hd_pos : 0 < |s| := lt_of_le_of_ne (abs_nonneg s) (Ne.symm h0)
  by_cases h1 : (1 / 32 : ℝ) ≤ |s|
  · have hb := holder_X0_for_M s ω hinv 0
    simp at hb
    have hrpow : (1 / 2 : ℝ) ≤ |s| ^ ((1 : ℝ) / 5) := by
      have : ((1 / 32 : ℝ) : ℝ) ^ ((1 : ℝ) / 5) ≤ |s| ^ ((1 : ℝ) / 5) :=
        Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
      have h32 : (1 / 32 : ℝ) ^ ((1 : ℝ) / 5) = 1 / 2 := by
        rw [show (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    linarith
  by_cases h2 : (1 / 1024 : ℝ) ≤ |s|
  · by_cases h2' : (1 / 256 : ℝ) ≤ |s|
    · have hb := holder_X0_for_M s ω hinv 1
      have hsqrt3 : (1 / Real.sqrt 3 : ℝ) ≤ 0.58 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ^ 2 ≤ (0.58 * Real.sqrt 3) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      have hb' : ‖ω.toFun pauliX0‖ ≤ 0.58 + (16 / 3 : ℝ) * |s| := by
        have h : 1 / Real.sqrt (2 * (1 : ℕ) + 1) + (2 / 3 : ℝ) * |s| * (((2 * 1 + 1 : ℕ) : ℝ) ^ 2 - 1) =
            1 / Real.sqrt 3 + (16 / 3 : ℝ) * |s| := by norm_num; ring
        rw [h] at hb; linarith
      by_cases h2'' : (1 / 128 : ℝ) ≤ |s|
      · have hr2 : (0.75 : ℝ) ≤ 2 * |s| ^ ((1 : ℝ) / 5) := by
          have : (0.375 : ℝ) ^ (5 : ℕ) ≤ |s| := by
            calc (0.375 : ℝ) ^ (5 : ℕ) ≤ 1 / 128 := by norm_num
              _ ≤ |s| := h2''
          have := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 5)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
          norm_num at this; linarith
        linarith
      · have hr1 : (0.65 : ℝ) ≤ 2 * |s| ^ ((1 : ℝ) / 5) := by
          have : (0.325 : ℝ) ^ (5 : ℕ) ≤ |s| := by
            calc (0.325 : ℝ) ^ (5 : ℕ) ≤ 1 / 256 := by norm_num
              _ ≤ |s| := h2'
          have := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 5)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
          norm_num at this; linarith
        linarith
    · have hb := holder_X0_for_M s ω hinv 2
      have hsqrt5 : (1 / Real.sqrt 5 : ℝ) ≤ 0.45 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ^ 2 ≤ (0.45 * Real.sqrt 5) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 5]
      have hb' : ‖ω.toFun pauliX0‖ ≤ 0.45 + 16 * |s| := by
        have h : 1 / Real.sqrt (2 * (2 : ℕ) + 1) + (2 / 3 : ℝ) * |s| * (((2 * 2 + 1 : ℕ) : ℝ) ^ 2 - 1) =
            1 / Real.sqrt 5 + 16 * |s| := by norm_num; ring
        rw [h] at hb; linarith
      by_cases h3' : (1 / 512 : ℝ) ≤ |s|
      · have hr2 : (0.56 : ℝ) ≤ 2 * |s| ^ ((1 : ℝ) / 5) := by
          have : (0.28 : ℝ) ^ (5 : ℕ) ≤ |s| := by
            calc (0.28 : ℝ) ^ (5 : ℕ) ≤ 1 / 512 := by norm_num
              _ ≤ |s| := h3'
          have := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 5)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
          norm_num at this; linarith
        linarith
      · have hr1 : (0.50 : ℝ) ≤ 2 * |s| ^ ((1 : ℝ) / 5) := by
          have : (0.25 : ℝ) ^ (5 : ℕ) ≤ |s| := by
            calc (0.25 : ℝ) ^ (5 : ℕ) ≤ 1 / 1024 := by norm_num
              _ ≤ |s| := h2
          have := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 5)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
          norm_num at this; linarith
        linarith
  · -- Tail: |s| < 1/1024, choose M so t = (2M+1) |s|^(2/5) ∈ [1/2, 5/8]
    push Not at h2
    set d := |s|
    set α := d ^ ((2 : ℝ) / 5)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hd_pos _
    have hα_lt : α < 1 / 16 := by
      have : d < (1 / 16 : ℝ) ^ ((5 : ℝ) / 2) := by
        have h16 : (1 / 16 : ℝ) ^ ((5 : ℝ) / 2) = 1 / 1024 := by
          rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hpow := Real.rpow_lt_rpow hd_pos.le this (by norm_num : (0 : ℝ) < 2 / 5)
      rw [← Real.rpow_mul (by norm_num)] at hpow; norm_num at hpow; exact hpow
    let x := (1 / 2 : ℝ) / α
    have hx_gt : 8 < x := by
      dsimp [x]; rw [lt_div_iff₀ hα_pos]; linarith
    let M : ℕ := Nat.ceil ((x - 1) / 2)
    have hM_lo : (x - 1) / 2 ≤ (M : ℝ) := Nat.le_ceil _
    have hM_hi : (M : ℝ) < (x - 1) / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    set N : ℝ := ((2 * M + 1 : ℕ) : ℝ)
    have hN_lo : x ≤ N := by dsimp [N]; push_cast; linarith
    have hN_hi : N ≤ x + 2 := by dsimp [N]; push_cast; linarith
    have hN_pos : 0 < N := by linarith
    set t : ℝ := N * α
    have ht_lo : 1 / 2 ≤ t := by
      dsimp [t]; have := mul_le_mul_of_nonneg_right hN_lo hα_pos.le
      have hxα : x * α = 1 / 2 := div_mul_cancel₀ _ hα_pos.ne'
      linarith
    have ht_hi : t ≤ 5 / 8 := by
      dsimp [t]; have := mul_le_mul_of_nonneg_right hN_hi hα_pos.le
      have hxα : x * α = 1 / 2 := div_mul_cancel₀ _ hα_pos.ne'
      linarith
    have hb := holder_X0_for_M s ω hinv M
    have hstep1 : 1 / Real.sqrt N ≤ Real.sqrt 2 * d ^ ((1 : ℝ) / 5) := by
      have hsq : d ^ ((1 : ℝ) / 5) = Real.sqrt α := by
        rw [Real.sqrt_eq_rpow, show α = d ^ ((2 : ℝ) / 5) from rfl, ← Real.rpow_mul hd_pos.le]
        norm_num
      rw [hsq, div_le_iff₀ (Real.sqrt_pos.mpr hN_pos)]
      calc (1 : ℝ) = Real.sqrt (2 * (1 / 2)) := by norm_num
        _ ≤ Real.sqrt (2 * t) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 2 * Real.sqrt α * Real.sqrt N := by
            rw [show 2 * t = (2 * α) * N by dsimp [t]; ring,
                Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    have hstep2 : (2 / 3 : ℝ) * d * (N ^ 2 - 1) ≤ (2 / 3 : ℝ) * (5 / 8 : ℝ) ^ 2 * d ^ ((1 : ℝ) / 5) := by
      have ht_sq : d * N ^ 2 = t ^ 2 * d ^ ((1 : ℝ) / 5) := by
        dsimp [t, α]
        rw [mul_pow, ← Real.rpow_natCast (d ^ ((2 : ℝ) / 5)) 2,
            ← Real.rpow_mul hd_pos.le,
            show (2 : ℝ) / 5 * ((2 : ℕ) : ℝ) = 4 / 5 by norm_num]
        conv_lhs =>
          rw [show d = d ^ ((1 : ℝ) / 5) * d ^ ((4 : ℝ) / 5) by
                rw [← Real.rpow_add hd_pos]; norm_num]
        ring
      have hsub : d * (N ^ 2 - 1) ≤ d * N ^ 2 := by nlinarith
      calc (2 / 3 : ℝ) * d * (N ^ 2 - 1)
          ≤ (2 / 3 : ℝ) * (d * N ^ 2) := by linarith
        _ = (2 / 3 : ℝ) * t ^ 2 * d ^ ((1 : ℝ) / 5) := by rw [ht_sq]; ring
        _ ≤ (2 / 3 : ℝ) * (5 / 8 : ℝ) ^ 2 * d ^ ((1 : ℝ) / 5) := by
            have : t ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by nlinarith
            nlinarith [Real.rpow_nonneg hd_pos.le ((1 : ℝ) / 5)]
    have hconst : Real.sqrt 2 + (2 / 3 : ℝ) * (5 / 8 : ℝ) ^ 2 ≤ 2 := by
      have hrt2 : Real.sqrt 2 ≤ 1.5 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hd15_nn : 0 ≤ d ^ ((1 : ℝ) / 5) := Real.rpow_nonneg hd_pos.le _
    calc ‖ω.toFun pauliX0‖
        ≤ 1 / Real.sqrt N + (2 / 3 : ℝ) * d * (N ^ 2 - 1) := by
          have hNc : N = 2 * (M : ℝ) + 1 := by dsimp [N]; push_cast; ring
          have hN2c : ((2 * M + 1 : ℕ) : ℝ) = 2 * (M : ℝ) + 1 := by push_cast; ring
          rw [hN2c] at hb
          rw [hNc]; exact hb
      _ ≤ Real.sqrt 2 * d ^ ((1 : ℝ) / 5) +
          (2 / 3 : ℝ) * (5 / 8 : ℝ) ^ 2 * d ^ ((1 : ℝ) / 5) := add_le_add hstep1 hstep2
      _ = (Real.sqrt 2 + (2 / 3 : ℝ) * (5 / 8 : ℝ) ^ 2) * d ^ ((1 : ℝ) / 5) := by ring
      _ ≤ 2 * d ^ ((1 : ℝ) / 5) := mul_le_mul_of_nonneg_right hconst hd15_nn

/-! ## Section 7: The `Z_0` Clique (`q_n` Recurrence, Signed Base-4 Induction) and Hölder Bound -/

/-- Characteristic-2 recurrence coefficient `q(n, k)` for the `x`-polynomial of `cliffStep^[n](Z_0)`. -/
def qCoeff : ℕ → ℤ → ZMod 2
  | 0, _ => 0
  | 1, k => if k = 0 then 1 else 0
  | n + 2, k =>
    if k.natAbs ≥ n + 2 then 0
    else if (n + 2) % 2 = 0 then
      if k % 2 = 0 then qCoeff ((n + 2) / 2) (k / 2)
      else qCoeff ((n + 2) / 2) ((k - 1) / 2) + qCoeff ((n + 2) / 2) ((k + 1) / 2)
    else
      if k % 2 = 0 then qCoeff ((n + 2) / 2 + 1) (k / 2) + qCoeff ((n + 2) / 2) (k / 2)
      else 0
termination_by n _ => n

lemma qCoeff_eq_zero_of_le : ∀ (n : ℕ) (k : ℤ), k.natAbs ≥ n → qCoeff n k = 0
  | 0, _, _ => by simp [qCoeff]
  | 1, k, hk => by simp [qCoeff, show k ≠ 0 by omega]
  | n + 2, k, hk => by rw [qCoeff]; simp [hk]

lemma qCoeff_even_even (d : ℕ) (j : ℤ) (hd : 1 ≤ d) :
    qCoeff (2 * d) (2 * j) = qCoeff d j := by
  by_cases hj : j.natAbs ≥ d
  · rw [qCoeff_eq_zero_of_le (2 * d) (2 * j) (by omega),
        qCoeff_eq_zero_of_le d j hj]
  · rw [show 2 * d = (2 * d - 2) + 2 by omega, qCoeff]
    have hne : ¬((2 * j).natAbs ≥ (2 * d - 2) + 2) := by omega
    have hev : ((2 * d - 2) + 2) % 2 = 0 := by omega
    have hk : (2 * j) % 2 = 0 := by omega
    simp [hne, hev, hk, show ((2 * d - 2) + 2) / 2 = d by omega, show (2 * j) / 2 = j by omega]

lemma qCoeff_even_odd (d : ℕ) (j : ℤ) (hd : 1 ≤ d) :
    qCoeff (2 * d) (2 * j + 1) = qCoeff d j + qCoeff d (j + 1) := by
  by_cases hj : (2 * j + 1).natAbs ≥ 2 * d
  · rw [qCoeff_eq_zero_of_le (2 * d) (2 * j + 1) hj,
        qCoeff_eq_zero_of_le d j (by omega),
        qCoeff_eq_zero_of_le d (j + 1) (by omega), add_zero]
  · rw [show 2 * d = (2 * d - 2) + 2 by omega, qCoeff]
    simp [show ¬((2 * j + 1).natAbs ≥ (2 * d - 2) + 2) by omega,
          show ((2 * d - 2) + 2) % 2 = 0 by omega,
          show ((2 * d - 2) + 2) / 2 = d by omega,
          show ((2 * j + 1) + 1) / 2 = j + 1 by omega]

lemma qCoeff_odd_even (d : ℕ) (j : ℤ) (hd : 1 ≤ d) :
    qCoeff (2 * d + 1) (2 * j) = qCoeff (d + 1) j + qCoeff d j := by
  by_cases hj : (2 * j).natAbs ≥ 2 * d + 1
  · rw [qCoeff_eq_zero_of_le (2 * d + 1) (2 * j) hj,
        qCoeff_eq_zero_of_le (d + 1) j (by omega),
        qCoeff_eq_zero_of_le d j (by omega), add_zero]
  · rw [show 2 * d + 1 = (2 * d - 1) + 2 by omega, qCoeff]
    simp [show ¬((2 * j).natAbs ≥ (2 * d - 1) + 2) by omega,
          show ¬((2 * d - 1) % 2 = 0) by omega,
          show (2 * j) % 2 = 0 by omega,
          show ((2 * d - 1) + 2) / 2 = d by omega,
          show (2 * j) / 2 = j by omega]

lemma qCoeff_odd_odd (d : ℕ) (j : ℤ) :
    qCoeff (2 * d + 1) (2 * j + 1) = 0 := by
  cases d with
  | zero => simp [qCoeff, show (2 * j + 1) ≠ 0 by omega]
  | succ d' =>
    rw [show 2 * (d' + 1) + 1 = (2 * d' + 1) + 2 by omega, qCoeff]
    by_cases hj : (2 * j + 1).natAbs ≥ (2 * d' + 1) + 2
    · simp [hj]
    · simp [hj]

/-- `isSignedBase4 m`: `m > 0` has balanced base-4 digits in `{-1, 0, 1}`. -/
def isSignedBase4 (m : ℕ) : Prop :=
  if m = 0 then False
  else if m = 1 then True
  else (m % 4 = 0 ∧ isSignedBase4 (m / 4)) ∨
       (m % 4 = 1 ∧ isSignedBase4 (m / 4)) ∨
       (m % 4 = 3 ∧ isSignedBase4 ((m + 1) / 4))
termination_by m
decreasing_by all_goals omega

lemma isSignedBase4_unfold (m : ℕ) (hm : m ≠ 0) :
    isSignedBase4 m ↔
      m = 1 ∨
      (m % 4 = 0 ∧ isSignedBase4 (m / 4)) ∨
      (m % 4 = 1 ∧ isSignedBase4 (m / 4)) ∨
      (m % 4 = 3 ∧ isSignedBase4 ((m + 1) / 4)) := by
  rw [isSignedBase4]
  by_cases h1 : m = 1 <;> simp [hm, h1]

lemma isSignedBase4_zero : ¬ isSignedBase4 0 := by
  rw [isSignedBase4]; simp

lemma isSignedBase4_one : isSignedBase4 1 := by
  rw [isSignedBase4]; simp


end StrongETHCircuits
