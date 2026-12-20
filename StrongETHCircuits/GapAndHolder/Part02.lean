import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import StrongETHCircuits.GapAndHolder.Part01

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
local instance : IsDomain (ZMod 2) := NoZeroDivisors.to_isDomain _
lemma poly_gap_contradiction :
    ∀ (d m : ℕ) (f g : Polynomial (ZMod 2)),
      f.natDegree + g.natDegree ≤ d →
      (f ≠ 0 ∨ g ≠ 0) →
      (∀ i ∈ f.support, i ≤ m) →
      (∀ i ∈ g.support, i ≤ m) →
      (Polynomial.X ^ 2 + Polynomial.X + 1) * revPoly m f * f +
      (Polynomial.X ^ 2 + Polynomial.X + 1) * revPoly m f * g +
      Polynomial.X * revPoly m g * g ≠ 0 := by
  have hX1_ne : (Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h
    have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h
    rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_one,
        ite_eq_right (by decide : (1 : ℕ) ≠ 0), add_zero, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  have hX1_deg : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hX_sub_eq : Polynomial.X - Polynomial.C (1 : ZMod 2) = Polynomial.X + 1 := by
    have hneg : (-1 : ZMod 2) = 1 := by decide
    rw [map_one, sub_eq_add_neg, show -(1 : Polynomial (ZMod 2)) = Polynomial.C (-1) by
      rw [map_neg, map_one], hneg, map_one]
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m f g hdeg hne hfm hgm heq
    by_cases hf1 : f.eval 1 = 0 ∧ g.eval 1 = 0
    · have hX1_f : (Polynomial.X + 1) ∣ f := by
        rw [← hX_sub_eq]; exact Polynomial.dvd_iff_isRoot.mpr hf1.1
      have hX1_g : (Polynomial.X + 1) ∣ g := by
        rw [← hX_sub_eq]; exact Polynomial.dvd_iff_isRoot.mpr hf1.2
      obtain ⟨f', rfl⟩ := hX1_f
      obtain ⟨g', rfl⟩ := hX1_g
      have hne' : f' ≠ 0 ∨ g' ≠ 0 := by
        rcases hne with hf | hg
        · left; intro h; exact hf (by simp [h])
        · right; intro h; exact hg (by simp [h])
      have hm_pos : 1 ≤ m := by
        rcases hne' with hf' | hg'
        · have hmul : (Polynomial.X + 1) * f' ≠ 0 := mul_ne_zero hX1_ne hf'
          have hdeg_eq : ((Polynomial.X + 1) * f').natDegree = f'.natDegree + 1 := by
            rw [Polynomial.natDegree_mul hX1_ne hf', hX1_deg]; omega
          have hle := hfm ((Polynomial.X + 1) * f').natDegree
            (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hmul))
          omega
        · have hmul : (Polynomial.X + 1) * g' ≠ 0 := mul_ne_zero hX1_ne hg'
          have hdeg_eq : ((Polynomial.X + 1) * g').natDegree = g'.natDegree + 1 := by
            rw [Polynomial.natDegree_mul hX1_ne hg', hX1_deg]; omega
          have hle := hgm ((Polynomial.X + 1) * g').natDegree
            (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hmul))
          omega
      have hf'm : ∀ i ∈ f'.support, i ≤ m - 1 := by
        intro i hi
        have hf' : f' ≠ 0 := by intro h; simp [h] at hi
        have hdeg_f' : f'.natDegree + 1 = ((Polynomial.X + 1) * f').natDegree := by
          rw [Polynomial.natDegree_mul hX1_ne hf', hX1_deg]; omega
        have hle1 : i ≤ f'.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
        have hle2 := hfm ((Polynomial.X + 1) * f').natDegree
          (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hX1_ne hf')))
        omega
      have hg'm : ∀ i ∈ g'.support, i ≤ m - 1 := by
        intro i hi
        have hg' : g' ≠ 0 := by intro h; simp [h] at hi
        have hdeg_g' : g'.natDegree + 1 = ((Polynomial.X + 1) * g').natDegree := by
          rw [Polynomial.natDegree_mul hX1_ne hg', hX1_deg]; omega
        have hle1 : i ≤ g'.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
        have hle2 := hgm ((Polynomial.X + 1) * g').natDegree
          (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hX1_ne hg')))
        omega
      have hm_eq : m - 1 + 1 = m := by omega
      rw [← hm_eq, revPoly_mul_X_add_one (m - 1) f' hf'm,
          revPoly_mul_X_add_one (m - 1) g' hg'm] at heq
      have hfac : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ 2) *
          ((Polynomial.X ^ 2 + Polynomial.X + 1) * revPoly (m - 1) f' * f' +
           (Polynomial.X ^ 2 + Polynomial.X + 1) * revPoly (m - 1) f' * g' +
           Polynomial.X * revPoly (m - 1) g' * g') = 0 := by
        calc _ = (Polynomial.X ^ 2 + Polynomial.X + 1) * ((Polynomial.X + 1) * revPoly (m - 1) f') * ((Polynomial.X + 1) * f') +
                 (Polynomial.X ^ 2 + Polynomial.X + 1) * ((Polynomial.X + 1) * revPoly (m - 1) f') * ((Polynomial.X + 1) * g') +
                 Polynomial.X * ((Polynomial.X + 1) * revPoly (m - 1) g') * ((Polynomial.X + 1) * g') := by ring
          _ = 0 := heq
      have heq' := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hX1_ne)
      have hlt : f'.natDegree + g'.natDegree < d := by
        have h1 : f'.natDegree ≤ ((Polynomial.X + 1) * f').natDegree := by
          by_cases hf' : f' = 0
          · simp [hf']
          · rw [Polynomial.natDegree_mul hX1_ne hf', hX1_deg]; omega
        have h2 : g'.natDegree ≤ ((Polynomial.X + 1) * g').natDegree := by
          by_cases hg' : g' = 0
          · simp [hg']
          · rw [Polynomial.natDegree_mul hX1_ne hg', hX1_deg]; omega
        rcases hne' with hf' | hg'
        · have h1s : f'.natDegree < ((Polynomial.X + 1) * f').natDegree := by
            rw [Polynomial.natDegree_mul hX1_ne hf', hX1_deg]; omega
          omega
        · have h2s : g'.natDegree < ((Polynomial.X + 1) * g').natDegree := by
            rw [Polynomial.natDegree_mul hX1_ne hg', hX1_deg]; omega
          omega
      exact ih (f'.natDegree + g'.natDegree) hlt (m - 1) f' g' le_rfl hne' hf'm hg'm heq'
    · have heval := congrArg (Polynomial.eval (1 : ZMod 2)) heq
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
        eval_one_revPoly] at heval
      generalize f.eval 1 = a, g.eval 1 = b at heval hf1
      have : ∀ x y : ZMod 2, (1 + 1 + 1) * x * x + (1 + 1 + 1) * x * y + 1 * y * y = 0 →
          x = 0 ∧ y = 0 := by decide
      exact hf1 (this a b heval)

lemma exists_anticomm_pi_4 (p : PauliStringInf) (hp : p ≠ 0) :
    (∃ m : ℤ, sympForm (toSymp p) (toSymp p) m = 1) ∨
    (∃ m : ℤ, sympForm (toSymp p) (cliffStep (toSymp p)) m = 1) := by
  by_contra h
  push Not at h
  have hz2_eq_0 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  have h1 : ∀ m : ℤ, sympForm (toSymp p) (toSymp p) m = 0 := fun m => hz2_eq_0 _ (h.1 m)
  have h2 : ∀ m : ℤ, sympForm (toSymp p) (cliffStep (toSymp p)) m = 0 := fun m => hz2_eq_0 _ (h.2 m)
  let u := toSymp p
  let S := u.1.support ∪ u.2.support
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hu0 : u = (0, 0) := by
      apply Prod.ext <;> ext j
      · by_contra hne
        have : j ∈ S := Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hne)
        simp [hemp] at this
      · by_contra hne
        have : j ∈ S := Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hne)
        simp [hemp] at this
    exact hp ((toSymp_eq_zero_iff p).mp hu0)
  let lo : ℤ := S.min' hSne
  let hi : ℤ := S.max' hSne
  let m : ℕ := (hi - lo).toNat
  let toPoly (v : ℤ →₀ ZMod 2) : Polynomial (ZMod 2) :=
    S.sum fun j => Polynomial.C (v j) * Polynomial.X ^ (j - lo).toNat
  let f := toPoly u.1
  let g := toPoly u.2
  have hlohi : lo ≤ hi := Finset.min'_le S hi (Finset.max'_mem S hSne)
  have hcoeff_poly : ∀ (v : ℤ →₀ ZMod 2), v.support ⊆ S → ∀ k : ℕ,
      (toPoly v).coeff k = if k ≤ m then v (lo + k) else 0 := by
    intro v hv k
    unfold toPoly
    rw [Polynomial.finsetSum_coeff]
    by_cases hkm : k ≤ m
    · rw [ite_eq_left hkm]
      by_cases hmem : lo + (k : ℤ) ∈ S
      · rw [Finset.sum_eq_single (lo + (k : ℤ))]
        · have hsub : (lo + (k : ℤ) - lo).toNat = k := by omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hsub, ite_eq_left rfl, mul_one]
        · intro j hj hne
          have hlo : lo ≤ j := Finset.min'_le S j hj
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
        · intro hc; exact absurd hmem hc
      · have hzero : v (lo + (k : ℤ)) = 0 := by
          by_contra hne; exact hmem (hv (Finsupp.mem_support_iff.mpr hne))
        rw [hzero]
        apply Finset.sum_eq_zero; intro j hj
        have hlo : lo ≤ j := Finset.min'_le S j hj
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right]
        · simp
        · intro heq; apply hmem
          convert hj using 1; omega
    · rw [ite_eq_right hkm]
      apply Finset.sum_eq_zero; intro j hj
      have hlo : lo ≤ j := Finset.min'_le S j hj
      have hhi : j ≤ hi := Finset.le_max' S j hj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
  have hfm : ∀ i ∈ f.support, i ≤ m := by
    intro i hi'; by_contra hgt; push Not at hgt
    have := hcoeff_poly u.1 Finset.subset_union_left i
    rw [ite_eq_right (by omega)] at this
    exact Polynomial.mem_support_iff.mp hi' this
  have hgm : ∀ i ∈ g.support, i ≤ m := by
    intro i hi'; by_contra hgt; push Not at hgt
    have := hcoeff_poly u.2 Finset.subset_union_right i
    rw [ite_eq_right (by omega)] at this
    exact Polynomial.mem_support_iff.mp hi' this
  have hne : f ≠ 0 ∨ g ≠ 0 := by
    obtain ⟨j, hj⟩ := hSne
    have hlo : lo ≤ j := Finset.min'_le S j hj
    have hhi : j ≤ hi := Finset.le_max' S j hj
    rcases Finset.mem_union.mp hj with hju | hjv
    · left; intro hf0
      have hc := hcoeff_poly u.1 Finset.subset_union_left (j - lo).toNat
      change f.coeff _ = _ at hc
      rw [hf0, Polynomial.coeff_zero, ite_eq_left (by omega)] at hc
      have hadd : lo + ((j - lo).toNat : ℤ) = j := by omega
      rw [hadd] at hc
      exact Finsupp.mem_support_iff.mp hju hc.symm
    · right; intro hg0
      have hc := hcoeff_poly u.2 Finset.subset_union_right (j - lo).toNat
      change g.coeff _ = _ at hc
      rw [hg0, Polynomial.coeff_zero, ite_eq_left (by omega)] at hc
      have hadd : lo + ((j - lo).toNat : ℤ) = j := by omega
      rw [hadd] at hc
      exact Finsupp.mem_support_iff.mp hjv hc.symm
  have hrev_toPoly : ∀ (v : ℤ →₀ ZMod 2), v.support ⊆ S → ∀ k : ℕ,
      (revPoly m (toPoly v)).coeff k = if k ≤ m then v (hi - k) else 0 := by
    intro v hv k
    have hvd : ∀ i ∈ (toPoly v).support, i ≤ m := by
      intro i hi'; by_contra hgt; push Not at hgt
      have := hcoeff_poly v hv i
      rw [ite_eq_right (by omega)] at this
      exact Polynomial.mem_support_iff.mp hi' this
    rw [revPoly_coeff m (toPoly v) hvd k]
    by_cases hkm : k ≤ m
    · rw [ite_eq_left hkm, hcoeff_poly v hv (m - k), ite_eq_left (by omega)]
      have hlohi : lo ≤ hi := Finset.min'_le S hi (Finset.max'_mem S hSne)
      have hidx : lo + ((m - k : ℕ) : ℤ) = hi - (k : ℤ) := by dsimp [m]; omega
      rw [hidx, ite_eq_left hkm]
    · rw [ite_eq_right hkm, ite_eq_right hkm]
  have hconv : ∀ (v₁ v₂ : ℤ →₀ ZMod 2), v₁.support ⊆ S → v₂.support ⊆ S → ∀ n : ℕ,
      (revPoly m (toPoly v₁) * toPoly v₂).coeff n =
      f2Pair v₁ v₂ (lo - hi + (n : ℤ)) := by
    intro v₁ v₂ hv₁ hv₂ n
    rw [Polynomial.coeff_mul, f2Pair_eq_sum_subset v₁ v₂ _ hv₁]
    have hlhs : ∑ x ∈ Finset.antidiagonal n,
        (revPoly m (toPoly v₁)).coeff x.1 * (toPoly v₂).coeff x.2 =
        ∑ k ∈ Finset.range (n + 1),
          (if k ≤ m ∧ n - k ≤ m then v₁ (hi - (k : ℤ)) * v₂ (lo + ((n - k : ℕ) : ℤ)) else 0) := by
      have hbi : ∑ x ∈ Finset.antidiagonal n,
          (revPoly m (toPoly v₁)).coeff x.1 * (toPoly v₂).coeff x.2 =
          ∑ k ∈ Finset.range (n + 1),
            (revPoly m (toPoly v₁)).coeff k * (toPoly v₂).coeff (n - k) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (revPoly m (toPoly v₁)).coeff i * (toPoly v₂).coeff j)]
      rw [hbi]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hrev_toPoly v₁ hv₁ k, hcoeff_poly v₂ hv₂ (n - k)]
      by_cases h1 : k ≤ m <;> by_cases h2 : n - k ≤ m <;> simp [h1, h2]
    rw [hlhs]
    have hmatch : ∀ k ∈ Finset.range (n + 1),
        (if k ≤ m ∧ n - k ≤ m then v₁ (hi - (k : ℤ)) * v₂ (lo + ((n - k : ℕ) : ℤ)) else 0) =
        (if k ≤ m then v₁ (hi - (k : ℤ)) * v₂ (hi - (k : ℤ) + (lo - hi + (n : ℤ))) else 0) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases h1 : k ≤ m
      · rw [ite_eq_left h1]
        by_cases h2 : n - k ≤ m
        · rw [ite_eq_left ⟨h1, h2⟩]; congr 2; omega
        · rw [ite_eq_right (by tauto)]
          have hv2 : v₂ (hi - (k : ℤ) + (lo - hi + (n : ℤ))) = 0 := by
            by_contra hne
            have hmem := hv₂ (Finsupp.mem_support_iff.mpr hne)
            have hhi := Finset.le_max' S _ hmem
            omega
          rw [hv2, mul_zero]
      · rw [ite_eq_right h1, ite_eq_right (by tauto)]
    rw [Finset.sum_congr rfl hmatch, ← Finset.sum_filter]
    have hrhs_eq : ∑ j ∈ S, v₁ j * v₂ (j + (lo - hi + (n : ℤ))) =
        ∑ k ∈ (Finset.range (m + 1)),
          v₁ (hi - (k : ℤ)) * v₂ (hi - (k : ℤ) + (lo - hi + (n : ℤ))) := by
      rw [show ∑ k ∈ Finset.range (m + 1),
              v₁ (hi - (k : ℤ)) * v₂ (hi - (k : ℤ) + (lo - hi + (n : ℤ))) =
              ∑ j ∈ (Finset.range (m + 1)).image (fun k : ℕ => hi - (k : ℤ)),
                v₁ j * v₂ (j + (lo - hi + (n : ℤ))) by
            rw [Finset.sum_image (fun x _ y _ h => by omega)]]
      apply Finset.sum_subset
      · intro j hj
        have hlo := Finset.min'_le S j hj
        have hhi := Finset.le_max' S j hj
        exact Finset.mem_image.mpr ⟨(hi - j).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _ hj
        have : v₁ j = 0 := by by_contra hne; exact hj (hv₁ (Finsupp.mem_support_iff.mpr hne))
        simp [this]
    rw [hrhs_eq]
    have hfilt : (Finset.range (n + 1)).filter (· ≤ m) =
        (Finset.range (m + 1)).filter (· ≤ n) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hkn
    simp only [Finset.mem_filter, not_and, not_le] at hkn
    have hkgt : n < k := hkn hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hv2 : v₂ (hi - (k : ℤ) + (lo - hi + (n : ℤ))) = 0 := by
      by_contra hne
      have hmem := hv₂ (Finsupp.mem_support_iff.mpr hne)
      have hlo' := Finset.min'_le S _ hmem
      omega
    rw [hv2, mul_zero]
  have hpoly_eq :
      (Polynomial.X ^ 2 + Polynomial.X + 1) * revPoly m f * f +
      (Polynomial.X ^ 2 + Polynomial.X + 1) * revPoly m f * g +
      Polynomial.X * revPoly m g * g = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    let a : ℤ := lo - hi + (k : ℤ) - 1
    have hsimp : sympForm u (cliffStep u) a + sympForm u u a = 0 := by
      rw [h2 a, h1 a, add_zero]
    have hpair_eq : sympForm u (cliffStep u) a + sympForm u u a =
        f2Pair u.1 (mulT u.1) a + f2Pair u.1 (mulT u.2) a + f2Pair u.2 u.2 a := by
      unfold sympForm cliffStep; dsimp only
      simp only [f2Pair_add_right]
      generalize f2Pair u.1 (mulT u.1) a = A, f2Pair u.1 (mulT u.2) a = B,
                 f2Pair u.1 u.2 a = C, f2Pair u.2 u.1 a = D, f2Pair u.2 u.2 a = E
      ring_nf
      have h2z : (2 : ZMod 2) = 0 := rfl
      simp only [h2z, mul_zero, add_zero]
    rw [hpair_eq] at hsimp
    have hmul_T_coeff : ∀ (v₁ v₂ : ℤ →₀ ZMod 2), v₁.support ⊆ S → v₂.support ⊆ S →
        ((Polynomial.X ^ 2 + Polynomial.X + 1) * (revPoly m (toPoly v₁) * toPoly v₂)).coeff k =
        f2Pair v₁ (mulT v₂) a := by
      intro v₁ v₂ hv₁ hv₂
      have hterm : ∀ (d : ℕ),
          (Polynomial.X ^ d * (revPoly m (toPoly v₁) * toPoly v₂)).coeff k =
          f2Pair v₁ v₂ (lo - hi + (k : ℤ) - (d : ℤ)) := by
        intro d
        rw [Polynomial.coeff_X_pow_mul']
        by_cases hdk : d ≤ k
        · rw [ite_eq_left hdk, hconv v₁ v₂ hv₁ hv₂ (k - d)]
          congr 1; omega
        · rw [ite_eq_right hdk]
          symm
          rw [f2Pair_eq_sum_subset v₁ v₂ _ hv₁]
          apply Finset.sum_eq_zero; intro j hj
          have hhi := Finset.le_max' S j hj
          have : v₂ (j + (lo - hi + (k : ℤ) - (d : ℤ))) = 0 := by
            by_contra hne
            have hmem := hv₂ (Finsupp.mem_support_iff.mpr hne)
            have hlo' := Finset.min'_le S _ hmem
            omega
          rw [this, mul_zero]
      have hx1 : (Polynomial.X * (revPoly m (toPoly v₁) * toPoly v₂)).coeff k =
          (Polynomial.X ^ 1 * (revPoly m (toPoly v₁) * toPoly v₂)).coeff k := by
        rw [pow_one]
      rw [add_mul, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_add,
          hterm 2, hx1, hterm 1, hconv v₁ v₂ hv₁ hv₂ k]
      unfold mulT
      simp only [f2Pair_add_right]
      have hs : ∀ (d : ℤ), f2Pair v₁ (shiftF2 d v₂) a = f2Pair v₁ v₂ (a - d) := by
        intro d
        rw [f2Pair_eq_sum_subset v₁ _ a hv₁, f2Pair_eq_sum_subset v₁ v₂ (a - d) hv₁]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [shiftF2_apply]; congr 2; ring
      rw [hs (-1), hs 1]
      have ha1 : lo - hi + (k : ℤ) - (2 : ℕ) = a - 1 := by dsimp [a]; ring
      have ha2 : lo - hi + (k : ℤ) - (1 : ℕ) = a := by dsimp [a]
      have ha3 : lo - hi + (k : ℤ) = a - (-1) := by dsimp [a]; ring
      rw [ha1, ha2, ha3]; abel
    have hmul_X_coeff : (Polynomial.X * (revPoly m g * g)).coeff k = f2Pair u.2 u.2 a := by
      rw [show Polynomial.X * (revPoly m g * g) = Polynomial.X ^ 1 * (revPoly m g * g) by simp,
          Polynomial.coeff_X_pow_mul']
      by_cases h1k : 1 ≤ k
      · rw [ite_eq_left h1k, hconv u.2 u.2 Finset.subset_union_right Finset.subset_union_right (k - 1)]
        congr 1; omega
      · rw [ite_eq_right h1k]
        symm
        rw [f2Pair_eq_sum_subset u.2 u.2 a Finset.subset_union_right]
        apply Finset.sum_eq_zero; intro j hj
        have hhi := Finset.le_max' S j hj
        have : u.2 (j + a) = 0 := by
          by_contra hne
          have hmem := Finset.mem_union_right u.1.support (Finsupp.mem_support_iff.mpr hne)
          have hlo' := Finset.min'_le S _ hmem
          omega
        rw [this, mul_zero]
    have hassoc :
        (Polynomial.X ^ 2 + Polynomial.X + 1) * revPoly m f * f +
        (Polynomial.X ^ 2 + Polynomial.X + 1) * revPoly m f * g +
        Polynomial.X * revPoly m g * g =
        (Polynomial.X ^ 2 + Polynomial.X + 1) * (revPoly m f * f) +
        (Polynomial.X ^ 2 + Polynomial.X + 1) * (revPoly m f * g) +
        Polynomial.X * (revPoly m g * g) := by ring
    rw [hassoc, Polynomial.coeff_add, Polynomial.coeff_add,
        hmul_T_coeff u.1 u.1 Finset.subset_union_left Finset.subset_union_left,
        hmul_T_coeff u.1 u.2 Finset.subset_union_left Finset.subset_union_right,
        hmul_X_coeff, hsimp]
  exact poly_gap_contradiction (f.natDegree + g.natDegree) m f g le_rfl hne hfm hgm hpoly_eq

theorem thm_gap_pi_4 :
    ∀ (ω : InfChainState), isTauShiftInvariant (Real.pi / 4) ω →
      ∀ p : PauliStringInf, p ≠ 0 →
        ‖ω.toFun (Finsupp.single p 1)‖ ≤ 1 / Real.sqrt 2 := by
  intro ω ⟨htau, hsh⟩ p hp
  have hsqrt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, one_div]
  rw [← hsqrt]
  rcases exists_anticomm_pi_4 p hp with ⟨m, hm⟩ | ⟨m, hm⟩
  · let Q : Fin 2 → LocalOpInf := fun i =>
      if i = 0 then Finsupp.single p 1 else Finsupp.single (shiftPauli (-m) p) 1
    apply lem_clique_inf (m := 2) (by omega) ω Q
    · intro i; fin_cases i <;> simp [Q, pauli_single_hermitian]
    · intro i; fin_cases i <;> simp [Q, pauli_single_sq]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact pauli_single_anticomm_of_sympForm p p m hm
      · rw [add_comm]; exact pauli_single_anticomm_of_sympForm p p m hm
      · exact absurd rfl hij
    · intro i; fin_cases i
      · rfl
      · change ω.toFun (Finsupp.single (shiftPauli (-m) p) 1) = ω.toFun (Finsupp.single p 1)
        rw [← shiftOpInf_single (-m) p 1]
        exact shiftOpInf_inv ω hsh (-m) (Finsupp.single p 1)
  · obtain ⟨p_tau, ph, hph_norm, htau_eq, htau_symp⟩ := tauUhInf_pi_4_single p
    have hph_real : conj ph = ph := by
      have hH := tauUhInf_pi_4_single_hermitian p
      rw [htau_eq, localStar_single] at hH
      have := congrArg (fun A : LocalOpInf => A p_tau) hH
      simpa using this
    have hph_sq : ph * ph = 1 := by
      have h1 : conj ph * ph = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hph_norm]; simp
      rwa [hph_real] at h1
    let Q : Fin 2 → LocalOpInf := fun i =>
      if i = 0 then Finsupp.single p 1
      else ph • Finsupp.single (shiftPauli (-m) p_tau) 1
    apply lem_clique_inf (m := 2) (by omega) ω Q
    · intro i; fin_cases i
      · exact pauli_single_hermitian p
      · change localStar (ph • Finsupp.single (shiftPauli (-m) p_tau) 1) =
            ph • Finsupp.single (shiftPauli (-m) p_tau) 1
        rw [localStar_smul, pauli_single_hermitian, hph_real]
    · intro i; fin_cases i
      · exact pauli_single_sq p
      · change localMul (ph • Finsupp.single (shiftPauli (-m) p_tau) 1)
            (ph • Finsupp.single (shiftPauli (-m) p_tau) 1) = Finsupp.single 0 1
        rw [localMul_smul_left, localMul_smul_right, smul_smul, pauli_single_sq, hph_sq, one_smul]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change localMul (Finsupp.single p 1) (ph • Finsupp.single (shiftPauli (-m) p_tau) 1) +
            localMul (ph • Finsupp.single (shiftPauli (-m) p_tau) 1) (Finsupp.single p 1) = 0
        rw [localMul_smul_right, localMul_smul_left, ← smul_add,
            pauli_single_anticomm_of_sympForm p p_tau m (by rwa [htau_symp]), smul_zero]
      · change localMul (ph • Finsupp.single (shiftPauli (-m) p_tau) 1) (Finsupp.single p 1) +
            localMul (Finsupp.single p 1) (ph • Finsupp.single (shiftPauli (-m) p_tau) 1) = 0
        rw [localMul_smul_left, localMul_smul_right, ← smul_add, add_comm,
            pauli_single_anticomm_of_sympForm p p_tau m (by rwa [htau_symp]), smul_zero]
      · exact absurd rfl hij
    · intro i; fin_cases i
      · rfl
      · have heq : ph • Finsupp.single (shiftPauli (-m) p_tau) 1 =
            shiftOpInf (-m) (tauUhInf (Real.pi / 4) (Finsupp.single p 1)) := by
          rw [htau_eq, shiftOpInf_single, Finsupp.smul_single, smul_eq_mul, mul_one]
        change ω.toFun (ph • Finsupp.single (shiftPauli (-m) p_tau) 1) = ω.toFun (Finsupp.single p 1)
        rw [heq, shiftOpInf_inv ω hsh (-m), htau]

/-! ## 4. Operator-Norm Bound (`CStarNormLe`) and Telescoping -/

/-- Upper bound `C` on the universal C*-seminorm of `A : LocalOpInf`,
characterized via GNS states without constructing an ambient C*-algebra. -/
def CStarNormLe (A : LocalOpInf) (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ (ω : InfChainState) (B : LocalOpInf),
    (ω.toFun (localMul (localStar (localMul A B)) (localMul A B))).re ≤
      C ^ 2 * (ω.toFun (localMul (localStar B) B)).re

lemma localMul_single_zero (c : ℂ) (A : LocalOpInf) :
    localMul (Finsupp.single 0 c) A = c • A := by
  have h1 : Finsupp.single (0 : PauliStringInf) c = c • Finsupp.single 0 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, localMul_smul_left, localMul_one_left]

lemma CStarNormLe.state_norm_le {A : LocalOpInf} {C : ℝ} (h : CStarNormLe A C)
    (ω : InfChainState) : ‖ω.toFun A‖ ≤ C := by
  have h1 := h.2 ω (Finsupp.single 0 1)
  have hstar1 : localStar (Finsupp.single 0 1) = Finsupp.single 0 1 := by
    rw [localStar_single]; simp
  rw [localMul_one_right, hstar1, localMul_one_left, ω.map_one, Complex.one_re, mul_one] at h1
  calc ‖ω.toFun A‖
      ≤ Real.sqrt (ω.toFun (localMul (localStar A) A)).re := state_norm_le_sqrt_sq ω A
    _ ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt h1
    _ = C := Real.sqrt_sq h.1

lemma CStarNormLe_zero : CStarNormLe 0 0 := by
  refine ⟨le_rfl, fun ω B => ?_⟩
  simp [localMul_zero_left, localStar_zero]

lemma CStarNormLe_mono {A : LocalOpInf} {C C' : ℝ} (h : CStarNormLe A C) (hle : C ≤ C') :
    CStarNormLe A C' := by
  refine ⟨h.1.trans hle, fun ω B => ?_⟩
  calc (ω.toFun (localMul (localStar (localMul A B)) (localMul A B))).re
      ≤ C ^ 2 * (ω.toFun (localMul (localStar B) B)).re := h.2 ω B
    _ ≤ C' ^ 2 * (ω.toFun (localMul (localStar B) B)).re :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hle 2) (ω.pos B).1

lemma CStarNormLe_of_star_mul_eq {A : LocalOpInf} {r C : ℝ} (hC : 0 ≤ C) (hr : r ≤ C ^ 2)
    (hA : localMul (localStar A) A = Finsupp.single 0 (r : ℂ)) :
    CStarNormLe A C := by
  refine ⟨hC, fun ω B => ?_⟩
  have hcalc : localMul (localStar (localMul A B)) (localMul A B) =
      (r : ℂ) • localMul (localStar B) B := by
    calc localMul (localStar (localMul A B)) (localMul A B)
        = localMul (localStar B) (localMul (localMul (localStar A) A) B) := by
          rw [localStar_localMul]; simp only [localMul_assoc]
      _ = localMul (localStar B) (localMul (Finsupp.single 0 (r : ℂ)) B) := by rw [hA]
      _ = (r : ℂ) • localMul (localStar B) B := by
          rw [localMul_single_zero, localMul_smul_right]
  rw [hcalc, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_right hr (ω.pos B).1

lemma CStarNormLe_single (p : PauliStringInf) (c : ℂ) :
    CStarNormLe (Finsupp.single p c) ‖c‖ := by
  refine CStarNormLe_of_star_mul_eq (norm_nonneg c) le_rfl ?_
  rw [localStar_single, localMul_single, pauliStringMul_self]
  congr 1
  change (starRingEnd ℂ) c * c * 1 = ((‖c‖ ^ 2 : ℝ) : ℂ)
  rw [mul_one, mul_comm (conj c) c, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Two-variable Cauchy-Schwarz inequality for `InfChainState` GNS inner product:
`Re ω(X^* Y) ≤ √(ω(X^* X).re) * √(ω(Y^* Y).re)`. -/
lemma state_re_inner_le (ω : InfChainState) (X Y : LocalOpInf) :
    (ω.toFun (localMul (localStar X) Y)).re ≤
      Real.sqrt (ω.toFun (localMul (localStar X) X)).re *
      Real.sqrt (ω.toFun (localMul (localStar Y) Y)).re := by
  have hX0 := (ω.pos X).1
  have hY0 := (ω.pos Y).1
  have hconj : ω.toFun (localMul (localStar Y) X) = conj (ω.toFun (localMul (localStar X) Y)) := by
    rw [← state_map_star ω (localMul (localStar X) Y), localStar_localMul, localStar_invol]
  have hquad : ∀ t : ℝ, 0 ≤ (ω.toFun (localMul (localStar X) X)).re +
      2 * t * (ω.toFun (localMul (localStar X) Y)).re +
      t ^ 2 * (ω.toFun (localMul (localStar Y) Y)).re := by
    intro t
    have hpos := (ω.pos (X + (t : ℂ) • Y)).1
    have hexp : localMul (localStar (X + (t : ℂ) • Y)) (X + (t : ℂ) • Y) =
        localMul (localStar X) X + (t : ℂ) • localMul (localStar X) Y +
        (t : ℂ) • localMul (localStar Y) X + ((t ^ 2 : ℝ) : ℂ) • localMul (localStar Y) Y := by
      rw [localStar_add, localStar_smul, Complex.conj_ofReal,
          localMul_add_left, localMul_add_right, localMul_add_right,
          localMul_smul_left, localMul_smul_right, localMul_smul_left, localMul_smul_right,
          smul_smul]
      have hts : (t : ℂ) * (t : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hts]; abel
    rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hconj] at hpos
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.conj_re] at hpos
    linarith
  set a := (ω.toFun (localMul (localStar X) X)).re
  set b := (ω.toFun (localMul (localStar X) Y)).re
  set c := (ω.toFun (localMul (localStar Y) Y)).re
  by_cases hc : c = 0
  · have hb0 : b = 0 := by
      by_contra hne
      have hq := hquad (-(a + 1) / (2 * b))
      rw [hc] at hq
      have hmul : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp
      linarith
    simp [hc, hb0]
  · have hcp : 0 < c := lt_of_le_of_ne hY0 (Ne.symm hc)
    have hq := hquad (-b / c)
    have hdisc : b ^ 2 ≤ a * c := by
      have : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by field_simp; ring
      rw [this] at hq
      have : b ^ 2 / c ≤ a := by linarith
      rwa [div_le_iff₀ hcp] at this
    calc b ≤ |b| := le_abs_self b
      _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
      _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt hdisc
      _ = Real.sqrt a * Real.sqrt c := Real.sqrt_mul hX0 c

lemma CStarNormLe_add {A₁ A₂ : LocalOpInf} {C₁ C₂ : ℝ}
    (h₁ : CStarNormLe A₁ C₁) (h₂ : CStarNormLe A₂ C₂) :
    CStarNormLe (A₁ + A₂) (C₁ + C₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun ω B => ?_⟩
  set X := localMul A₁ B
  set Y := localMul A₂ B
  have hX := h₁.2 ω B
  have hY := h₂.2 ω B
  have hexp : localMul (localStar (localMul (A₁ + A₂) B)) (localMul (A₁ + A₂) B) =
      localMul (localStar X) X + localMul (localStar Y) Y +
      localMul (localStar X) Y + localMul (localStar Y) X := by
    rw [localMul_add_left, localStar_add, localMul_add_left, localMul_add_right, localMul_add_right]
    abel
  rw [hexp, map_add, map_add, map_add, Complex.add_re, Complex.add_re, Complex.add_re]
  have hconj : ω.toFun (localMul (localStar Y) X) = conj (ω.toFun (localMul (localStar X) Y)) := by
    have hst : localStar (localMul (localStar X) Y) = localMul (localStar Y) X := by
      rw [localStar_localMul, localStar_invol]
    rw [← hst, state_map_star]
  have hcross : (ω.toFun (localMul (localStar X) Y)).re +
      (ω.toFun (localMul (localStar Y) X)).re ≤
      2 * Real.sqrt (ω.toFun (localMul (localStar X) X)).re *
          Real.sqrt (ω.toFun (localMul (localStar Y) Y)).re := by
    rw [hconj, Complex.conj_re]
    linarith [state_re_inner_le ω X Y]
  have hB : 0 ≤ (ω.toFun (localMul (localStar B) B)).re := (ω.pos B).1
  have hsqX : Real.sqrt (ω.toFun (localMul (localStar X) X)).re ≤
      C₁ * Real.sqrt (ω.toFun (localMul (localStar B) B)).re := by
    calc _ ≤ Real.sqrt (C₁ ^ 2 * (ω.toFun (localMul (localStar B) B)).re) := Real.sqrt_le_sqrt hX
      _ = Real.sqrt (C₁ ^ 2) * Real.sqrt (ω.toFun (localMul (localStar B) B)).re :=
          Real.sqrt_mul (sq_nonneg C₁) _
      _ = C₁ * Real.sqrt (ω.toFun (localMul (localStar B) B)).re := by rw [Real.sqrt_sq h₁.1]
  have hsqY : Real.sqrt (ω.toFun (localMul (localStar Y) Y)).re ≤
      C₂ * Real.sqrt (ω.toFun (localMul (localStar B) B)).re := by
    calc _ ≤ Real.sqrt (C₂ ^ 2 * (ω.toFun (localMul (localStar B) B)).re) := Real.sqrt_le_sqrt hY
      _ = Real.sqrt (C₂ ^ 2) * Real.sqrt (ω.toFun (localMul (localStar B) B)).re :=
          Real.sqrt_mul (sq_nonneg C₂) _
      _ = C₂ * Real.sqrt (ω.toFun (localMul (localStar B) B)).re := by rw [Real.sqrt_sq h₂.1]
  have hprod : Real.sqrt (ω.toFun (localMul (localStar X) X)).re *
      Real.sqrt (ω.toFun (localMul (localStar Y) Y)).re ≤
      C₁ * C₂ * (ω.toFun (localMul (localStar B) B)).re := by
    calc _ ≤ (C₁ * Real.sqrt (ω.toFun (localMul (localStar B) B)).re) *
             (C₂ * Real.sqrt (ω.toFun (localMul (localStar B) B)).re) :=
          mul_le_mul hsqX hsqY (Real.sqrt_nonneg _) (mul_nonneg h₁.1 (Real.sqrt_nonneg _))
      _ = C₁ * C₂ * (Real.sqrt (ω.toFun (localMul (localStar B) B)).re) ^ 2 := by ring
      _ = C₁ * C₂ * (ω.toFun (localMul (localStar B) B)).re := by rw [Real.sq_sqrt hB]
  nlinarith

lemma CStarNormLe_mul {A₁ A₂ : LocalOpInf} {C₁ C₂ : ℝ}
    (h₁ : CStarNormLe A₁ C₁) (h₂ : CStarNormLe A₂ C₂) :
    CStarNormLe (localMul A₁ A₂) (C₁ * C₂) := by
  refine ⟨mul_nonneg h₁.1 h₂.1, fun ω B => ?_⟩
  rw [localMul_assoc]
  calc (ω.toFun (localMul (localStar (localMul A₁ (localMul A₂ B)))
          (localMul A₁ (localMul A₂ B)))).re
      ≤ C₁ ^ 2 * (ω.toFun (localMul (localStar (localMul A₂ B)) (localMul A₂ B))).re :=
        h₁.2 ω (localMul A₂ B)
    _ ≤ C₁ ^ 2 * (C₂ ^ 2 * (ω.toFun (localMul (localStar B) B)).re) :=
        mul_le_mul_of_nonneg_left (h₂.2 ω B) (sq_nonneg C₁)
    _ = (C₁ * C₂) ^ 2 * (ω.toFun (localMul (localStar B) B)).re := by ring

lemma pauliSite_mul_eq (j : ℤ) (x y : Fin 4) :
    pauliStringMul (pauliSite j x) (pauliSite j y) =
      (pauliMulPhase x y, pauliSite j (pauliMulIdx x y)) := by
  apply Prod.ext
  · have hsub : (pauliSite j x).support ∪ (pauliSite j y).support ⊆ {j} := by
      intro k hk
      simp only [Finset.mem_singleton]
      by_contra hne
      rcases Finset.mem_union.mp hk with h1 | h2
      · exact Finsupp.mem_support_iff.mp h1 (pauliSite_apply_ne (j := j) (a := x) hne)
      · exact Finsupp.mem_support_iff.mp h2 (pauliSite_apply_ne (j := j) (a := y) hne)
    rw [pauliStringMul_fst_eq_prod _ _ hsub, Finset.prod_singleton,
        pauliSite_apply_self, pauliSite_apply_self]
  · ext k
    rw [pauliStringMul_snd_apply]
    by_cases hkj : k = j
    · subst hkj; simp [pauliSite_apply_self]
    · rw [pauliSite_apply_ne (j := j) (a := x) hkj,
          pauliSite_apply_ne (j := j) (a := y) hkj,
          pauliSite_apply_ne (j := j) (a := pauliMulIdx x y) hkj]
      rfl

lemma localMul_pauliSite (j : ℤ) (x y : Fin 4) (c1 c2 : ℂ) :
    localMul (Finsupp.single (pauliSite j x) c1) (Finsupp.single (pauliSite j y) c2) =
      Finsupp.single (pauliSite j (pauliMulIdx x y)) (c1 * c2 * pauliMulPhase x y) := by
  rw [localMul_single, pauliSite_mul_eq]

lemma CStarNormLe_xy_pair (j : ℤ) (c1 c2 C : ℝ) (hC : 0 ≤ C) (hle : c1 ^ 2 + c2 ^ 2 ≤ C ^ 2) :
    CStarNormLe (Finsupp.single (pauliSite j 1) (c1 : ℂ) +
                 Finsupp.single (pauliSite j 2) (c2 : ℂ)) C := by
  refine CStarNormLe_of_star_mul_eq hC hle ?_
  simp only [localStar_add, localStar_single, Complex.conj_ofReal,
    localMul_add_left, localMul_add_right, localMul_pauliSite,
    show pauliMulIdx 1 1 = 0 from rfl, show pauliMulPhase 1 1 = 1 from rfl,
    show pauliMulIdx 2 2 = 0 from rfl, show pauliMulPhase 2 2 = 1 from rfl,
    show pauliMulIdx 1 2 = 3 from rfl, show pauliMulPhase 1 2 = Complex.I from rfl,
    show pauliMulIdx 2 1 = 3 from rfl, show pauliMulPhase 2 1 = -Complex.I from rfl,
    pauliSite_zero]
  have h12 : Finsupp.single (pauliSite j 3) ((c1 : ℂ) * (c2 : ℂ) * Complex.I) +
      Finsupp.single (pauliSite j 3) ((c2 : ℂ) * (c1 : ℂ) * -Complex.I) = 0 := by
    rw [← Finsupp.single_add]; convert Finsupp.single_zero _; ring
  calc _ = Finsupp.single 0 ((c1 : ℂ) * (c1 : ℂ) * 1) +
           Finsupp.single 0 ((c2 : ℂ) * (c2 : ℂ) * 1) +
           (Finsupp.single (pauliSite j 3) ((c1 : ℂ) * (c2 : ℂ) * Complex.I) +
            Finsupp.single (pauliSite j 3) ((c2 : ℂ) * (c1 : ℂ) * -Complex.I)) := by abel
    _ = Finsupp.single 0 ((c1 ^ 2 + c2 ^ 2 : ℝ) : ℂ) := by
        rw [h12, add_zero, ← Finsupp.single_add]; congr 1; push_cast; ring

lemma abs_sin_le_abs_real (s : ℝ) : |Real.sin s| ≤ |s| := by
  simpa [Real.sin_zero] using Real.abs_sin_sub_sin_le s 0

lemma CStarNormLe_conjFhSite_diff (s : ℝ) (j : ℤ) (a : Fin 4) :
    CStarNormLe (conjFhSite (Real.pi / 4 + s) j a - conjFhSite (Real.pi / 4) j a)
      (if isInPlane a then 2 * |s| else 0) := by
  have hcos_eq : Real.cos (2 * (Real.pi / 4 + s)) = -Real.sin (2 * s) := by
    rw [show 2 * (Real.pi / 4 + s) = 2 * s + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hsin_eq : Real.sin (2 * (Real.pi / 4 + s)) = Real.cos (2 * s) := by
    rw [show 2 * (Real.pi / 4 + s) = 2 * s + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  have hcos_pi4 : Real.cos (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hsin_pi4 : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have htrig : (Real.cos (2 * s) - 1) ^ 2 + (Real.sin (2 * s)) ^ 2 ≤ (2 * |s|) ^ 2 := by
    have hid : (Real.cos (2 * s) - 1) ^ 2 + (Real.sin (2 * s)) ^ 2 =
        4 * (Real.sin s) ^ 2 := by
      have hc : Real.cos (2 * s) = 1 - 2 * (Real.sin s) ^ 2 := by
        linarith [Real.cos_two_mul' s, Real.sin_sq_add_cos_sq s]
      have hs := Real.sin_sq_add_cos_sq (2 * s)
      nlinarith
    rw [hid]
    have hsin_le : |Real.sin s| ≤ |s| := abs_sin_le_abs_real s
    have : (Real.sin s) ^ 2 ≤ |s| ^ 2 := by
      calc (Real.sin s) ^ 2 = |Real.sin s| ^ 2 := (sq_abs _).symm
        _ ≤ |s| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    nlinarith
  fin_cases a
  · change CStarNormLe (conjFhSite (Real.pi / 4 + s) j 0 - conjFhSite (Real.pi / 4) j 0) 0
    simp only [conjFhSite, sub_self]; exact CStarNormLe_zero
  · change CStarNormLe (conjFhSite (Real.pi / 4 + s) j 1 - conjFhSite (Real.pi / 4) j 1) (2 * |s|)
    have heq : conjFhSite (Real.pi / 4 + s) j 1 - conjFhSite (Real.pi / 4) j 1 =
        Finsupp.single (pauliSite j 1) ((-Real.sin (2 * s) : ℝ) : ℂ) +
        Finsupp.single (pauliSite j 2) (((1 - Real.cos (2 * s) : ℝ) : ℂ)) := by
      simp only [conjFhSite, hcos_eq, hsin_eq, hcos_pi4, hsin_pi4,
        Complex.ofReal_zero, Finsupp.single_zero, zero_add, Complex.ofReal_neg,
        Complex.ofReal_one, add_sub_assoc]
      congr 1
      rw [← Finsupp.single_sub]
      congr 1; push_cast; ring
    rw [heq]
    exact CStarNormLe_xy_pair j (-Real.sin (2 * s)) (1 - Real.cos (2 * s)) (2 * |s|)
      (by positivity) (by linarith [htrig])
  · change CStarNormLe (conjFhSite (Real.pi / 4 + s) j 2 - conjFhSite (Real.pi / 4) j 2) (2 * |s|)
    have heq : conjFhSite (Real.pi / 4 + s) j 2 - conjFhSite (Real.pi / 4) j 2 =
        Finsupp.single (pauliSite j 1) (((Real.cos (2 * s) - 1 : ℝ) : ℂ)) +
        Finsupp.single (pauliSite j 2) ((-Real.sin (2 * s) : ℝ) : ℂ) := by
      simp only [conjFhSite, hcos_eq, hsin_eq, hcos_pi4, hsin_pi4,
        Complex.ofReal_zero, Finsupp.single_zero, add_zero, Complex.ofReal_one]
      rw [add_sub_right_comm, ← Finsupp.single_sub]
      congr 1; push_cast; ring_nf
    rw [heq]
    exact CStarNormLe_xy_pair j (Real.cos (2 * s) - 1) (-Real.sin (2 * s)) (2 * |s|)
      (by positivity) (by linarith [htrig])
  · change CStarNormLe (conjFhSite (Real.pi / 4 + s) j 3 - conjFhSite (Real.pi / 4) j 3) 0
    simp only [conjFhSite, sub_self]; exact CStarNormLe_zero

lemma CStarNormLe_conjFhSite (h : ℝ) (j : ℤ) (a : Fin 4) :
    CStarNormLe (conjFhSite h j a) 1 := by
  have h0 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases h0 with rfl | rfl | rfl | rfl
  · rw [conjFhSite]
    simpa only [norm_one] using CStarNormLe_single (0 : PauliStringInf) 1
  · rw [conjFhSite]
    have hxy := CStarNormLe_xy_pair j (Real.cos (2 * h)) (-Real.sin (2 * h)) 1 (by norm_num)
      (by rw [neg_sq, one_pow, Real.cos_sq_add_sin_sq])
    rw [Complex.ofReal_neg] at hxy
    exact hxy
  · rw [conjFhSite]
    exact CStarNormLe_xy_pair j (Real.sin (2 * h)) (Real.cos (2 * h)) 1 (by norm_num)
      (by rw [one_pow, Real.sin_sq_add_cos_sq])
  · rw [conjFhSite]
    simpa only [norm_one] using CStarNormLe_single (pauliSite j 3) 1

/-- Number of in-plane (`X` or `Y`) sites in a Pauli string `p`. -/
noncomputable def inPlaneCount (p : PauliStringInf) : ℕ :=
  (toSymp p).1.support.card

lemma inPlaneCount_eq_filter_card (p : PauliStringInf) :
    inPlaneCount p = (p.support.filter (fun j => isInPlane (p j))).card := by
  unfold inPlaneCount
  congr 1
  ext j
  simp only [Finsupp.mem_support_iff, Finset.mem_filter, toSymp_fst_apply]
  have hiff : ∀ a : Fin 4, pauliXBit a ≠ 0 ↔ a ≠ 0 ∧ isInPlane a = true := by decide
  exact hiff (p j)

lemma CStarNormLe_applySiteChannel_conjFhSite_diff (s : ℝ) (p : PauliStringInf) :
    CStarNormLe
      (applySiteChannel (conjFhSite (Real.pi / 4 + s)) p -
       applySiteChannel (conjFhSite (Real.pi / 4)) p)
      (2 * |s| * (inPlaneCount p : ℝ)) := by
  have hfold : ∀ (L : List ℤ) (acc1 acc2 : LocalOpInf) (c : ℝ),
      CStarNormLe acc1 1 → CStarNormLe acc2 1 →
      CStarNormLe (acc1 - acc2) c →
      CStarNormLe
        (L.foldl (fun acc j => localMul acc (conjFhSite (Real.pi / 4 + s) j (p j))) acc1 -
         L.foldl (fun acc j => localMul acc (conjFhSite (Real.pi / 4) j (p j))) acc2)
        (c + 2 * |s| * ((L.filter (fun j => isInPlane (p j))).length : ℝ)) := by
    intro L
    induction L with
    | nil =>
      intro acc1 acc2 c _ _ hd
      simpa using hd
    | cons j t ih =>
      intro acc1 acc2 c h1 h2 hd
      simp only [List.foldl_cons, List.filter_cons]
      have hf1 := CStarNormLe_conjFhSite (Real.pi / 4 + s) j (p j)
      have hf2 := CStarNormLe_conjFhSite (Real.pi / 4) j (p j)
      have hfd := CStarNormLe_conjFhSite_diff s j (p j)
      have hacc1' := CStarNormLe_mul h1 hf1
      have hacc2' := CStarNormLe_mul h2 hf2
      have hdiff' :
          CStarNormLe
            (localMul acc1 (conjFhSite (Real.pi / 4 + s) j (p j)) -
             localMul acc2 (conjFhSite (Real.pi / 4) j (p j)))
            (c + if isInPlane (p j) then 2 * |s| else 0) := by
        have hsplit :
            localMul acc1 (conjFhSite (Real.pi / 4 + s) j (p j)) -
            localMul acc2 (conjFhSite (Real.pi / 4) j (p j)) =
            localMul (acc1 - acc2) (conjFhSite (Real.pi / 4 + s) j (p j)) +
            localMul acc2 (conjFhSite (Real.pi / 4 + s) j (p j) -
                           conjFhSite (Real.pi / 4) j (p j)) := by
          rw [localMul_sub_left, localMul_sub_right]; abel
        rw [hsplit]
        have hA := CStarNormLe_mul hd hf1
        have hB := CStarNormLe_mul h2 hfd
        simpa using CStarNormLe_add hA hB
      have hres := ih _ _ _ (by simpa using hacc1') (by simpa using hacc2') hdiff'
      by_cases hjp : isInPlane (p j) = true
      · simp only [hjp, ite_true, List.length_cons, Nat.cast_add, Nat.cast_one] at hres ⊢
        exact CStarNormLe_mono hres (by linarith)
      · simp only [hjp, Bool.false_eq_true, ite_false] at hres ⊢
        exact CStarNormLe_mono hres (by linarith)
  have h1 := CStarNormLe_single (0 : PauliStringInf) 1
  have h0 : CStarNormLe (Finsupp.single (0 : PauliStringInf) 1 - Finsupp.single 0 1) 0 := by
    rw [sub_self]; exact CStarNormLe_zero
  have h := hfold (p.support.sort (· ≤ ·)) (Finsupp.single 0 1) (Finsupp.single 0 1) 0
    (by simpa using h1) (by simpa using h1) h0
  rw [zero_add] at h
  have hlen : ((p.support.sort (· ≤ ·)).filter (fun j => isInPlane (p j))).length =
      inPlaneCount p := by
    rw [inPlaneCount_eq_filter_card]
    have hnd : ((p.support.sort (· ≤ ·)).filter (fun j => isInPlane (p j))).Nodup :=
      (Finset.sort_nodup p.support (· ≤ ·)).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext j
    simp
  rw [hlen] at h
  exact h

/-- `localStar` fixes `conjFhSite h j a`. -/
lemma localStar_conjFhSite (h : ℝ) (j : ℤ) (a : Fin 4) :
    localStar (conjFhSite h j a) = conjFhSite h j a := by
  fin_cases a
  · simp [conjFhSite, localStar_single]
  · change localStar (conjFhSite h j 1) = conjFhSite h j 1
    simp only [conjFhSite, localStar_add, localStar_single, map_neg, Complex.conj_ofReal]
  · change localStar (conjFhSite h j 2) = conjFhSite h j 2
    simp only [conjFhSite, localStar_add, localStar_single, Complex.conj_ofReal]
  · simp [conjFhSite, localStar_single]

/-- `localStar` fixes `conjKbSite (Real.pi / 4) j a`. -/
lemma localStar_conjKbSite_pi_4 (j : ℤ) (a : Fin 4) :
    localStar (conjKbSite (Real.pi / 4) j a) = conjKbSite (Real.pi / 4) j a := by
  have hcos : Real.cos (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hsin : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  fin_cases a <;>
    simp [conjKbSite, hcos, hsin, localStar_single, localStar_neg]


end StrongETHCircuits
