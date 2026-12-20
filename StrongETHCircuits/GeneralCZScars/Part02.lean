import ChallengeDefs
import StrongETHCircuits.DimerScarsCZ
import StrongETHCircuits.GeneralCZScars.Part01

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.DimerScars
lemma dimerExpectRight_X_of_Z_zero (u v : Fin 2 → ℂ) (hu : expectVal1 u pauliZ = 0) :
    dimerExpectRight u v pauliX = 0 := by
  have h01 := isingPhase_00_conj_01
  have h10 := isingPhase_01_conj_00
  have h11_10 : isingPhase 1 1 * conj (isingPhase 1 0) = -Complex.I := by
    rw [isingPhase_eq_of_eq 1 1 rfl, isingPhase_eq_of_ne 1 0 (by decide),
      ← isingPhase_eq_of_eq 0 0 rfl, ← isingPhase_eq_of_ne 0 1 (by decide), h01]
  have h10_11 : isingPhase 1 0 * conj (isingPhase 1 1) = Complex.I := by
    rw [isingPhase_eq_of_eq 1 1 rfl, isingPhase_eq_of_ne 1 0 (by decide),
      ← isingPhase_eq_of_eq 0 0 rfl, ← isingPhase_eq_of_ne 0 1 (by decide), h10]
  have huz : conj (u 0) * u 0 - conj (u 1) * u 1 = 0 := by
    simp only [expectVal1, Fin.sum_univ_two, Matrix.mulVec, dotProduct, pauliZ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      zero_mul, add_zero, zero_add, one_mul, neg_mul] at hu
    linear_combination hu
  simp only [dimerExpectRight, dimerExpect2, Fintype.sum_prod_type, Fin.sum_univ_two, dimerVecStar,
    twoSiteKron, pauliI, pauliX, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, map_mul, starRingEnd_self_apply]
  have hcalc :
      isingPhase 0 0 * conj (u 0) * conj (v 0) * (conj (isingPhase 0 1) * u 0 * v 1) +
      isingPhase 0 1 * conj (u 0) * conj (v 1) * (conj (isingPhase 0 0) * u 0 * v 0) +
      (isingPhase 1 0 * conj (u 1) * conj (v 0) * (conj (isingPhase 1 1) * u 1 * v 1) +
      isingPhase 1 1 * conj (u 1) * conj (v 1) * (conj (isingPhase 1 0) * u 1 * v 0)) =
      -Complex.I * (conj (v 0) * v 1 - conj (v 1) * v 0) * (conj (u 0) * u 0 - conj (u 1) * u 1) := by
    linear_combination
      (conj (u 0) * u 0 * (conj (v 0) * v 1)) * h01 +
      (conj (u 0) * u 0 * (conj (v 1) * v 0)) * h10 +
      (conj (u 1) * u 1 * (conj (v 0) * v 1)) * h10_11 +
      (conj (u 1) * u 1 * (conj (v 1) * v 0)) * h11_10
  rw [hcalc, huz, mul_zero]

lemma dimerExpectLeft_X_of_Z_zero (u v : Fin 2 → ℂ) (hv : expectVal1 v pauliZ = 0) :
    dimerExpectLeft u v pauliX = 0 := by
  have hswap : ∀ a b : Fin 2, dimerVecStar u v a b = dimerVecStar v u b a := fun a b => by
    simp only [dimerVecStar, isingPhase_comm a b]; ring
  have hEq : dimerExpectLeft u v pauliX = dimerExpectRight v u pauliX := by
    simp only [dimerExpectLeft, dimerExpectRight, dimerExpect2, Fintype.sum_prod_type,
      Fin.sum_univ_two, twoSiteKron, pauliI, pauliX, hswap]; ring
  rw [hEq, dimerExpectRight_X_of_Z_zero v u hv]

lemma dimerExpectRight_Y_of_Z_zero (u v : Fin 2 → ℂ) (hu : expectVal1 u pauliZ = 0) :
    dimerExpectRight u v pauliY = 0 := by
  have h01 := isingPhase_00_conj_01
  have h10 := isingPhase_01_conj_00
  have h11_10 : isingPhase 1 1 * conj (isingPhase 1 0) = -Complex.I := by
    rw [isingPhase_eq_of_eq 1 1 rfl, isingPhase_eq_of_ne 1 0 (by decide),
      ← isingPhase_eq_of_eq 0 0 rfl, ← isingPhase_eq_of_ne 0 1 (by decide), h01]
  have h10_11 : isingPhase 1 0 * conj (isingPhase 1 1) = Complex.I := by
    rw [isingPhase_eq_of_eq 1 1 rfl, isingPhase_eq_of_ne 1 0 (by decide),
      ← isingPhase_eq_of_eq 0 0 rfl, ← isingPhase_eq_of_ne 0 1 (by decide), h10]
  have huz : conj (u 0) * u 0 - conj (u 1) * u 1 = 0 := by
    simp only [expectVal1, Fin.sum_univ_two, Matrix.mulVec, dotProduct, pauliZ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      zero_mul, add_zero, zero_add, one_mul, neg_mul] at hu
    linear_combination hu
  simp only [dimerExpectRight, dimerExpect2, Fintype.sum_prod_type, Fin.sum_univ_two, dimerVecStar,
    twoSiteKron, pauliI, pauliY, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, map_mul, starRingEnd_self_apply]
  have p1 : isingPhase 0 0 * conj (isingPhase 0 1) * (-Complex.I) = -1 := by rw [h01]; simp
  have p2 : isingPhase 0 1 * conj (isingPhase 0 0) * Complex.I = -1 := by rw [h10]; simp
  have p3 : isingPhase 1 0 * conj (isingPhase 1 1) * (-Complex.I) = 1 := by rw [h10_11]; simp
  have p4 : isingPhase 1 1 * conj (isingPhase 1 0) * Complex.I = 1 := by rw [h11_10]; simp
  have hcalc :
      isingPhase 0 0 * conj (u 0) * conj (v 0) * -Complex.I * (conj (isingPhase 0 1) * u 0 * v 1) +
      isingPhase 0 1 * conj (u 0) * conj (v 1) * Complex.I * (conj (isingPhase 0 0) * u 0 * v 0) +
      (isingPhase 1 0 * conj (u 1) * conj (v 0) * -Complex.I * (conj (isingPhase 1 1) * u 1 * v 1) +
      isingPhase 1 1 * conj (u 1) * conj (v 1) * Complex.I * (conj (isingPhase 1 0) * u 1 * v 0)) =
      -(conj (v 0) * v 1 + conj (v 1) * v 0) * (conj (u 0) * u 0 - conj (u 1) * u 1) := by
    linear_combination
      (conj (u 0) * u 0 * (conj (v 0) * v 1)) * p1 +
      (conj (u 0) * u 0 * (conj (v 1) * v 0)) * p2 +
      (conj (u 1) * u 1 * (conj (v 0) * v 1)) * p3 +
      (conj (u 1) * u 1 * (conj (v 1) * v 0)) * p4
  rw [hcalc, huz, mul_zero]

lemma dimerExpectLeft_Y_of_Z_zero (u v : Fin 2 → ℂ) (hv : expectVal1 v pauliZ = 0) :
    dimerExpectLeft u v pauliY = 0 := by
  have hswap : ∀ a b : Fin 2, dimerVecStar u v a b = dimerVecStar v u b a := fun a b => by
    simp only [dimerVecStar, isingPhase_comm a b]; ring
  have hEq : dimerExpectLeft u v pauliY = dimerExpectRight v u pauliY := by
    simp only [dimerExpectLeft, dimerExpectRight, dimerExpect2, Fintype.sum_prod_type,
      Fin.sum_univ_two, twoSiteKron, pauliI, pauliY, hswap]; ring
  rw [hEq, dimerExpectRight_Y_of_Z_zero v u hv]

/-- Exact `bondAvg (Z ⊗ Z)` expectation in `dimerEvenStar` (both even and odd bonds equal `⟨u|Z|u⟩ ⟨v|Z|v⟩`). -/
lemma expectVal_bondAvg_ZZ_dimerEvenStar {L : ℕ} (hL : 4 ≤ L) (hEven : Even L)
    (u v : Fin 2 → ℂ) (hu : vecNormSq1 u = 1) (hv : vecNormSq1 v = 1) :
    expectVal (dimerEvenStar L u v) (bondAvg L (twoSiteKron pauliZ pauliZ)) =
      expectVal1 u pauliZ * expectVal1 v pauliZ := by
  have heq_Z : ∀ j : Fin L,
      expectVal (dimerEvenStar L u v) (embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j)) =
      expectVal1 u pauliZ * expectVal1 v pauliZ := by
    intro j
    have hdiag_emb : ∀ s t : Config L,
        embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j) s t =
        if s = t then (zSign (s j) : ℂ) * (zSign (s (nextSite L j)) : ℂ) else 0 := by
      intro s t
      simp only [embedTwoSite, twoSiteKron]
      by_cases hst : s = t
      · subst hst
        simp only [ite_true]
        have hz : ∀ a : Fin 2, pauliZ a a = (zSign a : ℂ) := fun a => by fin_cases a <;> simp [pauliZ, zSign]
        rw [hz, hz]; simp
      · rw [ite_eq_right hst]
        split_ifs with hrest
        · have hne : s j ≠ t j ∨ s (nextSite L j) ≠ t (nextSite L j) := by
            by_contra hall; push Not at hall
            apply hst; funext m
            by_cases h1 : m = j
            · subst h1; exact hall.1
            · by_cases h2 : m = nextSite L j
              · subst h2; exact hall.2
              · exact hrest m h1 h2
          rcases hne with h1 | h2
          · have : pauliZ (s j) (t j) = 0 := by
              generalize s j = x at h1 ⊢; generalize t j = y at h1 ⊢
              fin_cases x <;> fin_cases y <;> simp_all [pauliZ]
            rw [this, zero_mul]
          · have : pauliZ (s (nextSite L j)) (t (nextSite L j)) = 0 := by
              generalize s (nextSite L j) = x at h2 ⊢; generalize t (nextSite L j) = y at h2 ⊢
              fin_cases x <;> fin_cases y <;> simp_all [pauliZ]
            rw [this, mul_zero]
        · rfl
    simp only [expectVal, innerProd, Matrix.mulVec, dotProduct, hdiag_emb, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hnorm_dim : ∀ s : Config L,
        conj (dimerEvenStar L u v s) * dimerEvenStar L u v s =
        ∏ i : Fin L, (if i.val % 2 = 0 then conj (u (s i)) * u (s i)
                      else conj (v (s i)) * v (s i)) := by
      intro s
      simp only [dimerEvenStar, map_prod, ← Finset.prod_mul_distrib]
      have hsub : ∀ m : Fin (L / 2),
          conj (if h : 2 * m.val + 1 < L then dimerVecStar u v (s ⟨2 * m.val, by omega⟩) (s ⟨2 * m.val + 1, h⟩) else 1) *
          (if h : 2 * m.val + 1 < L then dimerVecStar u v (s ⟨2 * m.val, by omega⟩) (s ⟨2 * m.val + 1, h⟩) else 1) =
          (conj (u (s ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩)) * u (s ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩)) *
          (conj (v (s ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)) * v (s ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)) := by
        intro m
        have hm : 2 * m.val + 1 < L := by obtain ⟨k, hk⟩ := hEven; omega
        simp only [hm, dite_true, dimerVecStar, map_mul, starRingEnd_self_apply]
        have hp := isingPhase_mul_conj (s ⟨2 * m.val, by omega⟩) (s ⟨2 * m.val + 1, hm⟩)
        linear_combination (conj (u (s ⟨2 * m.val, by omega⟩)) * u (s ⟨2 * m.val, by omega⟩) *
          (conj (v (s ⟨2 * m.val + 1, hm⟩)) * v (s ⟨2 * m.val + 1, hm⟩))) * hp
      simp_rw [hsub]
      let e : Fin (L / 2) ⊕ Fin (L / 2) ≃ Fin L :=
        { toFun := fun x => match x with
            | Sum.inl m => ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩
            | Sum.inr m => ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩
          invFun := fun i =>
            if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩
            else Sum.inr ⟨i.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩
          left_inv := fun x => by
            cases x with
            | inl m => dsimp; simp [show (2 * m.val) % 2 = 0 by omega, show (2 * m.val) / 2 = m.val by omega]
            | inr m => dsimp; simp [show (2 * m.val + 1) / 2 = m.val by omega]
          right_inv := fun i => by
            by_cases he : i.val % 2 = 0 <;> simp [he] <;> apply Fin.ext <;> dsimp <;> omega }
      rw [← Fintype.prod_equiv e (fun x => if (e x).val % 2 = 0 then conj (u (s (e x))) * u (s (e x))
            else conj (v (s (e x))) * v (s (e x))) _ (fun _ => rfl),
        Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      simp [e, show (2 * m.val) % 2 = 0 by omega]
    have hne : j ≠ nextSite L j := by
      intro he; have hv := congr_arg Fin.val he; dsimp [nextSite] at hv
      by_cases hj : j.val + 1 < L
      · rw [Nat.mod_eq_of_lt hj] at hv; omega
      · have : j.val + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hrearr : ∑ s : Config L, conj (dimerEvenStar L u v s) *
          ((zSign (s j) : ℂ) * (zSign (s (nextSite L j)) : ℂ) * dimerEvenStar L u v s) =
        ∑ s : Config L, ∏ i : Fin L,
          ((if i = j ∨ i = nextSite L j then (zSign (s i) : ℂ) else 1) *
           (if i.val % 2 = 0 then conj (u (s i)) * u (s i) else conj (v (s i)) * v (s i))) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show conj (dimerEvenStar L u v s) *
            ((zSign (s j) : ℂ) * (zSign (s (nextSite L j)) : ℂ) * dimerEvenStar L u v s) =
          ((zSign (s j) : ℂ) * (zSign (s (nextSite L j)) : ℂ)) *
            (conj (dimerEvenStar L u v s) * dimerEvenStar L u v s) by ring,
        hnorm_dim s, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ.erase j) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
      simp only [true_or, or_true, ite_true]
      have hrest : ∏ i ∈ (Finset.univ.erase j).erase (nextSite L j),
          (if i = j ∨ i = nextSite L j then (zSign (s i) : ℂ) else 1) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have h2 := Finset.ne_of_mem_erase hi
          have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          simp [h1, h2]
      rw [hrest, mul_one]
    rw [hrearr, ← Fintype.prod_sum (fun (i : Fin L) (a : Fin 2) =>
        (if i = j ∨ i = nextSite L j then (zSign a : ℂ) else 1) *
        (if i.val % 2 = 0 then conj (u a) * u a else conj (v a) * v a))]
    have hu1 : ∑ a : Fin 2, conj (u a) * u a = 1 := by
      have : ∀ a : Fin 2, conj (u a) * u a = ((‖u a‖ ^ 2 : ℝ) : ℂ) := fun a => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      simp_rw [this]; exact_mod_cast hu
    have hv1 : ∑ a : Fin 2, conj (v a) * v a = 1 := by
      have : ∀ a : Fin 2, conj (v a) * v a = ((‖v a‖ ^ 2 : ℝ) : ℂ) := fun a => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      simp_rw [this]; exact_mod_cast hv
    have huz : ∑ a : Fin 2, (zSign a : ℂ) * (conj (u a) * u a) = expectVal1 u pauliZ := by
      simp [expectVal1, Fin.sum_univ_two, Matrix.mulVec, dotProduct, pauliZ, zSign]
    have hvz : ∑ a : Fin 2, (zSign a : ℂ) * (conj (v a) * v a) = expectVal1 v pauliZ := by
      simp [expectVal1, Fin.sum_univ_two, Matrix.mulVec, dotProduct, pauliZ, zSign]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
    have hrest : ∏ i ∈ (Finset.univ.erase j).erase (nextSite L j),
        ∑ a : Fin 2, (if i = j ∨ i = nextSite L j then (zSign a : ℂ) else 1) *
          (if i.val % 2 = 0 then conj (u a) * u a else conj (v a) * v a) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have h2 := Finset.ne_of_mem_erase hi
        have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        simp only [h1, h2, or_self, ite_false, one_mul]
        by_cases he : i.val % 2 = 0
        · simp [he, hu1]
        · simp [he, hv1]
    rw [hrest, mul_one]
    simp only [true_or, or_true, ite_true]
    have hpar : (nextSite L j).val % 2 = 0 ↔ j.val % 2 ≠ 0 := by
      obtain ⟨k, hk⟩ := hEven
      dsimp [nextSite]
      by_cases hj : j.val + 1 < L
      · rw [Nat.mod_eq_of_lt hj]; omega
      · have : j.val + 1 = L := by omega
        rw [this, Nat.mod_self]; omega
    by_cases hj : j.val % 2 = 0
    · have hnj : (nextSite L j).val % 2 ≠ 0 := by intro h; exact (hpar.mp h) hj
      simp only [hj, ite_true, hnj, ite_false, huz, hvz]
    · have hnj : (nextSite L j).val % 2 = 0 := hpar.mpr hj
      simp only [hj, ite_false, hnj, ite_true, huz, hvz]; ring
  simp only [bondAvg, expectVal, innerProd, Matrix.smul_mulVec, Matrix.sum_mulVec,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpull : ∀ j : Fin L,
      ∑ s : Config L, conj (dimerEvenStar L u v s) *
        (((1 / (L : ℝ) : ℝ) : ℂ) * (embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j)).mulVec
          (dimerEvenStar L u v) s) =
      ((1 / (L : ℝ) : ℝ) : ℂ) * (expectVal1 u pauliZ * expectVal1 v pauliZ) := by
    intro j
    rw [← heq_Z j]
    simp only [expectVal, innerProd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hpull, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL_ne : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  push_cast; field_simp [hL_ne]

lemma expectVal_bondAvg_ZZ_dimerOddStar {L : ℕ} (hL : 4 ≤ L) (hEven : Even L)
    (u v : Fin 2 → ℂ) (hu : vecNormSq1 u = 1) (hv : vecNormSq1 v = 1) :
    expectVal (dimerOddStar L u v) (bondAvg L (twoSiteKron pauliZ pauliZ)) =
      expectVal1 u pauliZ * expectVal1 v pauliZ := by
  have hcomm := shiftOp_comm_bondAvg L (twoSiteKron pauliZ pauliZ)
  have hS := shiftOp_unitary L
  have hshift : expectVal (dimerOddStar L u v) (bondAvg L (twoSiteKron pauliZ pauliZ)) =
      expectVal (dimerEvenStar L u v) (bondAvg L (twoSiteKron pauliZ pauliZ)) := by
    simp only [dimerOddStar, expectVal]
    rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec]
    exact innerProd_unitary (shiftOp L) hS _ _
  rw [hshift]
  exact expectVal_bondAvg_ZZ_dimerEvenStar hL hEven u v hu hv

/-! ## 4. General Two-Site Dimer Transition on the `J = π/4` Plane (`lem:Wb`, `thm:scarb`) -/

/-- Direct two-site identity for `thm:scarb`: whenever `m₁ * m₂ = -T_param b`,
`D₂ (K_b ⊗ K_b) D₂ ((m₂|+⟩ + |-⟩) ⊗ (m₁|+⟩ + |-⟩)) = i ((-m₁|+⟩ + |-⟩) ⊗ (-m₂|+⟩ + |-⟩))`. -/
lemma two_site_ratio_step (b : ℝ) (hadd : Real.cos b + Real.sin b ≠ 0)
    (m₁ m₂ : ℂ) (hm : m₁ * m₂ = -(T_param b : ℂ)) (x y : Fin 2) :
    isingPhase x y *
      (∑ r : Fin 2, ∑ t : Fin 2,
        kickGate b x r * kickGate b y t * isingPhase r t *
          ![m₂ + 1, m₂ - 1] r * ![m₁ + 1, m₁ - 1] t) =
    Complex.I * ![-m₁ + 1, -m₁ - 1] x * ![-m₂ + 1, -m₂ - 1] y := by
  have hT_eq : (T_param b : ℂ) = ((Real.cos b : ℂ) - (Real.sin b : ℂ)) /
      ((Real.cos b : ℂ) + (Real.sin b : ℂ)) := by
    have htan : Real.tan (Real.pi / 4 - b) =
        (Real.cos b - Real.sin b) / (Real.cos b + Real.sin b) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub,
        Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq, hadd]
    exact_mod_cast htan
  have hadd_c : (Real.cos b : ℂ) + (Real.sin b : ℂ) ≠ 0 := by exact_mod_cast hadd
  have hm_lin : m₁ * m₂ * ((Real.cos b : ℂ) + (Real.sin b : ℂ)) =
      (Real.sin b : ℂ) - (Real.cos b : ℂ) := by
    rw [hm, hT_eq]; field_simp [hadd_c]; ring
  have hcs : (Real.cos b : ℂ) ^ 2 + (Real.sin b : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq b
  have hsq : ((Real.sqrt 2 * (1 / 2) : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; norm_num
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two,
      kickGate_apply_00, kickGate_apply_01, kickGate_apply_10, kickGate_apply_11,
      isingPhase_00, isingPhase_01, isingPhase_10, isingPhase_11,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_cos, ← Complex.ofReal_sin] <;>
    ring_nf <;>
    simp only [Complex.I_sq, Complex.I_pow_three, hI4, hsq]
  · linear_combination -2 * Complex.I * (Real.cos b : ℂ) * hm_lin +
      Complex.I * (m₁ - 1) * (m₂ - 1) * hcs
  · linear_combination -2 * Complex.I * (Real.sin b : ℂ) * hm_lin +
      Complex.I * (m₁ - 1) * (m₂ + 1) * hcs
  · linear_combination -2 * Complex.I * (Real.sin b : ℂ) * hm_lin +
      Complex.I * (m₁ + 1) * (m₂ - 1) * hcs
  · linear_combination -2 * Complex.I * (Real.cos b : ℂ) * hm_lin +
      Complex.I * (m₁ + 1) * (m₂ + 1) * hcs

/-- Normalized version of `two_site_ratio_step`. -/
lemma scarb_step_of_prod (b h : ℝ) (hadd : Real.cos b + Real.sin b ≠ 0)
    (r₁ r₂ : ℂ)
    (hd1 : (Real.cos h : ℂ) - Complex.I * r₁ * (Real.sin h : ℂ) ≠ 0)
    (hd2 : (Real.cos h : ℂ) - Complex.I * r₂ * (Real.sin h : ℂ) ≠ 0)
    (hprod : mobius h r₁ * mobius h r₂ = -(T_param b : ℂ)) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧
      ∀ p q : Fin 2,
        isingPhase p q *
          (∑ r : Fin 2, ∑ t : Fin 2,
            kickGate b p r * kickGate b q t * isingPhase r t *
              (fieldGate h).mulVec (qubitFromRatio r₂) r *
              (fieldGate h).mulVec (qubitFromRatio r₁) t) =
        γ * qubitFromRatio (-mobius h r₁) p * qubitFromRatio (-mobius h r₂) q := by
  obtain ⟨γ₁, hγ₁, hF₁⟩ := fieldGate_mulVec_qubitFromRatio h r₁ hd1
  obtain ⟨γ₂, hγ₂, hF₂⟩ := fieldGate_mulVec_qubitFromRatio h r₂ hd2
  refine ⟨Complex.I * γ₁ * γ₂, by simp [hγ₁, hγ₂], fun p q => ?_⟩
  rw [hF₁, hF₂]
  simp only [Pi.smul_apply, smul_eq_mul, qubitFromRatio, norm_neg]
  have hpull : ∑ r : Fin 2, ∑ t : Fin 2,
      kickGate b p r * kickGate b q t * isingPhase r t *
        (γ₂ * (((1 / Real.sqrt (2 * (1 + ‖mobius h r₂‖ ^ 2)) : ℝ) : ℂ) * ![mobius h r₂ + 1, mobius h r₂ - 1] r)) *
        (γ₁ * (((1 / Real.sqrt (2 * (1 + ‖mobius h r₁‖ ^ 2)) : ℝ) : ℂ) * ![mobius h r₁ + 1, mobius h r₁ - 1] t)) =
      γ₁ * γ₂ * ((1 / Real.sqrt (2 * (1 + ‖mobius h r₁‖ ^ 2)) : ℝ) : ℂ) *
        ((1 / Real.sqrt (2 * (1 + ‖mobius h r₂‖ ^ 2)) : ℝ) : ℂ) *
        ∑ r : Fin 2, ∑ t : Fin 2,
          kickGate b p r * kickGate b q t * isingPhase r t *
            ![mobius h r₂ + 1, mobius h r₂ - 1] r * ![mobius h r₁ + 1, mobius h r₁ - 1] t := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
  rw [hpull]
  have hraw := two_site_ratio_step b hadd (mobius h r₁) (mobius h r₂) hprod p q
  linear_combination
    γ₁ * γ₂ * ((1 / Real.sqrt (2 * (1 + ‖mobius h r₁‖ ^ 2)) : ℝ) : ℂ) *
      ((1 / Real.sqrt (2 * (1 + ‖mobius h r₂‖ ^ 2)) : ℝ) : ℂ) * hraw

/-- Involution identity: `-mobius h (-mobius h r) = r`. -/
lemma neg_mobius_neg_mobius (h : ℝ) (r : ℂ)
    (h1 : (Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ) ≠ 0)
    (_h2 : (Real.cos h : ℂ) - Complex.I * (-mobius h r) * (Real.sin h : ℂ) ≠ 0) :
    -mobius h (-mobius h r) = r := by
  simp only [mobius] at _h2 ⊢
  have hcs : (Real.cos h : ℂ) ^ 2 + (Real.sin h : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq h
  have hden : (Real.cos h : ℂ) -
      Complex.I * -((r * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) /
        ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ))) * (Real.sin h : ℂ) =
      1 / ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ)) := by
    field_simp [h1]; ring_nf; simp only [Complex.I_sq]; linear_combination hcs
  have hnum : -(-((r * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) /
        ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ))) * (Real.cos h : ℂ) -
      Complex.I * (Real.sin h : ℂ)) =
      r / ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ)) := by
    rw [eq_div_iff h1]
    have hmul : -((r * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) /
        ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ))) * (Real.cos h : ℂ) *
        ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ)) =
        -(r * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) * (Real.cos h : ℂ) := by
      have := div_mul_cancel₀ (r * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) h1
      linear_combination -(Real.cos h : ℂ) * this
    calc (-(-((r * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) /
            ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ))) * (Real.cos h : ℂ) -
          Complex.I * (Real.sin h : ℂ))) * ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ))
        = -(-((r * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) /
            ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ))) * (Real.cos h : ℂ) *
            ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ))) +
          Complex.I * (Real.sin h : ℂ) * ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ)) := by ring
      _ = (r * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) * (Real.cos h : ℂ) +
          Complex.I * (Real.sin h : ℂ) * ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ)) := by rw [hmul]; ring
      _ = r * ((Real.cos h : ℂ) ^ 2 + (Real.sin h : ℂ) ^ 2) := by
          ring_nf; simp only [Complex.I_sq]; ring
      _ = r := by rw [hcs, mul_one]
  rw [hden, ← neg_div, hnum]
  rw [div_div_eq_mul_div, div_one]
  exact div_mul_cancel₀ r h1

/-- For any root `x ≠ 0` of `x² - i β_h x - T = 0` with `cos h ≠ 0`, `cos b ≠ 0`, `cos(2b) ≠ 0`,
both Möbius denominators are nonzero and `mobius h x * mobius h (-T/x) = -T`. -/
lemma scarb_quad_mobius (b h : ℝ) (hcb : Real.cos b ≠ 0) (hcos2b : Real.cos (2 * b) ≠ 0)
    (hch : Real.cos h ≠ 0) (x : ℂ) (hx : x ≠ 0)
    (hquad : x ^ 2 - Complex.I * (beta_h b h : ℂ) * x - (T_param b : ℂ) = 0) :
    let y := -(T_param b : ℂ) / x
    (Real.cos h : ℂ) - Complex.I * x * (Real.sin h : ℂ) ≠ 0 ∧
    (Real.cos h : ℂ) - Complex.I * y * (Real.sin h : ℂ) ≠ 0 ∧
    (Real.cos h : ℂ) - Complex.I * (-mobius h x) * (Real.sin h : ℂ) ≠ 0 ∧
    (Real.cos h : ℂ) - Complex.I * (-mobius h y) * (Real.sin h : ℂ) ≠ 0 ∧
    mobius h x * mobius h y = -(T_param b : ℂ) := by
  have hadd_ne : Real.cos b + Real.sin b ≠ 0 := by
    intro h0; apply hcos2b; rw [Real.cos_two_mul]
    have : Real.sin b = -Real.cos b := by linarith
    have hsq := Real.cos_sq_add_sin_sq b
    rw [this] at hsq; linarith
  have hsub_ne : Real.cos b - Real.sin b ≠ 0 := by
    intro h0; apply hcos2b; rw [Real.cos_two_mul]
    have : Real.sin b = Real.cos b := by linarith
    have hsq := Real.cos_sq_add_sin_sq b
    rw [this] at hsq; linarith
  have hT_eq : (T_param b : ℂ) = ((Real.cos b : ℂ) - (Real.sin b : ℂ)) /
      ((Real.cos b : ℂ) + (Real.sin b : ℂ)) := by
    have htan : Real.tan (Real.pi / 4 - b) =
        (Real.cos b - Real.sin b) / (Real.cos b + Real.sin b) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub,
        Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq, hadd_ne]
    exact_mod_cast htan
  have hT_ne : (T_param b : ℂ) ≠ 0 := by
    rw [hT_eq]; exact div_ne_zero (by exact_mod_cast hsub_ne) (by exact_mod_cast hadd_ne)
  have h1T_ne : 1 + (T_param b : ℂ) ≠ 0 := by
    have hadd_c : (Real.cos b : ℂ) + (Real.sin b : ℂ) ≠ 0 := by exact_mod_cast hadd_ne
    have : 1 + (T_param b : ℂ) = 2 * (Real.cos b : ℂ) / ((Real.cos b : ℂ) + (Real.sin b : ℂ)) := by
      rw [hT_eq, eq_div_iff hadd_c]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hadd_c]; ring
    rw [this]; exact div_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hcb)) hadd_c
  have hch_c : (Real.cos h : ℂ) ≠ 0 := by exact_mod_cast hch
  have hcs : (Real.cos h : ℂ) ^ 2 + (Real.sin h : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq h
  set y := -(T_param b : ℂ) / x with hy_def
  have hbh_eq : (beta_h b h : ℂ) = ((Real.sin h : ℂ) / (Real.cos h : ℂ)) * (1 - (T_param b : ℂ)) := by
    simp only [beta_h, Real.tan_eq_sin_div_cos]; push_cast; rfl
  have hquad_hc : Complex.I * (Real.cos h : ℂ) * x ^ 2 +
      (Real.sin h : ℂ) * (1 - (T_param b : ℂ)) * x -
      Complex.I * (T_param b : ℂ) * (Real.cos h : ℂ) = 0 := by
    have h1 := congr_arg (fun z => Complex.I * (Real.cos h : ℂ) * z) hquad
    simp only [mul_zero] at h1
    rw [hbh_eq] at h1
    calc Complex.I * (Real.cos h : ℂ) * x ^ 2 +
          (Real.sin h : ℂ) * (1 - (T_param b : ℂ)) * x -
          Complex.I * (T_param b : ℂ) * (Real.cos h : ℂ)
        = Complex.I * (Real.cos h : ℂ) * (x ^ 2 - Complex.I * ((Real.sin h : ℂ) / (Real.cos h : ℂ) *
            (1 - (T_param b : ℂ))) * x - (T_param b : ℂ)) := by
          field_simp [hch_c]
          ring_nf; simp only [Complex.I_sq]; ring
      _ = 0 := h1
  have hdx : (Real.cos h : ℂ) - Complex.I * x * (Real.sin h : ℂ) ≠ 0 := by
    intro h0
    have hs : (Real.sin h : ℂ) ≠ 0 := by
      intro hs0; rw [hs0, mul_zero, sub_zero] at h0; exact hch_c h0
    have hx_val : x = (Real.cos h : ℂ) / (Complex.I * (Real.sin h : ℂ)) := by
      field_simp [hs, Complex.I_ne_zero]; linear_combination -h0
    rw [hx_val] at hquad_hc
    field_simp [hs, Complex.I_ne_zero] at hquad_hc
    ring_nf at hquad_hc
    simp only [Complex.I_sq] at hquad_hc
    have hfac : (Real.cos h : ℂ) = 0 := by
      linear_combination hquad_hc - (Real.cos h : ℂ) * hcs
    exact hch_c hfac
  have hdy : (Real.cos h : ℂ) - Complex.I * y * (Real.sin h : ℂ) ≠ 0 := by
    rw [hy_def]; intro h0
    have h1 : x * (Real.cos h : ℂ) + Complex.I * (T_param b : ℂ) * (Real.sin h : ℂ) = 0 := by
      field_simp [hx] at h0; linear_combination h0
    have hs : (Real.sin h : ℂ) ≠ 0 := by
      intro hs0; rw [hs0, mul_zero, add_zero] at h1
      exact hx (mul_eq_zero.mp h1 |>.resolve_right hch_c)
    have hx_val : x = -Complex.I * (T_param b : ℂ) * (Real.sin h : ℂ) / (Real.cos h : ℂ) := by
      field_simp [hch_c]; linear_combination h1
    rw [hx_val] at hquad_hc
    field_simp [hch_c] at hquad_hc
    ring_nf at hquad_hc
    simp only [Complex.I_pow_three] at hquad_hc
    have hfac : -Complex.I * (T_param b : ℂ) = 0 := by
      linear_combination hquad_hc + Complex.I * (T_param b : ℂ) * hcs
    simp [Complex.I_ne_zero, hT_ne] at hfac
  have hd_neg_mob : ∀ r : ℂ,
      (Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ) ≠ 0 →
      (Real.cos h : ℂ) - Complex.I * (-mobius h r) * (Real.sin h : ℂ) ≠ 0 := by
    intro r hr
    simp only [mobius]
    have hnum : (Real.cos h : ℂ) - Complex.I * -((r * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) /
          ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ))) * (Real.sin h : ℂ) =
        1 / ((Real.cos h : ℂ) - Complex.I * r * (Real.sin h : ℂ)) := by
      field_simp [hr]; ring_nf; simp only [Complex.I_sq]; linear_combination hcs
    rw [hnum]; exact one_div_ne_zero hr
  have hprod_m : mobius h x * mobius h y = -(T_param b : ℂ) := by
    simp only [mobius, hy_def] at hdx hdy ⊢
    have hden_ne : ((Real.cos h : ℂ) - Complex.I * x * (Real.sin h : ℂ)) *
        ((Real.cos h : ℂ) - Complex.I * (-↑(T_param b) / x) * (Real.sin h : ℂ)) ≠ 0 :=
      mul_ne_zero hdx hdy
    rw [div_mul_div_comm, div_eq_iff hden_ne]
    have hxy_d : x * ((Real.cos h : ℂ) - Complex.I * (-↑(T_param b) / x) * (Real.sin h : ℂ)) =
        x * (Real.cos h : ℂ) + Complex.I * (T_param b : ℂ) * (Real.sin h : ℂ) := by
      have : x * (-↑(T_param b) / x) = -↑(T_param b) := by
        rw [mul_div_cancel₀ _ hx]
      linear_combination -Complex.I * (Real.sin h : ℂ) * this
    have hxy_n : x * ((-↑(T_param b) / x) * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) =
        -(T_param b : ℂ) * (Real.cos h : ℂ) - Complex.I * x * (Real.sin h : ℂ) := by
      have : x * (-↑(T_param b) / x) = -↑(T_param b) := by
        rw [mul_div_cancel₀ _ hx]
      linear_combination (Real.cos h : ℂ) * this
    apply mul_left_cancel₀ hx
    calc x * ((x * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) *
              ((-↑(T_param b) / x) * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)))
        = (x * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) *
          (x * ((-↑(T_param b) / x) * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ))) := by ring
      _ = (x * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) *
          (-(T_param b : ℂ) * (Real.cos h : ℂ) - Complex.I * x * (Real.sin h : ℂ)) := by rw [hxy_n]
      _ = -(T_param b : ℂ) * ((Real.cos h : ℂ) - Complex.I * x * (Real.sin h : ℂ)) *
          (x * (Real.cos h : ℂ) + Complex.I * (T_param b : ℂ) * (Real.sin h : ℂ)) := by
          calc (x * (Real.cos h : ℂ) - Complex.I * (Real.sin h : ℂ)) *
                (-(T_param b : ℂ) * (Real.cos h : ℂ) - Complex.I * x * (Real.sin h : ℂ))
              = -(T_param b : ℂ) * ((Real.cos h : ℂ) - Complex.I * x * (Real.sin h : ℂ)) *
                (x * (Real.cos h : ℂ) + Complex.I * (T_param b : ℂ) * (Real.sin h : ℂ)) -
                (Real.sin h : ℂ) * (1 + (T_param b : ℂ)) *
                (Complex.I * (Real.cos h : ℂ) * x ^ 2 +
                 (Real.sin h : ℂ) * (1 - (T_param b : ℂ)) * x -
                 Complex.I * (T_param b : ℂ) * (Real.cos h : ℂ)) := by
                  ring_nf; simp only [Complex.I_sq]; ring
            _ = _ := by rw [hquad_hc, mul_zero, sub_zero]
      _ = -(T_param b : ℂ) * ((Real.cos h : ℂ) - Complex.I * x * (Real.sin h : ℂ)) *
          (x * ((Real.cos h : ℂ) - Complex.I * (-↑(T_param b) / x) * (Real.sin h : ℂ))) := by rw [← hxy_d]
      _ = x * (-(T_param b : ℂ) * (((Real.cos h : ℂ) - Complex.I * x * (Real.sin h : ℂ)) *
          ((Real.cos h : ℂ) - Complex.I * (-↑(T_param b) / x) * (Real.sin h : ℂ)))) := by ring
  exact ⟨hdx, hdy, hd_neg_mob x hdx, hd_neg_mob y hdy, hprod_m⟩

/-! ## 5. Five-Case Proof of `cor:scarb` on the `J = π/4` Plane -/

/-- Case 5 (`cos b = 0`): `kickGate b = (-i sin b) • pauliX`, so `|0⟩^{⊗ L}` is a period-two scar
with `⟨Z_0 Z_1⟩ = 1`. -/
lemma cor_scarb_case_cos_b_zero (b h : ℝ) (hcb : Real.cos b = 0) :
    ∃ (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (c : ℝ),
      O.IsHermitian ∧ O.trace = 0 ∧ OpNormLe O 2 ∧ 0 < c ∧
      ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
        ∃ φ : Config L → ℂ,
          isJointEigenvec (circuitUbh L b h) (shiftOp L) φ ∧
          c ≤ ‖expectVal φ (embedTwoSite L O ⟨0, by omega⟩ ⟨1, by omega⟩)‖ := by
  have hsin_abs : |Real.sin b| = 1 := by
    have := Real.cos_sq_add_sin_sq b; rw [hcb] at this
    nlinarith [sq_abs (Real.sin b), abs_nonneg (Real.sin b)]
  refine ⟨twoSiteKron pauliZ pauliZ, 1,
    twoSiteKron_isHermitian pauliZ_isHermitian pauliZ_isHermitian,
    by rw [twoSiteKron_trace, pauliZ_trace, zero_mul],
    opNormLe_two_ZZ, by norm_num, fun L hL hEven => ?_⟩
  let s0 : Config L := fun _ => 0
  let s1 : Config L := fun _ => 1
  let ψ0 : Config L → ℂ := Pi.single s0 1
  let ψ1 : Config L → ℂ := Pi.single s1 1
  have hψ0_norm : isNormalized ψ0 := by
    simp only [isNormalized, vecNormSq, ψ0, Pi.single_apply, apply_ite norm, norm_one, norm_zero,
      ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hS2 : (shiftOp L).mulVec ((shiftOp L).mulVec ψ0) = ψ0 := by
    have hS0 : (shiftOp L).mulVec ψ0 = ψ0 := by
      funext s; rw [shiftOp_mulVec]; simp only [ψ0, Pi.single_apply]
      have : shiftConfig L s = s0 ↔ s = s0 := by
        constructor
        · intro he; funext j; simpa [shiftConfig, s0, nextSite_prevSite] using congr_fun he (prevSite L j)
        · rintro rfl; funext j; simp [shiftConfig, s0]
      simp [this]
    rw [hS0, hS0]
  have hK_eq : ∀ p q : Fin 2, kickGate b p q = (-Complex.I * (Real.sin b : ℂ)) * pauliX p q := by
    intro p q; fin_cases p <;> fin_cases q <;>
      simp [kickGate_apply_00, kickGate_apply_01, kickGate_apply_10, kickGate_apply_11,
        pauliX, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcb]
  have hstep_gen : ∀ (a : Fin 2),
      ∃ γ : ℂ, ‖γ‖ = 1 ∧
        (circuitUbh L b h).mulVec (Pi.single (fun _ : Fin L => a) 1) =
        γ • Pi.single (fun _ : Fin L => 1 - a) 1 := by
    intro a
    let eF : ℂ := fieldGate h a a
    let eD : ℂ := isingPhase a a
    let eK : ℂ := -Complex.I * (Real.sin b : ℂ)
    have hnormF : ‖eF‖ = 1 := by
      fin_cases a
      · change ‖fieldGate h 0 0‖ = 1
        rw [fieldGate_apply_00, show Complex.cos (h : ℂ) - Complex.I * Complex.sin (h : ℂ) =
            Complex.exp ((-h : ℝ) * Complex.I) by
          rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring]
        exact Complex.norm_exp_ofReal_mul_I (-h)
      · change ‖fieldGate h 1 1‖ = 1
        rw [fieldGate_apply_11, show Complex.cos (h : ℂ) + Complex.I * Complex.sin (h : ℂ) =
            Complex.exp ((h : ℝ) * Complex.I) by rw [Complex.exp_mul_I]; ring]
        exact Complex.norm_exp_ofReal_mul_I h
    have hnormK : ‖eK‖ = 1 := by
      dsimp [eK]; rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hsin_abs]
    refine ⟨(eK * eD * eF) ^ L, by rw [norm_pow, norm_mul, norm_mul, hnormK, hnormF]; dsimp [eD]; rw [isingPhase_norm]; norm_num, ?_⟩
    have hF_act : (tensorPow L (fieldGate h)).mulVec (Pi.single (fun _ : Fin L => a) 1) =
        (eF ^ L) • Pi.single (fun _ : Fin L => a) 1 := by
      funext s; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, tensorPow]
      by_cases hs : s = fun _ => a
      · subst hs; simp [eF]
      · simp only [hs, ite_false]
        have ⟨j, hj⟩ : ∃ j : Fin L, s j ≠ a := Function.ne_iff.mp hs
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by
          generalize s j = x at hj ⊢; fin_cases x <;> fin_cases a <;>
            simp_all [fieldGate_apply_01, fieldGate_apply_10])
    have hD_act : (isingDLayer L).mulVec (Pi.single (fun _ : Fin L => a) 1) =
        (eD ^ L) • Pi.single (fun _ : Fin L => a) 1 := by
      funext s; rw [isingDLayer_mulVec]; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hs : s = fun _ => a
      · subst hs; simp [eD, isingPhase]
      · simp [hs]
    have hK_act : (tensorPow L (kickGate b)).mulVec (Pi.single (fun _ : Fin L => a) 1) =
        (eK ^ L) • Pi.single (fun _ : Fin L => 1 - a) 1 := by
      funext s; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, tensorPow]
      simp_rw [hK_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      by_cases hs : s = fun _ => 1 - a
      · subst hs
        simp only [ite_true]
        have hp : ∏ x : Fin L, pauliX (1 - a) a = 1 :=
          Finset.prod_eq_one fun _ _ => by fin_cases a <;> simp [pauliX]
        rw [hp, mul_one]
        dsimp [eK]; rw [← mul_pow]
      · simp only [hs, ite_false]
        have ⟨j, hj⟩ : ∃ j : Fin L, s j ≠ 1 - a := Function.ne_iff.mp hs
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
          generalize s j = x at hj ⊢; fin_cases x <;> fin_cases a <;> simp_all [pauliX]), mul_zero]
    simp only [circuitUbh, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hF_act, Matrix.mulVec_smul,
      hD_act, hK_act, smul_smul]
    congr 1; ring
  obtain ⟨γ0, hγ0, hU0⟩ := hstep_gen 0
  obtain ⟨γ1, hγ1, hU1⟩ := hstep_gen 1
  have h10 : (fun _ : Fin L => (1 : Fin 2) - 0) = s1 := funext fun _ => rfl
  have h11 : (fun _ : Fin L => (1 : Fin 2) - 1) = s0 := funext fun _ => rfl
  change (circuitUbh L b h).mulVec ψ0 = γ0 • Pi.single (fun _ : Fin L => (1 : Fin 2) - 0) 1 at hU0
  change (circuitUbh L b h).mulVec ψ1 = γ1 • Pi.single (fun _ : Fin L => (1 : Fin 2) - 1) 1 at hU1
  rw [h10] at hU0; rw [h11] at hU1
  have hU2 : (circuitUbh L b h).mulVec ((circuitUbh L b h).mulVec ψ0) = (γ0 * γ1) • ψ0 := by
    rw [hU0, Matrix.mulVec_smul, hU1, smul_smul]
  have hexp_ZZ : ∀ (a : Fin 2),
      expectVal (Pi.single (fun _ : Fin L => a) 1) (bondAvg L (twoSiteKron pauliZ pauliZ)) = 1 := by
    intro a
    have hdiag : ∀ j : Fin L,
        expectVal (Pi.single (fun _ : Fin L => a) 1)
          (embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j)) = 1 := by
      intro j
      simp only [expectVal, innerProd, Matrix.mulVec, dotProduct, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_eq_single (fun _ : Fin L => a)]
      · simp only [ite_true, map_one, one_mul, embedTwoSite, twoSiteKron]
        fin_cases a <;> simp [pauliZ]
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [bondAvg, expectVal, innerProd, Matrix.smul_mulVec, Matrix.sum_mulVec,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpull : ∀ j : Fin L,
        ∑ s : Config L, (starRingEnd ℂ) (Pi.single (M := fun _ => ℂ) (fun _ : Fin L => a) (1 : ℂ) s) *
          (((1 / (L : ℝ) : ℝ) : ℂ) * (embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j)).mulVec
            (Pi.single (M := fun _ => ℂ) (fun _ : Fin L => a) (1 : ℂ)) s) = ((1 / (L : ℝ) : ℝ) : ℂ) := by
      intro j
      have := hdiag j
      simp only [expectVal, innerProd] at this
      calc ∑ s : Config L, (starRingEnd ℂ) (Pi.single (M := fun _ => ℂ) (fun _ : Fin L => a) (1 : ℂ) s) *
            (((1 / (L : ℝ) : ℝ) : ℂ) * (embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j)).mulVec
              (Pi.single (M := fun _ => ℂ) (fun _ : Fin L => a) (1 : ℂ)) s)
          = ((1 / (L : ℝ) : ℝ) : ℂ) * ∑ s : Config L, (starRingEnd ℂ) (Pi.single (M := fun _ => ℂ) (fun _ : Fin L => a) (1 : ℂ) s) *
              (embedTwoSite L (twoSiteKron pauliZ pauliZ) j (nextSite L j)).mulVec
                (Pi.single (M := fun _ => ℂ) (fun _ : Fin L => a) (1 : ℂ)) s := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        _ = ((1 / (L : ℝ) : ℝ) : ℂ) := by rw [this, mul_one]
    simp_rw [hpull, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL_ne : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    push_cast; field_simp [hL_ne]
  have havg : ((1 / 2 : ℂ) * (expectVal ψ0 (bondAvg L (twoSiteKron pauliZ pauliZ)) +
      expectVal ((circuitUbh L b h).mulVec ψ0) (bondAvg L (twoSiteKron pauliZ pauliZ)))) = 1 := by
    rw [hU0, expectVal_smul, hγ0, one_pow, Complex.ofReal_one, one_mul, hexp_ZZ 0, hexp_ZZ 1]; norm_num
  have hnext0 : nextSite L ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext; dsimp [nextSite]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨φ, hφ_e, hφ_b⟩ := exists_jointEigenvec_of_period_two (by omega : 0 < L)
    (circuitUbh L b h) (circuitUbh_unitary L b h) (shiftOp_comm_circuitUbh L b h).symm
    ψ0 hψ0_norm hS2 (γ0 * γ1) (by rw [norm_mul, hγ0, hγ1, mul_one]) hU2
    (twoSiteKron pauliZ pauliZ) 1 (by rw [havg]; norm_num)
  exact ⟨φ, hφ_e, by simpa [hnext0] using hφ_b⟩


end StrongETHCircuits.DimerScars
