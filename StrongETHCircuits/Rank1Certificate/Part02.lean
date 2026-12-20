import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder
import StrongETHCircuits.Rank1Certificate.Part01

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits
lemma omega_tau_eq_pair_rels (h : ℝ) (ω : InfChainState) (hinv : isTauShiftInvariant h ω) :
    let zY := ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 2) 1)
    let yZ := ω.toFun (Finsupp.single (pauliSite 0 2 + pauliSite 1 3) 1)
    let zX := ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 1) 1)
    let xZ := ω.toFun (Finsupp.single (pauliSite 0 1 + pauliSite 1 3) 1)
    let xY := ω.toFun (Finsupp.single (pauliSite 0 1 + pauliSite 1 2) 1)
    let yX := ω.toFun (Finsupp.single (pauliSite 0 2 + pauliSite 1 1) 1)
    ((Real.sin (2 * h) : ℂ) * (zX + xZ) + ((Real.cos (2 * h) : ℂ) - 1) * (zY + yZ) = 0) ∧
    ((Real.cos (2 * h) : ℂ) * (zX + xZ) - (Real.sin (2 * h) : ℂ) * (zY + yZ) = xY + yX) := by
  have hzy := hinv.1 (Finsupp.single (pauliSite 0 3 + pauliSite (0 + 1) 2) 1)
  rw [tauUhInf_ZY h 0] at hzy
  have hxy := hinv.1 (Finsupp.single (pauliSite 0 1 + pauliSite (0 + 1) 2) 1)
  rw [tauUhInf_XY h 0] at hxy
  have htau_yz : tauUhInf h (Finsupp.single (pauliSite 0 2 + pauliSite 1 3) 1) =
      Finsupp.single (pauliSite 1 1 + pauliSite 2 3) (Real.sin (2 * h) : ℂ) +
      Finsupp.single (pauliSite 1 2 + pauliSite 2 3) (Real.cos (2 * h) : ℂ) := by
    have hmul : Finsupp.single (pauliSite 0 2 + pauliSite 1 3) (1 : ℂ) =
        localMul (Finsupp.single (pauliSite 0 2) 1) (Finsupp.single (pauliSite 1 3) 1) := by
      rw [localMul_single]
      have hd := pauliStringMul_pair_disj (by omega : (0 : ℤ) ≠ 1) (a := 2) (b := 3) (by decide) (by decide)
      rw [hd.1, hd.2]; simp
    rw [hmul, tauUhInf_localMul, tauUhInf_Y, tauUhInf_Z]
    simp only [localMul_add_right, localMul_single, show (1 - 1 : ℤ) = 0 by omega,
      show (1 + 1 : ℤ) = 2 by omega, pauliStringMul_Z0_Z0aZ2]
    simp
  have htau_yx : tauUhInf h (Finsupp.single (pauliSite 0 2 + pauliSite 1 1) 1) =
      Finsupp.single (pauliSite 1 1 + pauliSite 2 3) (Real.cos (2 * h) : ℂ) +
      Finsupp.single (pauliSite 1 2 + pauliSite 2 3) (-(Real.sin (2 * h) : ℂ)) := by
    have hmul : Finsupp.single (pauliSite 0 2 + pauliSite 1 1) (1 : ℂ) =
        localMul (Finsupp.single (pauliSite 0 2) 1) (Finsupp.single (pauliSite 1 1) 1) := by
      rw [localMul_single]
      have hd := pauliStringMul_pair_disj (by omega : (0 : ℤ) ≠ 1) (a := 2) (b := 1) (by decide) (by decide)
      rw [hd.1, hd.2]; simp
    have htau_x1 : tauUhInf h (Finsupp.single (pauliSite 1 1) 1) =
        Finsupp.single (pauliSite 0 3 + pauliSite 1 1 + pauliSite 2 3) (-(Real.cos (2 * h) : ℂ)) +
        Finsupp.single (pauliSite 0 3 + pauliSite 1 2 + pauliSite 2 3) (Real.sin (2 * h) : ℂ) := by
      rw [tauUhInf_single_comp, applySiteChannel_singleton _ 1 (by decide), conjKbSite_pi_4]
      dsimp only
      rw [applyLinInf_single, one_smul, conjDPauli_inPlane 1 (Or.inl rfl), applyLinInf_single,
          applySiteChannel_triple _ (by omega : (1 - 1 : ℤ) < 1) (by omega : (1 : ℤ) < 1 + 1)
            (by decide) (by decide) (by decide)]
      simp only [conjFhSite, show (1 - 1 : ℤ) = 0 by omega, show (1 + 1 : ℤ) = 2 by omega,
        localMul_add_left, localMul_add_right, localMul_single]
      have hd1 := pauliStringMul_pair_disj (by omega : (0 : ℤ) ≠ 1) (a := 3) (b := 1) (by decide) (by decide)
      have hd2 := pauliStringMul_pair_disj (by omega : (0 : ℤ) ≠ 1) (a := 3) (b := 2) (by decide) (by decide)
      have hd3 : ∀ a : Fin 4, a ≠ 0 → pauliStringMul (pauliSite 0 3 + pauliSite 1 a) (pauliSite 2 3) =
          (1, pauliSite 0 3 + pauliSite 1 a + pauliSite 2 3) := fun a _ => by
        have hc := pauliStringMul_comm_disjoint (pauliSite 0 3 + pauliSite 1 a) (pauliSite 2 3) (by
          rw [pauliSite_support_eq 2 (by decide), Finset.disjoint_right]
          intro k hk1 hk2; rw [Finset.mem_singleton] at hk1; subst hk1
          rw [Finsupp.mem_support_iff, Finsupp.add_apply,
              pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 0), pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1)] at hk2
          simp at hk2)
        exact Prod.ext hc.1 hc.2
      rw [hd1.1, hd1.2, hd2.1, hd2.2]
      simp [hd3 1 (by decide), hd3 2 (by decide), smul_add]
    rw [hmul, tauUhInf_localMul, tauUhInf_Y, htau_x1]
    simp only [localMul_add_right, localMul_single, pauliStringMul_Z0_Z0aZ2]
    simp
  have hyz := hinv.1 (Finsupp.single (pauliSite 0 2 + pauliSite 1 3) 1)
  have hyx := hinv.1 (Finsupp.single (pauliSite 0 2 + pauliSite 1 1) 1)
  rw [htau_yz] at hyz
  rw [htau_yx] at hyx
  simp only [map_add,
    show Finsupp.single (pauliSite (0 - 1) 3 + pauliSite 0 1) (Real.sin (2 * h) : ℂ) =
      (Real.sin (2 * h) : ℂ) • Finsupp.single (pauliSite (-1) 3 + pauliSite (-1 + 1) 1) 1 by simp,
    show Finsupp.single (pauliSite (0 - 1) 3 + pauliSite 0 2) (Real.cos (2 * h) : ℂ) =
      (Real.cos (2 * h) : ℂ) • Finsupp.single (pauliSite (-1) 3 + pauliSite (-1 + 1) 2) 1 by simp,
    map_smul, smul_eq_mul, omega_shift_pair ω hinv.2] at hzy
  simp only [map_add,
    show Finsupp.single (pauliSite (0 - 1) 3 + pauliSite 0 1) (Real.cos (2 * h) : ℂ) =
      (Real.cos (2 * h) : ℂ) • Finsupp.single (pauliSite (-1) 3 + pauliSite (-1 + 1) 1) 1 by simp,
    show Finsupp.single (pauliSite (0 - 1) 3 + pauliSite 0 2) (-(Real.sin (2 * h) : ℂ)) =
      (-(Real.sin (2 * h) : ℂ)) • Finsupp.single (pauliSite (-1) 3 + pauliSite (-1 + 1) 2) 1 by simp,
    map_smul, smul_eq_mul, omega_shift_pair ω hinv.2] at hxy
  simp only [map_add,
    show Finsupp.single (pauliSite 1 1 + pauliSite 2 3) (Real.sin (2 * h) : ℂ) =
      (Real.sin (2 * h) : ℂ) • Finsupp.single (pauliSite 1 1 + pauliSite (1 + 1) 3) 1 by simp,
    show Finsupp.single (pauliSite 1 2 + pauliSite 2 3) (Real.cos (2 * h) : ℂ) =
      (Real.cos (2 * h) : ℂ) • Finsupp.single (pauliSite 1 2 + pauliSite (1 + 1) 3) 1 by simp,
    map_smul, smul_eq_mul, omega_shift_pair ω hinv.2] at hyz
  simp only [map_add,
    show Finsupp.single (pauliSite 1 1 + pauliSite 2 3) (Real.cos (2 * h) : ℂ) =
      (Real.cos (2 * h) : ℂ) • Finsupp.single (pauliSite 1 1 + pauliSite (1 + 1) 3) 1 by simp,
    show Finsupp.single (pauliSite 1 2 + pauliSite 2 3) (-(Real.sin (2 * h) : ℂ)) =
      (-(Real.sin (2 * h) : ℂ)) • Finsupp.single (pauliSite 1 2 + pauliSite (1 + 1) 3) 1 by simp,
    map_smul, smul_eq_mul, omega_shift_pair ω hinv.2] at hyx
  exact ⟨by linear_combination hzy + hyz, by linear_combination hxy + hyx⟩

lemma omega_null_N5_N6 (h : ℝ) (hs : Real.sin h ≠ 0) (ω : InfChainState)
    (hinv : isTauShiftInvariant h ω) :
    ((Real.sin h : ℂ) *
        (ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 2) 1) +
         ω.toFun (Finsupp.single (pauliSite 0 2 + pauliSite 1 3) 1)) -
      (Real.cos h : ℂ) *
        (ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 1) 1) +
         ω.toFun (Finsupp.single (pauliSite 0 1 + pauliSite 1 3) 1)) = 0) ∧
    ((ω.toFun (Finsupp.single (pauliSite 0 1 + pauliSite 1 2) 1) +
      ω.toFun (Finsupp.single (pauliSite 0 2 + pauliSite 1 1) 1)) +
     (ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 1) 1) +
      ω.toFun (Finsupp.single (pauliSite 0 1 + pauliSite 1 3) 1)) = 0) := by
  obtain ⟨hA, hB⟩ := omega_tau_eq_pair_rels h ω hinv
  have htrig : (Real.sin (2 * h) : ℂ) = 2 * (Real.sin h : ℂ) * (Real.cos h : ℂ) := by
    norm_cast; exact Real.sin_two_mul h
  have htrig2 : (Real.cos (2 * h) : ℂ) - 1 = -2 * (Real.sin h : ℂ) ^ 2 := by
    have hr : Real.cos (2 * h) - 1 = -2 * Real.sin h ^ 2 := by
      rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq h]
    exact_mod_cast hr
  have hsq : (Real.sin (2 * h) : ℂ) ^ 2 + (Real.cos (2 * h) : ℂ) ^ 2 = 1 := by
    norm_cast; exact Real.sin_sq_add_cos_sq (2 * h)
  have hsin_c : (Real.sin h : ℂ) ≠ 0 := by exact_mod_cast hs
  constructor
  · have hfact : -2 * (Real.sin h : ℂ) *
        ((Real.sin h : ℂ) *
          (ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 2) 1) +
           ω.toFun (Finsupp.single (pauliSite 0 2 + pauliSite 1 3) 1)) -
         (Real.cos h : ℂ) *
          (ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 1) 1) +
           ω.toFun (Finsupp.single (pauliSite 0 1 + pauliSite 1 3) 1))) = 0 := by
      rw [htrig, htrig2] at hA; linear_combination hA
    exact (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero (by norm_num) hsin_c)
  · have hC : ((Real.cos (2 * h) : ℂ) - 1) *
        ((ω.toFun (Finsupp.single (pauliSite 0 1 + pauliSite 1 2) 1) +
          ω.toFun (Finsupp.single (pauliSite 0 2 + pauliSite 1 1) 1)) +
         (ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 1) 1) +
          ω.toFun (Finsupp.single (pauliSite 0 1 + pauliSite 1 3) 1))) = 0 := by
      linear_combination -((Real.cos (2 * h) : ℂ) - 1) * hB - (Real.sin (2 * h) : ℂ) * hA +
        (ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 1) 1) +
         ω.toFun (Finsupp.single (pauliSite 0 1 + pauliSite 1 3) 1)) * hsq
    rw [htrig2] at hC
    exact (mul_eq_zero.mp hC).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin_c))

/-! ## 3. Rotated Two-Site Pauli Representation `(D₁, E₁, X)` -/

noncomputable def rotPauli1 (j : ℤ) : Fin 4 → LocalOpInf
  | 0 => Finsupp.single 0 1
  | 1 => (((1 / Real.sqrt 2 : ℝ) : ℂ)) •
      (Finsupp.single (pauliSite j 2) 1 + Finsupp.single (pauliSite j 3) 1)
  | 2 => Finsupp.single (pauliSite j 1) 1
  | 3 => (((1 / Real.sqrt 2 : ℝ) : ℂ)) •
      (Finsupp.single (pauliSite j 2) 1 - Finsupp.single (pauliSite j 3) 1)

lemma rotPauli1_hermitian (j : ℤ) (a : Fin 4) :
    localStar (rotPauli1 j a) = rotPauli1 j a := by
  fin_cases a <;> simp [rotPauli1, localStar_smul, localStar_add, localStar_sub, localStar_single]

lemma rotPauli1_mul (j : ℤ) (a b : Fin 4) :
    localMul (rotPauli1 j a) (rotPauli1 j b) =
      pauliMulPhase a b • rotPauli1 j (pauliMulIdx a b) := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsq2 : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 * 2 = 1 := by rw [hsq]; norm_num
  fin_cases a <;> fin_cases b <;>
    simp only [rotPauli1, pauliMulPhase, pauliMulIdx,
      localMul_smul_left, localMul_smul_right, localMul_add_left, localMul_add_right,
      localMul_sub_left, localMul_sub_right, localMul_one_left, localMul_one_right,
      localMul_site_single, pauliSite_zero, smul_add, smul_sub, smul_smul, one_smul]
  all_goals
    ext p; simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, one_div]
    try split_ifs <;>
      (first | ring1
             | linear_combination hsq2
             | linear_combination Complex.I * hsq2
             | linear_combination -Complex.I * hsq2)

lemma rotPauli1_comm (a b : Fin 4) :
    localMul (rotPauli1 0 a) (rotPauli1 1 b) = localMul (rotPauli1 1 b) (rotPauli1 0 a) := by
  have hc : ∀ (x y : Fin 4),
      localMul (Finsupp.single (pauliSite 0 x) 1) (Finsupp.single (pauliSite 1 y) 1) =
      localMul (Finsupp.single (pauliSite 1 y) 1) (Finsupp.single (pauliSite 0 x) 1) := by
    intro x y
    rw [localMul_single, localMul_single]
    by_cases hx : x = 0
    · subst hx; simp [pauliSite, pauliStringMul_zero_left, pauliStringMul_zero_right]
    · by_cases hy : y = 0
      · subst hy; simp [pauliSite, pauliStringMul_zero_left, pauliStringMul_zero_right]
      · have h1 := pauliStringMul_pair_disj (by omega : (0 : ℤ) ≠ 1) hx hy
        have h2 := pauliStringMul_pair_disj (by omega : (1 : ℤ) ≠ 0) hy hx
        rw [h1.1, h1.2, h2.1, h2.2, add_comm]
  fin_cases a <;> fin_cases b <;>
    simp only [rotPauli1, localMul_smul_left, localMul_smul_right, localMul_add_left,
      localMul_add_right, localMul_sub_left, localMul_sub_right, localMul_one_left,
      localMul_one_right, hc, smul_add, smul_sub] <;> abel

noncomputable def rotPauli2 (a b : Fin 4) : LocalOpInf :=
  localMul (rotPauli1 0 a) (rotPauli1 1 b)

lemma rotPauli2_hermitian (a b : Fin 4) :
    localStar (rotPauli2 a b) = rotPauli2 a b := by
  rw [rotPauli2, localStar_localMul, rotPauli1_hermitian, rotPauli1_hermitian, rotPauli1_comm]

lemma rotPauli2_mul (a₁ b₁ a₂ b₂ : Fin 4) :
    localMul (rotPauli2 a₁ b₁) (rotPauli2 a₂ b₂) =
      (pauliMulPhase a₁ a₂ * pauliMulPhase b₁ b₂) •
        rotPauli2 (pauliMulIdx a₁ a₂) (pauliMulIdx b₁ b₂) := by
  unfold rotPauli2
  rw [localMul_assoc, ← localMul_assoc (rotPauli1 1 b₁), ← rotPauli1_comm a₂ b₁,
      localMul_assoc (rotPauli1 0 a₂), ← localMul_assoc (rotPauli1 0 a₁),
      rotPauli1_mul, rotPauli1_mul, localMul_smul_left, localMul_smul_right, smul_smul]

noncomputable def twoSiteMatMul (a b : Fin 4) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => pauliMat a i.1 j.1 * pauliMat b i.2 j.2

lemma twoSiteMatMul_hermitian (a b : Fin 4) :
    (twoSiteMatMul a b)ᴴ = twoSiteMatMul a b := by
  ext i j
  change star (pauliMat a j.1 i.1 * pauliMat b j.2 i.2) = pauliMat a i.1 j.1 * pauliMat b i.2 j.2
  rw [star_mul']
  have ha : star (pauliMat a j.1 i.1) = pauliMat a i.1 j.1 :=
    congrFun (congrFun (pauliMat_hermitian a).eq i.1) j.1
  have hb : star (pauliMat b j.2 i.2) = pauliMat b i.2 j.2 :=
    congrFun (congrFun (pauliMat_hermitian b).eq i.2) j.2
  rw [ha, hb, mul_comm]

lemma twoSiteMatMul_mul (a₁ b₁ a₂ b₂ : Fin 4) :
    twoSiteMatMul a₁ b₁ * twoSiteMatMul a₂ b₂ =
      (pauliMulPhase a₁ a₂ * pauliMulPhase b₁ b₂) •
        twoSiteMatMul (pauliMulIdx a₁ a₂) (pauliMulIdx b₁ b₂) := by
  ext i j
  simp only [Matrix.mul_apply, twoSiteMatMul, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  have h1 := congrFun (congrFun (pauliMat_mul a₁ a₂) i.1) j.1
  have h2 := congrFun (congrFun (pauliMat_mul b₁ b₂) i.2) j.2
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
  calc ∑ x : Fin 2, ∑ y : Fin 2,
        pauliMat a₁ i.1 x * pauliMat b₁ i.2 y * (pauliMat a₂ x j.1 * pauliMat b₂ y j.2)
      = (∑ x : Fin 2, pauliMat a₁ i.1 x * pauliMat a₂ x j.1) *
        (∑ y : Fin 2, pauliMat b₁ i.2 y * pauliMat b₂ y j.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
    _ = pauliMulPhase a₁ a₂ * pauliMat (pauliMulIdx a₁ a₂) i.1 j.1 *
        (pauliMulPhase b₁ b₂ * pauliMat (pauliMulIdx b₁ b₂) i.2 j.2) := by rw [h1, h2]
    _ = pauliMulPhase a₁ a₂ * pauliMulPhase b₁ b₂ *
        (pauliMat (pauliMulIdx a₁ a₂) i.1 j.1 * pauliMat (pauliMulIdx b₁ b₂) i.2 j.2) := by ring

noncomputable def pauliCoeff2 (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a b : Fin 4) : ℂ :=
  (∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, twoSiteMatMul a b i j * M j i) / 4

lemma pauli_expand_1 (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (∑ a : Fin 4, (∑ u : Fin 2, ∑ v : Fin 2, pauliMat a u v * X v u) * pauliMat a i j) =
      2 * X i j := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliI, pauliX, pauliY, pauliZ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma pauli_expand_2 (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    M = ∑ a : Fin 4, ∑ b : Fin 4, pauliCoeff2 M a b • twoSiteMatMul a b := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliCoeff2, twoSiteMatMul,
    Fintype.sum_prod_type]
  have hstep :
      ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ u1 : Fin 2, ∑ u2 : Fin 2, ∑ v1 : Fin 2, ∑ v2 : Fin 2,
          pauliMat a u1 v1 * pauliMat b u2 v2 * M (v1, v2) (u1, u2)) / 4 *
          (pauliMat a i1 j1 * pauliMat b i2 j2) =
      (∑ a : Fin 4, (∑ u1 : Fin 2, ∑ v1 : Fin 2,
        pauliMat a u1 v1 * (∑ b : Fin 4, (∑ u2 : Fin 2, ∑ v2 : Fin 2,
          pauliMat b u2 v2 * M (v1, v2) (u1, u2)) * pauliMat b i2 j2)) * pauliMat a i1 j1) / 4 := by
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ b : Fin 4, ∑ u1 : Fin 2, ∑ u2 : Fin 2, ∑ v1 : Fin 2, ∑ v2 : Fin 2,
            pauliMat a u1 v1 * pauliMat b u2 v2 * M (v1, v2) (u1, u2) * (4 : ℂ)⁻¹ * (pauliMat a i1 j1 * pauliMat b i2 j2)
        = ∑ u1 : Fin 2, ∑ b : Fin 4, ∑ u2 : Fin 2, ∑ v1 : Fin 2, ∑ v2 : Fin 2,
            pauliMat a u1 v1 * pauliMat b u2 v2 * M (v1, v2) (u1, u2) * (4 : ℂ)⁻¹ * (pauliMat a i1 j1 * pauliMat b i2 j2) :=
          Finset.sum_comm
      _ = ∑ u1 : Fin 2, ∑ b : Fin 4, ∑ v1 : Fin 2, ∑ u2 : Fin 2, ∑ v2 : Fin 2,
            pauliMat a u1 v1 * pauliMat b u2 v2 * M (v1, v2) (u1, u2) * (4 : ℂ)⁻¹ * (pauliMat a i1 j1 * pauliMat b i2 j2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u1 : Fin 2, ∑ v1 : Fin 2, ∑ b : Fin 4, ∑ u2 : Fin 2, ∑ v2 : Fin 2,
            pauliMat a u1 v1 * pauliMat b u2 v2 * M (v1, v2) (u1, u2) * (4 : ℂ)⁻¹ * (pauliMat a i1 j1 * pauliMat b i2 j2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
  rw [hstep]
  have hinner : ∀ u1 v1 : Fin 2,
      (∑ b : Fin 4, (∑ u2 : Fin 2, ∑ v2 : Fin 2, pauliMat b u2 v2 * M (v1, v2) (u1, u2)) * pauliMat b i2 j2) =
      2 * M (v1, i2) (u1, j2) := fun u1 v1 =>
    pauli_expand_1 (fun u2 v2 => M (v1, u2) (u1, v2)) i2 j2
  simp_rw [hinner]
  have hcol' :
      ∑ a : Fin 4, (∑ u1 : Fin 2, ∑ v1 : Fin 2, pauliMat a u1 v1 * (2 * M (v1, i2) (u1, j2))) * pauliMat a i1 j1 =
      2 * (2 * M (i1, i2) (j1, j2)) :=
    pauli_expand_1 (fun u1 v1 => 2 * M (u1, i2) (v1, j2)) i1 j1
  rw [hcol']; ring

lemma pauli_ortho_1 (a a' : Fin 4) :
    (∑ i : Fin 2, ∑ j : Fin 2, pauliMat a i j * pauliMat a' j i) = if a = a' then 2 else 0 := by
  fin_cases a <;> fin_cases a' <;>
    simp [Fin.sum_univ_two, pauliMat, pauliI, pauliX, pauliY, pauliZ] <;> norm_num

lemma pauliCoeff2_linear_unique (c : Fin 4 → Fin 4 → ℂ) (a b : Fin 4) :
    pauliCoeff2 (∑ a' : Fin 4, ∑ b' : Fin 4, c a' b' • twoSiteMatMul a' b') a b = c a b := by
  unfold pauliCoeff2
  have htr : ∀ a' b' : Fin 4,
      (∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, twoSiteMatMul a b i j * twoSiteMatMul a' b' j i) =
      if a = a' ∧ b = b' then 4 else 0 := fun a' b' => by
    simp only [twoSiteMatMul, Fintype.sum_prod_type]
    have hprod :
        ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
          pauliMat a i1 j1 * pauliMat b i2 j2 * (pauliMat a' j1 i1 * pauliMat b' j2 i2) =
        (∑ i1 : Fin 2, ∑ j1 : Fin 2, pauliMat a i1 j1 * pauliMat a' j1 i1) *
        (∑ i2 : Fin 2, ∑ j2 : Fin 2, pauliMat b i2 j2 * pauliMat b' j2 i2) := by
      calc ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
              pauliMat a i1 j1 * pauliMat b i2 j2 * (pauliMat a' j1 i1 * pauliMat b' j2 i2)
          = ∑ i1 : Fin 2, ∑ j1 : Fin 2, ∑ i2 : Fin 2, ∑ j2 : Fin 2,
              (pauliMat a i1 j1 * pauliMat a' j1 i1) * (pauliMat b i2 j2 * pauliMat b' j2 i2) := by
            refine Finset.sum_congr rfl fun i1 _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun i2 _ =>
              Finset.sum_congr rfl fun j2 _ => by ring
        _ = (∑ i1 : Fin 2, ∑ j1 : Fin 2, pauliMat a i1 j1 * pauliMat a' j1 i1) *
            (∑ i2 : Fin 2, ∑ j2 : Fin 2, pauliMat b i2 j2 * pauliMat b' j2 i2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i1 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i2 _ => ?_
            rw [Finset.mul_sum]
    rw [hprod, pauli_ortho_1, pauli_ortho_1]
    split_ifs <;> simp_all; norm_num
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  calc (∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, ∑ a' : Fin 4, ∑ b' : Fin 4,
          twoSiteMatMul a b i j * (c a' b' * twoSiteMatMul a' b' j i)) / 4
      = (∑ a' : Fin 4, ∑ b' : Fin 4, c a' b' *
          ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, twoSiteMatMul a b i j * twoSiteMatMul a' b' j i) / 4 := by
        congr 1
        simp only [Finset.mul_sum]
        calc ∑ i, ∑ j, ∑ a', ∑ b', twoSiteMatMul a b i j * (c a' b' * twoSiteMatMul a' b' j i)
            = ∑ i, ∑ a', ∑ j, ∑ b', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a', ∑ i, ∑ j, ∑ b', _ := Finset.sum_comm
          _ = ∑ a', ∑ i, ∑ b', ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a', ∑ b', ∑ i, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = c a b := by
        simp_rw [htr]
        simp [mul_ite, mul_zero, ite_and, Finset.sum_ite_eq]

noncomputable def rotTwoSiteOp (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : LocalOpInf :=
  ∑ a : Fin 4, ∑ b : Fin 4, pauliCoeff2 M a b • rotPauli2 a b

lemma rotTwoSiteOp_star (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    localStar (rotTwoSiteOp M) = rotTwoSiteOp Mᴴ := by
  have hcoeff : ∀ a b : Fin 4, conj (pauliCoeff2 M a b) = pauliCoeff2 Mᴴ a b := fun a b => by
    simp only [pauliCoeff2, Matrix.conjTranspose_apply, map_div₀, map_sum, map_mul, map_ofNat]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hH : star (twoSiteMatMul a b j i) = twoSiteMatMul a b i j := by
      have h := congrFun (congrFun (twoSiteMatMul_hermitian a b) i) j
      simpa [Matrix.conjTranspose_apply] using h
    change star (twoSiteMatMul a b j i) * star (M i j) = twoSiteMatMul a b i j * star (M i j)
    rw [hH]
  unfold rotTwoSiteOp
  rw [localStar_sum']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [localStar_sum']
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [localStar_smul, rotPauli2_hermitian, hcoeff]

lemma rotTwoSiteOp_mul (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    rotTwoSiteOp (M * N) = localMul (rotTwoSiteOp M) (rotTwoSiteOp N) := by
  have hsum_single : ∀ (a₁ b₁ a₂ b₂ : Fin 4),
      rotTwoSiteOp (twoSiteMatMul a₁ b₁ * twoSiteMatMul a₂ b₂) =
      localMul (rotPauli2 a₁ b₁) (rotPauli2 a₂ b₂) := fun a₁ b₁ a₂ b₂ => by
    rw [twoSiteMatMul_mul, rotPauli2_mul]
    unfold rotTwoSiteOp
    have hpc : ∀ a b : Fin 4,
        pauliCoeff2 ((pauliMulPhase a₁ a₂ * pauliMulPhase b₁ b₂) •
          twoSiteMatMul (pauliMulIdx a₁ a₂) (pauliMulIdx b₁ b₂)) a b =
        if a = pauliMulIdx a₁ a₂ ∧ b = pauliMulIdx b₁ b₂
        then pauliMulPhase a₁ a₂ * pauliMulPhase b₁ b₂ else 0 := fun a b => by
      have heq : (pauliMulPhase a₁ a₂ * pauliMulPhase b₁ b₂) •
          twoSiteMatMul (pauliMulIdx a₁ a₂) (pauliMulIdx b₁ b₂) =
          ∑ a' : Fin 4, ∑ b' : Fin 4,
            (if a' = pauliMulIdx a₁ a₂ ∧ b' = pauliMulIdx b₁ b₂
             then pauliMulPhase a₁ a₂ * pauliMulPhase b₁ b₂ else 0) • twoSiteMatMul a' b' := by
        simp [ite_and, ite_smul]
      rw [heq, pauliCoeff2_linear_unique]
    simp_rw [hpc, ite_and, ite_smul, zero_smul]
    simp [Finset.sum_ite_eq']
  have hadd : ∀ X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      rotTwoSiteOp (X + Y) = rotTwoSiteOp X + rotTwoSiteOp Y := fun X Y => by
    unfold rotTwoSiteOp
    simp only [pauliCoeff2, Matrix.add_apply, mul_add, Finset.sum_add_distrib, add_div, add_smul]
  have hsmul : ∀ (c : ℂ) (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      rotTwoSiteOp (c • X) = c • rotTwoSiteOp X := fun c X => by
    unfold rotTwoSiteOp
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [pauliCoeff2, Matrix.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    rw [show ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, twoSiteMatMul a b i j * (c * X j i) =
        c * ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, twoSiteMatMul a b i j * X j i by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  have hsum_op : ∀ (s : Finset (Fin 4)) (f : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      rotTwoSiteOp (∑ i ∈ s, f i) = ∑ i ∈ s, rotTwoSiteOp (f i) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, rotTwoSiteOp, pauliCoeff2, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_div, zero_smul]
    | insert x t hx ih => rw [Finset.sum_insert hx, hadd, ih, Finset.sum_insert hx]
  have hlinM := pauli_expand_2 M
  have hlinN := pauli_expand_2 N
  have hmul_sum_l : ∀ (A : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      (∑ i, A i) * B = ∑ i, A i * B := fun A B => Finset.sum_mul _ A B
  have hmul_sum_r : ∀ (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (B : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      A * (∑ i, B i) = ∑ i, A * B i := fun A B => Finset.mul_sum _ B A
  calc rotTwoSiteOp (M * N)
      = rotTwoSiteOp ((∑ a₁, ∑ b₁, pauliCoeff2 M a₁ b₁ • twoSiteMatMul a₁ b₁) *
          (∑ a₂, ∑ b₂, pauliCoeff2 N a₂ b₂ • twoSiteMatMul a₂ b₂)) := by rw [← hlinM, ← hlinN]
    _ = ∑ a₁, ∑ b₁, ∑ a₂, ∑ b₂,
          (pauliCoeff2 M a₁ b₁ * pauliCoeff2 N a₂ b₂) •
            localMul (rotPauli2 a₁ b₁) (rotPauli2 a₂ b₂) := by
        rw [hmul_sum_l, hsum_op]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [hmul_sum_l, hsum_op]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [hmul_sum_r, hsum_op]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [hmul_sum_r, hsum_op]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsmul, hsum_single]
    _ = localMul (rotTwoSiteOp M) (rotTwoSiteOp N) := by
        unfold rotTwoSiteOp
        rw [localMul_sum_left']
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [localMul_sum_left']
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [localMul_sum_right']
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [localMul_sum_right']
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [localMul_smul_left, localMul_smul_right, smul_smul]

lemma omega_rotTwoSiteOp_rank1_nonneg (ω : InfChainState) (φ : Fin 2 × Fin 2 → ℂ) :
    0 ≤ (ω.toFun (rotTwoSiteOp (fun i j => φ i * conj (φ j)))).re := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun i j => if i = (0, 0) then conj (φ j) else 0
  have hAA : Aᴴ * A = fun i j => φ i * conj (φ j) := by
    ext i j
    change ∑ k : Fin 2 × Fin 2, star (A k i) * A k j = φ i * conj (φ j)
    simp [A]
  have hpos := (ω.pos (rotTwoSiteOp A)).1
  rwa [rotTwoSiteOp_star, ← rotTwoSiteOp_mul, hAA] at hpos

/-! ## 4. Main Theorem: `thm_rank1_bound` -/

lemma localMul_self_proj_idem (A : LocalOpInf) (sg : ℝ) (hsg2 : (sg : ℂ) ^ 2 = 1)
    (hH : localStar A = A) (hA2 : localMul A A = Finsupp.single 0 1) :
    localMul (localStar (Finsupp.single 0 1 + (sg : ℂ) • A))
             (Finsupp.single 0 1 + (sg : ℂ) • A) =
      (2 : ℂ) • (Finsupp.single 0 1 + (sg : ℂ) • A) := by
  rw [localStar_add, localStar_one, localStar_smul, hH, Complex.conj_ofReal,
      localMul_add_left, localMul_add_right, localMul_add_right,
      localMul_one_left, localMul_one_right, localMul_smul_left, localMul_smul_right,
      localMul_smul_right, localMul_one_left, smul_smul, hA2,
      show (sg : ℂ) * (sg : ℂ) = 1 by rw [← sq, hsg2], one_smul]
  rw [show (2 : ℂ) • (Finsupp.single (0 : PauliStringInf) 1 + (sg : ℂ) • A) =
    (Finsupp.single 0 1 + (sg : ℂ) • A) + (Finsupp.single 0 1 + (sg : ℂ) • A) by module]
  abel

lemma omega_pair_proj_nonneg (ω : InfChainState) (A B : LocalOpInf) (sg : ℝ)
    (hsg2 : (sg : ℂ) ^ 2 = 1)
    (hAH : localStar A = A) (hBH : localStar B = B)
    (hA2 : localMul A A = Finsupp.single 0 1) (hB2 : localMul B B = Finsupp.single 0 1)
    (hcomm : localMul B A = localMul A B) :
    0 ≤ (ω.toFun (localMul (Finsupp.single 0 1 + (sg : ℂ) • A)
                           (Finsupp.single 0 1 + (sg : ℂ) • B))).re := by
  let PA := Finsupp.single (0 : PauliStringInf) (1 : ℂ) + (sg : ℂ) • A
  let PB := Finsupp.single (0 : PauliStringInf) (1 : ℂ) + (sg : ℂ) • B
  let P := (1 / 2 : ℂ) • localMul PA PB
  have hstarA : localStar PA = PA := by
    rw [show PA = Finsupp.single 0 1 + (sg : ℂ) • A from rfl,
        localStar_add, localStar_one, localStar_smul, Complex.conj_ofReal, hAH]
  have hstarB : localStar PB = PB := by
    rw [show PB = Finsupp.single 0 1 + (sg : ℂ) • B from rfl,
        localStar_add, localStar_one, localStar_smul, Complex.conj_ofReal, hBH]
  have hcommP : localMul PB PA = localMul PA PB := by
    simp only [PA, PB, localMul_add_left, localMul_add_right, localMul_one_left,
      localMul_one_right, localMul_smul_left, localMul_smul_right, hcomm, smul_add]
    abel
  have hPA2 : localMul PA PA = (2 : ℂ) • PA := by
    have h := localMul_self_proj_idem A sg hsg2 hAH hA2
    change localMul (localStar PA) PA = (2 : ℂ) • PA at h
    rwa [hstarA] at h
  have hPB2 : localMul PB PB = (2 : ℂ) • PB := by
    have h := localMul_self_proj_idem B sg hsg2 hBH hB2
    change localMul (localStar PB) PB = (2 : ℂ) • PB at h
    rwa [hstarB] at h
  have hidem : localMul (localStar P) P = localMul PA PB := by
    have hstep : localMul (localMul PB PA) (localMul PA PB) = (4 : ℂ) • localMul PA PB := by
      rw [localMul_assoc, ← localMul_assoc PA PA PB, hPA2, localMul_smul_left,
          localMul_smul_right, ← localMul_assoc PB PA PB, hcommP,
          localMul_assoc PA PB PB, hPB2, localMul_smul_right, smul_smul]
      norm_num
    simp only [P, localStar_smul, localStar_localMul, hstarA, hstarB,
      localMul_smul_left, localMul_smul_right, smul_smul, hstep]
    have : (1 / 2 : ℂ) * (conj (1 / 2 : ℂ) * 4) = 1 := by simp [map_inv₀, map_ofNat]; norm_num
    rw [this, one_smul]
  have hpos := (ω.pos P).1
  rwa [hidem] at hpos

lemma rank1_case_sin_zero (h : ℝ) (_hs : Real.sin h = 0) (ω : InfChainState)
    (hinv : isTauShiftInvariant h ω) :
    ‖ω.toFun pauliZ0‖ ≤ 1 / 2 := by
  have hZ1 : ω.toFun (Finsupp.single (pauliSite 1 3) 1) = ω.toFun pauliZ0 :=
    omega_shift_site ω hinv.2 3 1
  have hZZ : ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 3) 1) = 0 :=
    omega_Z0Z1_eq_zero h ω hinv
  have hZ_im : (ω.toFun pauliZ0).im = 0 :=
    state_real_of_hermitian ω (pauli_single_hermitian (pauliSite 0 3))
  have hbound : ∀ sg : ℝ, sg = 1 ∨ sg = -1 → -sg * (ω.toFun pauliZ0).re ≤ 1 / 2 := by
    intro sg hsg
    have hsg2 : (sg : ℂ) ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
    have hcomm : localMul (Finsupp.single (pauliSite 1 3) (1 : ℂ)) pauliZ0 =
        localMul pauliZ0 (Finsupp.single (pauliSite 1 3) 1) := by
      rw [show pauliZ0 = Finsupp.single (pauliSite 0 3) 1 from rfl, localMul_single, localMul_single]
      have hd1 := pauliStringMul_pair_disj (by omega : (0 : ℤ) ≠ 1) (a := 3) (b := 3) (by decide) (by decide)
      have hd2 := pauliStringMul_pair_disj (by omega : (1 : ℤ) ≠ 0) (a := 3) (b := 3) (by decide) (by decide)
      rw [hd1.1, hd1.2, hd2.1, hd2.2, add_comm]
    have hpos := omega_pair_proj_nonneg ω pauliZ0 (Finsupp.single (pauliSite 1 3) 1) sg hsg2
      (pauli_single_hermitian _) (pauli_single_hermitian _)
      (pauli_single_sq _) (pauli_single_sq _) hcomm
    have hZ0Z1 : localMul pauliZ0 (Finsupp.single (pauliSite 1 3) 1) =
        Finsupp.single (pauliSite 0 3 + pauliSite 1 3) 1 := by
      rw [show pauliZ0 = Finsupp.single (pauliSite 0 3) 1 from rfl, localMul_single]
      have hd := pauliStringMul_pair_disj (by omega : (0 : ℤ) ≠ 1) (a := 3) (b := 3) (by decide) (by decide)
      rw [hd.1, hd.2]; simp
    have hev : ω.toFun (localMul (Finsupp.single 0 1 + (sg : ℂ) • pauliZ0)
        (Finsupp.single 0 1 + (sg : ℂ) • Finsupp.single (pauliSite 1 3) 1)) =
        1 + 2 * (sg : ℂ) * ω.toFun pauliZ0 := by
      simp only [localMul_add_left, localMul_add_right, localMul_one_left, localMul_one_right,
        localMul_smul_left, localMul_smul_right, hZ0Z1,
        map_add, map_smul, ω.map_one, hZ1, hZZ, smul_eq_mul, mul_zero]
      ring
    rw [hev] at hpos
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero] at hpos
    linarith
  have h1 := hbound (-1) (Or.inr rfl)
  have h2 := hbound 1 (Or.inl rfl)
  have hnorm : ‖ω.toFun pauliZ0‖ = |(ω.toFun pauliZ0).re| := by
    have : ω.toFun pauliZ0 = ((ω.toFun pauliZ0).re : ℂ) :=
      Complex.ext rfl (by simp [hZ_im])
    calc ‖ω.toFun pauliZ0‖ = ‖((ω.toFun pauliZ0).re : ℂ)‖ := congrArg norm this
      _ = |(ω.toFun pauliZ0).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, abs_le]
  exact ⟨by linarith, by linarith⟩


end StrongETHCircuits
