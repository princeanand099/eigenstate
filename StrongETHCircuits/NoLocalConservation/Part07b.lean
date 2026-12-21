import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part06

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section AlphaOp

lemma lem_star_base (b h : ℝ) (hs : Real.sin (2 * b) ≠ 0) (hsh : Real.sin (2 * h) ≠ 0)
    (wx wy : ℝ) (hw : wx ^ 2 + wy ^ 2 = 1) (μ : ℂ) (hμ : ‖μ‖ = 1)
    (A : LocalOpInf) (hA_unit : IsUnitaryOp A) (hA_supp : SupportInInterval A 1 (1 : ℕ))
    (hstar : conjD (localMul (localMul (pauliOp 0 3) (conjM b h A)) (eOp h ((1 : ℕ) + 1))) =
      μ • localMul (localMul (wOp wx wy 1) (shiftOpInf 1 A)) (pauliOp ((1 : ℕ) + 2) 3))
    (hM_inPlane : ∀ p ∈ (conjM b h A).support, isInPlane (p 1) = true)
    (hAuA : localMul (localMul A (uOp b 1)) (localStar A) = -uOp b 1) :
    False := by
  have hM_supp : SupportInInterval (conjM b h A) 1 1 := conjM_supportInInterval b h hA_supp
  let c1 : ℂ := (conjM b h A) (pauliSite 1 1)
  let c2 : ℂ := (conjM b h A) (pauliSite 1 2)
  have hM_eq : conjM b h A = c1 • pauliOp 1 1 + c2 • pauliOp 1 2 := by
    ext q
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, pauliOp,
      Finsupp.single_apply, c1, c2]
    by_cases h1 : q = pauliSite 1 1
    · subst h1
      have hne : pauliSite 1 1 ≠ pauliSite 1 2 := fun h' =>
        (by decide : (1 : Fin 4) ≠ 2) (by simpa [pauliSite_apply_same] using congrArg (fun f => f 1) h')
      simp [hne.symm]
    · by_cases h2 : q = pauliSite 1 2
      · subst h2; simp [Ne.symm h1]
      · simp only [Ne.symm h1, Ne.symm h2, ite_false, mul_zero, zero_add]
        by_contra hne0
        have hmem : q ∈ (conjM b h A).support := Finsupp.mem_support_iff.mpr hne0
        have hq_in := hM_inPlane q hmem
        have hq_supp := hM_supp q hmem
        have hq_cases : q 1 = 1 ∨ q 1 = 2 := by
          generalize q 1 = y at hq_in ⊢
          fin_cases y <;> simp [isInPlane] at hq_in ⊢
        rcases hq_cases with hq1 | hq1
        · apply h1; ext k
          by_cases hk1 : k = 1
          · subst hk1; simp [hq1, pauliSite_apply_same]
          · have hk0 : q k = 0 := by by_contra hk; have := hq_supp k hk; omega
            simp [hk0, pauliSite_apply_ne hk1]
        · apply h2; ext k
          by_cases hk1 : k = 1
          · subst hk1; simp [hq1, pauliSite_apply_same]
          · have hk0 : q k = 0 := by by_contra hk; have := hq_supp k hk; omega
            simp [hk0, pauliSite_apply_ne hk1]
  -- Compute LHS explicitly using conjD_Z0_eq1_e2
  have hLHS := conjD_Z0_eq1_e2 h c1 c2
  rw [← hM_eq] at hLHS
  rw [show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, show ((1 : ℕ) : ℤ) + 2 = 3 by norm_num] at hstar
  rw [hLHS] at hstar
  -- Multiply both sides on left by w_1 and on right by Z_3
  have heq_clean :
      -localMul (localMul (wOp wx wy 1) (localMul (conjM b h A) (pauliOp 1 3)))
                (localMul (eOp h 2) (pauliOp 2 3)) =
      μ • shiftOpInf 1 A := by
    have h1 := congrArg (fun X => localMul (localMul (wOp wx wy 1) X) (pauliOp 3 3)) hstar
    simp only [localMul_neg_left, localMul_neg_right, localMul_smul_left, localMul_smul_right,
      localMul_assoc] at h1
    simp only [pauliOp_sq 3 3, localMul_one_right] at h1
    rw [← localMul_assoc (wOp wx wy 1) (wOp wx wy 1), wOp_sq hw 1, localMul_one_left] at h1
    simpa only [← localMul_assoc] using h1
  -- Extract the site-2 factor: filter onto p 1 = 0
  have heZ_eq : localMul (eOp h 2) (pauliOp 2 3) =
      Complex.I • ((Real.cos (2 * h) : ℂ) • pauliOp 2 1 - (Real.sin (2 * h) : ℂ) • pauliOp 2 2) := by
    have h13 : localMul (pauliOp 2 1) (pauliOp 2 3) = (-Complex.I) • pauliOp 2 2 := by
      simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
            pauliMulPhase, pauliMulIdx]
    have h23 : localMul (pauliOp 2 2) (pauliOp 2 3) = Complex.I • pauliOp 2 1 := by
      simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
            pauliMulPhase, pauliMulIdx]
    simp only [eOp, localMul_add_left, localMul_smul_left, h13, h23]
    ext p; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  let K1 := localMul (wOp wx wy 1) (localMul (conjM b h A) (pauliOp 1 3))
  have hK1_supp : SupportInInterval K1 1 1 :=
    localMul_supportInInterval (wOp_supportInInterval wx wy 1)
      (localMul_supportInInterval hM_supp (pauliOp_supportInInterval 1 3))
  let γ : ℂ := -K1 0
  have hfilt := congrArg (filterOp (fun p => p 1 = 0)) heq_clean
  have hRHS_f : filterOp (fun p => p 1 = 0) (μ • shiftOpInf 1 A) = μ • shiftOpInf 1 A := by
    apply filterOp_eq_self_of_forall
    intro p hp
    have hp' : p ∈ (shiftOpInf 1 A).support :=
      Finsupp.mem_support_iff.mpr (fun h0 => (Finsupp.mem_support_iff.mp hp) (by simp [h0]))
    by_contra hne
    have := shiftOpInf_supportInInterval 1 hA_supp p hp' 1 hne
    omega
  have hdisj (r s : PauliStringInf) (hr : r ∈ K1.support)
      (hs : s ∈ (localMul (eOp h 2) (pauliOp 2 3)).support) :
      (pauliStringMul r s).2 1 = 0 ↔ r = 0 := by
    have hs1 : s 1 = 0 := by
      by_contra h0
      have := localMul_supportInInterval (eOp_supportInInterval h 2) (pauliOp_supportInInterval 2 3) s hs 1 h0
      omega
    rw [pauliStringMul_snd_apply, hs1, pauliMulIdx_zero_right]
    constructor
    · intro hr1; ext k
      by_cases hk1 : k = 1
      · subst hk1; simp [hr1]
      · by_contra hk0; have := hK1_supp r hr k (fun h0 => hk0 (by simp [h0])); omega
    · intro hr0; subst hr0; rfl
  have hLHS_f : filterOp (fun p => p 1 = 0) (-localMul K1 (localMul (eOp h 2) (pauliOp 2 3))) =
      γ • localMul (eOp h 2) (pauliOp 2 3) := by
    ext p
    simp only [filterOp_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, γ]
    by_cases hp1 : p 1 = 0
    · simp only [hp1, ite_true]
      have hK1_split : K1 = Finsupp.single 0 (K1 0) + filterOp (fun r => r ≠ 0) K1 := by
        ext r; simp only [Finsupp.add_apply, Finsupp.single_apply, filterOp_apply]
        by_cases hr : r = 0
        · subst hr; simp
        · simp [hr, Ne.symm hr]
      have hrest : localMul (filterOp (fun r => r ≠ 0) K1) (localMul (eOp h 2) (pauliOp 2 3)) p = 0 := by
        by_contra hne0
        obtain ⟨r, hr, s, hs, heq⟩ := localMul_mem_support (Finsupp.mem_support_iff.mpr hne0)
        have hr_mem : r ∈ K1.support ∧ r ≠ 0 := by
          rw [Finsupp.mem_support_iff, filterOp_apply] at hr
          split_ifs at hr with hne
          · exact ⟨Finsupp.mem_support_iff.mpr hr, hne⟩
          · exact absurd rfl hr
        have := (hdisj r s hr_mem.1 hs).mp (by rw [← heq]; exact hp1)
        exact hr_mem.2 this
      have hprod_val : localMul K1 (localMul (eOp h 2) (pauliOp 2 3)) p =
          K1 0 * localMul (eOp h 2) (pauliOp 2 3) p := by
        conv_lhs => rw [hK1_split, localMul_add_left]
        rw [Finsupp.add_apply, hrest, add_zero]
        have hsmul : Finsupp.single (0 : PauliStringInf) (K1 0) = K1 0 • oneOp := by
          simp [oneOp]
        rw [hsmul, localMul_smul_left, localMul_one_left, Finsupp.smul_apply, smul_eq_mul]
      rw [hprod_val]; ring
    · simp only [hp1, ite_false]
      have he0 : localMul (eOp h 2) (pauliOp 2 3) p = 0 := by
        by_contra hne0
        have := localMul_supportInInterval (eOp_supportInInterval h 2) (pauliOp_supportInInterval 2 3) p
          (Finsupp.mem_support_iff.mpr hne0) 1 hp1
        omega
      simp [he0]
  rw [hLHS_f, hRHS_f] at hfilt
  have hμ_ne : μ ≠ 0 := by intro h0; simp [h0] at hμ
  have hA_shift : shiftOpInf 1 A = (μ⁻¹ * γ) • localMul (eOp h 2) (pauliOp 2 3) := by
    have := congrArg (fun X => μ⁻¹ • X) hfilt
    simp only [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at this
    exact this.symm
  have hA_eq : A = (μ⁻¹ * γ * Complex.I) •
      ((Real.cos (2 * h) : ℂ) • pauliOp 1 1 - (Real.sin (2 * h) : ℂ) • pauliOp 1 2) := by
    have h1 := congrArg (shiftOpInf (-1)) hA_shift
    rw [shiftOpInf_add_shift, show (-1 : ℤ) + 1 = 0 by norm_num, shiftOpInf_zero_shift,
        heZ_eq, smul_smul, shiftOpInf_smul, shiftOpInf_sub, shiftOpInf_smul, shiftOpInf_smul,
        shiftOpInf_pauliOp, shiftOpInf_pauliOp] at h1
    simpa using h1
  have hα_ne : μ⁻¹ * γ * Complex.I ≠ 0 := by
    intro h0
    rw [hA_eq, h0, zero_smul] at hA_unit
    exact hA_unit.ne_zero rfl
  -- Now compute hsInner (uOp b 1) A two ways:
  -- Way 1: from hAuA (A u_1 A^* = -u_1), hsInner u_1 A = 0
  have hinner_zero : hsInner (uOp b 1) A = 0 := by
    have hAu : localMul A (uOp b 1) = -localMul (uOp b 1) A := by
      have := congrArg (fun X => localMul X A) hAuA
      simp only [localMul_assoc, hA_unit.1, localMul_one_right, localMul_neg_left] at this
      exact this
    have h1 : hsInner (uOp b 1) A = localMul (uOp b 1) A 0 := by
      simp [hsInner, uOp_localStar]
    have h2 : localMul (uOp b 1) A 0 = localMul A (uOp b 1) 0 := by
      have := hsInner_eq_trace_comm (uOp b 1) A
      simpa [hsInner, uOp_localStar] using this
    rw [hAu, Finsupp.neg_apply] at h2
    rw [h1]
    linear_combination (1 / 2 : ℂ) * h2
  -- Way 2: direct evaluation gives (μ⁻¹ * γ * I) * (sin(2b) * sin(2h)) ≠ 0
  have hinner_val : hsInner (uOp b 1) A =
      (μ⁻¹ * γ * Complex.I) * ((Real.sin (2 * b) * Real.sin (2 * h) : ℝ) : ℂ) := by
    rw [hA_eq, hsInner_eq_sum]
    have hu_supp : (uOp b 1).support ⊆ {pauliSite 1 3, pauliSite 1 2} := by
      intro p hp
      unfold uOp pauliOp at hp
      by_contra hnot
      have h3 : p ≠ pauliSite 1 3 := fun h' => hnot (by simp [h'])
      have h2 : p ≠ pauliSite 1 2 := fun h' => hnot (by simp [h'])
      apply Finsupp.mem_support_iff.mp hp
      simp [Finsupp.sub_apply, h3, h2]
    have hsum_eq : ∑ p ∈ (uOp b 1).support, conj (uOp b 1 p) *
        ((μ⁻¹ * γ * Complex.I) • ((Real.cos (2 * h) : ℂ) • pauliOp 1 1 -
          (Real.sin (2 * h) : ℂ) • pauliOp 1 2)) p =
        ∑ p ∈ ({pauliSite 1 3, pauliSite 1 2} : Finset PauliStringInf),
          conj (uOp b 1 p) * ((μ⁻¹ * γ * Complex.I) • ((Real.cos (2 * h) : ℂ) • pauliOp 1 1 -
            (Real.sin (2 * h) : ℂ) • pauliOp 1 2)) p := by
      apply Finset.sum_subset hu_supp
      intro p _ hp; simp [Finsupp.notMem_support_iff.mp hp]
    rw [hsum_eq]
    have hne32 : pauliSite 1 3 ≠ pauliSite 1 2 := fun h' =>
      (by decide : (3 : Fin 4) ≠ 2) (by simpa [pauliSite_apply_same] using congrArg (fun f => f 1) h')
    have hne31 : pauliSite 1 3 ≠ pauliSite 1 1 := fun h' =>
      (by decide : (3 : Fin 4) ≠ 1) (by simpa [pauliSite_apply_same] using congrArg (fun f => f 1) h')
    have hne21 : pauliSite 1 2 ≠ pauliSite 1 1 := fun h' =>
      (by decide : (2 : Fin 4) ≠ 1) (by simpa [pauliSite_apply_same] using congrArg (fun f => f 1) h')
    rw [Finset.sum_pair hne32]
    simp only [uOp, pauliOp, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, hne32, hne32.symm, hne31.symm, hne21.symm,
      ite_true, ite_false, mul_one, mul_zero, sub_zero, zero_sub,
      map_neg, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hinner_val] at hinner_zero
  have hss_ne : ((Real.sin (2 * b) * Real.sin (2 * h) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero hs hsh
  exact (mul_ne_zero hα_ne hss_ne) hinner_zero

lemma lem_star_case_r2 (b h : ℝ) (hc : Real.cos (2 * b) ≠ 0) (hs : Real.sin (2 * b) ≠ 0)
    (n : ℕ) (B : LocalOpInf)
    (hB_herm : localStar B = B) (hB_supp : SupportInInterval B 1 n)
    (wx' wy' : ℝ) (hw' : wx' ^ 2 + wy' ^ 2 = 1)
    (hBeq : alphaOp b h B =
      (-Real.cos (2 * b) : ℂ) • pauliOp 1 3 -
      (Real.sin (2 * b) : ℂ) • localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B))
    (r : ℤ) (hr_bound : ∀ p ∈ B.support, ∀ j, r < j → p j = 0)
    (p₀ : PauliStringInf) (hp₀ : p₀ ∈ B.support) (hp₀_r : p₀ r ≠ 0)
    (hr_range : 1 ≤ r ∧ r ≤ n)
    (hB_r : ∀ p ∈ B.support, p r = 0 ∨ p r = 3) (hr1 : r ≠ 1) :
    ∃ (C' : LocalOpInf),
      IsUnitaryOp C' ∧ SupportInInterval C' 1 (r - 1).toNat ∧
      conjD (localMul (localMul (pauliOp 0 3) (conjM b h C')) (eOp h ((r - 1).toNat + 1))) =
        (-1 : ℂ) • localMul (localMul (wOp wx' wy' 1) (shiftOpInf 1 C'))
          (pauliOp ((r - 1).toNat + 2) 3) := by
  have hr2 : 2 ≤ r := by omega
  let B_Z : LocalOpInf := filterOp (fun p => p r = 3) B
  let B_I : LocalOpInf := filterOp (fun p => p r = 0) B
  have hB_split : B = B_Z + B_I := by
    ext p; simp only [Finsupp.add_apply, B_Z, B_I, filterOp_apply]
    by_cases hp : p ∈ B.support
    · rcases hB_r p hp with h0' | h3'
      · simp [h0']
      · simp [h3']
    · simp [Finsupp.notMem_support_iff.mp hp]
  let C : LocalOpInf := localMul B_Z (pauliOp r 3)
  have hBZ_eq : B_Z = localMul C (pauliOp r 3) := by
    simp [C, localMul_assoc, pauliOp_sq, localMul_one_right]
  have hC_ne : C ≠ 0 := by
    intro hC0
    have hBZ0 : B_Z = 0 := by rw [hBZ_eq, hC0, localMul_zero_left]
    have hp₀_3 : p₀ r = 3 := (hB_r p₀ hp₀).resolve_left hp₀_r
    have : B_Z p₀ = B p₀ := by simp [B_Z, filterOp_apply, hp₀_3]
    rw [hBZ0, Finsupp.zero_apply] at this
    exact (Finsupp.mem_support_iff.mp hp₀) this.symm
  have hC_supp : SupportInInterval C 1 (r - 1) := by
    intro p hp j hj
    obtain ⟨q, hq, s, hs, rfl⟩ := localMul_mem_support hp
    have hs_eq : s = pauliSite r 3 := by
      simpa [pauliOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hs
    subst hs_eq
    have hq_mem : q ∈ B.support ∧ q r = 3 := by
      rw [Finsupp.mem_support_iff, filterOp_apply] at hq
      split_ifs at hq with h3
      · exact ⟨Finsupp.mem_support_iff.mpr hq, h3⟩
      · exact absurd rfl hq
    rw [pauliStringMul_snd_apply] at hj
    by_cases hjr : j = r
    · subst hjr; simp [hq_mem.2, pauliSite_apply_same, pauliMulIdx_self] at hj
    · rw [pauliSite_apply_ne hjr, pauliMulIdx_zero_right] at hj
      have h1 := hB_supp q hq_mem.1 j hj
      have h2 : j ≤ r := by by_contra hgt; exact hj (hr_bound q hq_mem.1 j (by omega))
      omega
  have hC_herm : localStar C = C := by
    have hBZ_herm : localStar B_Z = B_Z := by
      ext p; simp only [localStar_apply, B_Z, filterOp_apply]
      split_ifs with hp
      · have := congrArg (fun f => f p) hB_herm
        rw [localStar_apply] at this
        exact this
      · simp
    have hcomm_C : localMul B_Z (pauliOp r 3) = localMul (pauliOp r 3) B_Z := by
      have hBZ_r : ∀ p ∈ B_Z.support, p r = 3 := fun p hp => by
        rw [Finsupp.mem_support_iff, filterOp_apply] at hp
        split_ifs at hp with h3
        · exact h3
        · exact absurd rfl hp
      have hgen : ∀ (X : LocalOpInf), (∀ p ∈ X.support, p r = 3) →
          localMul X (pauliOp r 3) = localMul (pauliOp r 3) X := by
        intro X hX
        induction X using Finsupp.induction with
        | zero => simp [localMul_zero_left, localMul_zero_right]
        | single_add p c g hpg hc ih =>
          have hpr : p r = 3 := hX p (by
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.notMem_support_iff.mp hpg, add_zero]; exact hc)
          have hg : ∀ q ∈ g.support, q r = 3 := fun q hq => hX q (by
            have hqp : q ≠ p := fun h' => hpg (h' ▸ hq)
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hqp, zero_add]
            exact Finsupp.mem_support_iff.mp hq)
          rw [localMul_add_left, localMul_add_right, ih hg]
          congr 1
          simp only [pauliOp, localMul_single_single]
          have hsnd : (pauliStringMul p (pauliSite r 3)).2 = (pauliStringMul (pauliSite r 3) p).2 := by
            ext k
            simp only [pauliStringMul_snd_apply]
            by_cases hkr : k = r
            · subst hkr; simp [hpr, pauliSite_apply_same, pauliMulIdx_self]
            · simp [pauliSite_apply_ne hkr, pauliMulIdx_zero_left, pauliMulIdx_zero_right]
          have hfst : c * 1 * (pauliStringMul p (pauliSite r 3)).1 =
              1 * c * (pauliStringMul (pauliSite r 3) p).1 := by
            simp only [mul_one, one_mul]
            congr 1
            rw [pauliStringMul_pauliSite_right]
            rw [pauliStringMul_fst_eq (pauliSite r 3) p (Finset.subset_union_left) (Finset.subset_union_right)]
            rw [Finset.prod_eq_single r]
            · simp [pauliSite_apply_same, hpr, pauliMulPhase]
            · intro m _ hm; simp [pauliSite_apply_ne hm, pauliMulPhase]
            · intro hnot
              exact absurd (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (by simp [pauliSite_apply_same]))) hnot
          rw [hsnd, hfst]
      exact hgen B_Z hBZ_r
    rw [show C = localMul B_Z (pauliOp r 3) from rfl, localStar_localMul,
        localStar_pauliOp, hBZ_herm, ← hcomm_C]
  -- Project hBeq onto t (r + 1) = 3
  let P3 : PauliStringInf → Prop := fun t => t (r + 1) = 3
  have hproj := congrArg (filterOp P3) hBeq
  have hRHS_P3 : filterOp P3
      ((-(Real.cos (2 * b) : ℂ)) • pauliOp 1 3 -
        (Real.sin (2 * b) : ℂ) • localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B)) =
      (-(Real.sin (2 * b) : ℂ)) •
        localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B_Z) := by
    have hZ1_0 : filterOp P3 (pauliOp 1 3) = 0 := by
      apply filterOp_eq_zero_of_forall
      intro t ht hP3
      have := pauliOp_supportInInterval 1 3 t ht (r + 1) (by rw [hP3]; decide)
      omega
    have hZ0w_supp : SupportInInterval (localMul (pauliOp 0 3) (wOp wx' wy' 1)) 0 1 :=
      localMul_supportInInterval
        (fun x hx k hk => by have := pauliOp_supportInInterval 0 3 x hx k hk; omega)
        (fun x hx k hk => by have := wOp_supportInInterval wx' wy' 1 x hx k hk; omega)
    have hBI_0 : filterOp P3 (localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B_I)) = 0 := by
      apply filterOp_eq_zero_of_forall
      intro t ht hP3
      obtain ⟨q, hq, s, hs, heq⟩ := localMul_mem_support ht
      have hq_r1 : q (r + 1) = 0 := by
        by_contra h0
        have := hZ0w_supp q hq (r + 1) h0
        omega
      have hs_r1 : s (r + 1) = 0 := by
        rw [Finsupp.mem_support_iff, shiftOpInf_apply] at hs
        have hback : shiftPauli (-1) s r = s (r + 1) := by rw [shiftPauli_apply]; simp
        rw [← hback]
        rw [show B_I = filterOp (fun p => p r = 0) B from rfl, filterOp_apply] at hs
        split_ifs at hs with h0
        · exact h0
        · exact absurd rfl hs
      have hk := congrArg (fun f => f (r + 1)) heq
      simp only [pauliStringMul_snd_apply, hq_r1, hs_r1, pauliMulIdx_zero_left] at hk
      exact (by decide : (3 : Fin 4) ≠ 0) (hP3.symm.trans hk)
    have hBZ_self : filterOp P3 (localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B_Z)) =
        localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B_Z) := by
      apply filterOp_eq_self_of_forall
      intro t ht
      obtain ⟨q, hq, s, hs, heq⟩ := localMul_mem_support ht
      have hq_r1 : q (r + 1) = 0 := by
        by_contra h0
        have := hZ0w_supp q hq (r + 1) h0
        omega
      have hs_r1 : s (r + 1) = 3 := by
        rw [Finsupp.mem_support_iff, shiftOpInf_apply] at hs
        have hback : shiftPauli (-1) s r = s (r + 1) := by rw [shiftPauli_apply]; simp
        rw [← hback]
        rw [show B_Z = filterOp (fun p => p r = 3) B from rfl, filterOp_apply] at hs
        split_ifs at hs with h3
        · exact h3
        · exact absurd rfl hs
      change t (r + 1) = 3
      rw [heq, pauliStringMul_snd_apply, hq_r1, hs_r1, pauliMulIdx_zero_left]
    rw [hB_split, shiftOpInf_add, localMul_add_right, sub_eq_add_neg,
        filterOp_add, filterOp_smul, hZ1_0, smul_zero, zero_add,
        show -((Real.sin (2 * b) : ℂ) • (localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B_Z) +
          localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B_I))) =
          (-(Real.sin (2 * b) : ℂ)) • (localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B_Z) +
          localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B_I)) from by rw [neg_smul],
        filterOp_smul, filterOp_add, hBI_0, add_zero, hBZ_self]
  have hLHS_P3 : filterOp P3 (alphaOp b h B) =
      (Real.sin (2 * b) : ℂ) • conjD (localMul (conjM b h C) (eOp h r)) := by
    have hBI_zero : filterOp P3 (alphaOp b h B_I) = 0 := by
      apply filterOp_eq_zero_of_forall
      intro t ht hP3
      rw [alphaOp, conjD_mem_support_iff] at ht
      have hM_ge : ∀ j, r ≤ j → (conjDPauliPair t).2 j = 0 := by
        intro j hj
        apply conjM_eq_zero_at b h (fun p hp' => by
          rw [Finsupp.mem_support_iff, filterOp_apply] at hp'
          split_ifs at hp' with hpr0
          · by_cases hjr : j = r
            · subst hjr; exact hpr0
            · exact hr_bound p (Finsupp.mem_support_iff.mpr hp') j (lt_of_le_of_ne hj (Ne.symm hjr))
          · exact absurd rfl hp') _ ht
      have hpair0 := conjDPauliPair_right_zero (p := (conjDPauliPair t).2) (r := r - 1) (k := r + 1)
        (fun j hj => hM_ge j (by omega)) (by omega)
      rw [(conjDPauliPair_invol' t).2] at hpair0
      exact (by decide : (0 : Fin 4) ≠ 3) (hpair0.symm.trans hP3)
    have hBZ_decomp : alphaOp b h B_Z =
        (Real.cos (2 * b) : ℂ) • conjD (localMul (conjM b h C) (pauliOp r 3)) +
        (Real.sin (2 * b) : ℂ) • conjD (localMul (conjM b h C) (eOp h r)) := by
      rw [hBZ_eq, alphaOp, conjM_localMul, conjM_pauliOp_Z,
          localMul_add_right, localMul_smul_right, localMul_smul_right,
          conjD_add, conjD_smul, conjD_smul]
    have hcos_zero : filterOp P3 (conjD (localMul (conjM b h C) (pauliOp r 3))) = 0 := by
      apply filterOp_eq_zero_of_forall
      intro t ht hP3
      rw [conjD_mem_support_iff] at ht
      obtain ⟨q, hq, s, hs, heq⟩ := localMul_mem_support ht
      have hs_eq : s = pauliSite r 3 := by
        simpa [pauliOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hs
      subst hs_eq
      have hq_ge : ∀ j, r ≤ j → q j = 0 :=
        fun j hj => conjM_eq_zero_at b h (fun p hp => by
          by_contra h0; have := hC_supp p hp j h0; omega) q hq
      have hgt : ∀ j, r < j → (conjDPauliPair t).2 j = 0 := fun j hj => by
        rw [heq, pauliStringMul_snd_apply, hq_ge j (le_of_lt hj),
            pauliSite_apply_ne (ne_of_gt hj), pauliMulIdx_zero_left]
      have hat_r : (conjDPauliPair t).2 r = 3 := by
        rw [heq, pauliStringMul_snd_apply, hq_ge r le_rfl, pauliSite_apply_same, pauliMulIdx_zero_left]
      have hpair := conjDPauliPair_right_edge (p := (conjDPauliPair t).2) (r := r) hgt
      rw [(conjDPauliPair_invol' t).2, hat_r] at hpair
      simp [isInPlane] at hpair
      exact (by decide : (0 : Fin 4) ≠ 3) (hpair.symm.trans hP3)
    have hsin_self : filterOp P3 (conjD (localMul (conjM b h C) (eOp h r))) =
        conjD (localMul (conjM b h C) (eOp h r)) := by
      apply filterOp_eq_self_of_forall
      intro t ht
      rw [conjD_mem_support_iff] at ht
      obtain ⟨q, hq, s, hs, heq⟩ := localMul_mem_support ht
      have hq_ge : ∀ j, r ≤ j → q j = 0 :=
        fun j hj => conjM_eq_zero_at b h (fun p hp => by
          by_contra h0; have := hC_supp p hp j h0; omega) q hq
      have hs_cases : s = pauliSite r 1 ∨ s = pauliSite r 2 := by
        unfold eOp pauliOp at hs
        by_contra hneither; push Not at hneither
        apply Finsupp.mem_support_iff.mp hs
        simp [Finsupp.add_apply, hneither.1, hneither.2]
      have hgt : ∀ j, r < j → (conjDPauliPair t).2 j = 0 := fun j hj => by
        rw [heq, pauliStringMul_snd_apply, hq_ge j (le_of_lt hj)]
        rcases hs_cases with rfl | rfl <;>
          simp [pauliSite_apply_ne (ne_of_gt hj), pauliMulIdx_zero_left]
      have hat_in : isInPlane ((conjDPauliPair t).2 r) = true := by
        rw [heq, pauliStringMul_snd_apply, hq_ge r le_rfl]
        rcases hs_cases with rfl | rfl <;>
          simp [pauliSite_apply_same, pauliMulIdx_zero_left, isInPlane]
      have hpair := conjDPauliPair_right_edge (p := (conjDPauliPair t).2) (r := r) hgt
      rw [(conjDPauliPair_invol' t).2, hat_in] at hpair
      simpa [P3] using hpair
    rw [hB_split, alphaOp_add, filterOp_add, hBI_zero, add_zero, hBZ_decomp,
        filterOp_add, filterOp_smul, filterOp_smul, hcos_zero, hsin_self, smul_zero, zero_add]
  rw [hLHS_P3, hRHS_P3] at hproj
  have hsC : (Real.sin (2 * b) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hCeq : conjD (localMul (conjM b h C) (eOp h r)) =
      -localMul (localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 C))
        (pauliOp (r + 1) 3) := by
    have h1 := congrArg (fun X => (Real.sin (2 * b) : ℂ)⁻¹ • X) hproj
    simp only [mul_neg, smul_smul, inv_mul_cancel₀ hsC, one_smul, neg_one_smul] at h1
    rw [h1, hBZ_eq, shiftOpInf_localMul, shiftOpInf_pauliOp, localMul_assoc, localMul_assoc, ← localMul_assoc (pauliOp 0 3) (wOp wx' wy' 1)]
  -- Square both sides to get alphaOp b h (C^2) = shiftOpInf 1 (C^2)
  have hC2_glider : alphaOp b h (localMul C C) = shiftOpInf 1 (localMul C C) := by
    have hsq := congrArg (fun X => localMul X X) hCeq
    have hLHS_sq : localMul (conjD (localMul (conjM b h C) (eOp h r)))
        (conjD (localMul (conjM b h C) (eOp h r))) = alphaOp b h (localMul C C) := by
      rw [← conjD_localMul]
      have hcomm : localMul (eOp h r) (conjM b h C) = localMul (conjM b h C) (eOp h r) :=
        localMul_comm_of_disjoint_interval (eOp_supportInInterval h r)
          (conjM_supportInInterval b h hC_supp) (Or.inr (by omega))
      rw [localMul_assoc, ← localMul_assoc (eOp h r), hcomm, localMul_assoc (conjM b h C),
          eOp_sq h r, localMul_one_right, ← conjM_localMul]; rfl
    have hRHS_sq : localMul
        (-localMul (localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 C)) (pauliOp (r + 1) 3))
        (-localMul (localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 C)) (pauliOp (r + 1) 3)) =
        shiftOpInf 1 (localMul C C) := by
      have hSC_supp : SupportInInterval (shiftOpInf 1 C) 2 r := by
        have := shiftOpInf_supportInInterval 1 hC_supp; simpa using this
      have hcomm_Z0_w : localMul (wOp wx' wy' 1) (pauliOp 0 3) =
          localMul (pauliOp 0 3) (wOp wx' wy' 1) :=
        localMul_comm_of_disjoint_interval (wOp_supportInInterval wx' wy' 1)
          (pauliOp_supportInInterval 0 3) (Or.inr (by omega))
      have hcomm_Z0_SC : localMul (shiftOpInf 1 C) (pauliOp 0 3) =
          localMul (pauliOp 0 3) (shiftOpInf 1 C) :=
        localMul_comm_of_disjoint_interval hSC_supp
          (pauliOp_supportInInterval 0 3) (Or.inr (by omega))
      have hcomm_w_SC : localMul (shiftOpInf 1 C) (wOp wx' wy' 1) =
          localMul (wOp wx' wy' 1) (shiftOpInf 1 C) :=
        localMul_comm_of_disjoint_interval hSC_supp
          (wOp_supportInInterval wx' wy' 1) (Or.inr (by omega))
      have hcomm_Zr_Z0 : localMul (pauliOp (r + 1) 3) (pauliOp 0 3) =
          localMul (pauliOp 0 3) (pauliOp (r + 1) 3) :=
        localMul_comm_of_disjoint_interval (pauliOp_supportInInterval (r + 1) 3)
          (pauliOp_supportInInterval 0 3) (Or.inr (by omega))
      have hcomm_Zr_w : localMul (pauliOp (r + 1) 3) (wOp wx' wy' 1) =
          localMul (wOp wx' wy' 1) (pauliOp (r + 1) 3) :=
        localMul_comm_of_disjoint_interval (pauliOp_supportInInterval (r + 1) 3)
          (wOp_supportInInterval wx' wy' 1) (Or.inr (by omega))
      have hcomm_Zr_SC : localMul (pauliOp (r + 1) 3) (shiftOpInf 1 C) =
          localMul (shiftOpInf 1 C) (pauliOp (r + 1) 3) :=
        localMul_comm_of_disjoint_interval (pauliOp_supportInInterval (r + 1) 3)
          hSC_supp (Or.inr (by omega))
      simp only [localMul_neg_left, localMul_neg_right, neg_neg, localMul_assoc]
      rw [← localMul_assoc (pauliOp (r + 1) 3) (pauliOp 0 3), hcomm_Zr_Z0,
          localMul_assoc (pauliOp 0 3),
          ← localMul_assoc (pauliOp (r + 1) 3) (wOp wx' wy' 1), hcomm_Zr_w,
          localMul_assoc (wOp wx' wy' 1),
          ← localMul_assoc (pauliOp (r + 1) 3) (shiftOpInf 1 C), hcomm_Zr_SC,
          localMul_assoc (shiftOpInf 1 C),
          pauliOp_sq (r + 1) 3, localMul_one_right,
          ← localMul_assoc (shiftOpInf 1 C) (pauliOp 0 3), hcomm_Z0_SC,
          localMul_assoc (pauliOp 0 3),
          ← localMul_assoc (wOp wx' wy' 1) (pauliOp 0 3), hcomm_Z0_w,
          localMul_assoc (pauliOp 0 3),
          ← localMul_assoc (pauliOp 0 3) (pauliOp 0 3), pauliOp_sq,
          localMul_one_left,
          ← localMul_assoc (shiftOpInf 1 C) (wOp wx' wy' 1), hcomm_w_SC,
          localMul_assoc (wOp wx' wy' 1),
          ← localMul_assoc (wOp wx' wy' 1) (wOp wx' wy' 1), wOp_sq hw' 1,
          localMul_one_left, ← shiftOpInf_localMul]
    rw [hLHS_sq, hRHS_sq] at hsq; exact hsq
  -- Apply lem_glider to traceless part of C^2 => C^2 = (hsNormSq C) • oneOp
  have hC2_tr : localMul C C 0 = (hsNormSq C : ℂ) := by
    have := hsInner_self C; rw [hsInner, hC_herm] at this; exact this
  have hC2_scalar : localMul C C = (hsNormSq C : ℂ) • oneOp := by
    let H := localMul C C - (hsNormSq C : ℂ) • oneOp
    have hH0 : H 0 = 0 := by simp [H, hC2_tr, oneOp]
    have hH_gl : alphaOp b h H = shiftOpInf 1 H := by
      simp only [H, alphaOp_sub, alphaOp_smul, hC2_glider,
        shiftOpInf_sub, shiftOpInf_smul]
      rw [alphaOp_one, show shiftOpInf 1 oneOp = oneOp from by simp [oneOp, shiftOpInf_single, shiftPauli_zero_op]]
    exact sub_eq_zero.mp (lem_glider b h hc H hH0 hH_gl)
  -- Rescale C to unitary C' := (1 / √(hsNormSq C)) • C
  have hC_pos : 0 < hsNormSq C := (hsNormSq_pos_iff C).mpr hC_ne
  let sC : ℝ := (Real.sqrt (hsNormSq C))⁻¹
  let C' : LocalOpInf := (sC : ℂ) • C
  have hC'_unit : IsUnitaryOp C' := by
    have hsq : (sC : ℂ) * ((sC : ℂ) * (hsNormSq C : ℂ)) = 1 := by
      have : sC * (sC * hsNormSq C) = 1 := by
        rw [← mul_assoc, ← sq]
        simp only [sC, inv_pow, Real.sq_sqrt (le_of_lt hC_pos)]
        exact inv_mul_cancel₀ (ne_of_gt hC_pos)
      exact_mod_cast this
    have h1 : localMul C' C' = oneOp := by
      simp only [C', localMul_smul_left, localMul_smul_right, smul_smul, hC2_scalar]
      rw [hsq, one_smul]
    have hst : localStar C' = C' := by
      simp only [C', localStar_smul, Complex.conj_ofReal, hC_herm]
    exact ⟨by rw [hst, h1], by rw [hst, h1]⟩
  have hC'_supp : SupportInInterval C' 1 (r - 1).toNat := by
    intro p hp j hj
    have hp' : p ∈ C.support :=
      Finsupp.mem_support_iff.mpr (fun h0 => (Finsupp.mem_support_iff.mp hp) (by simp [C', h0]))
    have := hC_supp p hp' j hj
    omega
  -- Multiply hCeq on the left by Z_0 (which commutes with conjD) and apply IH at (r - 1).toNat < n
  have hC'_star :
      conjD (localMul (localMul (pauliOp 0 3) (conjM b h C')) (eOp h ((r - 1).toNat + 1))) =
      (-1 : ℂ) • localMul (localMul (wOp wx' wy' 1) (shiftOpInf 1 C'))
        (pauliOp ((r - 1).toNat + 2) 3) := by
    have hr_cast : ((r - 1).toNat : ℤ) = r - 1 := Int.toNat_of_nonneg (by omega)
    rw [show ((r - 1).toNat : ℤ) + 1 = r by omega,
        show ((r - 1).toNat : ℤ) + 2 = r + 1 by omega]
    have h1 := congrArg (fun X => localMul (pauliOp 0 3) ((sC : ℂ) • X)) hCeq
    simp only [← conjD_localMul_pauliOp_Z_left, localMul_smul_right,
      localMul_neg_right, localMul_assoc, ← localMul_assoc (pauliOp 0 3) (pauliOp 0 3),
      pauliOp_sq, localMul_one_left] at h1
    simpa only [C', conjM_smul, shiftOpInf_smul, localMul_smul_right, localMul_smul_left,
      conjD_smul, neg_one_smul, smul_neg, localMul_assoc] using h1
  exact ⟨C', hC'_unit, hC'_supp, hC'_star⟩

end AlphaOp
end StrongETHCircuits.NoLocalCons
