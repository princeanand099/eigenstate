import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part04

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section AlphaOp
/-- Lemma `lem:glider`: If `cos(2b) ≠ 0`, then no nonzero traceless local operator `H`
satisfies `alphaOp b h H = shiftOpInf 1 H`. -/
lemma lem_glider (b h : ℝ) (hc : Real.cos (2 * b) ≠ 0) (H : LocalOpInf)
    (h0 : H 0 = 0) (hgl : alphaOp b h H = shiftOpInf 1 H) : H = 0 := by
  by_contra hH
  have hHne : H.support.Nonempty := Finsupp.support_nonempty_iff.mpr hH
  let allSites : Finset ℤ := H.support.biUnion Finsupp.support
  have hS_ne : allSites.Nonempty := by
    obtain ⟨p, hp⟩ := hHne
    have hp_ne : p ≠ 0 := fun h' => (Finsupp.mem_support_iff.mp hp) (h' ▸ h0)
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hp_ne
    exact ⟨j, Finset.mem_biUnion.mpr ⟨p, hp, hj⟩⟩
  let r : ℤ := allSites.max' hS_ne
  have hr_bound : ∀ p ∈ H.support, ∀ j, r < j → p j = 0 := by
    intro p hp j hj
    by_contra hpj
    have hmem : j ∈ allSites := Finset.mem_biUnion.mpr ⟨p, hp, Finsupp.mem_support_iff.mpr hpj⟩
    exact absurd (Finset.le_max' allSites j hmem) (not_le_of_gt hj)
  obtain ⟨p₀, hp₀, hr_in_p₀⟩ := Finset.mem_biUnion.mp (Finset.max'_mem allSites hS_ne)
  have hp₀_r : p₀ r ≠ 0 := Finsupp.mem_support_iff.mp hr_in_p₀
  -- Every string in (alphaOp b h H).support has only 0 or 3 at site r+1
  have halpha_edge : ∀ t ∈ (alphaOp b h H).support, t (r + 1) = 0 ∨ t (r + 1) = 3 := by
    intro t ht
    rw [alphaOp, conjD_mem_support_iff] at ht
    have hM_bound : ∀ j, r < j → (conjDPauliPair t).2 j = 0 :=
      fun j hj => conjM_eq_zero_at b h (fun p hp => hr_bound p hp j hj) _ ht
    have hpair := conjDPauliPair_edge_right (conjDPauliPair t).2 r hM_bound
    have ht_eq : (conjDPauliPair (conjDPauliPair t).2).2 = t :=
      (conjDPauliPair_invol' t).2
    rw [ht_eq] at hpair
    rw [hpair]; split_ifs <;> simp
  -- Therefore every string in H.support has p r = 0 or p r = 3
  have hH_r : ∀ p ∈ H.support, p r = 0 ∨ p r = 3 := by
    intro p hp
    have hmem : shiftPauli 1 p ∈ (shiftOpInf 1 H).support := by
      rw [Finsupp.mem_support_iff, shiftOpInf_apply]
      have : shiftPauli (-1) (shiftPauli 1 p) = p := by
        rw [shiftPauli_add]; simp [shiftPauli_zero]
      rw [this]; exact Finsupp.mem_support_iff.mp hp
    rw [← hgl] at hmem
    have hed := halpha_edge _ hmem
    have hval : shiftPauli 1 p (r + 1) = p r := by
      rw [shiftPauli_apply]; simp
    rwa [hval] at hed
  let H_Z : LocalOpInf := filterOp (fun p => p r = 3) H
  let H_I : LocalOpInf := filterOp (fun p => p r = 0) H
  have hH_split : H = H_Z + H_I := by
    ext p
    simp only [Finsupp.add_apply, H_Z, H_I, filterOp_apply]
    by_cases hp : p ∈ H.support
    · rcases hH_r p hp with h0' | h3'
      · simp [h0']
      · simp [h3']
    · have hp0 : H p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hp0]
  let R : LocalOpInf := localMul H_Z (pauliOp r 3)
  have hHZ_eq : H_Z = localMul R (pauliOp r 3) := by
    simp [R, localMul_assoc, pauliOp_sq, localMul_one_right]
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hHZ0 : H_Z = 0 := by rw [hHZ_eq, hR0, localMul_zero_left]
    have hp₀_3 : p₀ r = 3 := (hH_r p₀ hp₀).resolve_left hp₀_r
    have : H_Z p₀ = H p₀ := by simp [H_Z, filterOp_apply, hp₀_3]
    rw [hHZ0, Finsupp.zero_apply] at this
    exact (Finsupp.mem_support_iff.mp hp₀) this.symm
  have hR_bound : ∀ p ∈ R.support, ∀ j, r ≤ j → p j = 0 := by
    intro p hp j hj
    obtain ⟨q, hq, s, hs, rfl⟩ := localMul_mem_support hp
    have hs_eq : s = pauliSite r 3 := by
      simpa [pauliOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hs
    subst hs_eq
    have hq_mem : q ∈ H.support ∧ q r = 3 := by
      rw [Finsupp.mem_support_iff, filterOp_apply] at hq
      split_ifs at hq with h3
      · exact ⟨Finsupp.mem_support_iff.mpr hq, h3⟩
      · exact absurd rfl hq
    rw [pauliStringMul_snd_apply]
    by_cases hjr : j = r
    · subst hjr; simp [hq_mem.2, pauliSite_apply_same, pauliMulIdx_self]
    · have hgt : r < j := lt_of_le_of_ne hj (Ne.symm hjr)
      simp [hr_bound q hq_mem.1 j hgt, pauliSite_apply_ne hjr, pauliMulIdx_zero_left]
  let P3 : PauliStringInf → Prop := fun t => t (r + 1) = 3
  have hproj : filterOp P3 (alphaOp b h H) = filterOp P3 (shiftOpInf 1 H) := by
    rw [hgl]
  have hRHS : filterOp P3 (shiftOpInf 1 H) = shiftOpInf 1 H_Z := by
    ext t
    simp only [filterOp_apply, P3, shiftOpInf_apply]
    by_cases ht : t (r + 1) = 3
    · have hback : shiftPauli (-1) t r = 3 := by
        rw [shiftPauli_apply]; simpa using ht
      simp [ht, H_Z, filterOp_apply, hback]
    · have hback : shiftPauli (-1) t r ≠ 3 := by
        rw [shiftPauli_apply]; simpa using ht
      simp [ht, H_Z, filterOp_apply, hback]
  have hLHS : filterOp P3 (alphaOp b h H) =
      (Real.sin (2 * b) : ℂ) • conjD (localMul (conjM b h R) (eOp h r)) := by
    have hHI_zero : filterOp P3 (alphaOp b h H_I) = 0 := by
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
      have ht_eq : (conjDPauliPair (conjDPauliPair t).2).2 = t :=
        (conjDPauliPair_invol' t).2
      rw [ht_eq] at hpair0
      exact (by decide : (0 : Fin 4) ≠ 3) (hpair0.symm.trans hP3)
    have hHZ_decomp : alphaOp b h H_Z =
        (Real.cos (2 * b) : ℂ) • conjD (localMul (conjM b h R) (pauliOp r 3)) +
        (Real.sin (2 * b) : ℂ) • conjD (localMul (conjM b h R) (eOp h r)) := by
      rw [hHZ_eq, alphaOp, conjM_localMul, conjM_pauliOp_Z,
          localMul_add_right, localMul_smul_right, localMul_smul_right,
          conjD_add, conjD_smul, conjD_smul]
    have hcos_zero : filterOp P3 (conjD (localMul (conjM b h R) (pauliOp r 3))) = 0 := by
      apply filterOp_eq_zero_of_forall
      intro t ht hP3
      rw [conjD_mem_support_iff] at ht
      obtain ⟨q, hq, s, hs, heq⟩ := localMul_mem_support ht
      have hs_eq : s = pauliSite r 3 := by
        simpa [pauliOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hs
      subst hs_eq
      have hq_ge : ∀ j, r ≤ j → q j = 0 :=
        fun j hj => conjM_eq_zero_at b h (fun p hp => hR_bound p hp j hj) q hq
      have hgt : ∀ j, r < j → (conjDPauliPair t).2 j = 0 := by
        intro j hj
        rw [heq, pauliStringMul_snd_apply, hq_ge j (le_of_lt hj),
            pauliSite_apply_ne (ne_of_gt hj), pauliMulIdx_zero_left]
      have hat_r : (conjDPauliPair t).2 r = 3 := by
        rw [heq, pauliStringMul_snd_apply, hq_ge r le_rfl, pauliSite_apply_same, pauliMulIdx_zero_left]
      have hpair := conjDPauliPair_right_edge (p := (conjDPauliPair t).2) (r := r) hgt
      have ht_eq : (conjDPauliPair (conjDPauliPair t).2).2 = t :=
        (conjDPauliPair_invol' t).2
      rw [ht_eq, hat_r] at hpair
      simp [isInPlane] at hpair
      exact (by decide : (0 : Fin 4) ≠ 3) (hpair.symm.trans hP3)
    have hsin_self : filterOp P3 (conjD (localMul (conjM b h R) (eOp h r))) =
        conjD (localMul (conjM b h R) (eOp h r)) := by
      apply filterOp_eq_self_of_forall
      intro t ht
      rw [conjD_mem_support_iff] at ht
      obtain ⟨q, hq, s, hs, heq⟩ := localMul_mem_support ht
      have hq_ge : ∀ j, r ≤ j → q j = 0 :=
        fun j hj => conjM_eq_zero_at b h (fun p hp => hR_bound p hp j hj) q hq
      have hs_cases : s = pauliSite r 1 ∨ s = pauliSite r 2 := by
        unfold eOp pauliOp at hs
        by_contra hneither
        push Not at hneither
        apply Finsupp.mem_support_iff.mp hs
        simp [Finsupp.add_apply, hneither.1, hneither.2]
      have hgt : ∀ j, r < j → (conjDPauliPair t).2 j = 0 := by
        intro j hj
        rw [heq, pauliStringMul_snd_apply, hq_ge j (le_of_lt hj)]
        rcases hs_cases with rfl | rfl <;>
          simp [pauliSite_apply_ne (ne_of_gt hj), pauliMulIdx_zero_left]
      have hat_in : isInPlane ((conjDPauliPair t).2 r) = true := by
        rw [heq, pauliStringMul_snd_apply, hq_ge r le_rfl]
        rcases hs_cases with rfl | rfl <;>
          simp [pauliSite_apply_same, pauliMulIdx_zero_left, isInPlane]
      have hpair := conjDPauliPair_right_edge (p := (conjDPauliPair t).2) (r := r) hgt
      have ht_eq : (conjDPauliPair (conjDPauliPair t).2).2 = t :=
        (conjDPauliPair_invol' t).2
      rw [ht_eq, hat_in] at hpair
      simpa [P3] using hpair
    rw [hH_split, alphaOp_add, filterOp_add, hHI_zero, add_zero, hHZ_decomp,
        filterOp_add, filterOp_smul, filterOp_smul, hcos_zero, hsin_self, smul_zero, zero_add]
  rw [hLHS, hRHS] at hproj
  have hnorm := congrArg hsNormSq hproj
  have hHZ_norm : hsNormSq H_Z = hsNormSq R := by
    rw [hHZ_eq, hsNormSq_localMul_unitary_right _ (pauliOp r 3) (by rw [localStar_pauliOp, pauliOp_sq])]
  rw [hsNormSq_smul, hsNormSq_conjD,
      hsNormSq_localMul_unitary_right _ (eOp h r) (by rw [eOp_localStar, eOp_sq]),
      hsNormSq_conjM, hsNormSq_shiftOpInf, hHZ_norm] at hnorm
  have hR_pos : 0 < hsNormSq R := (hsNormSq_pos_iff R).mpr hR_ne
  have hs_sq : Real.sin (2 * b) ^ 2 = 1 := by
    have hnorm_s : ‖(Real.sin (2 * b) : ℂ)‖ ^ 2 = Real.sin (2 * b) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm_s] at hnorm
    nlinarith
  have hc_sq : Real.cos (2 * b) ^ 2 = 0 := by
    have := Real.sin_sq_add_cos_sq (2 * b)
    linarith
  exact hc (sq_eq_zero_iff.mp hc_sq)

/-! ### Section 10: Lemma `lem_star` (Boundary equation) -/

/-- An operator `A : LocalOpInf` is unitary if `A^* A = 1` and `A A^* = 1`. -/
def IsUnitaryOp (A : LocalOpInf) : Prop :=
  localMul (localStar A) A = oneOp ∧ localMul A (localStar A) = oneOp

/-- Every Pauli string in `A.support` is supported inside the closed interval `[lo, hi]`. -/
def SupportInInterval (A : LocalOpInf) (lo hi : ℤ) : Prop :=
  ∀ p ∈ A.support, ∀ j : ℤ, p j ≠ 0 → lo ≤ j ∧ j ≤ hi

/-- Equatorial single-site operator `w = w_x X + w_y Y` at site `j`. -/
noncomputable def wOp (wx wy : ℝ) (j : ℤ) : LocalOpInf :=
  (wx : ℂ) • pauliOp j 1 + (wy : ℂ) • pauliOp j 2

lemma wOp_localStar (wx wy : ℝ) (j : ℤ) : localStar (wOp wx wy j) = wOp wx wy j := by
  simp only [wOp, localStar_add, localStar_smul, localStar_pauliOp, Complex.conj_ofReal]

lemma wOp_sq {wx wy : ℝ} (hw : wx ^ 2 + wy ^ 2 = 1) (j : ℤ) :
    localMul (wOp wx wy j) (wOp wx wy j) = oneOp := by
  have hwC : (wx : ℂ) ^ 2 + (wy : ℂ) ^ 2 = 1 := by exact_mod_cast hw
  have h12 : localMul (pauliOp j 1) (pauliOp j 2) = Complex.I • pauliOp j 3 := by
    simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
          pauliMulPhase, pauliMulIdx]
  have h21 : localMul (pauliOp j 2) (pauliOp j 1) = (-Complex.I) • pauliOp j 3 := by
    simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
          pauliMulPhase, pauliMulIdx]
  simp only [wOp, localMul_add_left, localMul_add_right, localMul_smul_left, localMul_smul_right,
    pauliOp_sq, h12, h21]
  ext p
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  calc (wx : ℂ) * ((wx : ℂ) * oneOp p + (wy : ℂ) * ((-Complex.I) * pauliOp j 3 p)) +
        (wy : ℂ) * ((wx : ℂ) * (Complex.I * pauliOp j 3 p) + (wy : ℂ) * oneOp p)
      = ((wx : ℂ) ^ 2 + (wy : ℂ) ^ 2) * oneOp p := by ring
    _ = oneOp p := by rw [hwC, one_mul]

lemma wOp_unitary {wx wy : ℝ} (hw : wx ^ 2 + wy ^ 2 = 1) (j : ℤ) :
    IsUnitaryOp (wOp wx wy j) := by
  rw [IsUnitaryOp, wOp_localStar, wOp_sq hw j]
  exact ⟨rfl, rfl⟩

lemma wOp_anticomm_Z (wx wy : ℝ) (j : ℤ) :
    localMul (wOp wx wy j) (pauliOp j 3) = -localMul (pauliOp j 3) (wOp wx wy j) := by
  have h13 : localMul (pauliOp j 1) (pauliOp j 3) = (-Complex.I) • pauliOp j 2 := by
    simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
          pauliMulPhase, pauliMulIdx]
  have h31 : localMul (pauliOp j 3) (pauliOp j 1) = Complex.I • pauliOp j 2 := by
    simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
          pauliMulPhase, pauliMulIdx]
  have h23 : localMul (pauliOp j 2) (pauliOp j 3) = Complex.I • pauliOp j 1 := by
    simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
          pauliMulPhase, pauliMulIdx]
  have h32 : localMul (pauliOp j 3) (pauliOp j 2) = (-Complex.I) • pauliOp j 1 := by
    simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
          pauliMulPhase, pauliMulIdx]
  simp only [wOp, localMul_add_left, localMul_add_right, localMul_smul_left, localMul_smul_right,
    h13, h31, h23, h32]
  ext p; simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]; ring

lemma wOp_conj_Z {wx wy : ℝ} (hw : wx ^ 2 + wy ^ 2 = 1) (j : ℤ) :
    localMul (localMul (wOp wx wy j) (pauliOp j 3)) (wOp wx wy j) = -pauliOp j 3 := by
  rw [wOp_anticomm_Z, localMul_neg_left, localMul_assoc, wOp_sq hw j, localMul_one_right]

lemma wOp_conj_eOp {wx wy : ℝ} (hw : wx ^ 2 + wy ^ 2 = 1) (h : ℝ) (j : ℤ) :
    ∃ wx' wy' : ℝ, wx' ^ 2 + wy' ^ 2 = 1 ∧
      localMul (localMul (wOp wx wy j) (eOp h j)) (wOp wx wy j) = wOp wx' wy' j := by
  refine ⟨(wx ^ 2 - wy ^ 2) * Real.sin (2 * h) + 2 * wx * wy * Real.cos (2 * h),
          2 * wx * wy * Real.sin (2 * h) - (wx ^ 2 - wy ^ 2) * Real.cos (2 * h), ?_, ?_⟩
  · have hsc := Real.sin_sq_add_cos_sq (2 * h)
    calc ((wx ^ 2 - wy ^ 2) * Real.sin (2 * h) + 2 * wx * wy * Real.cos (2 * h)) ^ 2 +
          (2 * wx * wy * Real.sin (2 * h) - (wx ^ 2 - wy ^ 2) * Real.cos (2 * h)) ^ 2
        = (wx ^ 2 + wy ^ 2) ^ 2 * (Real.sin (2 * h) ^ 2 + Real.cos (2 * h) ^ 2) := by ring
      _ = 1 := by rw [hw, hsc]; norm_num
  · have h12 : localMul (pauliOp j 1) (pauliOp j 2) = Complex.I • pauliOp j 3 := by
      simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
            pauliMulPhase, pauliMulIdx]
    have h21 : localMul (pauliOp j 2) (pauliOp j 1) = (-Complex.I) • pauliOp j 3 := by
      simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
            pauliMulPhase, pauliMulIdx]
    have h31 : localMul (pauliOp j 3) (pauliOp j 1) = Complex.I • pauliOp j 2 := by
      simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
            pauliMulPhase, pauliMulIdx]
    have h32 : localMul (pauliOp j 3) (pauliOp j 2) = (-Complex.I) • pauliOp j 1 := by
      simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
            pauliMulPhase, pauliMulIdx]
    simp only [wOp, eOp, localMul_add_left, localMul_add_right, localMul_smul_left,
      localMul_smul_right, pauliOp_sq, h12, h21, h31, h32, localMul_one_left]
    ext p
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    simp only [hI2]
    ring

lemma localMul_comm_of_disjoint_interval {A B : LocalOpInf} {a1 b1 a2 b2 : ℤ}
    (hA : SupportInInterval A a1 b1) (hB : SupportInInterval B a2 b2)
    (hdisj : b1 < a2 ∨ b2 < a1) :
    localMul A B = localMul B A := by
  apply localMul_comm_of_disjoint_support
  intro p hp q hq
  rw [Finset.disjoint_left]
  intro j hjp hjq
  have hpj := hA p hp j (Finsupp.mem_support_iff.mp hjp)
  have hqj := hB q hq j (Finsupp.mem_support_iff.mp hjq)
  omega

lemma pauliOp_supportInInterval (j : ℤ) (a : Fin 4) : SupportInInterval (pauliOp j a) j j := by
  intro p hp k hk
  have hp_eq : p = pauliSite j a := by
    simpa [pauliOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hp
  subst hp_eq
  by_cases hkj : k = j
  · subst hkj; exact ⟨le_rfl, le_rfl⟩
  · exact absurd (pauliSite_apply_ne hkj a) hk

lemma eOp_supportInInterval (h : ℝ) (j : ℤ) : SupportInInterval (eOp h j) j j := by
  intro p hp k hk
  unfold eOp at hp
  rcases Finset.mem_union.mp (Finsupp.support_add hp) with h1 | h2
  · have h1' : p ∈ (pauliOp j 1).support :=
      Finsupp.mem_support_iff.mpr (fun h0 => (Finsupp.mem_support_iff.mp h1) (by simp [h0]))
    exact pauliOp_supportInInterval j 1 p h1' k hk
  · have h2' : p ∈ (pauliOp j 2).support :=
      Finsupp.mem_support_iff.mpr (fun h0 => (Finsupp.mem_support_iff.mp h2) (by simp [h0]))
    exact pauliOp_supportInInterval j 2 p h2' k hk

lemma uOp_supportInInterval (b : ℝ) (j : ℤ) : SupportInInterval (uOp b j) j j := by
  intro p hp k hk
  unfold uOp at hp
  rw [sub_eq_add_neg] at hp
  rcases Finset.mem_union.mp (Finsupp.support_add hp) with h1 | h2
  · have h1' : p ∈ (pauliOp j 3).support :=
      Finsupp.mem_support_iff.mpr (fun h0 => (Finsupp.mem_support_iff.mp h1) (by simp [h0]))
    exact pauliOp_supportInInterval j 3 p h1' k hk
  · have h2' : p ∈ (pauliOp j 2).support :=
      Finsupp.mem_support_iff.mpr (fun h0 => (Finsupp.mem_support_iff.mp h2) (by simp [h0]))
    exact pauliOp_supportInInterval j 2 p h2' k hk

lemma wOp_supportInInterval (wx wy : ℝ) (j : ℤ) : SupportInInterval (wOp wx wy j) j j := by
  intro p hp k hk
  unfold wOp at hp
  rcases Finset.mem_union.mp (Finsupp.support_add hp) with h1 | h2
  · have h1' : p ∈ (pauliOp j 1).support :=
      Finsupp.mem_support_iff.mpr (fun h0 => (Finsupp.mem_support_iff.mp h1) (by simp [h0]))
    exact pauliOp_supportInInterval j 1 p h1' k hk
  · have h2' : p ∈ (pauliOp j 2).support :=
      Finsupp.mem_support_iff.mpr (fun h0 => (Finsupp.mem_support_iff.mp h2) (by simp [h0]))
    exact pauliOp_supportInInterval j 2 p h2' k hk

lemma conjM_supportInInterval (b h : ℝ) {A : LocalOpInf} {lo hi : ℤ}
    (hA : SupportInInterval A lo hi) :
    SupportInInterval (conjM b h A) lo hi := by
  intro q hq j hj
  by_contra hnot
  have h0 : ∀ p ∈ A.support, p j = 0 := fun p hp => by
    by_contra hpj; exact hnot (hA p hp j hpj)
  exact hj (conjM_eq_zero_at b h h0 q hq)

lemma conjMInv_supportInInterval (b h : ℝ) {A : LocalOpInf} {lo hi : ℤ}
    (hA : SupportInInterval A lo hi) :
    SupportInInterval (conjMInv b h A) lo hi := by
  intro q hq j hj
  by_contra hnot
  have h0 : ∀ p ∈ A.support, p j = 0 := fun p hp => by
    by_contra hpj; exact hnot (hA p hp j hpj)
  exact hj (conjMInv_eq_zero_at b h h0 q hq)

lemma shiftOpInf_supportInInterval (k : ℤ) {A : LocalOpInf} {lo hi : ℤ}
    (hA : SupportInInterval A lo hi) :
    SupportInInterval (shiftOpInf k A) (lo + k) (hi + k) := by
  intro q hq j hj
  rw [Finsupp.mem_support_iff, shiftOpInf_apply] at hq
  have h1 := hA _ (Finsupp.mem_support_iff.mpr hq) (j - k) (by
    rw [shiftPauli_apply]; simpa using hj)
  omega

lemma localMul_supportInInterval {A B : LocalOpInf} {lo hi : ℤ}
    (hA : SupportInInterval A lo hi) (hB : SupportInInterval B lo hi) :
    SupportInInterval (localMul A B) lo hi := by
  intro r hr j hj
  obtain ⟨p, hp, q, hq, rfl⟩ := localMul_mem_support hr
  rw [pauliStringMul_snd_apply] at hj
  by_cases hpj : p j = 0
  · rw [hpj, pauliMulIdx_zero_left] at hj; exact hB q hq j hj
  · exact hA p hp j hpj

lemma localStar_supportInInterval {A : LocalOpInf} {lo hi : ℤ}
    (hA : SupportInInterval A lo hi) :
    SupportInInterval (localStar A) lo hi := by
  intro p hp j hj
  rw [Finsupp.mem_support_iff, localStar_apply] at hp
  exact hA p (Finsupp.mem_support_iff.mpr (by simpa using hp)) j hj

lemma IsUnitaryOp.localMul_unitary {A B : LocalOpInf}
    (hA : IsUnitaryOp A) (hB : IsUnitaryOp B) : IsUnitaryOp (localMul A B) := by
  constructor
  · rw [localStar_localMul, localMul_assoc, ← localMul_assoc (localStar A), hA.1,
        localMul_one_left, hB.1]
  · rw [localStar_localMul, localMul_assoc, ← localMul_assoc B, hB.2,
        localMul_one_left, hA.2]

lemma IsUnitaryOp.conjM_unitary {A : LocalOpInf} (b h : ℝ) (hA : IsUnitaryOp A) :
    IsUnitaryOp (conjM b h A) :=
  ⟨by rw [← conjM_localStar, ← conjM_localMul, hA.1, conjM_one],
   by rw [← conjM_localStar, ← conjM_localMul, hA.2, conjM_one]⟩

lemma IsUnitaryOp.conjMInv_unitary {A : LocalOpInf} (b h : ℝ) (hA : IsUnitaryOp A) :
    IsUnitaryOp (conjMInv b h A) :=
  ⟨by rw [← conjMInv_localStar, ← conjMInv_localMul, hA.1, conjMInv_one],
   by rw [← conjMInv_localStar, ← conjMInv_localMul, hA.2, conjMInv_one]⟩

lemma IsUnitaryOp.shift_unitary {A : LocalOpInf} (k : ℤ) (hA : IsUnitaryOp A) :
    IsUnitaryOp (shiftOpInf k A) :=
  ⟨by rw [← shiftOpInf_localStar, ← shiftOpInf_localMul, hA.1, oneOp, shiftOpInf_single, shiftPauli_zero_op],
   by rw [← shiftOpInf_localStar, ← shiftOpInf_localMul, hA.2, oneOp, shiftOpInf_single, shiftPauli_zero_op]⟩

lemma IsUnitaryOp.ne_zero {A : LocalOpInf} (hA : IsUnitaryOp A) : A ≠ 0 := by
  intro h0; have := hA.1; rw [h0, localMul_zero_right] at this
  have h1 : (oneOp : LocalOpInf) 0 = 1 := by simp [oneOp]
  rw [← this] at h1; simp at h1

lemma pauliOp_unitary (j : ℤ) (a : Fin 4) : IsUnitaryOp (pauliOp j a) :=
  ⟨by rw [localStar_pauliOp, pauliOp_sq], by rw [localStar_pauliOp, pauliOp_sq]⟩

lemma eOp_unitary (h : ℝ) (j : ℤ) : IsUnitaryOp (eOp h j) :=
  ⟨by rw [eOp_localStar, eOp_sq], by rw [eOp_localStar, eOp_sq]⟩

lemma uOp_unitary (b : ℝ) (j : ℤ) : IsUnitaryOp (uOp b j) :=
  ⟨by rw [uOp_localStar, uOp_sq], by rw [uOp_localStar, uOp_sq]⟩

/-- Action of `conjD` on a 3-site string `Z_0 ⊗ a_1 ⊗ b_2` with `a, b ∈ {1, 2}`. -/
lemma conjD_Z0_inPlane_inPlane (a b : Fin 4) (ha : isInPlane a = true) (hb : isInPlane b = true) :
    conjD (localMul (localMul (pauliOp 0 3) (pauliOp 1 a)) (pauliOp 2 b)) =
      -localMul (localMul (localMul (pauliOp 1 a) (pauliOp 1 3))
                          (localMul (pauliOp 2 b) (pauliOp 2 3)))
                (pauliOp 3 3) := by
  let p : PauliStringInf := pauliSite 0 3 + pauliSite 1 a + pauliSite 2 b
  have hp_val : p 0 = 3 ∧ p 1 = a ∧ p 2 = b ∧ ∀ k : ℤ, k ≠ 0 → k ≠ 1 → k ≠ 2 → p k = 0 := by
    refine ⟨?_, ?_, ?_, fun k h0 h1 h2 => ?_⟩
    · simp [p, pauliSite_apply_same, pauliSite_apply_ne]
    · simp [p, pauliSite_apply_same, pauliSite_apply_ne]
    · simp [p, pauliSite_apply_same, pauliSite_apply_ne]
    · simp [p, pauliSite_apply_ne, h0, h1, h2]
  have hmul_lhs : localMul (localMul (pauliOp 0 3) (pauliOp 1 a)) (pauliOp 2 b) =
      Finsupp.single p 1 := by
    simp only [pauliOp, localMul_single_single, one_mul, mul_one]
    have h12 : pauliStringMul (pauliSite 0 3) (pauliSite 1 a) = (1, pauliSite 0 3 + pauliSite 1 a) := by
      apply Prod.ext
      · rw [pauliStringMul_pauliSite_right]; simp [pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0), pauliMulPhase]
      · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
        by_cases hk0 : k = 0
        · subst hk0; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1), pauliMulIdx_zero_right]
        · simp [pauliSite_apply_ne hk0, pauliMulIdx_zero_left]
    rw [h12]
    have h123 : pauliStringMul (pauliSite 0 3 + pauliSite 1 a) (pauliSite 2 b) = (1, p) := by
      apply Prod.ext
      · rw [pauliStringMul_pauliSite_right]
        simp [pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 0),
              pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulPhase]
      · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply, p]
        by_cases hk2 : k = 2
        · subst hk2
          simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 0),
                pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulIdx_zero_left]
        · simp [pauliSite_apply_ne hk2, pauliMulIdx_zero_right]
    rw [h123]; simp
  have hS : p.support ∪ p.support.image (· - 1) ⊆
      ({0, 1, 2} ∪ ({0, 1, 2} : Finset ℤ).image (· - 1) : Finset ℤ) := by
    have hps : p.support ⊆ ({0, 1, 2} : Finset ℤ) := by
      intro x hx
      have hx0 : p x ≠ 0 := Finsupp.mem_support_iff.mp hx
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hx0 (hp_val.2.2.2 x hnot.1 hnot.2.1 hnot.2.2)
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Or.inl (hps hx)
    · exact Or.inr ⟨y, hps hy, rfl⟩
  have hpair := conjDPauliPair_eq_applyBonds_of_subset hS
  have hsort : (({0, 1, 2} : Finset ℤ) ∪ ({0, 1, 2} : Finset ℤ).image (· - 1)).sort (· ≤ ·) =
      [-1, 0, 1, 2] := by
    have hset : ({0, 1, 2} : Finset ℤ) ∪ ({0, 1, 2} : Finset ℤ).image (· - 1) = {-1, 0, 1, 2} := by
      ext x; simp; omega
    rw [hset]
    apply (List.perm_iff_count.mpr _).eq_of_pairwise (fun _ _ _ _ => le_antisymm)
      (Finset.pairwise_sort _ _) (by simp)
    intro x
    have hnd1 := Finset.sort_nodup ({-1, 0, 1, 2} : Finset ℤ) (· ≤ ·)
    have hnd2 : ([-1, 0, 1, 2] : List ℤ).Nodup := by simp
    by_cases hx : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2
    · have h1 : x ∈ ({-1, 0, 1, 2} : Finset ℤ).sort (· ≤ ·) := by simp [hx]
      have h2 : x ∈ ([-1, 0, 1, 2] : List ℤ) := by simp [hx]
      rw [List.count_eq_one_of_mem hnd1 h1, List.count_eq_one_of_mem hnd2 h2]
    · have h1 : x ∉ ({-1, 0, 1, 2} : Finset ℤ).sort (· ≤ ·) := by simp [hx]
      have h2 : x ∉ ([-1, 0, 1, 2] : List ℤ) := by simp [hx]
      rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
  rw [hmul_lhs, conjD_single, one_smul, conjDPauli_eq_single_pair, hpair, hsort]
  have ha_cases : a = 1 ∨ a = 2 := by generalize a = y at ha ⊢; fin_cases y <;> simp [isInPlane] at ha ⊢
  have hb_cases : b = 1 ∨ b = 2 := by generalize b = y at hb ⊢; fin_cases y <;> simp [isInPlane] at hb ⊢
  have hpair_eval : conjDPauliPair p =
      (-(pauliMulPhase a 3 * pauliMulPhase b 3),
       pauliSite 1 (pauliMulIdx a 3) + pauliSite 2 (pauliMulIdx b 3) + pauliSite 3 3) := by
    rw [hpair, hsort]
    have hp0 : p 0 = 3 := hp_val.1
    have hp1 : p 1 = a := hp_val.2.1
    have hp2 : p 2 = b := hp_val.2.2.1
    have hp_other : ∀ k : ℤ, k ≠ 0 → k ≠ 1 → k ≠ 2 → p k = 0 := hp_val.2.2.2
    have hstep0 : conjDBond (-1) p = (1, p) := by
      have hm1 : p (-1) = 0 := hp_other (-1) (by omega) (by omega) (by omega)
      simp [conjDBond, hm1, hp0, isInPlane]
    have hstep1 : conjDBond 0 p =
        (Complex.I * pauliMulPhase 3 3 * pauliMulPhase a 3,
         pauliSite 1 (pauliMulIdx a 3) + pauliSite 2 b) := by
      unfold conjDBond
      have hne : (isInPlane (p 0) != isInPlane (p 1)) = true := by
        rw [hp0, hp1, ha]; decide
      rw [show (0 : ℤ) + 1 = 1 by omega, ite_eq_left hne]
      apply Prod.ext
      · simp only [pauliStringMul_pauliSite_right, hp0, hp1, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0),
          pauliMulIdx_zero_right, pauliStringMul_snd_apply]
      · ext k
        simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
        by_cases hk0 : k = 0
        · subst hk0; simp [hp0, pauliSite_apply_same, pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1),
            pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 2), pauliMulIdx_self]
        · by_cases hk1 : k = 1
          · subst hk1; simp [hp1, pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0),
              pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 2), pauliMulIdx_zero_right]
          · by_cases hk2 : k = 2
            · subst hk2; simp [hp2, pauliSite_apply_same, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 0),
                pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulIdx_zero_right]
            · simp [hp_other k hk0 hk1 hk2, pauliSite_apply_ne hk0, pauliSite_apply_ne hk1,
                pauliSite_apply_ne hk2, pauliMulIdx_zero_right]
    have hstep2 : conjDBond 1 (pauliSite 1 (pauliMulIdx a 3) + pauliSite 2 b) =
        (1, pauliSite 1 (pauliMulIdx a 3) + pauliSite 2 b) := by
      have hin1 : isInPlane (pauliMulIdx a 3) = true := by rcases ha_cases with rfl | rfl <;> decide
      simp [conjDBond, pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 2),
        pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), hin1, hb]
    have hstep3 : conjDBond 2 (pauliSite 1 (pauliMulIdx a 3) + pauliSite 2 b) =
        (Complex.I * pauliMulPhase b 3 * pauliMulPhase 0 3,
         pauliSite 1 (pauliMulIdx a 3) + pauliSite 2 (pauliMulIdx b 3) + pauliSite 3 3) := by
      unfold conjDBond
      have hne : (isInPlane ((pauliSite 1 (pauliMulIdx a 3) + pauliSite 2 b) 2) !=
          isInPlane ((pauliSite 1 (pauliMulIdx a 3) + pauliSite 2 b) 3)) = true := by
        simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1),
          pauliSite_apply_ne (by omega : (3 : ℤ) ≠ 1), pauliSite_apply_ne (by omega : (3 : ℤ) ≠ 2),
          isInPlane]
        rcases hb_cases with rfl | rfl <;> decide
      rw [show (2 : ℤ) + 1 = 3 by omega, ite_eq_left hne]
      apply Prod.ext
      · simp only [pauliStringMul_pauliSite_right, pauliStringMul_snd_apply, Finsupp.add_apply,
          pauliSite_apply_same, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1),
          pauliSite_apply_ne (by omega : (3 : ℤ) ≠ 1), pauliSite_apply_ne (by omega : (3 : ℤ) ≠ 2),
          zero_add, add_zero, pauliMulIdx_zero_right, pauliMulPhase, mul_one]
      · ext k
        simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
        by_cases hk1 : k = 1
        · subst hk1; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 2),
            pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 3), pauliMulIdx_zero_right]
        · by_cases hk2 : k = 2
          · subst hk2; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1),
              pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 3), pauliMulIdx_zero_right]
          · by_cases hk3 : k = 3
            · subst hk3; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (3 : ℤ) ≠ 1),
                pauliSite_apply_ne (by omega : (3 : ℤ) ≠ 2), pauliMulIdx_zero_left]
            · simp [pauliSite_apply_ne hk1, pauliSite_apply_ne hk2, pauliSite_apply_ne hk3,
                pauliMulIdx_zero_right]
    simp only [applyBonds_cons, hstep0, hstep1, hstep2, hstep3]
    have hnil : ∀ q : PauliStringInf, applyBonds [] q = (1, q) := fun _ => rfl
    rw [hnil]
    apply Prod.ext
    · rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl <;>
        (simp only [pauliMulPhase]; ring_nf; norm_num [Complex.I_sq])
    · rfl
  rw [← hsort, ← hpair, hpair_eval]
  have hmul_rhs : localMul (localMul (localMul (pauliOp 1 a) (pauliOp 1 3))
                                     (localMul (pauliOp 2 b) (pauliOp 2 3)))
                           (pauliOp 3 3) =
      Finsupp.single (pauliSite 1 (pauliMulIdx a 3) + pauliSite 2 (pauliMulIdx b 3) + pauliSite 3 3)
        (pauliMulPhase a 3 * pauliMulPhase b 3) := by
    simp only [pauliOp, localMul_single_single, one_mul, mul_one, pauliStringMul_pauliSite_same_site]
    have h12 : pauliStringMul (pauliSite 1 (pauliMulIdx a 3)) (pauliSite 2 (pauliMulIdx b 3)) =
        (1, pauliSite 1 (pauliMulIdx a 3) + pauliSite 2 (pauliMulIdx b 3)) := by
      apply Prod.ext
      · rw [pauliStringMul_pauliSite_right]; simp [pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulPhase]
      · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
        by_cases hk1 : k = 1
        · subst hk1; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 2), pauliMulIdx_zero_right]
        · simp [pauliSite_apply_ne hk1, pauliMulIdx_zero_left]
    rw [h12]
    have h123 : pauliStringMul (pauliSite 1 (pauliMulIdx a 3) + pauliSite 2 (pauliMulIdx b 3)) (pauliSite 3 3) =
        (1, pauliSite 1 (pauliMulIdx a 3) + pauliSite 2 (pauliMulIdx b 3) + pauliSite 3 3) := by
      apply Prod.ext
      · rw [pauliStringMul_pauliSite_right]
        simp [pauliSite_apply_ne (by omega : (3 : ℤ) ≠ 1),
              pauliSite_apply_ne (by omega : (3 : ℤ) ≠ 2), pauliMulPhase]
      · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
        by_cases hk3 : k = 3
        · subst hk3
          simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (3 : ℤ) ≠ 1),
                pauliSite_apply_ne (by omega : (3 : ℤ) ≠ 2), pauliMulIdx_zero_left]
        · simp [pauliSite_apply_ne hk3, pauliMulIdx_zero_right]
    rw [h123]; simp
  rw [hmul_rhs, Finsupp.single_neg]

/-- Action of `conjD` on a 3-site operator `Z_0 ⊗ q_1 ⊗ e_2` when `q_1` is supported on `{1}`
and contains only `X, Y`. -/
lemma conjD_Z0_eq1_e2 (h : ℝ) (c1 c2 : ℂ) :
    let q1 := c1 • pauliOp 1 1 + c2 • pauliOp 1 2
    conjD (localMul (localMul (pauliOp 0 3) q1) (eOp h 2)) =
      -localMul (localMul (localMul q1 (pauliOp 1 3))
                          (localMul (eOp h 2) (pauliOp 2 3)))
                (pauliOp 3 3) := by
  intro q1
  have h11 := conjD_Z0_inPlane_inPlane 1 1 (by decide) (by decide)
  have h12 := conjD_Z0_inPlane_inPlane 1 2 (by decide) (by decide)
  have h21 := conjD_Z0_inPlane_inPlane 2 1 (by decide) (by decide)
  have h22 := conjD_Z0_inPlane_inPlane 2 2 (by decide) (by decide)
  simp only [q1, eOp, localMul_add_left, localMul_add_right, localMul_smul_left,
    localMul_smul_right, conjD_add, conjD_smul, h11, h12, h21, h22]
  ext p
  simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- `conjD` commutes with multiplying by `pauliOp j 3` (since `conjD` only inserts `Z`s). -/
lemma conjD_localMul_pauliOp_Z_left (j : ℤ) (A : LocalOpInf) :
    conjD (localMul (pauliOp j 3) A) = localMul (pauliOp j 3) (conjD A) := by
  rw [conjD_localMul, conjD_pauliOp_Z]

lemma conjD_localMul_pauliOp_Z_right (j : ℤ) (A : LocalOpInf) :
    conjD (localMul A (pauliOp j 3)) = localMul (conjD A) (pauliOp j 3) := by
  rw [conjD_localMul, conjD_pauliOp_Z]

/-- Action of `alphaOp b h` on `pauliOp j 3`:
`alphaOp b h Z_j = cos(2b) Z_j - sin(2b) Z_{j-1} e_j Z_{j+1}`. -/
lemma alphaOp_pauliOp_Z (b h : ℝ) (j : ℤ) :
    alphaOp b h (pauliOp j 3) =
      (Real.cos (2 * b) : ℂ) • pauliOp j 3 -
      (Real.sin (2 * b) : ℂ) •
        localMul (localMul (pauliOp (j - 1) 3) (eOp h j)) (pauliOp (j + 1) 3) := by
  have hD_in : ∀ (a : Fin 4), isInPlane a = true →
      conjD (pauliOp j a) =
        -localMul (localMul (pauliOp (j - 1) 3) (pauliOp j a)) (pauliOp (j + 1) 3) := by
    intro a ha
    have hS : (pauliSite j a).support ∪ (pauliSite j a).support.image (· - 1) ⊆
        ({j} ∪ ({j} : Finset ℤ).image (· - 1) : Finset ℤ) := by
      intro x hx
      have hsub := pauliSite_support_subset j a
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact Or.inl (Finset.mem_singleton.mp (hsub hx))
      · exact Or.inr ⟨j, rfl, by rw [Finset.mem_singleton.mp (hsub hy)]⟩
    have hpair := conjDPauliPair_eq_applyBonds_of_subset hS
    have hsort : (({j} : Finset ℤ) ∪ ({j} : Finset ℤ).image (· - 1)).sort (· ≤ ·) =
        [j - 1, j] := by
      have : ({j} : Finset ℤ) ∪ ({j} : Finset ℤ).image (· - 1) = {j - 1, j} := by
        ext x; simp; omega
      rw [this]
      apply (List.perm_iff_count.mpr _).eq_of_pairwise (fun _ _ _ _ => le_antisymm)
        (Finset.pairwise_sort _ _) (by simp)
      intro x
      have hnd1 := Finset.sort_nodup ({j - 1, j} : Finset ℤ) (· ≤ ·)
      have hnd2 : ([j - 1, j] : List ℤ).Nodup := by simp
      by_cases hx : x = j - 1 ∨ x = j
      · have h1 : x ∈ ({j - 1, j} : Finset ℤ).sort (· ≤ ·) := by simp [hx]
        have h2 : x ∈ ([j - 1, j] : List ℤ) := by simp [hx]
        rw [List.count_eq_one_of_mem hnd1 h1, List.count_eq_one_of_mem hnd2 h2]
      · have h1 : x ∉ ({j - 1, j} : Finset ℤ).sort (· ≤ ·) := by simp [hx]
        have h2 : x ∉ ([j - 1, j] : List ℤ) := by simp [hx]
        rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
    have ha_cases : a = 1 ∨ a = 2 := by generalize a = y at ha ⊢; fin_cases y <;> simp [isInPlane] at ha ⊢
    rw [pauliOp, conjD_single, one_smul, conjDPauli_eq_single_pair, hpair, hsort]
    have hmul_rhs : localMul (localMul (pauliOp (j - 1) 3) (pauliOp j a)) (pauliOp (j + 1) 3) =
        Finsupp.single (pauliSite (j - 1) 3 + pauliSite j a + pauliSite (j + 1) 3) 1 := by
      simp only [pauliOp, localMul_single_single, one_mul, mul_one]
      have h12 : pauliStringMul (pauliSite (j - 1) 3) (pauliSite j a) =
          (1, pauliSite (j - 1) 3 + pauliSite j a) := by
        apply Prod.ext
        · rw [pauliStringMul_pauliSite_right]; simp [pauliSite_apply_ne (by omega : j ≠ j - 1), pauliMulPhase]
        · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
          by_cases hk : k = j - 1
          · subst hk; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : j - 1 ≠ j), pauliMulIdx_zero_right]
          · simp [pauliSite_apply_ne hk, pauliMulIdx_zero_left]
      rw [h12]
      have h123 : pauliStringMul (pauliSite (j - 1) 3 + pauliSite j a) (pauliSite (j + 1) 3) =
          (1, pauliSite (j - 1) 3 + pauliSite j a + pauliSite (j + 1) 3) := by
        apply Prod.ext
        · rw [pauliStringMul_pauliSite_right]
          simp [pauliSite_apply_ne (by omega : j + 1 ≠ j - 1),
                pauliSite_apply_ne (by omega : j + 1 ≠ j), pauliMulPhase]
        · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
          by_cases hk : k = j + 1
          · subst hk
            simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : j + 1 ≠ j - 1),
                  pauliSite_apply_ne (by omega : j + 1 ≠ j), pauliMulIdx_zero_left]
          · simp [pauliSite_apply_ne hk, pauliMulIdx_zero_right]
      simp [h123]
    unfold pauliOp at hmul_rhs ⊢; rw [hmul_rhs, ← Finsupp.single_neg]
    have hpair_eval : applyBonds [j - 1, j] (pauliSite j a) =
        (-1, pauliSite (j - 1) 3 + pauliSite j a + pauliSite (j + 1) 3) := by
      have hst0 : conjDBond (j - 1) (pauliSite j a) =
          (Complex.I * pauliMulPhase a 3, pauliSite (j - 1) 3 + pauliSite j (pauliMulIdx a 3)) := by
        unfold conjDBond
        have hne : (isInPlane ((pauliSite j a) (j - 1)) != isInPlane ((pauliSite j a) ((j - 1) + 1))) = true := by
          rw [show (j - 1) + 1 = j by omega, pauliSite_apply_ne (by omega : j - 1 ≠ j),
              pauliSite_apply_same]; rcases ha_cases with rfl | rfl <;> decide
        rw [ite_eq_left hne, show (j - 1) + 1 = j by omega]
        apply Prod.ext
        · simp only [pauliStringMul_pauliSite_right, pauliStringMul_snd_apply,
            pauliSite_apply_same, pauliSite_apply_ne (by omega : j - 1 ≠ j),
            pauliSite_apply_ne (by omega : j ≠ j - 1), pauliMulIdx_zero_right]
          rcases ha_cases with rfl | rfl <;> simp [pauliMulPhase]
        · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
          by_cases h0 : k = j - 1
          · subst h0; simp only [pauliSite_apply_same, pauliSite_apply_ne (by omega : j - 1 ≠ j),
              pauliMulIdx_zero_left, pauliMulIdx_zero_right]; rfl
          · by_cases h1 : k = j
            · subst h1; simp only [pauliSite_apply_same, pauliSite_apply_ne (by omega : k ≠ k - 1), pauliMulIdx_zero_right]; norm_num
            · simp [pauliSite_apply_ne h0, pauliSite_apply_ne h1, pauliMulIdx_zero_right]
      have hst1 : conjDBond j (pauliSite (j - 1) 3 + pauliSite j (pauliMulIdx a 3)) =
          (Complex.I * pauliMulPhase (pauliMulIdx a 3) 3,
           pauliSite (j - 1) 3 + pauliSite j a + pauliSite (j + 1) 3) := by
        unfold conjDBond
        have hne : (isInPlane ((pauliSite (j - 1) 3 + pauliSite j (pauliMulIdx a 3)) j) !=
            isInPlane ((pauliSite (j - 1) 3 + pauliSite j (pauliMulIdx a 3)) (j + 1))) = true := by
          simp only [Finsupp.add_apply, pauliSite_apply_same,
            pauliSite_apply_ne (by omega : j ≠ j - 1),
            pauliSite_apply_ne (by omega : j + 1 ≠ j - 1),
            pauliSite_apply_ne (by omega : j + 1 ≠ j), zero_add, add_zero]
          rcases ha_cases with rfl | rfl <;> decide
        rw [ite_eq_left hne]
        apply Prod.ext
        · simp only [pauliStringMul_pauliSite_right, pauliStringMul_snd_apply, Finsupp.add_apply,
            pauliSite_apply_same, pauliSite_apply_ne (by omega : j ≠ j - 1),
            pauliSite_apply_ne (by omega : j + 1 ≠ j - 1),
            pauliSite_apply_ne (by omega : j + 1 ≠ j),
            zero_add, add_zero, pauliMulIdx_zero_right, pauliMulPhase, mul_one]
        · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
          by_cases h0 : k = j - 1
          · subst h0; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : j - 1 ≠ j),
              pauliSite_apply_ne (by omega : j - 1 ≠ j + 1), pauliMulIdx_zero_right]
          · by_cases h1 : k = j
            · subst h1; simp only [pauliSite_apply_same, pauliSite_apply_ne (by omega : k ≠ k - 1),
                pauliSite_apply_ne (by omega : k ≠ k + 1), zero_add, add_zero, pauliMulIdx_zero_right, pauliMulIdx_assoc, pauliMulIdx_self]
            · by_cases h2 : k = j + 1
              · subst h2; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : j + 1 ≠ j - 1),
                  pauliSite_apply_ne (by omega : j + 1 ≠ j), pauliMulIdx_zero_left]
              · simp [pauliSite_apply_ne h0, pauliSite_apply_ne h1, pauliSite_apply_ne h2,
                  pauliMulIdx_zero_right]
      simp only [applyBonds_cons, hst0, hst1]
      have hnil : ∀ q : PauliStringInf, applyBonds [] q = (1, q) := fun _ => rfl
      rw [hnil]
      apply Prod.ext
      · rcases ha_cases with rfl | rfl <;>
          (simp only [pauliMulPhase, pauliMulIdx]; ring_nf; norm_num [Complex.I_sq])
      · rfl
    rw [hpair_eval]
  rw [alphaOp, conjM_pauliOp_Z, conjD_add, conjD_smul, conjD_smul, conjD_pauliOp_Z]
  have hDe : conjD (eOp h j) =
      -localMul (localMul (pauliOp (j - 1) 3) (eOp h j)) (pauliOp (j + 1) 3) := by
    simp only [eOp, conjD_add, conjD_smul, localMul_add_left, localMul_add_right,
      localMul_smul_left, localMul_smul_right, hD_in 1 (by decide), hD_in 2 (by decide)]
    ext p; simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  rw [hDe, smul_neg, ← sub_eq_add_neg]


end AlphaOp
end StrongETHCircuits.NoLocalCons
