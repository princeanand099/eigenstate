import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part11c

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section ThmNoIntegInf

set_option maxHeartbeats 1000000 in
open scoped Classical in
lemma thm_nointeg_contra_of_A_ne (b h : ℝ)
    (hc : Real.cos (2 * b) ≠ 0) (hs : Real.sin (2 * b) ≠ 0) (hsh : Real.sin (2 * h) ≠ 0)
    (lam : ℂ) (hlam_norm : ‖lam‖ = 1)
    (W0 : ℕ) (hW0_ge2 : 2 ≤ W0)
    (Q' A' B' : LocalOpInf)
    (hQ'_eig : ∀ p, transInvCoeff (alphaOp b h Q') p = lam * transInvCoeff Q' p)
    (hQ'_min : ∀ p ∈ Q'.support, ∃ hp : p.support.Nonempty, p.support.min' hp = 0)
    (hQ'_range : ∀ p ∈ Q'.support, pauliRange p ≤ W0)
    (hQ'_W : filterOp (fun p => pauliRange p = W0) Q' =
      localMul (localMul (uOp b 0) A') (pauliOp ((W0 : ℤ) - 1) 3) +
      localMul (localMul (pauliOp 0 3) B') (uOp b ((W0 : ℤ) - 1)))
    (hA'_supp : SupportInInterval A' 1 (((W0 : ℤ) - 1) - 1))
    (hB'_supp : SupportInInterval B' 1 (((W0 : ℤ) - 1) - 1))
    (hA'_ne : A' ≠ 0) : False := by
  let r_end : ℤ := (W0 : ℤ) - 1
  have h0r : (0 : ℤ) ≠ r_end := by omega
  have hmul3_single := thm_nointeg_mul3_single r_end h0r
  have hQ'_W : filterOp (fun p => pauliRange p = W0) Q' =
      localMul (localMul (uOp b 0) A') (pauliOp r_end 3) +
      localMul (localMul (pauliOp 0 3) B') (uOp b r_end) := hQ'_W
  let P (t : PauliStringInf) : Prop :=
    (∀ j, t j ≠ 0 → 1 ≤ j ∧ j ≤ (W0 : ℤ)) ∧ isInPlane (t 1) = true ∧ t (W0 : ℤ) = 3
  let : DecidablePred P := Classical.decPred P
  have hsn_ne : (Real.sin (2 * b) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hsh_ne : (Real.sin (2 * h) : ℂ) ≠ 0 := by exact_mod_cast hsh
  let M1 : LocalOpInf := conjM b h A'
  have hM1_supp : SupportInInterval M1 1 (r_end - 1) := conjM_supportInInterval b h hA'_supp
  let LHS_raw : LocalOpInf := conjD (localMul (localMul (pauliOp 0 3) M1) (eOp h r_end))
  let RHS : LocalOpInf := (-lam) • localMul (localMul (pauliOp 1 2) (shiftOpInf 1 A')) (pauliOp (W0 : ℤ) 3)
  -- Every string in RHS.support satisfies P
  have hRHS_P : ∀ t ∈ RHS.support, P t := by
    intro t ht
    have hSA_supp : SupportInInterval (shiftOpInf 1 A') 2 r_end := by
      intro q hq k hk
      have := shiftOpInf_supportInInterval 1 hA'_supp q hq k hk
      omega
    have ht_ne : localMul (localMul (pauliOp 1 2) (shiftOpInf 1 A')) (pauliOp (W0 : ℤ) 3) t ≠ 0 := by
      have := Finsupp.mem_support_iff.mp ht; simp [RHS] at this; exact this.2
    have h1 : ∀ q ∈ (localMul (localMul (pauliOp 1 2) (shiftOpInf 1 A')) (pauliOp (W0 : ℤ) 3)).support,
        P q := by
      intro q hq
      have hSA_sum : shiftOpInf 1 A' = ∑ p ∈ (shiftOpInf 1 A').support, (shiftOpInf 1 A') p • Finsupp.single p 1 := by
        ext r; simp [Finset.sum_apply', Finsupp.single_apply]
      have hlin : ∀ (S : Finset PauliStringInf) (f : PauliStringInf → LocalOpInf),
          localMul (localMul (pauliOp 1 2) (∑ p ∈ S, f p)) (pauliOp (W0 : ℤ) 3) =
            ∑ p ∈ S, localMul (localMul (pauliOp 1 2) (f p)) (pauliOp (W0 : ℤ) 3) := by
        intro S f; induction S using Finset.cons_induction with
        | empty => simp [localMul_zero_left, localMul_zero_right]
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, localMul_add_right, localMul_add_left, ih]
      have hq' := Finsupp.mem_support_iff.mp hq
      rw [hSA_sum, hlin, Finset.sum_apply'] at hq'
      have hex : ∃ p ∈ (shiftOpInf 1 A').support,
          localMul (localMul (pauliOp 1 2) ((shiftOpInf 1 A') p • Finsupp.single p 1)) (pauliOp (W0 : ℤ) 3) q ≠ 0 := by
        by_contra hall; push Not at hall; exact hq' (Finset.sum_eq_zero hall)
      obtain ⟨p, hp, hne⟩ := hex
      have hps := hSA_supp p hp
      have hp1 : p 1 = 0 := by by_contra h; have := hps 1 h; omega
      have hpW : p (W0 : ℤ) = 0 := by by_contra h; have := hps (W0 : ℤ) h; omega
      have h1W : (1 : ℤ) ≠ (W0 : ℤ) := by omega
      have hmul_p : localMul (localMul (pauliOp 1 2) (Finsupp.single p 1)) (pauliOp (W0 : ℤ) 3) =
          Finsupp.single (pauliSite 1 2 + p + pauliSite (W0 : ℤ) 3) 1 := by
        have ha : localMul (pauliOp 1 2) (Finsupp.single p 1) = Finsupp.single (pauliSite 1 2 + p) 1 := by
          simp only [pauliOp, localMul_single_single, pauliStringMul_pauliSite_left, hp1, pauliMulPhase, one_mul]
          congr 1; ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
          by_cases hk : k = 1
          · subst hk; simp [hp1, pauliSite_apply_same, pauliMulIdx_zero_right]
          · simp [pauliSite_apply_ne hk, pauliMulIdx_zero_left]
        rw [ha]
        simp only [pauliOp, localMul_single_single, pauliStringMul_pauliSite_right,
          Finsupp.add_apply, pauliSite_apply_ne h1W.symm, hpW, zero_add, pauliMulPhase, one_mul]
        congr 1; ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
        by_cases hk : k = (W0 : ℤ)
        · subst hk; simp [pauliSite_apply_same, pauliSite_apply_ne h1W.symm, hpW, pauliMulIdx_zero_left]
        · simp [pauliSite_apply_ne hk, pauliMulIdx_zero_right]
      rw [localMul_smul_right, localMul_smul_left, hmul_p, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at hne
      have hqeq : q = pauliSite 1 2 + p + pauliSite (W0 : ℤ) 3 := by
        by_contra hn; exact hne (by simp [Ne.symm hn])
      subst hqeq
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        by_cases hj1 : j = 1
        · subst hj1; omega
        · by_cases hjW : j = (W0 : ℤ)
          · subst hjW; omega
          · simp [pauliSite_apply_ne hj1, pauliSite_apply_ne hjW] at hj
            have := hps j hj; omega
      · simp [pauliSite_apply_same, pauliSite_apply_ne h1W, hp1, isInPlane]
      · simp [pauliSite_apply_same, pauliSite_apply_ne h1W.symm, hpW]
    exact h1 t (Finsupp.mem_support_iff.mpr ht_ne)
  -- On every string t satisfying P, LHS_raw t = RHS t!
  -- (Because all other terms of Q' cannot produce a string of range W0 with in-plane left edge and Z right edge.)
  have hP_eq : ∀ t : PauliStringInf, P t → LHS_raw t = RHS t := by
    intro t ⟨ht_supp, ht1, htW⟩
    have ht_ne : t ≠ 0 := fun h0 => by rw [h0] at htW; simp at htW
    have htn := Finsupp.support_nonempty_iff.mpr ht_ne
    have ht_min : t.support.min' htn = 1 := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr (by intro h; rw [h] at ht1; simp [isInPlane] at ht1))
      · exact Finset.le_min' t.support htn _ (fun k hk => (ht_supp k (Finsupp.mem_support_iff.mp hk)).1)
    have ht_max : t.support.max' htn = (W0 : ℤ) := by
      apply le_antisymm
      · exact Finset.max'_le t.support htn _ (fun k hk => (ht_supp k (Finsupp.mem_support_iff.mp hk)).2)
      · exact Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr (by rw [htW]; decide))
    have ht_range : pauliRange t = W0 := by
      simp only [pauliRange, dite_eq_left htn, ht_min, ht_max]; omega
    -- Compute transInvCoeff Q' t = -sin(2b) * (shiftOpInf 1 A' at t with Y_1 Z_{W0})
    have hQ'_t : transInvCoeff Q' t =
        -(Real.sin (2 * b) : ℂ) * localMul (localMul (pauliOp 1 2) (shiftOpInf 1 A')) (pauliOp (W0 : ℤ) 3) t := by
      let t0 := shiftPauli (-1) t
      have ht0_supp : ∀ k, t0 k ≠ 0 → 0 ≤ k ∧ k ≤ r_end := by
        intro k hk; simp only [t0, shiftPauli_apply] at hk
        have := ht_supp (k + 1) hk; omega
      have ht0_0 : isInPlane (t0 0) = true := by simpa [t0, shiftPauli_apply] using ht1
      have ht0_r : t0 r_end = 3 := by
        have : r_end + 1 = (W0 : ℤ) := by omega
        simpa [t0, shiftPauli_apply, this] using htW
      have ht0_ne : t0 ≠ 0 := fun h0 => by rw [h0] at ht0_r; simp at ht0_r
      have ht0n := Finsupp.support_nonempty_iff.mpr ht0_ne
      have ht0_min : t0.support.min' ht0n = 0 := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr (by intro h; rw [h] at ht0_0; simp [isInPlane] at ht0_0))
        · exact Finset.le_min' t0.support ht0n _ (fun k hk => (ht0_supp k (Finsupp.mem_support_iff.mp hk)).1)
      have hnorm_t : normPauli t = t0 := by
        simp [normPauli, htn, ht_min, t0]
      have hsum_t : transInvCoeff Q' t = Q' t0 := by
        rw [transInvCoeff_apply_eq_sum Q' t ht_ne, hnorm_t]
        by_cases hm : t0 ∈ Q'.support
        · rw [Finset.sum_eq_single t0]
          · intro p hp hne
            have ⟨hpQ, hpn⟩ := Finset.mem_filter.mp hp
            obtain ⟨hpn', hpm⟩ := hQ'_min p hpQ
            have hnp : normPauli p = p := by simp [normPauli, hpn', hpm, shiftPauli_zero]
            rw [hnp] at hpn; exact absurd hpn hne
          · intro habs; exact absurd (Finset.mem_filter.mpr ⟨hm, by simp [normPauli, ht0n, ht0_min, shiftPauli_zero]⟩) habs
        · rw [Finsupp.notMem_support_iff.mp hm]
          apply Finset.sum_eq_zero; intro p hp
          have ⟨hpQ, hpn⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpn', hpm⟩ := hQ'_min p hpQ
          have hnp : normPauli p = p := by simp [normPauli, hpn', hpm, shiftPauli_zero]
          rw [hnp] at hpn; exact absurd (hpn ▸ hpQ) hm
      rw [hsum_t]
      have ht0_range : pauliRange t0 = W0 := by
        rw [← hnorm_t, normPauli_pauliRange, ht_range]
      have hQW_t0 : Q' t0 = (filterOp (fun p => pauliRange p = W0) Q') t0 := by
        simp [filterOp_apply, ht0_range]
      rw [hQW_t0, hQ'_W]
      -- On t0 (with isInPlane (t0 0) = true, t0 r_end = 3), only the -s * Y_0 A' Z_{r_end} term survives
      have hB_zero : localMul (localMul (pauliOp 0 3) B') (uOp b r_end) t0 = 0 := by
        have hBsum : B' = ∑ p ∈ B'.support, B' p • Finsupp.single p 1 := by
          ext r; simp [Finset.sum_apply', Finsupp.single_apply]
        rw [hBsum]
        have hlin : ∀ (S : Finset PauliStringInf) (f : PauliStringInf → LocalOpInf),
            localMul (localMul (pauliOp 0 3) (∑ p ∈ S, f p)) (uOp b r_end) =
              ∑ p ∈ S, localMul (localMul (pauliOp 0 3) (f p)) (uOp b r_end) := by
          intro S f; induction S using Finset.cons_induction with
          | empty => simp [localMul_zero_left, localMul_zero_right]
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, localMul_add_right, localMul_add_left, ih]
        rw [hlin, Finset.sum_apply']; apply Finset.sum_eq_zero; intro p hp
        have hps := hB'_supp p hp
        have hp0 : p 0 = 0 := by by_contra h; have := hps 0 h; omega
        simp only [uOp, localMul_sub_right, localMul_smul_right, localMul_smul_left,
          Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
          hmul3_single p 3 3 hps, hmul3_single p 3 2 hps, Finsupp.single_apply]
        have hne3 : pauliSite 0 3 + p + pauliSite r_end 3 ≠ t0 := fun heq => by
          have := congrArg (fun f => f 0) heq
          simp [pauliSite_apply_same, pauliSite_apply_ne h0r, hp0] at this
          rw [← this] at ht0_0; simp [isInPlane] at ht0_0
        have hne2 : pauliSite 0 3 + p + pauliSite r_end 2 ≠ t0 := fun heq => by
          have := congrArg (fun f => f 0) heq
          simp [pauliSite_apply_same, pauliSite_apply_ne h0r, hp0] at this
          rw [← this] at ht0_0; simp [isInPlane] at ht0_0
        simp [hne3, hne2]
      rw [Finsupp.add_apply, hB_zero, add_zero]
      have hZ_zero : localMul (localMul (pauliOp 0 3) A') (pauliOp r_end 3) t0 = 0 := by
        have hAsum : A' = ∑ p ∈ A'.support, A' p • Finsupp.single p 1 := by
          ext r; simp [Finset.sum_apply', Finsupp.single_apply]
        rw [hAsum]
        have hlin : ∀ (S : Finset PauliStringInf) (f : PauliStringInf → LocalOpInf),
            localMul (localMul (pauliOp 0 3) (∑ p ∈ S, f p)) (pauliOp r_end 3) =
              ∑ p ∈ S, localMul (localMul (pauliOp 0 3) (f p)) (pauliOp r_end 3) := by
          intro S f; induction S using Finset.cons_induction with
          | empty => simp [localMul_zero_left, localMul_zero_right]
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, localMul_add_right, localMul_add_left, ih]
        rw [hlin, Finset.sum_apply']; apply Finset.sum_eq_zero; intro p hp
        have hps := hA'_supp p hp
        have hp0 : p 0 = 0 := by by_contra h; have := hps 0 h; omega
        rw [localMul_smul_right, localMul_smul_left, hmul3_single p 3 3 hps,
            Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
        have hne3 : pauliSite 0 3 + p + pauliSite r_end 3 ≠ t0 := fun heq => by
          have := congrArg (fun f => f 0) heq
          simp [pauliSite_apply_same, pauliSite_apply_ne h0r, hp0] at this
          rw [← this] at ht0_0; simp [isInPlane] at ht0_0
        simp [hne3]
      simp only [uOp, localMul_sub_left, localMul_smul_left, Finsupp.sub_apply, Finsupp.smul_apply,
        smul_eq_mul, hZ_zero, mul_zero, zero_sub, neg_mul]
      congr 1; congr 1
      have hsh_eq : shiftOpInf 1 (localMul (localMul (pauliOp 0 2) A') (pauliOp r_end 3)) =
          localMul (localMul (pauliOp 1 2) (shiftOpInf 1 A')) (pauliOp (W0 : ℤ) 3) := by
        rw [shiftOpInf_localMul, shiftOpInf_localMul, shiftOpInf_pauliOp, shiftOpInf_pauliOp]
        rw [show r_end + 1 = (W0 : ℤ) by omega, show (0 : ℤ) + 1 = 1 by omega]
      rw [← hsh_eq, shiftOpInf_apply]
    -- Compute transInvCoeff (alphaOp b h Q') t = sin(2b) * LHS_raw t
    have hA_t : transInvCoeff (alphaOp b h Q') t = (Real.sin (2 * b) : ℂ) * LHS_raw t :=
      thm_nointeg_contra_A_t b h W0 hW0_ge2 Q' A' B' hQ'_range hQ'_W hA'_supp hB'_supp
        t ht_supp ht1 htW ht_ne htn ht_min ht_max ht_range
    have he := hQ'_eig t
    rw [hA_t, hQ'_t] at he
    have : (Real.sin (2 * b) : ℂ) * LHS_raw t = (Real.sin (2 * b) : ℂ) * RHS t := by
      rw [he]; simp only [RHS, Finsupp.smul_apply, smul_eq_mul]; ring
    exact mul_left_cancel₀ hsn_ne this
  -- By Hilbert–Schmidt norm equality, filterOp P LHS_raw = LHS_raw, so LHS_raw = RHS!
  have hM1_in_P : LHS_raw = RHS := by
    have hfilt : filterOp P LHS_raw = RHS := by
      ext t; simp only [filterOp_apply]
      by_cases hPt : P t
      · rw [ite_eq_left hPt, hP_eq t hPt]
      · rw [ite_eq_right hPt]; symm; by_contra hne
        exact hPt (hRHS_P t (Finsupp.mem_support_iff.mpr hne))
    have hhs_RHS : hsNormSq RHS = hsNormSq A' := by
      simp only [RHS, hsNormSq_smul, norm_neg, hlam_norm, one_pow, one_mul]
      have h1 : hsNormSq (localMul (localMul (pauliOp 1 2) (shiftOpInf 1 A')) (pauliOp (W0 : ℤ) 3)) =
          hsNormSq (localMul (pauliOp 1 2) (shiftOpInf 1 A')) :=
        hsNormSq_localMul_unitary_right _ _ (by rw [localStar_pauliOp, pauliOp_sq])
      have h2 : hsNormSq (localMul (pauliOp 1 2) (shiftOpInf 1 A')) = hsNormSq (shiftOpInf 1 A') :=
        hsNormSq_localMul_unitary_left _ _ (by rw [localStar_pauliOp, pauliOp_sq])
      rw [h1, h2, hsNormSq_shiftOpInf]
    have hhs_LHS : hsNormSq LHS_raw = hsNormSq A' := by
      rw [show LHS_raw = conjD (localMul (localMul (pauliOp 0 3) M1) (eOp h r_end)) from rfl,
          hsNormSq_conjD,
          hsNormSq_localMul_unitary_right _ _ (by rw [eOp, localStar_add, localStar_smul, localStar_smul, localStar_pauliOp, localStar_pauliOp]; simp only [Complex.conj_ofReal]; exact eOp_sq h r_end),
          hsNormSq_localMul_unitary_left _ _ (by rw [localStar_pauliOp, pauliOp_sq]),
          hsNormSq_conjM]
    have hself : filterOp P LHS_raw = LHS_raw :=
      filterOp_eq_self_of_hsNormSq_eq P LHS_raw (by rw [hfilt, hhs_RHS, hhs_LHS])
    rw [← hself, hfilt]
  -- Now rule out W0 = 2 via conjD_Z0_e1, and W0 ≥ 3 via lem_glider + lem_star!
  by_cases hW2 : W0 = 2
  · have hr1 : r_end = 1 := by omega
    have hA_scalar : A' = A' 0 • oneOp := by
      ext p; simp only [Finsupp.smul_apply, smul_eq_mul, oneOp, Finsupp.single_apply]
      by_cases hp0 : p = 0
      · subst hp0; simp
      · rw [ite_eq_right (Ne.symm hp0), mul_zero]
        by_contra hne
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hp0
        have := hA'_supp p (Finsupp.mem_support_iff.mpr hne) j (Finsupp.mem_support_iff.mp hj)
        omega
    have hα_ne : A' 0 ≠ 0 := fun h0 => hA'_ne (by rw [hA_scalar, h0, zero_smul])
    have hLHS_val : LHS_raw = (-A' 0) • localMul (eOp h 1) (pauliOp 2 3) := by
      have hM1_s : M1 = A' 0 • oneOp := by
        change conjM b h A' = _
        rw [hA_scalar, conjM_smul, conjM_one]
        simp [oneOp]
      rw [show LHS_raw = conjD (localMul (localMul (pauliOp 0 3) M1) (eOp h r_end)) from rfl,
          hM1_s, hr1, localMul_smul_right, localMul_one_right, localMul_smul_left,
          conjD_smul, conjD_Z0_e1, smul_neg, neg_smul]
    have hRHS_val : RHS = (-lam * A' 0) • localMul (pauliOp 1 2) (pauliOp 2 3) := by
      have hSA : shiftOpInf 1 A' = A' 0 • oneOp := by rw [hA_scalar, shiftOpInf_smul]; simp [oneOp, shiftOpInf_single, shiftPauli_zero_op]
      rw [show RHS = (-lam) • localMul (localMul (pauliOp 1 2) (shiftOpInf 1 A')) (pauliOp (W0 : ℤ) 3) from rfl,
          hW2, hSA, localMul_smul_right, localMul_one_right, localMul_smul_left, smul_smul, Nat.cast_ofNat]
    rw [hLHS_val, hRHS_val] at hM1_in_P
    have heval := congrArg (fun X => X (pauliSite 1 1 + pauliSite 2 3)) hM1_in_P
    have hmul1 : ∀ (a : Fin 4), localMul (pauliOp 1 a) (pauliOp 2 3) =
        Finsupp.single (pauliSite 1 a + pauliSite 2 3) 1 := fun a => by
      simp only [pauliOp, localMul_single_single, pauliStringMul_pauliSite_right,
        pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulPhase, one_mul]
      congr 1; ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
      by_cases hk : k = 2
      · subst hk; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulIdx_zero_left]
      · simp [pauliSite_apply_ne hk, pauliMulIdx_zero_right]
    have hne12 : pauliSite 1 2 + pauliSite 2 3 ≠ pauliSite 1 1 + pauliSite 2 3 := fun h' => by
      have := congrArg (fun f => f 1) h'
      simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 2)] at this
    simp only [eOp, localMul_add_left, localMul_smul_left, hmul1,
      Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul,
      ite_true, ite_eq_right hne12, mul_zero, add_zero, mul_one] at heval
    exact mul_ne_zero (neg_ne_zero.mpr hα_ne) hsh_ne heval
  · -- W0 ≥ 3: apply lem_glider to A'† A' to normalize A' to unitary, then invoke lem_star!
    let n : ℕ := W0 - 2
    have hn : 1 ≤ n := by omega
    have hW0_eq : (W0 : ℤ) = (n : ℤ) + 2 := by omega
    have hr_eq : r_end = (n : ℤ) + 1 := by omega
    have hA'_supp_n : SupportInInterval A' 1 n := by
      intro p hp k hk; have := hA'_supp p hp k hk; omega
    have hnorm_pos : 0 < hsNormSq A' := (hsNormSq_pos_iff A').mpr hA'_ne
    let sc : ℝ := Real.sqrt (hsNormSq A')
    have hsc_pos : 0 < sc := Real.sqrt_pos.mpr hnorm_pos
    have hsc_ne : (sc : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hsc_pos)
    -- Deduce alphaOp b h (A'† A') = shiftOpInf 1 (A'† A') from localStar LHS_raw * LHS_raw = localStar RHS * RHS
    have hstar_eq := congrArg (fun X => localMul (localStar X) X) hM1_in_P
    have hLHS_sq : localMul (localStar LHS_raw) LHS_raw = alphaOp b h (localMul (localStar A') A') := by
      change localMul (localStar (conjD (localMul (localMul (pauliOp 0 3) M1) (eOp h r_end))))
        (conjD (localMul (localMul (pauliOp 0 3) M1) (eOp h r_end))) = _
      rw [← conjD_localStar, ← conjD_localMul]
      congr 1
      have hM1_s : SupportInInterval M1 1 n := conjM_supportInInterval b h hA'_supp_n
      have hZ_comm : localMul (localStar M1) (pauliOp 0 3) = localMul (pauliOp 0 3) (localStar M1) :=
        localMul_comm_of_disjoint_interval (localStar_supportInInterval hM1_s)
          (pauliOp_supportInInterval 0 3) (Or.inr (by omega))
      have he_comm : localMul (eOp h r_end) (localMul (localStar M1) M1) =
          localMul (localMul (localStar M1) M1) (eOp h r_end) :=
        localMul_comm_of_disjoint_interval (eOp_supportInInterval h r_end)
          (localMul_supportInInterval (localStar_supportInInterval hM1_s) hM1_s) (Or.inr (by omega))
      have hse : localStar (eOp h r_end) = eOp h r_end := by rw [eOp, localStar_add, localStar_smul, localStar_smul, localStar_pauliOp, localStar_pauliOp]; simp only [Complex.conj_ofReal]
      simp only [localStar_localMul, localStar_pauliOp, hse]
      rw [show localMul (localMul (eOp h r_end) (localMul (localStar M1) (pauliOp 0 3)))
            (localMul (localMul (pauliOp 0 3) M1) (eOp h r_end)) =
          localMul (eOp h r_end) (localMul (localStar M1) (localMul (localMul (pauliOp 0 3) (pauliOp 0 3))
            (localMul M1 (eOp h r_end)))) by simp only [localMul_assoc]]
      rw [pauliOp_sq, localMul_one_left, ← localMul_assoc (localStar M1) M1 (eOp h r_end),
          ← localMul_assoc (eOp h r_end) (localMul (localStar M1) M1) (eOp h r_end),
          he_comm, localMul_assoc, eOp_sq, localMul_one_right]
      show localMul (localStar (conjM b h A')) (conjM b h A') = conjM b h (localMul (localStar A') A')
      rw [← conjM_localStar, ← conjM_localMul]
    have hRHS_sq : localMul (localStar RHS) RHS = shiftOpInf 1 (localMul (localStar A') A') := by
      simp only [RHS, localStar_smul, localMul_smul_left, localMul_smul_right, smul_smul]
      have hμ2 : (-lam) * (starRingEnd ℂ) (-lam) = 1 := by
        simp [Complex.mul_conj', hlam_norm]
      rw [hμ2, one_smul]
      have hSA_s : SupportInInterval (shiftOpInf 1 A') 2 (n + 1) := by
        intro p hp k hk; have := shiftOpInf_supportInInterval 1 hA'_supp_n p hp k hk; omega
      simp only [localStar_localMul, localStar_pauliOp]
      have hZ_comm : localMul (pauliOp (W0 : ℤ) 3) (localMul (localStar (shiftOpInf 1 A')) (shiftOpInf 1 A')) =
          localMul (localMul (localStar (shiftOpInf 1 A')) (shiftOpInf 1 A')) (pauliOp (W0 : ℤ) 3) :=
        localMul_comm_of_disjoint_interval (pauliOp_supportInInterval (W0 : ℤ) 3)
          (localMul_supportInInterval (localStar_supportInInterval hSA_s) hSA_s) (Or.inr (by omega))
      rw [show localMul (localMul (pauliOp (W0 : ℤ) 3) (localMul (localStar (shiftOpInf 1 A')) (pauliOp 1 2)))
            (localMul (localMul (pauliOp 1 2) (shiftOpInf 1 A')) (pauliOp (W0 : ℤ) 3)) =
          localMul (pauliOp (W0 : ℤ) 3) (localMul (localStar (shiftOpInf 1 A'))
            (localMul (localMul (pauliOp 1 2) (pauliOp 1 2))
              (localMul (shiftOpInf 1 A') (pauliOp (W0 : ℤ) 3)))) by simp only [localMul_assoc]]
      rw [pauliOp_sq, localMul_one_left, ← localMul_assoc (localStar (shiftOpInf 1 A')) (shiftOpInf 1 A'),
          ← localMul_assoc (pauliOp (W0 : ℤ) 3) (localMul (localStar (shiftOpInf 1 A')) (shiftOpInf 1 A')) (pauliOp (W0 : ℤ) 3),
          hZ_comm, localMul_assoc, pauliOp_sq, localMul_one_right,
          ← shiftOpInf_localStar, ← shiftOpInf_localMul]
    rw [hLHS_sq, hRHS_sq] at hstar_eq
    let P_A := localMul (localStar A') A'
    let H := P_A - P_A 0 • oneOp
    have hH0 : H 0 = 0 := by simp [H, oneOp]
    have hH_gl : alphaOp b h H = shiftOpInf 1 H := by
      change alphaOp b h (P_A - P_A 0 • oneOp) = shiftOpInf 1 (P_A - P_A 0 • oneOp)
      have hs1 : shiftOpInf 1 oneOp = oneOp := by simp [oneOp, shiftOpInf_single, shiftPauli_zero_op]
      rw [alphaOp_sub, alphaOp_smul, alphaOp_one, shiftOpInf_sub, shiftOpInf_smul, hs1, hstar_eq]
    have hPA_eq : P_A = P_A 0 • oneOp := sub_eq_zero.mp (lem_glider b h hc H hH0 hH_gl)
    have hPA_0 : P_A 0 = (hsNormSq A' : ℂ) := by
      change hsInner A' A' = _
      exact hsInner_self A'
    let U : LocalOpInf := (1 / (sc : ℂ)) • A'
    have hsc_sq : (sc : ℂ) ^ 2 = (hsNormSq A' : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hnorm_pos)
    have h1_sc : (1 / (sc : ℂ)) * star (1 / (sc : ℂ)) * (hsNormSq A' : ℂ) = 1 := by
      simp only [one_div, Complex.star_def, map_inv₀, Complex.conj_ofReal]; rw [← hsc_sq]; field_simp
    have h1_sc' : star (1 / (sc : ℂ)) * (1 / (sc : ℂ)) * (hsNormSq A' : ℂ) = 1 := by
      rw [mul_comm (star _) _, h1_sc]
    have hPA_eq' : localMul A' (localStar A') = (hsNormSq A' : ℂ) • oneOp := by
      have hstar2 := congrArg (fun X => localMul X (localStar X)) hM1_in_P
      have hL2 : localMul LHS_raw (localStar LHS_raw) = alphaOp b h (localMul A' (localStar A')) := by
        change localMul (conjD (localMul (localMul (pauliOp 0 3) M1) (eOp h r_end)))
          (localStar (conjD (localMul (localMul (pauliOp 0 3) M1) (eOp h r_end)))) = _
        rw [← conjD_localStar, ← conjD_localMul]; congr 1
        have hM1_s : SupportInInterval M1 1 n := conjM_supportInInterval b h hA'_supp_n
        have hse : localStar (eOp h r_end) = eOp h r_end := by rw [eOp, localStar_add, localStar_smul, localStar_smul, localStar_pauliOp, localStar_pauliOp]; simp only [Complex.conj_ofReal]
        have hZ_c : localMul (pauliOp 0 3) (localMul M1 (localStar M1)) = localMul (localMul M1 (localStar M1)) (pauliOp 0 3) :=
          localMul_comm_of_disjoint_interval (pauliOp_supportInInterval 0 3)
            (localMul_supportInInterval hM1_s (localStar_supportInInterval hM1_s)) (Or.inl (by omega))
        simp only [localStar_localMul, localStar_pauliOp, hse]
        rw [show localMul (localMul (localMul (pauliOp 0 3) M1) (eOp h r_end))
              (localMul (eOp h r_end) (localMul (localStar M1) (pauliOp 0 3))) =
            localMul (pauliOp 0 3) (localMul M1 (localMul (localMul (eOp h r_end) (eOp h r_end))
              (localMul (localStar M1) (pauliOp 0 3)))) by simp only [localMul_assoc]]
        rw [eOp_sq, localMul_one_left, ← localMul_assoc M1 (localStar M1) (pauliOp 0 3),
            ← localMul_assoc (pauliOp 0 3) (localMul M1 (localStar M1)) (pauliOp 0 3),
            hZ_c, localMul_assoc, pauliOp_sq, localMul_one_right]
        show localMul (conjM b h A') (localStar (conjM b h A')) = conjM b h (localMul A' (localStar A'))
        rw [← conjM_localStar, ← conjM_localMul]
      have hR2 : localMul RHS (localStar RHS) = shiftOpInf 1 (localMul A' (localStar A')) := by
        simp only [RHS, localStar_smul, localMul_smul_left, localMul_smul_right, smul_smul]
        have hμ2 : (starRingEnd ℂ) (-lam) * (-lam) = 1 := by simp [Complex.conj_mul', hlam_norm]
        rw [hμ2, one_smul]
        have hSA_s : SupportInInterval (shiftOpInf 1 A') 2 (n + 1) := by
          intro p hp k hk; have := shiftOpInf_supportInInterval 1 hA'_supp_n p hp k hk; omega
        have hY_c : localMul (pauliOp 1 2) (localMul (shiftOpInf 1 A') (localStar (shiftOpInf 1 A'))) =
            localMul (localMul (shiftOpInf 1 A') (localStar (shiftOpInf 1 A'))) (pauliOp 1 2) :=
          localMul_comm_of_disjoint_interval (pauliOp_supportInInterval 1 2)
            (localMul_supportInInterval hSA_s (localStar_supportInInterval hSA_s)) (Or.inl (by omega))
        simp only [localStar_localMul, localStar_pauliOp]
        rw [show localMul (localMul (localMul (pauliOp 1 2) (shiftOpInf 1 A')) (pauliOp (W0 : ℤ) 3))
              (localMul (pauliOp (W0 : ℤ) 3) (localMul (localStar (shiftOpInf 1 A')) (pauliOp 1 2))) =
            localMul (pauliOp 1 2) (localMul (shiftOpInf 1 A') (localMul (localMul (pauliOp (W0 : ℤ) 3) (pauliOp (W0 : ℤ) 3))
              (localMul (localStar (shiftOpInf 1 A')) (pauliOp 1 2)))) by simp only [localMul_assoc]]
        rw [pauliOp_sq, localMul_one_left, ← localMul_assoc (shiftOpInf 1 A') (localStar (shiftOpInf 1 A')) (pauliOp 1 2),
            ← localMul_assoc (pauliOp 1 2) (localMul (shiftOpInf 1 A') (localStar (shiftOpInf 1 A'))) (pauliOp 1 2),
            hY_c, localMul_assoc, pauliOp_sq, localMul_one_right,
            ← shiftOpInf_localStar, ← shiftOpInf_localMul]
      rw [hL2, hR2] at hstar2
      let P_A' := localMul A' (localStar A')
      let H' := P_A' - P_A' 0 • oneOp
      have hH'0 : H' 0 = 0 := by simp [H', oneOp]
      have hH'_gl : alphaOp b h H' = shiftOpInf 1 H' := by
        have hs1 : shiftOpInf 1 oneOp = oneOp := by simp [oneOp, shiftOpInf_single, shiftPauli_zero_op]
        change alphaOp b h (P_A' - P_A' 0 • oneOp) = shiftOpInf 1 (P_A' - P_A' 0 • oneOp)
        rw [alphaOp_sub, alphaOp_smul, alphaOp_one, shiftOpInf_sub, shiftOpInf_smul, hs1, hstar2]
      have h_eq' := sub_eq_zero.mp (lem_glider b h hc H' hH'0 hH'_gl)
      have h0' : P_A' 0 = (hsNormSq A' : ℂ) := by
        have hpa_rw : P_A' = localMul (localStar (localStar A')) (localStar A') := by
          simp [P_A', localStar_localStar]
        rw [hpa_rw]
        change hsInner (localStar A') (localStar A') = _
        rw [hsInner_self]; congr 1; unfold hsNormSq
        rw [show (localStar A').support = A'.support by ext p; simp [localStar_apply]]
        refine Finset.sum_congr rfl fun p _ => by simp [localStar_apply]
      rwa [h0'] at h_eq'
    have hU_unit : IsUnitaryOp U := by
      constructor
      · simp only [U, localStar_smul, localMul_smul_left, localMul_smul_right, smul_smul]
        rw [show localMul (localStar A') A' = (hsNormSq A' : ℂ) • oneOp from by
          change P_A = (hsNormSq A' : ℂ) • oneOp; rw [hPA_eq, hPA_0]]
        rw [smul_smul]
        simpa [Complex.star_def] using congrArg (fun c : ℂ => c • oneOp) h1_sc
      · simp only [U, localStar_smul, localMul_smul_left, localMul_smul_right, smul_smul]
        rw [hPA_eq', smul_smul]
        simpa [Complex.star_def] using congrArg (fun c : ℂ => c • oneOp) h1_sc'
    have hU_supp : SupportInInterval U 1 n := by
      intro p hp k hk
      exact hA'_supp_n p (Finsupp.mem_support_iff.mpr (fun h0 => Finsupp.mem_support_iff.mp hp (by simp [U, h0]))) k hk
    have hstar_U : conjD (localMul (localMul (pauliOp 0 3) (conjM b h U)) (eOp h (n + 1))) =
        (-lam) • localMul (localMul (wOp 0 1 1) (shiftOpInf 1 U)) (pauliOp (n + 2) 3) := by
      have hw : wOp 0 1 1 = pauliOp 1 2 := by simp [wOp]
      rw [hw, ← hr_eq, ← hW0_eq]
      have := congrArg (fun X => (1 / (sc : ℂ)) • X) hM1_in_P
      have he2 := congrArg (fun X => (1 / (sc : ℂ)) • X) hM1_in_P
      simp only [LHS_raw, RHS, M1] at he2
      rw [← conjD_smul, ← localMul_smul_left, ← localMul_smul_right, ← conjM_smul] at he2
      have he3 : (1 / (sc : ℂ)) • (-lam • localMul (localMul (pauliOp 1 2) (shiftOpInf 1 A')) (pauliOp (W0 : ℤ) 3)) =
          (-lam) • localMul (localMul (pauliOp 1 2) (shiftOpInf 1 ((1 / (sc : ℂ)) • A'))) (pauliOp (W0 : ℤ) 3) := by
        simp only [shiftOpInf_smul, localMul_smul_right, localMul_smul_left, smul_smul]; congr 1; ring
      rw [he3] at he2; exact he2
    exact lem_star b h hc hs hsh n hn 0 1 (by norm_num) (-lam) (by simpa using hlam_norm) U hU_unit hU_supp hstar_U

end ThmNoIntegInf
end StrongETHCircuits.NoLocalCons
