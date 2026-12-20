import ChallengeDefs
import StrongETHCircuits.NoLocalConservation
import StrongETHCircuits.NoLocalConservationRing.Part03

open scoped BigOperators Matrix
namespace StrongETHCircuits.NoLocalCons
namespace FiniteRingEmbed
lemma transInvRingOp_trace_nonzero (L : ℕ) (hL : 0 < L) {W : ℕ} (hLW : 2 * W + 3 ≤ L)
    (A : LocalOpInf) (hA : ∀ r ∈ A.support, pauliRange r ≤ W + 2)
    (p : PauliStringInf) (hp : p ≠ 0) (hnp : normPauli p = p) (hrp : pauliRange p ≤ W + 2) :
    Matrix.trace ((embedPauliRing L p)ᴴ * transInvRingOp L A) = (2 : ℂ) ^ L * transInvCoeff A p := by
  rw [transInvRingOp_eq_sum_norm L hL hLW A hA, Finset.mul_sum, Matrix.trace_sum]
  have htr : ∀ (p' : PauliStringInf) (x : Fin L), p' ∈ A.support.image normPauli →
      Matrix.trace ((embedPauliRing L p)ᴴ * embedPauliRing L (shiftPauli (x.val : ℤ) p')) =
        if p' = p ∧ x = ⟨0, hL⟩ then (2 : ℂ) ^ L else 0 := by
    intro p' x hp'
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hp'
    have hpr' : pauliRange (normPauli r') ≤ W + 2 := by rw [normPauli_pauliRange]; exact hA r' hr'
    have hp_inj := pauliRange_inj_embedSite L hL (by omega : W + 2 < L) p hrp
    have hp'_inj := pauliRange_inj_embedSite L hL (by omega : W + 2 < L)
      (shiftPauli (x.val : ℤ) (normPauli r')) (by rwa [shiftPauli_pauliRange])
    rw [embedPauliRing_eq_siteLayer L hL p hp_inj, embedPauliRing_eq_siteLayer L hL _ hp'_inj,
        siteLayer_pauliMat_trace_orth]
    by_cases hp'0 : normPauli r' = 0
    · have hne : ringPauli L hL p ≠ ringPauli L hL (shiftPauli (x.val : ℤ) (normPauli r')) := by
        rw [hp'0, shiftPauli_zero_op, ringPauli_zero]
        intro hzero
        obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hp
        have := congrFun hzero (embedSite L hL k)
        rw [ringPauli_embedSite L hL p hp_inj k hk] at this
        exact (Finsupp.mem_support_iff.mp hk) this
      rw [ite_eq_right hne, ite_eq_right (fun h => hp (h.1.symm.trans hp'0))]
    · by_cases hcond : normPauli r' = p ∧ x = ⟨0, hL⟩
      · rcases hcond with ⟨heq, hx⟩
        rw [heq, hx]; simp [shiftPauli_zero]
      · rw [ite_eq_right hcond, ite_eq_right]
        intro hreq
        apply hcond
        have h0 := ringPauli_shift_norm_inj L hL hLW hp hp'0 hnp (normPauli_idem r') hrp hpr'
          ⟨0, hL⟩ x (by simpa [shiftPauli_zero] using hreq)
        exact ⟨h0.1.symm, h0.2.symm⟩
  by_cases hpm : p ∈ A.support.image normPauli
  · rw [Finset.sum_eq_single p]
    · rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
      rw [Finset.sum_eq_single ⟨0, hL⟩]
      · rw [htr p ⟨0, hL⟩ hpm]; simp [mul_comm]
      · intro x _ hx; rw [htr p x hpm]; simp [hx]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro p' hp' hne
      rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
      simp_rw [htr p' _ hp', hne, false_and, ite_false, Finset.sum_const_zero, mul_zero]
    · intro habs; exact absurd hpm habs
  · have htc0 : transInvCoeff A p = 0 := by
      rw [transInvCoeff_apply_eq_sum A p hp, hnp]
      apply Finset.sum_eq_zero; intro r hr
      exact absurd (Finset.mem_image.mpr ⟨r, (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩) hpm
    rw [htc0, mul_zero]
    apply Finset.sum_eq_zero; intro p' hp'
    have hne : p' ≠ p := fun h => hpm (h ▸ hp')
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
    simp_rw [htr p' _ hp', hne, false_and, ite_false, Finset.sum_const_zero, mul_zero]

lemma transInvRingOp_trace_zero (L : ℕ) (hL : 0 < L) {W : ℕ} (hLW : 2 * W + 3 ≤ L)
    (A : LocalOpInf) (hA : ∀ r ∈ A.support, pauliRange r ≤ W + 2) :
    Matrix.trace (transInvRingOp L A) = (L : ℂ) * (2 : ℂ) ^ L * transInvCoeff A 0 := by
  rw [transInvRingOp_eq_sum_norm L hL hLW A hA, Matrix.trace_sum]
  have htr : ∀ (p' : PauliStringInf) (x : Fin L), p' ∈ A.support.image normPauli →
      Matrix.trace (embedPauliRing L (shiftPauli (x.val : ℤ) p')) =
        if p' = 0 then (2 : ℂ) ^ L else 0 := by
    intro p' x hp'
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hp'
    have hpr' : pauliRange (normPauli r') ≤ W + 2 := by rw [normPauli_pauliRange]; exact hA r' hr'
    have hp'_inj := pauliRange_inj_embedSite L hL (by omega : W + 2 < L)
      (shiftPauli (x.val : ℤ) (normPauli r')) (by rwa [shiftPauli_pauliRange])
    rw [embedPauliRing_eq_siteLayer L hL _ hp'_inj, siteLayer_trace]
    simp_rw [pauliMat_trace]
    by_cases hp0 : normPauli r' = 0
    · rw [hp0, shiftPauli_zero_op, ringPauli_zero]; simp
    · rw [ite_eq_right hp0]
      obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hp0
      have hk_mem : k + (x.val : ℤ) ∈ (shiftPauli (x.val : ℤ) (normPauli r')).support := by
        rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ hk
      have hne : ringPauli L hL (shiftPauli (x.val : ℤ) (normPauli r')) (embedSite L hL (k + (x.val : ℤ))) ≠ 0 := by
        rw [ringPauli_embedSite L hL _ hp'_inj _ hk_mem, shiftPauli_apply,
            show k + (x.val : ℤ) - (x.val : ℤ) = k by omega]
        exact Finsupp.mem_support_iff.mp hk
      exact Finset.prod_eq_zero (Finset.mem_univ (embedSite L hL (k + (x.val : ℤ)))) (by simp [hne])
  by_cases h0m : (0 : PauliStringInf) ∈ A.support.image normPauli
  · rw [Finset.sum_eq_single 0]
    · rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
      simp_rw [htr 0 _ h0m, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · intro p' hp' hne
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
      simp_rw [htr p' _ hp', hne, ite_false, Finset.sum_const_zero, mul_zero]
    · intro habs; exact absurd h0m habs
  · have htc0 : transInvCoeff A 0 = 0 := by
      rw [transInvCoeff_zero_eq]
      by_contra hne
      exact h0m (Finset.mem_image.mpr ⟨0, Finsupp.mem_support_iff.mpr hne, normPauli_zero⟩)
    rw [htc0, mul_zero]
    apply Finset.sum_eq_zero; intro p' hp'
    have hne : p' ≠ 0 := fun h => h0m (h ▸ hp')
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    simp_rw [htr p' _ hp', hne, ite_false, Finset.sum_const_zero, mul_zero]

end FiniteRingEmbed

theorem main1_part3_no_local_conservation :
    ∀ (b h : ℝ),
      Real.cos (2 * b) * Real.sin (2 * b) * Real.sin (2 * h) ≠ 0 →
      ∀ (W : ℕ) (q : LocalOpInf) (lam : ℂ),
        q 0 = 0 →
        (∀ p ∈ q.support, pauliRange p ≤ W) →
        ((∃ p : PauliStringInf, transInvCoeff q p ≠ 0) →
          ¬ ∀ p : PauliStringInf,
            transInvCoeff (heisenbergUbhInf b h q) p = lam * transInvCoeff q p) ∧
        (∀ (L : ℕ), 2 * W + 3 ≤ L →
          transInvRingOp L q ≠ 0 →
          (circuitUbh L b h)ᴴ * transInvRingOp L q * circuitUbh L b h ≠
            lam • transInvRingOp L q) := by
  intro b h hpar W q lam hq0 hW
  constructor
  · exact thm_nointeg_inf b h hpar W q lam hq0 hW
  · intro L hLW hL_ne heigL
    have hL : 0 < L := by omega
    have hq_range : ∀ r ∈ q.support, pauliRange r ≤ W + 2 := fun r hr => (hW r hr).trans (by omega)
    have hUq_range : ∀ r ∈ (heisenbergUbhInf b h q).support, pauliRange r ≤ W + 2 :=
      FiniteRingEmbed.heisenbergUbhInf_range_le hW
    have htrans_eq : transInvRingOp L (heisenbergUbhInf b h q) =
        lam • transInvRingOp L q := by
      rwa [FiniteRingEmbed.circuitUbh_conj_transInvRingOp L hL b h hLW q hW] at heigL
    have hnz_exists : ∃ p : PauliStringInf, transInvCoeff q p ≠ 0 := by
      by_contra hno; push Not at hno; apply hL_ne
      rw [FiniteRingEmbed.transInvRingOp_eq_sum_norm L hL hLW q hq_range]
      apply Finset.sum_eq_zero; intro p _; simp [hno p]
    have h2pow_ne : ((2 : ℂ) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
    have hall_eq : ∀ p : PauliStringInf,
        transInvCoeff (heisenbergUbhInf b h q) p = lam * transInvCoeff q p := by
      intro p
      by_cases hp0 : p = 0
      · subst hp0
        have htr := congrArg Matrix.trace htrans_eq
        rw [Matrix.trace_smul, smul_eq_mul,
            FiniteRingEmbed.transInvRingOp_trace_zero L hL hLW _ hUq_range,
            FiniteRingEmbed.transInvRingOp_trace_zero L hL hLW _ hq_range] at htr
        have hL_ne' : (L : ℂ) * (2 : ℂ) ^ L ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) h2pow_ne
        exact mul_left_cancel₀ hL_ne' (by simpa [mul_left_comm, mul_assoc] using htr)
      · have hnp_eq : ∀ (A : LocalOpInf), transInvCoeff A p = transInvCoeff A (normPauli p) := by
          intro A
          rw [transInvCoeff_apply_eq_sum A p hp0,
              transInvCoeff_apply_eq_sum A (normPauli p) (fun h0 => hp0 ((normPauli_eq_zero_iff p).mp h0)),
              normPauli_idem]
        rw [hnp_eq (heisenbergUbhInf b h q), hnp_eq q]
        set p' := normPauli p
        have hp'0 : p' ≠ 0 := fun h0 => hp0 ((normPauli_eq_zero_iff p).mp h0)
        have hnp' : normPauli p' = p' := normPauli_idem p
        by_cases hpr : pauliRange p' ≤ W + 2
        · have htr := congrArg (fun M => Matrix.trace ((embedPauliRing L p')ᴴ * M)) htrans_eq
          rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
              FiniteRingEmbed.transInvRingOp_trace_nonzero L hL hLW _ hUq_range p' hp'0 hnp' hpr,
              FiniteRingEmbed.transInvRingOp_trace_nonzero L hL hLW _ hq_range p' hp'0 hnp' hpr] at htr
          exact mul_left_cancel₀ h2pow_ne (by simpa [mul_left_comm, mul_assoc] using htr)
        · have h0_of : ∀ (A : LocalOpInf), (∀ r ∈ A.support, pauliRange r ≤ W + 2) →
              transInvCoeff A p' = 0 := by
            intro A hA
            rw [transInvCoeff_apply_eq_sum A p' hp'0, hnp']
            apply Finset.sum_eq_zero; intro r hr
            have := (Finset.mem_filter.mp hr).2
            have hrr := hA r (Finset.mem_filter.mp hr).1
            rw [← normPauli_pauliRange, this] at hrr
            exact absurd hrr hpr
          rw [h0_of _ hUq_range, h0_of _ hq_range, mul_zero]
    exact thm_nointeg_inf b h hpar W q lam hq0 hW hnz_exists hall_eq

end StrongETHCircuits.NoLocalCons
