import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part10

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section ThmNoIntegInf

open scoped Classical in
lemma thm_nointeg_edge_constraints (b h : ℝ)
    (hs : Real.sin (2 * b) ≠ 0) (hsh : Real.sin (2 * h) ≠ 0)
    (Q0 : LocalOpInf) (lam : ℂ)
    (hQ0_0 : Q0 0 = 0)
    (hQ0_supp_W0 : SupportInInterval Q0 0 (((Q0.support.sup pauliRange : ℕ) : ℤ) - 1))
    (hQ0_eig : ∀ p, transInvCoeff (alphaOp b h Q0) p = lam * transInvCoeff Q0 p)
    (hQ0_eig_inv : ∀ p, transInvCoeff (alphaInv b h Q0) p = lam⁻¹ * transInvCoeff Q0 p)
    (hW0_pos : 0 < Q0.support.sup pauliRange)
    (hQW_ne : filterOp (fun p => pauliRange p = Q0.support.sup pauliRange) Q0 ≠ 0)
    (hQW_ends : ∀ p ∈ (filterOp (fun p => pauliRange p = Q0.support.sup pauliRange) Q0).support,
      p 0 ≠ 0 ∧ p (((Q0.support.sup pauliRange : ℕ) : ℤ) - 1) ≠ 0 ∧
      SupportInInterval (Finsupp.single p 1) 0 (((Q0.support.sup pauliRange : ℕ) : ℤ) - 1)) :
    2 ≤ Q0.support.sup pauliRange ∧
    (∀ r ∈ (conjM b h (filterOp (fun p => pauliRange p = Q0.support.sup pauliRange) Q0)).support,
      isInPlane (r 0) = false ∨ isInPlane (r (((Q0.support.sup pauliRange : ℕ) : ℤ) - 1)) = false) ∧
    (∀ p ∈ (filterOp (fun p => pauliRange p = Q0.support.sup pauliRange) Q0).support,
      isInPlane (p 0) = false ∨ isInPlane (p (((Q0.support.sup pauliRange : ℕ) : ℤ) - 1)) = false) := by
  let W0 : ℕ := Q0.support.sup pauliRange
  let r_end : ℤ := (W0 : ℤ) - 1
  let QW : LocalOpInf := filterOp (fun p => pauliRange p = W0) Q0
  have hQW_ne : QW ≠ 0 := hQW_ne
  have hQW_ends : ∀ p ∈ QW.support, p 0 ≠ 0 ∧ p r_end ≠ 0 ∧ SupportInInterval (Finsupp.single p 1) 0 r_end := hQW_ends
  -- Absence of range-(W0+2) terms in alphaOp b h Q0 forces conjM b h QW to have no in-plane letters at both ends
  have hconjM_edge : ∀ r ∈ (conjM b h QW).support, isInPlane (r 0) = false ∨ isInPlane (r r_end) = false := by
    intro r hr
    by_contra hboth
    have ⟨hr0, hrend⟩ : isInPlane (r 0) = true ∧ isInPlane (r r_end) = true := by
      cases h0 : isInPlane (r 0) <;> cases h1 : isInPlane (r r_end) <;> simp_all
    let t := (conjDPauliPair r).2
    -- t has site -1 = Z and site W0 = Z, so min' t = -1, max' t = W0, pauliRange t = W0 + 2
    have hr_supp : ∀ k, r k ≠ 0 → 0 ≤ k ∧ k ≤ r_end :=
      conjM_supportInInterval b h (fun p hp k hk => (hQW_ends p hp).2.2 p (by simp) k hk) r hr
    have htm1 : t (-1) = 3 := by
      have := conjDPauliPair_left_edge (p := r) (ℓ := 0) (fun j hj => by by_contra hne; have := hr_supp j hne; omega)
      simpa [t, hr0] using this
    have htW0 : t (W0 : ℤ) = 3 := by
      have := conjDPauliPair_right_edge (p := r) (r := r_end) (fun j hj => by by_contra hne; have := hr_supp j hne; omega)
      rw [show r_end + 1 = (W0 : ℤ) by omega] at this
      simpa [t, hrend] using this
    have ht_supp : ∀ k, t k ≠ 0 → -1 ≤ k ∧ k ≤ (W0 : ℤ) := by
      intro k hk; constructor
      · by_contra hlt; push Not at hlt
        exact hk (conjDPauliPair_left_zero (p := r) (ℓ := 0) (fun j hj => by by_contra hne; have := hr_supp j hne; omega) (by omega))
      · by_contra hgt; push Not at hgt
        exact hk (conjDPauliPair_right_zero (p := r) (r := r_end) (fun j hj => by by_contra hne; have := hr_supp j hne; omega) (by omega))
    have ht_ne : t ≠ 0 := fun h0 => by rw [h0] at htm1; simp at htm1
    have htn := Finsupp.support_nonempty_iff.mpr ht_ne
    have ht_min : t.support.min' htn = -1 := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr (by rw [htm1]; decide))
      · exact Finset.le_min' _ _ _ (fun k hk => (ht_supp k (Finsupp.mem_support_iff.mp hk)).1)
    have ht_max : t.support.max' htn = (W0 : ℤ) := by
      apply le_antisymm
      · exact Finset.max'_le _ _ _ (fun k hk => (ht_supp k (Finsupp.mem_support_iff.mp hk)).2)
      · exact Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr (by rw [htW0]; decide))
    have ht_range : pauliRange t = W0 + 2 := by
      simp only [pauliRange, dite_eq_left htn, ht_min, ht_max]; omega
    -- Therefore transInvCoeff Q0 t = 0, so transInvCoeff (alphaOp b h Q0) t = 0
    have hQt_zero : transInvCoeff Q0 t = 0 := by
      rw [transInvCoeff_apply_eq_sum Q0 t ht_ne]
      apply Finset.sum_eq_zero; intro p hp
      have ⟨hpQ, hpn⟩ := Finset.mem_filter.mp hp
      have h1 := Finset.le_sup (f := pauliRange) hpQ
      rw [← normPauli_pauliRange p, hpn, normPauli_pauliRange, ht_range] at h1
      omega
    have hAt_zero : transInvCoeff (alphaOp b h Q0) t = 0 := by
      rw [hQ0_eig t, hQt_zero, mul_zero]
    -- On the other hand, only (j = 0, p ∈ QW.support) contributes to transInvCoeff (alphaOp b h Q0) t
    have hAt_eq : transInvCoeff (alphaOp b h Q0) t = (conjDPauliPair r).1 * conjM b h QW r := by
      rw [transInvCoeff_apply_eq_sum _ t ht_ne]
      have hQ0_split : Q0 = QW + filterOp (fun p => pauliRange p ≠ W0) Q0 := by
        ext p; simp only [QW, Finsupp.add_apply, filterOp_apply]
        by_cases hp : pauliRange p = W0 <;> simp [hp]
      have hrest_zero : ∀ u ∈ (alphaOp b h (filterOp (fun p => pauliRange p ≠ W0) Q0)).support,
          normPauli u ≠ normPauli t := by
        intro u hu heq
        have hM_u := (conjD_mem_support_iff _ u).mp hu
        have hM_eq_u : u = (conjDPauliPair (conjDPauliPair u).2).2 := (conjDPauliPair_invol' u).2.symm
        have hrange_u : pauliRange u ≤ W0 + 1 := by
          have h1 := conjDPauliPair_pauliRange_le (conjDPauliPair u).2
          rw [← hM_eq_u] at h1
          have hrest_range : ∀ p ∈ (filterOp (fun p => pauliRange p ≠ W0) Q0).support, pauliRange p ≤ W0 - 1 := by
            intro p hp
            have hne := Finsupp.mem_support_iff.mp hp
            simp only [filterOp_apply] at hne
            split_ifs at hne with h2
            · have := Finset.le_sup (f := pauliRange) (Finsupp.mem_support_iff.mpr hne); omega
            · exact absurd rfl hne
          have h2 := conjM_mem_support_pauliRange_le b h _ (W0 - 1) hrest_range hM_u
          omega
        rw [← normPauli_pauliRange u, heq, normPauli_pauliRange, ht_range] at hrange_u
        omega
      -- Single term u = t survives in alphaOp b h QW
      have hQW_only : ∑ u ∈ (alphaOp b h Q0).support.filter (fun u => normPauli u = normPauli t),
          alphaOp b h Q0 u = alphaOp b h QW t := by
        have hQW_sum : ∀ u ∈ (alphaOp b h QW).support, normPauli u = normPauli t → u = t := by
          intro u hu heq
          have hu_s : ∀ k, u k ≠ 0 → -1 ≤ k ∧ k ≤ (W0 : ℤ) := by
            intro k hk
            have hp := (conjD_mem_support_iff (conjM b h QW) u).mp hu
            have hM := conjM_supportInInterval b h (fun p hp' k' hk' => (hQW_ends p hp').2.2 p (by simp) k' hk') _ hp
            have hueq := (conjDPauliPair_invol' u).2.symm
            constructor
            · by_contra hlt; push Not at hlt
              rw [hueq] at hk; exact hk (conjDPauliPair_left_zero (p := (conjDPauliPair u).2) (ℓ := 0)
                (fun j hj => by by_contra hne; have := hM j hne; omega) (by omega))
            · by_contra hgt; push Not at hgt
              rw [hueq] at hk; exact hk (conjDPauliPair_right_zero (p := (conjDPauliPair u).2) (r := r_end)
                (fun j hj => by by_contra hne; have := hM j hne; omega) (by omega))
          have hu_ne : u ≠ 0 := fun h0 => ht_ne ((normPauli_eq_zero_iff t).mp (by rw [← heq, h0, normPauli_zero]))
          have hun := Finsupp.support_nonempty_iff.mpr hu_ne
          have hu_r : pauliRange u = W0 + 2 := by rw [← normPauli_pauliRange u, heq, normPauli_pauliRange, ht_range]
          have hu_min : u.support.min' hun = -1 := by
            have h1 := Finset.le_min' u.support hun _ fun k hk => (hu_s k (Finsupp.mem_support_iff.mp hk)).1
            have h2 := Finset.max'_le u.support hun _ fun k hk => (hu_s k (Finsupp.mem_support_iff.mp hk)).2
            simp only [pauliRange, dite_eq_left hun] at hu_r; omega
          have hu_max : u.support.max' hun = (W0 : ℤ) := by
            have h1 := Finset.le_min' u.support hun _ fun k hk => (hu_s k (Finsupp.mem_support_iff.mp hk)).1
            have h2 := Finset.max'_le u.support hun _ fun k hk => (hu_s k (Finsupp.mem_support_iff.mp hk)).2
            simp only [pauliRange, dite_eq_left hun] at hu_r; omega
          have hsh := (exists_shift_eq_iff_normPauli_eq hu_ne ht_ne).mpr heq
          obtain ⟨k, hk⟩ := hsh
          have hk0 : k = 0 := by
            have hsk : (shiftPauli k u).support.Nonempty := by rw [hk]; exact htn
            have hmin_s : (shiftPauli k u).support.min' hsk = u.support.min' hun + k := by
              apply le_antisymm
              · apply Finset.min'_le; rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ (Finset.min'_mem _ hun)
              · apply Finset.le_min'; intro m hm; rw [shiftPauli_support] at hm
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
                have := Finset.min'_le _ x hx; omega
            have heq_m : (shiftPauli k u).support.min' hsk = t.support.min' htn := by congr 1; exact congrArg Finsupp.support hk
            rw [hmin_s, hu_min, ht_min] at heq_m; omega
          rw [hk0, shiftPauli_zero] at hk; exact hk
        have hQW_eq_Q0 : ∀ u, normPauli u = normPauli t → alphaOp b h Q0 u = alphaOp b h QW u := by
          intro u heq
          conv_lhs => rw [hQ0_split, alphaOp_add, Finsupp.add_apply]
          have : alphaOp b h (filterOp (fun p => pauliRange p ≠ W0) Q0) u = 0 :=
            Finsupp.notMem_support_iff.mp (fun hm => hrest_zero u hm heq)
          rw [this, add_zero]
        by_cases htm : t ∈ (alphaOp b h Q0).support
        · rw [Finset.sum_eq_single t]
          · exact hQW_eq_Q0 t rfl
          · intro u hu hne
            have ⟨hu0, hun⟩ := Finset.mem_filter.mp hu
            have huQW : alphaOp b h QW u ≠ 0 := by rw [← hQW_eq_Q0 u hun]; exact Finsupp.mem_support_iff.mp hu0
            exact absurd (hQW_sum u (Finsupp.mem_support_iff.mpr huQW) hun) hne
          · intro habs; exact absurd (by rw [Finset.mem_filter]; exact ⟨htm, rfl⟩) habs
        · have h0 := Finsupp.notMem_support_iff.mp htm
          rw [hQW_eq_Q0 t rfl] at h0; rw [h0]
          apply Finset.sum_eq_zero; intro u hu
          have ⟨hu0, hun⟩ := Finset.mem_filter.mp hu
          have huQW : alphaOp b h QW u ≠ 0 := by rw [← hQW_eq_Q0 u hun]; exact Finsupp.mem_support_iff.mp hu0
          exact absurd (hQW_sum u (Finsupp.mem_support_iff.mpr huQW) hun) (fun he => htm (he ▸ hu0))
      rw [hQW_only, alphaOp, conjD_apply]
      have : (conjDPauliPair t).2 = r := (conjDPauliPair_invol' r).2
      have hph : (conjDPauliPair t).1 = (conjDPauliPair r).1 := by
        have h1 := (conjDPauliPair_invol r).1
        change (conjDPauliPair r).1 * (conjDPauliPair t).1 = 1 at h1
        rcases conjDPauliPair_fst_eq_one_or_neg_one r with hpos | hneg
        · rw [hpos, one_mul] at h1; rw [h1, hpos]
        · rw [hneg, neg_one_mul] at h1; rw [neg_eq_iff_eq_neg.mp h1, hneg]
      rw [this, hph]
    rw [hAt_eq] at hAt_zero
    have hph_ne : (conjDPauliPair r).1 ≠ 0 := fun h0 => by
      have := norm_conjDPauliPair_fst r; rw [h0, norm_zero] at this; norm_num at this
    exact (mul_ne_zero hph_ne (Finsupp.mem_support_iff.mp hr)) hAt_zero
  -- Absence of range-(W0+2) terms in alphaInv b h Q0 forces QW to have no in-plane letters at both ends
  have hQW_edge : ∀ p ∈ QW.support, isInPlane (p 0) = false ∨ isInPlane (p r_end) = false := by
    intro p hp
    by_contra hboth
    have ⟨hp0, hpend⟩ : isInPlane (p 0) = true ∧ isInPlane (p r_end) = true := by
      cases h0 : isInPlane (p 0) <;> cases h1 : isInPlane (p r_end) <;> simp_all
    let t := (conjDPauliPair p).2
    have hp_supp : ∀ k, p k ≠ 0 → 0 ≤ k ∧ k ≤ r_end := (hQW_ends p hp).2.2 p (by simp)
    have htm1 : t (-1) = 3 := by
      have := conjDPauliPair_left_edge (p := p) (ℓ := 0) (fun j hj => by by_contra hne; have := hp_supp j hne; omega)
      simpa [t, hp0] using this
    have htW0 : t (W0 : ℤ) = 3 := by
      have := conjDPauliPair_right_edge (p := p) (r := r_end) (fun j hj => by by_contra hne; have := hp_supp j hne; omega)
      rw [show r_end + 1 = (W0 : ℤ) by omega] at this
      simpa [t, hpend] using this
    have ht_supp : ∀ k, t k ≠ 0 → -1 ≤ k ∧ k ≤ (W0 : ℤ) := by
      intro k hk; constructor
      · by_contra hlt; push Not at hlt
        exact hk (conjDPauliPair_left_zero (p := p) (ℓ := 0) (fun j hj => by by_contra hne; have := hp_supp j hne; omega) (by omega))
      · by_contra hgt; push Not at hgt
        exact hk (conjDPauliPair_right_zero (p := p) (r := r_end) (fun j hj => by by_contra hne; have := hp_supp j hne; omega) (by omega))
    have ht_ne : t ≠ 0 := fun h0 => by rw [h0] at htm1; simp at htm1
    have htn := Finsupp.support_nonempty_iff.mpr ht_ne
    have ht_min : t.support.min' htn = -1 := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr (by rw [htm1]; decide))
      · exact Finset.le_min' _ _ _ (fun k hk => (ht_supp k (Finsupp.mem_support_iff.mp hk)).1)
    have ht_max : t.support.max' htn = (W0 : ℤ) := by
      apply le_antisymm
      · exact Finset.max'_le _ _ _ (fun k hk => (ht_supp k (Finsupp.mem_support_iff.mp hk)).2)
      · exact Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr (by rw [htW0]; decide))
    have ht_range : pauliRange t = W0 + 2 := by
      simp only [pauliRange, dite_eq_left htn, ht_min, ht_max]; omega
    -- Use conjD (Q0) directly: since conjD Q0 = conjM b h (alphaInv b h Q0) and conjM preserves range,
    -- transInvCoeff (conjD Q0) t = 0
    have hDt_zero : transInvCoeff (conjD Q0) t = 0 := by
      have hinv_zero : ∀ s : PauliStringInf, pauliRange s = W0 + 2 →
          transInvCoeff (alphaInv b h Q0) s = 0 := fun s hs => by
        rw [hQ0_eig_inv s, transInvCoeff_apply_eq_sum Q0 s (fun h0 => by rw [h0, pauliRange] at hs; simp at hs)]
        convert mul_zero lam⁻¹
        apply Finset.sum_eq_zero; intro r hr
        have ⟨hrQ, hrn⟩ := Finset.mem_filter.mp hr
        have h1 := Finset.le_sup (f := pauliRange) hrQ
        rw [← normPauli_pauliRange r, hrn, normPauli_pauliRange, hs] at h1; omega
      have hback : conjD Q0 = conjM b h (alphaInv b h Q0) := by
        rw [alphaInv, conjM_conjMInv]
      have h00 : (alphaInv b h Q0) 0 = 0 := by
        have hcz := conjM_zero_coeff b h (alphaInv b h Q0)
        rw [← hback, conjD_zero_coeff, hQ0_0] at hcz
        exact hcz.symm
      have hC_eq : transInvCoeff (conjM b h (canonRep (alphaInv b h Q0))) t = transInvCoeff (conjD Q0) t := by
        rw [hback]; exact transInvCoeff_conjM_canonRep b h (alphaInv b h Q0) h00 t
      rw [← hC_eq, transInvCoeff_apply_eq_sum _ t ht_ne]
      apply Finset.sum_eq_zero; intro u hu
      have ⟨hum, hun⟩ := Finset.mem_filter.mp hu
      have hrange_C : ∀ s ∈ (canonRep (alphaInv b h Q0)).support, pauliRange s ≤ W0 + 1 := by
        intro s hs
        have hsc := Finsupp.mem_support_iff.mp hs
        rw [canonRep_apply] at hsc
        split_ifs at hsc with hs0 hsi
        · exact absurd rfl hsc
        · by_contra hgt; push Not at hgt
          have hle : pauliRange s ≤ W0 + 2 := by
            rw [transInvCoeff_apply_eq_sum _ s hs0] at hsc
            have hne_f : ((alphaInv b h Q0).support.filter (fun r => normPauli r = normPauli s)).Nonempty := by
              by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hsc; exact hsc rfl
            obtain ⟨r, hr⟩ := hne_f
            have ⟨hrA, hrn⟩ := Finset.mem_filter.mp hr
            have h1 := conjMInv_supportInInterval b h (fun q hq k hk => by
              have hDq := (conjD_mem_support_iff Q0 q).mp hq
              have hQ := hQ0_supp_W0 _ hDq
              have hqeq := (conjDPauliPair_invol' q).2.symm
              constructor
              · by_contra hlt; push Not at hlt; rw [hqeq] at hk
                exact hk (conjDPauliPair_left_zero (ℓ := 0) (fun j hj => by by_contra hne; have := hQ j hne; omega) (by omega))
              · by_contra hgt'; push Not at hgt'; rw [hqeq] at hk
                exact hk (conjDPauliPair_right_zero (r := r_end) (fun j hj => by by_contra hne; have := hQ j hne; omega) (by omega))) r hrA
            have hr_ne : r ≠ 0 := fun h0 => hs0 (by rw [← normPauli_eq_zero_iff s, ← hrn, h0, normPauli_zero])
            have hrn_e := Finsupp.support_nonempty_iff.mpr hr_ne
            have hlo := Finset.le_min' r.support hrn_e _ (fun k hk => (h1 k (Finsupp.mem_support_iff.mp hk)).1)
            have hhi := Finset.max'_le r.support hrn_e _ (fun k hk => (h1 k (Finsupp.mem_support_iff.mp hk)).2)
            rw [← normPauli_pauliRange s, ← hrn, normPauli_pauliRange, pauliRange, dite_eq_left hrn_e]; omega
          exact hsc (hinv_zero s (by omega))
        · exact absurd rfl hsc
      have h1 := conjM_mem_support_pauliRange_le b h _ (W0 + 1) hrange_C hum
      rw [← normPauli_pauliRange u, hun, normPauli_pauliRange, ht_range] at h1; omega
    -- On the other hand, only u = t survives in transInvCoeff (conjD Q0) t, giving (conjDPauliPair p).1 * Q0 p ≠ 0
    have hDt_eq : transInvCoeff (conjD Q0) t = (conjDPauliPair p).1 * Q0 p := by
      rw [transInvCoeff_apply_eq_sum _ t ht_ne]
      have hQ0_split : Q0 = QW + filterOp (fun q => pauliRange q ≠ W0) Q0 := by
        ext q; simp only [QW, Finsupp.add_apply, filterOp_apply]
        by_cases hq : pauliRange q = W0 <;> simp [hq]
      have hrest_zero : ∀ u ∈ (conjD (filterOp (fun q => pauliRange q ≠ W0) Q0)).support,
          normPauli u ≠ normPauli t := by
        intro u hu heq
        have hQu := (conjD_mem_support_iff _ u).mp hu
        have hQne := Finsupp.mem_support_iff.mp hQu
        simp only [filterOp_apply] at hQne
        have hrange_q : pauliRange (conjDPauliPair u).2 ≤ W0 - 1 := by
          split_ifs at hQne with h2
          · have := Finset.le_sup (f := pauliRange) (Finsupp.mem_support_iff.mpr hQne); omega
          · exact absurd rfl hQne
        have h1 := conjDPauliPair_pauliRange_le (conjDPauliPair u).2
        rw [(conjDPauliPair_invol' u).2] at h1
        rw [← normPauli_pauliRange u, heq, normPauli_pauliRange, ht_range] at h1; omega
      have hQW_eq_Q0 : ∀ u, normPauli u = normPauli t → conjD Q0 u = conjD QW u := by
        intro u heq
        conv_lhs => rw [hQ0_split, conjD_add, Finsupp.add_apply]
        have : conjD (filterOp (fun q => pauliRange q ≠ W0) Q0) u = 0 :=
          Finsupp.notMem_support_iff.mp (fun hm => hrest_zero u hm heq)
        rw [this, add_zero]
      have hQW_sum : ∀ u ∈ (conjD QW).support, normPauli u = normPauli t → u = t := by
        intro u hu heq
        have hQu := (conjD_mem_support_iff QW u).mp hu
        have hM := (hQW_ends _ hQu).2.2 (conjDPauliPair u).2 (by simp)
        have hu_s : ∀ k, u k ≠ 0 → -1 ≤ k ∧ k ≤ (W0 : ℤ) := by
          intro k hk
          have hueq := (conjDPauliPair_invol' u).2.symm
          constructor
          · by_contra hlt; push Not at hlt; rw [hueq] at hk
            exact hk (conjDPauliPair_left_zero (p := (conjDPauliPair u).2) (ℓ := 0)
              (fun j hj => by by_contra hne; have := hM j hne; omega) (by omega))
          · by_contra hgt; push Not at hgt; rw [hueq] at hk
            exact hk (conjDPauliPair_right_zero (p := (conjDPauliPair u).2) (r := r_end)
              (fun j hj => by by_contra hne; have := hM j hne; omega) (by omega))
        have hu_ne : u ≠ 0 := fun h0 => ht_ne ((normPauli_eq_zero_iff t).mp (by rw [← heq, h0, normPauli_zero]))
        have hun := Finsupp.support_nonempty_iff.mpr hu_ne
        have hu_r : pauliRange u = W0 + 2 := by rw [← normPauli_pauliRange u, heq, normPauli_pauliRange, ht_range]
        have hu_min : u.support.min' hun = -1 := by
          have h1 := Finset.le_min' u.support hun _ (fun k hk => (hu_s k (Finsupp.mem_support_iff.mp hk)).1)
          have h2 := Finset.max'_le u.support hun _ (fun k hk => (hu_s k (Finsupp.mem_support_iff.mp hk)).2)
          simp only [pauliRange, dite_eq_left hun] at hu_r; omega
        obtain ⟨k, hk⟩ := (exists_shift_eq_iff_normPauli_eq hu_ne ht_ne).mpr heq
        have hk0 : k = 0 := by
          have hsk : (shiftPauli k u).support.Nonempty := by rw [hk]; exact htn
          have hmin_s : (shiftPauli k u).support.min' hsk = u.support.min' hun + k := by
            apply le_antisymm
            · apply Finset.min'_le; rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ (Finset.min'_mem _ hun)
            · apply Finset.le_min'; intro m hm; rw [shiftPauli_support] at hm
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
              have := Finset.min'_le _ x hx; omega
          have heq_m : (shiftPauli k u).support.min' hsk = t.support.min' htn := by congr 1; exact congrArg Finsupp.support hk
          rw [hmin_s, hu_min, ht_min] at heq_m; omega
        rw [hk0, shiftPauli_zero] at hk; exact hk
      have hDt_val : conjD QW t = (conjDPauliPair p).1 * Q0 p := by
        rw [conjD_apply]
        have htp : (conjDPauliPair t).2 = p := (conjDPauliPair_invol' p).2
        have hph : (conjDPauliPair t).1 = (conjDPauliPair p).1 := by
          have h1 := (conjDPauliPair_invol' p).1
          rcases conjDPauliPair_fst_eq_one_or_neg_one p with hpos | hneg
          · rw [hpos, one_mul] at h1; rw [hpos]; exact h1
          · rw [hneg, neg_one_mul] at h1; rw [hneg]; exact neg_eq_iff_eq_neg.mp h1
        have hpQ_eq : QW p = Q0 p := by
          have hpr : pauliRange p = W0 := by
            have := Finsupp.mem_support_iff.mp hp; simp only [QW, filterOp_apply] at this
            split_ifs at this with h1
            · exact h1
            · exact absurd rfl this
          simp [QW, filterOp_apply, hpr]
        rw [htp, hph, hpQ_eq]
      by_cases htm : t ∈ (conjD Q0).support
      · rw [Finset.sum_eq_single t]
        · rw [hQW_eq_Q0 t rfl, hDt_val]
        · intro u hu hne
          have ⟨hu0, hun⟩ := Finset.mem_filter.mp hu
          have huQW : conjD QW u ≠ 0 := by rw [← hQW_eq_Q0 u hun]; exact Finsupp.mem_support_iff.mp hu0
          exact absurd (hQW_sum u (Finsupp.mem_support_iff.mpr huQW) hun) hne
        · intro habs; exact absurd (by rw [Finset.mem_filter]; exact ⟨htm, rfl⟩) habs
      · have h0 := Finsupp.notMem_support_iff.mp htm
        rw [hQW_eq_Q0 t rfl, hDt_val] at h0; rw [h0]
        apply Finset.sum_eq_zero; intro u hu
        have ⟨hu0, hun⟩ := Finset.mem_filter.mp hu
        have huQW : conjD QW u ≠ 0 := by rw [← hQW_eq_Q0 u hun]; exact Finsupp.mem_support_iff.mp hu0
        exact absurd (hQW_sum u (Finsupp.mem_support_iff.mpr huQW) hun) (fun he => htm (he ▸ hu0))
    rw [hDt_eq] at hDt_zero
    have hph_ne : (conjDPauliPair p).1 ≠ 0 := fun h0 => by
      have := norm_conjDPauliPair_fst p; rw [h0, norm_zero] at this; norm_num at this
    have hpQ_ne : Q0 p ≠ 0 := by
      have := Finsupp.mem_support_iff.mp hp; simp only [QW, filterOp_apply] at this
      split_ifs at this
      · exact this
      · exact absurd rfl this
    exact (mul_ne_zero hph_ne hpQ_ne) hDt_zero
  -- From hQW_edge and hconjM_edge, rule out W0 = 1 and get the decomposition QW = u_0 A Z_{W0-1} + Z_0 B u_{W0-1}
  have hW0_ge2 : 2 ≤ W0 := by
    by_contra hlt
    have hW1 : W0 = 1 := by omega
    have hr0 : r_end = 0 := by omega
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hQW_ne
    have hp_edge := hQW_edge p hp
    rw [hr0] at hp_edge
    have hp0_ne : p 0 ≠ 0 := (hQW_ends p hp).1
    have hp0_eq3 : p 0 = 3 := by
      have hp0 := p 0
      rcases hp_edge with h | h <;> (generalize hx : p 0 = x at h hp0_ne; fin_cases x <;> simp [isInPlane] at h hp0_ne; rfl)
    have hQW_eq : QW = QW (pauliSite 0 3) • pauliOp 0 3 := by
      ext q; simp only [Finsupp.smul_apply, smul_eq_mul, pauliOp, Finsupp.single_apply]
      by_cases hq : q = pauliSite 0 3
      · subst hq; simp
      · rw [ite_eq_right (Ne.symm hq), mul_zero]
        by_contra hne0
        have hqm : q ∈ QW.support := Finsupp.mem_support_iff.mpr hne0
        have hq0_ne := (hQW_ends q hqm).1
        have hq_edge := hQW_edge q hqm; rw [hr0] at hq_edge
        have hq0_3 : q 0 = 3 := by
          rcases hq_edge with h | h <;> (generalize hx : q 0 = x at h hq0_ne; fin_cases x <;> simp [isInPlane] at h hq0_ne; rfl)
        have hq_s := (hQW_ends q hqm).2.2 q (by simp)
        apply hq; ext k
        by_cases hk0 : k = 0
        · subst hk0; simp [hq0_3, pauliSite_apply_same]
        · have : q k = 0 := by by_contra hne; have := hq_s k hne; omega
          simp [this, pauliSite_apply_ne hk0]
    have hα_ne : QW (pauliSite 0 3) ≠ 0 := fun h0 => hQW_ne (by rw [hQW_eq, h0, zero_smul])
    have hM_val : conjM b h QW (pauliSite 0 1) =
        QW (pauliSite 0 3) * (Real.sin (2 * b) * Real.sin (2 * h) : ℂ) := by
      rw [hQW_eq, conjM_smul, conjM_pauliOp_Z]
      have h31 : pauliSite 0 3 ≠ pauliSite 0 1 := fun heq => by
        have := congrArg (fun f => f 0) heq; simp [pauliSite_apply_same] at this
      have h21 : pauliSite 0 2 ≠ pauliSite 0 1 := fun heq => by
        have := congrArg (fun f => f 0) heq; simp [pauliSite_apply_same] at this
      simp [eOp, pauliOp, Finsupp.add_apply, h31, h21]
    have hM_ne : pauliSite 0 1 ∈ (conjM b h QW).support := Finsupp.mem_support_iff.mpr (by
      rw [hM_val]
      exact mul_ne_zero hα_ne (by exact_mod_cast mul_ne_zero hs hsh))
    have hcontra := hconjM_edge (pauliSite 0 1) hM_ne
    rw [hr0] at hcontra; simp [pauliSite_apply_same, isInPlane] at hcontra
  exact ⟨hW0_ge2, hconjM_edge, hQW_edge⟩

end ThmNoIntegInf
end StrongETHCircuits.NoLocalCons
