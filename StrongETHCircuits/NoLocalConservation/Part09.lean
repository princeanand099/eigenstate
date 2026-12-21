import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part08

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section ThmNoIntegInf
open scoped Classical in
/-- If `Q ≠ 0` has `min' = 0` on its support and satisfies `transInvCoeff (α(Q)) = λ * transInvCoeff Q`,
then `‖λ‖ = 1`. -/
lemma norm_lam_eq_one (b h : ℝ) (W : ℕ) (Q : LocalOpInf) (lam : ℂ)
    (hQ_ne : Q ≠ 0)
    (hQ_min : ∀ p ∈ Q.support, ∃ hp : p.support.Nonempty, p.support.min' hp = 0)
    (hQ_supp : SupportInInterval Q 0 (W - 1))
    (heig : ∀ p : PauliStringInf, transInvCoeff (alphaOp b h Q) p = lam * transInvCoeff Q p) :
    ‖lam‖ = 1 := by
  let A := alphaOp b h Q
  have hA_supp : SupportInInterval A (-1) W := by
    intro t ht k hk
    have hp := (conjD_mem_support_iff (conjM b h Q) t).mp ht
    have ht_eq : t = (conjDPauliPair (conjDPauliPair t).2).2 := (conjDPauliPair_invol' t).2.symm
    have hM := conjM_supportInInterval b h hQ_supp _ hp
    constructor
    · by_contra hlt; push Not at hlt
      have h0 := conjDPauliPair_left_zero (p := (conjDPauliPair t).2) (ℓ := 0) (k := k)
        (fun j hj => by by_contra hne; have := hM j hne; omega) (by omega)
      rw [ht_eq] at hk; exact hk h0
    · by_contra hgt; push Not at hgt
      have h0 := conjDPauliPair_right_zero (p := (conjDPauliPair t).2) (r := (W : ℤ) - 1) (k := k)
        (fun j hj => by by_contra hne; have := hM j hne; omega) (by omega)
      rw [ht_eq] at hk; exact hk h0
  have hQ_pos : 0 < hsNormSq Q := (hsNormSq_pos_iff Q).mpr hQ_ne
  let F : ℕ → LocalOpInf := fun N => (Finset.range N).sum (fun j : ℕ => shiftOpInf (j : ℤ) Q)
  have hF_alpha : ∀ N : ℕ, alphaOp b h (F N) =
      (Finset.range N).sum (fun j : ℕ => shiftOpInf (j : ℤ) A) := by
    intro N; simp only [F, A]
    induction N with
    | zero => simp [alphaOp_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, alphaOp_add, ih, Finset.sum_range_succ, ← shiftOpInf_alphaOp]
  -- Define interior predicate: W ≤ min' p ≤ N - 2
  let Pint (N : ℕ) (p : PauliStringInf) : Prop :=
    ∃ hp : p.support.Nonempty, (W : ℤ) ≤ p.support.min' hp ∧ p.support.min' hp ≤ (N : ℤ) - 2
  have hshift_min' : ∀ (j : ℤ) (r : PauliStringInf) (hr : r.support.Nonempty),
      ∃ hsr : (shiftPauli j r).support.Nonempty,
        (shiftPauli j r).support.min' hsr = r.support.min' hr + j := by
    intro j r hr
    have hsr : (shiftPauli j r).support.Nonempty := by
      obtain ⟨m, hm⟩ := hr; exact ⟨m + j, by rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ hm⟩
    refine ⟨hsr, le_antisymm ?_ ?_⟩
    · apply Finset.min'_le; rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ (Finset.min'_mem _ hr)
    · apply Finset.le_min'; intro m hm; rw [shiftPauli_support] at hm
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
      have := Finset.min'_le _ x hx; omega
  have hA_min_bounds : ∀ r ∈ A.support, ∃ hr : r.support.Nonempty, -1 ≤ r.support.min' hr ∧ r.support.min' hr ≤ W := by
    intro r hr
    have hne : r ≠ 0 := by
      intro h0
      have h0A : A 0 = 0 := by
        rw [show A = alphaOp b h Q from rfl, alphaOp_zero_coeff]
        by_contra hq0
        obtain ⟨hp, _⟩ := hQ_min 0 (Finsupp.mem_support_iff.mpr hq0)
        simp at hp
      exact Finsupp.mem_support_iff.mp hr (by rw [h0, h0A])
    have hrn := Finsupp.support_nonempty_iff.mpr hne
    have hmem := hA_supp r hr (r.support.min' hrn) (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hrn))
    exact ⟨hrn, hmem.1, hmem.2⟩
  -- For p with Pint N p, (F N) p = transInvCoeff Q p and (alphaOp (F N)) p = transInvCoeff A p
  have hF_eval : ∀ (N : ℕ) (p : PauliStringInf), Pint N p → F N p = transInvCoeff Q p := by
    intro N p ⟨hp, hlo, hhi⟩
    have hp0 : p ≠ 0 := Finsupp.support_nonempty_iff.mp hp
    have hQ_idem : ∀ r ∈ Q.support, normPauli r = r := fun r hr => by
      obtain ⟨hrp, hr0⟩ := hQ_min r hr
      rw [normPauli.eq_def, dite_eq_left hrp, hr0, neg_zero, shiftPauli_zero]
    let m := p.support.min' hp
    have hF_apply : F N p = ∑ j ∈ Finset.range N, Q (shiftPauli (-(j : ℤ)) p) := by
      simp only [F, Finsupp.finsetSum_apply, shiftOpInf_apply]
    rw [hF_apply, transInvCoeff_apply_eq_sum Q p hp0]
    by_cases hm_range : m.toNat ∈ Finset.range N
    · have hm_nn : 0 ≤ m := by omega
      rw [Finset.sum_eq_single m.toNat]
      · have hshift_eq : shiftPauli (-(m.toNat : ℤ)) p = normPauli p := by
          rw [normPauli.eq_def, dite_eq_left hp, Int.toNat_of_nonneg hm_nn]
        rw [hshift_eq]
        by_cases hmem : normPauli p ∈ Q.support
        · rw [Finset.sum_eq_single (normPauli p)]
          · intro r hr hne
            have ⟨hrQ, hrn⟩ := Finset.mem_filter.mp hr
            exact absurd ((hQ_idem r hrQ).symm.trans hrn) hne
          · intro habs; exact absurd (by rw [Finset.mem_filter]; exact ⟨hmem, normPauli_idem p⟩) habs
        · rw [Finsupp.notMem_support_iff.mp hmem]
          symm; apply Finset.sum_eq_zero; intro r hr
          have ⟨hrQ, hrn⟩ := Finset.mem_filter.mp hr
          exact absurd ((hQ_idem r hrQ).symm.trans hrn ▸ hrQ) hmem
      · intro j _ hne
        by_contra hq0
        obtain ⟨hrp, hr0⟩ := hQ_min (shiftPauli (-(j : ℤ)) p) (Finsupp.mem_support_iff.mpr hq0)
        obtain ⟨hsr, hmin_s⟩ := hshift_min' (-(j : ℤ)) p hp
        have : m + -(j : ℤ) = 0 := by rw [← hmin_s]; exact hr0
        omega
      · intro habs; exact absurd hm_range habs
    · exfalso; apply hm_range; rw [Finset.mem_range]; omega
  have hAF_eval : ∀ (N : ℕ) (p : PauliStringInf), Pint N p →
      alphaOp b h (F N) p = transInvCoeff A p := by
    intro N p ⟨hp, hlo, hhi⟩
    have hp0 : p ≠ 0 := Finsupp.support_nonempty_iff.mp hp
    let m := p.support.min' hp
    rw [hF_alpha, Finsupp.finsetSum_apply]
    simp only [shiftOpInf_apply]
    have hsum_eq : ∑ j ∈ Finset.range N, A (shiftPauli (-(j : ℤ)) p) =
        ∑ r ∈ A.support, if normPauli r = normPauli p then A r else 0 := by
      have hLHS_sub : ∑ j ∈ Finset.range N, A (shiftPauli (-(j : ℤ)) p) =
          ∑ r ∈ A.support.filter (fun r => normPauli r = normPauli p), A r := by
        have hLHS_filt : ∑ j ∈ Finset.range N, A (shiftPauli (-(j : ℤ)) p) =
            ∑ j ∈ (Finset.range N).filter (fun (j : ℕ) => shiftPauli (-(j : ℤ)) p ∈ A.support),
              A (shiftPauli (-(j : ℤ)) p) := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j hj hnot
          have hnm : shiftPauli (-(j : ℤ)) p ∉ A.support := fun hm =>
            hnot (Finset.mem_filter.mpr ⟨hj, hm⟩)
          exact Finsupp.notMem_support_iff.mp hnm
        rw [hLHS_filt]
        apply Finset.sum_bij (fun (j : ℕ) _ => shiftPauli (-(j : ℤ)) p)
        · intro j hj
          have ⟨_, hm⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨hm, normPauli_shiftPauli _ p⟩
        · intro j1 _ j2 _ heq
          have : -(j1 : ℤ) = -(j2 : ℤ) := by
            have := congrArg (fun r => if hr : r.support.Nonempty then r.support.min' hr else 0) heq
            obtain ⟨hs1, hmin1⟩ := hshift_min' (-(j1 : ℤ)) p hp
            obtain ⟨hs2, hmin2⟩ := hshift_min' (-(j2 : ℤ)) p hp
            rw [dite_eq_left hs1, dite_eq_left hs2, hmin1, hmin2] at this
            omega
          omega
        · intro r hr
          have ⟨hrA, hrn⟩ := Finset.mem_filter.mp hr
          obtain ⟨hrp, hrm_lo, hrm_hi⟩ := hA_min_bounds r hrA
          have hshift_ex := (exists_shift_eq_iff_normPauli_eq (Finsupp.support_nonempty_iff.mp hrp) hp0).mpr hrn
          obtain ⟨k, hk⟩ := hshift_ex
          obtain ⟨hsr, hmin_s⟩ := hshift_min' k r hrp
          have hk_eq : m = r.support.min' hrp + k := by
            have : (shiftPauli k r).support.min' hsr = p.support.min' hp := by congr 1; exact congrArg Finsupp.support hk
            rw [hmin_s] at this; exact this.symm
          have hk_nn : 0 ≤ k := by omega
          have hk_lt : k.toNat < N := by omega
          have hr_eq : shiftPauli (-(k.toNat : ℤ)) p = r := by
            rw [Int.toNat_of_nonneg hk_nn, ← hk, shiftPauli_add, neg_add_cancel, shiftPauli_zero]
          exact ⟨k.toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hr_eq.symm ▸ hrA⟩, hr_eq⟩
        · intro _ _; rfl
      rw [hLHS_sub, Finset.sum_filter]
    rw [hsum_eq, ← Finset.sum_filter, transInvCoeff_apply_eq_sum A p hp0]
  -- Exact interior norm of F N: (N - W - 1) * hsNormSq Q
  have hF_int_norm : ∀ N : ℕ, W + 2 ≤ N →
      hsNormSq (filterOp (Pint N) (F N)) = ((N - W - 1 : ℕ) : ℝ) * hsNormSq Q := by
    intro N hN
    let S_j : Finset ℤ := (Finset.Icc (W : ℤ) ((N : ℤ) - 2))
    have hcard : S_j.card = N - W - 1 := by
      simp only [S_j, Int.card_Icc]; omega
    have hfilt_eq : filterOp (Pint N) (F N) =
        S_j.sum (fun j : ℤ => shiftOpInf j Q) := by
      ext p; rw [filterOp_apply, Finsupp.finsetSum_apply]
      simp only [shiftOpInf_apply]
      by_cases hp : Pint N p
      · rw [ite_eq_left hp]
        have hev := hF_eval N p hp
        simp only [F, Finsupp.finsetSum_apply, shiftOpInf_apply] at hev
        rw [hev]
        obtain ⟨hpn, hlo, hhi⟩ := hp
        have hp0 := Finsupp.support_nonempty_iff.mp hpn
        let m := p.support.min' hpn
        have hm_mem : m ∈ S_j := Finset.mem_Icc.mpr ⟨hlo, hhi⟩
        simp only [Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single m]
        · rw [transInvCoeff_apply_eq_sum Q p hp0, shiftOpInf_apply]
          have hsh : shiftPauli (-m) p = normPauli p := by simp [normPauli, hpn, m]
          rw [hsh]
          by_cases hmem : normPauli p ∈ Q.support
          · rw [Finset.sum_eq_single (normPauli p)]
            · intro r hr hne
              have ⟨hrQ, hrn⟩ := Finset.mem_filter.mp hr
              obtain ⟨hrp, hr0⟩ := hQ_min r hrQ
              have hr_id : normPauli r = r := by rw [normPauli.eq_def, dite_eq_left hrp, hr0, neg_zero, shiftPauli_zero]
              exact absurd (hr_id.symm.trans hrn) hne
            · intro habs; exact absurd (by rw [Finset.mem_filter]; exact ⟨hmem, normPauli_idem p⟩) habs
          · rw [Finsupp.notMem_support_iff.mp hmem]; apply Finset.sum_eq_zero; intro r hr
            have ⟨hrQ, hrn⟩ := Finset.mem_filter.mp hr
            obtain ⟨hrp, hr0⟩ := hQ_min r hrQ
            have hr_id : normPauli r = r := by rw [normPauli.eq_def, dite_eq_left hrp, hr0, neg_zero, shiftPauli_zero]
            exact absurd (hr_id.symm.trans hrn ▸ hrQ) hmem
        · intro j _ hne; by_contra hq0
          rw [shiftOpInf_apply] at hq0
          obtain ⟨hrp, hr0⟩ := hQ_min (shiftPauli (-j) p) (Finsupp.mem_support_iff.mpr hq0)
          obtain ⟨hsr, hmin_s⟩ := hshift_min' (-j) p hpn
          have : m + -j = 0 := by rw [← hmin_s]; exact hr0
          omega
        · intro habs; exact absurd hm_mem habs
      · rw [ite_eq_right hp]; symm; simp only [Finsupp.finsetSum_apply]; apply Finset.sum_eq_zero; intro j hj
        by_contra hq0
        rw [shiftOpInf_apply] at hq0
        obtain ⟨hrp, hr0⟩ := hQ_min (shiftPauli (-j) p) (Finsupp.mem_support_iff.mpr hq0)
        have hpn : p.support.Nonempty := by
          obtain ⟨m, hm⟩ := hrp
          exact ⟨m + j, by
            have := congrArg (fun f => f (m + j)) (by simp [shiftPauli_add, shiftPauli_zero] : shiftPauli j (shiftPauli (-j) p) = p)
            rw [Finsupp.mem_support_iff]; rw [← this, shiftPauli_apply]
            have := Finsupp.mem_support_iff.mp hm; simpa using this⟩
        obtain ⟨hsr, hmin_s⟩ := hshift_min' (-j) p hpn
        have hmin_eq : p.support.min' hpn = j := by
          have : p.support.min' hpn + -j = 0 := by rw [← hmin_s]; exact hr0
          omega
        have hj_b := Finset.mem_Icc.mp hj
        exact hp ⟨hpn, hmin_eq ▸ hj_b.1, hmin_eq ▸ hj_b.2⟩
    rw [hfilt_eq]
    -- Disjoint supports of shiftOpInf j Q for distinct j
    have hdisj_norm : ∀ (T : Finset ℤ),
        hsNormSq (T.sum (fun j => shiftOpInf j Q)) = (T.card : ℝ) * hsNormSq Q := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [hsNormSq]
      | @insert j T' hj ih =>
        rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have horth : ∀ p, shiftOpInf j Q p = 0 ∨ (T'.sum (fun m => shiftOpInf m Q)) p = 0 := by
          intro p
          by_cases h1 : shiftOpInf j Q p = 0
          · exact Or.inl h1
          · right; rw [Finsupp.finsetSum_apply]; apply Finset.sum_eq_zero; intro m hm
            by_contra h2
            rw [shiftOpInf_apply] at h1 h2
            obtain ⟨hp1, hmin1⟩ := hQ_min _ (Finsupp.mem_support_iff.mpr h1)
            obtain ⟨hp2, hmin2⟩ := hQ_min _ (Finsupp.mem_support_iff.mpr h2)
            have hpn : p.support.Nonempty := by
              obtain ⟨x, hx⟩ := hp1
              exact ⟨x + j, Finsupp.mem_support_iff.mpr (by simpa [shiftPauli_apply] using Finsupp.mem_support_iff.mp hx)⟩
            obtain ⟨_, hm1⟩ := hshift_min' (-j) p hpn
            obtain ⟨_, hm2⟩ := hshift_min' (-m) p hpn
            have hj_eq : p.support.min' hpn + -j = 0 := by rw [← hm1]; exact hmin1
            have hm_eq : p.support.min' hpn + -m = 0 := by rw [← hm2]; exact hmin2
            exact hj ((by omega : j = m) ▸ hm)
        have hadd_norm : hsNormSq (shiftOpInf j Q + T'.sum (fun m => shiftOpInf m Q)) =
            hsNormSq (shiftOpInf j Q) + hsNormSq (T'.sum (fun m => shiftOpInf m Q)) := by
          let U := (shiftOpInf j Q).support ∪ (T'.sum (fun m => shiftOpInf m Q)).support
          rw [hsNormSq_eq_sum_of_subset _ Finsupp.support_add,
              hsNormSq_eq_sum_of_subset (shiftOpInf j Q) Finset.subset_union_left,
              hsNormSq_eq_sum_of_subset (T'.sum (fun m => shiftOpInf m Q)) Finset.subset_union_right,
              ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro p _
          rcases horth p with h1 | h2
          · simp [Finsupp.add_apply, h1]
          · simp [Finsupp.add_apply, h2]
        rw [hadd_norm, hsNormSq_shiftOpInf, ih, add_comm]
    rw [hdisj_norm S_j, hcard]
  -- Interior norm of alphaOp (F N) is ‖lam‖^2 * interior norm of F N
  have hAF_int_norm : ∀ N : ℕ,
      hsNormSq (filterOp (Pint N) (alphaOp b h (F N))) =
      ‖lam‖ ^ 2 * hsNormSq (filterOp (Pint N) (F N)) := by
    intro N
    have heq_op : filterOp (Pint N) (alphaOp b h (F N)) = lam • filterOp (Pint N) (F N) := by
      ext p; simp only [filterOp_apply, Finsupp.smul_apply, smul_eq_mul]
      split_ifs with hp
      · rw [hAF_eval N p hp, hF_eval N p hp, heig p]
      · simp
    rw [heq_op, hsNormSq_smul]
  -- Uniform bound on boundary norms (independent of N)
  let B_bdry : ℝ := ((2 * W + 4 : ℕ) : ℝ) ^ 2 * (hsNormSq Q + hsNormSq A)
  have hF_bdry : ∀ N : ℕ, W + 2 ≤ N →
      hsNormSq (filterOp (fun p => ¬ Pint N p) (F N)) ≤ B_bdry := by
    intro N hN
    let S_b := (Finset.range W) ∪ {N - 1}
    have hcard_b : S_b.card ≤ 2 * W + 4 := by
      have h1 := Finset.card_union_le (Finset.range W) {N - 1}
      simp only [Finset.card_range, Finset.card_singleton] at h1
      change (Finset.range W ∪ {N - 1}).card ≤ 2 * W + 4; omega
    have hsub : ∀ p, filterOp (fun p => ¬ Pint N p) (F N) p =
        filterOp (fun p => ¬ Pint N p) (S_b.sum (fun j => shiftOpInf (j : ℤ) Q)) p := by
      intro p; simp only [filterOp_apply]
      by_cases hp : Pint N p
      · simp [hp]
      · rw [ite_eq_left hp, ite_eq_left hp]
        simp only [F, Finsupp.finsetSum_apply, shiftOpInf_apply]
        symm; apply Finset.sum_subset (by
          intro j hj; rcases Finset.mem_union.mp hj with h1 | h2
          · rw [Finset.mem_range] at h1 ⊢; omega
          · rw [Finset.mem_singleton.mp h2, Finset.mem_range]; omega)
        intro j hj hnot
        by_contra hq0
        obtain ⟨hrp, hr0⟩ := hQ_min (shiftPauli (-(j : ℤ)) p) (Finsupp.mem_support_iff.mpr hq0)
        have hpn : p.support.Nonempty := by
          obtain ⟨x, hx⟩ := hrp
          exact ⟨x + j, Finsupp.mem_support_iff.mpr (by simpa [shiftPauli_apply] using Finsupp.mem_support_iff.mp hx)⟩
        obtain ⟨_, hmin_s⟩ := hshift_min' (-(j : ℤ)) p hpn
        have hmin_eq : p.support.min' hpn = (j : ℤ) := by
          have : p.support.min' hpn + -(j : ℤ) = 0 := by rw [← hmin_s]; exact hr0
          omega
        rw [Finset.mem_range] at hj
        simp only [S_b, Finset.mem_union, Finset.mem_range, Finset.mem_singleton, not_or] at hnot
        exact hp ⟨hpn, by omega, by omega⟩
    have heq_b : filterOp (fun p => ¬ Pint N p) (F N) =
        filterOp (fun p => ¬ Pint N p) (S_b.sum (fun j => shiftOpInf (j : ℤ) Q)) := by ext p; exact hsub p
    rw [heq_b]
    calc hsNormSq (filterOp (fun p => ¬ Pint N p) (S_b.sum (fun j => shiftOpInf (j : ℤ) Q)))
        ≤ hsNormSq (S_b.sum (fun j => shiftOpInf (j : ℤ) Q)) := hsNormSq_filterOp_le _ _
      _ ≤ (S_b.card : ℝ) * ∑ j ∈ S_b, hsNormSq (shiftOpInf (j : ℤ) Q) := hsNormSq_finset_sum_le S_b _
      _ = (S_b.card : ℝ) * ((S_b.card : ℝ) * hsNormSq Q) := by
          simp [hsNormSq_shiftOpInf]
      _ = (S_b.card : ℝ) ^ 2 * hsNormSq Q := by ring
      _ ≤ ((2 * W + 4 : ℕ) : ℝ) ^ 2 * (hsNormSq Q + hsNormSq A) := by
          have hc : (S_b.card : ℝ) ≤ ((2 * W + 4 : ℕ) : ℝ) := by exact_mod_cast hcard_b
          have hsq : (S_b.card : ℝ) ^ 2 ≤ ((2 * W + 4 : ℕ) : ℝ) ^ 2 := by nlinarith
          have hA_nn := hsNormSq_nonneg A
          have hQ_nn := hsNormSq_nonneg Q
          nlinarith
  have hAF_bdry : ∀ N : ℕ, 2 * W + 4 ≤ N →
      hsNormSq (filterOp (fun p => ¬ Pint N p) (alphaOp b h (F N))) ≤ B_bdry := by
    intro N hN
    let S_b := (Finset.range (W + 1)) ∪ (Finset.Icc (N - 2 - W) (N - 1))
    have hcard_b : S_b.card ≤ 2 * W + 4 := by
      have h1 := Finset.card_union_le (Finset.range (W + 1)) (Finset.Icc (N - 2 - W) (N - 1))
      simp only [Finset.card_range, Nat.card_Icc] at h1
      change (Finset.range (W + 1) ∪ Finset.Icc (N - 2 - W) (N - 1)).card ≤ 2 * W + 4; omega
    have heq_b : filterOp (fun p => ¬ Pint N p) (alphaOp b h (F N)) =
        filterOp (fun p => ¬ Pint N p) (S_b.sum (fun j => shiftOpInf (j : ℤ) A)) := by
      ext p; simp only [filterOp_apply]
      by_cases hp : Pint N p
      · simp [hp]
      · rw [ite_eq_left hp, ite_eq_left hp, hF_alpha, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
        simp only [shiftOpInf_apply]
        symm; apply Finset.sum_subset (by
          intro j hj; rcases Finset.mem_union.mp hj with h1 | h2
          · rw [Finset.mem_range] at h1 ⊢; omega
          · rw [Finset.mem_Icc] at h2; rw [Finset.mem_range]; omega)
        intro j hj hnot
        by_contra hA0
        obtain ⟨hrp, hrm_lo, hrm_hi⟩ := hA_min_bounds (shiftPauli (-(j : ℤ)) p) (Finsupp.mem_support_iff.mpr hA0)
        have hpn : p.support.Nonempty := by
          obtain ⟨x, hx⟩ := hrp
          exact ⟨x + j, Finsupp.mem_support_iff.mpr (by simpa [shiftPauli_apply] using Finsupp.mem_support_iff.mp hx)⟩
        obtain ⟨_, hmin_s⟩ := hshift_min' (-(j : ℤ)) p hpn
        have hmin_eq : p.support.min' hpn = (shiftPauli (-(j : ℤ)) p).support.min' hrp + (j : ℤ) := by
          rw [hmin_s]; omega
        rw [Finset.mem_range] at hj
        simp only [S_b, Finset.mem_union, Finset.mem_range, Finset.mem_Icc, not_or] at hnot
        exact hp ⟨hpn, by omega, by omega⟩
    rw [heq_b]
    calc hsNormSq (filterOp (fun p => ¬ Pint N p) (S_b.sum (fun j => shiftOpInf (j : ℤ) A)))
        ≤ hsNormSq (S_b.sum (fun j => shiftOpInf (j : ℤ) A)) := hsNormSq_filterOp_le _ _
      _ ≤ (S_b.card : ℝ) * ∑ j ∈ S_b, hsNormSq (shiftOpInf (j : ℤ) A) := hsNormSq_finset_sum_le S_b _
      _ = (S_b.card : ℝ) ^ 2 * hsNormSq A := by simp [hsNormSq_shiftOpInf]; ring
      _ ≤ ((2 * W + 4 : ℕ) : ℝ) ^ 2 * (hsNormSq Q + hsNormSq A) := by
          have hc : (S_b.card : ℝ) ≤ ((2 * W + 4 : ℕ) : ℝ) := by exact_mod_cast hcard_b
          have hsq : (S_b.card : ℝ) ^ 2 ≤ ((2 * W + 4 : ℕ) : ℝ) ^ 2 := by nlinarith
          have hA_nn := hsNormSq_nonneg A
          have hQ_nn := hsNormSq_nonneg Q
          nlinarith
  -- Split hsNormSq (F N) = hsNormSq (alphaOp (F N)) into interior + boundary
  have hsplit : ∀ (N : ℕ) (X : LocalOpInf),
      hsNormSq X = hsNormSq (filterOp (Pint N) X) + hsNormSq (filterOp (fun p => ¬ Pint N p) X) := by
    intro N X
    rw [hsNormSq_filterOp, hsNormSq_filterOp, hsNormSq, Finset.sum_filter_add_sum_filter_not]
  have hbound : ∀ N : ℕ, 2 * W + 4 ≤ N →
      |‖lam‖ ^ 2 - 1| * (((N - W - 1 : ℕ) : ℝ) * hsNormSq Q) ≤ B_bdry := by
    intro N hN
    have heq_norm : hsNormSq (alphaOp b h (F N)) = hsNormSq (F N) := hsNormSq_alphaOp b h (F N)
    rw [hsplit N (alphaOp b h (F N)), hsplit N (F N), hAF_int_norm N, hF_int_norm N (by omega)] at heq_norm
    have h1 := hF_bdry N (by omega)
    have h2 := hAF_bdry N hN
    have h1nn := hsNormSq_nonneg (filterOp (fun p => ¬ Pint N p) (F N))
    have h2nn := hsNormSq_nonneg (filterOp (fun p => ¬ Pint N p) (alphaOp b h (F N)))
    have hdiff : (‖lam‖ ^ 2 - 1) * (((N - W - 1 : ℕ) : ℝ) * hsNormSq Q) =
        hsNormSq (filterOp (fun p => ¬ Pint N p) (F N)) -
        hsNormSq (filterOp (fun p => ¬ Pint N p) (alphaOp b h (F N))) := by linarith
    rw [show |‖lam‖ ^ 2 - 1| * (((N - W - 1 : ℕ) : ℝ) * hsNormSq Q) =
        |(‖lam‖ ^ 2 - 1) * (((N - W - 1 : ℕ) : ℝ) * hsNormSq Q)| by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hQ_pos))]]
    rw [hdiff, abs_le]; constructor <;> linarith
  have hsq_eq : ‖lam‖ ^ 2 = 1 := by
    by_contra hne
    have hpos : 0 < |‖lam‖ ^ 2 - 1| * hsNormSq Q :=
      mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hQ_pos
    let M : ℕ := Nat.ceil (B_bdry / (|‖lam‖ ^ 2 - 1| * hsNormSq Q)) + 1
    let N : ℕ := M + 2 * W + 4
    have hle := hbound N (by omega)
    have hM_gt : B_bdry / (|‖lam‖ ^ 2 - 1| * hsNormSq Q) < (M : ℝ) := by
      have := Nat.le_ceil (B_bdry / (|‖lam‖ ^ 2 - 1| * hsNormSq Q))
      exact lt_of_le_of_lt this (by exact_mod_cast Nat.lt_succ_self _)
    have hgt : B_bdry < |‖lam‖ ^ 2 - 1| * (((N - W - 1 : ℕ) : ℝ) * hsNormSq Q) := by
      have hNW : (M : ℝ) ≤ ((N - W - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ N - W - 1)
      have h1 : B_bdry < (M : ℝ) * (|‖lam‖ ^ 2 - 1| * hsNormSq Q) := (div_lt_iff₀ hpos).mp hM_gt
      nlinarith
    linarith
  nlinarith [norm_nonneg lam]


lemma transInvCoeff_alphaOp_of_eq (b h : ℝ) (Q : LocalOpInf) (lam : ℂ)
    (_heig : ∀ p : PauliStringInf, transInvCoeff (alphaOp b h Q) p = lam * transInvCoeff Q p)
    (X : LocalOpInf) :
    ∀ p : PauliStringInf, transInvCoeff (alphaOp b h X) p =
      ∑ r ∈ X.support, X r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p := by
  intro p
  induction X using Finsupp.induction_linear with
  | zero => simp [alphaOp_zero, transInvCoeff]
  | add A B ihA ihB =>
    rw [alphaOp_add, transInvCoeff_add, ihA, ihB]
    have hsum_A : ∑ r ∈ A.support, A r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p =
        ∑ r ∈ A.support ∪ B.support, A r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p :=
      Finset.sum_subset Finset.subset_union_left (fun r _ hr => by
        simp [Finsupp.notMem_support_iff.mp hr])
    have hsum_B : ∑ r ∈ B.support, B r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p =
        ∑ r ∈ A.support ∪ B.support, B r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p :=
      Finset.sum_subset Finset.subset_union_right (fun r _ hr => by
        simp [Finsupp.notMem_support_iff.mp hr])
    have hsum_AB : ∑ r ∈ (A + B).support, (A + B) r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p =
        ∑ r ∈ A.support ∪ B.support, (A + B) r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p :=
      Finset.sum_subset Finsupp.support_add (fun r _ hr => by
        simp [Finsupp.notMem_support_iff.mp hr])
    rw [hsum_A, hsum_B, hsum_AB, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; simp [Finsupp.add_apply, add_mul]
  | single r c =>
    by_cases hc : c = 0
    · subst hc; simp [alphaOp_zero, transInvCoeff]
    · rw [Finsupp.support_single r hc, Finset.sum_singleton, Finsupp.single_eq_same,
          show Finsupp.single r c = c • Finsupp.single r 1 by simp,
          alphaOp_smul, transInvCoeff_smul]

lemma shiftOpInf_alphaInv (b h : ℝ) (k : ℤ) (A : LocalOpInf) :
    shiftOpInf k (alphaInv b h A) = alphaInv b h (shiftOpInf k A) := by
  have h1 : alphaOp b h (shiftOpInf k (alphaInv b h A)) = shiftOpInf k A := by
    rw [← shiftOpInf_alphaOp, alphaOp_alphaInv]
  have := congrArg (alphaInv b h) h1
  rwa [alphaInv_alphaOp] at this

lemma conjM_mem_support_exists_eq_support (b h : ℝ) (Y : LocalOpInf) {r : PauliStringInf}
    (hr : r ∈ (conjM b h Y).support) :
    ∃ q ∈ Y.support, q.support = r.support := by
  have hsum : conjM b h Y = ∑ q ∈ Y.support, Y q • conjM b h (Finsupp.single q 1) := by
    have hY : Y = ∑ q ∈ Y.support, Y q • Finsupp.single q 1 := by
      ext p; simp [Finsupp.single_apply, Finset.sum_apply']
    conv_lhs => rw [hY]
    have hlin : ∀ (S : Finset PauliStringInf) (f : PauliStringInf → LocalOpInf),
        conjM b h (∑ q ∈ S, f q) = ∑ q ∈ S, conjM b h (f q) := by
      intro S f; induction S using Finset.cons_induction with
      | empty => simp [conjM_zero]
      | cons a s ha ih => rw [Finset.sum_cons, conjM_add, ih, Finset.sum_cons]
    rw [hlin]
    apply Finset.sum_congr rfl; intro q _; rw [conjM_smul]
  have hr' : (conjM b h Y) r ≠ 0 := Finsupp.mem_support_iff.mp hr
  rw [hsum] at hr'
  simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul] at hr'
  by_contra hall; push Not at hall
  apply hr'
  apply Finset.sum_eq_zero; intro q hq
  have h0 : conjM b h (Finsupp.single q 1) r = 0 := by
    by_contra hne
    have heqs := conjM_single_mem_support_eq_support b h q 1 (Finsupp.mem_support_iff.mpr hne)
    exact hall q hq heqs.symm
  rw [h0, mul_zero]

lemma conjM_mem_support_pauliRange_le (b h : ℝ) (Y : LocalOpInf) (R : ℕ)
    (hY : ∀ q ∈ Y.support, pauliRange q ≤ R) {r : PauliStringInf}
    (hr : r ∈ (conjM b h Y).support) :
    pauliRange r ≤ R := by
  obtain ⟨q, hq, heqs⟩ := conjM_mem_support_exists_eq_support b h Y hr
  have hreq : pauliRange r = pauliRange q := by
    unfold pauliRange
    by_cases hqn : q.support.Nonempty
    · have hrn : r.support.Nonempty := heqs ▸ hqn
      simp only [dite_eq_left hrn, dite_eq_left hqn]
      simp only [heqs]
    · have hrn : ¬ r.support.Nonempty := heqs ▸ hqn
      simp [hqn, hrn]
  rw [hreq]; exact hY q hq

lemma transInvCoeff_conjM_canonRep (b h : ℝ) (X : LocalOpInf) (hX0 : X 0 = 0)
    (p : PauliStringInf) :
    transInvCoeff (conjM b h (canonRep X)) p = transInvCoeff (conjM b h X) p := by
  have hlin : ∀ Z : LocalOpInf,
      transInvCoeff (conjM b h Z) p =
        ∑ r ∈ Z.support, Z r * transInvCoeff (conjM b h (Finsupp.single r 1)) p := by
    intro Z
    induction Z using Finsupp.induction_linear with
    | zero => simp [conjM_zero, transInvCoeff]
    | add A B ihA ihB =>
      rw [conjM_add, transInvCoeff_add, ihA, ihB]
      have hsum_A : ∑ r ∈ A.support, A r * transInvCoeff (conjM b h (Finsupp.single r 1)) p =
          ∑ r ∈ A.support ∪ B.support, A r * transInvCoeff (conjM b h (Finsupp.single r 1)) p :=
        Finset.sum_subset Finset.subset_union_left (fun r _ hr => by
          simp [Finsupp.notMem_support_iff.mp hr])
      have hsum_B : ∑ r ∈ B.support, B r * transInvCoeff (conjM b h (Finsupp.single r 1)) p =
          ∑ r ∈ A.support ∪ B.support, B r * transInvCoeff (conjM b h (Finsupp.single r 1)) p :=
        Finset.sum_subset Finset.subset_union_right (fun r _ hr => by
          simp [Finsupp.notMem_support_iff.mp hr])
      have hsum_AB : ∑ r ∈ (A + B).support, (A + B) r * transInvCoeff (conjM b h (Finsupp.single r 1)) p =
          ∑ r ∈ A.support ∪ B.support, (A + B) r * transInvCoeff (conjM b h (Finsupp.single r 1)) p :=
        Finset.sum_subset Finsupp.support_add (fun r _ hr => by
          simp [Finsupp.notMem_support_iff.mp hr])
      rw [hsum_A, hsum_B, hsum_AB, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _; simp [Finsupp.add_apply, add_mul]
    | single r c =>
      by_cases hc : c = 0
      · subst hc; simp [conjM_zero, transInvCoeff]
      · rw [Finsupp.support_single r hc, Finset.sum_singleton, Finsupp.single_eq_same,
            show Finsupp.single r c = c • Finsupp.single r 1 by simp,
            conjM_smul, transInvCoeff_smul]
  rw [hlin (canonRep X), hlin X]
  have hshift_single : ∀ r : PauliStringInf, r ≠ 0 →
      transInvCoeff (conjM b h (Finsupp.single (normPauli r) 1)) p =
      transInvCoeff (conjM b h (Finsupp.single r 1)) p := fun r hr => by
    have hrn := Finsupp.support_nonempty_iff.mpr hr
    have heq : Finsupp.single (normPauli r) (1 : ℂ) =
        shiftOpInf (-(r.support.min' hrn)) (Finsupp.single r 1) := by
      simp [normPauli, hrn, shiftOpInf_single]
    rw [heq, ← shiftOpInf_conjM, transInvCoeff_shiftOpInf]
  have hgroup : ∀ Z : LocalOpInf, Z 0 = 0 →
      ∑ r ∈ Z.support, Z r * transInvCoeff (conjM b h (Finsupp.single r 1)) p =
        ∑ u ∈ (Z.support.image normPauli),
          transInvCoeff Z u * transInvCoeff (conjM b h (Finsupp.single u 1)) p := fun Z hZ0 => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := normPauli) (t := Z.support.image normPauli)
          (fun r hr => Finset.mem_image_of_mem normPauli hr)]
    apply Finset.sum_congr rfl; intro u hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    have hs0 : s ≠ 0 := fun h0 => by subst h0; exact Finsupp.mem_support_iff.mp hs hZ0
    have hns0 : normPauli s ≠ 0 := fun h => hs0 ((normPauli_eq_zero_iff s).mp h)
    rw [transInvCoeff_apply_eq_sum Z (normPauli s) hns0, normPauli_idem, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r hr
    have ⟨_, hrn⟩ := Finset.mem_filter.mp hr
    have hr0 : r ≠ 0 := fun h0 => hns0 (by rw [← hrn, h0, normPauli_zero])
    rw [← hrn, hshift_single r hr0]
  rw [hgroup (canonRep X) (canonRep_zero_coeff X), hgroup X hX0]
  have hsub : (canonRep X).support.image normPauli ⊆ X.support.image normPauli := by
    intro u hu
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    have hsc := Finsupp.mem_support_iff.mp hs
    rw [canonRep_apply] at hsc
    split_ifs at hsc with hs0 hmin
    · exact absurd rfl hsc
    · rw [transInvCoeff_apply_eq_sum X s hs0] at hsc
      have hne_f : (X.support.filter (fun r => normPauli r = normPauli s)).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hsc; exact hsc rfl
      obtain ⟨r, hr⟩ := hne_f
      have ⟨hrX, hrn⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_image.mpr ⟨r, hrX, hrn⟩
    · exact absurd rfl hsc
  rw [Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl; intro u _
    rw [transInvCoeff_canonRep X hX0 u]
  · intro u hu hnot
    have h0 : transInvCoeff (canonRep X) u = 0 := by
      have hu0 : u ≠ 0 := by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
        have hr0 : r ≠ 0 := fun h0 => by subst h0; exact Finsupp.mem_support_iff.mp hr hX0
        exact fun h => hr0 ((normPauli_eq_zero_iff r).mp h)
      have hu_idem : normPauli u = u := by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu; exact normPauli_idem r
      rw [transInvCoeff_apply_eq_sum (canonRep X) u hu0, hu_idem]
      apply Finset.sum_eq_zero; intro r hr
      have ⟨hrC, hrn⟩ := Finset.mem_filter.mp hr
      exact absurd (Finset.mem_image.mpr ⟨r, hrC, hrn⟩) hnot
    rw [h0, zero_mul]

lemma transInvCoeff_alphaOp_eq_of_transInvCoeff_eq (b h : ℝ) (A B : LocalOpInf)
    (hAB : ∀ p, transInvCoeff A p = transInvCoeff B p) :
    ∀ p, transInvCoeff (alphaOp b h A) p = transInvCoeff (alphaOp b h B) p := by
  intro p
  have hA0 : A 0 = B 0 := by have := hAB 0; rwa [transInvCoeff_zero_eq, transInvCoeff_zero_eq] at this
  have hcanon : canonRep A = canonRep B := by
    ext r; rw [canonRep_apply, canonRep_apply]
    split_ifs <;> simp [hAB r]
  have h1 : ∀ X : LocalOpInf,
      transInvCoeff (alphaOp b h X) p =
        X 0 * transInvCoeff (alphaOp b h oneOp) p +
        transInvCoeff (alphaOp b h (X - X 0 • oneOp)) p := fun X => by
    conv_lhs => rw [show X = X 0 • oneOp + (X - X 0 • oneOp) by simp]
    rw [alphaOp_add, transInvCoeff_add, alphaOp_smul, transInvCoeff_smul]
  rw [h1 A, h1 B, hA0]
  have hA'0 : (A - A 0 • oneOp) 0 = 0 := by simp [oneOp]
  have hB'0 : (B - B 0 • oneOp) 0 = 0 := by simp [oneOp]
  have hcA : canonRep (A - A 0 • oneOp) = canonRep A := by
    ext r; rw [canonRep_apply, canonRep_apply]
    split_ifs with h0 hr
    · rfl
    · have := transInvCoeff_add (A - A 0 • oneOp) (A 0 • oneOp) r
      rw [sub_add_cancel, transInvCoeff_smul] at this
      have h10 : transInvCoeff oneOp r = 0 := by
        unfold transInvCoeff; simp [oneOp, shiftPauli_zero_op, Ne.symm h0]
      rw [h10, mul_zero, add_zero] at this; exact this.symm
    · rfl
  have hcB : canonRep (B - B 0 • oneOp) = canonRep B := by
    ext r; rw [canonRep_apply, canonRep_apply]
    split_ifs with h0 hr
    · rfl
    · have := transInvCoeff_add (B - B 0 • oneOp) (B 0 • oneOp) r
      rw [sub_add_cancel, transInvCoeff_smul] at this
      have h10 : transInvCoeff oneOp r = 0 := by
        unfold transInvCoeff; simp [oneOp, shiftPauli_zero_op, Ne.symm h0]
      rw [h10, mul_zero, add_zero] at this; exact this.symm
    · rfl
  have heq_rem : transInvCoeff (alphaOp b h (A - A 0 • oneOp)) p =
      transInvCoeff (alphaOp b h (B - B 0 • oneOp)) p := by
    rw [← transInvCoeff_alphaOp_canonRep b h _ hA'0 p,
        ← transInvCoeff_alphaOp_canonRep b h _ hB'0 p, hcA, hcB, hcanon]
  rw [hA0] at heq_rem
  rw [heq_rem]

lemma transInvCoeff_alphaInv_eigen (b h : ℝ) (Q : LocalOpInf) (lam : ℂ) (hlam : lam ≠ 0)
    (heig : ∀ p : PauliStringInf, transInvCoeff (alphaOp b h Q) p = lam * transInvCoeff Q p) :
    ∀ p : PauliStringInf, transInvCoeff (alphaInv b h Q) p = lam⁻¹ * transInvCoeff Q p := by
  have h1 : ∀ p, transInvCoeff (alphaOp b h (alphaInv b h Q)) p =
      transInvCoeff (alphaOp b h (lam⁻¹ • Q)) p := by
    intro p
    rw [alphaOp_alphaInv, alphaOp_smul, transInvCoeff_smul, heig p, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]
  -- Apply alphaInv to both sides via canonRep
  have hcanon_eq : ∀ X Y : LocalOpInf,
      (∀ p, transInvCoeff X p = transInvCoeff Y p) →
      ∀ p, transInvCoeff (alphaInv b h X) p = transInvCoeff (alphaInv b h Y) p := by
    intro X Y hXY p
    have h0 : X 0 = Y 0 := by have := hXY 0; rwa [transInvCoeff_zero_eq, transInvCoeff_zero_eq] at this
    have hlin : ∀ Z : LocalOpInf,
        transInvCoeff (alphaInv b h Z) p =
          ∑ r ∈ Z.support, Z r * transInvCoeff (alphaInv b h (Finsupp.single r 1)) p := by
      intro Z
      induction Z using Finsupp.induction_linear with
      | zero =>
        have hz : alphaInv b h 0 = 0 := by
          have := alphaInv_alphaOp b h 0; rwa [alphaOp_zero] at this
        simp [hz, transInvCoeff]
      | add A B ihA ihB =>
        have hadd : alphaInv b h (A + B) = alphaInv b h A + alphaInv b h B := by
          have := alphaInv_alphaOp b h (alphaInv b h A + alphaInv b h B)
          rw [alphaOp_add, alphaOp_alphaInv, alphaOp_alphaInv] at this
          exact this
        rw [hadd, transInvCoeff_add, ihA, ihB]
        have hsum_A : ∑ r ∈ A.support, A r * transInvCoeff (alphaInv b h (Finsupp.single r 1)) p =
            ∑ r ∈ A.support ∪ B.support, A r * transInvCoeff (alphaInv b h (Finsupp.single r 1)) p :=
          Finset.sum_subset Finset.subset_union_left (fun r _ hr => by
            simp [Finsupp.notMem_support_iff.mp hr])
        have hsum_B : ∑ r ∈ B.support, B r * transInvCoeff (alphaInv b h (Finsupp.single r 1)) p =
            ∑ r ∈ A.support ∪ B.support, B r * transInvCoeff (alphaInv b h (Finsupp.single r 1)) p :=
          Finset.sum_subset Finset.subset_union_right (fun r _ hr => by
            simp [Finsupp.notMem_support_iff.mp hr])
        have hsum_AB : ∑ r ∈ (A + B).support, (A + B) r * transInvCoeff (alphaInv b h (Finsupp.single r 1)) p =
            ∑ r ∈ A.support ∪ B.support, (A + B) r * transInvCoeff (alphaInv b h (Finsupp.single r 1)) p :=
          Finset.sum_subset Finsupp.support_add (fun r _ hr => by
            simp [Finsupp.notMem_support_iff.mp hr])
        rw [hsum_A, hsum_B, hsum_AB, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _; simp [Finsupp.add_apply, add_mul]
      | single r c =>
        by_cases hc : c = 0
        · subst hc
          have hz : alphaInv b h 0 = 0 := by
            have := alphaInv_alphaOp b h 0; rwa [alphaOp_zero] at this
          simp [hz, transInvCoeff]
        · have hsmul : ∀ (d : ℂ) (Z : LocalOpInf), alphaInv b h (d • Z) = d • alphaInv b h Z := fun d Z => by
            have := alphaInv_alphaOp b h (d • alphaInv b h Z)
            rw [alphaOp_smul, alphaOp_alphaInv] at this; exact this
          rw [Finsupp.support_single r hc, Finset.sum_singleton, Finsupp.single_eq_same,
              show Finsupp.single r c = c • Finsupp.single r 1 by simp, hsmul, transInvCoeff_smul]
    rw [hlin X, hlin Y]
    have hshift_single : ∀ r : PauliStringInf, r ≠ 0 →
        transInvCoeff (alphaInv b h (Finsupp.single (normPauli r) 1)) p =
        transInvCoeff (alphaInv b h (Finsupp.single r 1)) p := fun r hr => by
      have hrn := Finsupp.support_nonempty_iff.mpr hr
      have heq : Finsupp.single (normPauli r) (1 : ℂ) =
          shiftOpInf (-(r.support.min' hrn)) (Finsupp.single r 1) := by
        simp [normPauli, hrn, shiftOpInf_single]
      rw [heq, ← shiftOpInf_alphaInv, transInvCoeff_shiftOpInf]
    have hgroup : ∀ Z : LocalOpInf,
        ∑ r ∈ Z.support, Z r * transInvCoeff (alphaInv b h (Finsupp.single r 1)) p =
          Z 0 * transInvCoeff (alphaInv b h (Finsupp.single 0 1)) p +
          ∑ u ∈ ((Z.support.erase 0).image normPauli),
            transInvCoeff Z u * transInvCoeff (alphaInv b h (Finsupp.single u 1)) p := fun Z => by
      have hsp : ∑ r ∈ Z.support, Z r * transInvCoeff (alphaInv b h (Finsupp.single r 1)) p =
          Z 0 * transInvCoeff (alphaInv b h (Finsupp.single 0 1)) p +
          ∑ r ∈ Z.support.erase 0, Z r * transInvCoeff (alphaInv b h (Finsupp.single r 1)) p := by
        by_cases hm : (0 : PauliStringInf) ∈ Z.support
        · exact (Finset.add_sum_erase Z.support
            (fun r => Z r * transInvCoeff (alphaInv b h (Finsupp.single r 1)) p) hm).symm
        · rw [Finsupp.notMem_support_iff.mp hm, zero_mul, zero_add, Finset.erase_eq_of_notMem hm]
      rw [hsp]; congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := normPauli) (t := (Z.support.erase 0).image normPauli)
            (fun r hr => Finset.mem_image_of_mem normPauli hr)]
      apply Finset.sum_congr rfl; intro u hu
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      have hns0 : normPauli s ≠ 0 := fun h => hs0 ((normPauli_eq_zero_iff s).mp h)
      rw [transInvCoeff_apply_eq_sum Z (normPauli s) hns0, normPauli_idem, Finset.sum_mul]
      have hfilt_eq : (Z.support.erase 0).filter (fun r => normPauli r = normPauli s) =
          Z.support.filter (fun r => normPauli r = normPauli s) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨fun h0 => hns0 (by rw [← h2, h0, normPauli_zero]), h1⟩, h2⟩
      rw [hfilt_eq]; apply Finset.sum_congr rfl; intro r hr
      have ⟨hrZ, hrn⟩ := Finset.mem_filter.mp hr
      have hr0 : r ≠ 0 := fun h0 => hns0 (by rw [← hrn, h0, normPauli_zero])
      rw [← hrn, hshift_single r hr0]
    rw [hgroup X, hgroup Y, h0]; congr 1
    let S := (X.support.erase 0).image normPauli ∪ (Y.support.erase 0).image normPauli
    have hSX : ∑ u ∈ (X.support.erase 0).image normPauli,
          transInvCoeff X u * transInvCoeff (alphaInv b h (Finsupp.single u 1)) p =
        ∑ u ∈ S, transInvCoeff X u * transInvCoeff (alphaInv b h (Finsupp.single u 1)) p := by
      apply Finset.sum_subset Finset.subset_union_left; intro u huS hu
      have hnu0 : u ≠ 0 := by
        intro h0; subst h0
        rcases Finset.mem_union.mp huS with h1 | h2
        · exact hu h1
        · obtain ⟨s, hs, hs0⟩ := Finset.mem_image.mp h2
          exact (Finset.mem_erase.mp hs).1 ((normPauli_eq_zero_iff s).mp hs0)
      have hnu_idem : normPauli u = u := by
        rcases Finset.mem_union.mp huS with h1 | h2
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h1; exact normPauli_idem s
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h2; exact normPauli_idem s
      have hzero : transInvCoeff X u = 0 := by
        rw [transInvCoeff_apply_eq_sum X u hnu0, hnu_idem]; apply Finset.sum_eq_zero; intro r hr
        have ⟨hrX, hrn⟩ := Finset.mem_filter.mp hr
        have hr0 : r ≠ 0 := fun h0 => by rw [h0, normPauli_zero] at hrn; exact hnu0 hrn.symm
        exact absurd (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hr0, hrX⟩, hrn⟩) hu
      rw [hzero, zero_mul]
    have hSY : ∑ u ∈ (Y.support.erase 0).image normPauli,
          transInvCoeff Y u * transInvCoeff (alphaInv b h (Finsupp.single u 1)) p =
        ∑ u ∈ S, transInvCoeff Y u * transInvCoeff (alphaInv b h (Finsupp.single u 1)) p := by
      apply Finset.sum_subset Finset.subset_union_right; intro u huS hu
      have hnu0 : u ≠ 0 := by
        intro h0; subst h0
        rcases Finset.mem_union.mp huS with h1 | h2
        · obtain ⟨s, hs, hs0⟩ := Finset.mem_image.mp h1
          exact (Finset.mem_erase.mp hs).1 ((normPauli_eq_zero_iff s).mp hs0)
        · exact hu h2
      have hnu_idem : normPauli u = u := by
        rcases Finset.mem_union.mp huS with h1 | h2
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h1; exact normPauli_idem s
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h2; exact normPauli_idem s
      have hzero : transInvCoeff Y u = 0 := by
        rw [transInvCoeff_apply_eq_sum Y u hnu0, hnu_idem]; apply Finset.sum_eq_zero; intro r hr
        have ⟨hrY, hrn⟩ := Finset.mem_filter.mp hr
        have hr0 : r ≠ 0 := fun h0 => by rw [h0, normPauli_zero] at hrn; exact hnu0 hrn.symm
        exact absurd (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hr0, hrY⟩, hrn⟩) hu
      rw [hzero, zero_mul]
    rw [hSX, hSY]; apply Finset.sum_congr rfl; intro u _; rw [hXY u]
  intro p
  have := hcanon_eq (alphaOp b h (alphaInv b h Q)) (alphaOp b h (lam⁻¹ • Q)) h1 p
  rw [alphaInv_alphaOp, alphaInv_alphaOp, transInvCoeff_smul] at this
  exact this

lemma conjM_pauliOp_Y (b h : ℝ) (j : ℤ) :
    conjM b h (pauliOp j 2) =
      (Real.cos (2 * b) * Real.cos (2 * h) : ℂ) • pauliOp j 2 +
      (Real.cos (2 * b) * Real.sin (2 * h) : ℂ) • pauliOp j 1 -
      (Real.sin (2 * b) : ℂ) • pauliOp j 3 := by
  rw [conjM, conjK_pauliOp]
  simp only [conjKbSite, conjF_add, conjF_single_pauli]
  ext p
  simp only [conjFhSite, pauliOp, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring


end ThmNoIntegInf
end StrongETHCircuits.NoLocalCons
