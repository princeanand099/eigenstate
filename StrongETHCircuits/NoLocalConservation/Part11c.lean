import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part11b

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section ThmNoIntegInf

open scoped Classical in
lemma thm_nointeg_contra_A_t (b h : ℝ)
    (W0 : ℕ) (hW0_ge2 : 2 ≤ W0)
    (Q' A' B' : LocalOpInf)
    (hQ'_range : ∀ p ∈ Q'.support, pauliRange p ≤ W0)
    (hQ'_W : filterOp (fun p => pauliRange p = W0) Q' =
      localMul (localMul (uOp b 0) A') (pauliOp ((W0 : ℤ) - 1) 3) +
      localMul (localMul (pauliOp 0 3) B') (uOp b ((W0 : ℤ) - 1)))
    (hA'_supp : SupportInInterval A' 1 (((W0 : ℤ) - 1) - 1))
    (hB'_supp : SupportInInterval B' 1 (((W0 : ℤ) - 1) - 1))
    (t : PauliStringInf)
    (ht_supp : ∀ j, t j ≠ 0 → 1 ≤ j ∧ j ≤ (W0 : ℤ))
    (ht1 : isInPlane (t 1) = true)
    (htW : t (W0 : ℤ) = 3)
    (ht_ne : t ≠ 0)
    (htn : t.support.Nonempty)
    (ht_min : t.support.min' htn = 1)
    (ht_max : t.support.max' htn = (W0 : ℤ))
    (ht_range : pauliRange t = W0) :
    transInvCoeff (alphaOp b h Q') t =
      (Real.sin (2 * b) : ℂ) *
        conjD (localMul (localMul (pauliOp 0 3) (conjM b h A')) (eOp h ((W0 : ℤ) - 1))) t := by
  let r_end : ℤ := (W0 : ℤ) - 1
  have h0r : (0 : ℤ) ≠ r_end := by omega
  have hmul3_single := thm_nointeg_mul3_single r_end h0r
  let M1 : LocalOpInf := conjM b h A'
  have hM1_supp : SupportInInterval M1 1 (r_end - 1) := conjM_supportInInterval b h hA'_supp
  let LHS_raw : LocalOpInf := conjD (localMul (localMul (pauliOp 0 3) M1) (eOp h r_end))
  rw [transInvCoeff_apply_eq_sum _ t ht_ne]
  have hQ'_split : Q' = filterOp (fun p => pauliRange p = W0) Q' +
      filterOp (fun p => pauliRange p ≠ W0) Q' := by
    ext p; simp only [Finsupp.add_apply, filterOp_apply]
    by_cases hp : pauliRange p = W0 <;> simp [hp]
  -- Lower-range terms cannot contribute to P t
  have hlow_zero : ∀ u ∈ (alphaOp b h (filterOp (fun p => pauliRange p ≠ W0) Q')).support,
      normPauli u ≠ normPauli t := by
    intro u hu heq
    have hM_u := (conjD_mem_support_iff _ u).mp hu
    have hq := (conjDPauliPair_invol' u).2.symm
    obtain ⟨p, hp, hpeq⟩ := conjM_mem_support_exists_eq_support b h _ hM_u
    have hp_range : pauliRange p ≤ W0 - 1 := by
      have hne := Finsupp.mem_support_iff.mp hp
      simp only [filterOp_apply] at hne
      split_ifs at hne with h2
      · have := hQ'_range p (Finsupp.mem_support_iff.mpr hne); omega
      · exact absurd rfl hne
    have hMu_range : pauliRange (conjDPauliPair u).2 ≤ W0 - 1 := by
      have hr1 : pauliRange (conjDPauliPair u).2 = pauliRange p := by
        unfold pauliRange
        by_cases hpn : p.support.Nonempty
        · have hn' : (conjDPauliPair u).2.support.Nonempty := hpeq ▸ hpn
          simp only [dite_eq_left hn', hpeq]
        · have hn' : ¬ (conjDPauliPair u).2.support.Nonempty := hpeq ▸ hpn
          simp [hpn, hn']
      omega
    let r := (conjDPauliPair u).2
    have hr_ne : r ≠ 0 := fun h0 => by
      have heq' : normPauli (conjDPauliPair r).2 = normPauli t := by rwa [← hq]
      rw [h0, conjDPauliPair_zero] at heq'; exact ht_ne ((normPauli_eq_zero_iff t).mp heq'.symm)
    have hrn := Finsupp.support_nonempty_iff.mpr hr_ne
    have hu_ne : u ≠ 0 := fun h0 => ht_ne ((normPauli_eq_zero_iff t).mp (by rw [← heq, h0, normPauli_zero]))
    have hun := Finsupp.support_nonempty_iff.mpr hu_ne
    let ℓ := r.support.min' hrn
    let rr := r.support.max' hrn
    have hu_left : ∀ k, k < ℓ - 1 → u k = 0 := fun k hk => by
      rw [hq]; exact conjDPauliPair_left_zero (p := r) (ℓ := ℓ)
        (fun j hj => by by_contra hn; exact not_le_of_gt hj (Finset.min'_le r.support j (Finsupp.mem_support_iff.mpr hn))) hk
    have hu_right : ∀ k, rr + 1 < k → u k = 0 := fun k hk => by
      rw [hq]; exact conjDPauliPair_right_zero (p := r) (r := rr)
        (fun j hj => by by_contra hn; exact not_le_of_gt hj (Finset.le_max' r.support j (Finsupp.mem_support_iff.mpr hn))) hk
    have hu_range : pauliRange u = W0 := by rw [← normPauli_pauliRange u, heq, normPauli_pauliRange, ht_range]
    have hlo : ℓ - 1 ≤ u.support.min' hun :=
      Finset.le_min' u.support hun _ (fun k hk => by by_contra hlt; push Not at hlt; exact Finsupp.mem_support_iff.mp hk (hu_left k hlt))
    have hhi : u.support.max' hun ≤ rr + 1 :=
      Finset.max'_le u.support hun _ (fun k hk => by by_contra hgt; push Not at hgt; exact Finsupp.mem_support_iff.mp hk (hu_right k hgt))
    have hu_min_in : isInPlane (u (u.support.min' hun)) = true := by
      obtain ⟨k, hk⟩ := (exists_shift_eq_iff_normPauli_eq hu_ne ht_ne).mpr heq
      have hsk : (shiftPauli k u).support.Nonempty := by rw [hk]; exact htn
      have hms : (shiftPauli k u).support.min' hsk = u.support.min' hun + k := by
        apply le_antisymm
        · apply Finset.min'_le; rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ (Finset.min'_mem _ hun)
        · apply Finset.le_min'; intro m hm; rw [shiftPauli_support] at hm
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
          have := Finset.min'_le _ x hx; omega
      have heqm : (shiftPauli k u).support.min' hsk = t.support.min' htn := by congr 1; exact congrArg Finsupp.support hk
      rw [hms, ht_min] at heqm
      have := congrArg (fun f => f 1) hk
      simp only [shiftPauli_apply] at this
      rw [show (1 : ℤ) - k = u.support.min' hun by omega] at this
      rw [this]; exact ht1
    by_cases hin_l : isInPlane (r ℓ) = true
    · have hlm1 : u (ℓ - 1) = 3 := by
        rw [hq]; have := conjDPauliPair_left_edge (p := r) (ℓ := ℓ)
          (fun j hj => by by_contra hn; exact not_le_of_gt hj (Finset.min'_le r.support j (Finsupp.mem_support_iff.mpr hn)))
        simpa [hin_l] using this
      have hmin_eq : u.support.min' hun = ℓ - 1 :=
        le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr (by rw [hlm1]; decide))) hlo
      rw [hmin_eq, hlm1] at hu_min_in; simp [isInPlane] at hu_min_in
    · have hlm1_0 : u (ℓ - 1) = 0 := by
        rw [hq]; have := conjDPauliPair_left_edge (p := r) (ℓ := ℓ)
          (fun j hj => by by_contra hn; exact not_le_of_gt hj (Finset.min'_le r.support j (Finsupp.mem_support_iff.mpr hn)))
        have hf : isInPlane (r ℓ) = false := by cases h' : isInPlane (r ℓ) with | false => rfl | true => exact absurd h' hin_l
        simpa [hf] using this
      have hmin_ge : ℓ ≤ u.support.min' hun :=
        Finset.le_min' u.support hun _ (fun k hk => by
          have hk' : ℓ - 1 ≤ k := by by_contra hlt; push Not at hlt; exact Finsupp.mem_support_iff.mp hk (hu_left k hlt)
          by_cases hke : k = ℓ - 1
          · subst hke; exact absurd hlm1_0 (Finsupp.mem_support_iff.mp hk)
          · omega)
      have hrl_3 : r ℓ = 3 := by
        have hne0 : r ℓ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hrn)
        have hf : isInPlane (r ℓ) = false := by cases h' : isInPlane (r ℓ) with | false => rfl | true => exact absurd h' hin_l
        generalize hx : r ℓ = x at hne0 hf; fin_cases x <;> simp [isInPlane] at hne0 hf ⊢
      have hul_03 : u ℓ = 0 ∨ u ℓ = 3 := by
        rw [hq, conjDPauliPair_snd_apply r ℓ, hrl_3]
        cases h1 : isInPlane (r (ℓ - 1)) <;> cases h2 : isInPlane (r (ℓ + 1)) <;> simp [isInPlane, pauliMulIdx]
      rcases hul_03 with hul0 | hul3
      · have hmin_ge1 : ℓ + 1 ≤ u.support.min' hun := Finset.le_min' u.support hun _ (fun k hk => by
          by_cases h1 : k = ℓ
          · subst h1; exact absurd hul0 (Finsupp.mem_support_iff.mp hk)
          · have hk_ge : ℓ ≤ k := le_trans hmin_ge (Finset.min'_le u.support k hk); omega)
        have hW_u : ((u.support.max' hun - u.support.min' hun + 1).toNat) = W0 := by
          simpa [pauliRange, hun] using hu_range
        have hW_r : ((rr - ℓ + 1).toNat) ≤ W0 - 1 := by
          have h1 : pauliRange r ≤ W0 - 1 := hMu_range
          have h2 : pauliRange r = (rr - ℓ + 1).toNat := by simp [pauliRange, hrn, ℓ, rr]
          omega
        omega
      · have hmin_eq : u.support.min' hun = ℓ :=
          le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr (by rw [hul3]; decide))) hmin_ge
        rw [hmin_eq, hul3] at hu_min_in; simp [isInPlane] at hu_min_in
  -- Helper: for any u with normPauli u = normPauli t, u has min' in-plane and max' = 3
  have hu_edges : ∀ u, normPauli u = normPauli t →
      ∃ (hun : u.support.Nonempty),
        pauliRange u = W0 ∧ isInPlane (u (u.support.min' hun)) = true ∧ u (u.support.max' hun) = 3 := by
    intro u heq
    have hu_ne : u ≠ 0 := fun h0 => ht_ne ((normPauli_eq_zero_iff t).mp (by rw [← heq, h0, normPauli_zero]))
    have hun := Finsupp.support_nonempty_iff.mpr hu_ne
    have hrange : pauliRange u = W0 := by rw [← normPauli_pauliRange u, heq, normPauli_pauliRange, ht_range]
    obtain ⟨k, hk⟩ := (exists_shift_eq_iff_normPauli_eq hu_ne ht_ne).mpr heq
    have hsk : (shiftPauli k u).support.Nonempty := by rw [hk]; exact htn
    have hms : (shiftPauli k u).support.min' hsk = u.support.min' hun + k := by
      apply le_antisymm
      · apply Finset.min'_le; rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ (Finset.min'_mem _ hun)
      · apply Finset.le_min'; intro m hm; rw [shiftPauli_support] at hm
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
        have := Finset.min'_le _ x hx; omega
    have hxs : (shiftPauli k u).support.max' hsk = u.support.max' hun + k := by
      apply le_antisymm
      · apply Finset.max'_le; intro m hm; rw [shiftPauli_support] at hm
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
        have := Finset.le_max' _ x hx; omega
      · apply Finset.le_max'; rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ (Finset.max'_mem _ hun)
    have heqmin : (shiftPauli k u).support.min' hsk = t.support.min' htn := by
      congr 1; exact congrArg Finsupp.support hk
    have heqmax : (shiftPauli k u).support.max' hsk = t.support.max' htn := by
      congr 1; exact congrArg Finsupp.support hk
    rw [hms, ht_min] at heqmin
    rw [hxs, ht_max] at heqmax
    refine ⟨hun, hrange, ?_, ?_⟩
    · have := congrArg (fun f => f 1) hk
      simp only [shiftPauli_apply] at this
      rw [show (1 : ℤ) - k = u.support.min' hun by omega] at this
      rw [this]; exact ht1
    · have := congrArg (fun f => f (W0 : ℤ)) hk
      simp only [shiftPauli_apply] at this
      rw [show (W0 : ℤ) - k = u.support.max' hun by omega] at this
      rw [this]; exact htW
  -- In alphaOp b h (filterOp ... Q'), only the sin(2b) * LHS_raw term survives at u = t
  have hQW_only : ∀ u, normPauli u = normPauli t →
      alphaOp b h Q' u = alphaOp b h (localMul (localMul (uOp b 0) A') (pauliOp r_end 3) +
        localMul (localMul (pauliOp 0 3) B') (uOp b r_end)) u := fun u heq => by
    conv_lhs => rw [hQ'_split, alphaOp_add, Finsupp.add_apply, hQ'_W]
    rw [Finsupp.notMem_support_iff.mp (fun hm => hlow_zero u hm heq), add_zero]
  have hM_u_eq : conjM b h (localMul (localMul (uOp b 0) A') (pauliOp r_end 3) +
      localMul (localMul (pauliOp 0 3) B') (uOp b r_end)) =
      (Real.cos (2 * b) : ℂ) • localMul (localMul (pauliOp 0 3) M1) (pauliOp r_end 3) +
      (Real.sin (2 * b) : ℂ) • localMul (localMul (pauliOp 0 3) M1) (eOp h r_end) +
      (Real.cos (2 * b) : ℂ) • localMul (localMul (pauliOp 0 3) (conjM b h B')) (pauliOp r_end 3) +
      (Real.sin (2 * b) : ℂ) • localMul (localMul (eOp h 0) (conjM b h B')) (pauliOp r_end 3) := by
    simp only [conjM_add, conjM_localMul, conjM_uOp, conjM_pauliOp_Z, M1,
      localMul_add_left, localMul_add_right, localMul_smul_left, localMul_smul_right,
      add_assoc]
  -- Actually, use the right edge too: for Z_0 X Z_{r_end}, max' u ≤ r_end + 1 = W0,
  -- and since r_end = 3 (not in-plane), u W0 = 0, so max' u ≤ r_end = W0 - 1.
  -- Since u 0 = 0 only if min' u ≥ 1, pauliRange u ≤ (W0 - 1) - 1 + 1 = W0 - 1 < W0!
  have hZZ_zero : ∀ (X : LocalOpInf) (u : PauliStringInf),
      SupportInInterval X 0 r_end →
      (∀ r ∈ X.support, r 0 = 3 ∧ r r_end = 3) →
      normPauli u = normPauli t →
      conjD X u = 0 := by
    intro X u hXs hX0r heq
    by_contra hne
    obtain ⟨hun, hrange, humin, humax⟩ := hu_edges u heq
    let r := (conjDPauliPair u).2
    have hr_mem : r ∈ X.support := (conjD_mem_support_iff X u).mp (Finsupp.mem_support_iff.mpr hne)
    have huq : u = (conjDPauliPair r).2 := (conjDPauliPair_invol' u).2.symm
    have hrl : ∀ j, j < 0 → r j = 0 := fun j hj => by
      by_contra hn; have := hXs r hr_mem j hn; omega
    have hrr : ∀ j, r_end < j → r j = 0 := fun j hj => by
      by_contra hn; have := hXs r hr_mem j hn; omega
    have hu_lt0 : ∀ j, j < 0 → u j = 0 := fun j hj => by
      rw [huq]
      by_cases hjm : j < -1
      · exact conjDPauliPair_left_zero hrl hjm
      · have : j = -1 := by omega
        subst this
        have := conjDPauliPair_left_edge (p := r) (ℓ := 0) hrl
        simpa [(hX0r r hr_mem).1, isInPlane] using this
    have hu_gt_r : ∀ j, r_end < j → u j = 0 := fun j hj => by
      rw [huq]
      by_cases hjm : r_end + 1 < j
      · exact conjDPauliPair_right_zero hrr hjm
      · have : j = r_end + 1 := by omega
        subst this
        have := conjDPauliPair_right_edge (p := r) (r := r_end) hrr
        simpa [(hX0r r hr_mem).2, isInPlane] using this
    have hmin_ge0 : 0 ≤ u.support.min' hun :=
      Finset.le_min' u.support hun _ (fun k hk => by
        by_contra hlt; push Not at hlt; exact Finsupp.mem_support_iff.mp hk (hu_lt0 k hlt))
    have hmax_le_r : u.support.max' hun ≤ r_end :=
      Finset.max'_le u.support hun _ (fun k hk => by
        by_contra hgt; push Not at hgt; exact Finsupp.mem_support_iff.mp hk (hu_gt_r k hgt))
    have hmin_eq0 : u.support.min' hun = 0 := by
      simp only [pauliRange, dite_eq_left hun] at hrange; omega
    have hmax_eq_r : u.support.max' hun = r_end := by
      simp only [pauliRange, dite_eq_left hun] at hrange; omega
    have hu0_in : isInPlane (u 0) = true := by rwa [← hmin_eq0]
    -- Compute u 0 = pauliMulIdx (r 0) (if isInPlane (r 1) then 3 else 0) = pauliMulIdx 3 (3 or 0) ∈ {0, 3}, never in-plane!
    have hu0_val : u 0 = 0 ∨ u 0 = 3 := by
      rw [huq, conjDPauliPair_snd_apply r 0, (hX0r r hr_mem).1]
      cases h1 : isInPlane (r (0 - 1)) <;> cases h2 : isInPlane (r (0 + 1)) <;> simp [isInPlane, pauliMulIdx]
    rcases hu0_val with h0 | h3
    · rw [h0] at hu0_in; simp [isInPlane] at hu0_in
    · rw [h3] at hu0_in; simp [isInPlane] at hu0_in
  -- Terms with e_0 MB' Z_{r_end} have in-plane at site 0, so conjD puts Z at site -1 => min' u = -1, not in-plane!
  have heZ_zero : ∀ (X : LocalOpInf) (u : PauliStringInf),
      SupportInInterval X 0 r_end →
      (∀ r ∈ X.support, isInPlane (r 0) = true) →
      normPauli u = normPauli t →
      conjD X u = 0 := by
    intro X u hXs hX0 heq
    by_contra hne
    obtain ⟨hun, _, humin, _⟩ := hu_edges u heq
    let r := (conjDPauliPair u).2
    have hr_mem : r ∈ X.support := (conjD_mem_support_iff X u).mp (Finsupp.mem_support_iff.mpr hne)
    have huq : u = (conjDPauliPair r).2 := (conjDPauliPair_invol' u).2.symm
    have hrl : ∀ j, j < 0 → r j = 0 := fun j hj => by
      by_contra hn; have := hXs r hr_mem j hn; omega
    have hu_lt : ∀ j, j < -1 → u j = 0 := fun j hj => by
      rw [huq]; exact conjDPauliPair_left_zero hrl hj
    have hu_m1 : u (-1) = 3 := by
      rw [huq]
      have := conjDPauliPair_left_edge (p := r) (ℓ := 0) hrl
      simpa [hX0 r hr_mem] using this
    have hmin_eq : u.support.min' hun = -1 :=
      le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr (by rw [hu_m1]; decide)))
        (Finset.le_min' u.support hun _ (fun k hk => by
          by_contra hlt; push Not at hlt; exact Finsupp.mem_support_iff.mp hk (hu_lt k hlt)))
    rw [hmin_eq, hu_m1] at humin; simp [isInPlane] at humin
  have hM1_s : SupportInInterval M1 1 (r_end - 1) := conjM_supportInInterval b h hA'_supp
  have hMB_s : SupportInInterval (conjM b h B') 1 (r_end - 1) := conjM_supportInInterval b h hB'_supp
  have h_term_supp : ∀ (L R : LocalOpInf) (X : LocalOpInf),
      SupportInInterval L 0 0 → SupportInInterval X 1 (r_end - 1) → SupportInInterval R r_end r_end →
      SupportInInterval (localMul (localMul L X) R) 0 r_end := fun L R X hL hX hR =>
    localMul_supportInInterval
      (localMul_supportInInterval
        (fun p hp k hk => by have := hL p hp k hk; omega)
        (fun p hp k hk => by have := hX p hp k hk; omega))
      (fun p hp k hk => by have := hR p hp k hk; omega)
  have h_term_Z0 : ∀ (X : LocalOpInf),
      SupportInInterval X 1 (r_end - 1) →
      ∀ r ∈ (localMul (localMul (pauliOp 0 3) X) (pauliOp r_end 3)).support, r 0 = 3 ∧ r r_end = 3 := by
    intro X hX r hr
    have hXsum : X = ∑ p ∈ X.support, X p • Finsupp.single p 1 := by
      ext q; simp [Finset.sum_apply', Finsupp.single_apply]
    have hlin : ∀ (S : Finset PauliStringInf) (f : PauliStringInf → LocalOpInf),
        localMul (localMul (pauliOp 0 3) (∑ p ∈ S, f p)) (pauliOp r_end 3) =
          ∑ p ∈ S, localMul (localMul (pauliOp 0 3) (f p)) (pauliOp r_end 3) := by
      intro S f; induction S using Finset.cons_induction with
      | empty => simp [localMul_zero_left, localMul_zero_right]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, localMul_add_right, localMul_add_left, ih]
    have hr' := Finsupp.mem_support_iff.mp hr
    rw [hXsum, hlin, Finset.sum_apply'] at hr'
    obtain ⟨p, hp, hne⟩ : ∃ p ∈ X.support,
        localMul (localMul (pauliOp 0 3) (X p • Finsupp.single p 1)) (pauliOp r_end 3) r ≠ 0 := by
      by_contra hall; push Not at hall; exact hr' (Finset.sum_eq_zero hall)
    rw [localMul_smul_right, localMul_smul_left, hmul3_single p 3 3 (hX p hp),
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at hne
    have hreq : r = pauliSite 0 3 + p + pauliSite r_end 3 := by
      by_contra hn; exact hne (by simp [Ne.symm hn])
    subst hreq
    have hp0 : p 0 = 0 := by by_contra h; have := hX p hp 0 h; omega
    have hpr : p r_end = 0 := by by_contra h; have := hX p hp r_end h; omega
    exact ⟨by simp [pauliSite_apply_same, pauliSite_apply_ne h0r, hp0],
           by simp [pauliSite_apply_same, pauliSite_apply_ne h0r.symm, hpr]⟩
  have h_term_e0 : ∀ (X : LocalOpInf),
      SupportInInterval X 1 (r_end - 1) →
      ∀ r ∈ (localMul (localMul (eOp h 0) X) (pauliOp r_end 3)).support, isInPlane (r 0) = true := by
    intro X hX r hr
    have hXsum : X = ∑ p ∈ X.support, X p • Finsupp.single p 1 := by
      ext q; simp [Finset.sum_apply', Finsupp.single_apply]
    have hlin : ∀ (S : Finset PauliStringInf) (f : PauliStringInf → LocalOpInf),
        localMul (localMul (eOp h 0) (∑ p ∈ S, f p)) (pauliOp r_end 3) =
          ∑ p ∈ S, localMul (localMul (eOp h 0) (f p)) (pauliOp r_end 3) := by
      intro S f; induction S using Finset.cons_induction with
      | empty => simp [localMul_zero_left, localMul_zero_right]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, localMul_add_right, localMul_add_left, ih]
    have hr' := Finsupp.mem_support_iff.mp hr
    rw [hXsum, hlin, Finset.sum_apply'] at hr'
    obtain ⟨p, hp, hne⟩ : ∃ p ∈ X.support,
        localMul (localMul (eOp h 0) (X p • Finsupp.single p 1)) (pauliOp r_end 3) r ≠ 0 := by
      by_contra hall; push Not at hall; exact hr' (Finset.sum_eq_zero hall)
    have hp0 : p 0 = 0 := by by_contra h; have := hX p hp 0 h; omega
    simp only [eOp, localMul_add_left, localMul_smul_left, localMul_smul_right,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      hmul3_single p 1 3 (hX p hp), hmul3_single p 2 3 (hX p hp), Finsupp.single_apply] at hne
    by_cases h1 : pauliSite 0 1 + p + pauliSite r_end 3 = r
    · rw [← h1]; simp [pauliSite_apply_same, pauliSite_apply_ne h0r, hp0, isInPlane]
    · by_cases h2 : pauliSite 0 2 + p + pauliSite r_end 3 = r
      · rw [← h2]; simp [pauliSite_apply_same, pauliSite_apply_ne h0r, hp0, isInPlane]
      · simp [h1, h2] at hne
  -- Evaluate the sum over u with normPauli u = normPauli t: only u = t survives in LHS_raw
  have hsum_eq : ∑ u ∈ (alphaOp b h Q').support.filter (fun u => normPauli u = normPauli t),
      alphaOp b h Q' u = (Real.sin (2 * b) : ℂ) * LHS_raw t := by
    have hval : ∀ u, normPauli u = normPauli t →
        alphaOp b h Q' u = (Real.sin (2 * b) : ℂ) * LHS_raw u := fun u heq => by
      rw [hQW_only u heq, alphaOp, hM_u_eq]
      simp only [conjD_add, conjD_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [hZZ_zero _ u (h_term_supp _ _ _ (pauliOp_supportInInterval 0 3) hM1_s (pauliOp_supportInInterval r_end 3))
            (h_term_Z0 M1 hM1_s) heq,
          hZZ_zero _ u (h_term_supp _ _ _ (pauliOp_supportInInterval 0 3) hMB_s (pauliOp_supportInInterval r_end 3))
            (h_term_Z0 _ hMB_s) heq,
          heZ_zero _ u (h_term_supp _ _ _ (eOp_supportInInterval h 0) hMB_s (pauliOp_supportInInterval r_end 3))
            (h_term_e0 _ hMB_s) heq]
      simp [LHS_raw]
    have hLHS_only_t : ∀ u, normPauli u = normPauli t → u ≠ t → LHS_raw u = 0 := by
      intro u heq hne_t
      by_contra hne
      obtain ⟨hun, hrange, humin, _⟩ := hu_edges u heq
      let r := (conjDPauliPair u).2
      have hr_mem : r ∈ (localMul (localMul (pauliOp 0 3) M1) (eOp h r_end)).support :=
        (conjD_mem_support_iff _ u).mp (Finsupp.mem_support_iff.mpr hne)
      have huq : u = (conjDPauliPair r).2 := (conjDPauliPair_invol' u).2.symm
      have hXs := h_term_supp _ _ _ (pauliOp_supportInInterval 0 3) hM1_s (eOp_supportInInterval h r_end)
      have hrl : ∀ j, j < 0 → r j = 0 := fun j hj => by
        by_contra hn; have := hXs r hr_mem j hn; omega
      have hrr : ∀ j, r_end < j → r j = 0 := fun j hj => by
        by_contra hn; have := hXs r hr_mem j hn; omega
      have hr0_eq : r 0 = 3 := by
        have hMsum : M1 = ∑ p ∈ M1.support, M1 p • Finsupp.single p 1 := by
          ext q; simp [Finset.sum_apply', Finsupp.single_apply]
        have hlin : ∀ (S : Finset PauliStringInf) (f : PauliStringInf → LocalOpInf),
            localMul (localMul (pauliOp 0 3) (∑ p ∈ S, f p)) (eOp h r_end) =
              ∑ p ∈ S, localMul (localMul (pauliOp 0 3) (f p)) (eOp h r_end) := by
          intro S f; induction S using Finset.cons_induction with
          | empty => simp [localMul_zero_left, localMul_zero_right]
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, localMul_add_right, localMul_add_left, ih]
        have hr' := Finsupp.mem_support_iff.mp hr_mem
        rw [hMsum, hlin, Finset.sum_apply'] at hr'
        obtain ⟨p, hp, hpne⟩ : ∃ p ∈ M1.support,
            localMul (localMul (pauliOp 0 3) (M1 p • Finsupp.single p 1)) (eOp h r_end) r ≠ 0 := by
          by_contra hall; push Not at hall; exact hr' (Finset.sum_eq_zero hall)
        have hp0 : p 0 = 0 := by by_contra h; have := hM1_s p hp 0 h; omega
        simp only [eOp, localMul_add_right, localMul_smul_right, localMul_smul_left,
          Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          hmul3_single p 3 1 (hM1_s p hp), hmul3_single p 3 2 (hM1_s p hp), Finsupp.single_apply] at hpne
        by_cases h1 : pauliSite 0 3 + p + pauliSite r_end 1 = r
        · rw [← h1]; simp [pauliSite_apply_same, pauliSite_apply_ne h0r, hp0]
        · by_cases h2 : pauliSite 0 3 + p + pauliSite r_end 2 = r
          · rw [← h2]; simp [pauliSite_apply_same, pauliSite_apply_ne h0r, hp0]
          · simp [h1, h2] at hpne
      have hu_lt0 : ∀ j, j < 0 → u j = 0 := fun j hj => by
        rw [huq]
        by_cases hjm : j < -1
        · exact conjDPauliPair_left_zero hrl hjm
        · have : j = -1 := by omega
          subst this
          have := conjDPauliPair_left_edge (p := r) (ℓ := 0) hrl
          simpa [hr0_eq, isInPlane] using this
      have hu_gtW : ∀ j, (W0 : ℤ) < j → u j = 0 := fun j hj => by
        rw [huq]; exact conjDPauliPair_right_zero hrr (by omega)
      have hmin_ge0 : 0 ≤ u.support.min' hun :=
        Finset.le_min' u.support hun _ (fun k hk => by
          by_contra hlt; push Not at hlt; exact Finsupp.mem_support_iff.mp hk (hu_lt0 k hlt))
      have hmax_leW : u.support.max' hun ≤ (W0 : ℤ) :=
        Finset.max'_le u.support hun _ (fun k hk => by
          by_contra hgt; push Not at hgt; exact Finsupp.mem_support_iff.mp hk (hu_gtW k hgt))
      have hmin_ne0 : u.support.min' hun ≠ 0 := fun h0 => by
        rw [h0] at humin
        have hu0_val : u 0 = 0 ∨ u 0 = 3 := by
          rw [huq, conjDPauliPair_snd_apply r 0, hr0_eq]
          cases h1 : isInPlane (r (0 - 1)) <;> cases h2 : isInPlane (r (0 + 1)) <;> simp [isInPlane, pauliMulIdx]
        rcases hu0_val with h0' | h3'
        · rw [h0'] at humin; simp [isInPlane] at humin
        · rw [h3'] at humin; simp [isInPlane] at humin
      have hmin_eq1 : u.support.min' hun = 1 := by
        have hW_u : ((u.support.max' hun - u.support.min' hun + 1).toNat) = W0 := by
          simpa [pauliRange, hun] using hrange
        omega
      have hu_eq_t : u = t := by
        have hnu : normPauli u = shiftPauli (-1) u := by simp [normPauli, hun, hmin_eq1]
        have hnt : normPauli t = shiftPauli (-1) t := by simp [normPauli, htn, ht_min]
        rw [hnu, hnt] at heq
        have := congrArg (shiftPauli 1) heq
        simpa [shiftPauli_add, shiftPauli_zero] using this
      exact hne_t hu_eq_t
    by_cases htm : t ∈ (alphaOp b h Q').support
    · have hs1 : ∑ u ∈ (alphaOp b h Q').support.filter (fun u => normPauli u = normPauli t),
          alphaOp b h Q' u = alphaOp b h Q' t := by
        refine Finset.sum_eq_single_of_mem t (Finset.mem_filter.mpr ⟨htm, rfl⟩) ?_
        intro u hu hne_t
        have hnu := (Finset.mem_filter.mp hu).2
        rw [hval u hnu, hLHS_only_t u hnu hne_t, mul_zero]
      rw [hs1, hval t rfl]
    · have hzt : alphaOp b h Q' t = 0 := Finsupp.notMem_support_iff.mp htm
      rw [hval t rfl] at hzt
      rw [hzt]
      apply Finset.sum_eq_zero; intro u hu
      have hnu := (Finset.mem_filter.mp hu).2
      by_cases htu : u = t
      · subst htu; exact absurd (Finset.mem_filter.mp hu).1 htm
      · rw [hval u hnu, hLHS_only_t u hnu htu, mul_zero]
  exact hsum_eq

end ThmNoIntegInf
end StrongETHCircuits.NoLocalCons
