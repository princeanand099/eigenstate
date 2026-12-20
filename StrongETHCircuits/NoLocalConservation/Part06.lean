import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part05

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section AlphaOp
/-- From the boundary equation `(★_{n,w})`, `M^* A M` carries only `X` or `Y` at site `1`,
and therefore `A u_1 A^* = -u_1`. -/
lemma star_anticomm_u1 (b h : ℝ) (n : ℕ) (hn : 1 ≤ n) (wx wy : ℝ) (μ : ℂ) (A : LocalOpInf)
    (hA_unit : IsUnitaryOp A) (hA_supp : SupportInInterval A 1 n)
    (hstar : conjD (localMul (localMul (pauliOp 0 3) (conjM b h A)) (eOp h (n + 1))) =
      μ • localMul (localMul (wOp wx wy 1) (shiftOpInf 1 A)) (pauliOp (n + 2) 3)) :
    (∀ q ∈ (conjM b h A).support, isInPlane (q 1) = true) ∧
    localMul (localMul A (uOp b 1)) (localStar A) = -uOp b 1 := by
  have hRHS_0 : ∀ t ∈ (μ • localMul (localMul (wOp wx wy 1) (shiftOpInf 1 A)) (pauliOp (n + 2) 3)).support,
      t 0 = 0 := by
    intro t ht
    have ht' : t ∈ (localMul (localMul (wOp wx wy 1) (shiftOpInf 1 A)) (pauliOp (n + 2) 3)).support :=
      Finsupp.mem_support_iff.mpr (fun h0 => (Finsupp.mem_support_iff.mp ht) (by simp [h0]))
    have hsupp : SupportInInterval (localMul (localMul (wOp wx wy 1) (shiftOpInf 1 A)) (pauliOp (n + 2) 3)) 1 (n + 2) :=
      localMul_supportInInterval
        (localMul_supportInInterval
          (fun p hp k hk => by have := wOp_supportInInterval wx wy 1 p hp k hk; omega)
          (fun p hp k hk => by have := shiftOpInf_supportInInterval 1 hA_supp p hp k hk; omega))
        (fun p hp k hk => by have := pauliOp_supportInInterval (n + 2) 3 p hp k hk; omega)
    by_contra hne
    have := hsupp t ht' 0 hne
    omega
  have hM_supp : SupportInInterval (conjM b h A) 1 n := conjM_supportInInterval b h hA_supp
  have hM_inPlane : ∀ q ∈ (conjM b h A).support, isInPlane (q 1) = true := by
    intro q hq
    by_contra hnot
    have hnot_f : isInPlane (q 1) = false := by
      cases hq1 : isInPlane (q 1) <;> simp_all
    -- Build the input string p = Z_0 * q * X_{n+1} (or Y_{n+1})
    have hcoeff_ne : ∀ (a : Fin 4), (a = 1 ∨ a = 2) →
        localMul (localMul (pauliOp 0 3) (conjM b h A)) (pauliOp (n + 1) a)
          (pauliStringMul (pauliStringMul (pauliSite 0 3) q).2 (pauliSite (n + 1) a)).2 ≠ 0 := by
      intro a _
      -- Uniqueness of product with single-site Paulis at 0 and n+1
      have : ∀ (X : LocalOpInf) (j : ℤ) (x : Fin 4) (r : PauliStringInf),
          localMul X (pauliOp j x) (pauliStringMul r (pauliSite j x)).2 =
            X r * (pauliStringMul r (pauliSite j x)).1 := by
        intro X j x r
        rw [pauliOp]
        induction X using Finsupp.induction_linear with
        | zero => simp [localMul_zero_left]
        | add u v hu hv =>
          rw [localMul_add_left, Finsupp.add_apply, hu, hv, Finsupp.add_apply, add_mul]
        | single s c =>
          rw [localMul_single_single, Finsupp.single_apply, Finsupp.single_apply]
          by_cases hsr : s = r
          · subst hsr; simp
          · have hne : (pauliStringMul s (pauliSite j x)).2 ≠ (pauliStringMul r (pauliSite j x)).2 := by
              intro heq; apply hsr; ext k
              have hk := congrArg (fun f => f k) heq
              simp only [pauliStringMul_snd_apply] at hk
              by_cases hkj : k = j
              · subst hkj; rw [pauliSite_apply_same] at hk
                have := congrArg (fun y => pauliMulIdx y x) hk
                simp only [pauliMulIdx_assoc, pauliMulIdx_self, pauliMulIdx_zero_right] at this
                exact congrArg Fin.val this
              · simp only [pauliSite_apply_ne hkj, pauliMulIdx_zero_right] at hk
                exact congrArg Fin.val hk
            simp [hsr, hne]
      have hleft : ∀ (j : ℤ) (x : Fin 4) (X : LocalOpInf) (r : PauliStringInf),
          localMul (pauliOp j x) X (pauliStringMul (pauliSite j x) r).2 =
            X r * (pauliStringMul (pauliSite j x) r).1 := by
        intro j x X r
        rw [pauliOp]
        induction X using Finsupp.induction_linear with
        | zero => simp [localMul_zero_right]
        | add u v hu hv =>
          rw [localMul_add_right, Finsupp.add_apply, hu, hv, Finsupp.add_apply, add_mul]
        | single s c =>
          rw [localMul_single_single, Finsupp.single_apply, Finsupp.single_apply]
          by_cases hsr : s = r
          · subst hsr; simp
          · have hne : (pauliStringMul (pauliSite j x) s).2 ≠ (pauliStringMul (pauliSite j x) r).2 := by
              intro heq; apply hsr; ext k
              have hk := congrArg (fun f => f k) heq
              simp only [pauliStringMul_snd_apply] at hk
              by_cases hkj : k = j
              · subst hkj; rw [pauliSite_apply_same] at hk
                have := congrArg (fun y => pauliMulIdx x y) hk
                simp only [← pauliMulIdx_assoc, pauliMulIdx_self, pauliMulIdx_zero_left] at this
                exact congrArg Fin.val this
              · simp only [pauliSite_apply_ne hkj, pauliMulIdx_zero_left] at hk
                exact congrArg Fin.val hk
            simp [hsr, hne]
      rw [this, hleft]
      have hq_ne := Finsupp.mem_support_iff.mp hq
      have hph1 : (pauliStringMul (pauliSite 0 3) q).1 ≠ 0 := by
        intro h0; have := norm_pauliStringMul_fst (pauliSite 0 3) q; simp [h0] at this
      have hph2 : (pauliStringMul (pauliStringMul (pauliSite 0 3) q).2 (pauliSite (n + 1) a)).1 ≠ 0 := by
        intro h0; have := norm_pauliStringMul_fst (pauliStringMul (pauliSite 0 3) q).2 (pauliSite (n + 1) a); simp [h0] at this
      exact mul_ne_zero (mul_ne_zero hq_ne hph1) hph2
    have hps_ne12 : pauliSite (n + 1 : ℤ) 1 ≠ pauliSite (n + 1 : ℤ) 2 := fun h' =>
      (by decide : (1 : Fin 4) ≠ 2) (by simpa [pauliSite_apply_same] using congrArg (fun f => f (n + 1)) h')
    -- Pick X or Y for eOp h (n+1) depending on whether sin(2h) ≠ 0 or cos(2h) ≠ 0
    have hex_a : ∃ a : Fin 4, (a = 1 ∨ a = 2) ∧ (eOp h (n + 1)) (pauliSite (n + 1) a) ≠ 0 := by
      by_cases hs : Real.sin (2 * h) ≠ 0
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [eOp, pauliOp, pauliOp, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne hps_ne12]
        simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
        exact Complex.ofReal_ne_zero.mpr hs
      · push Not at hs
        have hc : Real.cos (2 * h) ≠ 0 := by
          intro hc0; have := Real.sin_sq_add_cos_sq (2 * h); rw [hs, hc0] at this; norm_num at this
        refine ⟨2, Or.inr rfl, ?_⟩
        rw [eOp, pauliOp, pauliOp, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
            Finsupp.single_eq_of_ne hps_ne12.symm, Finsupp.single_eq_same]
        simp only [smul_eq_mul, mul_one, mul_zero, zero_add]
        exact Complex.ofReal_ne_zero.mpr hc
    obtain ⟨a, ha_cases, hea_ne⟩ := hex_a
    let p_in := (pauliStringMul (pauliStringMul (pauliSite 0 3) q).2 (pauliSite (n + 1) a)).2
    have hp_in_mem : p_in ∈ (localMul (localMul (pauliOp 0 3) (conjM b h A)) (eOp h (n + 1))).support := by
      rw [Finsupp.mem_support_iff]
      have hdecomp : localMul (localMul (pauliOp 0 3) (conjM b h A)) (eOp h (n + 1)) p_in =
          (eOp h (n + 1)) (pauliSite (n + 1) a) *
            localMul (localMul (pauliOp 0 3) (conjM b h A)) (pauliOp (n + 1) a) p_in := by
        simp only [eOp, localMul_add_right, localMul_smul_right, Finsupp.add_apply,
          Finsupp.smul_apply, smul_eq_mul]
        have hdisj_val : ∀ (a' : Fin 4), a' ≠ a → (a' = 1 ∨ a' = 2) →
            localMul (localMul (pauliOp 0 3) (conjM b h A)) (pauliOp (n + 1) a') p_in = 0 := by
          intro a' haa' _
          by_contra hne0
          obtain ⟨r, hr, s, hs, heq⟩ := localMul_mem_support (Finsupp.mem_support_iff.mpr hne0)
          have hs_eq : s = pauliSite (n + 1) a' := by
            simpa [pauliOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hs
          subst hs_eq
          have hr_n1 : r (n + 1) = 0 := by
            have h0n : SupportInInterval (localMul (pauliOp 0 3) (conjM b h A)) 0 n :=
              localMul_supportInInterval
                (fun x hx k hk => by have := pauliOp_supportInInterval 0 3 x hx k hk; omega)
                (fun x hx k hk => by have := hM_supp x hx k hk; omega)
            by_contra h0; have := h0n r hr (n + 1) h0; omega
          have hq_n1 : q (n + 1) = 0 := by
            by_contra h0; have := hM_supp q hq (n + 1) h0; omega
          have hk := congrArg (fun f => f (n + 1)) heq
          simp only [p_in, pauliStringMul_snd_apply, hr_n1, hq_n1, pauliSite_apply_same,
            pauliSite_apply_ne (by omega : (n + 1 : ℤ) ≠ 0), pauliMulIdx_zero_left] at hk
          exact haa' hk.symm
        rcases ha_cases with rfl | rfl
        · rw [hdisj_val 2 (by decide) (Or.inr rfl), mul_zero, add_zero]
          simp [pauliOp, Finsupp.single_eq_of_ne hps_ne12]
        · rw [hdisj_val 1 (by decide) (Or.inl rfl), mul_zero, zero_add]
          simp [pauliOp, Finsupp.single_eq_of_ne hps_ne12.symm]
      rw [hdecomp]
      exact mul_ne_zero hea_ne (hcoeff_ne a ha_cases)
    let p_out := (conjDPauliPair p_in).2
    have hp_out_mem : p_out ∈ (conjD (localMul (localMul (pauliOp 0 3) (conjM b h A)) (eOp h (n + 1)))).support := by
      rw [conjD_mem_support_iff, (conjDPauliPair_invol' p_in).2]
      exact hp_in_mem
    rw [hstar] at hp_out_mem
    have hp_out_0 : p_out 0 = 0 := hRHS_0 p_out hp_out_mem
    -- Compute p_out 0 from p_in: p_in j = 0 for j < 0, p_in 0 = 3, isInPlane (p_in 1) = false
    have hlt0 : ∀ j, j < 0 → p_in j = 0 := by
      intro j hj
      have hqj : q j = 0 := by by_contra h0; have := hM_supp q hq j h0; omega
      simp [p_in, pauliStringMul_snd_apply, hqj,
        pauliSite_apply_ne (by omega : j ≠ 0), pauliSite_apply_ne (by omega : j ≠ n + 1),
        pauliMulIdx_zero_left]
    have h0_eq : p_in 0 = 3 := by
      have hq0 : q 0 = 0 := by by_contra h0; have := hM_supp q hq 0 h0; omega
      simp [p_in, pauliStringMul_snd_apply, hq0, pauliSite_apply_same,
        pauliSite_apply_ne (by omega : (0 : ℤ) ≠ n + 1), pauliMulIdx_zero_right]
    have h1_in : isInPlane (p_in 1) = false := by
      have h1 : p_in 1 = q 1 := by
        simp [p_in, pauliStringMul_snd_apply,
          pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0),
          pauliSite_apply_ne (by omega : (1 : ℤ) ≠ n + 1),
          pauliMulIdx_zero_left, pauliMulIdx_zero_right]
      rw [h1, hnot_f]
    -- Apply bond 0 explicitly using conjDPauliPair_snd_apply
    have h0_out : p_out 0 = 3 := by
      have hval := conjDPauliPair_snd_apply p_in 0
      rw [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num,
          h0_eq, h1_in, hlt0 (-1) (by omega)] at hval
      simpa [p_out, isInPlane, pauliMulIdx] using hval
    exact (by decide : (3 : Fin 4) ≠ 0) (h0_out.symm.trans hp_out_0)
  refine ⟨hM_inPlane, ?_⟩
  -- M^* A M anticommutes with Z_1
  have hanticomm_M : localMul (conjM b h A) (pauliOp 1 3) =
      -localMul (pauliOp 1 3) (conjM b h A) := by
    have hsingle : ∀ (q : PauliStringInf), isInPlane (q 1) = true →
        pauliStringMul q (pauliSite 1 3) =
          (-(pauliStringMul (pauliSite 1 3) q).1, (pauliStringMul (pauliSite 1 3) q).2) := by
      intro q hq1
      have h1 : q 1 = 1 ∨ q 1 = 2 := by
        generalize q 1 = y at hq1 ⊢
        fin_cases y <;> simp [isInPlane] at hq1 ⊢
      have h1_mem : (1 : ℤ) ∈ q.support ∪ (pauliSite 1 3).support :=
        Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by simp [pauliSite_apply_same]))
      apply Prod.ext
      · rw [pauliStringMul_fst_eq q (pauliSite 1 3) Finset.subset_union_left Finset.subset_union_right,
            pauliStringMul_fst_eq (pauliSite 1 3) q Finset.subset_union_right Finset.subset_union_left,
            Finset.prod_eq_single 1, Finset.prod_eq_single 1]
        · rcases h1 with h1 | h1 <;> simp [pauliSite_apply_same, h1, pauliMulPhase]
        · intro k _ hk; simp [pauliSite_apply_ne hk, pauliMulPhase]
        · intro hnot; exact absurd h1_mem hnot
        · intro k _ hk; simp [pauliSite_apply_ne hk, pauliMulPhase]
        · intro hnot; exact absurd h1_mem hnot
      · exact pauliStringMul_snd_comm q (pauliSite 1 3)
    ext r
    simp only [Finsupp.neg_apply]
    have hsum : ∀ (X : LocalOpInf), (∀ q ∈ X.support, isInPlane (q 1) = true) →
        localMul X (pauliOp 1 3) = -localMul (pauliOp 1 3) X := by
      intro X hX
      induction X using Finsupp.induction with
      | zero => simp [localMul_zero_left, localMul_zero_right]
      | single_add q c g hqg hc ih =>
        have hq : isInPlane (q 1) = true := hX q (by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.notMem_support_iff.mp hqg, add_zero]; exact hc)
        have hg : ∀ s ∈ g.support, isInPlane (s 1) = true := fun s hs =>
          hX s (by
            have hsq : s ≠ q := fun h' => hqg (h' ▸ hs)
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hsq, zero_add]
            exact Finsupp.mem_support_iff.mp hs)
        rw [localMul_add_left, localMul_add_right, ih hg, neg_add_rev, add_comm]
        congr 1
        simp only [pauliOp, localMul_single_single, hsingle q hq, mul_neg, mul_one, one_mul,
          Finsupp.single_neg]
    exact congrArg (fun f => f r) (hsum (conjM b h A) hM_inPlane)
  -- Apply conjMInv b h to get A u_1 = - u_1 A, then multiply by A^* on the right
  have hanticomm_A : localMul A (uOp b 1) = -localMul (uOp b 1) A := by
    have h' := congrArg (conjMInv b h) hanticomm_M
    have hneg : conjMInv b h (-localMul (pauliOp 1 3) (conjM b h A)) =
        -conjMInv b h (localMul (pauliOp 1 3) (conjM b h A)) := by
      have := conjMInv_smul b h (-1) (localMul (pauliOp 1 3) (conjM b h A))
      simpa using this
    rw [hneg, conjMInv_localMul, conjMInv_localMul, conjMInv_conjM] at h'
    have hZ : conjMInv b h (pauliOp 1 3) = uOp b 1 := by
      rw [← conjM_uOp b h 1, conjMInv_conjM]
    rwa [hZ] at h'
  rw [hanticomm_A, localMul_neg_left, localMul_assoc, hA_unit.2, localMul_one_right]


end AlphaOp
end StrongETHCircuits.NoLocalCons
