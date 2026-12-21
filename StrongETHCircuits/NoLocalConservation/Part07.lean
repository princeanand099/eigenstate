import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part06
import StrongETHCircuits.NoLocalConservation.Part07a
import StrongETHCircuits.NoLocalConservation.Part07b

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section AlphaOp
/-- Lemma `lem:star`: Under `cos(2b) * sin(2b) * sin(2h) ≠ 0`, the boundary equation `(★_{n,w})`
has no solution for any `n ≥ 1`, any equatorial Hermitian unitary `w`, any unit scalar `μ`,
and any unitary `A` supported on `{1..n}`. -/
lemma lem_star (b h : ℝ) (hc : Real.cos (2 * b) ≠ 0) (hs : Real.sin (2 * b) ≠ 0)
    (hsh : Real.sin (2 * h) ≠ 0) :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (wx wy : ℝ), wx ^ 2 + wy ^ 2 = 1 →
    ∀ (μ : ℂ), ‖μ‖ = 1 →
    ∀ (A : LocalOpInf), IsUnitaryOp A → SupportInInterval A 1 n →
      conjD (localMul (localMul (pauliOp 0 3) (conjM b h A)) (eOp h (n + 1))) ≠
        μ • localMul (localMul (wOp wx wy 1) (shiftOpInf 1 A)) (pauliOp (n + 2) 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn wx wy hw μ hμ A hA_unit hA_supp hstar
    have ⟨hM_inPlane, hAuA⟩ := star_anticomm_u1 b h n hn wx wy μ A hA_unit hA_supp hstar
    by_cases hn1 : n = 1
    · -- Base case n = 1
      subst hn1
      exact lem_star_base b h hs hsh wx wy hw μ hμ A hA_unit hA_supp hstar hM_inPlane hAuA
    · -- Inductive step n ≥ 2
      have hn2 : 2 ≤ n := by omega
      let V : LocalOpInf := localMul (localMul (uOp b 0) A) (conjMInv b h (eOp h (n + 1)))
      let W : LocalOpInf := localMul (localMul (wOp wx wy 1) (shiftOpInf 1 A)) (pauliOp (n + 2) 3)
      have hV_unit : IsUnitaryOp V :=
        ((uOp_unitary b 0).localMul_unitary hA_unit).localMul_unitary
          ((eOp_unitary h (n + 1)).conjMInv_unitary b h)
      have hW_unit : IsUnitaryOp W :=
        ((wOp_unitary hw 1).localMul_unitary (hA_unit.shift_unitary 1)).localMul_unitary
          (pauliOp_unitary (n + 2) 3)
      have halphaV : alphaOp b h V = μ • W := by
        simp only [V, W, alphaOp, conjM_localMul, conjM_uOp, conjM_conjMInv]
        exact hstar
      -- Define B := A Z_1 A^*
      let B : LocalOpInf := localMul (localMul A (pauliOp 1 3)) (localStar A)
      have hB_unit : IsUnitaryOp B :=
        (hA_unit.localMul_unitary (pauliOp_unitary 1 3)).localMul_unitary
          ⟨by rw [localStar_localStar, hA_unit.2], by rw [localStar_localStar, hA_unit.1]⟩
      have hB_herm : localStar B = B := by
        simp only [B, localStar_localMul, localStar_localStar, localStar_pauliOp, localMul_assoc]
      have hB_supp : SupportInInterval B 1 n :=
        localMul_supportInInterval (localMul_supportInInterval hA_supp
          (fun p hp k hk => by have := pauliOp_supportInInterval 1 3 p hp k hk; omega))
          (localStar_supportInInterval hA_supp)
      have hB_tr : B 0 = 0 := by
        have h1 : B 0 = localMul (localStar A) (localMul A (pauliOp 1 3)) 0 := by
          have hc := hsInner_eq_trace_comm (localStar A) (localMul A (pauliOp 1 3))
          simpa [hsInner, localStar_localStar, B, localMul_assoc] using hc.symm
        rw [h1, ← localMul_assoc, hA_unit.1, localMul_one_left]
        simp [pauliOp, pauliSite_ne_zero (by decide : (3 : Fin 4) ≠ 0)]
      have hB_ne : B ≠ 0 := hB_unit.ne_zero
      -- V Z_1 V^* = B
      have hVZV : localMul (localMul V (pauliOp 1 3)) (localStar V) = B := by
        have hcomm_u0 : localMul (uOp b 0) (pauliOp 1 3) = localMul (pauliOp 1 3) (uOp b 0) :=
          localMul_comm_of_disjoint_interval (uOp_supportInInterval b 0)
            (pauliOp_supportInInterval 1 3) (Or.inl (by omega))
        have hcomm_en : localMul (conjMInv b h (eOp h (n + 1))) (pauliOp 1 3) =
            localMul (pauliOp 1 3) (conjMInv b h (eOp h (n + 1))) :=
          localMul_comm_of_disjoint_interval
            (conjMInv_supportInInterval b h (eOp_supportInInterval h (n + 1)))
            (pauliOp_supportInInterval 1 3) (Or.inr (by omega))
        have he_unit : IsUnitaryOp (conjMInv b h (eOp h (n + 1))) :=
          (eOp_unitary h (n + 1)).conjMInv_unitary b h
        calc localMul (localMul V (pauliOp 1 3)) (localStar V)
            = localMul (localMul (uOp b 0) A)
                (localMul (localMul (conjMInv b h (eOp h (n + 1))) (pauliOp 1 3))
                  (localMul (localStar (conjMInv b h (eOp h (n + 1))))
                    (localMul (localStar A) (uOp b 0)))) := by
                simp only [V, localStar_localMul, uOp_localStar, localMul_assoc]
          _ = localMul (localMul (uOp b 0) A)
                (localMul (pauliOp 1 3) (localMul (localStar A) (uOp b 0))) := by
                rw [hcomm_en, localMul_assoc (pauliOp 1 3),
                    ← localMul_assoc (conjMInv b h (eOp h (n + 1))), he_unit.2, localMul_one_left]
          _ = localMul (uOp b 0) (localMul B (uOp b 0)) := by
                simp only [B, localMul_assoc]
          _ = localMul B (localMul (uOp b 0) (uOp b 0)) := by
                rw [← localMul_assoc,
                    localMul_comm_of_disjoint_interval (uOp_supportInInterval b 0) hB_supp (Or.inl (by omega)),
                    localMul_assoc]
          _ = B := by rw [uOp_sq b 0, localMul_one_right]
      -- Obtain wx', wy' for w_1 e_1 w_1^*
      obtain ⟨wx', wy', hw', hwew⟩ := wOp_conj_eOp hw h 1
      -- Derive (eq:Beq): alphaOp b h B = -c Z_1 - s Z_0 w'_1 S(B)
      have hBeq : alphaOp b h B =
          (-(Real.cos (2 * b) : ℂ)) • pauliOp 1 3 -
          (Real.sin (2 * b) : ℂ) •
            localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B) := by
        have hLHS_B : alphaOp b h B = localMul (localMul W (alphaOp b h (pauliOp 1 3))) (localStar W) := by
          rw [← hVZV, alphaOp_localMul, alphaOp_localMul, alphaOp_localStar, halphaV]
          rw [localStar_smul, localMul_smul_left, localMul_smul_left, localMul_smul_right, smul_smul]
          have hμ_sq : μ * conj μ = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
          rw [hμ_sq, one_smul]
        rw [hLHS_B, alphaOp_pauliOp_Z b h 1, show (1 : ℤ) - 1 = 0 by norm_num,
            show (1 : ℤ) + 1 = 2 by norm_num]
        simp only [localMul_sub_right, localMul_sub_left, localMul_smul_right, localMul_smul_left]
        have hterm1 : localMul (localMul W (pauliOp 1 3)) (localStar W) = -pauliOp 1 3 := by
          have hSA_supp : SupportInInterval (shiftOpInf 1 A) 2 (n + 1) := by
            have := shiftOpInf_supportInInterval 1 hA_supp; simpa using this
          have hSA_unit : IsUnitaryOp (shiftOpInf 1 A) := hA_unit.shift_unitary 1
          calc localMul (localMul W (pauliOp 1 3)) (localStar W)
              = localMul (wOp wx wy 1) (localMul (shiftOpInf 1 A)
                  (localMul (localMul (pauliOp (n + 2) 3) (pauliOp 1 3))
                    (localMul (pauliOp (n + 2) 3)
                      (localMul (localStar (shiftOpInf 1 A)) (wOp wx wy 1))))) := by
                  simp only [W, localStar_localMul, localStar_pauliOp, wOp_localStar, localMul_assoc]
            _ = localMul (wOp wx wy 1) (localMul (shiftOpInf 1 A)
                  (localMul (pauliOp 1 3) (localMul (localStar (shiftOpInf 1 A)) (wOp wx wy 1)))) := by
                  rw [localMul_comm_of_disjoint_interval (pauliOp_supportInInterval (n + 2) 3)
                        (pauliOp_supportInInterval 1 3) (Or.inr (by omega)),
                      localMul_assoc (pauliOp 1 3),
                      ← localMul_assoc (pauliOp (n + 2) 3), pauliOp_sq, localMul_one_left]
            _ = localMul (wOp wx wy 1) (localMul (pauliOp 1 3) (wOp wx wy 1)) := by
                  rw [← localMul_assoc (shiftOpInf 1 A) (pauliOp 1 3),
                      localMul_comm_of_disjoint_interval hSA_supp
                        (pauliOp_supportInInterval 1 3) (Or.inr (by omega)),
                      localMul_assoc (pauliOp 1 3),
                      ← localMul_assoc (shiftOpInf 1 A) (localStar (shiftOpInf 1 A)),
                      hSA_unit.2, localMul_one_left]
            _ = -pauliOp 1 3 := by rw [← localMul_assoc]; exact wOp_conj_Z hw 1
        have hterm2 : localMul (localMul W
              (localMul (localMul (pauliOp 0 3) (eOp h 1)) (pauliOp 2 3))) (localStar W) =
            localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B) := by
          have hSA_supp : SupportInInterval (shiftOpInf 1 A) 2 (n + 1) := by
            have := shiftOpInf_supportInInterval 1 hA_supp; simpa using this
          have hZ0_comm : ∀ (X : LocalOpInf) (lo hi : ℤ), 1 ≤ lo → SupportInInterval X lo hi →
              localMul X (pauliOp 0 3) = localMul (pauliOp 0 3) X := fun X lo hi hlo hX =>
            localMul_comm_of_disjoint_interval hX (pauliOp_supportInInterval 0 3) (Or.inr (by omega))
          have hZn_comm : ∀ (X : LocalOpInf) (lo hi : ℤ), hi ≤ n + 1 → SupportInInterval X lo hi →
              localMul (pauliOp (n + 2) 3) X = localMul X (pauliOp (n + 2) 3) := fun X lo hi hhi hX =>
            localMul_comm_of_disjoint_interval (pauliOp_supportInInterval (n + 2) 3) hX (Or.inr (by omega))
          have hSB_eq : localMul (localMul (shiftOpInf 1 A) (pauliOp 2 3))
              (localStar (shiftOpInf 1 A)) = shiftOpInf 1 B := by
            simp only [B, shiftOpInf_localMul, shiftOpInf_localStar, shiftOpInf_pauliOp]
            norm_num
          have hcomm_e_SA : localMul (shiftOpInf 1 A) (eOp h 1) =
              localMul (eOp h 1) (shiftOpInf 1 A) :=
            localMul_comm_of_disjoint_interval hSA_supp (eOp_supportInInterval h 1) (Or.inr (by omega))
          have hcomm_w_SB : localMul (shiftOpInf 1 B) (wOp wx wy 1) =
              localMul (wOp wx wy 1) (shiftOpInf 1 B) :=
            localMul_comm_of_disjoint_interval
              (fun p hp k hk => by have := shiftOpInf_supportInInterval 1 hB_supp p hp k hk; omega)
              (wOp_supportInInterval wx wy 1) (Or.inr (by omega))
          have hcomm_SA_Z0 : localMul (shiftOpInf 1 A) (pauliOp 0 3) =
              localMul (pauliOp 0 3) (shiftOpInf 1 A) :=
            hZ0_comm _ 2 (n + 1) (by omega) hSA_supp
          have hcomm_w_Z0 : localMul (wOp wx wy 1) (pauliOp 0 3) =
              localMul (pauliOp 0 3) (wOp wx wy 1) :=
            hZ0_comm _ 1 1 le_rfl (wOp_supportInInterval wx wy 1)
          have hcomm_Zn_e : localMul (pauliOp (n + 2) 3) (eOp h 1) =
              localMul (eOp h 1) (pauliOp (n + 2) 3) :=
            hZn_comm _ 1 1 (by omega) (eOp_supportInInterval h 1)
          have hcomm_Zn_Z0 : localMul (pauliOp (n + 2) 3) (pauliOp 0 3) =
              localMul (pauliOp 0 3) (pauliOp (n + 2) 3) :=
            hZn_comm _ 0 0 (by omega) (pauliOp_supportInInterval 0 3)
          have hcomm_Zn_Z2 : localMul (pauliOp (n + 2) 3) (pauliOp 2 3) =
              localMul (pauliOp 2 3) (pauliOp (n + 2) 3) :=
            hZn_comm _ 2 2 (by omega) (pauliOp_supportInInterval 2 3)
          calc localMul (localMul W (localMul (localMul (pauliOp 0 3) (eOp h 1)) (pauliOp 2 3))) (localStar W)
              = localMul (wOp wx wy 1) (localMul (shiftOpInf 1 A)
                  (localMul (pauliOp (n + 2) 3)
                    (localMul (pauliOp 0 3) (localMul (eOp h 1) (localMul (pauliOp 2 3)
                      (localMul (pauliOp (n + 2) 3)
                        (localMul (localStar (shiftOpInf 1 A)) (wOp wx wy 1)))))))) := by
                  simp only [W, localStar_localMul, localStar_pauliOp, wOp_localStar, localMul_assoc]
            _ = localMul (wOp wx wy 1) (localMul (shiftOpInf 1 A)
                  (localMul (pauliOp 0 3) (localMul (eOp h 1) (localMul (pauliOp 2 3)
                    (localMul (localStar (shiftOpInf 1 A)) (wOp wx wy 1)))))) := by
                  rw [← localMul_assoc (pauliOp (n + 2) 3) (pauliOp 0 3), hcomm_Zn_Z0,
                      localMul_assoc (pauliOp 0 3),
                      ← localMul_assoc (pauliOp (n + 2) 3) (eOp h 1), hcomm_Zn_e,
                      localMul_assoc (eOp h 1),
                      ← localMul_assoc (pauliOp (n + 2) 3) (pauliOp 2 3), hcomm_Zn_Z2,
                      localMul_assoc (pauliOp 2 3),
                      ← localMul_assoc (pauliOp (n + 2) 3) (pauliOp (n + 2) 3), pauliOp_sq,
                      localMul_one_left]
            _ = localMul (pauliOp 0 3) (localMul (wOp wx wy 1) (localMul (eOp h 1)
                  (localMul (localMul (localMul (shiftOpInf 1 A) (pauliOp 2 3))
                    (localStar (shiftOpInf 1 A))) (wOp wx wy 1)))) := by
                  rw [← localMul_assoc (shiftOpInf 1 A) (pauliOp 0 3), hcomm_SA_Z0,
                      localMul_assoc (pauliOp 0 3),
                      ← localMul_assoc (wOp wx wy 1) (pauliOp 0 3), hcomm_w_Z0,
                      localMul_assoc (pauliOp 0 3),
                      ← localMul_assoc (shiftOpInf 1 A) (eOp h 1), hcomm_e_SA,
                      localMul_assoc (eOp h 1)]
                  simp only [localMul_assoc]
            _ = localMul (pauliOp 0 3) (localMul (wOp wx wy 1) (localMul (eOp h 1)
                  (localMul (shiftOpInf 1 B) (wOp wx wy 1)))) := by rw [hSB_eq]
            _ = localMul (pauliOp 0 3) (localMul (localMul (localMul (wOp wx wy 1) (eOp h 1))
                  (wOp wx wy 1)) (shiftOpInf 1 B)) := by
                  rw [hcomm_w_SB]; simp only [localMul_assoc]
            _ = localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B) := by
                  rw [hwew, localMul_assoc]
        rw [hterm1, hterm2, smul_neg, neg_smul]
      -- Find the rightmost site r ∈ {1..n} of B
      let allSites : Finset ℤ := B.support.biUnion Finsupp.support
      have hS_ne : allSites.Nonempty := by
        obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hB_ne
        have hp_ne : p ≠ 0 := fun h' => (Finsupp.mem_support_iff.mp hp) (h' ▸ hB_tr)
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hp_ne
        exact ⟨j, Finset.mem_biUnion.mpr ⟨p, hp, hj⟩⟩
      let r : ℤ := allSites.max' hS_ne
      have hr_bound : ∀ p ∈ B.support, ∀ j, r < j → p j = 0 := by
        intro p hp j hj
        by_contra hpj
        have hmem : j ∈ allSites := Finset.mem_biUnion.mpr ⟨p, hp, Finsupp.mem_support_iff.mpr hpj⟩
        exact absurd (Finset.le_max' allSites j hmem) (not_le_of_gt hj)
      obtain ⟨p₀, hp₀, hr_in_p₀⟩ := Finset.mem_biUnion.mp (Finset.max'_mem allSites hS_ne)
      have hp₀_r : p₀ r ≠ 0 := Finsupp.mem_support_iff.mp hr_in_p₀
      have hr_range : 1 ≤ r ∧ r ≤ n := hB_supp p₀ hp₀ r hp₀_r
      -- Every string in B.support has p r = 0 or p r = 3 (same edge argument as lem_glider!)
      have halphaB_edge : ∀ t ∈ (alphaOp b h B).support, t (r + 1) = 0 ∨ t (r + 1) = 3 := by
        intro t ht
        rw [alphaOp, conjD_mem_support_iff] at ht
        have hM_bound : ∀ j, r < j → (conjDPauliPair t).2 j = 0 :=
          fun j hj => conjM_eq_zero_at b h (fun p hp => hr_bound p hp j hj) _ ht
        have hpair := conjDPauliPair_edge_right (conjDPauliPair t).2 r hM_bound
        rw [(conjDPauliPair_invol' t).2] at hpair
        rw [hpair]; split_ifs <;> simp
      have hB_r : ∀ p ∈ B.support, p r = 0 ∨ p r = 3 := by
        intro p hp
        -- The term Z_0 w'_1 S(p) carries p r at site r + 1 (since r + 1 ≥ 2)
        have hterm_supp : ∀ (a : Fin 4), a = 1 ∨ a = 2 →
            let t := (pauliStringMul (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).2 (shiftPauli 1 p)).2
            t (r + 1) = p r := by
          intro a _
          simp [pauliStringMul_snd_apply, shiftPauli_apply,
            pauliSite_apply_ne (by omega : r + 1 ≠ 0),
            pauliSite_apply_ne (by omega : r + 1 ≠ 1), pauliMulIdx_zero_left]
        obtain ⟨a, ha_cases, hwa_ne⟩ : ∃ a : Fin 4, (a = 1 ∨ a = 2) ∧ wOp wx' wy' 1 (pauliSite 1 a) ≠ 0 := by
          have hne12 : pauliSite 1 1 ≠ pauliSite 1 2 := fun h' =>
            (by decide : (1 : Fin 4) ≠ 2) (by simpa [pauliSite_apply_same] using congrArg (fun f => f 1) h')
          by_cases hx : wx' ≠ 0
          · exact ⟨1, Or.inl rfl, by
              simp [wOp, pauliOp, hne12, Finsupp.add_apply, hx]⟩
          · push Not at hx
            have hy : wy' ≠ 0 := by intro hy0; rw [hx, hy0] at hw'; norm_num at hw'
            exact ⟨2, Or.inr rfl, by
              simp [wOp, pauliOp, hne12.symm, Finsupp.add_apply, hy]⟩
        let t := (pauliStringMul (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).2 (shiftPauli 1 p)).2
        have ht_r1 : t (r + 1) = p r := hterm_supp a ha_cases
        have ht_mem : t ∈ (alphaOp b h B).support := by
          rw [hBeq, Finsupp.mem_support_iff, Finsupp.sub_apply]
          have hZ1_0 : ((-(Real.cos (2 * b) : ℂ)) • pauliOp 1 3) t = 0 := by
            simp only [Finsupp.smul_apply, smul_eq_mul, pauliOp, Finsupp.single_apply]
            have hne : t ≠ pauliSite 1 3 := fun h' => by
              have ht0_eq : t 0 = 0 := by rw [h']; exact pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1) 3
              have ht0_3 : t 0 = 3 := by
                have hp0 : p (-1) = 0 := by by_contra h0; have := hB_supp p hp (-1) h0; omega
                simp [t, pauliStringMul_snd_apply, shiftPauli_apply, pauliSite_apply_same,
                  pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1), pauliMulIdx_zero_right, hp0]
              exact (by decide : (3 : Fin 4) ≠ 0) (ht0_3.symm.trans ht0_eq)
            simp [hne.symm]
          rw [hZ1_0, zero_sub, neg_ne_zero]
          have hshift_ne : shiftOpInf 1 B (shiftPauli 1 p) ≠ 0 := by
            rw [shiftOpInf_apply, shiftPauli_add]; simp [shiftPauli_zero]
            exact Finsupp.mem_support_iff.mp hp
          have hval : localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B) t =
              wOp wx' wy' 1 (pauliSite 1 a) * shiftOpInf 1 B (shiftPauli 1 p) *
                (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).1 *
                (pauliStringMul (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).2 (shiftPauli 1 p)).1 := by
            have hZ0w : localMul (pauliOp 0 3) (wOp wx' wy' 1) =
                (wx' : ℂ) • Finsupp.single (pauliStringMul (pauliSite 0 3) (pauliSite 1 1)).2
                  (pauliStringMul (pauliSite 0 3) (pauliSite 1 1)).1 +
                (wy' : ℂ) • Finsupp.single (pauliStringMul (pauliSite 0 3) (pauliSite 1 2)).2
                  (pauliStringMul (pauliSite 0 3) (pauliSite 1 2)).1 := by
              simp [wOp, pauliOp, localMul_add_right, localMul_single_single]
            -- Direct single-term extraction: site 1 identifies a, sites ≥ 2 identify shiftPauli 1 p
            have hcheck : ∀ (a' : Fin 4) (q' : PauliStringInf), q' ∈ (shiftOpInf 1 B).support →
                (pauliStringMul (pauliStringMul (pauliSite 0 3) (pauliSite 1 a')).2 q').2 = t →
                (a' = 1 ∨ a' = 2) → a' = a ∧ q' = shiftPauli 1 p := by
              intro a' q' hq' heq _
              have hq'1 : q' 1 = 0 := by
                by_contra h0; have := shiftOpInf_supportInInterval 1 hB_supp q' hq' 1 h0; omega
              have hp1 : shiftPauli 1 p 1 = 0 := by
                rw [shiftPauli_apply]; simp
                by_contra h0; have := hB_supp p hp 0 h0; omega
              have ha'eq : a' = a := by
                have hk := congrArg (fun f => f 1) heq
                simpa [t, pauliStringMul_snd_apply, hq'1, hp1, pauliSite_apply_same,
                  pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0),
                  pauliMulIdx_zero_left, pauliMulIdx_zero_right] using hk
              subst ha'eq
              refine ⟨rfl, ?_⟩
              ext k
              have hk := congrArg (fun f => f k) heq
              simp only [t, pauliStringMul_snd_apply] at hk
              by_cases hk0 : k = 0
              · subst hk0
                have hq'0 : q' 0 = 0 := by
                  by_contra h0; have := shiftOpInf_supportInInterval 1 hB_supp q' hq' 0 h0; omega
                have hp0 : shiftPauli 1 p 0 = 0 := by
                  rw [shiftPauli_apply]; simp
                  by_contra h0; have := hB_supp p hp (-1) h0; omega
                rw [hq'0, hp0]
              · by_cases hk1 : k = 1
                · subst hk1; rw [hq'1, hp1]
                · simpa [pauliSite_apply_ne hk0, pauliSite_apply_ne hk1,
                    pauliMulIdx_zero_left] using congrArg Fin.val hk
            rw [hZ0w, localMul_add_left, localMul_smul_left, localMul_smul_left]
            have hsingle_eval : ∀ (a' : Fin 4), (a' = 1 ∨ a' = 2) →
                localMul (Finsupp.single (pauliStringMul (pauliSite 0 3) (pauliSite 1 a')).2
                    (pauliStringMul (pauliSite 0 3) (pauliSite 1 a')).1) (shiftOpInf 1 B) t =
                if a' = a then
                  shiftOpInf 1 B (shiftPauli 1 p) *
                    (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).1 *
                    (pauliStringMul (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).2 (shiftPauli 1 p)).1
                else 0 := by
              intro a' ha'
              split_ifs with haeq
              · rw [haeq]
                have : ∀ (X : LocalOpInf), (∀ q' ∈ X.support, q' 0 = 0 ∧ q' 1 = 0) →
                    localMul (Finsupp.single (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).2
                        (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).1) X t =
                    X (shiftPauli 1 p) *
                      (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).1 *
                      (pauliStringMul (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).2 (shiftPauli 1 p)).1 := by
                  intro X hX
                  induction X using Finsupp.induction with
                  | zero => simp [localMul_zero_right]
                  | single_add q' c g hqg hc ih =>
                    have hq'01 : q' 0 = 0 ∧ q' 1 = 0 := hX q' (by
                      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                          Finsupp.notMem_support_iff.mp hqg, add_zero]; exact hc)
                    have hg : ∀ s ∈ g.support, s 0 = 0 ∧ s 1 = 0 := fun s hs => hX s (by
                      have hsq : s ≠ q' := fun h' => hqg (h' ▸ hs)
                      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hsq, zero_add]
                      exact Finsupp.mem_support_iff.mp hs)
                    rw [localMul_add_right, Finsupp.add_apply, ih hg, Finsupp.add_apply, add_mul, add_mul]
                    congr 1
                    rw [localMul_single_single, Finsupp.single_apply, Finsupp.single_apply]
                    by_cases hqp : q' = shiftPauli 1 p
                    · subst hqp; simp only [t, ite_true]; ring
                    · have hne_t : (pauliStringMul (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).2 q').2 ≠ t := by
                        intro heq; apply hqp; ext k
                        have hk := congrArg (fun f => f k) heq
                        simp only [t, pauliStringMul_snd_apply] at hk
                        by_cases hk0 : k = 0
                        · subst hk0; rw [hq'01.1, shiftPauli_apply]; simp
                          have : p (-1) = 0 := by by_contra h0; have := hB_supp p hp (-1) h0; omega
                          simp [this]
                        · by_cases hk1 : k = 1
                          · subst hk1; rw [hq'01.2, shiftPauli_apply]; simp
                            have : p 0 = 0 := by by_contra h0; have := hB_supp p hp 0 h0; omega
                            simp [this]
                          · have := congrArg Fin.val (by
                              simpa [pauliSite_apply_ne hk0, pauliSite_apply_ne hk1,
                                pauliMulIdx_zero_left] using hk)
                            exact this
                      simp [hqp, hne_t]
                exact this (shiftOpInf 1 B) (fun q' hq' =>
                  ⟨by by_contra h0; have := shiftOpInf_supportInInterval 1 hB_supp q' hq' 0 h0; omega,
                   by by_contra h0; have := shiftOpInf_supportInInterval 1 hB_supp q' hq' 1 h0; omega⟩)
              · by_contra hne0
                obtain ⟨u, hu, q', hq', heq⟩ := localMul_mem_support (Finsupp.mem_support_iff.mpr hne0)
                have hu_eq : u = (pauliStringMul (pauliSite 0 3) (pauliSite 1 a')).2 := by
                  have hph : (pauliStringMul (pauliSite 0 3) (pauliSite 1 a')).1 ≠ 0 := by
                    intro h0; have := norm_pauliStringMul_fst (pauliSite 0 3) (pauliSite 1 a'); simp [h0] at this
                  simpa [Finsupp.mem_support_iff, Finsupp.single_apply, hph] using hu
                subst hu_eq
                exact haeq (hcheck a' q' hq' heq.symm ha').1
            rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
                hsingle_eval 1 (Or.inl rfl), hsingle_eval 2 (Or.inr rfl)]
            have hne12 : pauliSite 1 1 ≠ pauliSite 1 2 := fun h' =>
              (by decide : (1 : Fin 4) ≠ 2) (by simpa [pauliSite_apply_same] using congrArg (fun f => f 1) h')
            rcases ha_cases with rfl | rfl <;>
              simp only [wOp, pauliOp, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
                smul_eq_mul, ite_true, ite_false, hne12, hne12.symm, mul_one, mul_zero, add_zero, zero_add,
                (by decide : (2 : Fin 4) ≠ 1), (by decide : (1 : Fin 4) ≠ 2)] <;>
              ring
          rw [Finsupp.smul_apply, smul_eq_mul, hval]
          have hph1 : (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).1 ≠ 0 := by
            intro h0; have := norm_pauliStringMul_fst (pauliSite 0 3) (pauliSite 1 a); simp [h0] at this
          have hph2 : (pauliStringMul (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).2 (shiftPauli 1 p)).1 ≠ 0 := by
            intro h0; have := norm_pauliStringMul_fst (pauliStringMul (pauliSite 0 3) (pauliSite 1 a)).2 (shiftPauli 1 p); simp [h0] at this
          have hsC : (Real.sin (2 * b) : ℂ) ≠ 0 := by exact_mod_cast hs
          exact mul_ne_zero hsC (mul_ne_zero (mul_ne_zero (mul_ne_zero hwa_ne hshift_ne) hph1) hph2)
        have := halphaB_edge t ht_mem
        rwa [ht_r1] at this
      -- Split on r = 1 vs 2 ≤ r ≤ n
      by_cases hr1 : r = 1
      · obtain ⟨μ', A', hμ', hA'_unit, hA'_supp, hstar'⟩ :=
          lem_star_case_r1 b h hc hs n hn2 wx wy μ A hA_unit hA_supp hstar hAuA
            B rfl hB_supp hB_tr wx' wy' hBeq r hr_bound hB_r hr1
        exact ih (n - 1) (by omega) (by omega) 0 1 (by norm_num) μ' hμ' A' hA'_unit hA'_supp hstar'
      · obtain ⟨C', hC'_unit, hC'_supp, hC'_star⟩ :=
          lem_star_case_r2 b h hc hs n B hB_herm hB_supp wx' wy' hw' hBeq
            r hr_bound p₀ hp₀ hp₀_r hr_range hB_r hr1
        exact ih (r - 1).toNat (by omega) (by omega) wx' wy' hw' (-1) (by simp) C'
          hC'_unit hC'_supp hC'_star

end AlphaOp
end StrongETHCircuits.NoLocalCons
