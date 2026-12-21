import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part06

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section AlphaOp

lemma lem_star_case_r1 (b h : ℝ) (hc : Real.cos (2 * b) ≠ 0) (hs : Real.sin (2 * b) ≠ 0)
    (n : ℕ) (hn2 : 2 ≤ n)
    (wx wy : ℝ) (μ : ℂ)
    (A : LocalOpInf) (hA_unit : IsUnitaryOp A) (hA_supp : SupportInInterval A 1 n)
    (hstar : conjD (localMul (localMul (pauliOp 0 3) (conjM b h A)) (eOp h (n + 1))) =
      μ • localMul (localMul (wOp wx wy 1) (shiftOpInf 1 A)) (pauliOp (n + 2) 3))
    (hAuA : localMul (localMul A (uOp b 1)) (localStar A) = -uOp b 1)
    (B : LocalOpInf) (hB_def : B = localMul (localMul A (pauliOp 1 3)) (localStar A))
    (hB_supp : SupportInInterval B 1 n) (hB_tr : B 0 = 0)
    (wx' wy' : ℝ)
    (hBeq : alphaOp b h B =
      (-Real.cos (2 * b) : ℂ) • pauliOp 1 3 -
      (Real.sin (2 * b) : ℂ) • localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B))
    (r : ℤ) (hr_bound : ∀ p ∈ B.support, ∀ j, r < j → p j = 0)
    (hB_r : ∀ p ∈ B.support, p r = 0 ∨ p r = 3) (hr1 : r = 1) :
    ∃ (μ' : ℂ) (A' : LocalOpInf),
      ‖μ'‖ = 1 ∧ IsUnitaryOp A' ∧ SupportInInterval A' 1 ((n - 1 : ℕ) : ℤ) ∧
      conjD (localMul (localMul (pauliOp 0 3) (conjM b h A')) (eOp h ((n - 1 : ℕ) + 1))) =
        μ' • localMul (localMul (wOp 0 1 1) (shiftOpInf 1 A')) (pauliOp ((n - 1 : ℕ) + 2) 3) := by
  have hB_eq_Z1 : ∃ γ : ℂ, B = γ • pauliOp 1 3 := by
    refine ⟨B (pauliSite 1 3), ?_⟩
    ext p
    simp only [Finsupp.smul_apply, smul_eq_mul, pauliOp, Finsupp.single_apply]
    by_cases hp : p = pauliSite 1 3
    · subst hp; simp
    · simp only [Ne.symm hp, ↓reduceIte, mul_zero]
      by_contra hne0
      have hmem : p ∈ B.support := Finsupp.mem_support_iff.mpr hne0
      have hp1_cases := hB_r p hmem
      rw [hr1] at hp1_cases
      rcases hp1_cases with hp0 | hp3
      · have hp_zero : p = 0 := by
          ext k
          by_cases hk1 : k = 1
          · subst hk1; simp [hp0]
          · by_cases hklt : k < 1
            · by_contra hk0
              have h1 := hB_supp p hmem k (by simpa using hk0)
              omega
            · have h2 := hr_bound p hmem k (by omega)
              simp [h2]
        exact hne0 (hp_zero ▸ hB_tr)
      · apply hp; ext k
        by_cases hk1 : k = 1
        · subst hk1; simp [hp3, pauliSite_apply_same]
        · have hk0 : p k = 0 := by
            by_contra hk0
            have h1 := hB_supp p hmem k hk0
            have h2 := hr_bound p hmem k (by omega)
            omega
          simp [hk0, pauliSite_apply_ne hk1]
  obtain ⟨γ, hB_γ⟩ := hB_eq_Z1
  -- Project hBeq onto site 2 = 0 to force γ = -1
  have hγ_neg1 : γ = -1 := by
    have hproj := congrArg (filterOp (fun p => p 2 = 0)) hBeq
    rw [hB_γ, alphaOp_smul, alphaOp_pauliOp_Z b h 1,
        show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num] at hproj
    have h1 : filterOp (fun p => p 2 = 0)
        (γ • ((Real.cos (2 * b) : ℂ) • pauliOp 1 3 -
          (Real.sin (2 * b) : ℂ) • localMul (localMul (pauliOp 0 3) (eOp h 1)) (pauliOp 2 3))) =
        (γ * (Real.cos (2 * b) : ℂ)) • pauliOp 1 3 := by
      ext p
      simp only [filterOp_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
      by_cases hp2 : p 2 = 0
      · simp only [hp2, ite_true]
        have hZ2_0 : localMul (localMul (pauliOp 0 3) (eOp h 1)) (pauliOp 2 3) p = 0 := by
          by_contra hne0
          obtain ⟨q, hq, s, hs, heq⟩ := localMul_mem_support (Finsupp.mem_support_iff.mpr hne0)
          have hs_eq : s = pauliSite 2 3 := by
            simpa [pauliOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hs
          subst hs_eq
          have hq2 : q 2 = 0 := by
            by_contra h0
            have hlo : SupportInInterval (pauliOp 0 3) 0 1 :=
              fun x hx k hk => by have := pauliOp_supportInInterval 0 3 x hx k hk; omega
            have hhi : SupportInInterval (eOp h 1) 0 1 :=
              fun x hx k hk => by have := eOp_supportInInterval h 1 x hx k hk; omega
            have := localMul_supportInInterval hlo hhi q hq 2 h0
            omega
          have hk := congrArg (fun f => f 2) heq
          simp only [hp2, pauliStringMul_snd_apply, hq2, pauliSite_apply_same, pauliMulIdx_zero_left] at hk
          exact (by decide : (0 : Fin 4) ≠ 3) hk
        rw [hZ2_0, mul_zero, sub_zero, mul_assoc]
      · simp only [hp2, ite_false]
        have : pauliOp 1 3 p = 0 := by
          by_contra hne0
          have := pauliOp_supportInInterval 1 3 p (Finsupp.mem_support_iff.mpr hne0) 2 hp2
          omega
        simp [this]
    have h2 : filterOp (fun p => p 2 = 0)
        ((-(Real.cos (2 * b) : ℂ)) • pauliOp 1 3 -
          (Real.sin (2 * b) : ℂ) • localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B)) =
        (-(Real.cos (2 * b) : ℂ)) • pauliOp 1 3 := by
      ext p
      simp only [filterOp_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
      by_cases hp2 : p 2 = 0
      · simp only [hp2, ite_true]
        have hZ2_0 : localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (shiftOpInf 1 B) p = 0 := by
          rw [hB_γ, shiftOpInf_smul, shiftOpInf_pauliOp, show (1 : ℤ) + 1 = 2 by norm_num,
              localMul_smul_right, Finsupp.smul_apply, smul_eq_mul]
          suffices h0 : localMul (localMul (pauliOp 0 3) (wOp wx' wy' 1)) (pauliOp 2 3) p = 0 by
            rw [h0, mul_zero]
          by_contra hne0
          obtain ⟨q, hq, s, hs, heq⟩ := localMul_mem_support (Finsupp.mem_support_iff.mpr hne0)
          have hs_eq : s = pauliSite 2 3 := by
            simpa [pauliOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hs
          subst hs_eq
          have hq2 : q 2 = 0 := by
            by_contra h0
            have hlo : SupportInInterval (pauliOp 0 3) 0 1 :=
              fun x hx k hk => by have := pauliOp_supportInInterval 0 3 x hx k hk; omega
            have hhi : SupportInInterval (wOp wx' wy' 1) 0 1 :=
              fun x hx k hk => by have := wOp_supportInInterval wx' wy' 1 x hx k hk; omega
            have := localMul_supportInInterval hlo hhi q hq 2 h0
            omega
          have hk := congrArg (fun f => f 2) heq
          simp only [hp2, pauliStringMul_snd_apply, hq2, pauliSite_apply_same, pauliMulIdx_zero_left] at hk
          exact (by decide : (0 : Fin 4) ≠ 3) hk
        rw [hZ2_0, mul_zero, sub_zero]
      · simp only [hp2, ite_false]
        have : pauliOp 1 3 p = 0 := by
          by_contra hne0
          have := pauliOp_supportInInterval 1 3 p (Finsupp.mem_support_iff.mpr hne0) 2 hp2
          omega
        simp [this]
    rw [h1, ← hB_γ, h2] at hproj
    have heval := congrArg (fun f => f (pauliSite 1 3)) hproj
    simp only [Finsupp.smul_apply, smul_eq_mul, pauliOp, Finsupp.single_eq_same, mul_one] at heval
    have hcC : (Real.cos (2 * b) : ℂ) ≠ 0 := by exact_mod_cast hc
    exact mul_right_cancel₀ hcC (by simpa using heval)
  -- Thus B = -Z_1, i.e., A Z_1 A^* = -Z_1; combined with A u_1 A^* = -u_1, A Y_1 A^* = -Y_1
  have hAZ : localMul A (pauliOp 1 3) = -localMul (pauliOp 1 3) A := by
    have : B = -pauliOp 1 3 := by rw [hB_γ, hγ_neg1, neg_one_smul]
    have := congrArg (fun X => localMul X A) this
    simp only [hB_def, localMul_assoc, hA_unit.1, localMul_one_right, localMul_neg_left] at this
    exact this
  have hAY : localMul A (pauliOp 1 2) = -localMul (pauliOp 1 2) A := by
    have hAu : localMul A (uOp b 1) = -localMul (uOp b 1) A := by
      have := congrArg (fun X => localMul X A) hAuA
      simp only [localMul_assoc, hA_unit.1, localMul_one_right, localMul_neg_left] at this
      exact this
    have hsC : (Real.sin (2 * b) : ℂ) ≠ 0 := by exact_mod_cast hs
    simp only [uOp, localMul_sub_right, localMul_sub_left, localMul_smul_right,
      localMul_smul_left, hAZ, smul_neg, neg_sub] at hAu
    have h2 : (Real.sin (2 * b) : ℂ) • localMul A (pauliOp 1 2) =
        -((Real.sin (2 * b) : ℂ) • localMul (pauliOp 1 2) A) := by
      ext p; have hp := congrArg (fun f => f p) hAu
      simp only [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul] at hp ⊢
      linear_combination -hp
    have h3 := congrArg (fun X => (Real.sin (2 * b) : ℂ)⁻¹ • X) h2
    simp only [smul_smul, smul_neg, inv_mul_cancel₀ hsC, one_smul] at h3
    exact h3
  -- Therefore A = X_1 * A1 with A1 unitary supported on {2..n}
  let A1 : LocalOpInf := localMul (pauliOp 1 1) A
  have hA_eq : A = localMul (pauliOp 1 1) A1 := by
    simp [A1, ← localMul_assoc, pauliOp_sq, localMul_one_left]
  have hA1_unit : IsUnitaryOp A1 := (pauliOp_unitary 1 1).localMul_unitary hA_unit
  have hA1_supp : SupportInInterval A1 2 n := by
    intro p hp k hk
    by_cases hk1 : k = 1
    · subst hk1
      -- A1 commutes with BOTH Z_1 and Y_1, so every string in A1.support has p 1 = 0!
      have hcommZ : localMul A1 (pauliOp 1 3) = localMul (pauliOp 1 3) A1 := by
        have h13 : localMul (pauliOp 1 1) (pauliOp 1 3) = -localMul (pauliOp 1 3) (pauliOp 1 1) := by
          simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
                pauliMulPhase, pauliMulIdx]
        simp only [A1, localMul_assoc, hAZ, localMul_neg_right, ← localMul_assoc (pauliOp 1 1),
          h13, localMul_neg_left, neg_neg]
      have hcommY : localMul A1 (pauliOp 1 2) = localMul (pauliOp 1 2) A1 := by
        have h12 : localMul (pauliOp 1 1) (pauliOp 1 2) = -localMul (pauliOp 1 2) (pauliOp 1 1) := by
          simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
                pauliMulPhase, pauliMulIdx]
        simp only [A1, localMul_assoc, hAY, localMul_neg_right, ← localMul_assoc (pauliOp 1 1),
          h12, localMul_neg_left, neg_neg]
      have hzero_1 : ∀ (X : LocalOpInf) (a : Fin 4),
          localMul X (pauliOp 1 a) = localMul (pauliOp 1 a) X →
          ∀ q ∈ X.support, pauliCommSign (q 1) a = 1 := by
        intro X a hcomm q hq
        have heval := congrArg (fun f => f (pauliStringMul q (pauliSite 1 a)).2) hcomm
        clear hcomm
        have hleft : ∀ (Y : LocalOpInf), localMul Y (pauliOp 1 a) (pauliStringMul q (pauliSite 1 a)).2 =
            Y q * (pauliStringMul q (pauliSite 1 a)).1 := by
          intro Y
          rw [pauliOp]
          induction Y using Finsupp.induction_linear with
          | zero => simp [localMul_zero_left]
          | add u v hu hv => rw [localMul_add_left, Finsupp.add_apply, hu, hv, Finsupp.add_apply, add_mul]
          | single s c =>
            rw [localMul_single_single, Finsupp.single_apply, Finsupp.single_apply]
            by_cases hsq : s = q
            · subst hsq; simp
            · have hne : (pauliStringMul s (pauliSite 1 a)).2 ≠ (pauliStringMul q (pauliSite 1 a)).2 := by
                intro heq; apply hsq; ext m
                have hm := congrArg (fun f => f m) heq
                simp only [pauliStringMul_snd_apply] at hm
                by_cases hm1 : m = 1
                · subst hm1; rw [pauliSite_apply_same] at hm
                  have := congrArg (fun y => pauliMulIdx y a) hm
                  exact congrArg Fin.val (by simpa [pauliMulIdx_assoc, pauliMulIdx_self, pauliMulIdx_zero_right] using this)
                · exact congrArg Fin.val (by simpa [pauliSite_apply_ne hm1, pauliMulIdx_zero_right] using hm)
              simp [hsq, hne]
        have hright : ∀ (Y : LocalOpInf), localMul (pauliOp 1 a) Y (pauliStringMul q (pauliSite 1 a)).2 =
            Y q * (pauliStringMul (pauliSite 1 a) q).1 := by
          intro Y
          rw [pauliStringMul_snd_comm, pauliOp]
          induction Y using Finsupp.induction_linear with
          | zero => simp [localMul_zero_right]
          | add u v hu hv => rw [localMul_add_right, Finsupp.add_apply, hu, hv, Finsupp.add_apply, add_mul]
          | single s c =>
            rw [localMul_single_single, Finsupp.single_apply, Finsupp.single_apply]
            by_cases hsq : s = q
            · subst hsq; simp [mul_comm]
            · have hne : (pauliStringMul (pauliSite 1 a) s).2 ≠ (pauliStringMul (pauliSite 1 a) q).2 := by
                intro heq; apply hsq; ext m
                have hm := congrArg (fun f => f m) heq
                simp only [pauliStringMul_snd_apply] at hm
                by_cases hm1 : m = 1
                · subst hm1; rw [pauliSite_apply_same] at hm
                  have := congrArg (fun y => pauliMulIdx a y) hm
                  exact congrArg Fin.val (by simpa [← pauliMulIdx_assoc, pauliMulIdx_self, pauliMulIdx_zero_left] using this)
                · exact congrArg Fin.val (by simpa [pauliSite_apply_ne hm1, pauliMulIdx_zero_left] using hm)
              simp [hsq, hne]
        rw [hleft X, hright X] at heval
        have hXq : X q ≠ 0 := Finsupp.mem_support_iff.mp hq
        have hph := mul_left_cancel₀ hXq heval
        have hfst_l : (pauliStringMul q (pauliSite 1 a)).1 = pauliMulPhase (q 1) a :=
          pauliStringMul_pauliSite_right q 1 a
        have hfst_r : (pauliStringMul (pauliSite 1 a) q).1 = pauliMulPhase a (q 1) := by
          rw [pauliStringMul_fst_eq (pauliSite 1 a) q (Finset.subset_union_left) (Finset.subset_union_right)]
          by_cases ha0 : a = 0
          · subst ha0; simp [pauliSite_zero, pauliMulPhase]
          · rw [Finset.prod_eq_single 1]
            · simp [pauliSite_apply_same]
            · intro m _ hm; simp [pauliSite_apply_ne hm, pauliMulPhase]
            · intro hnot
              exact absurd (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (by simp [pauliSite_apply_same, ha0]))) hnot
        rw [hfst_l, hfst_r, pauliMulPhase_eq_comm_mul (q 1) a] at hph
        have hne_ph : pauliMulPhase a (q 1) ≠ 0 := by
          generalize q 1 = y; fin_cases a <;> fin_cases y <;> simp [pauliMulPhase, Complex.I_ne_zero]
        exact mul_right_cancel₀ hne_ph (by simpa using hph)
      have hZ1 := hzero_1 A1 3 hcommZ p hp
      have hY1 := hzero_1 A1 2 hcommY p hp
      have hp1_0 : p 1 = 0 := by
        generalize hp1' : p 1 = y at hZ1 hY1
        fin_cases y
        · rfl
        · simp [pauliCommSign] at hZ1; norm_num at hZ1
        · simp [pauliCommSign] at hZ1; norm_num at hZ1
        · simp [pauliCommSign] at hY1; norm_num at hY1
      exact absurd hp1_0 hk
    · have hsub := localMul_supportInInterval
        (fun q hq m hm => by have := pauliOp_supportInInterval 1 1 q hq m hm; omega)
        hA_supp p hp k hk
      omega
  -- Substitute A = X_1 * A1 into hstar
  have hMA1_supp : SupportInInterval (conjM b h A1) 2 n := conjM_supportInInterval b h hA1_supp
  -- Helper: conjD fixes Z_k (since Z_k is not in plane at any site)
  have hconjD_Z : ∀ k : ℤ, conjD (pauliOp k 3) = pauliOp k 3 := by
    intro k
    rw [pauliOp, conjD_single, one_smul, conjDPauli_eq_single_pair, conjDPauliPair]
    have hall : ∀ j : ℤ, conjDBond j (pauliSite k 3) = (1, pauliSite k 3) := by
      intro j
      have h1 : isInPlane (pauliSite k 3 j) = false := by
        by_cases hj : j = k <;> simp [pauliSite_apply_same, pauliSite_apply_ne, hj, isInPlane]
      have h2 : isInPlane (pauliSite k 3 (j + 1)) = false := by
        by_cases hj : j + 1 = k <;> simp [pauliSite_apply_same, pauliSite_apply_ne, hj, isInPlane]
      simp [conjDBond, h1, h2]
    have hfold : ∀ (l : List ℤ), applyBonds l (pauliSite k 3) = (1, pauliSite k 3) := by
      intro l; induction l with
      | nil => rfl
      | cons j js ih' => simp [applyBonds_cons, hall j, ih']
    rw [hfold]
  -- Helper: conjD (Z_0 * a_1 * q) = (a_1 Z_1) * conjD (Z_1 * q) * Z_2 for a ∈ {1,2} and q supported on {2..} with isInPlane (q 2)
  have hfactor_step : ∀ (a : Fin 4), (a = 1 ∨ a = 2) → ∀ (q : PauliStringInf),
      (∀ k : ℤ, k < 2 → q k = 0) → isInPlane (q 2) = true →
      conjD (localMul (localMul (pauliOp 0 3) (pauliOp 1 a)) (Finsupp.single q 1)) =
      localMul (localMul (localMul (pauliOp 1 a) (pauliOp 1 3))
        (conjD (localMul (pauliOp 1 3) (Finsupp.single q 1)))) (pauliOp 2 3) := by
    intro a ha_cases q _ hq2
    have ha_in : isInPlane a = true := by rcases ha_cases with rfl | rfl <;> decide
    have hD_1a : conjD (pauliOp 1 a) =
        -localMul (localMul (pauliOp 0 3) (pauliOp 1 a)) (pauliOp 2 3) := by
      have hS : (pauliSite 1 a).support ∪ (pauliSite 1 a).support.image (· - 1) ⊆
          ({0, 1} : Finset ℤ) := by
        intro x hx
        have hsub := pauliSite_support_subset 1 a
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with hx | ⟨y, hy, rfl⟩
        · exact Or.inr (Finset.mem_singleton.mp (hsub hx))
        · exact Or.inl (by rw [Finset.mem_singleton.mp (hsub hy)]; norm_num)
      have hpair := conjDPauliPair_eq_applyBonds_of_subset hS
      have hsort : ({0, 1} : Finset ℤ).sort (· ≤ ·) = [0, 1] := by
        have h := Finset.sort_insert (r := (· ≤ · : ℤ → ℤ → Prop)) (s := ({1} : Finset ℤ)) (a := (0 : ℤ))
          (fun x hx => by simp only [Finset.mem_singleton] at hx; subst hx; omega) (by simp)
        simpa [Finset.sort_singleton] using h
      have hst0 : conjDBond 0 (pauliSite 1 a) =
          (Complex.I * pauliMulPhase a 3, pauliSite 0 3 + pauliSite 1 (pauliMulIdx a 3)) := by
        unfold conjDBond
        have hne : (isInPlane ((pauliSite 1 a) 0) != isInPlane ((pauliSite 1 a) 1)) = true := by
          simp [pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1), pauliSite_apply_same, isInPlane]
          rcases ha_cases with rfl | rfl <;> decide
        rw [show (0 : ℤ) + 1 = 1 by omega, ite_eq_left hne]
        apply Prod.ext
        · simp only [pauliStringMul_pauliSite_right, pauliStringMul_snd_apply,
            pauliSite_apply_same, pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1),
            pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0), pauliMulIdx_zero_right, pauliMulPhase, mul_one]
        · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
          by_cases h0 : k = 0
          · subst h0; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1), pauliMulIdx_zero_left, pauliMulIdx_zero_right]
          · by_cases h1 : k = 1
            · subst h1; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0), pauliMulIdx_zero_right]
            · simp [pauliSite_apply_ne h0, pauliSite_apply_ne h1, pauliMulIdx_zero_right]
      have hst1 : conjDBond 1 (pauliSite 0 3 + pauliSite 1 (pauliMulIdx a 3)) =
          (Complex.I * pauliMulPhase (pauliMulIdx a 3) 3,
           pauliSite 0 3 + pauliSite 1 a + pauliSite 2 3) := by
        unfold conjDBond
        have hin' : isInPlane (pauliMulIdx a 3) = true := by rcases ha_cases with rfl | rfl <;> decide
        have hne : (isInPlane ((pauliSite 0 3 + pauliSite 1 (pauliMulIdx a 3)) 1) !=
            isInPlane ((pauliSite 0 3 + pauliSite 1 (pauliMulIdx a 3)) 2)) = true := by
          simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0),
            pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 0), pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1),
            isInPlane]
          rcases ha_cases with rfl | rfl <;> decide
        rw [show (1 : ℤ) + 1 = 2 by omega, ite_eq_left hne]
        apply Prod.ext
        · simp [pauliStringMul_pauliSite_right, pauliStringMul_snd_apply,
            pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0),
            pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 0), pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1),
            pauliMulIdx_zero_right, pauliMulPhase]
        · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
          by_cases h0 : k = 0
          · subst h0; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1),
              pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 2), pauliMulIdx_zero_right]
          · by_cases h1 : k = 1
            · subst h1; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0),
                pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 2), pauliMulIdx_zero_right,
                pauliMulIdx_assoc, pauliMulIdx_self]
            · by_cases h2 : k = 2
              · subst h2; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 0),
                  pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulIdx_zero_left]
              · simp [pauliSite_apply_ne h0, pauliSite_apply_ne h1, pauliSite_apply_ne h2,
                  pauliMulIdx_zero_right]
      have hmul_rhs : localMul (localMul (pauliOp 0 3) (pauliOp 1 a)) (pauliOp 2 3) =
          Finsupp.single (pauliSite 0 3 + pauliSite 1 a + pauliSite 2 3) 1 := by
        simp only [pauliOp, localMul_single_single, one_mul, mul_one]
        have h01 : pauliStringMul (pauliSite 0 3) (pauliSite 1 a) = (1, pauliSite 0 3 + pauliSite 1 a) := by
          apply Prod.ext
          · rw [pauliStringMul_pauliSite_right]; simp [pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0), pauliMulPhase]
          · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
            by_cases hk : k = 0
            · subst hk; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1), pauliMulIdx_zero_right]
            · simp [pauliSite_apply_ne hk, pauliMulIdx_zero_left]
        rw [h01]
        have h012 : pauliStringMul (pauliSite 0 3 + pauliSite 1 a) (pauliSite 2 3) =
            (1, pauliSite 0 3 + pauliSite 1 a + pauliSite 2 3) := by
          apply Prod.ext
          · rw [pauliStringMul_pauliSite_right]
            simp [pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 0), pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulPhase]
          · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
            by_cases hk : k = 2
            · subst hk; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 0),
                pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulIdx_zero_left]
            · simp [pauliSite_apply_ne hk, pauliMulIdx_zero_right]
        simp [h012]
      rw [hmul_rhs, pauliOp, conjD_single, one_smul, conjDPauli_eq_single_pair, hpair, hsort,
          ← Finsupp.single_neg, applyBonds_cons, hst0, applyBonds_cons, hst1]
      have hnil : ∀ s : PauliStringInf, applyBonds [] s = (1, s) := fun _ => rfl
      rw [hnil]
      congr 1
      · rcases ha_cases with rfl | rfl <;> simp [pauliMulPhase, pauliMulIdx]
    have hD_Z0a : conjD (localMul (pauliOp 0 3) (pauliOp 1 a)) =
        -localMul (pauliOp 1 a) (pauliOp 2 3) := by
      rw [conjD_localMul, conjD_pauliOp_Z, hD_1a, localMul_neg_right,
          ← localMul_assoc, ← localMul_assoc, pauliOp_sq, localMul_one_left]
    have hq_anti_Z2 : localMul (Finsupp.single q 1) (pauliOp 2 3) =
        -localMul (pauliOp 2 3) (Finsupp.single q 1) := by
      simp only [pauliOp, localMul_single_single, one_mul, mul_one, ← Finsupp.single_neg]
      rw [pauliStringMul_snd_comm q (pauliSite 2 3)]
      congr 1
      have hfst_l : (pauliStringMul q (pauliSite 2 3)).1 = pauliMulPhase (q 2) 3 :=
        pauliStringMul_pauliSite_right q 2 3
      have hfst_r : (pauliStringMul (pauliSite 2 3) q).1 = pauliMulPhase 3 (q 2) := by
        rw [pauliStringMul_fst_eq (pauliSite 2 3) q Finset.subset_union_left Finset.subset_union_right]
        rw [Finset.prod_eq_single 2]
        · simp [pauliSite_apply_same]
        · intro m _ hm; simp [pauliSite_apply_ne hm, pauliMulPhase]
        · intro hnot; exact absurd (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (by simp [pauliSite_apply_same]))) hnot
      rw [hfst_l, hfst_r]
      generalize q 2 = y at hq2 ⊢; fin_cases y <;> simp [isInPlane, pauliMulPhase] at hq2 ⊢
    have hDq_anti_Z2 : localMul (conjD (Finsupp.single q 1)) (pauliOp 2 3) =
        -localMul (pauliOp 2 3) (conjD (Finsupp.single q 1)) := by
      have h := congrArg conjD hq_anti_Z2
      rw [conjD_localMul, conjD_pauliOp_Z,
          show -localMul (pauliOp 2 3) (Finsupp.single q 1) = (-1 : ℂ) • localMul (pauliOp 2 3) (Finsupp.single q 1) by simp,
          conjD_smul, conjD_localMul, conjD_pauliOp_Z, neg_one_smul] at h
      exact h
    rw [conjD_localMul (localMul (pauliOp 0 3) (pauliOp 1 a)), hD_Z0a,
        conjD_localMul (pauliOp 1 3), conjD_pauliOp_Z]
    simp only [localMul_assoc]
    rw [← localMul_assoc (pauliOp 1 3) (pauliOp 1 3), pauliOp_sq, localMul_one_left,
        hDq_anti_Z2, localMul_neg_left, localMul_neg_right, localMul_assoc]
  -- Every string in conjM b h A1 carries X or Y at site 2!
  have hMA1_in2 : ∀ q ∈ (conjM b h A1).support, isInPlane (q 2) = true := by
    have hZ2_conj : localMul (localMul (pauliOp 2 3) (conjM b h A1)) (pauliOp 2 3) = -conjM b h A1 := by
      have hRHS_flip : localMul (localMul (pauliOp 2 3)
          (μ • localMul (localMul (wOp wx wy 1) (shiftOpInf 1 A)) (pauliOp (n + 2) 3))) (pauliOp 2 3) =
          -(μ • localMul (localMul (wOp wx wy 1) (shiftOpInf 1 A)) (pauliOp (n + 2) 3)) := by
        have hSA_eq : shiftOpInf 1 A = localMul (pauliOp 2 1) (shiftOpInf 1 A1) := by
          rw [hA_eq, shiftOpInf_localMul, shiftOpInf_pauliOp, show (1 : ℤ) + 1 = 2 by norm_num]
        have hSA1_supp : SupportInInterval (shiftOpInf 1 A1) 3 (n + 1) := by
          have := shiftOpInf_supportInInterval 1 hA1_supp; simpa using this
        have hcomm_w : localMul (pauliOp 2 3) (wOp wx wy 1) = localMul (wOp wx wy 1) (pauliOp 2 3) :=
          localMul_comm_of_disjoint_interval (pauliOp_supportInInterval 2 3) (wOp_supportInInterval wx wy 1) (Or.inr (by omega))
        have hcomm_A1 : localMul (shiftOpInf 1 A1) (pauliOp 2 3) = localMul (pauliOp 2 3) (shiftOpInf 1 A1) :=
          localMul_comm_of_disjoint_interval hSA1_supp (pauliOp_supportInInterval 2 3) (Or.inr (by omega))
        have hcomm_Zn : localMul (pauliOp (n + 2) 3) (pauliOp 2 3) = localMul (pauliOp 2 3) (pauliOp (n + 2) 3) :=
          localMul_comm_of_disjoint_interval (pauliOp_supportInInterval (n + 2) 3) (pauliOp_supportInInterval 2 3) (Or.inr (by omega))
        have h23_anti : localMul (pauliOp 2 3) (pauliOp 2 1) = -localMul (pauliOp 2 1) (pauliOp 2 3) := by
          simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site, pauliMulPhase, pauliMulIdx]
        rw [hSA_eq]
        simp only [localMul_smul_right, localMul_smul_left, localMul_assoc]
        rw [← localMul_assoc (pauliOp 2 3) (wOp wx wy 1), hcomm_w, localMul_assoc (wOp wx wy 1),
            ← localMul_assoc (pauliOp 2 3) (pauliOp 2 1), h23_anti,
            localMul_neg_left, localMul_neg_right, localMul_assoc (pauliOp 2 1),
            ← localMul_assoc (pauliOp 2 3) (shiftOpInf 1 A1), ← hcomm_A1, localMul_assoc (shiftOpInf 1 A1),
            ← localMul_assoc (pauliOp 2 3) (pauliOp (n + 2) 3), ← hcomm_Zn, localMul_assoc (pauliOp (n + 2) 3),
            pauliOp_sq 2 3, localMul_one_right, smul_neg]
      have hconj_eq := congrArg (fun X => localMul (localMul (pauliOp 2 3) X) (pauliOp 2 3)) hstar
      rw [hRHS_flip] at hconj_eq
      conv_lhs at hconj_eq => rw [← hconjD_Z 2, ← conjD_localMul, ← conjD_localMul]
      conv_rhs at hconj_eq => rw [← hstar, ← neg_one_smul ℂ, ← conjD_smul]
      have hinj := congrArg conjD hconj_eq
      simp only [conjD_invol] at hinj
      rw [hA_eq, conjM_localMul] at hinj
      have hZ2_u0 : localMul (pauliOp 2 3) (pauliOp 0 3) = localMul (pauliOp 0 3) (pauliOp 2 3) :=
        localMul_comm_of_disjoint_interval (pauliOp_supportInInterval 2 3) (pauliOp_supportInInterval 0 3) (Or.inr (by omega))
      have hZ2_MX1 : localMul (pauliOp 2 3) (conjM b h (pauliOp 1 1)) = localMul (conjM b h (pauliOp 1 1)) (pauliOp 2 3) :=
        localMul_comm_of_disjoint_interval (pauliOp_supportInInterval 2 3) (conjM_supportInInterval b h (pauliOp_supportInInterval 1 1)) (Or.inr (by omega))
      have hZ2_en : localMul (eOp h (n + 1)) (pauliOp 2 3) = localMul (pauliOp 2 3) (eOp h (n + 1)) :=
        localMul_comm_of_disjoint_interval (eOp_supportInInterval h (n + 1)) (pauliOp_supportInInterval 2 3) (Or.inr (by omega))
      have hcancel_left : ∀ (U X Y : LocalOpInf), IsUnitaryOp U → localMul U X = localMul U Y → X = Y := by
        intro U X Y hU heq
        have := congrArg (fun T => localMul (localStar U) T) heq
        simp only [← localMul_assoc, hU.1, localMul_one_left] at this
        exact this
      have hcancel_right : ∀ (U X Y : LocalOpInf), IsUnitaryOp U → localMul X U = localMul Y U → X = Y := by
        intro U X Y hU heq
        have := congrArg (fun T => localMul T (localStar U)) heq
        simp only [localMul_assoc, hU.2, localMul_one_right] at this
        exact this
      simp only [localMul_assoc] at hinj
      rw [← localMul_assoc (pauliOp 2 3) (pauliOp 0 3), hZ2_u0, localMul_assoc (pauliOp 0 3),
          ← localMul_assoc (pauliOp 2 3) (conjM b h (pauliOp 1 1)), hZ2_MX1,
          localMul_assoc (conjM b h (pauliOp 1 1)),
          hZ2_en] at hinj
      rw [neg_one_smul, ← localMul_neg_right] at hinj
      have h1 := hcancel_left (pauliOp 0 3) _ _ (pauliOp_unitary 0 3) hinj
      rw [← localMul_neg_right] at h1
      have h2 := hcancel_left (conjM b h (pauliOp 1 1)) _ _ ((pauliOp_unitary 1 1).conjM_unitary b h) h1
      rw [← localMul_neg_left, ← localMul_assoc (pauliOp 2 3), ← localMul_assoc (localMul (pauliOp 2 3) (conjM b h A1))] at h2
      have h3 := hcancel_right (eOp h (n + 1)) _ _ (eOp_unitary h (n + 1)) h2
      exact h3
    intro q hq
    have heval := congrArg (fun f => f q) hZ2_conj
    have hconj_q : localMul (localMul (pauliOp 2 3) (conjM b h A1)) (pauliOp 2 3) q =
        pauliCommSign (q 2) 3 * conjM b h A1 q := by
      have hgen : ∀ (X : LocalOpInf), localMul (localMul (pauliOp 2 3) X) (pauliOp 2 3) q =
          pauliCommSign (q 2) 3 * X q := by
        intro X; induction X using Finsupp.induction_linear with
        | zero => simp [localMul_zero_left, localMul_zero_right]
        | add u v hu hv => simp [localMul_add_left, localMul_add_right, hu, hv, mul_add]
        | single s c =>
          simp only [pauliOp, localMul_single_single, one_mul, mul_one, Finsupp.single_apply]
          have hsnd : (pauliStringMul (pauliStringMul (pauliSite 2 3) s).2 (pauliSite 2 3)).2 = s := by
            ext k; simp only [pauliStringMul_snd_apply]
            by_cases hk : k = 2
            · subst hk; simp only [pauliSite_apply_same]
              exact congrArg Fin.val (by generalize s 2 = y; fin_cases y <;> decide)
            · simp [pauliSite_apply_ne hk, pauliMulIdx_zero_left, pauliMulIdx_zero_right]
          rw [hsnd]
          by_cases hsq : s = q
          · subst hsq; simp only [ite_true]
            have hfst1 : (pauliStringMul (pauliSite 2 3) s).1 = pauliMulPhase 3 (s 2) := by
              rw [pauliStringMul_fst_eq _ _ Finset.subset_union_left Finset.subset_union_right]
              rw [Finset.prod_eq_single 2]
              · simp [pauliSite_apply_same]
              · intro m _ hm; simp [pauliSite_apply_ne hm, pauliMulPhase]
              · intro hnot; exact absurd (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (by simp [pauliSite_apply_same]))) hnot
            have hfst2 : (pauliStringMul (pauliStringMul (pauliSite 2 3) s).2 (pauliSite 2 3)).1 =
                pauliMulPhase (pauliMulIdx 3 (s 2)) 3 := by
              rw [pauliStringMul_pauliSite_right]; simp [pauliStringMul_snd_apply, pauliSite_apply_same]
            rw [hfst1, hfst2]
            generalize s 2 = y; fin_cases y <;> simp [pauliMulPhase, pauliMulIdx, pauliCommSign] <;> ring_nf <;> norm_num [Complex.I_sq]
          · simp [hsq]
      exact hgen (conjM b h A1)
    rw [hconj_q, Finsupp.neg_apply] at heval
    have hq_ne : conjM b h A1 q ≠ 0 := Finsupp.mem_support_iff.mp hq
    have hsign : pauliCommSign (q 2) 3 = -1 := mul_right_cancel₀ hq_ne (by simpa using heval)
    rw [pauliCommSign_Z] at hsign
    by_contra hnot
    have : isInPlane (q 2) = false := by cases h' : isInPlane (q 2) <;> simp_all
    simp [this] at hsign
    norm_num at hsign
  -- Substitute hMA1_in2 and hfactor_step into hstar, cancel site-1 factor, shift by -1, apply ih (n - 1)
  have hMX1_eq : conjM b h (pauliOp 1 1) =
      (Real.cos (2 * h) : ℂ) • pauliOp 1 1 - (Real.sin (2 * h) : ℂ) • pauliOp 1 2 :=
    conjM_pauliOp_X b h 1
  have hLHS_fac :
      conjD (localMul (localMul (pauliOp 0 3) (conjM b h A)) (eOp h (n + 1))) =
      localMul (localMul (localMul (conjM b h (pauliOp 1 1)) (pauliOp 1 3))
        (conjD (localMul (localMul (pauliOp 1 3) (conjM b h A1)) (eOp h (n + 1)))))
        (pauliOp 2 3) := by
    have hlin : ∀ (Y : LocalOpInf), SupportInInterval Y 2 (n + 1) →
        (∀ q ∈ Y.support, isInPlane (q 2) = true) →
        ∀ (a : Fin 4), (a = 1 ∨ a = 2) →
        conjD (localMul (localMul (pauliOp 0 3) (pauliOp 1 a)) Y) =
        localMul (localMul (localMul (pauliOp 1 a) (pauliOp 1 3))
          (conjD (localMul (pauliOp 1 3) Y))) (pauliOp 2 3) := by
      intro Y hY_supp hY_in2 a ha
      induction Y using Finsupp.induction with
      | zero => simp [localMul_zero_right, localMul_zero_left, conjD_zero]
      | single_add q c g hqg hc ihY =>
        have hq_mem : q ∈ (Finsupp.single q c + g).support := by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.notMem_support_iff.mp hqg, add_zero]; exact hc
        have hq_lo : ∀ k : ℤ, k < 2 → q k = 0 := fun k hk => by
          by_contra hne; have := hY_supp q hq_mem k hne; omega
        have hq_in2 : isInPlane (q 2) = true := hY_in2 q hq_mem
        have hg_supp : SupportInInterval g 2 (n + 1) := fun s hs k hk =>
          hY_supp s (by
            have hsq : s ≠ q := fun h' => hqg (h' ▸ hs)
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hsq, zero_add]
            exact Finsupp.mem_support_iff.mp hs) k hk
        have hg_in2 : ∀ s ∈ g.support, isInPlane (s 2) = true := fun s hs =>
          hY_in2 s (by
            have hsq : s ≠ q := fun h' => hqg (h' ▸ hs)
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hsq, zero_add]
            exact Finsupp.mem_support_iff.mp hs)
        have hstep := hfactor_step a ha q hq_lo hq_in2
        have hsmul_q : Finsupp.single q c = c • Finsupp.single q 1 := by simp [Finsupp.smul_single]
        simp only [localMul_add_right, conjD_add, localMul_add_left, ihY hg_supp hg_in2,
          hsmul_q, localMul_smul_right, conjD_smul, localMul_smul_left, hstep]
    let Y := localMul (conjM b h A1) (eOp h (n + 1))
    have hY_supp : SupportInInterval Y 2 (n + 1) :=
      localMul_supportInInterval
        (fun p hp k hk => by have := hMA1_supp p hp k hk; omega)
        (fun p hp k hk => by have := eOp_supportInInterval h (n + 1) p hp k hk; omega)
    have hY_in2 : ∀ q ∈ Y.support, isInPlane (q 2) = true := by
      intro q hq
      obtain ⟨r, hr, s, hs, heq⟩ := localMul_mem_support hq
      have hs2 : s 2 = 0 := by
        by_contra h0; have := eOp_supportInInterval h (n + 1) s hs 2 h0; omega
      have hq2_eq : q 2 = r 2 := by
        have := congrArg (fun f => f 2) heq
        simpa [pauliStringMul_snd_apply, hs2, pauliMulIdx_zero_right] using this
      rw [hq2_eq]; exact hMA1_in2 r hr
    rw [hA_eq, conjM_localMul]
    simp only [localMul_assoc]
    rw [← localMul_assoc (pauliOp 0 3) (conjM b h (pauliOp 1 1)), hMX1_eq]
    simp only [localMul_sub_right, localMul_sub_left, localMul_smul_right, localMul_smul_left,
      conjD_sub, conjD_smul, localMul_assoc] at *
    rw [hlin Y hY_supp hY_in2 1 (Or.inl rfl), hlin Y hY_supp hY_in2 2 (Or.inr rfl)]
  -- Move Z_2 from right to left using anticommutation with conjM b h A1
  have hY_anti_Z2 : localMul (conjD (localMul (localMul (pauliOp 1 3) (conjM b h A1)) (eOp h (n + 1))))
      (pauliOp 2 3) =
      -localMul (pauliOp 2 3)
        (conjD (localMul (localMul (pauliOp 1 3) (conjM b h A1)) (eOp h (n + 1)))) := by
    have hq_anti : ∀ (q : PauliStringInf), isInPlane (q 2) = true →
        localMul (Finsupp.single q 1) (pauliOp 2 3) = -localMul (pauliOp 2 3) (Finsupp.single q 1) := by
      intro q hq2
      simp only [pauliOp, localMul_single_single, one_mul, mul_one, ← Finsupp.single_neg]
      rw [pauliStringMul_snd_comm q (pauliSite 2 3)]
      congr 1
      have hfst_l : (pauliStringMul q (pauliSite 2 3)).1 = pauliMulPhase (q 2) 3 :=
        pauliStringMul_pauliSite_right q 2 3
      have hfst_r : (pauliStringMul (pauliSite 2 3) q).1 = pauliMulPhase 3 (q 2) := by
        rw [pauliStringMul_fst_eq (pauliSite 2 3) q Finset.subset_union_left Finset.subset_union_right]
        rw [Finset.prod_eq_single 2]
        · simp [pauliSite_apply_same]
        · intro m _ hm; simp [pauliSite_apply_ne hm, pauliMulPhase]
        · intro hnot; exact absurd (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (by simp [pauliSite_apply_same]))) hnot
      rw [hfst_l, hfst_r]
      generalize q 2 = y at hq2 ⊢; fin_cases y <;> simp [isInPlane, pauliMulPhase] at hq2 ⊢
    have hM_anti : localMul (conjM b h A1) (pauliOp 2 3) = -localMul (pauliOp 2 3) (conjM b h A1) := by
      have hlin_a : ∀ (X : LocalOpInf), (∀ q ∈ X.support, isInPlane (q 2) = true) →
          localMul X (pauliOp 2 3) = -localMul (pauliOp 2 3) X := by
        intro X hX; induction X using Finsupp.induction with
        | zero => simp [localMul_zero_left, localMul_zero_right]
        | single_add q c g hqg hc ihX =>
          have hq_mem : q ∈ (Finsupp.single q c + g).support := by
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.notMem_support_iff.mp hqg, add_zero]; exact hc
          have hg_in2 : ∀ s ∈ g.support, isInPlane (s 2) = true := fun s hs =>
            hX s (by
              have hsq : s ≠ q := fun h' => hqg (h' ▸ hs)
              rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hsq, zero_add]
              exact Finsupp.mem_support_iff.mp hs)
          have hsmul_q : Finsupp.single q c = c • Finsupp.single q 1 := by simp [Finsupp.smul_single]
          rw [localMul_add_left, localMul_add_right, neg_add, ihX hg_in2, hsmul_q,
              localMul_smul_left, localMul_smul_right, hq_anti q (hX q hq_mem), smul_neg]
      exact hlin_a (conjM b h A1) hMA1_in2
    have hZ1_Z2 : localMul (pauliOp 1 3) (pauliOp 2 3) = localMul (pauliOp 2 3) (pauliOp 1 3) :=
      localMul_comm_of_disjoint_interval (pauliOp_supportInInterval 1 3) (pauliOp_supportInInterval 2 3) (Or.inl (by omega))
    have hen_Z2 : localMul (eOp h (n + 1)) (pauliOp 2 3) = localMul (pauliOp 2 3) (eOp h (n + 1)) :=
      localMul_comm_of_disjoint_interval (eOp_supportInInterval h (n + 1)) (pauliOp_supportInInterval 2 3) (Or.inr (by omega))
    have hneg : ∀ X : LocalOpInf, -conjD X = conjD (-X) := fun X => by
      rw [show -X = (-1 : ℂ) • X by simp, conjD_smul, neg_one_smul]
    rw [← hconjD_Z 2, ← conjD_localMul, ← conjD_localMul, hneg]
    apply congrArg conjD
    simp only [localMul_assoc]
    rw [hen_Z2, ← localMul_assoc (conjM b h A1), hM_anti, localMul_neg_left, localMul_neg_right,
        localMul_assoc (pauliOp 2 3), ← localMul_assoc (pauliOp 1 3) (pauliOp 2 3), hZ1_Z2,
        localMul_assoc (pauliOp 2 3)]
  -- Substitute into hstar and cancel site-1 factor via filterOp (p 1 = 0)
  rw [hLHS_fac, localMul_assoc, hY_anti_Z2, localMul_neg_right] at hstar
  let L1 : LocalOpInf := localMul (pauliOp 1 3) (conjM b h (pauliOp 1 1))
  have hL1_inv : localMul L1 (localMul (conjM b h (pauliOp 1 1)) (pauliOp 1 3)) = oneOp := by
    simp only [L1, localMul_assoc, ← localMul_assoc (conjM b h (pauliOp 1 1)) (conjM b h (pauliOp 1 1)),
      ← conjM_localMul, pauliOp_sq, conjM_one, localMul_one_left, pauliOp_sq]
  have hstar1 : conjD (localMul (localMul (pauliOp 1 3) (conjM b h A1)) (eOp h (n + 1))) =
      localMul ((-μ * Complex.I) • localMul L1 (wOp wx wy 1))
        (localMul (localMul (wOp 0 1 2) (shiftOpInf 1 A1)) (pauliOp (n + 2) 3)) := by
    have h1 := congrArg (fun X => localMul (pauliOp 2 3) (localMul L1 (-X))) hstar
    have hZ2_L1 : localMul (pauliOp 2 3) L1 = localMul L1 (pauliOp 2 3) :=
      localMul_comm_of_disjoint_interval (pauliOp_supportInInterval 2 3)
        (localMul_supportInInterval (pauliOp_supportInInterval 1 3) (conjM_supportInInterval b h (pauliOp_supportInInterval 1 1)))
        (Or.inr (by omega))
    have hZ2_w1 : localMul (pauliOp 2 3) (wOp wx wy 1) = localMul (wOp wx wy 1) (pauliOp 2 3) :=
      localMul_comm_of_disjoint_interval (pauliOp_supportInInterval 2 3) (wOp_supportInInterval wx wy 1) (Or.inr (by omega))
    have hZ2_X2 : localMul (pauliOp 2 3) (pauliOp 2 1) = Complex.I • wOp 0 1 2 := by
      simp [wOp, pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site, pauliMulPhase, pauliMulIdx]
    have hSA_eq : shiftOpInf 1 A = localMul (pauliOp 2 1) (shiftOpInf 1 A1) := by
      rw [hA_eq, shiftOpInf_localMul, shiftOpInf_pauliOp, show (1 : ℤ) + 1 = 2 by norm_num]
    simp only [neg_neg, localMul_neg_right, localMul_assoc] at h1
    rw [show localMul L1 (localMul (conjM b h (pauliOp 1 1)) (localMul (pauliOp 1 3) (localMul (pauliOp 2 3) (conjD (localMul (pauliOp 1 3) (localMul (conjM b h A1) (eOp h (n + 1)))))))) =
        localMul (localMul L1 (localMul (conjM b h (pauliOp 1 1)) (pauliOp 1 3))) (localMul (pauliOp 2 3) (conjD (localMul (pauliOp 1 3) (localMul (conjM b h A1) (eOp h (n + 1)))))) by simp only [localMul_assoc],
        hL1_inv,
        localMul_one_left, ← localMul_assoc (pauliOp 2 3) (pauliOp 2 3), pauliOp_sq,
        localMul_one_left] at h1
    rw [localMul_assoc, h1, hSA_eq]
    simp only [localMul_smul_right, localMul_smul_left, localMul_assoc]
    rw [← localMul_assoc (pauliOp 2 3) L1, hZ2_L1, localMul_assoc L1,
        ← localMul_assoc (pauliOp 2 3) (wOp wx wy 1), hZ2_w1, localMul_assoc (wOp wx wy 1),
        ← localMul_assoc (pauliOp 2 3) (pauliOp 2 1), hZ2_X2]
    simp only [localMul_smul_left, localMul_smul_right, smul_smul]
    rw [← neg_smul]; congr 1; ring
  let K1 : LocalOpInf := (-μ * Complex.I) • localMul L1 (wOp wx wy 1)
  let R2 : LocalOpInf := localMul (localMul (wOp 0 1 2) (shiftOpInf 1 A1)) (pauliOp (n + 2) 3)
  let μ' : ℂ := K1 0
  have hK1_supp : SupportInInterval K1 1 1 := fun p hp k hk =>
    localMul_supportInInterval
      (localMul_supportInInterval (pauliOp_supportInInterval 1 3) (conjM_supportInInterval b h (pauliOp_supportInInterval 1 1)))
      (wOp_supportInInterval wx wy 1) p
      (Finsupp.mem_support_iff.mpr (fun h0 => (Finsupp.mem_support_iff.mp hp) (by simp [K1, L1] at h0 ⊢; exact Or.inr h0))) k hk
  have hR2_supp : SupportInInterval R2 2 (n + 2) :=
    localMul_supportInInterval
      (localMul_supportInInterval
        (fun p hp k hk => by have := wOp_supportInInterval 0 1 2 p hp k hk; omega)
        (fun p hp k hk => by have := shiftOpInf_supportInInterval 1 hA1_supp p hp k hk; omega))
      (fun p hp k hk => by have := pauliOp_supportInInterval (n + 2) 3 p hp k hk; omega)
  have hstar1_f : conjD (localMul (localMul (pauliOp 1 3) (conjM b h A1)) (eOp h (n + 1))) = μ' • R2 := by
    have hfilt := congrArg (filterOp (fun p => p 1 = 0)) hstar1
    have hLHS_f : filterOp (fun p => p 1 = 0)
        (conjD (localMul (localMul (pauliOp 1 3) (conjM b h A1)) (eOp h (n + 1)))) =
        conjD (localMul (localMul (pauliOp 1 3) (conjM b h A1)) (eOp h (n + 1))) := by
      apply filterOp_eq_self_of_forall
      intro t ht
      have hp : (conjDPauliPair t).2 ∈ (localMul (localMul (pauliOp 1 3) (conjM b h A1)) (eOp h (n + 1))).support :=
        (conjD_mem_support_iff _ t).mp ht
      let p := (conjDPauliPair t).2
      have ht_eq : t = (conjDPauliPair p).2 := by
        exact (conjDPauliPair_invol' t).2.symm
      have hp_lo : ∀ k : ℤ, k < 1 → p k = 0 := fun k hk => by
        by_contra hne
        have hZ1_s : SupportInInterval (pauliOp 1 3) 1 (n + 1) :=
          fun q hq m hm => by have := pauliOp_supportInInterval 1 3 q hq m hm; omega
        have hMA1_s : SupportInInterval (conjM b h A1) 1 (n + 1) :=
          fun q hq m hm => by have := hMA1_supp q hq m hm; omega
        have hen_s : SupportInInterval (eOp h (n + 1)) 1 (n + 1) :=
          fun q hq m hm => by have := eOp_supportInInterval h (n + 1) q hq m hm; omega
        have := localMul_supportInInterval (localMul_supportInInterval hZ1_s hMA1_s) hen_s p hp k hne
        omega
      obtain ⟨u, hu, s, hs, heq_p⟩ := localMul_mem_support hp
      obtain ⟨z, hz, r, hr, heq_u⟩ := localMul_mem_support hu
      have hz_eq : z = pauliSite 1 3 := by simpa [pauliOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hz
      subst hz_eq
      have hr1 : r 1 = 0 := by by_contra h0; have := hMA1_supp r hr 1 h0; omega
      have hr2 : isInPlane (r 2) = true := hMA1_in2 r hr
      have hs1 : s 1 = 0 := by by_contra h0; have := eOp_supportInInterval h (n + 1) s hs 1 h0; omega
      have hs2 : s 2 = 0 := by by_contra h0; have := eOp_supportInInterval h (n + 1) s hs 2 h0; omega
      have hp1 : p 1 = 3 := by
        have h1 := congrArg (fun f => f 1) heq_p
        have h2 := congrArg (fun f => f 1) heq_u
        simp only [pauliStringMul_snd_apply, hs1, pauliMulIdx_zero_right] at h1
        simp only [pauliStringMul_snd_apply, pauliSite_apply_same, hr1, pauliMulIdx_zero_right] at h2
        rw [h1, h2]
      have hp2 : isInPlane (p 2) = true := by
        have h1 := congrArg (fun f => f 2) heq_p
        have h2 := congrArg (fun f => f 2) heq_u
        simp only [pauliStringMul_snd_apply, hs2, pauliMulIdx_zero_right] at h1
        simp only [pauliStringMul_snd_apply, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulIdx_zero_left] at h2
        rw [h1, h2]; exact hr2
      -- Bond 1 flips site 1 from Z to I because p 2 is in-plane!
      have hpair_1 := conjDPauliPair_snd_apply p 1
      rw [ht_eq]
      simp only [hpair_1, show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
        hp_lo 0 (by omega), hp1]
      generalize p 2 = y at hp2 ⊢
      fin_cases y <;> simp [isInPlane] at hp2 ⊢ <;> decide
    have hRHS_f : filterOp (fun p => p 1 = 0) (localMul K1 R2) = μ' • R2 := by
      ext p; simp only [filterOp_apply, Finsupp.smul_apply, smul_eq_mul, μ']
      by_cases hp1 : p 1 = 0
      · simp only [hp1, ite_true]
        have hK1_split : K1 = Finsupp.single 0 (K1 0) + filterOp (fun r => r ≠ 0) K1 := by
          ext r; simp only [Finsupp.add_apply, Finsupp.single_apply, filterOp_apply]
          by_cases hr : r = 0
          · subst hr; simp
          · simp [hr, Ne.symm hr]
        have hrest : localMul (filterOp (fun r => r ≠ 0) K1) R2 p = 0 := by
          by_contra hne0
          obtain ⟨r, hr, s, hs, heq⟩ := localMul_mem_support (Finsupp.mem_support_iff.mpr hne0)
          have hr_mem : r ∈ K1.support ∧ r ≠ 0 := by
            rw [Finsupp.mem_support_iff, filterOp_apply] at hr
            split_ifs at hr with hne
            · exact ⟨Finsupp.mem_support_iff.mpr hr, hne⟩
            · exact absurd rfl hr
          have hs1 : s 1 = 0 := by by_contra h0; have := hR2_supp s hs 1 h0; omega
          have hr1 : r 1 = 0 := by
            have := congrArg (fun f => f 1) heq
            simpa [hp1, pauliStringMul_snd_apply, hs1, pauliMulIdx_zero_right] using this.symm
          have hr0 : r = 0 := by
            ext k; by_cases hk1 : k = 1
            · subst hk1; simp [hr1]
            · by_contra hk0; have := hK1_supp r hr_mem.1 k (by simpa using hk0); omega
          exact hr_mem.2 hr0
        conv_lhs => rw [hK1_split, localMul_add_left]
        rw [Finsupp.add_apply, hrest, add_zero]
        have hsmul : Finsupp.single (0 : PauliStringInf) (K1 0) = K1 0 • oneOp := by simp [oneOp]
        rw [hsmul, localMul_smul_left, localMul_one_left, Finsupp.smul_apply, smul_eq_mul]
      · simp only [hp1, ite_false]
        have hR2_0 : R2 p = 0 := by
          by_contra hne0; have := hR2_supp p (Finsupp.mem_support_iff.mpr hne0) 1 hp1; omega
        simp [hR2_0]
    rw [hLHS_f, hRHS_f] at hfilt; exact hfilt
  have hμ'_norm : ‖μ'‖ = 1 := by
    have hA1_norm : hsNormSq A1 = 1 := by
      have h1 := hsNormSq_localMul_unitary_left A1 oneOp hA1_unit.1
      simpa [localMul_one_right, show hsNormSq oneOp = 1 from by simp [oneOp, hsNormSq]] using h1
    have hLHS_norm : hsNormSq (conjD (localMul (localMul (pauliOp 1 3) (conjM b h A1)) (eOp h (n + 1)))) = 1 := by
      rw [hsNormSq_conjD, hsNormSq_localMul_unitary_right _ _ (eOp_unitary h (n + 1)).2,
          hsNormSq_localMul_unitary_left _ _ (pauliOp_unitary 1 3).1, hsNormSq_conjM, hA1_norm]
    have hR2_norm : hsNormSq R2 = 1 := by
      rw [hsNormSq_localMul_unitary_right _ _ (pauliOp_unitary (n + 2) 3).2,
          hsNormSq_localMul_unitary_left _ _ (wOp_unitary (by norm_num : (0 : ℝ)^2 + 1^2 = 1) 2).1,
          hsNormSq_shiftOpInf, hA1_norm]
    have hsq : hsNormSq (conjD (localMul (localMul (pauliOp 1 3) (conjM b h A1)) (eOp h (n + 1)))) =
        hsNormSq (μ' • R2) := congrArg hsNormSq hstar1_f
    rw [hLHS_norm, hsNormSq_smul, hR2_norm, mul_one] at hsq
    have hnonneg : 0 ≤ ‖μ'‖ := norm_nonneg μ'
    nlinarith only [hsq, hnonneg]
  have hshift_eq := congrArg (shiftOpInf (-1)) hstar1_f
  have hshift_eOp : ∀ (k j : ℤ), shiftOpInf k (eOp h j) = eOp h (j + k) := fun k j => by
    simp [eOp, shiftOpInf_add, shiftOpInf_smul, shiftOpInf_pauliOp]
  have hshift_wOp : ∀ (k j : ℤ), shiftOpInf k (wOp 0 1 j) = wOp 0 1 (j + k) := fun k j => by
    simp [wOp, shiftOpInf_pauliOp]
  simp only [R2, ← conjD_shiftOpInf, shiftOpInf_smul, shiftOpInf_localMul, shiftOpInf_conjM,
    shiftOpInf_pauliOp, hshift_eOp, hshift_wOp] at hshift_eq
  have hshift_eq' : conjD (localMul (localMul (pauliOp 0 3) (conjM b h (shiftOpInf (-1) A1)))
      (eOp h ((n - 1 : ℕ) + 1))) =
      μ' • localMul (localMul (wOp 0 1 1) (shiftOpInf 1 (shiftOpInf (-1) A1)))
        (pauliOp ((n - 1 : ℕ) + 2) 3) := by
    rw [show ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 1 + (-1) by omega,
        show ((n - 1 : ℕ) : ℤ) + 2 = (n : ℤ) + 2 + (-1) by omega]
    simpa only [show (1 : ℤ) + (-1) = 0 by norm_num, show (2 : ℤ) + (-1) = 1 by norm_num,
      shiftOpInf_add_shift, show (-1 : ℤ) + 1 = 0 by norm_num,
      shiftOpInf_zero_shift] using hshift_eq
  refine ⟨μ', shiftOpInf (-1) A1, hμ'_norm, hA1_unit.shift_unitary (-1), ?_, hshift_eq'⟩
  have := shiftOpInf_supportInInterval (-1) hA1_supp
  simpa [show (2 : ℤ) + (-1) = 1 by norm_num, show (n : ℤ) + (-1) = (n - 1 : ℕ) by omega] using this

end AlphaOp
end StrongETHCircuits.NoLocalCons
