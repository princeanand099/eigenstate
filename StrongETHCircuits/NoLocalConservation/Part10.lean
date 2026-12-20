import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part09

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section ThmNoIntegInf
open scoped Classical in
lemma conjD_Z0_e1 (h : ℝ) :
    conjD (localMul (pauliOp 0 3) (eOp h 1)) = -(localMul (eOp h 1) (pauliOp 2 3)) := by
  have hterm : ∀ (a : Fin 4), a = 1 ∨ a = 2 →
      conjD (localMul (pauliOp 0 3) (pauliOp 1 a)) = -(localMul (pauliOp 1 a) (pauliOp 2 3)) := by
    intro a ha
    have hmul : localMul (pauliOp 0 3) (pauliOp 1 a) =
        Finsupp.single (pauliSite 0 3 + pauliSite 1 a) 1 := by
      simp only [pauliOp, localMul_single_single, pauliStringMul_pauliSite_right,
        pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0), pauliMulPhase, one_mul]
      congr 1; ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
      by_cases hk : k = 1
      · subst hk; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0), pauliMulIdx_zero_left]
      · simp [pauliSite_apply_ne hk, pauliMulIdx_zero_right]
    rw [hmul, conjD_single, one_smul, conjDPauli_eq_single_pair]
    let p := pauliSite 0 3 + pauliSite 1 a
    have hpair : conjDPauliPair p = (-1, pauliSite 1 a + pauliSite 2 3) := by
      have hp0 : p 0 = 3 := by simp [p, pauliSite_apply_same, pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1)]
      have hp1 : p 1 = a := by simp [p, pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0)]
      have hp2 : p 2 = 0 := by simp [p, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 0), pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1)]
      have hS' : p.support ∪ p.support.image (fun x => x - 1) ⊆ {-1, 0, 1} := by
        intro j hj
        rcases Finset.mem_union.mp hj with h1 | h2
        · have hne := Finsupp.mem_support_iff.mp h1
          have h01 : j = 0 ∨ j = 1 := by
            by_contra hnot; push Not at hnot
            exact hne (by simp [p, pauliSite_apply_ne hnot.1, pauliSite_apply_ne hnot.2])
          rcases h01 with rfl | rfl <;> simp
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
          have hne := Finsupp.mem_support_iff.mp hx
          have h01 : x = 0 ∨ x = 1 := by
            by_contra hnot; push Not at hnot
            exact hne (by simp [p, pauliSite_apply_ne hnot.1, pauliSite_apply_ne hnot.2])
          rcases h01 with rfl | rfl <;> simp
      have hsort : ({-1, 0, 1} : Finset ℤ).sort (· ≤ ·) = [-1, 0, 1] := by
        apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
          (fun a b _ _ hab hba => le_antisymm hab hba)
          (Finset.pairwise_sort _ _)
          (by decide)
        rw [List.perm_iff_count]; intro x
        have hnd1 : (({-1, 0, 1} : Finset ℤ).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
        have hnd2 : ([-1, 0, 1] : List ℤ).Nodup := by decide
        have hmem : x ∈ ({-1, 0, 1} : Finset ℤ).sort (· ≤ ·) ↔ x ∈ ([-1, 0, 1] : List ℤ) := by
          simp [Finset.mem_sort]
        by_cases hx : x ∈ ([-1, 0, 1] : List ℤ)
        · rw [List.count_eq_one_of_mem hnd1 (hmem.mpr hx), List.count_eq_one_of_mem hnd2 hx]
        · rw [List.count_eq_zero.mpr (mt hmem.mp hx), List.count_eq_zero.mpr hx]
      rw [conjDPauliPair_eq_applyBonds_of_subset hS', hsort]
      simp only [applyBonds, List.foldl_cons, List.foldl_nil, one_mul]
      have hbm1 : conjDBond (-1) p = (1, p) := by
        unfold conjDBond
        have hm1 : p (-1) = 0 := by
          simp [p, pauliSite_apply_ne (by omega : (-1 : ℤ) ≠ 0), pauliSite_apply_ne (by omega : (-1 : ℤ) ≠ 1)]
        have h0' : (-1 : ℤ) + 1 = 0 := by omega
        simp [hm1, h0', hp0, isInPlane]
      rw [hbm1, one_mul]
      have hb0 : conjDBond 0 p = (Complex.I * pauliMulPhase a 3, pauliSite 1 (pauliMulIdx a 3)) := by
        unfold conjDBond
        have hne : (isInPlane (p 0) != isInPlane (p 1)) = true := by
          rw [hp0, hp1]; rcases ha with rfl | rfl <;> rfl
        have h01 : (0 : ℤ) + 1 = 1 := by omega
        simp only [h01, hne, ite_true, pauliStringMul_pauliSite_right]
        apply Prod.ext
        · rcases ha with rfl | rfl <;>
            simp [hp0, hp1, pauliStringMul_snd_apply, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0),
              pauliMulPhase, pauliMulIdx]
        · ext k; simp only [pauliStringMul_snd_apply]
          by_cases hk0 : k = 0
          · subst hk0; simp [hp0, pauliSite_apply_same, pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1), pauliMulIdx]
          · by_cases hk1 : k = 1
            · subst hk1; rcases ha with rfl | rfl <;> simp [hp1, pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0), pauliMulIdx]
            · simp [p, pauliSite_apply_ne hk0, pauliSite_apply_ne hk1, pauliMulIdx]
      rw [hb0]
      have hb1 : conjDBond 1 (pauliSite 1 (pauliMulIdx a 3)) =
          (Complex.I * pauliMulPhase (pauliMulIdx a 3) 3, pauliSite 1 a + pauliSite 2 3) := by
        unfold conjDBond
        have h12 : (1 : ℤ) + 1 = 2 := by omega
        have hne : (isInPlane (pauliSite 1 (pauliMulIdx a 3) 1) !=
            isInPlane (pauliSite 1 (pauliMulIdx a 3) 2)) = true := by
          simp only [pauliSite_apply_same, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1)]
          rcases ha with rfl | rfl <;> rfl
        simp only [h12, hne, ite_true, pauliStringMul_pauliSite_right]
        apply Prod.ext
        · rcases ha with rfl | rfl <;>
            simp [pauliStringMul_snd_apply, pauliSite_apply_same, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1),
              pauliMulPhase, pauliMulIdx]
        · ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
          by_cases hk1 : k = 1
          · subst hk1; rcases ha with rfl | rfl <;> simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 2), pauliMulIdx]
          · by_cases hk2 : k = 2
            · subst hk2; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulIdx]
            · simp [pauliSite_apply_ne hk1, pauliSite_apply_ne hk2, pauliMulIdx]
      rw [hb1]
      apply Prod.ext
      · rcases ha with rfl | rfl <;> simp [pauliMulPhase, pauliMulIdx]
      · rfl
    rw [hpair]
    have hmulR : localMul (pauliOp 1 a) (pauliOp 2 3) =
        Finsupp.single (pauliSite 1 a + pauliSite 2 3) 1 := by
      simp only [pauliOp, localMul_single_single, pauliStringMul_pauliSite_right,
        pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulPhase, one_mul]
      congr 1; ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
      by_cases hk : k = 2
      · subst hk; simp [pauliSite_apply_same, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulIdx_zero_left]
      · simp [pauliSite_apply_ne hk, pauliMulIdx_zero_right]
    rw [hmulR]; ext q; simp [Finsupp.single_apply]
  simp only [eOp, localMul_add_right, localMul_smul_right, conjD_add, conjD_smul,
    hterm 2 (Or.inr rfl), hterm 1 (Or.inl rfl), localMul_add_left, localMul_smul_left,
    smul_neg, neg_add]

lemma conjD_localMul_pauliOp_Z_0_right (j : ℤ) (A : LocalOpInf) :
    conjD (localMul A (pauliOp j 3)) = localMul (conjD A) (pauliOp j 3) :=
  conjD_localMul_pauliOp_Z_right j A


end ThmNoIntegInf
end StrongETHCircuits.NoLocalCons
