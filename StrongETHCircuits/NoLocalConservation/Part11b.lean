import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part11a

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section ThmNoIntegInf


lemma thm_nointeg_mul3_single (r_end : ℤ) (h0r : (0 : ℤ) ≠ r_end)
    (p : PauliStringInf) (a₀ ar : Fin 4)
    (hps : ∀ k, p k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1) :
    localMul (localMul (pauliOp 0 a₀) (Finsupp.single p 1)) (pauliOp r_end ar) =
      Finsupp.single (pauliSite 0 a₀ + p + pauliSite r_end ar) 1 := by
  have hp0 : p 0 = 0 := by by_contra h; have := hps 0 h; omega
  have hpr : p r_end = 0 := by by_contra h; have := hps r_end h; omega
  have h1 : localMul (pauliOp 0 a₀) (Finsupp.single p 1) = Finsupp.single (pauliSite 0 a₀ + p) 1 := by
    simp only [pauliOp, localMul_single_single, pauliStringMul_pauliSite_left, hp0, pauliMulPhase, one_mul]
    congr 1; ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
    by_cases hk0 : k = 0
    · subst hk0; simp [hp0, pauliSite_apply_same, pauliMulIdx_zero_right]
    · simp [pauliSite_apply_ne hk0, pauliMulIdx_zero_left]
  rw [h1]
  simp only [pauliOp, localMul_single_single, pauliStringMul_pauliSite_right,
    Finsupp.add_apply, pauliSite_apply_ne h0r.symm, hpr, zero_add, pauliMulPhase, one_mul]
  congr 1; ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
  by_cases hkr : k = r_end
  · subst hkr; simp [pauliSite_apply_same, pauliSite_apply_ne h0r.symm, hpr, pauliMulIdx_zero_left]
  · simp [pauliSite_apply_ne hkr, pauliMulIdx_zero_right]

set_option maxHeartbeats 1000000 in
open scoped Classical in
lemma thm_nointeg_uv_decomp (b h : ℝ)
    (hs : Real.sin (2 * b) ≠ 0)
    (W0 : ℕ) (hW0_ge2 : 2 ≤ W0)
    (QW : LocalOpInf)
    (hQW_ends : ∀ p ∈ QW.support, p 0 ≠ 0 ∧ p ((W0 : ℤ) - 1) ≠ 0 ∧ SupportInInterval (Finsupp.single p 1) 0 ((W0 : ℤ) - 1))
    (hconjM_edge : ∀ r ∈ (conjM b h QW).support, isInPlane (r 0) = false ∨ isInPlane (r ((W0 : ℤ) - 1)) = false)
    (hQW_edge : ∀ p ∈ QW.support, isInPlane (p 0) = false ∨ isInPlane (p ((W0 : ℤ) - 1)) = false) :
    ∃ A B : LocalOpInf,
      SupportInInterval A 1 (((W0 : ℤ) - 1) - 1) ∧
      SupportInInterval B 1 (((W0 : ℤ) - 1) - 1) ∧
      QW = localMul (localMul (uOp b 0) A) (pauliOp ((W0 : ℤ) - 1) 3) +
           localMul (localMul (pauliOp 0 3) B) (uOp b ((W0 : ℤ) - 1)) := by
  let r_end : ℤ := (W0 : ℤ) - 1
  have hQW_ends : ∀ p ∈ QW.support, p 0 ≠ 0 ∧ p r_end ≠ 0 ∧ SupportInInterval (Finsupp.single p 1) 0 r_end := hQW_ends
  have hconjM_edge : ∀ r ∈ (conjM b h QW).support, isInPlane (r 0) = false ∨ isInPlane (r r_end) = false := hconjM_edge
  have hQW_edge : ∀ p ∈ QW.support, isInPlane (p 0) = false ∨ isInPlane (p r_end) = false := hQW_edge
  -- W0 ≥ 2: decompose QW = u_0 A Z_{r_end} + Z_0 B u_{r_end} via the 3×3 boundary block matrix
  have h0r : (0 : ℤ) ≠ r_end := by omega
  let stripEnds (p : PauliStringInf) : PauliStringInf :=
    p - pauliSite 0 (p 0) - pauliSite r_end (p r_end)
  have hstrip_supp : ∀ p ∈ QW.support, ∀ k, stripEnds p k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1 := by
    intro p hp k hk
    have hps := (hQW_ends p hp).2.2 p (by simp)
    by_cases hk0 : k = 0
    · subst hk0; simp [stripEnds, pauliSite_apply_same, pauliSite_apply_ne h0r] at hk
    · by_cases hkr : k = r_end
      · subst hkr; simp [stripEnds, pauliSite_apply_same, pauliSite_apply_ne h0r.symm] at hk
      · have hval : stripEnds p k = p k := by
          simp [stripEnds, pauliSite_apply_ne hk0, pauliSite_apply_ne hkr]
        rw [hval] at hk
        have := hps k hk; omega
  let blk (a₀ ar : Fin 4) : LocalOpInf :=
    (filterOp (fun p => p 0 = a₀ ∧ p r_end = ar) QW).sum fun p c => Finsupp.single (stripEnds p) c
  have hblk_apply : ∀ (a₀ ar : Fin 4) (r : PauliStringInf),
      (∀ k, r k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1) →
      blk a₀ ar r = QW (pauliSite 0 a₀ + r + pauliSite r_end ar) := by
    intro a₀ ar r hrs
    have hr0 : r 0 = 0 := by by_contra h; have := hrs 0 h; omega
    have hrr : r r_end = 0 := by by_contra h; have := hrs r_end h; omega
    let p₀ := pauliSite 0 a₀ + r + pauliSite r_end ar
    have hp₀_0 : p₀ 0 = a₀ := by simp [p₀, pauliSite_apply_same, pauliSite_apply_ne h0r, hr0]
    have hp₀_r : p₀ r_end = ar := by simp [p₀, pauliSite_apply_same, pauliSite_apply_ne h0r.symm, hrr]
    have hstrip_p₀ : stripEnds p₀ = r := by
      ext k; simp only [stripEnds, p₀, hp₀_0, hp₀_r, Finsupp.sub_apply, Finsupp.add_apply]
      by_cases hk0 : k = 0
      · subst hk0; simp [pauliSite_apply_same, pauliSite_apply_ne h0r, hr0]
      · by_cases hkr : k = r_end
        · subst hkr; simp [pauliSite_apply_same, pauliSite_apply_ne h0r.symm, hrr]
        · simp [pauliSite_apply_ne hk0, pauliSite_apply_ne hkr]
    let F := filterOp (fun p => p 0 = a₀ ∧ p r_end = ar) QW
    have hdef : blk a₀ ar r = ∑ p ∈ F.support, if stripEnds p = r then F p else 0 := by
      simp [blk, F, Finsupp.sum, Finset.sum_apply', Finsupp.single_apply]
    rw [hdef]
    by_cases hmem : p₀ ∈ F.support
    · rw [Finset.sum_eq_single p₀]
      · simp only [hstrip_p₀, ite_true, F, filterOp_apply, hp₀_0, hp₀_r, and_self]; rfl
      · intro p hp hne
        split_ifs with heq
        · have hFp := Finsupp.mem_support_iff.mp hp
          simp only [F, filterOp_apply] at hFp
          have hcond : p 0 = a₀ ∧ p r_end = ar := by
            split_ifs at hFp with hc'
            · exact hc'
            · exact absurd rfl hFp
          have : p = p₀ := by
            ext k
            have hk' := congrArg (fun f => f k) heq
            simp only [stripEnds, Finsupp.sub_apply, hcond.1, hcond.2] at hk'
            simp only [p₀, Finsupp.add_apply]
            by_cases hk0 : k = 0
            · subst hk0; simp [hcond.1, pauliSite_apply_same, pauliSite_apply_ne h0r, hr0]
            · by_cases hkr : k = r_end
              · subst hkr; simp [hcond.2, pauliSite_apply_same, pauliSite_apply_ne h0r.symm, hrr]
              · simp [pauliSite_apply_ne hk0, pauliSite_apply_ne hkr] at hk' ⊢; exact congrArg Fin.val hk'
          exact absurd this hne
        · rfl
      · intro habs; exact absurd hmem habs
    · have hF0 : F p₀ = 0 := Finsupp.notMem_support_iff.mp hmem
      have hQ0' : QW p₀ = 0 := by simpa [F, filterOp_apply, hp₀_0, hp₀_r] using hF0
      rw [hQ0']; apply Finset.sum_eq_zero; intro p hp
      split_ifs with heq
      · have hFp := Finsupp.mem_support_iff.mp hp
        simp only [F, filterOp_apply] at hFp
        have hcond : p 0 = a₀ ∧ p r_end = ar := by
          split_ifs at hFp with hc'
          · exact hc'
          · exact absurd rfl hFp
        have : p = p₀ := by
          ext k
          have hk' := congrArg (fun f => f k) heq
          simp only [stripEnds, Finsupp.sub_apply, hcond.1, hcond.2] at hk'
          simp only [p₀, Finsupp.add_apply]
          by_cases hk0 : k = 0
          · subst hk0; simp [hcond.1, pauliSite_apply_same, pauliSite_apply_ne h0r, hr0]
          · by_cases hkr : k = r_end
            · subst hkr; simp [hcond.2, pauliSite_apply_same, pauliSite_apply_ne h0r.symm, hrr]
            · simp [pauliSite_apply_ne hk0, pauliSite_apply_ne hkr] at hk' ⊢; exact congrArg Fin.val hk'
        exact absurd (this ▸ hp) hmem
      · rfl
  have hblk_supp : ∀ a₀ ar : Fin 4, SupportInInterval (blk a₀ ar) 1 (r_end - 1) := by
    intro a₀ ar r hr k hk
    have hne := Finsupp.mem_support_iff.mp hr
    by_contra hnot
    apply hne
    have hdef : blk a₀ ar r = ∑ p ∈ (filterOp (fun p => p 0 = a₀ ∧ p r_end = ar) QW).support,
        if stripEnds p = r then (filterOp (fun p => p 0 = a₀ ∧ p r_end = ar) QW) p else 0 := by
      simp [blk, Finsupp.sum, Finset.sum_apply', Finsupp.single_apply]
    rw [hdef]
    apply Finset.sum_eq_zero; intro p hp
    split_ifs with heq
    · subst heq
      have hpQ : p ∈ QW.support := by
        have := Finsupp.mem_support_iff.mp hp; simp only [filterOp_apply] at this
        split_ifs at this
        · exact Finsupp.mem_support_iff.mpr this
        · exact absurd rfl this
      exact absurd (hstrip_supp p hpQ k hk) hnot
    · rfl
  -- Direct extraction of the 3×3 boundary matrix entries of QW:
  -- Using hQW_edge: blk 1 1 = blk 1 2 = blk 2 1 = blk 2 2 = 0
  have hQW_blk_zero : ∀ a₀ ar : Fin 4, isInPlane a₀ = true → isInPlane ar = true → blk a₀ ar = 0 := by
    intro a₀ ar ha0 har
    ext r; simp only [Finsupp.zero_apply]
    by_cases hrs : ∀ k, r k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1
    · rw [hblk_apply a₀ ar r hrs]
      by_contra hne
      have hr0 : r 0 = 0 := by by_contra h; have := hrs 0 h; omega
      have hrr : r r_end = 0 := by by_contra h; have := hrs r_end h; omega
      have hpm : pauliSite 0 a₀ + r + pauliSite r_end ar ∈ QW.support := Finsupp.mem_support_iff.mpr hne
      have he := hQW_edge _ hpm
      simp only [Finsupp.add_apply, pauliSite_apply_same, pauliSite_apply_ne h0r,
        pauliSite_apply_ne h0r.symm, hr0, hrr, add_zero, zero_add] at he
      rcases he with h | h <;> simp [ha0, har] at h
    · push Not at hrs; obtain ⟨k, hk, hkn⟩ := hrs
      exact Finsupp.notMem_support_iff.mp (fun hm => by have := hblk_supp a₀ ar r hm k hk; omega)
  -- Define A and B directly from the (Y, Z) and (Z, Y) blocks:
  -- Since u_0 = c Z_0 - s Y_0 and u_r = c Z_r - s Y_r,
  --   A = -(1/s) blk 2 3,   B = -(1/s) blk 3 2
  let A : LocalOpInf := (-(1 / (Real.sin (2 * b) : ℂ))) • blk 2 3
  let B : LocalOpInf := (-(1 / (Real.sin (2 * b) : ℂ))) • blk 3 2
  have hA_supp : SupportInInterval A 1 (r_end - 1) := by
    intro r hr k hk
    have hrm : r ∈ (blk 2 3).support := Finsupp.mem_support_iff.mpr (fun h0 =>
      Finsupp.mem_support_iff.mp hr (by simp [A, h0]))
    exact hblk_supp 2 3 r hrm k hk
  have hB_supp : SupportInInterval B 1 (r_end - 1) := by
    intro r hr k hk
    have hrm : r ∈ (blk 3 2).support := Finsupp.mem_support_iff.mpr (fun h0 =>
      Finsupp.mem_support_iff.mp hr (by simp [B, h0]))
    exact hblk_supp 3 2 r hrm k hk
  -- From hconjM_edge, apply the orthogonal basis (X, v, u) on each end:
  -- Helper: compute conjM b h (QW) at a string with fixed interior r (supported in [1, r_end-1])
  -- and boundary (a₀, ar) ∈ {1,2}×{1,2}. Since conjM b h acts site-by-site,
  -- for any s supported on [1, r_end-1]:
  --   coeff of (a₀, s, ar) in conjM b h QW =
  --     ∑_{x,y ∈ {1,2,3}} m_{a₀,x} * m_{ar,y} * (conjM b h (blk x y)) s = 0
  have hM_blk_zero : ∀ (s : PauliStringInf), (∀ k, s k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1) →
      ∀ (a₀ ar : Fin 4), isInPlane a₀ = true → isInPlane ar = true →
      conjM b h QW (pauliSite 0 a₀ + s + pauliSite r_end ar) = 0 := by
    intro s hss a₀ ar ha0 har
    by_contra hne
    have hsm : pauliSite 0 a₀ + s + pauliSite r_end ar ∈ (conjM b h QW).support :=
      Finsupp.mem_support_iff.mpr hne
    have hs0 : s 0 = 0 := by by_contra h; have := hss 0 h; omega
    have hsr : s r_end = 0 := by by_contra h; have := hss r_end h; omega
    have he := hconjM_edge _ hsm
    simp only [Finsupp.add_apply, pauliSite_apply_same, pauliSite_apply_ne h0r,
      pauliSite_apply_ne h0r.symm, hs0, hsr, add_zero, zero_add] at he
    rcases he with h | h <;> simp [ha0, har] at h
  -- Helper: multiplying site 0, interior, and site r_end for any single string
  have hmul3_single : ∀ (p : PauliStringInf) (a₀ ar : Fin 4),
      (∀ k, p k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1) →
      localMul (localMul (pauliOp 0 a₀) (Finsupp.single p 1)) (pauliOp r_end ar) =
        Finsupp.single (pauliSite 0 a₀ + p + pauliSite r_end ar) 1 := by
    intro p a₀ ar hps
    have hp0 : p 0 = 0 := by by_contra h; have := hps 0 h; omega
    have hpr : p r_end = 0 := by by_contra h; have := hps r_end h; omega
    have h1 : localMul (pauliOp 0 a₀) (Finsupp.single p 1) = Finsupp.single (pauliSite 0 a₀ + p) 1 := by
      simp only [pauliOp, localMul_single_single, pauliStringMul_pauliSite_left, hp0, pauliMulPhase, one_mul]
      congr 1; ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
      by_cases hk0 : k = 0
      · subst hk0; simp [hp0, pauliSite_apply_same, pauliMulIdx_zero_right]
      · simp [pauliSite_apply_ne hk0, pauliMulIdx_zero_left]
    rw [h1]
    simp only [pauliOp, localMul_single_single, pauliStringMul_pauliSite_right,
      Finsupp.add_apply, pauliSite_apply_ne h0r.symm, hpr, zero_add, pauliMulPhase, one_mul]
    congr 1; ext k; simp only [pauliStringMul_snd_apply, Finsupp.add_apply]
    by_cases hkr : k = r_end
    · subst hkr; simp [pauliSite_apply_same, pauliSite_apply_ne h0r.symm, hpr, pauliMulIdx_zero_left]
    · simp [pauliSite_apply_ne hkr, pauliMulIdx_zero_right]
  have hmul3_sum : ∀ (a₀ ar : Fin 4) (X : LocalOpInf) (s : PauliStringInf),
      SupportInInterval X 1 (r_end - 1) →
      (∀ k, s k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1) →
      localMul (localMul (pauliOp 0 a₀) X) (pauliOp r_end ar)
        (pauliSite 0 a₀ + s + pauliSite r_end ar) = X s := by
    intro a₀ ar X s hXs hss
    have hXsum : X = ∑ p ∈ X.support, X p • Finsupp.single p 1 := by
      ext q; simp [Finset.sum_apply', Finsupp.single_apply]
    conv_lhs => rw [hXsum]
    have hlin : ∀ (S : Finset PauliStringInf) (f : PauliStringInf → LocalOpInf),
        localMul (localMul (pauliOp 0 a₀) (∑ p ∈ S, f p)) (pauliOp r_end ar) =
          ∑ p ∈ S, localMul (localMul (pauliOp 0 a₀) (f p)) (pauliOp r_end ar) := by
      intro S f; induction S using Finset.cons_induction with
      | empty => simp [localMul_zero_left, localMul_zero_right]
      | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, localMul_add_right, localMul_add_left, ih]
    rw [hlin, Finset.sum_apply']
    have hterm : ∀ p ∈ X.support,
        localMul (localMul (pauliOp 0 a₀) (X p • Finsupp.single p 1)) (pauliOp r_end ar)
          (pauliSite 0 a₀ + s + pauliSite r_end ar) = if p = s then X p else 0 := fun p hp => by
      rw [localMul_smul_right, localMul_smul_left, Finsupp.smul_apply, smul_eq_mul,
          hmul3_single p a₀ ar (hXs p hp), Finsupp.single_apply]
      have hiff : pauliSite 0 a₀ + p + pauliSite r_end ar = pauliSite 0 a₀ + s + pauliSite r_end ar ↔ p = s := by
        constructor
        · intro h'; ext k; have := congrArg (fun f => f k) h'
          simp only [Finsupp.add_apply] at this; exact congrArg Fin.val (add_left_cancel (a := pauliSite 0 a₀ k) (add_right_cancel this))
        · intro h'; rw [h']
      simp [hiff]
    rw [Finset.sum_congr rfl hterm]
    by_cases hs : s ∈ X.support
    · simp [hs]
    · simp [hs, Finsupp.notMem_support_iff.mp hs]
  have hmul3_ne : ∀ (a₀ a₀' ar ar' : Fin 4) (X : LocalOpInf) (s : PauliStringInf),
      SupportInInterval X 1 (r_end - 1) →
      (∀ k, s k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1) →
      (a₀ ≠ a₀' ∨ ar ≠ ar') →
      localMul (localMul (pauliOp 0 a₀) X) (pauliOp r_end ar)
        (pauliSite 0 a₀' + s + pauliSite r_end ar') = 0 := by
    intro a₀ a₀' ar ar' X s hXs hss hne
    have hXsum : X = ∑ p ∈ X.support, X p • Finsupp.single p 1 := by
      ext q; simp [Finset.sum_apply', Finsupp.single_apply]
    rw [hXsum]
    have hlin : ∀ (S : Finset PauliStringInf) (f : PauliStringInf → LocalOpInf),
        localMul (localMul (pauliOp 0 a₀) (∑ p ∈ S, f p)) (pauliOp r_end ar) =
          ∑ p ∈ S, localMul (localMul (pauliOp 0 a₀) (f p)) (pauliOp r_end ar) := by
      intro S f; induction S using Finset.cons_induction with
      | empty => simp [localMul_zero_left, localMul_zero_right]
      | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, localMul_add_right, localMul_add_left, ih]
    rw [hlin, Finset.sum_apply']; apply Finset.sum_eq_zero; intro p hp
    rw [localMul_smul_right, localMul_smul_left, Finsupp.smul_apply, smul_eq_mul,
        hmul3_single p a₀ ar (hXs p hp), Finsupp.single_apply]
    have hne' : pauliSite 0 a₀ + p + pauliSite r_end ar ≠ pauliSite 0 a₀' + s + pauliSite r_end ar' := by
      intro heq
      have hp0 : p 0 = 0 := by by_contra h; have := hXs p hp 0 h; omega
      have hpr : p r_end = 0 := by by_contra h; have := hXs p hp r_end h; omega
      have hs0 : s 0 = 0 := by by_contra h; have := hss 0 h; omega
      have hsr : s r_end = 0 := by by_contra h; have := hss r_end h; omega
      rcases hne with h1 | h2
      · have := congrArg (fun f => f 0) heq
        simp [pauliSite_apply_same, pauliSite_apply_ne h0r, hp0, hs0] at this; exact h1 this
      · have := congrArg (fun f => f r_end) heq
        simp [pauliSite_apply_same, pauliSite_apply_ne h0r.symm, hpr, hsr] at this; exact h2 this
    simp [hne']
  -- Full reconstruction of QW from its 5 surviving blocks: (1,3), (2,3), (3,1), (3,2), (3,3)
  have hQW_5 : QW =
      localMul (localMul (pauliOp 0 1) (blk 1 3)) (pauliOp r_end 3) +
      localMul (localMul (pauliOp 0 2) (blk 2 3)) (pauliOp r_end 3) +
      localMul (localMul (pauliOp 0 3) (blk 3 1)) (pauliOp r_end 1) +
      localMul (localMul (pauliOp 0 3) (blk 3 2)) (pauliOp r_end 2) +
      localMul (localMul (pauliOp 0 3) (blk 3 3)) (pauliOp r_end 3) := by
    ext q
    simp only [Finsupp.add_apply]
    by_cases hq : q ∈ QW.support
    · have h0_ne : q 0 ≠ 0 := (hQW_ends q hq).1
      have hr_ne : q r_end ≠ 0 := (hQW_ends q hq).2.1
      have hqe := hQW_edge q hq
      let s := stripEnds q
      have hss : ∀ k, s k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1 := hstrip_supp q hq
      have hq_eq : q = pauliSite 0 (q 0) + s + pauliSite r_end (q r_end) := by
        ext k; simp only [s, stripEnds, Finsupp.add_apply, Finsupp.sub_apply]
        by_cases hk0 : k = 0
        · subst hk0; simp [pauliSite_apply_same, pauliSite_apply_ne h0r]
        · by_cases hkr : k = r_end
          · subst hkr; simp [pauliSite_apply_same, pauliSite_apply_ne h0r.symm]
          · simp [pauliSite_apply_ne hk0, pauliSite_apply_ne hkr]
      rw [hq_eq]
      have hcase : (q 0 = 1 ∧ q r_end = 3) ∨ (q 0 = 2 ∧ q r_end = 3) ∨
                   (q 0 = 3 ∧ q r_end = 1) ∨ (q 0 = 3 ∧ q r_end = 2) ∨ (q 0 = 3 ∧ q r_end = 3) := by
        generalize hx : q 0 = x at h0_ne hqe
        generalize hy : q r_end = y at hr_ne hqe
        fin_cases x <;> fin_cases y <;> simp [isInPlane] at h0_ne hr_ne hqe ⊢
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1, h2]
      · rw [hmul3_sum 1 3 (blk 1 3) s (hblk_supp 1 3) hss,
            hmul3_ne 2 1 3 3 (blk 2 3) s (hblk_supp 2 3) hss (Or.inl (by decide)),
            hmul3_ne 3 1 1 3 (blk 3 1) s (hblk_supp 3 1) hss (Or.inl (by decide)),
            hmul3_ne 3 1 2 3 (blk 3 2) s (hblk_supp 3 2) hss (Or.inl (by decide)),
            hmul3_ne 3 1 3 3 (blk 3 3) s (hblk_supp 3 3) hss (Or.inl (by decide)),
            hblk_apply 1 3 s hss]; ring
      · rw [hmul3_ne 1 2 3 3 (blk 1 3) s (hblk_supp 1 3) hss (Or.inl (by decide)),
            hmul3_sum 2 3 (blk 2 3) s (hblk_supp 2 3) hss,
            hmul3_ne 3 2 1 3 (blk 3 1) s (hblk_supp 3 1) hss (Or.inl (by decide)),
            hmul3_ne 3 2 2 3 (blk 3 2) s (hblk_supp 3 2) hss (Or.inl (by decide)),
            hmul3_ne 3 2 3 3 (blk 3 3) s (hblk_supp 3 3) hss (Or.inl (by decide)),
            hblk_apply 2 3 s hss]; ring
      · rw [hmul3_ne 1 3 3 1 (blk 1 3) s (hblk_supp 1 3) hss (Or.inl (by decide)),
            hmul3_ne 2 3 3 1 (blk 2 3) s (hblk_supp 2 3) hss (Or.inl (by decide)),
            hmul3_sum 3 1 (blk 3 1) s (hblk_supp 3 1) hss,
            hmul3_ne 3 3 2 1 (blk 3 2) s (hblk_supp 3 2) hss (Or.inr (by decide)),
            hmul3_ne 3 3 3 1 (blk 3 3) s (hblk_supp 3 3) hss (Or.inr (by decide)),
            hblk_apply 3 1 s hss]; ring
      · rw [hmul3_ne 1 3 3 2 (blk 1 3) s (hblk_supp 1 3) hss (Or.inl (by decide)),
            hmul3_ne 2 3 3 2 (blk 2 3) s (hblk_supp 2 3) hss (Or.inl (by decide)),
            hmul3_ne 3 3 1 2 (blk 3 1) s (hblk_supp 3 1) hss (Or.inr (by decide)),
            hmul3_sum 3 2 (blk 3 2) s (hblk_supp 3 2) hss,
            hmul3_ne 3 3 3 2 (blk 3 3) s (hblk_supp 3 3) hss (Or.inr (by decide)),
            hblk_apply 3 2 s hss]; ring
      · rw [hmul3_ne 1 3 3 3 (blk 1 3) s (hblk_supp 1 3) hss (Or.inl (by decide)),
            hmul3_ne 2 3 3 3 (blk 2 3) s (hblk_supp 2 3) hss (Or.inl (by decide)),
            hmul3_ne 3 3 1 3 (blk 3 1) s (hblk_supp 3 1) hss (Or.inr (by decide)),
            hmul3_ne 3 3 2 3 (blk 3 2) s (hblk_supp 3 2) hss (Or.inr (by decide)),
            hmul3_sum 3 3 (blk 3 3) s (hblk_supp 3 3) hss,
            hblk_apply 3 3 s hss]; ring
    · have hq0 : QW q = 0 := Finsupp.notMem_support_iff.mp hq
      rw [hq0]
      have hzero : ∀ a₀ ar : Fin 4,
          localMul (localMul (pauliOp 0 a₀) (blk a₀ ar)) (pauliOp r_end ar) q = 0 := fun a₀ ar => by
        by_cases hcond : q 0 = a₀ ∧ q r_end = ar
        · let s := stripEnds q
          have hq_eq : q = pauliSite 0 a₀ + s + pauliSite r_end ar := by
            ext k; simp only [s, stripEnds, hcond.1, hcond.2, Finsupp.add_apply, Finsupp.sub_apply]
            by_cases hk0 : k = 0
            · subst hk0; simp [pauliSite_apply_same, pauliSite_apply_ne h0r]
            · by_cases hkr : k = r_end
              · subst hkr; simp [pauliSite_apply_same, pauliSite_apply_ne h0r.symm]
              · simp [pauliSite_apply_ne hk0, pauliSite_apply_ne hkr]
          by_cases hss : ∀ k, s k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1
          · rw [hq_eq, hmul3_sum a₀ ar (blk a₀ ar) s (hblk_supp a₀ ar) hss, hblk_apply a₀ ar s hss, ← hq_eq, hq0]
          · push Not at hss; obtain ⟨k, hk, hkn⟩ := hss
            have hXsum : blk a₀ ar = ∑ p ∈ (blk a₀ ar).support, (blk a₀ ar) p • Finsupp.single p 1 := by
              ext r; simp [Finset.sum_apply', Finsupp.single_apply]
            rw [hXsum]
            have hlin : ∀ (S : Finset PauliStringInf) (f : PauliStringInf → LocalOpInf),
                localMul (localMul (pauliOp 0 a₀) (∑ p ∈ S, f p)) (pauliOp r_end ar) =
                  ∑ p ∈ S, localMul (localMul (pauliOp 0 a₀) (f p)) (pauliOp r_end ar) := by
              intro S f; induction S using Finset.cons_induction with
              | empty => simp [localMul_zero_left, localMul_zero_right]
              | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, localMul_add_right, localMul_add_left, ih]
            rw [hlin, Finset.sum_apply']; apply Finset.sum_eq_zero; intro p hp
            rw [localMul_smul_right, localMul_smul_left, Finsupp.smul_apply, smul_eq_mul,
                hmul3_single p a₀ ar (hblk_supp a₀ ar p hp), Finsupp.single_apply]
            have hne' : pauliSite 0 a₀ + p + pauliSite r_end ar ≠ q := fun heq => by
              have hpk := congrArg (fun f => f k) heq
              have hsk : s k = p k := by
                simp only [s, stripEnds, hcond.1, hcond.2, Finsupp.sub_apply]
                simp only [Finsupp.add_apply] at hpk
                by_cases hk0 : k = 0
                · subst hk0
                  have hp0 : p 0 = 0 := by by_contra h; have := hblk_supp a₀ ar p hp 0 h; omega
                  exact absurd (by simp [s, stripEnds, pauliSite_apply_same, pauliSite_apply_ne h0r]) hk
                · by_cases hkr : k = r_end
                  · subst hkr
                    have hpr : p r_end = 0 := by by_contra h; have := hblk_supp a₀ ar p hp r_end h; omega
                    exact absurd (by simp [s, stripEnds, pauliSite_apply_same, pauliSite_apply_ne h0r.symm]) hk
                  · simp [pauliSite_apply_ne hk0, pauliSite_apply_ne hkr] at hpk ⊢; exact hpk.symm
              have := hblk_supp a₀ ar p hp k (by rwa [← hsk]); omega
            simp [hne']
        · have hXsum : blk a₀ ar = ∑ p ∈ (blk a₀ ar).support, (blk a₀ ar) p • Finsupp.single p 1 := by
            ext r; simp [Finset.sum_apply', Finsupp.single_apply]
          rw [hXsum]
          have hlin : ∀ (S : Finset PauliStringInf) (f : PauliStringInf → LocalOpInf),
              localMul (localMul (pauliOp 0 a₀) (∑ p ∈ S, f p)) (pauliOp r_end ar) =
                ∑ p ∈ S, localMul (localMul (pauliOp 0 a₀) (f p)) (pauliOp r_end ar) := by
            intro S f; induction S using Finset.cons_induction with
            | empty => simp [localMul_zero_left, localMul_zero_right]
            | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, localMul_add_right, localMul_add_left, ih]
          rw [hlin, Finset.sum_apply']; apply Finset.sum_eq_zero; intro p hp
          rw [localMul_smul_right, localMul_smul_left, Finsupp.smul_apply, smul_eq_mul,
              hmul3_single p a₀ ar (hblk_supp a₀ ar p hp), Finsupp.single_apply]
          have hne' : pauliSite 0 a₀ + p + pauliSite r_end ar ≠ q := fun heq => by
            apply hcond; constructor
            · have := congrArg (fun f => f 0) heq
              have hp0 : p 0 = 0 := by by_contra h; have := hblk_supp a₀ ar p hp 0 h; omega
              simp [pauliSite_apply_same, pauliSite_apply_ne h0r, hp0] at this; exact this.symm
            · have := congrArg (fun f => f r_end) heq
              have hpr : p r_end = 0 := by by_contra h; have := hblk_supp a₀ ar p hp r_end h; omega
              simp [pauliSite_apply_same, pauliSite_apply_ne h0r.symm, hpr] at this; exact this.symm
          simp [hne']
      simp [hzero]
  -- Apply conjM b h to hQW_5 and read off the 4 in-plane boundary equations:
  --   blk 1 3 = 0, blk 3 1 = 0, and s * blk 3 3 = -c * (blk 2 3 + blk 3 2)
  have hM_mul3 : ∀ (a₀ ar : Fin 4) (X : LocalOpInf),
      SupportInInterval X 1 (r_end - 1) →
      conjM b h (localMul (localMul (pauliOp 0 a₀) X) (pauliOp r_end ar)) =
        localMul (localMul (conjM b h (pauliOp 0 a₀)) (conjM b h X)) (conjM b h (pauliOp r_end ar)) := by
    intro a₀ ar X _; rw [conjM_localMul, conjM_localMul]
  have hM_e_coeff : ∀ (j : ℤ) (a : Fin 4),
      eOp h j (pauliSite j a) =
        if a = 1 then (Real.sin (2 * h) : ℂ) else if a = 2 then (Real.cos (2 * h) : ℂ) else 0 := by
    intro j a; simp only [eOp, pauliOp, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    have h12 : pauliSite j 1 ≠ pauliSite j 2 := fun h' => by
      have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this
    have h01 : pauliSite j 0 ≠ pauliSite j 1 := fun h' => by
      have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this
    have h02 : pauliSite j 0 ≠ pauliSite j 2 := fun h' => by
      have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this
    have h31 : pauliSite j 3 ≠ pauliSite j 1 := fun h' => by
      have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this
    have h32 : pauliSite j 3 ≠ pauliSite j 2 := fun h' => by
      have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this
    fin_cases a <;> simp [h12, h12.symm, h01.symm, h02.symm, h31.symm, h32.symm]
  -- Extract the four linear relations from hM_blk_zero by taking orthogonal combinations of (e, e')
  have hM_eq_zero_inplane :
      ∀ (s : PauliStringInf), (∀ k, s k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1) →
        conjM b h (blk 1 3) s = 0 ∧
        conjM b h (blk 3 1) s = 0 ∧
        (Real.sin (2 * b) : ℂ) * conjM b h (blk 3 3) s =
          -(Real.cos (2 * b) : ℂ) * (conjM b h (blk 2 3) s + conjM b h (blk 3 2) s) := by
    intro s hss
    have hsn_ne : (Real.sin (2 * b) : ℂ) ≠ 0 := by exact_mod_cast hs
    have hc2s2 : (Real.cos (2 * h) : ℂ) ^ 2 + (Real.sin (2 * h) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (2 * h)
    have hpa : ∀ (x y a₀ ar : Fin 4) (X : LocalOpInf),
        x ∈ ({1, 2, 3} : Finset (Fin 4)) → y ∈ ({1, 2, 3} : Finset (Fin 4)) →
        a₀ ∈ ({1, 2, 3} : Finset (Fin 4)) → ar ∈ ({1, 2, 3} : Finset (Fin 4)) →
        SupportInInterval X 1 (r_end - 1) →
        localMul (localMul (conjM b h (pauliOp 0 x)) (conjM b h X)) (conjM b h (pauliOp r_end y))
          (pauliSite 0 a₀ + s + pauliSite r_end ar) =
        conjM b h (pauliOp 0 x) (pauliSite 0 a₀) * conjM b h (pauliOp r_end y) (pauliSite r_end ar) *
          conjM b h X s := by
      intro x y a₀ ar X hx hy ha0_m har_m hXs
      have hMX : SupportInInterval (conjM b h X) 1 (r_end - 1) := conjM_supportInInterval b h hXs
      have hexp : ∀ (j : ℤ) (z : Fin 4), z ∈ ({1, 2, 3} : Finset (Fin 4)) →
          conjM b h (pauliOp j z) =
            ∑ w ∈ ({1, 2, 3} : Finset (Fin 4)), conjM b h (pauliOp j z) (pauliSite j w) • pauliOp j w := by
        intro j z hz; ext q
        simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, pauliOp, Finsupp.single_apply]
        by_cases hqz : ∃ w ∈ ({1, 2, 3} : Finset (Fin 4)), q = pauliSite j w
        · obtain ⟨w, hw, rfl⟩ := hqz
          rw [Finset.sum_eq_single w]
          · simp
          · intro w' _ hne
            have : pauliSite j w' ≠ pauliSite j w := fun h' => hne (by
              have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this; exact this)
            simp [this]
          · intro habs; exact absurd hw habs
        · push Not at hqz
          have hsum0 : ∑ w ∈ ({1, 2, 3} : Finset (Fin 4)),
              conjM b h (Finsupp.single (pauliSite j z) 1) (pauliSite j w) * (if pauliSite j w = q then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro w hw; simp [Ne.symm (hqz w hw)]
          rw [hsum0]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          by_contra hne0
          rcases hz with rfl | rfl | rfl
          · rw [show Finsupp.single (pauliSite j 1) 1 = pauliOp j 1 from rfl, conjM_pauliOp_X] at hne0
            simp [pauliOp, Finsupp.sub_apply,
              Ne.symm (hqz 1 (by simp)), Ne.symm (hqz 2 (by simp))] at hne0
          · rw [show Finsupp.single (pauliSite j 2) 1 = pauliOp j 2 from rfl, conjM_pauliOp_Y] at hne0
            simp [pauliOp, Finsupp.add_apply, Finsupp.sub_apply,
              Ne.symm (hqz 1 (by simp)), Ne.symm (hqz 2 (by simp)), Ne.symm (hqz 3 (by simp))] at hne0
          · rw [show Finsupp.single (pauliSite j 3) 1 = pauliOp j 3 from rfl, conjM_pauliOp_Z] at hne0
            simp [eOp, pauliOp, Finsupp.add_apply,
              Ne.symm (hqz 1 (by simp)), Ne.symm (hqz 2 (by simp)), Ne.symm (hqz 3 (by simp))] at hne0
      conv_lhs => rw [hexp 0 x hx, hexp r_end y hy]
      have hlinL : ∀ (S : Finset (Fin 4)) (f : Fin 4 → LocalOpInf) (Y Z : LocalOpInf),
          localMul (localMul (∑ w ∈ S, f w) Y) Z = ∑ w ∈ S, localMul (localMul (f w) Y) Z := by
        intro S f Y Z; induction S using Finset.cons_induction with
        | empty => simp [localMul_zero_left]
        | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, localMul_add_left, localMul_add_left, ih]
      have hlinR : ∀ (S : Finset (Fin 4)) (f : Fin 4 → LocalOpInf) (Z : LocalOpInf),
          localMul Z (∑ w ∈ S, f w) = ∑ w ∈ S, localMul Z (f w) := by
        intro S f Z; induction S using Finset.cons_induction with
        | empty => simp [localMul_zero_right]
        | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, localMul_add_right, ih]
      rw [hlinL]; simp_rw [hlinR, Finset.sum_apply']
      have hterm : ∀ w₁ w₂ : Fin 4,
          localMul (localMul (conjM b h (pauliOp 0 x) (pauliSite 0 w₁) • pauliOp 0 w₁) (conjM b h X))
            (conjM b h (pauliOp r_end y) (pauliSite r_end w₂) • pauliOp r_end w₂)
            (pauliSite 0 a₀ + s + pauliSite r_end ar) =
          if w₁ = a₀ ∧ w₂ = ar then
            conjM b h (pauliOp 0 x) (pauliSite 0 a₀) * conjM b h (pauliOp r_end y) (pauliSite r_end ar) *
              conjM b h X s
          else 0 := fun w₁ w₂ => by
        rw [localMul_smul_left, localMul_smul_left, localMul_smul_right,
            Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
        by_cases h12 : w₁ = a₀ ∧ w₂ = ar
        · obtain ⟨h1, h2⟩ := h12; subst h1 h2
          rw [ite_eq_left ⟨rfl, rfl⟩, hmul3_sum w₁ w₂ (conjM b h X) s hMX hss]; ring
        · rw [ite_eq_right h12, hmul3_ne w₁ a₀ w₂ ar (conjM b h X) s hMX hss (not_and_or.mp h12)]; ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single ar]
        · rw [ite_eq_left ⟨rfl, rfl⟩]
        · intro w₂ _ hne; rw [ite_eq_right (fun h => hne h.2)]
        · intro habs; exact absurd har_m habs
      · intro w₁ _ hne; apply Finset.sum_eq_zero; intro w₂ _; rw [ite_eq_right (fun h => hne h.1)]
      · intro habs; exact absurd ha0_m habs
    have hcoeff_1 : ∀ (j : ℤ) (a : Fin 4), isInPlane a = true →
        conjM b h (pauliOp j 1) (pauliSite j a) =
          if a = 1 then (Real.cos (2 * h) : ℂ) else -(Real.sin (2 * h) : ℂ) := by
      intro j a ha; rw [conjM_pauliOp_X]
      have h12 : pauliSite j 1 ≠ pauliSite j 2 := fun h' => by
        have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this
      fin_cases a <;> simp [isInPlane] at ha <;> simp [pauliOp, Finsupp.sub_apply, h12, h12.symm]
    have hcoeff_2 : ∀ (j : ℤ) (a : Fin 4), isInPlane a = true →
        conjM b h (pauliOp j 2) (pauliSite j a) =
          (Real.cos (2 * b) : ℂ) * (if a = 1 then (Real.sin (2 * h) : ℂ) else (Real.cos (2 * h) : ℂ)) := by
      intro j a ha; rw [conjM_pauliOp_Y]
      have h12 : pauliSite j 1 ≠ pauliSite j 2 := fun h' => by
        have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this
      have h13 : pauliSite j 1 ≠ pauliSite j 3 := fun h' => by
        have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this
      have h23 : pauliSite j 2 ≠ pauliSite j 3 := fun h' => by
        have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this
      fin_cases a <;> simp [isInPlane] at ha <;>
        simp [pauliOp, Finsupp.add_apply, Finsupp.sub_apply,
          h12, h12.symm, h13, h23]
    have hcoeff_3 : ∀ (j : ℤ) (a : Fin 4), isInPlane a = true →
        conjM b h (pauliOp j 3) (pauliSite j a) =
          (Real.sin (2 * b) : ℂ) * (if a = 1 then (Real.sin (2 * h) : ℂ) else (Real.cos (2 * h) : ℂ)) := by
      intro j a ha; rw [conjM_pauliOp_Z]
      have h12 : pauliSite j 1 ≠ pauliSite j 2 := fun h' => by
        have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this
      have h13 : pauliSite j 1 ≠ pauliSite j 3 := fun h' => by
        have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this
      have h23 : pauliSite j 2 ≠ pauliSite j 3 := fun h' => by
        have := congrArg (fun f => f j) h'; simp [pauliSite_apply_same] at this
      fin_cases a <;> simp [isInPlane] at ha <;>
        simp [eOp, pauliOp, Finsupp.add_apply,
          h12, h12.symm, h13, h23]
    have hE : ∀ (a₀ ar : Fin 4), isInPlane a₀ = true → isInPlane ar = true →
        (if a₀ = 1 then (Real.cos (2 * h) : ℂ) else -(Real.sin (2 * h) : ℂ)) *
          ((Real.sin (2 * b) : ℂ) * (if ar = 1 then (Real.sin (2 * h) : ℂ) else (Real.cos (2 * h) : ℂ))) *
          conjM b h (blk 1 3) s +
        ((Real.cos (2 * b) : ℂ) * (if a₀ = 1 then (Real.sin (2 * h) : ℂ) else (Real.cos (2 * h) : ℂ))) *
          ((Real.sin (2 * b) : ℂ) * (if ar = 1 then (Real.sin (2 * h) : ℂ) else (Real.cos (2 * h) : ℂ))) *
          conjM b h (blk 2 3) s +
        ((Real.sin (2 * b) : ℂ) * (if a₀ = 1 then (Real.sin (2 * h) : ℂ) else (Real.cos (2 * h) : ℂ))) *
          (if ar = 1 then (Real.cos (2 * h) : ℂ) else -(Real.sin (2 * h) : ℂ)) *
          conjM b h (blk 3 1) s +
        ((Real.sin (2 * b) : ℂ) * (if a₀ = 1 then (Real.sin (2 * h) : ℂ) else (Real.cos (2 * h) : ℂ))) *
          ((Real.cos (2 * b) : ℂ) * (if ar = 1 then (Real.sin (2 * h) : ℂ) else (Real.cos (2 * h) : ℂ))) *
          conjM b h (blk 3 2) s +
        ((Real.sin (2 * b) : ℂ) * (if a₀ = 1 then (Real.sin (2 * h) : ℂ) else (Real.cos (2 * h) : ℂ))) *
          ((Real.sin (2 * b) : ℂ) * (if ar = 1 then (Real.sin (2 * h) : ℂ) else (Real.cos (2 * h) : ℂ))) *
          conjM b h (blk 3 3) s = 0 := by
      intro a₀ ar ha0 har
      have hz := hM_blk_zero s hss a₀ ar ha0 har
      rw [hQW_5, conjM_add, conjM_add, conjM_add, conjM_add,
          hM_mul3 1 3 (blk 1 3) (hblk_supp 1 3),
          hM_mul3 2 3 (blk 2 3) (hblk_supp 2 3),
          hM_mul3 3 1 (blk 3 1) (hblk_supp 3 1),
          hM_mul3 3 2 (blk 3 2) (hblk_supp 3 2),
          hM_mul3 3 3 (blk 3 3) (hblk_supp 3 3)] at hz
      simp only [Finsupp.add_apply] at hz
      have ha0_m : a₀ ∈ ({1, 2, 3} : Finset (Fin 4)) := by fin_cases a₀ <;> simp [isInPlane] at ha0 ⊢
      have har_m : ar ∈ ({1, 2, 3} : Finset (Fin 4)) := by fin_cases ar <;> simp [isInPlane] at har ⊢
      rw [hpa 1 3 a₀ ar _ (by simp) (by simp) ha0_m har_m (hblk_supp 1 3),
          hpa 2 3 a₀ ar _ (by simp) (by simp) ha0_m har_m (hblk_supp 2 3),
          hpa 3 1 a₀ ar _ (by simp) (by simp) ha0_m har_m (hblk_supp 3 1),
          hpa 3 2 a₀ ar _ (by simp) (by simp) ha0_m har_m (hblk_supp 3 2),
          hpa 3 3 a₀ ar _ (by simp) (by simp) ha0_m har_m (hblk_supp 3 3)] at hz
      rwa [hcoeff_1 0 a₀ ha0, hcoeff_2 0 a₀ ha0, hcoeff_3 0 a₀ ha0,
           hcoeff_1 r_end ar har, hcoeff_2 r_end ar har, hcoeff_3 r_end ar har] at hz
    have hE11 := hE 1 1 (by decide) (by decide)
    have hE12 := hE 1 2 (by decide) (by decide)
    have hE21 := hE 2 1 (by decide) (by decide)
    have hE22 := hE 2 2 (by decide) (by decide)
    simp only [ite_true, show (2 : Fin 4) ≠ 1 by decide, ite_false] at hE11 hE12 hE21 hE22
    refine ⟨?_, ?_, ?_⟩
    · have hlin : (Real.sin (2 * b) : ℂ) * ((Real.cos (2 * h) : ℂ) ^ 2 + (Real.sin (2 * h) : ℂ) ^ 2) ^ 2 *
          conjM b h (blk 1 3) s = 0 := by
        linear_combination
          (Real.cos (2 * h) : ℂ) * (Real.sin (2 * h) : ℂ) * hE11 +
          (Real.cos (2 * h) : ℂ) * (Real.cos (2 * h) : ℂ) * hE12 -
          (Real.sin (2 * h) : ℂ) * (Real.sin (2 * h) : ℂ) * hE21 -
          (Real.sin (2 * h) : ℂ) * (Real.cos (2 * h) : ℂ) * hE22
      rw [hc2s2, one_pow, mul_one] at hlin
      exact (mul_eq_zero.mp hlin).resolve_left hsn_ne
    · have hlin : (Real.sin (2 * b) : ℂ) * ((Real.cos (2 * h) : ℂ) ^ 2 + (Real.sin (2 * h) : ℂ) ^ 2) ^ 2 *
          conjM b h (blk 3 1) s = 0 := by
        linear_combination
          (Real.sin (2 * h) : ℂ) * (Real.cos (2 * h) : ℂ) * hE11 -
          (Real.sin (2 * h) : ℂ) * (Real.sin (2 * h) : ℂ) * hE12 +
          (Real.cos (2 * h) : ℂ) * (Real.cos (2 * h) : ℂ) * hE21 -
          (Real.cos (2 * h) : ℂ) * (Real.sin (2 * h) : ℂ) * hE22
      rw [hc2s2, one_pow, mul_one] at hlin
      exact (mul_eq_zero.mp hlin).resolve_left hsn_ne
    · have hlin : (Real.sin (2 * b) : ℂ) * ((Real.cos (2 * h) : ℂ) ^ 2 + (Real.sin (2 * h) : ℂ) ^ 2) ^ 2 *
          ((Real.sin (2 * b) : ℂ) * conjM b h (blk 3 3) s +
            (Real.cos (2 * b) : ℂ) * (conjM b h (blk 2 3) s + conjM b h (blk 3 2) s)) = 0 := by
        linear_combination
          (Real.sin (2 * h) : ℂ) * (Real.sin (2 * h) : ℂ) * hE11 +
          (Real.sin (2 * h) : ℂ) * (Real.cos (2 * h) : ℂ) * hE12 +
          (Real.cos (2 * h) : ℂ) * (Real.sin (2 * h) : ℂ) * hE21 +
          (Real.cos (2 * h) : ℂ) * (Real.cos (2 * h) : ℂ) * hE22
      rw [hc2s2, one_pow, mul_one] at hlin
      linear_combination (mul_eq_zero.mp hlin).resolve_left hsn_ne
  have hQW_uv : QW =
      localMul (localMul (uOp b 0) A) (pauliOp r_end 3) +
      localMul (localMul (pauliOp 0 3) B) (uOp b r_end) := by
    have hM13 : blk 1 3 = 0 := by
      have h0 : conjM b h (blk 1 3) = 0 := by
        ext s; simp only [Finsupp.zero_apply]
        by_cases hss : ∀ k, s k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1
        · exact (hM_eq_zero_inplane s hss).1
        · push Not at hss; obtain ⟨k, hk, hkn⟩ := hss
          exact Finsupp.notMem_support_iff.mp (fun hm => by
            have := conjM_supportInInterval b h (hblk_supp 1 3) s hm k hk; omega)
      rw [← conjMInv_conjM b h (blk 1 3), h0, conjMInv_zero]
    have hM31 : blk 3 1 = 0 := by
      have h0 : conjM b h (blk 3 1) = 0 := by
        ext s; simp only [Finsupp.zero_apply]
        by_cases hss : ∀ k, s k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1
        · exact (hM_eq_zero_inplane s hss).2.1
        · push Not at hss; obtain ⟨k, hk, hkn⟩ := hss
          exact Finsupp.notMem_support_iff.mp (fun hm => by
            have := conjM_supportInInterval b h (hblk_supp 3 1) s hm k hk; omega)
      rw [← conjMInv_conjM b h (blk 3 1), h0, conjMInv_zero]
    have hM33 : (Real.sin (2 * b) : ℂ) • blk 3 3 = -(Real.cos (2 * b) : ℂ) • (blk 2 3 + blk 3 2) := by
      have h0 : conjM b h ((Real.sin (2 * b) : ℂ) • blk 3 3 + (Real.cos (2 * b) : ℂ) • (blk 2 3 + blk 3 2)) = 0 := by
        ext s; simp only [conjM_add, conjM_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply]
        by_cases hss : ∀ k, s k ≠ 0 → 1 ≤ k ∧ k ≤ r_end - 1
        · have he := (hM_eq_zero_inplane s hss).2.2; linear_combination he
        · push Not at hss; obtain ⟨k, hk, hkn⟩ := hss
          have hz1 := Finsupp.notMem_support_iff.mp (fun hm => by have := conjM_supportInInterval b h (hblk_supp 3 3) s hm k hk; omega)
          have hz2 := Finsupp.notMem_support_iff.mp (fun hm => by have := conjM_supportInInterval b h (hblk_supp 2 3) s hm k hk; omega)
          have hz3 := Finsupp.notMem_support_iff.mp (fun hm => by have := conjM_supportInInterval b h (hblk_supp 3 2) s hm k hk; omega)
          simp [hz1, hz2, hz3]
      have h0' : (Real.sin (2 * b) : ℂ) • blk 3 3 + (Real.cos (2 * b) : ℂ) • (blk 2 3 + blk 3 2) = 0 := by
        rw [← conjMInv_conjM b h ((Real.sin (2 * b) : ℂ) • blk 3 3 + (Real.cos (2 * b) : ℂ) • (blk 2 3 + blk 3 2)), h0, conjMInv_zero]
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0'
    rw [hQW_5, hM13, hM31]
    simp only [localMul_zero_right, localMul_zero_left, zero_add, A, B, uOp,
      localMul_sub_left, localMul_sub_right, localMul_smul_left, localMul_smul_right]
    have hsn_ne : (Real.sin (2 * b) : ℂ) ≠ 0 := by exact_mod_cast hs
    have h33 : blk 3 3 = (-(Real.cos (2 * b) : ℂ) / (Real.sin (2 * b) : ℂ)) • (blk 2 3 + blk 3 2) := by
      have := congrArg (fun X => (1 / (Real.sin (2 * b) : ℂ)) • X) hM33
      simp only [smul_smul] at this
      rw [one_div_mul_cancel hsn_ne, one_smul] at this
      rw [this]; congr 1; ring
    rw [h33]
    ext q; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul,
      localMul_add_right, localMul_add_left, localMul_smul_left, localMul_smul_right]
    field_simp [hsn_ne]; ring
  exact ⟨A, B, hA_supp, hB_supp, hQW_uv⟩

end ThmNoIntegInf
end StrongETHCircuits.NoLocalCons
