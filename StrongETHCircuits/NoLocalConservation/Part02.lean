import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part01

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section PauliAlgebra
lemma conjDBond_phase_check (p0 p1 q0 q1 : Fin 4) :
    let act (a b : Fin 4) := isInPlane a != isInPlane b
    let dp (a b : Fin 4) : ℂ :=
      if act a b then Complex.I * pauliMulPhase a 3 * pauliMulPhase b 3 else 1
    let tr (a b x : Fin 4) : Fin 4 := if act a b then pauliMulIdx x 3 else x
    dp (pauliMulIdx p0 q0) (pauliMulIdx p1 q1) =
      dp p0 p1 * dp q0 q1 *
        ((pauliMulPhase p0 q0)⁻¹ * pauliMulPhase (tr p0 p1 p0) (tr q0 q1 q0) *
         ((pauliMulPhase p1 q1)⁻¹ * pauliMulPhase (tr p0 p1 p1) (tr q0 q1 q1))) := by
  have hexp : ∀ (a b c d : Fin 4),
      let dpE (x y : Fin 4) : Fin 4 :=
        if isInPlane x != isInPlane y then 1 + pPhaseExp x 3 + pPhaseExp y 3 else 0
      let tr (x y z : Fin 4) : Fin 4 := if isInPlane x != isInPlane y then pauliMulIdx z 3 else z
      dpE a b + dpE c d + pPhaseExp (tr a b a) (tr c d c) + pPhaseExp (tr a b b) (tr c d d) =
        dpE (pauliMulIdx a c) (pauliMulIdx b d) + pPhaseExp a c + pPhaseExp b d := by
    decide
  have hI4 : ∀ (x y : Fin 4), Complex.I ^ (x + y).val = Complex.I ^ x.val * Complex.I ^ y.val := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [pow_succ, Complex.I_sq]
  have hdpE : ∀ (x y : Fin 4),
      (if isInPlane x != isInPlane y then
          Complex.I * pauliMulPhase x 3 * pauliMulPhase y 3 else 1) =
      Complex.I ^ (if isInPlane x != isInPlane y then 1 + pPhaseExp x 3 + pPhaseExp y 3 else 0).val := by
    intro x y
    split_ifs
    · rw [hI4, hI4, pauliMulPhase_eq_I_pow, pauliMulPhase_eq_I_pow]; simp
    · simp
  have hspec := congrArg (fun e : Fin 4 => Complex.I ^ e.val) (hexp p0 p1 q0 q1)
  dsimp only at hspec
  simp only [hI4] at hspec
  dsimp only
  have hnz0 := pauliMulPhase_ne_zero p0 q0
  have hnz1 := pauliMulPhase_ne_zero p1 q1
  field_simp [hnz0, hnz1]
  rw [hdpE p0 p1, hdpE q0 q1, hdpE (pauliMulIdx p0 q0) (pauliMulIdx p1 q1),
      pauliMulPhase_eq_I_pow, pauliMulPhase_eq_I_pow,
      pauliMulPhase_eq_I_pow, pauliMulPhase_eq_I_pow]
  linear_combination -hspec

lemma conjDBond_pauliStringMul (j : ℤ) (p q : PauliStringInf) :
    let (ph, pq) := pauliStringMul p q
    let (dp, p') := conjDBond j p
    let (dq, q') := conjDBond j q
    let (dpq, pq') := conjDBond j pq
    let (ph', pq'') := pauliStringMul p' q'
    ph * dpq = dp * dq * ph' ∧ pq' = pq'' := by
  dsimp only
  have hfst : (pauliStringMul p q).1 * (conjDBond j (pauliStringMul p q).2).1 =
      (conjDBond j p).1 * (conjDBond j q).1 *
        (pauliStringMul (conjDBond j p).2 (conjDBond j q).2).1 := by
    set S : Finset ℤ := p.support ∪ q.support ∪ {j, j + 1}
    have hpS : p.support ⊆ S := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    have hqS : q.support ⊆ S := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
    have hp'S : (conjDBond j p).2.support ⊆ S := by
      intro m hm
      rw [Finsupp.mem_support_iff, conjDBond_snd_apply] at hm
      split_ifs at hm with _ hm2
      · rcases hm2 with rfl | rfl <;> simp [S]
      · exact hpS (Finsupp.mem_support_iff.mpr hm)
      · exact hpS (Finsupp.mem_support_iff.mpr hm)
    have hq'S : (conjDBond j q).2.support ⊆ S := by
      intro m hm
      rw [Finsupp.mem_support_iff, conjDBond_snd_apply] at hm
      split_ifs at hm with _ hm2
      · rcases hm2 with rfl | rfl <;> simp [S]
      · exact hqS (Finsupp.mem_support_iff.mpr hm)
      · exact hqS (Finsupp.mem_support_iff.mpr hm)
    rw [pauliStringMul_fst_eq p q hpS hqS,
        pauliStringMul_fst_eq (conjDBond j p).2 (conjDBond j q).2 hp'S hq'S]
    have hjS : j ∈ S := by simp [S]
    have hj1S : j + 1 ∈ S := by simp [S]
    have hjne : j ≠ j + 1 := by omega
    rw [← Finset.mul_prod_erase S _ hjS,
        ← Finset.mul_prod_erase (S.erase j) _ (Finset.mem_erase.mpr ⟨hjne.symm, hj1S⟩)]
    symm
    rw [← Finset.mul_prod_erase S _ hjS,
        ← Finset.mul_prod_erase (S.erase j) _ (Finset.mem_erase.mpr ⟨hjne.symm, hj1S⟩)]
    have hrest :
        ∏ m ∈ (S.erase j).erase (j + 1),
            pauliMulPhase ((conjDBond j p).2 m) ((conjDBond j q).2 m) =
          ∏ m ∈ (S.erase j).erase (j + 1), pauliMulPhase (p m) (q m) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have h1 : m ≠ j + 1 := (Finset.mem_erase.mp hm).1
      have h2 : m ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      simp [conjDBond_snd_apply, h1, h2]
    rw [hrest]
    have hcheck := conjDBond_phase_check (p j) (p (j + 1)) (q j) (q (j + 1))
    dsimp only at hcheck
    rw [conjDBond_fst_eq, conjDBond_fst_eq, conjDBond_fst_eq,
        pauliStringMul_snd_apply, pauliStringMul_snd_apply,
        conjDBond_snd_apply, conjDBond_snd_apply,
        conjDBond_snd_apply, conjDBond_snd_apply]
    simp only [or_true, true_or, ↓reduceIte]
    have hnz0 := pauliMulPhase_ne_zero (p j) (q j)
    have hnz1 := pauliMulPhase_ne_zero (p (j + 1)) (q (j + 1))
    rw [hcheck]
    field_simp [hnz0, hnz1]
  constructor
  · exact hfst
  · ext m
    simp only [conjDBond_snd_apply, pauliStringMul_snd_apply, isInPlane_pauliMulIdx]
    by_cases hm : m = j ∨ m = j + 1
    · simp only [hm, ↓reduceIte]
      have hpair : ∀ (p0 p1 q0 q1 x y : Fin 4),
          (if (isInPlane p0 != isInPlane q0) != (isInPlane p1 != isInPlane q1) then
              pauliMulIdx (pauliMulIdx x y) 3 else pauliMulIdx x y) =
          pauliMulIdx (if isInPlane p0 != isInPlane p1 then pauliMulIdx x 3 else x)
                      (if isInPlane q0 != isInPlane q1 then pauliMulIdx y 3 else y) := by
        decide
      exact congrArg Fin.val (hpair (p j) (p (j + 1)) (q j) (q (j + 1)) (p m) (q m))
    · simp [hm]

/-- Apply a list of single-bond conjugations to a Pauli string. -/
noncomputable def applyBonds (bonds : List ℤ) (p : PauliStringInf) : ℂ × PauliStringInf :=
  bonds.foldl (fun (acc : ℂ × PauliStringInf) j =>
    let (ph, q) := conjDBond j acc.2
    (acc.1 * ph, q)) (1, p)

lemma applyBonds_cons (j : ℤ) (bonds : List ℤ) (p : PauliStringInf) :
    applyBonds (j :: bonds) p =
      ((conjDBond j p).1 * (applyBonds bonds (conjDBond j p).2).1,
       (applyBonds bonds (conjDBond j p).2).2) := by
  have hshift : ∀ (l : List ℤ) (ph0 : ℂ) (q0 : PauliStringInf),
      l.foldl (fun (acc : ℂ × PauliStringInf) k =>
        let (ph, q) := conjDBond k acc.2
        (acc.1 * ph, q)) (ph0, q0) =
      (ph0 * (applyBonds l q0).1, (applyBonds l q0).2) := by
    intro l
    induction l with
    | nil => intro ph0 q0; simp [applyBonds]
    | cons k l ih =>
      intro ph0 q0
      simp only [applyBonds, List.foldl_cons, one_mul]
      rw [ih (ph0 * (conjDBond k q0).1) (conjDBond k q0).2,
          ih (conjDBond k q0).1 (conjDBond k q0).2]
      exact Prod.ext (mul_assoc _ _ _) rfl
  unfold applyBonds
  simp only [List.foldl_cons, one_mul]
  exact hshift bonds (conjDBond j p).1 (conjDBond j p).2

lemma conjDPauli_eq_applyBonds (p : PauliStringInf) :
    conjDPauli p =
      let (ph, out) := applyBonds ((p.support ∪ p.support.image (· - 1)).sort (· ≤ ·)) p
      Finsupp.single out ph := by
  have hstep : ∀ (l : List ℤ) (acc : ℂ × PauliStringInf),
      (∀ k, isInPlane (acc.2 k) = isInPlane (p k)) →
      l.foldl (fun (a : ℂ × PauliStringInf) j =>
        if isInPlane (p j) != isInPlane (p (j + 1)) then
          let (p1, q1) := pauliStringMul a.2 (pauliSite j 3)
          let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
          (a.1 * Complex.I * p1 * p2, q2)
        else a) acc =
      l.foldl (fun (a : ℂ × PauliStringInf) j =>
        let (ph, q) := conjDBond j a.2
        (a.1 * ph, q)) acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons j l ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      have heq : (if isInPlane (p j) != isInPlane (p (j + 1)) then
            let (p1, q1) := pauliStringMul acc.2 (pauliSite j 3)
            let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
            (acc.1 * Complex.I * p1 * p2, q2)
          else acc) =
          (let (ph, q) := conjDBond j acc.2; (acc.1 * ph, q)) := by
        unfold conjDBond
        rw [hacc j, hacc (j + 1)]
        split_ifs
        · dsimp only; exact Prod.ext (by ring) rfl
        · exact Prod.ext (by ring) rfl
      rw [heq]
      apply ih
      intro k
      dsimp only
      rw [conjDBond_isInPlane, hacc]
  unfold conjDPauli applyBonds
  dsimp only
  rw [hstep _ (1, p) (fun _ => rfl)]

lemma applyBonds_isInPlane (l : List ℤ) (p : PauliStringInf) (k : ℤ) :
    isInPlane ((applyBonds l p).2 k) = isInPlane (p k) := by
  induction l generalizing p with
  | nil => simp [applyBonds]
  | cons j l ih =>
    rw [applyBonds_cons, ih, conjDBond_isInPlane]

lemma norm_applyBonds_fst (l : List ℤ) (p : PauliStringInf) :
    ‖(applyBonds l p).1‖ = 1 := by
  induction l generalizing p with
  | nil => simp [applyBonds]
  | cons j l ih =>
    rw [applyBonds_cons, norm_mul, norm_conjDBond_fst, one_mul, ih]

lemma applyBonds_insert_unused (j : ℤ) (l : List ℤ) (p : PauliStringInf)
    (h1 : j ∉ p.support) (h2 : j + 1 ∉ p.support) :
    applyBonds (j :: l) p = applyBonds l p := by
  rw [applyBonds_cons, conjDBond_eq_self_of_not_mem j p h1 h2]
  simp

lemma applyBonds_perm {l₁ l₂ : List ℤ} (h : l₁.Perm l₂) (p : PauliStringInf) :
    applyBonds l₁ p = applyBonds l₂ p := by
  induction h generalizing p with
  | nil => rfl
  | cons j _ ih =>
    rw [applyBonds_cons, applyBonds_cons, ih]
  | swap j k l =>
    rw [applyBonds_cons, applyBonds_cons, applyBonds_cons, applyBonds_cons]
    have hc := conjDBond_comm k j p
    dsimp only at hc
    apply Prod.ext
    · dsimp only
      rw [← mul_assoc, ← mul_assoc, hc.1, hc.2]
    · rw [hc.2]
  | trans _ _ ih₁ ih₂ => exact (ih₁ p).trans (ih₂ p)

lemma applyBonds_snd_eq_of_subset (l : List ℤ) (p : PauliStringInf)
    (hl : l.Nodup) (hsub : p.support ∪ p.support.image (· - 1) ⊆ l.toFinset) :
    applyBonds l p = applyBonds ((p.support ∪ p.support.image (· - 1)).sort (· ≤ ·)) p := by
  set B := p.support ∪ p.support.image (· - 1)
  have hBnodup : (B.sort (· ≤ ·)).Nodup := B.sort_nodup (· ≤ ·)
  have hfilt_perm : (l.filter (fun j => decide (j ∈ B))).Perm (B.sort (· ≤ ·)) := by
    apply (List.perm_ext_iff_of_nodup (hl.filter _) hBnodup).mpr
    intro j
    simp only [List.mem_filter, decide_eq_true_eq, Finset.mem_sort]
    exact ⟨And.right, fun hj => ⟨List.mem_toFinset.mp (hsub hj), hj⟩⟩
  have hdrop : ∀ (xs : List ℤ) (q : PauliStringInf),
      (∀ k, isInPlane (q k) = isInPlane (p k)) →
      applyBonds xs q = applyBonds (xs.filter (fun j => decide (j ∈ B))) q := by
    intro xs
    induction xs with
    | nil => intro q _; rfl
    | cons j xs ih =>
      intro q hqplane
      by_cases hj : j ∈ B
      · have hfilt : (j :: xs).filter (fun x => decide (x ∈ B)) =
            j :: xs.filter (fun x => decide (x ∈ B)) := by
          simp [hj]
        rw [hfilt, applyBonds_cons, applyBonds_cons]
        rw [ih _ (fun k => by rw [conjDBond_isInPlane, hqplane])]
      · have hfilt : (j :: xs).filter (fun x => decide (x ∈ B)) =
            xs.filter (fun x => decide (x ∈ B)) := by
          simp [hj]
        rw [hfilt]
        have hpj : p j = 0 :=
          Finsupp.notMem_support_iff.mp fun h => hj (Finset.mem_union_left _ h)
        have hpj1 : p (j + 1) = 0 :=
          Finsupp.notMem_support_iff.mp fun h =>
            hj (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + 1, h, by omega⟩))
        have h1 : isInPlane (q j) = false := by rw [hqplane, hpj]; rfl
        have h2 : isInPlane (q (j + 1)) = false := by rw [hqplane, hpj1]; rfl
        rw [applyBonds_cons, conjDBond_eq_self_of_not_inPlane j q h1 h2]
        simp only [one_mul]
        exact ih q hqplane
  rw [hdrop l p (fun _ => rfl)]
  exact applyBonds_perm hfilt_perm p

/-! ## 6. Full Ising Layer Conjugation `conjD` -/

/-- Exact tuple `(phase, out)` produced by `conjDPauli p`. -/
noncomputable def conjDPauliPair (p : PauliStringInf) : ℂ × PauliStringInf :=
  applyBonds ((p.support ∪ p.support.image (· - 1)).sort (· ≤ ·)) p

lemma conjDPauli_eq_single_pair (p : PauliStringInf) :
    conjDPauli p = Finsupp.single (conjDPauliPair p).2 (conjDPauliPair p).1 := by
  exact conjDPauli_eq_applyBonds p

lemma norm_conjDPauliPair_fst (p : PauliStringInf) : ‖(conjDPauliPair p).1‖ = 1 :=
  norm_applyBonds_fst _ p

lemma conjDPauliPair_isInPlane (p : PauliStringInf) (k : ℤ) :
    isInPlane ((conjDPauliPair p).2 k) = isInPlane (p k) :=
  applyBonds_isInPlane _ p k

lemma conjDPauliPair_eq_applyBonds_of_subset {S : Finset ℤ} {p : PauliStringInf}
    (hsub : p.support ∪ p.support.image (· - 1) ⊆ S) :
    conjDPauliPair p = applyBonds (S.sort (· ≤ ·)) p := by
  symm
  exact applyBonds_snd_eq_of_subset (S.sort (· ≤ ·)) p (S.sort_nodup (· ≤ ·))
    (by intro x hx; rw [List.mem_toFinset, Finset.mem_sort]; exact hsub hx)

lemma conjDPauliPair_snd_apply (p : PauliStringInf) (k : ℤ) :
    (conjDPauliPair p).2 k =
      pauliMulIdx (p k)
        (if (isInPlane (p (k - 1)) != isInPlane (p k)) !=
            (isInPlane (p k) != isInPlane (p (k + 1))) then 3 else 0) := by
  have haux : ∀ (l : List ℤ) (q : PauliStringInf),
      l.Nodup →
      (applyBonds l q).2 k =
        pauliMulIdx (q k)
          (if ((k - 1 ∈ l) && (isInPlane (q (k - 1)) != isInPlane (q k))) !=
              ((k ∈ l) && (isInPlane (q k) != isInPlane (q (k + 1)))) then 3 else 0) := by
    intro l
    induction l with
    | nil => intro q _; simp [applyBonds, pauliMulIdx_zero_right]
    | cons j l ih =>
      intro q hnd
      have hjnot : j ∉ l := (List.nodup_cons.mp hnd).1
      have hlnd : l.Nodup := (List.nodup_cons.mp hnd).2
      rw [applyBonds_cons, ih _ hlnd]
      simp only [conjDBond_isInPlane]
      have hsub : k - 1 + 1 = k := by omega
      have hmem1 : decide (k - 1 ∈ j :: l) = (decide (j = k - 1) || decide (k - 1 ∈ l)) := by
        by_cases h1 : j = k - 1 <;> by_cases h2 : k - 1 ∈ l <;> simp [h1, h2, eq_comm]
      have hmem2 : decide (k ∈ j :: l) = (decide (j = k) || decide (k ∈ l)) := by
        by_cases h1 : j = k <;> by_cases h2 : k ∈ l <;> simp [h1, h2, Ne.symm]
      rw [hmem1, hmem2]
      by_cases hjk1 : j = k - 1
      · subst hjk1
        have h1 : decide (k - 1 ∈ l) = false := decide_eq_false hjnot
        have h2 : ¬(k - 1 = k) := by omega
        have hq : (conjDBond (k - 1) q).2 k =
            if isInPlane (q (k - 1)) != isInPlane (q k) then pauliMulIdx (q k) 3 else q k := by
          rw [conjDBond_snd_apply]; simp [hsub]
        rw [hq]
        simp only [decide_true, Bool.true_or, Bool.true_and, h1, decide_eq_false h2, Bool.false_or]
        by_cases ha : (isInPlane (q (k - 1)) != isInPlane (q k)) = true <;>
          by_cases hb : (decide (k ∈ l) && (isInPlane (q k) != isInPlane (q (k + 1)))) = true <;>
          simp [ha, hb, pauliMulIdx_assoc, pauliMulIdx_self, pauliMulIdx_zero_right]
      · by_cases hjk : j = k
        · have hjnot' : k ∉ l := hjk ▸ hjnot
          have h1 : decide (k ∈ l) = false := decide_eq_false hjnot'
          have h2 : ¬(k = k - 1) := by omega
          have hq : (conjDBond j q).2 k =
              if isInPlane (q k) != isInPlane (q (k + 1)) then pauliMulIdx (q k) 3 else q k := by
            rw [hjk, conjDBond_snd_apply]; simp
          rw [hq, hjk]
          simp only [decide_true, Bool.true_or, Bool.true_and, h1, decide_eq_false h2, Bool.false_or]
          by_cases ha : (isInPlane (q k) != isInPlane (q (k + 1))) = true <;>
            by_cases hb : (decide (k - 1 ∈ l) && (isInPlane (q (k - 1)) != isInPlane (q k))) = true <;>
            simp [ha, hb, pauliMulIdx_assoc, pauliMulIdx_self, pauliMulIdx_zero_right]
        · have hq : (conjDBond j q).2 k = q k := by
            rw [conjDBond_snd_apply]
            have : ¬(k = j ∨ k = j + 1) := by omega
            simp [this]
          rw [hq]
          simp [decide_eq_false hjk1, decide_eq_false hjk]
  unfold conjDPauliPair
  set B := p.support ∪ p.support.image (· - 1)
  have h1 := haux (B.sort (· ≤ ·)) p (B.sort_nodup (· ≤ ·))
  rw [h1]
  have hm1 : k - 1 ∉ B.sort (· ≤ ·) → (isInPlane (p (k - 1)) != isInPlane (p k)) = false := by
    intro h
    have hnotB : k - 1 ∉ B := by simpa [Finset.mem_sort] using h
    have hp1 : p (k - 1) = 0 := Finsupp.notMem_support_iff.mp fun hx => hnotB (Finset.mem_union_left _ hx)
    have hp2 : p k = 0 := Finsupp.notMem_support_iff.mp fun hx =>
      hnotB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hx, by omega⟩))
    simp [hp1, hp2, isInPlane]
  have hm2 : k ∉ B.sort (· ≤ ·) → (isInPlane (p k) != isInPlane (p (k + 1))) = false := by
    intro h
    have hnotB : k ∉ B := by simpa [Finset.mem_sort] using h
    have hp1 : p k = 0 := Finsupp.notMem_support_iff.mp fun hx => hnotB (Finset.mem_union_left _ hx)
    have hp2 : p (k + 1) = 0 := Finsupp.notMem_support_iff.mp fun hx =>
      hnotB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k + 1, hx, by omega⟩))
    simp [hp1, hp2, isInPlane]
  by_cases hkm1 : k - 1 ∈ B.sort (· ≤ ·) <;> by_cases hk : k ∈ B.sort (· ≤ ·)
  · simp [hkm1, hk]
  · simp [hkm1, hk, hm2 hk]
  · simp [hkm1, hk, hm1 hkm1]
  · simp [hkm1, hk, hm1 hkm1, hm2 hk]

lemma conjDPauliPair_left_zero {p : PauliStringInf} {ℓ k : ℤ}
    (h : ∀ j < ℓ, p j = 0) (hk : k < ℓ - 1) :
    (conjDPauliPair p).2 k = 0 := by
  rw [conjDPauliPair_snd_apply, h k (by omega), h (k - 1) (by omega), h (k + 1) (by omega)]
  simp [isInPlane, pauliMulIdx]

lemma conjDPauliPair_left_edge {p : PauliStringInf} {ℓ : ℤ}
    (h : ∀ j < ℓ, p j = 0) :
    (conjDPauliPair p).2 (ℓ - 1) = if isInPlane (p ℓ) then 3 else 0 := by
  rw [conjDPauliPair_snd_apply, h (ℓ - 1) (by omega), h (ℓ - 1 - 1) (by omega)]
  have hsub : ℓ - 1 + 1 = ℓ := by omega
  rw [hsub]
  by_cases hp : isInPlane (p ℓ) <;> simp [isInPlane, pauliMulIdx]

lemma conjDPauliPair_right_zero {p : PauliStringInf} {r k : ℤ}
    (h : ∀ j > r, p j = 0) (hk : k > r + 1) :
    (conjDPauliPair p).2 k = 0 := by
  rw [conjDPauliPair_snd_apply, h k (by omega), h (k - 1) (by omega), h (k + 1) (by omega)]
  simp [isInPlane, pauliMulIdx]

lemma conjDPauliPair_right_edge {p : PauliStringInf} {r : ℤ}
    (h : ∀ j > r, p j = 0) :
    (conjDPauliPair p).2 (r + 1) = if isInPlane (p r) then 3 else 0 := by
  rw [conjDPauliPair_snd_apply, h (r + 1) (by omega), h (r + 1 + 1) (by omega)]
  have hsub : r + 1 - 1 = r := by omega
  rw [hsub]
  by_cases hp : isInPlane (p r) <;> simp [isInPlane, pauliMulIdx]

lemma conjDPauliPair_zero : conjDPauliPair 0 = (1, 0) := by
  simp [conjDPauliPair, applyBonds]

lemma conjDPauliPair_Z (k : ℤ) : conjDPauliPair (pauliSite k 3) = (1, pauliSite k 3) := by
  apply Prod.ext
  · have haux : ∀ (l : List ℤ) (q : PauliStringInf),
        (∀ m, isInPlane (q m) = false) → applyBonds l q = (1, q) := by
      intro l
      induction l with
      | nil => intro q _; rfl
      | cons j l ih =>
        intro q hq
        rw [applyBonds_cons, conjDBond_eq_self_of_not_inPlane j q (hq j) (hq (j + 1))]
        simp [ih q hq]
    unfold conjDPauliPair
    have := haux (((pauliSite k 3).support ∪ (pauliSite k 3).support.image (· - 1)).sort (· ≤ ·))
      (pauliSite k 3) (fun m => by
        by_cases hm : m = k
        · subst hm; simp [pauliSite_apply_same, isInPlane]
        · simp [pauliSite_apply_ne hm, isInPlane])
    exact congrArg Prod.fst this
  · ext m
    rw [conjDPauliPair_snd_apply]
    have hfalse : ∀ x, isInPlane (pauliSite k 3 x) = false := fun x => by
      by_cases hx : x = k
      · subst hx; simp [pauliSite_apply_same, isInPlane]
      · simp [pauliSite_apply_ne hx, isInPlane]
    simp [hfalse, pauliMulIdx_zero_right]

lemma conjDPauliPair_shiftPauli (k : ℤ) (p : PauliStringInf) :
    conjDPauliPair (shiftPauli k p) =
      ((conjDPauliPair p).1, shiftPauli k (conjDPauliPair p).2) := by
  set B := p.support ∪ p.support.image (· - 1)
  have hBshift : (shiftPauli k p).support ∪ (shiftPauli k p).support.image (· - 1) =
      B.image (· + k) := by
    rw [shiftPauli_support, Finset.image_union, Finset.image_image, Finset.image_image]
    congr 1
    apply Finset.image_congr
    intro x _; dsimp only [Function.comp_apply]; ring
  have hperm : ((shiftPauli k p).support ∪ (shiftPauli k p).support.image (· - 1)).sort (· ≤ ·)
      |>.Perm ((B.sort (· ≤ ·)).map (· + k)) := by
    apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((B.sort_nodup (· ≤ ·)).map (add_left_injective k))).mpr
    intro j
    simp only [Finset.mem_sort, hBshift, Finset.mem_image, List.mem_map]
  have hmap : ∀ (l : List ℤ) (q : PauliStringInf),
      applyBonds (l.map (· + k)) (shiftPauli k q) =
        ((applyBonds l q).1, shiftPauli k (applyBonds l q).2) := by
    intro l
    induction l with
    | nil => intro q; simp [applyBonds]
    | cons j l ih =>
      intro q
      simp only [List.map_cons, applyBonds_cons, conjDBond_shiftPauli, ih]
  unfold conjDPauliPair
  rw [applyBonds_perm hperm, hmap]

lemma conjDPauliPair_pauliStringMul (p q : PauliStringInf) :
    let (ph, pq) := pauliStringMul p q
    let (dp, p') := conjDPauliPair p
    let (dq, q') := conjDPauliPair q
    let (dpq, pq') := conjDPauliPair pq
    let (ph', pq'') := pauliStringMul p' q'
    ph * dpq = dp * dq * ph' ∧ pq' = pq'' := by
  set S : Finset ℤ :=
    (p.support ∪ q.support) ∪ (p.support ∪ q.support).image (· - 1)
  have hpS : p.support ∪ p.support.image (· - 1) ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_union_left _ hy, rfl⟩)
  have hqS : q.support ∪ q.support.image (· - 1) ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_union_right _ hy, rfl⟩)
  have hpqS : (pauliStringMul p q).2.support ∪ (pauliStringMul p q).2.support.image (· - 1) ⊆ S := by
    have hsub := pauliStringMul_snd_support_subset p q
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (hsub h)
    · rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hsub hy, rfl⟩)
  dsimp only
  rw [conjDPauliPair_eq_applyBonds_of_subset hpS,
      conjDPauliPair_eq_applyBonds_of_subset hqS,
      conjDPauliPair_eq_applyBonds_of_subset hpqS]
  have hfold : ∀ (l : List ℤ) (a b : PauliStringInf),
      (pauliStringMul a b).1 * (applyBonds l (pauliStringMul a b).2).1 =
        (applyBonds l a).1 * (applyBonds l b).1 *
          (pauliStringMul (applyBonds l a).2 (applyBonds l b).2).1 ∧
      (applyBonds l (pauliStringMul a b).2).2 =
        (pauliStringMul (applyBonds l a).2 (applyBonds l b).2).2 := by
    intro l
    induction l with
    | nil => intro a b; simp [applyBonds]
    | cons j l ih =>
      intro a b
      rw [applyBonds_cons, applyBonds_cons, applyBonds_cons]
      dsimp only
      have hj := conjDBond_pauliStringMul j a b
      dsimp only at hj
      have hih := ih (conjDBond j a).2 (conjDBond j b).2
      rw [hj.2]
      constructor
      · calc (pauliStringMul a b).1 *
              ((conjDBond j (pauliStringMul a b).2).1 *
                (applyBonds l (pauliStringMul (conjDBond j a).2 (conjDBond j b).2).2).1)
            = ((pauliStringMul a b).1 * (conjDBond j (pauliStringMul a b).2).1) *
              (applyBonds l (pauliStringMul (conjDBond j a).2 (conjDBond j b).2).2).1 := by ring
          _ = ((conjDBond j a).1 * (conjDBond j b).1 *
                (pauliStringMul (conjDBond j a).2 (conjDBond j b).2).1) *
              (applyBonds l (pauliStringMul (conjDBond j a).2 (conjDBond j b).2).2).1 := by
                rw [hj.1]
          _ = (conjDBond j a).1 * (conjDBond j b).1 *
              ((pauliStringMul (conjDBond j a).2 (conjDBond j b).2).1 *
                (applyBonds l (pauliStringMul (conjDBond j a).2 (conjDBond j b).2).2).1) := by ring
          _ = (conjDBond j a).1 * (conjDBond j b).1 *
              ((applyBonds l (conjDBond j a).2).1 * (applyBonds l (conjDBond j b).2).1 *
                (pauliStringMul (applyBonds l (conjDBond j a).2).2 (applyBonds l (conjDBond j b).2).2).1) := by
                rw [hih.1]
          _ = _ := by ring
      · exact hih.2
  exact hfold (S.sort (· ≤ ·)) p q

lemma conjDPauliPair_invol (p : PauliStringInf) :
    let (ph1, q1) := conjDPauliPair p
    let (ph2, q2) := conjDPauliPair q1
    ph1 * ph2 = 1 ∧ q2 = p := by
  have h2 : (conjDPauliPair (conjDPauliPair p).2).2 = p := by
    ext k
    rw [conjDPauliPair_snd_apply, conjDPauliPair_isInPlane, conjDPauliPair_isInPlane,
        conjDPauliPair_isInPlane, conjDPauliPair_snd_apply, pauliMulIdx_assoc, pauliMulIdx_self,
        pauliMulIdx_zero_right]
  have hph : (conjDPauliPair p).1 * (conjDPauliPair (conjDPauliPair p).2).1 = 1 := by
    set S := (p.support ∪ (conjDPauliPair p).2.support) ∪
             (p.support ∪ (conjDPauliPair p).2.support).image (· - 1)
    have hpS : p.support ∪ p.support.image (· - 1) ⊆ S := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_union_left _ hy, rfl⟩)
    have hqS : (conjDPauliPair p).2.support ∪ (conjDPauliPair p).2.support.image (· - 1) ⊆ S := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · rcases Finset.mem_image.mp h with ⟨y, hy, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_union_right _ hy, rfl⟩)
    rw [conjDPauliPair_eq_applyBonds_of_subset hqS,
        conjDPauliPair_eq_applyBonds_of_subset hpS]
    have hprod : ∀ (l : List ℤ) (a : PauliStringInf),
        (applyBonds l a).1 * (applyBonds l (applyBonds l a).2).1 =
          ∏ j ∈ l.toFinset, (if isInPlane (a j) != isInPlane (a (j + 1)) then (-1 : ℂ) else 1) →
        True := fun _ _ _ => trivial
    -- Prove exact product over any nodup list l
    have hfold : ∀ (l : List ℤ) (a : PauliStringInf), l.Nodup →
        (applyBonds l a).1 * (applyBonds l (applyBonds l a).2).1 =
          (l.map fun j => if isInPlane (a j) != isInPlane (a (j + 1)) then (-1 : ℂ) else 1).prod := by
      intro l
      induction l with
      | nil => intro a _; simp [applyBonds]
      | cons j l ih =>
        intro a hnd
        have hjnot : j ∉ l := (List.nodup_cons.mp hnd).1
        have hlnd : l.Nodup := (List.nodup_cons.mp hnd).2
        have hperm : (j :: l).Perm (j :: l) := List.Perm.refl _
        rw [applyBonds_cons j l a]
        have hcomm : ∀ (xs : List ℤ) (x : PauliStringInf),
            (applyBonds (j :: xs) x).1 = (conjDBond j x).1 * (applyBonds xs (conjDBond j x).2).1 :=
          fun xs x => congrArg Prod.fst (applyBonds_cons j xs x)
        have hcomm_back : ∀ (xs : List ℤ) (x : PauliStringInf),
            (applyBonds (xs ++ [j]) x).1 =
              (applyBonds xs x).1 * (conjDBond j (applyBonds xs x).2).1 := by
          intro xs
          induction xs with
          | nil => intro x; simp [applyBonds]
          | cons k xs ihx =>
            intro x
            simp only [List.cons_append, applyBonds_cons, ihx, mul_assoc]
        have hperm_end : (j :: l).Perm (l ++ [j]) := (List.perm_append_singleton j l).symm
        rw [applyBonds_perm hperm_end (applyBonds l (conjDBond j a).2).2, hcomm_back]
        -- Since l and j commute, applyBonds l (conjDBond j a).2 followed by conjDBond j
        -- equals conjDBond j followed by applyBonds l!
        have hswap : ∀ (xs : List ℤ) (x : PauliStringInf),
            (conjDBond j (applyBonds xs x).2).1 * (applyBonds xs x).1 =
              (conjDBond j x).1 * (applyBonds xs (conjDBond j x).2).1 := by
          intro xs
          induction xs with
          | nil => intro x; simp [applyBonds]
          | cons k xs ihx =>
            intro x
            rw [applyBonds_cons k xs x, applyBonds_cons k xs (conjDBond j x).2]
            have hc := conjDBond_comm k j x
            dsimp only at hc
            have h1 := ihx (conjDBond k x).2
            calc (conjDBond j (applyBonds xs (conjDBond k x).2).2).1 *
                    ((conjDBond k x).1 * (applyBonds xs (conjDBond k x).2).1)
                = (conjDBond k x).1 *
                    ((conjDBond j (applyBonds xs (conjDBond k x).2).2).1 *
                      (applyBonds xs (conjDBond k x).2).1) := by ring
              _ = (conjDBond k x).1 *
                    ((conjDBond j (conjDBond k x).2).1 *
                      (applyBonds xs (conjDBond j (conjDBond k x).2).2).1) := by rw [h1]
              _ = ((conjDBond k x).1 * (conjDBond j (conjDBond k x).2).1) *
                    (applyBonds xs (conjDBond j (conjDBond k x).2).2).1 := by ring
              _ = ((conjDBond j x).1 * (conjDBond k (conjDBond j x).2).1) *
                    (applyBonds xs (conjDBond k (conjDBond j x).2).2).1 := by rw [hc.1, hc.2]
              _ = _ := by ring
        -- Now use hinv on j and ih on l!
        have hstep_j := conjDBond_invol j a
        dsimp only at hstep_j
        have hih := ih (conjDBond j a).2 hlnd
        have hmap_eq : l.map (fun m => if isInPlane ((conjDBond j a).2 m) != isInPlane ((conjDBond j a).2 (m + 1)) then (-1 : ℂ) else 1) =
            l.map (fun m => if isInPlane (a m) != isInPlane (a (m + 1)) then (-1 : ℂ) else 1) := by
          apply List.map_congr_left
          intro m _; simp [conjDBond_isInPlane]
        rw [hmap_eq] at hih
        simp only [List.map_cons, List.prod_cons]
        have hconj_back : (conjDBond j (applyBonds l (applyBonds l (conjDBond j a).2).2).2).1 =
            (conjDBond j (conjDBond j a).2).1 := by
          have hdouble : ∀ (xs : List ℤ) (x : PauliStringInf),
              (applyBonds xs (applyBonds xs x).2).2 = x := by
            intro xs
            induction xs with
            | nil => intro x; simp [applyBonds]
            | cons k xs ihx =>
              intro x
              have hperm_k : (k :: xs).Perm (xs ++ [k]) := (List.perm_append_singleton k xs).symm
              have hback : ∀ (ys : List ℤ) (y : PauliStringInf),
                  (applyBonds (ys ++ [k]) y).2 = (conjDBond k (applyBonds ys y).2).2 := by
                intro ys
                induction ys with
                | nil => intro y; simp [applyBonds]
                | cons m ys ihy =>
                  intro y
                  simp only [List.cons_append, applyBonds_cons, ihy]
              rw [applyBonds_cons k xs x,
                  applyBonds_perm hperm_k (applyBonds xs (conjDBond k x).2).2,
                  hback xs, ihx (conjDBond k x).2]
              exact (conjDBond_invol k x).2
          rw [hdouble l (conjDBond j a).2]
        rw [hconj_back]
        calc (conjDBond j a).1 * (applyBonds l (conjDBond j a).2).1 *
              ((applyBonds l (applyBonds l (conjDBond j a).2).2).1 * (conjDBond j (conjDBond j a).2).1)
            = ((conjDBond j a).1 * (conjDBond j (conjDBond j a).2).1) *
              ((applyBonds l (conjDBond j a).2).1 * (applyBonds l (applyBonds l (conjDBond j a).2).2).1) := by ring
          _ = _ := by rw [hstep_j.1, hih]
    rw [hfold (S.sort (· ≤ ·)) p (S.sort_nodup (· ≤ ·))]
    -- Rewrite list product as Finset product over S
    have hlist_to_finset :
        ((S.sort (· ≤ ·)).map fun j =>
          if isInPlane (p j) != isInPlane (p (j + 1)) then (-1 : ℂ) else 1).prod =
        ∏ j ∈ S, (if isInPlane (p j) != isInPlane (p (j + 1)) then (-1 : ℂ) else 1) := by
      have h : (S.toList.map (fun j =>
          if isInPlane (p j) != isInPlane (p (j + 1)) then (-1 : ℂ) else 1)).prod =
          ∏ j ∈ S, (if isInPlane (p j) != isInPlane (p (j + 1)) then (-1 : ℂ) else 1) :=
        Finset.prod_map_toList S (fun j =>
          if isInPlane (p j) != isInPlane (p (j + 1)) then (-1 : ℂ) else 1)
      have hperm : (S.sort (· ≤ ·)).Perm S.toList := by
        apply (List.perm_ext_iff_of_nodup (S.sort_nodup (· ≤ ·)) S.nodup_toList).mpr
        intro x; simp [Finset.mem_sort]
      have hmap_perm := hperm.map (fun j =>
        if isInPlane (p j) != isInPlane (p (j + 1)) then (-1 : ℂ) else 1)
      rw [hmap_perm.prod_eq, h]
    rw [hlist_to_finset]
    -- Enlarge S to an interval Finset.Icc a b with p a = 0 and p (b + 1) = 0, then telescope!
    by_cases hne : S.Nonempty
    · set a : ℤ := S.min' hne - 1
      set b : ℤ := S.max' hne + 1
      have hsubI : S ⊆ Finset.Icc a b := by
        intro x hx
        exact Finset.mem_Icc.mpr ⟨by linarith [Finset.min'_le S x hx], by linarith [Finset.le_max' S x hx]⟩
      have hext : ∏ j ∈ S, (if isInPlane (p j) != isInPlane (p (j + 1)) then (-1 : ℂ) else 1) =
          ∏ j ∈ Finset.Icc a b, (if isInPlane (p j) != isInPlane (p (j + 1)) then (-1 : ℂ) else 1) := by
        apply Finset.prod_subset hsubI
        intro j _ hj
        have hpj : p j = 0 := Finsupp.notMem_support_iff.mp fun hx =>
          hj (hpS (Finset.mem_union_left _ hx))
        have hpj1 : p (j + 1) = 0 := Finsupp.notMem_support_iff.mp fun hx =>
          hj (hpS (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + 1, hx, by omega⟩)))
        simp [hpj, hpj1, isInPlane]
      rw [hext]
      let sgn : Bool → ℂ := fun x => if x then -1 else 1
      have hxor : ∀ x y : Bool, (if x != y then (-1 : ℂ) else 1) = sgn x * sgn y := by
        intro x y; cases x <;> cases y <;> simp [sgn]
      have htelescope : ∀ (lo : ℤ) (n : ℕ),
          ∏ j ∈ Finset.Ico lo (lo + n), (sgn (isInPlane (p j)) * sgn (isInPlane (p (j + 1)))) =
            sgn (isInPlane (p lo)) * sgn (isInPlane (p (lo + n))) := by
        intro lo n
        induction n with
        | zero => simp [sgn]; cases isInPlane (p lo) <;> norm_num
        | succ n ih =>
          have hIco : Finset.Ico lo (lo + (n + 1 : ℕ)) = insert (lo + n) (Finset.Ico lo (lo + n)) := by
            ext x; simp [Finset.mem_Ico]; omega
          have hnotmem : lo + (n : ℤ) ∉ Finset.Ico lo (lo + n) := by simp [Finset.mem_Ico]
          rw [hIco, Finset.prod_insert hnotmem, ih]
          have hadd : lo + (n : ℤ) + 1 = lo + ((n + 1 : ℕ) : ℤ) := by omega
          rw [hadd]
          have hsq : sgn (isInPlane (p (lo + n))) * sgn (isInPlane (p (lo + n))) = 1 := by
            cases isInPlane (p (lo + n)) <;> simp [sgn]
          calc sgn (isInPlane (p (lo + n))) * sgn (isInPlane (p (lo + ↑(n + 1)))) *
                (sgn (isInPlane (p lo)) * sgn (isInPlane (p (lo + n))))
              = (sgn (isInPlane (p (lo + n))) * sgn (isInPlane (p (lo + n)))) *
                (sgn (isInPlane (p lo)) * sgn (isInPlane (p (lo + ↑(n + 1))))) := by ring
            _ = _ := by rw [hsq, one_mul]
      have hlen : ∃ n : ℕ, b + 1 = a + n := ⟨(b + 1 - a).toNat, by
        have : a ≤ b := by linarith [Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne)]
        omega⟩
      rcases hlen with ⟨n, hn⟩
      have hIeq : Finset.Icc a b = Finset.Ico a (a + n) := by
        ext x; simp [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIeq]
      simp_rw [hxor]
      rw [htelescope a n, ← hn]
      have hpa : p a = 0 := Finsupp.notMem_support_iff.mp fun hx => by
        have := Finset.min'_le S a (hpS (Finset.mem_union_left _ hx)); omega
      have hpb : p (b + 1) = 0 := Finsupp.notMem_support_iff.mp fun hx => by
        have := Finset.le_max' S (b + 1) (hpS (Finset.mem_union_left _ hx)); omega
      simp [hpa, hpb, isInPlane, sgn]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  exact ⟨hph, h2⟩

end PauliAlgebra

/-! ## Section 7: Linear extension `conjD` and range lemmas -/

section ConjDOp

/-- Linear extension of `conjDPauli` to `LocalOpInf`. -/
noncomputable def conjD (A : LocalOpInf) : LocalOpInf :=
  A.sum fun p c => c • conjDPauli p

lemma conjD_zero : conjD 0 = 0 := by simp [conjD]

lemma conjD_add (A B : LocalOpInf) : conjD (A + B) = conjD A + conjD B := by
  unfold conjD
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

lemma conjD_single (p : PauliStringInf) (c : ℂ) :
    conjD (Finsupp.single p c) = c • conjDPauli p := by
  unfold conjD
  exact Finsupp.sum_single_index (zero_smul _ _)

lemma conjD_smul (c : ℂ) (A : LocalOpInf) : conjD (c • A) = c • conjD A := by
  induction A using Finsupp.induction_linear with
  | zero => simp [conjD_zero]
  | add x y hx hy => simp [conjD_add, smul_add, hx, hy]
  | single p a =>
    rw [Finsupp.smul_single, smul_eq_mul, conjD_single, conjD_single, smul_smul]

lemma conjD_sub (A B : LocalOpInf) : conjD (A - B) = conjD A - conjD B := by
  rw [sub_eq_add_neg, conjD_add, show -B = (-1 : ℂ) • B by simp, conjD_smul, neg_one_smul,
      sub_eq_add_neg]

lemma conjD_one : conjD oneOp = oneOp := by
  rw [oneOp, conjD_single, one_smul, conjDPauli_eq_single_pair, conjDPauliPair_zero]

lemma conjD_pauliOp (j : ℤ) (a : Fin 4) : conjD (pauliOp j a) = conjDPauli (pauliSite j a) := by
  rw [pauliOp, conjD_single, one_smul]

lemma conjD_localMul (A B : LocalOpInf) :
    conjD (localMul A B) = localMul (conjD A) (conjD B) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [conjD_zero, localMul_zero_left]
  | add x y hx hy => simp [conjD_add, localMul_add_left, hx, hy]
  | single p a =>
    induction B using Finsupp.induction_linear with
    | zero => simp [conjD_zero, localMul_zero_right]
    | add x y hx hy => simp [conjD_add, localMul_add_right, hx, hy]
    | single q b =>
      rw [conjD_single, conjD_single, localMul_single_single, conjD_single,
          localMul_smul_left, localMul_smul_right,
          conjDPauli_eq_single_pair p, conjDPauli_eq_single_pair q,
          conjDPauli_eq_single_pair (pauliStringMul p q).2,
          localMul_single_single]
      have hmul := conjDPauliPair_pauliStringMul p q
      dsimp only at hmul
      rw [Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single]
      simp only [smul_eq_mul]
      have h1 : (conjDPauliPair (pauliStringMul p q).2).2 =
          (pauliStringMul (conjDPauliPair p).2 (conjDPauliPair q).2).2 := hmul.2
      have h2 : (pauliStringMul p q).1 * (conjDPauliPair (pauliStringMul p q).2).1 =
          (conjDPauliPair p).1 * (conjDPauliPair q).1 *
            (pauliStringMul (conjDPauliPair p).2 (conjDPauliPair q).2).1 := hmul.1
      rw [h1]
      congr 1
      calc a * b * (pauliStringMul p q).1 * (conjDPauliPair (pauliStringMul p q).2).1
          = a * b * ((pauliStringMul p q).1 * (conjDPauliPair (pauliStringMul p q).2).1) := by ring
        _ = a * b * ((conjDPauliPair p).1 * (conjDPauliPair q).1 *
              (pauliStringMul (conjDPauliPair p).2 (conjDPauliPair q).2).1) := by rw [h2]
        _ = _ := by ring

lemma star_conjDPauliPair_fst (p : PauliStringInf) :
    star (conjDPauliPair p).1 = (conjDPauliPair p).1 := by
  have haux : ∀ (l : List ℤ) (q : PauliStringInf),
      star (applyBonds l q).1 = (applyBonds l q).1 := by
    intro l
    induction l with
    | nil => intro q; simp [applyBonds]
    | cons j l ih =>
      intro q
      rw [applyBonds_cons]
      have h1 : star (conjDBond j q).1 = (conjDBond j q).1 := by
        unfold conjDBond
        split_ifs with h
        · dsimp only
          have hq1 : (pauliStringMul q (pauliSite j 3)).1 = pauliMulPhase (q j) 3 :=
            pauliStringMul_pauliSite_right q j 3
          have hq2 : (pauliStringMul (pauliStringMul q (pauliSite j 3)).2 (pauliSite (j + 1) 3)).1 =
              pauliMulPhase (q (j + 1)) 3 := by
            have h2s := pauliStringMul_pauliSite_right (pauliStringMul q (pauliSite j 3)).2 (j + 1) 3
            have hval : (pauliStringMul q (pauliSite j 3)).2 (j + 1) = q (j + 1) := by
              rw [pauliStringMul_snd_apply]; simp [pauliSite, show j + 1 ≠ j by omega, pauliMulIdx_zero_right]
            rw [h2s, hval]
          rw [hq1, hq2]
          have hne : isInPlane (q j) ≠ isInPlane (q (j + 1)) := by simpa using h
          generalize hqj : q j = a
          generalize hqj1 : q (j + 1) = b
          rw [hqj, hqj1] at hne
          fin_cases a <;> fin_cases b <;>
            simp_all [isInPlane, pauliMulPhase]
        · simp
      rw [star_mul, mul_comm, h1, ih]
  exact haux _ p

lemma conjDPauliPair_fst_sq (p : PauliStringInf) :
    (conjDPauliPair p).1 * (conjDPauliPair p).1 = 1 := by
  have hreal := star_conjDPauliPair_fst p
  have hnorm := norm_conjDPauliPair_fst p
  have hc := Complex.mul_conj (conjDPauliPair p).1
  change (conjDPauliPair p).1 * star (conjDPauliPair p).1 = _ at hc
  rw [hreal, Complex.normSq_eq_norm_sq, hnorm] at hc
  simpa using hc

lemma conjDPauliPair_fst_eq_one_or_neg_one (p : PauliStringInf) :
    (conjDPauliPair p).1 = 1 ∨ (conjDPauliPair p).1 = -1 :=
  sq_eq_one_iff.mp (by simpa [sq] using conjDPauliPair_fst_sq p)

lemma conjD_localStar (A : LocalOpInf) :
    conjD (localStar A) = localStar (conjD A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [conjD_zero, localStar_zero]
  | add x y hx hy => simp [conjD_add, localStar_add, hx, hy]
  | single p a =>
    rw [localStar_single, conjD_single, conjD_single, localStar_smul,
        conjDPauli_eq_single_pair p, localStar_single]
    congr 2
    exact (star_conjDPauliPair_fst p).symm

lemma conjD_invol (A : LocalOpInf) : conjD (conjD A) = A := by
  induction A using Finsupp.induction_linear with
  | zero => simp [conjD_zero]
  | add x y hx hy => simp [conjD_add, hx, hy]
  | single p a =>
    rw [conjD_single, conjD_smul, conjDPauli_eq_single_pair p,
        show Finsupp.single (conjDPauliPair p).2 (conjDPauliPair p).1 =
          (conjDPauliPair p).1 • Finsupp.single (conjDPauliPair p).2 1 by
          rw [Finsupp.smul_single]; simp,
        conjD_smul, conjD_single, one_smul,
        conjDPauli_eq_single_pair (conjDPauliPair p).2, smul_smul]
    have hinv := conjDPauliPair_invol p
    dsimp only at hinv
    rw [Finsupp.smul_single, smul_eq_mul, mul_assoc, hinv.1, hinv.2, mul_one]

lemma conjD_shiftOpInf (k : ℤ) (A : LocalOpInf) :
    conjD (shiftOpInf k A) = shiftOpInf k (conjD A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [conjD_zero, shiftOpInf_zero]
  | add x y hx hy => simp [conjD_add, shiftOpInf_add, hx, hy]
  | single p a =>
    rw [shiftOpInf_single, conjD_single, conjD_single, shiftOpInf_smul,
        conjDPauli_eq_single_pair, conjDPauli_eq_single_pair, shiftOpInf_single,
        conjDPauliPair_shiftPauli]

lemma conjD_pauliOp_Z (j : ℤ) : conjD (pauliOp j 3) = pauliOp j 3 := by
  rw [conjD_pauliOp, conjDPauli_eq_single_pair, conjDPauliPair_Z]; rfl

lemma conjDPauliPair_invol' (p : PauliStringInf) :
    (conjDPauliPair p).1 * (conjDPauliPair (conjDPauliPair p).2).1 = 1 ∧
    (conjDPauliPair (conjDPauliPair p).2).2 = p :=
  conjDPauliPair_invol p

lemma conjD_apply (A : LocalOpInf) (q : PauliStringInf) :
    conjD A q = (conjDPauliPair q).1 * A (conjDPauliPair q).2 := by
  induction A using Finsupp.induction_linear with
  | zero => simp [conjD_zero]
  | add x y hx hy => simp [conjD_add, hx, hy, mul_add]
  | single p a =>
    rw [conjD_single, conjDPauli_eq_single_pair p]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : (conjDPauliPair p).2 = q
    · have hp : p = (conjDPauliPair q).2 := by
        have hinv := (conjDPauliPair_invol' p).2
        rw [h] at hinv; exact hinv.symm
      have hph : (conjDPauliPair p).1 = (conjDPauliPair q).1 := by
        have h1 := (conjDPauliPair_invol' p).1
        rw [h] at h1
        rcases conjDPauliPair_fst_eq_one_or_neg_one q with hq1 | hq1
        · rw [hq1] at h1 ⊢; linear_combination h1
        · rw [hq1] at h1 ⊢; linear_combination -h1
      rw [ite_eq_left h, ite_eq_left hp, hph, mul_comm]
    · have hp : p ≠ (conjDPauliPair q).2 := by
        intro hp; apply h
        have hinv := (conjDPauliPair_invol' q).2
        rw [← hp] at hinv; exact hinv
      rw [ite_eq_right h, ite_eq_right hp, mul_zero, mul_zero]


end ConjDOp
end StrongETHCircuits.NoLocalCons
