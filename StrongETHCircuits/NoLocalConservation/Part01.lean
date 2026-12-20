import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic

/-!
# Absence of Local Conservation Laws on the `J = π/4` Plane (`thm:nointeg`)

Formal proof of part (3) of `main_theorem_cz_failure`:
- `lem_glider`: No nonzero traceless local operator satisfies `α(H) = S(H)` when `cos(2b) ≠ 0`.
- `lem_star`: No solution to the unitary boundary equation `(⋆_{n,w})` for `n ≥ 1`.
- `main1_part3_no_local_conservation`: Infinite-chain and finite-ring (`L ≥ 2W + 3`) absence of
  local translation-invariant conservation laws for `U_{b,h}` when
  `cos(2b) * sin(2b) * sin(2h) ≠ 0`.
-/

open scoped BigOperators Matrix ComplexConjugate

namespace StrongETHCircuits.NoLocalCons

section PauliAlgebra

/-! ## 1. Single-Site Pauli Multiplication & `PauliStringInf` Algebra -/

lemma pauliSite_zero (j : ℤ) : pauliSite j 0 = 0 := by
  simp [pauliSite]

lemma pauliSite_ne_zero {j : ℤ} {a : Fin 4} (ha : a ≠ 0) :
    pauliSite j a = Finsupp.single j a := by
  simp [pauliSite, ha]

@[simp]
lemma pauliSite_apply_same (j : ℤ) (a : Fin 4) : pauliSite j a j = a := by
  by_cases ha : a = 0
  · subst ha; simp [pauliSite]
  · simp [pauliSite, ha]

lemma pauliSite_apply_ne {j k : ℤ} (h : k ≠ j) (a : Fin 4) : pauliSite j a k = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [pauliSite]
  · simp [pauliSite, ha, Finsupp.single_eq_of_ne h]

lemma pauliSite_support_subset (j : ℤ) (a : Fin 4) : (pauliSite j a).support ⊆ {j} := by
  intro k hk
  by_contra hne
  have hkj : k ≠ j := by simpa using hne
  exact (Finsupp.mem_support_iff.mp hk) (pauliSite_apply_ne hkj a)

lemma pauliMulIdx_zero_left (a : Fin 4) : pauliMulIdx 0 a = a := by
  fin_cases a <;> rfl

lemma pauliMulIdx_zero_right (a : Fin 4) : pauliMulIdx a 0 = a := by
  fin_cases a <;> rfl

lemma pauliMulIdx_self (a : Fin 4) : pauliMulIdx a a = 0 := by
  fin_cases a <;> rfl

lemma pauliMulIdx_comm (a b : Fin 4) : pauliMulIdx a b = pauliMulIdx b a := by
  fin_cases a <;> fin_cases b <;> rfl

lemma pauliMulIdx_assoc (a b c : Fin 4) :
    pauliMulIdx (pauliMulIdx a b) c = pauliMulIdx a (pauliMulIdx b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

lemma pauliMulPhase_zero_left (a : Fin 4) : pauliMulPhase 0 a = 1 := by
  fin_cases a <;> rfl

lemma pauliMulPhase_zero_right (a : Fin 4) : pauliMulPhase a 0 = 1 := by
  fin_cases a <;> rfl

lemma pauliMulPhase_self (a : Fin 4) : pauliMulPhase a a = 1 := by
  fin_cases a <;> rfl

lemma pauliMulPhase_assoc (a b c : Fin 4) :
    pauliMulPhase a b * pauliMulPhase (pauliMulIdx a b) c =
      pauliMulPhase b c * pauliMulPhase a (pauliMulIdx b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [pauliMulPhase, pauliMulIdx]

lemma pauliMulPhase_conj (a b : Fin 4) :
    conj (pauliMulPhase a b) = pauliMulPhase b a := by
  fin_cases a <;> fin_cases b <;> simp [pauliMulPhase]

lemma pauliMulPhase_mul_swap (a b : Fin 4) :
    pauliMulPhase a b * pauliMulPhase b a = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliMulPhase]

lemma norm_pauliMulPhase (a b : Fin 4) : ‖pauliMulPhase a b‖ = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliMulPhase]

lemma pauliMulPhase_ne_zero (a b : Fin 4) : pauliMulPhase a b ≠ 0 := by
  intro h
  have := norm_pauliMulPhase a b
  rw [h, norm_zero] at this
  norm_num at this

/-- Commutation sign of two single-qubit Paulis: `1` if they commute, `-1` if they anticommute. -/
def pauliCommSign (a b : Fin 4) : ℂ :=
  if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

lemma pauliMulPhase_eq_comm_mul (a b : Fin 4) :
    pauliMulPhase a b = pauliCommSign a b * pauliMulPhase b a := by
  fin_cases a <;> fin_cases b <;> simp [pauliMulPhase, pauliCommSign]

lemma pauliCommSign_Z (a : Fin 4) :
    pauliCommSign a 3 = if isInPlane a then -1 else 1 := by
  fin_cases a <;> simp [pauliCommSign, isInPlane]

lemma isInPlane_pauliMulIdx (a b : Fin 4) :
    isInPlane (pauliMulIdx a b) = (isInPlane a != isInPlane b) := by
  fin_cases a <;> fin_cases b <;> rfl

lemma isInPlane_pauliMulIdx_Z (a : Fin 4) :
    isInPlane (pauliMulIdx a 3) = isInPlane a := by
  fin_cases a <;> rfl

lemma pauliStringMul_fst_eq (p q : PauliStringInf) {S : Finset ℤ}
    (hp : p.support ⊆ S) (hq : q.support ⊆ S) :
    (pauliStringMul p q).1 = ∏ j ∈ S, pauliMulPhase (p j) (q j) := by
  dsimp only [pauliStringMul]
  apply Finset.prod_subset (Finset.union_subset hp hq)
  intro j _ hj
  have hp0 : p j = 0 := by
    by_contra h
    exact hj (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
  have hq0 : q j = 0 := by
    by_contra h
    exact hj (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h))
  rw [hp0, hq0, pauliMulPhase_zero_left]

lemma pauliStringMul_snd_apply (p q : PauliStringInf) (k : ℤ) :
    (pauliStringMul p q).2 k = pauliMulIdx (p k) (q k) := by
  dsimp only [pauliStringMul]
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ p.support ∪ q.support
  · rw [Finset.sum_eq_single k]
    · exact pauliSite_apply_same k _
    · intro j _ hjk
      exact pauliSite_apply_ne (Ne.symm hjk) _
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · have hp0 : p k = 0 := by
        by_contra h; exact hk (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
      have hq0 : q k = 0 := by
        by_contra h; exact hk (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h))
      rw [hp0, hq0, pauliMulIdx_zero_left]
    · intro j hj
      have hkj : k ≠ j := fun h => hk (h ▸ hj)
      exact pauliSite_apply_ne hkj _

lemma pauliStringMul_snd_support_subset (p q : PauliStringInf) :
    (pauliStringMul p q).2.support ⊆ p.support ∪ q.support := by
  intro k hk
  rw [Finsupp.mem_support_iff, pauliStringMul_snd_apply] at hk
  by_contra h
  have hp0 : p k = 0 := by
    by_contra hp; exact h (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hp))
  have hq0 : q k = 0 := by
    by_contra hq; exact h (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hq))
  rw [hp0, hq0, pauliMulIdx_zero_left] at hk
  exact hk rfl

lemma pauliStringMul_zero_left (p : PauliStringInf) : pauliStringMul 0 p = (1, p) := by
  apply Prod.ext
  · simp [pauliStringMul, pauliMulPhase_zero_left]
  · ext k; simp [pauliStringMul_snd_apply, pauliMulIdx_zero_left]

lemma pauliStringMul_zero_right (p : PauliStringInf) : pauliStringMul p 0 = (1, p) := by
  apply Prod.ext
  · simp [pauliStringMul, pauliMulPhase_zero_right]
  · ext k; simp [pauliStringMul_snd_apply, pauliMulIdx_zero_right]

lemma pauliStringMul_self (p : PauliStringInf) : pauliStringMul p p = (1, 0) := by
  apply Prod.ext
  · simp [pauliStringMul, pauliMulPhase_self]
  · ext k; simp [pauliStringMul_snd_apply, pauliMulIdx_self]

lemma pauliStringMul_snd_comm (p q : PauliStringInf) :
    (pauliStringMul p q).2 = (pauliStringMul q p).2 := by
  ext k
  rw [pauliStringMul_snd_apply, pauliStringMul_snd_apply, pauliMulIdx_comm]

lemma pauliStringMul_fst_conj (p q : PauliStringInf) :
    conj (pauliStringMul p q).1 = (pauliStringMul q p).1 := by
  unfold pauliStringMul
  simp only [map_prod, pauliMulPhase_conj, Finset.union_comm]

lemma pauliStringMul_fst_mul_swap (p q : PauliStringInf) :
    (pauliStringMul p q).1 * (pauliStringMul q p).1 = 1 := by
  rw [pauliStringMul_fst_eq p q (Finset.subset_union_left) (Finset.subset_union_right),
      pauliStringMul_fst_eq q p (Finset.subset_union_right) (Finset.subset_union_left),
      ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  exact pauliMulPhase_mul_swap (p j) (q j)

lemma norm_pauliStringMul_fst (p q : PauliStringInf) : ‖(pauliStringMul p q).1‖ = 1 := by
  unfold pauliStringMul
  simp only [norm_prod, norm_pauliMulPhase, Finset.prod_const_one]

lemma pauliStringMul_snd_eq_zero_iff (p q : PauliStringInf) :
    (pauliStringMul p q).2 = 0 ↔ p = q := by
  constructor
  · intro h
    ext k
    have hk : pauliMulIdx (p k) (q k) = 0 := by
      have := congrArg (fun f : PauliStringInf => f k) h
      rwa [pauliStringMul_snd_apply] at this
    generalize p k = a at hk
    generalize q k = b at hk
    fin_cases a <;> fin_cases b <;> simp [pauliMulIdx] at hk ⊢
  · rintro rfl; exact congrArg Prod.snd (pauliStringMul_self p)

lemma pauliStringMul_assoc (p q r : PauliStringInf) :
    let (p1, pq) := pauliStringMul p q
    let (p2, pqr) := pauliStringMul pq r
    let (q1, qr) := pauliStringMul q r
    let (q2, pqr') := pauliStringMul p qr
    p1 * p2 = q1 * q2 ∧ pqr = pqr' := by
  dsimp only
  set S : Finset ℤ := p.support ∪ q.support ∪ r.support
  have hpS : p.support ⊆ S := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hqS : q.support ⊆ S := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hrS : r.support ⊆ S := Finset.subset_union_right
  have hpqS : (pauliStringMul p q).2.support ⊆ S :=
    Finset.Subset.trans (pauliStringMul_snd_support_subset p q) (Finset.union_subset hpS hqS)
  have hqrS : (pauliStringMul q r).2.support ⊆ S :=
    Finset.Subset.trans (pauliStringMul_snd_support_subset q r) (Finset.union_subset hqS hrS)
  constructor
  · rw [pauliStringMul_fst_eq p q hpS hqS,
        pauliStringMul_fst_eq (pauliStringMul p q).2 r hpqS hrS,
        pauliStringMul_fst_eq q r hqS hrS,
        pauliStringMul_fst_eq p (pauliStringMul q r).2 hpS hqrS,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [pauliStringMul_snd_apply, pauliStringMul_snd_apply]
    exact pauliMulPhase_assoc (p j) (q j) (r j)
  · ext k
    simp only [pauliStringMul_snd_apply, pauliMulIdx_assoc]

lemma pauliStringMul_pauliSite_right (p : PauliStringInf) (j : ℤ) (a : Fin 4) :
    (pauliStringMul p (pauliSite j a)).1 = pauliMulPhase (p j) a := by
  rw [pauliStringMul_fst_eq p (pauliSite j a) Finset.subset_union_left Finset.subset_union_right]
  by_cases hj : j ∈ p.support ∪ (pauliSite j a).support
  · rw [Finset.prod_eq_single j]
    · simp [pauliSite_apply_same]
    · intro k _ hkj
      rw [pauliSite_apply_ne hkj a, pauliMulPhase_zero_right]
    · intro h; exact absurd hj h
  · have hpj : p j = 0 := by
      by_contra h; exact hj (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
    rw [hpj, pauliMulPhase_zero_left]
    apply Finset.prod_eq_one
    intro k hk
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    rw [pauliSite_apply_ne hkj a, pauliMulPhase_zero_right]

lemma pauliStringMul_pauliSite_left (j : ℤ) (a : Fin 4) (p : PauliStringInf) :
    (pauliStringMul (pauliSite j a) p).1 = pauliMulPhase a (p j) := by
  have := congrArg conj (pauliStringMul_pauliSite_right p j a)
  rw [pauliStringMul_fst_conj, pauliMulPhase_conj] at this
  exact this

/-! ## 2. `LocalOpInf` Algebra, Star, and Hilbert-Schmidt Norm -/

noncomputable def oneOp : LocalOpInf := Finsupp.single 0 1

noncomputable def pauliOp (j : ℤ) (a : Fin 4) : LocalOpInf :=
  Finsupp.single (pauliSite j a) 1

lemma localMul_single_single (p q : PauliStringInf) (a b : ℂ) :
    localMul (Finsupp.single p a) (Finsupp.single q b) =
      Finsupp.single (pauliStringMul p q).2 (a * b * (pauliStringMul p q).1) := by
  simp [localMul, Finsupp.sum_single_index]

lemma localMul_zero_left (A : LocalOpInf) : localMul 0 A = 0 := by
  simp [localMul]

lemma localMul_zero_right (A : LocalOpInf) : localMul A 0 = 0 := by
  simp [localMul]

lemma localMul_add_left (A B C : LocalOpInf) :
    localMul (A + B) C = localMul A C + localMul B C := by
  unfold localMul
  apply Finsupp.sum_add_index'
  · intro p; simp
  · intro p c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun q _ => ?_
    simp [add_mul, Finsupp.single_add]

lemma localMul_add_right (A B C : LocalOpInf) :
    localMul A (B + C) = localMul A B + localMul A C := by
  unfold localMul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p _ => ?_
  apply Finsupp.sum_add_index'
  · intro q; simp
  · intro q c₁ c₂
    simp [mul_add, add_mul, Finsupp.single_add]

lemma localMul_smul_left (c : ℂ) (A B : LocalOpInf) :
    localMul (c • A) B = c • localMul A B := by
  unfold localMul
  rw [Finsupp.smul_sum]
  rw [Finsupp.sum_smul_index' (by intro p; simp)]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun q _ => ?_
  simp [mul_assoc, Finsupp.smul_single]

lemma localMul_smul_right (c : ℂ) (A B : LocalOpInf) :
    localMul A (c • B) = c • localMul A B := by
  unfold localMul
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Finsupp.smul_sum]
  rw [Finsupp.sum_smul_index' (by intro q; simp)]
  refine Finsupp.sum_congr fun q _ => ?_
  simp only [Finsupp.smul_single, smul_eq_mul]
  congr 1; ring

lemma localMul_one_left (A : LocalOpInf) : localMul oneOp A = A := by
  unfold oneOp localMul
  rw [Finsupp.sum_single_index (by simp)]
  conv_rhs => rw [← Finsupp.sum_single A]
  refine Finsupp.sum_congr fun q _ => ?_
  simp [pauliStringMul_zero_left]

lemma localMul_one_right (A : LocalOpInf) : localMul A oneOp = A := by
  unfold oneOp localMul
  conv_rhs => rw [← Finsupp.sum_single A]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  simp [pauliStringMul_zero_right]

lemma localMul_sub_left (A B C : LocalOpInf) :
    localMul (A - B) C = localMul A C - localMul B C := by
  have : A - B = A + (-1 : ℂ) • B := by simp [sub_eq_add_neg]
  rw [this, localMul_add_left, localMul_smul_left]; simp [sub_eq_add_neg]

lemma localMul_sub_right (A B C : LocalOpInf) :
    localMul A (B - C) = localMul A B - localMul A C := by
  have : B - C = B + (-1 : ℂ) • C := by simp [sub_eq_add_neg]
  rw [this, localMul_add_right, localMul_smul_right]; simp [sub_eq_add_neg]

lemma localMul_neg_left (A B : LocalOpInf) : localMul (-A) B = -localMul A B := by
  have : -A = (-1 : ℂ) • A := by simp
  rw [this, localMul_smul_left]; simp

lemma localMul_neg_right (A B : LocalOpInf) : localMul A (-B) = -localMul A B := by
  have : -B = (-1 : ℂ) • B := by simp
  rw [this, localMul_smul_right]; simp

lemma localMul_assoc (A B C : LocalOpInf) :
    localMul (localMul A B) C = localMul A (localMul B C) := by
  refine Finsupp.induction_linear A (by simp [localMul_zero_left]) (fun A₁ A₂ h₁ h₂ => ?_) ?_
  · rw [localMul_add_left, localMul_add_left, localMul_add_left, h₁, h₂]
  intro p a
  refine Finsupp.induction_linear B (by simp [localMul_zero_left, localMul_zero_right])
    (fun B₁ B₂ h₁ h₂ => ?_) ?_
  · rw [localMul_add_right, localMul_add_left, localMul_add_left, localMul_add_right, h₁, h₂]
  intro q b
  refine Finsupp.induction_linear C (by simp [localMul_zero_right])
    (fun C₁ C₂ h₁ h₂ => ?_) ?_
  · rw [localMul_add_right, localMul_add_right, localMul_add_right, h₁, h₂]
  intro r c
  rw [localMul_single_single, localMul_single_single, localMul_single_single, localMul_single_single]
  have h := pauliStringMul_assoc p q r
  dsimp only at h
  rw [h.2]
  congr 1
  calc a * b * (pauliStringMul p q).1 * c * (pauliStringMul (pauliStringMul p q).2 r).1
      = a * b * c * ((pauliStringMul p q).1 * (pauliStringMul (pauliStringMul p q).2 r).1) := by ring
    _ = a * b * c * ((pauliStringMul q r).1 * (pauliStringMul p (pauliStringMul q r).2).1) := by rw [h.1]
    _ = a * (b * c * (pauliStringMul q r).1) * (pauliStringMul p (pauliStringMul q r).2).1 := by ring

lemma localMul_sum_left {ι : Type*} (s : Finset ι) (f : ι → LocalOpInf) (B : LocalOpInf) :
    localMul (∑ i ∈ s, f i) B = ∑ i ∈ s, localMul (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localMul_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, localMul_add_left, ih, Finset.sum_insert hi]

lemma localMul_sum_right {ι : Type*} (s : Finset ι) (A : LocalOpInf) (f : ι → LocalOpInf) :
    localMul A (∑ i ∈ s, f i) = ∑ i ∈ s, localMul A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localMul_zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, localMul_add_right, ih, Finset.sum_insert hi]

lemma localStar_single (p : PauliStringInf) (c : ℂ) :
    localStar (Finsupp.single p c) = Finsupp.single p (conj c) := by
  simp [localStar, Finsupp.sum_single_index]

lemma localStar_apply (A : LocalOpInf) (p : PauliStringInf) :
    localStar A p = conj (A p) := by
  unfold localStar
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  by_cases hp : p ∈ A.support
  · rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [Finsupp.single_eq_of_ne (Ne.symm hqp)]
    · intro h; exact absurd hp h
  · rw [Finset.sum_eq_zero]
    · have h0 : A p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [h0]
    · intro q hq
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      exact Finsupp.single_eq_of_ne (Ne.symm hqp)

lemma localStar_zero : localStar 0 = 0 := by ext p; simp [localStar_apply]

lemma localStar_one : localStar oneOp = oneOp := by simp [oneOp, localStar_single]

lemma localStar_add (A B : LocalOpInf) : localStar (A + B) = localStar A + localStar B := by
  ext p; simp [localStar_apply]

lemma localStar_sub (A B : LocalOpInf) : localStar (A - B) = localStar A - localStar B := by
  ext p; simp [localStar_apply]

lemma localStar_neg (A : LocalOpInf) : localStar (-A) = -localStar A := by
  ext p; simp [localStar_apply]

lemma localStar_smul (c : ℂ) (A : LocalOpInf) : localStar (c • A) = conj c • localStar A := by
  ext p; simp [localStar_apply]

lemma localStar_localStar (A : LocalOpInf) : localStar (localStar A) = A := by
  ext p; simp [localStar_apply]

lemma localStar_localMul (A B : LocalOpInf) :
    localStar (localMul A B) = localMul (localStar B) (localStar A) := by
  refine Finsupp.induction_linear A (by simp [localMul_zero_left, localMul_zero_right, localStar_zero])
    (fun A₁ A₂ h₁ h₂ => ?_) ?_
  · rw [localMul_add_left, localStar_add, localStar_add, localMul_add_right, h₁, h₂]
  intro p a
  refine Finsupp.induction_linear B (by simp [localMul_zero_left, localMul_zero_right, localStar_zero])
    (fun B₁ B₂ h₁ h₂ => ?_) ?_
  · rw [localMul_add_right, localStar_add, localStar_add, localMul_add_left, h₁, h₂]
  intro q b
  rw [localMul_single_single, localStar_single, localStar_single, localStar_single,
      localMul_single_single, pauliStringMul_snd_comm q p]
  congr 1
  simp only [map_mul, pauliStringMul_fst_conj]
  ring

lemma localStar_pauliOp (j : ℤ) (a : Fin 4) : localStar (pauliOp j a) = pauliOp j a := by
  simp [pauliOp, localStar_single]

lemma pauliOp_sq (j : ℤ) (a : Fin 4) : localMul (pauliOp j a) (pauliOp j a) = oneOp := by
  simp [pauliOp, oneOp, localMul_single_single, pauliStringMul_self]

/-- Normalized Hilbert-Schmidt inner product `tr(A^* B)` on `LocalOpInf`. -/
noncomputable def hsInner (A B : LocalOpInf) : ℂ :=
  localMul (localStar A) B 0

/-- Squared normalized Hilbert-Schmidt norm `∑_p |A p|^2`. -/
noncomputable def hsNormSq (A : LocalOpInf) : ℝ :=
  ∑ p ∈ A.support, ‖A p‖ ^ 2

lemma hsInner_eq_sum (A B : LocalOpInf) :
    hsInner A B = ∑ p ∈ A.support, conj (A p) * B p := by
  unfold hsInner
  have hstar : localStar A = ∑ p ∈ A.support, Finsupp.single p (conj (A p)) := by
    ext r
    rw [localStar_apply, Finsupp.finsetSum_apply]
    by_cases hr : r ∈ A.support
    · rw [Finset.sum_eq_single r]
      · simp
      · intro p _ hpr; simp [Finsupp.single_eq_of_ne (Ne.symm hpr)]
      · intro h; exact absurd hr h
    · rw [Finset.sum_eq_zero]
      · have h0 : A r = 0 := Finsupp.notMem_support_iff.mp hr
        simp [h0]
      · intro p hp
        have hpr : p ≠ r := fun h => hr (h ▸ hp)
        exact Finsupp.single_eq_of_ne (Ne.symm hpr)
  rw [hstar, localMul_sum_left, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold localMul
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum, Finsupp.finsetSum_apply]
  by_cases hp : p ∈ B.support
  · rw [Finset.sum_eq_single p]
    · simp [pauliStringMul_self]
    · intro q _ hqp
      have hne : (pauliStringMul p q).2 ≠ 0 := by
        intro h; exact hqp ((pauliStringMul_snd_eq_zero_iff p q).mp h).symm
      exact Finsupp.single_eq_of_ne (Ne.symm hne)
    · intro h; exact absurd hp h
  · rw [Finset.sum_eq_zero]
    · have h0 : B p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [h0]
    · intro q hq
      have hne : (pauliStringMul p q).2 ≠ 0 := by
        intro h; exact hp ((pauliStringMul_snd_eq_zero_iff p q).mp h ▸ hq)
      exact Finsupp.single_eq_of_ne (Ne.symm hne)

lemma hsInner_self (A : LocalOpInf) : hsInner A A = (hsNormSq A : ℂ) := by
  rw [hsInner_eq_sum]
  unfold hsNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma hsNormSq_nonneg (A : LocalOpInf) : 0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hsNormSq_eq_zero_iff (A : LocalOpInf) : hsNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext p
    by_contra hp
    have hmem : p ∈ A.support := Finsupp.mem_support_iff.mpr hp
    have hpos : 0 < ‖A p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
    have hle : ‖A p‖ ^ 2 ≤ hsNormSq A :=
      Finset.single_le_sum (f := fun r => ‖A r‖ ^ 2) (fun _ _ => sq_nonneg _) hmem
    linarith
  · rintro rfl; simp [hsNormSq]

lemma hsNormSq_pos_iff (A : LocalOpInf) : 0 < hsNormSq A ↔ A ≠ 0 := by
  constructor
  · intro h h0; subst h0; simp [hsNormSq] at h
  · intro h
    exact lt_of_le_of_ne (hsNormSq_nonneg A) (Ne.symm fun hz => h ((hsNormSq_eq_zero_iff A).mp hz))

lemma hsNormSq_smul (c : ℂ) (A : LocalOpInf) : hsNormSq (c • A) = ‖c‖ ^ 2 * hsNormSq A := by
  by_cases hc : c = 0
  · subst hc; simp [hsNormSq]
  · unfold hsNormSq
    have hsupp : (c • A).support = A.support := by
      ext p; simp [Finsupp.mem_support_iff, hc]
    rw [hsupp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [mul_pow]

lemma hsNormSq_eq_sum_of_subset (A : LocalOpInf) {S : Finset PauliStringInf} (hS : A.support ⊆ S) :
    hsNormSq A = ∑ p ∈ S, ‖A p‖ ^ 2 := by
  unfold hsNormSq
  apply Finset.sum_subset hS
  intro p _ hp
  have h0 : A p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [h0]

lemma hsNormSq_eq_of_filter_eq (A : LocalOpInf) (P : PauliStringInf → Prop) [DecidablePred P]
    (h : hsNormSq (A.filter P) = hsNormSq A) : A.filter P = A := by
  have hadd : A.filter P + A.filter (fun p => ¬ P p) = A := by
    ext p; by_cases hp : P p <;> simp
  have hsplit : hsNormSq A = hsNormSq (A.filter P) + hsNormSq (A.filter fun p => ¬ P p) := by
    have hs1 : (A.filter P).support = A.support.filter P := by
      ext p; simp [Finsupp.mem_support_iff]
    have hs2 : (A.filter fun p => ¬ P p).support = A.support.filter (fun p => ¬ P p) := by
      ext p; simp [Finsupp.mem_support_iff]
    unfold hsNormSq
    rw [hs1, hs2]
    have : ∑ p ∈ A.support, ‖A p‖ ^ 2 =
        ∑ p ∈ A.support.filter P, ‖A p‖ ^ 2 + ∑ p ∈ A.support.filter (fun p => ¬ P p), ‖A p‖ ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not A.support P fun p => ‖A p‖ ^ 2).symm
    rw [this]
    congr 1
    · exact Finset.sum_congr rfl fun p hp => by
        simp [(Finset.mem_filter.mp hp).2]
    · exact Finset.sum_congr rfl fun p hp => by
        simp [(Finset.mem_filter.mp hp).2]
  have hzero : hsNormSq (A.filter fun p => ¬ P p) = 0 := by linarith
  have hneg0 : A.filter (fun p => ¬ P p) = 0 := (hsNormSq_eq_zero_iff _).mp hzero
  rw [hneg0, add_zero] at hadd
  exact hadd

lemma hsInner_eq_sum_of_subset (A B : LocalOpInf) {S : Finset PauliStringInf} (hS : A.support ⊆ S) :
    hsInner A B = ∑ p ∈ S, conj (A p) * B p := by
  rw [hsInner_eq_sum]
  apply Finset.sum_subset hS
  intro p _ hp
  have h0 : A p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [h0]

lemma hsInner_eq_trace_comm (A B : LocalOpInf) :
    localMul A B 0 = localMul B A 0 := by
  have h1 : localMul A B 0 = ∑ p ∈ A.support ∪ B.support, A p * B p := by
    have hA := hsInner_eq_sum_of_subset (localStar A) B (S := A.support ∪ B.support) (by
      intro p hp
      have : A p ≠ 0 := by
        have := Finsupp.mem_support_iff.mp hp
        rwa [localStar_apply, map_ne_zero] at this
      exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr this))
    unfold hsInner at hA
    rw [localStar_localStar] at hA
    rw [hA]
    refine Finset.sum_congr rfl fun p _ => by simp [localStar_apply]
  have h2 : localMul B A 0 = ∑ p ∈ A.support ∪ B.support, B p * A p := by
    have hB := hsInner_eq_sum_of_subset (localStar B) A (S := A.support ∪ B.support) (by
      intro p hp
      have : B p ≠ 0 := by
        have := Finsupp.mem_support_iff.mp hp
        rwa [localStar_apply, map_ne_zero] at this
      exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr this))
    unfold hsInner at hB
    rw [localStar_localStar] at hB
    rw [hB]
    refine Finset.sum_congr rfl fun p _ => by simp [localStar_apply]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun p _ => mul_comm (A p) (B p)

lemma hsNormSq_localMul_unitary_right (A U : LocalOpInf)
    (hU : localMul U (localStar U) = oneOp) :
    hsNormSq (localMul A U) = hsNormSq A := by
  have h : hsInner (localMul A U) (localMul A U) = hsInner A A := by
    unfold hsInner
    rw [localStar_localMul, localMul_assoc,
        hsInner_eq_trace_comm (localStar U) (localMul (localStar A) (localMul A U)),
        localMul_assoc, localMul_assoc, hU, localMul_one_right]
  rw [hsInner_self, hsInner_self] at h
  exact_mod_cast h

lemma hsNormSq_localMul_unitary_left (U A : LocalOpInf)
    (hU : localMul (localStar U) U = oneOp) :
    hsNormSq (localMul U A) = hsNormSq A := by
  have h : hsInner (localMul U A) (localMul U A) = hsInner A A := by
    unfold hsInner
    rw [localStar_localMul, localMul_assoc, ← localMul_assoc (localStar U) U A,
        hU, localMul_one_left]
  rw [hsInner_self, hsInner_self] at h
  exact_mod_cast h

/-! ## 3. Translations (`shiftPauli` and `shiftInf`) -/

lemma shiftPauli_apply (k : ℤ) (p : PauliStringInf) (j : ℤ) :
    shiftPauli k p j = p (j - k) := by
  unfold shiftPauli
  rw [Finsupp.mapDomain_apply]
  by_cases hj : j - k ∈ p.support
  · rw [Finsupp.sum_eq_single (j - k)]
    · simp [sub_add_cancel]
    · intro i _ hi
      have hne : i + k ≠ j := by omega
      exact Finsupp.single_eq_of_ne (Ne.symm hne)
    · intro h; simp
  · rw [Finsupp.sum]
    rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hj).symm
    · intro i hi
      have hne : i + k ≠ j := by
        intro heq; apply hj; have : i = j - k := by omega
        exact this ▸ hi
      exact Finsupp.single_eq_of_ne (Ne.symm hne)

lemma shiftPauli_zero (p : PauliStringInf) : shiftPauli 0 p = p := by
  ext j; simp [shiftPauli_apply]

lemma shiftPauli_add (k₁ k₂ : ℤ) (p : PauliStringInf) :
    shiftPauli k₁ (shiftPauli k₂ p) = shiftPauli (k₁ + k₂) p := by
  ext j; simp [shiftPauli_apply, sub_sub]

lemma shiftPauli_zero_op (k : ℤ) : shiftPauli k 0 = 0 := by
  simp [shiftPauli]

lemma shiftPauli_injective (k : ℤ) : Function.Injective (shiftPauli k) := by
  intro p q h
  ext j
  have := congrArg (fun f : PauliStringInf => f (j + k)) h
  simp only [shiftPauli_apply, add_sub_cancel_right] at this
  exact congrArg Fin.val this

lemma shiftPauli_eq_zero_iff (k : ℤ) (p : PauliStringInf) : shiftPauli k p = 0 ↔ p = 0 := by
  constructor
  · intro h; exact shiftPauli_injective k (by rw [h, shiftPauli_zero_op])
  · rintro rfl; exact shiftPauli_zero_op k

lemma shiftPauli_pauliSite (k j : ℤ) (a : Fin 4) :
    shiftPauli k (pauliSite j a) = pauliSite (j + k) a := by
  by_cases ha : a = 0
  · subst ha; simp [pauliSite, shiftPauli_zero_op]
  · simp [pauliSite, ha, shiftPauli]

lemma shiftPauli_support (k : ℤ) (p : PauliStringInf) :
    (shiftPauli k p).support = p.support.image (· + k) := by
  ext j
  simp only [Finsupp.mem_support_iff, shiftPauli_apply, Finset.mem_image]
  constructor
  · intro h; exact ⟨j - k, h, by ring⟩
  · rintro ⟨i, hi, rfl⟩; simpa using hi

lemma shiftPauli_pauliRange (k : ℤ) (p : PauliStringInf) :
    pauliRange (shiftPauli k p) = pauliRange p := by
  unfold pauliRange
  by_cases hp : p.support.Nonempty
  · have hsp : (shiftPauli k p).support.Nonempty := by
      rw [shiftPauli_support]; exact hp.image _
    rw [dite_eq_left hsp, dite_eq_left hp]
    have hmax : (shiftPauli k p).support.max' hsp = p.support.max' hp + k := by
      apply le_antisymm
      · apply Finset.max'_le
        intro j hj
        rw [shiftPauli_support, Finset.mem_image] at hj
        rcases hj with ⟨i, hi, rfl⟩
        linarith [Finset.le_max' p.support i hi]
      · apply Finset.le_max'
        rw [shiftPauli_support]
        exact Finset.mem_image_of_mem _ (Finset.max'_mem p.support hp)
    have hmin : (shiftPauli k p).support.min' hsp = p.support.min' hp + k := by
      apply le_antisymm
      · apply Finset.min'_le
        rw [shiftPauli_support]
        exact Finset.mem_image_of_mem _ (Finset.min'_mem p.support hp)
      · apply Finset.le_min'
        intro j hj
        rw [shiftPauli_support, Finset.mem_image] at hj
        rcases hj with ⟨i, hi, rfl⟩
        linarith [Finset.min'_le p.support i hi]
    rw [hmax, hmin]
    congr 1; ring
  · have hsp : ¬ (shiftPauli k p).support.Nonempty := by
      rw [shiftPauli_support]
      intro ⟨j, hj⟩
      rcases Finset.mem_image.mp hj with ⟨i, hi, _⟩
      exact hp ⟨i, hi⟩
    rw [dite_eq_right hsp, dite_eq_right hp]

lemma shiftPauli_pauliStringMul (k : ℤ) (p q : PauliStringInf) :
    pauliStringMul (shiftPauli k p) (shiftPauli k q) =
      ((pauliStringMul p q).1, shiftPauli k (pauliStringMul p q).2) := by
  apply Prod.ext
  · have hs : (shiftPauli k p).support ∪ (shiftPauli k q).support =
        (p.support ∪ q.support).image (· + k) := by
      rw [shiftPauli_support, shiftPauli_support, Finset.image_union]
    dsimp only [pauliStringMul]
    rw [hs, Finset.prod_image (fun _ _ _ _ h => by omega)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [shiftPauli_apply]
  · ext j
    simp [pauliStringMul_snd_apply, shiftPauli_apply]

/-! ## 4. Shift Operator on `LocalOpInf` and Single-Bond `conjDBond` -/

noncomputable def shiftOpInf (k : ℤ) (A : LocalOpInf) : LocalOpInf :=
  A.sum fun p c => Finsupp.single (shiftPauli k p) c

lemma shiftOpInf_one (A : LocalOpInf) : shiftOpInf 1 A = shiftInf A := rfl

lemma shiftOpInf_single (k : ℤ) (p : PauliStringInf) (c : ℂ) :
    shiftOpInf k (Finsupp.single p c) = Finsupp.single (shiftPauli k p) c := by
  simp [shiftOpInf, Finsupp.sum_single_index]

lemma shiftOpInf_apply (k : ℤ) (A : LocalOpInf) (p : PauliStringInf) :
    shiftOpInf k A p = A (shiftPauli (-k) p) := by
  unfold shiftOpInf
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  by_cases hp : shiftPauli (-k) p ∈ A.support
  · rw [Finset.sum_eq_single (shiftPauli (-k) p)]
    · simp [shiftPauli_add, shiftPauli_zero]
    · intro q _ hq
      have hne : shiftPauli k q ≠ p := by
        intro h
        apply hq
        have := congrArg (shiftPauli (-k)) h
        simpa [shiftPauli_add, shiftPauli_zero] using this
      exact Finsupp.single_eq_of_ne (Ne.symm hne)
    · intro h; exact absurd hp h
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hp).symm
    · intro q hq
      have hne : shiftPauli k q ≠ p := by
        intro h
        apply hp
        have : q = shiftPauli (-k) p := by
          have := congrArg (shiftPauli (-k)) h
          simpa [shiftPauli_add, shiftPauli_zero] using this
        exact this ▸ hq
      exact Finsupp.single_eq_of_ne (Ne.symm hne)

lemma shiftOpInf_zero (k : ℤ) : shiftOpInf k 0 = 0 := by ext p; simp [shiftOpInf_apply]

lemma shiftOpInf_zero_shift (A : LocalOpInf) : shiftOpInf 0 A = A := by
  ext p; simp [shiftOpInf_apply, shiftPauli_zero]

lemma shiftOpInf_add_shift (k₁ k₂ : ℤ) (A : LocalOpInf) :
    shiftOpInf k₁ (shiftOpInf k₂ A) = shiftOpInf (k₁ + k₂) A := by
  ext p; simp [shiftOpInf_apply, shiftPauli_add, add_comm]

lemma shiftOpInf_add (k : ℤ) (A B : LocalOpInf) :
    shiftOpInf k (A + B) = shiftOpInf k A + shiftOpInf k B := by
  ext p; simp [shiftOpInf_apply]

lemma shiftOpInf_sub (k : ℤ) (A B : LocalOpInf) :
    shiftOpInf k (A - B) = shiftOpInf k A - shiftOpInf k B := by
  ext p; simp [shiftOpInf_apply]

lemma shiftOpInf_smul (k : ℤ) (c : ℂ) (A : LocalOpInf) :
    shiftOpInf k (c • A) = c • shiftOpInf k A := by
  ext p; simp [shiftOpInf_apply]

lemma shiftOpInf_localStar (k : ℤ) (A : LocalOpInf) :
    shiftOpInf k (localStar A) = localStar (shiftOpInf k A) := by
  ext p; simp [shiftOpInf_apply, localStar_apply]

lemma shiftOpInf_localMul (k : ℤ) (A B : LocalOpInf) :
    shiftOpInf k (localMul A B) = localMul (shiftOpInf k A) (shiftOpInf k B) := by
  refine Finsupp.induction_linear A (by simp [shiftOpInf_zero, localMul_zero_left])
    (fun A₁ A₂ h₁ h₂ => ?_) ?_
  · rw [localMul_add_left, shiftOpInf_add, shiftOpInf_add, localMul_add_left, h₁, h₂]
  intro p a
  refine Finsupp.induction_linear B (by simp [shiftOpInf_zero, localMul_zero_right])
    (fun B₁ B₂ h₁ h₂ => ?_) ?_
  · rw [localMul_add_right, shiftOpInf_add, shiftOpInf_add, localMul_add_right, h₁, h₂]
  intro q b
  rw [localMul_single_single, shiftOpInf_single, shiftOpInf_single, shiftOpInf_single,
      localMul_single_single, shiftPauli_pauliStringMul]

lemma shiftOpInf_pauliOp (k j : ℤ) (a : Fin 4) :
    shiftOpInf k (pauliOp j a) = pauliOp (j + k) a := by
  simp [pauliOp, shiftOpInf_single, shiftPauli_pauliSite]

lemma hsNormSq_shiftOpInf (k : ℤ) (A : LocalOpInf) :
    hsNormSq (shiftOpInf k A) = hsNormSq A := by
  unfold hsNormSq
  apply Finset.sum_bij (fun p _ => shiftPauli (-k) p)
  · intro p hp
    have := Finsupp.mem_support_iff.mp hp
    rw [shiftOpInf_apply] at this
    exact Finsupp.mem_support_iff.mpr this
  · intro p₁ _ p₂ _ h
    exact shiftPauli_injective (-k) h
  · intro q hq
    refine ⟨shiftPauli k q, ?_, by simp [shiftPauli_add, shiftPauli_zero]⟩
    rw [Finsupp.mem_support_iff, shiftOpInf_apply, shiftPauli_add]
    simpa [shiftPauli_zero] using Finsupp.mem_support_iff.mp hq
  · intro p _
    simp [shiftOpInf_apply]

/-! ## 5. Single-Bond Conjugation `conjDBond` and `conjD` -/

/-- Single-bond conjugation `D_{j,j+1}^* p D_{j,j+1}` on a Pauli string `p`. -/
noncomputable def conjDBond (j : ℤ) (p : PauliStringInf) : ℂ × PauliStringInf :=
  if isInPlane (p j) != isInPlane (p (j + 1)) then
    let (p1, q1) := pauliStringMul p (pauliSite j 3)
    let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
    (Complex.I * p1 * p2, q2)
  else (1, p)

lemma conjDBond_snd_apply (j : ℤ) (p : PauliStringInf) (k : ℤ) :
    (conjDBond j p).2 k =
      if isInPlane (p j) != isInPlane (p (j + 1)) then
        if k = j ∨ k = j + 1 then pauliMulIdx (p k) 3 else p k
      else p k := by
  unfold conjDBond
  split_ifs with h hk
  · dsimp only
    rw [pauliStringMul_snd_apply, pauliStringMul_snd_apply]
    rcases hk with rfl | rfl
    · rw [pauliSite_apply_same, pauliSite_apply_ne (by omega), pauliMulIdx_zero_right]
    · rw [pauliSite_apply_ne (by omega), pauliMulIdx_zero_right, pauliSite_apply_same]
  · dsimp only
    push Not at hk
    rw [pauliStringMul_snd_apply, pauliStringMul_snd_apply,
        pauliSite_apply_ne hk.1, pauliSite_apply_ne hk.2,
        pauliMulIdx_zero_right, pauliMulIdx_zero_right]
  · rfl

lemma conjDBond_isInPlane (j : ℤ) (p : PauliStringInf) (k : ℤ) :
    isInPlane ((conjDBond j p).2 k) = isInPlane (p k) := by
  rw [conjDBond_snd_apply]
  split_ifs <;> simp [isInPlane_pauliMulIdx_Z]

lemma conjDBond_fst_eq (j : ℤ) (p : PauliStringInf) :
    (conjDBond j p).1 =
      if isInPlane (p j) != isInPlane (p (j + 1)) then
        Complex.I * pauliMulPhase (p j) 3 * pauliMulPhase (p (j + 1)) 3
      else 1 := by
  unfold conjDBond
  split_ifs with h
  · dsimp only
    rw [pauliStringMul_pauliSite_right p j 3,
        pauliStringMul_pauliSite_right _ (j + 1) 3,
        pauliStringMul_snd_apply,
        pauliSite_apply_ne (by omega),
        pauliMulIdx_zero_right]
  · rfl

lemma norm_conjDBond_fst (j : ℤ) (p : PauliStringInf) : ‖(conjDBond j p).1‖ = 1 := by
  rw [conjDBond_fst_eq]
  split_ifs
  · simp [norm_pauliMulPhase]
  · simp

lemma conjDBond_eq_self_of_not_inPlane (j : ℤ) (p : PauliStringInf)
    (h1 : isInPlane (p j) = false) (h2 : isInPlane (p (j + 1)) = false) :
    conjDBond j p = (1, p) := by
  simp [conjDBond, h1, h2]

lemma conjDBond_eq_self_of_not_mem (j : ℤ) (p : PauliStringInf)
    (h1 : j ∉ p.support) (h2 : j + 1 ∉ p.support) :
    conjDBond j p = (1, p) := by
  have hp1 : p j = 0 := Finsupp.notMem_support_iff.mp h1
  have hp2 : p (j + 1) = 0 := Finsupp.notMem_support_iff.mp h2
  exact conjDBond_eq_self_of_not_inPlane j p (by simp [hp1, isInPlane]) (by simp [hp2, isInPlane])

/-- Applying `conjDBond j` twice multiplies by the commutation sign `-1` if active, `+1` otherwise. -/
lemma conjDBond_invol (j : ℤ) (p : PauliStringInf) :
    let (ph1, q1) := conjDBond j p
    let (ph2, q2) := conjDBond j q1
    ph1 * ph2 = (if isInPlane (p j) != isInPlane (p (j + 1)) then -1 else 1) ∧ q2 = p := by
  dsimp only
  constructor
  · rw [conjDBond_fst_eq j p, conjDBond_fst_eq j (conjDBond j p).2,
        conjDBond_isInPlane, conjDBond_isInPlane]
    split_ifs with h
    · have hj : (conjDBond j p).2 j = pauliMulIdx (p j) 3 := by
        simp [conjDBond_snd_apply, h]
      have hj1 : (conjDBond j p).2 (j + 1) = pauliMulIdx (p (j + 1)) 3 := by
        simp [conjDBond_snd_apply, h]
      rw [hj, hj1]
      generalize p j = a at h ⊢
      generalize p (j + 1) = b at h ⊢
      fin_cases a <;> fin_cases b <;>
        simp [isInPlane, pauliMulIdx, pauliMulPhase] at h ⊢
    · simp
  · ext k
    rw [conjDBond_snd_apply, conjDBond_isInPlane, conjDBond_isInPlane]
    split_ifs with h hk
    · rw [conjDBond_snd_apply, ite_eq_left h, ite_eq_left hk, pauliMulIdx_assoc, pauliMulIdx_self,
          pauliMulIdx_zero_right]
    · rw [conjDBond_snd_apply, ite_eq_left h, ite_eq_right hk]
    · rw [conjDBond_snd_apply, ite_eq_right h]

lemma conjDBond_comm (j k : ℤ) (p : PauliStringInf) :
    let (p1, q1) := conjDBond j p
    let (p2, q2) := conjDBond k q1
    let (r1, s1) := conjDBond k p
    let (r2, s2) := conjDBond j s1
    p1 * p2 = r1 * r2 ∧ q2 = s2 := by
  dsimp only
  constructor
  · rw [conjDBond_fst_eq j p, conjDBond_fst_eq k (conjDBond j p).2,
        conjDBond_fst_eq k p, conjDBond_fst_eq j (conjDBond k p).2,
        conjDBond_isInPlane, conjDBond_isInPlane, conjDBond_isInPlane, conjDBond_isInPlane]
    split_ifs with hj hk
    · by_cases hjk : k = j
      · subst hjk; simp [conjDBond_snd_apply, hj]
      · by_cases hjk1 : k = j + 1
        · subst hjk1
          have h1 : (conjDBond j p).2 (j + 1) = pauliMulIdx (p (j + 1)) 3 := by
            simp [conjDBond_snd_apply, hj]
          have h2 : (conjDBond j p).2 (j + 1 + 1) = p (j + 1 + 1) := by
            simp [conjDBond_snd_apply, hj]; omega
          have h3 : (conjDBond (j + 1) p).2 j = p j := by
            simp [conjDBond_snd_apply, hk]; omega
          have h4 : (conjDBond (j + 1) p).2 (j + 1) = pauliMulIdx (p (j + 1)) 3 := by
            simp [conjDBond_snd_apply, hk]
          rw [h1, h2, h3, h4]
          generalize p j = a; generalize p (j + 1) = b; generalize p (j + 1 + 1) = c
          fin_cases a <;> fin_cases b <;> fin_cases c <;>
            simp [pauliMulIdx, pauliMulPhase]
        · by_cases hj1k : j = k + 1
          · subst hj1k
            have h1 : (conjDBond (k + 1) p).2 k = p k := by
              simp [conjDBond_snd_apply, hj]; omega
            have h2 : (conjDBond (k + 1) p).2 (k + 1) = pauliMulIdx (p (k + 1)) 3 := by
              simp [conjDBond_snd_apply, hj]
            have h3 : (conjDBond k p).2 (k + 1) = pauliMulIdx (p (k + 1)) 3 := by
              simp [conjDBond_snd_apply, hk]
            have h4 : (conjDBond k p).2 (k + 1 + 1) = p (k + 1 + 1) := by
              simp [conjDBond_snd_apply, hk]; omega
            rw [h1, h2, h3, h4]
            generalize p k = a; generalize p (k + 1) = b; generalize p (k + 1 + 1) = c
            fin_cases a <;> fin_cases b <;> fin_cases c <;>
              simp [pauliMulIdx, pauliMulPhase]
          · have h1 : (conjDBond j p).2 k = p k := by simp [conjDBond_snd_apply, hj]; omega
            have h2 : (conjDBond j p).2 (k + 1) = p (k + 1) := by simp [conjDBond_snd_apply, hj]; omega
            have h3 : (conjDBond k p).2 j = p j := by simp [conjDBond_snd_apply, hk]; omega
            have h4 : (conjDBond k p).2 (j + 1) = p (j + 1) := by simp [conjDBond_snd_apply, hk]; omega
            rw [h1, h2, h3, h4]; ring
    · have h1 : (conjDBond k p).2 j = p j := by simp [conjDBond_snd_apply, hk]
      have h2 : (conjDBond k p).2 (j + 1) = p (j + 1) := by simp [conjDBond_snd_apply, hk]
      rw [h1, h2]; ring
    · have h1 : (conjDBond j p).2 k = p k := by simp [conjDBond_snd_apply, hj]
      have h2 : (conjDBond j p).2 (k + 1) = p (k + 1) := by simp [conjDBond_snd_apply, hj]
      rw [h1, h2]; ring
    · simp
  · ext m
    have hstep : ∀ (a b : ℤ) (q : PauliStringInf),
        (conjDBond a (conjDBond b q).2).2 m =
          pauliMulIdx (pauliMulIdx (q m)
            (if (isInPlane (q b) != isInPlane (q (b + 1))) && (m == b || m == b + 1) then 3 else 0))
            (if (isInPlane (q a) != isInPlane (q (a + 1))) && (m == a || m == a + 1) then 3 else 0) := by
      intro a b q
      rw [conjDBond_snd_apply, conjDBond_isInPlane, conjDBond_isInPlane, conjDBond_snd_apply]
      by_cases ha : isInPlane (q a) != isInPlane (q (a + 1)) <;>
        by_cases hb : isInPlane (q b) != isInPlane (q (b + 1)) <;>
        by_cases hma : m = a ∨ m = a + 1 <;>
        by_cases hmb : m = b ∨ m = b + 1 <;>
        simp [ha, hb, hma, hmb, pauliMulIdx_zero_right]
    rw [hstep k j p, hstep j k p, pauliMulIdx_assoc, pauliMulIdx_assoc,
        pauliMulIdx_comm (if (isInPlane (p j) != isInPlane (p (j + 1))) && (m == j || m == j + 1) then 3 else 0)]

lemma conjDBond_shiftPauli (k j : ℤ) (p : PauliStringInf) :
    conjDBond (j + k) (shiftPauli k p) =
      ((conjDBond j p).1, shiftPauli k (conjDBond j p).2) := by
  have hsub : j + k + 1 - k = j + 1 := by omega
  apply Prod.ext
  · rw [conjDBond_fst_eq, conjDBond_fst_eq]
    simp [shiftPauli_apply, hsub]
  · ext m
    dsimp only
    rw [conjDBond_snd_apply, shiftPauli_apply (k := k) (p := (conjDBond j p).2), conjDBond_snd_apply]
    simp only [shiftPauli_apply, add_sub_cancel_right, hsub]
    by_cases h1 : isInPlane (p j) != isInPlane (p (j + 1))
    · simp only [h1, ↓reduceIte]
      have hiff : (m = j + k ∨ m = j + k + 1) ↔ (m - k = j ∨ m - k = j + 1) := by omega
      by_cases hm : m = j + k ∨ m = j + k + 1
      · simp [hm, hiff.mp hm]
      · simp [hm, show ¬(m - k = j ∨ m - k = j + 1) from fun h => hm (hiff.mpr h)]
    · simp [h1]

/-- Exponent of `I` (mod 4) for `pauliMulPhase a b`. -/
def pPhaseExp : Fin 4 → Fin 4 → Fin 4
  | 1, 2 => 1 | 2, 1 => 3
  | 2, 3 => 1 | 3, 2 => 3
  | 3, 1 => 1 | 1, 3 => 3
  | _, _ => 0

lemma pauliMulPhase_eq_I_pow (a b : Fin 4) :
    pauliMulPhase a b = Complex.I ^ (pPhaseExp a b).val := by
  fin_cases a <;> fin_cases b <;> simp [pauliMulPhase, pPhaseExp, pow_succ]


end PauliAlgebra
end StrongETHCircuits.NoLocalCons
