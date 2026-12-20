import ChallengeDefs
import StrongETHCircuits.PinchingCliques

open scoped BigOperators Matrix ComplexConjugate

namespace StrongETHCircuits

/-! ## 1. Infinite-Chain Pauli `*-`Algebra Basics -/

lemma pauliSite_zero (j : ℤ) : pauliSite j 0 = 0 := by
  simp [pauliSite]

lemma pauliSite_apply_self (j : ℤ) (a : Fin 4) : pauliSite j a j = a := by
  unfold pauliSite; split_ifs with h
  · simp [h]
  · simp

lemma pauliSite_apply_ne {j k : ℤ} (h : k ≠ j) (a : Fin 4) : pauliSite j a k = 0 := by
  unfold pauliSite; split_ifs <;> simp [h]

lemma pauliSite_ne_zero (j : ℤ) {a : Fin 4} (ha : a ≠ 0) : pauliSite j a ≠ 0 := by
  intro h
  have := congrArg (fun p : PauliStringInf => p j) h
  rw [pauliSite_apply_self] at this
  exact ha this

lemma pauliSite_support_eq (j : ℤ) {a : Fin 4} (ha : a ≠ 0) :
    (pauliSite j a).support = {j} := by
  ext k; simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
  constructor
  · intro hk; by_contra hkj; exact hk (pauliSite_apply_ne hkj a)
  · intro hk; subst hk; rwa [pauliSite_apply_self]

lemma pauliMulIdx_zero_left (a : Fin 4) : pauliMulIdx 0 a = a := by
  fin_cases a <;> rfl

lemma pauliMulIdx_zero_right (a : Fin 4) : pauliMulIdx a 0 = a := by
  fin_cases a <;> rfl

lemma pauliMulIdx_self (a : Fin 4) : pauliMulIdx a a = 0 := by
  fin_cases a <;> rfl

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

lemma pauliMulPhase_unit (a b : Fin 4) : ‖pauliMulPhase a b‖ = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliMulPhase]

lemma pauliStringMul_fst_eq_prod (p q : PauliStringInf) {S : Finset ℤ}
    (hS : p.support ∪ q.support ⊆ S) :
    (pauliStringMul p q).1 = ∏ j ∈ S, pauliMulPhase (p j) (q j) := by
  unfold pauliStringMul; dsimp only
  apply Finset.prod_subset hS
  intro j _ hj
  simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hj
  simp [hj.1, hj.2, pauliMulPhase]

lemma pauliStringMul_snd_apply (p q : PauliStringInf) (j : ℤ) :
    (pauliStringMul p q).2 j = pauliMulIdx (p j) (q j) := by
  unfold pauliStringMul
  have hsum : ((p.support ∪ q.support).sum fun k => pauliSite k (pauliMulIdx (p k) (q k))) j =
      ∑ k ∈ p.support ∪ q.support, pauliSite k (pauliMulIdx (p k) (q k)) j :=
    Finsupp.finsetSum_apply _ _ _
  dsimp only
  rw [hsum]
  by_cases hj : j ∈ p.support ∪ q.support
  · rw [Finset.sum_eq_single j]
    · exact pauliSite_apply_self j _
    · intro k _ hkj; exact pauliSite_apply_ne hkj.symm _
    · intro h; exact absurd hj h
  · rw [Finset.sum_eq_zero]
    · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hj
      simp [hj.1, hj.2, pauliMulIdx]
    · intro k hk
      have hkj : k ≠ j := fun heq => hj (heq ▸ hk)
      exact pauliSite_apply_ne hkj.symm _

lemma pauliStringMul_support_subset (p q : PauliStringInf) :
    (pauliStringMul p q).2.support ⊆ p.support ∪ q.support := by
  intro j hj
  rw [Finsupp.mem_support_iff, pauliStringMul_snd_apply] at hj
  by_contra h
  simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at h
  simp [h.1, h.2, pauliMulIdx] at hj

lemma pauliStringMul_self (p : PauliStringInf) : pauliStringMul p p = (1, 0) := by
  apply Prod.ext
  · unfold pauliStringMul; dsimp only
    exact Finset.prod_eq_one fun j _ => pauliMulPhase_self (p j)
  · ext j
    rw [pauliStringMul_snd_apply, pauliMulIdx_self, Finsupp.zero_apply]

lemma pauliStringMul_swap (p q : PauliStringInf) :
    (pauliStringMul q p).2 = (pauliStringMul p q).2 ∧
    (pauliStringMul q p).1 =
      (∏ j ∈ p.support ∪ q.support,
        if p j ≠ 0 ∧ q j ≠ 0 ∧ p j ≠ q j then (-1 : ℂ) else 1) * (pauliStringMul p q).1 := by
  constructor
  · ext j; rw [pauliStringMul_snd_apply, pauliStringMul_snd_apply, pauliMulIdx_comm]
  · rw [pauliStringMul_fst_eq_prod q p (by rw [Finset.union_comm]),
        pauliStringMul_fst_eq_prod p q Finset.Subset.rfl, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => pauliMulPhase_swap (p j) (q j)

lemma pauliStringMul_assoc (p q r : PauliStringInf) :
    (pauliStringMul p q).1 * (pauliStringMul (pauliStringMul p q).2 r).1 =
    (pauliStringMul q r).1 * (pauliStringMul p (pauliStringMul q r).2).1 ∧
    (pauliStringMul (pauliStringMul p q).2 r).2 =
    (pauliStringMul p (pauliStringMul q r).2).2 := by
  let S := p.support ∪ q.support ∪ r.support
  have hS1 : p.support ∪ q.support ⊆ S := Finset.subset_union_left
  have hS2 : q.support ∪ r.support ⊆ S := by
    intro x hx; rcases Finset.mem_union.mp hx with hq | hr
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
    · exact Finset.mem_union_right _ hr
  have hS3 : (pauliStringMul p q).2.support ∪ r.support ⊆ S :=
    Finset.union_subset (le_trans (pauliStringMul_support_subset p q) hS1) Finset.subset_union_right
  have hS4 : p.support ∪ (pauliStringMul q r).2.support ⊆ S :=
    Finset.union_subset (le_trans Finset.subset_union_left hS1)
      (le_trans (pauliStringMul_support_subset q r) hS2)
  constructor
  · rw [pauliStringMul_fst_eq_prod p q hS1,
        pauliStringMul_fst_eq_prod _ r hS3,
        pauliStringMul_fst_eq_prod q r hS2,
        pauliStringMul_fst_eq_prod p _ hS4,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pauliStringMul_snd_apply, pauliStringMul_snd_apply]
    exact pauliMulPhase_assoc (p j) (q j) (r j)
  · ext j
    simp only [pauliStringMul_snd_apply]
    exact congrArg Fin.val (pauliMulIdx_assoc (p j) (q j) (r j))

lemma pauliStringMul_conj (p q : PauliStringInf) :
    conj (pauliStringMul p q).1 = (pauliStringMul q p).1 := by
  rw [pauliStringMul_fst_eq_prod p q Finset.Subset.rfl,
      pauliStringMul_fst_eq_prod q p (by rw [Finset.union_comm]),
      map_prod]
  exact Finset.prod_congr rfl fun j _ => pauliMulPhase_conj (p j) (q j)

lemma pauliStringMul_comm_disjoint (p q : PauliStringInf)
    (hdisj : Disjoint p.support q.support) :
    (pauliStringMul p q).1 = 1 ∧ (pauliStringMul p q).2 = p + q := by
  constructor
  · unfold pauliStringMul; dsimp only
    apply Finset.prod_eq_one; intro j _
    by_cases hp : j ∈ p.support
    · have hq : q j = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hp)
      simp [hq, pauliMulPhase_zero_right]
    · have hp0 : p j = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hp0, pauliMulPhase_zero_left]
  · ext j
    rw [pauliStringMul_snd_apply, Finsupp.add_apply]
    by_cases hp : j ∈ p.support
    · have hq : q j = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hp)
      simp [hq, pauliMulIdx_zero_right]
    · have hp0 : p j = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hp0, pauliMulIdx_zero_left]

lemma localMul_single (p q : PauliStringInf) (ca cb : ℂ) :
    localMul (Finsupp.single p ca) (Finsupp.single q cb) =
      Finsupp.single (pauliStringMul p q).2 (ca * cb * (pauliStringMul p q).1) := by
  unfold localMul
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

lemma localStar_single (p : PauliStringInf) (c : ℂ) :
    localStar (Finsupp.single p c) = Finsupp.single p (conj c) := by
  unfold localStar
  rw [Finsupp.sum_single_index (by simp)]

lemma localMul_zero_left (B : LocalOpInf) : localMul 0 B = 0 := by
  simp [localMul]

lemma localMul_zero_right (A : LocalOpInf) : localMul A 0 = 0 := by
  simp [localMul]

lemma localStar_zero : localStar 0 = 0 := by
  simp [localStar]

lemma localStar_neg (A : LocalOpInf) : localStar (-A) = -localStar A := by
  have h : -A = (-1 : ℂ) • A := by simp
  rw [h, localStar_smul]; simp

lemma localMul_neg_left (A B : LocalOpInf) : localMul (-A) B = -localMul A B := by
  have h : -A = (-1 : ℂ) • A := by simp
  rw [h, localMul_smul_left]; simp

lemma localMul_neg_right (A B : LocalOpInf) : localMul A (-B) = -localMul A B := by
  have h : -B = (-1 : ℂ) • B := by simp
  rw [h, localMul_smul_right]; simp

lemma localMul_assoc (A B C : LocalOpInf) :
    localMul (localMul A B) C = localMul A (localMul B C) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [localMul_zero_left]
  | add a₁ a₂ h₁ h₂ => simp [localMul_add_left, h₁, h₂]
  | single p ca =>
    induction B using Finsupp.induction_linear with
    | zero => simp [localMul_zero_left, localMul_zero_right]
    | add b₁ b₂ h₁ h₂ => simp [localMul_add_left, localMul_add_right, h₁, h₂]
    | single q cb =>
      induction C using Finsupp.induction_linear with
      | zero => simp [localMul_zero_right]
      | add c₁ c₂ h₁ h₂ => simp [localMul_add_right, h₁, h₂]
      | single r cc =>
        simp only [localMul_single]
        have ⟨hph, hstr⟩ := pauliStringMul_assoc p q r
        rw [hstr]
        congr 1
        calc ca * cb * (pauliStringMul p q).1 * cc * (pauliStringMul (pauliStringMul p q).2 r).1
            = ca * cb * cc * ((pauliStringMul p q).1 * (pauliStringMul (pauliStringMul p q).2 r).1) := by ring
          _ = ca * cb * cc * ((pauliStringMul q r).1 * (pauliStringMul p (pauliStringMul q r).2).1) := by rw [hph]
          _ = ca * (cb * cc * (pauliStringMul q r).1) * (pauliStringMul p (pauliStringMul q r).2).1 := by ring

lemma localStar_invol (A : LocalOpInf) : localStar (localStar A) = A := by
  induction A using Finsupp.induction_linear with
  | zero => simp [localStar_zero]
  | add a₁ a₂ h₁ h₂ => simp [localStar_add, h₁, h₂]
  | single p c => simp [localStar_single]

lemma localStar_localMul (A B : LocalOpInf) :
    localStar (localMul A B) = localMul (localStar B) (localStar A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [localMul_zero_left, localMul_zero_right, localStar_zero]
  | add a₁ a₂ h₁ h₂ => simp [localMul_add_left, localMul_add_right, localStar_add, h₁, h₂]
  | single p ca =>
    induction B using Finsupp.induction_linear with
    | zero => simp [localMul_zero_left, localMul_zero_right, localStar_zero]
    | add b₁ b₂ h₁ h₂ => simp [localMul_add_left, localMul_add_right, localStar_add, h₁, h₂]
    | single q cb =>
      simp only [localMul_single, localStar_single, map_mul]
      rw [pauliStringMul_conj p q, (pauliStringMul_swap p q).1]
      congr 1; ring

lemma pauli_single_hermitian (p : PauliStringInf) :
    localStar (Finsupp.single p 1) = Finsupp.single p 1 := by
  simp [localStar_single]

lemma pauli_single_sq (p : PauliStringInf) :
    localMul (Finsupp.single p 1) (Finsupp.single p 1) = Finsupp.single 0 1 := by
  rw [localMul_single, pauliStringMul_self]; simp

lemma pauli_single_anticomm (p q : PauliStringInf)
    (hodd : Odd ((p.support ∪ q.support).filter
      (fun j => p j ≠ 0 ∧ q j ≠ 0 ∧ p j ≠ q j)).card) :
    localMul (Finsupp.single p 1) (Finsupp.single q 1) +
    localMul (Finsupp.single q 1) (Finsupp.single p 1) = 0 := by
  rw [localMul_single, localMul_single]
  have ⟨hstr, hph⟩ := pauliStringMul_swap p q
  rw [hstr, hph]
  have hprod : (∏ j ∈ p.support ∪ q.support,
      if p j ≠ 0 ∧ q j ≠ 0 ∧ p j ≠ q j then (-1 : ℂ) else 1) = -1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    exact hodd.neg_one_pow
  rw [hprod]
  simp

lemma state_real_of_hermitian (ω : InfChainState) {A : LocalOpInf} (hH : localStar A = A) :
    (ω.toFun A).im = 0 := by
  have hpos := (ω.pos (A + Finsupp.single 0 1)).2
  have hexp : localMul (localStar (A + Finsupp.single 0 1)) (A + Finsupp.single 0 1) =
      localMul A A + Finsupp.single 0 1 + (2 : ℂ) • A := by
    rw [localStar_add, hH, localStar_one, localMul_add_left, localMul_add_right,
      localMul_add_right, localMul_one_right, localMul_one_left, localMul_one_left,
      two_smul]
    abel
  have hAA_im : (ω.toFun (localMul A A)).im = 0 := by
    have h := (ω.pos A).2; rwa [hH] at h
  rw [hexp, map_add, map_add, map_smul, ω.map_one] at hpos
  simp only [smul_eq_mul, Complex.add_im, hAA_im, Complex.one_im,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, zero_add] at hpos
  linarith

lemma state_norm_pauli_le_one (ω : InfChainState) (p : PauliStringInf) :
    ‖ω.toFun (Finsupp.single p 1)‖ ≤ 1 := by
  have h := lem_clique_inf (m := 1) (by omega) ω (fun _ => Finsupp.single p 1)
    (fun _ => pauli_single_hermitian p) (fun _ => pauli_single_sq p)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => rfl)
  simpa using h

lemma state_map_star (ω : InfChainState) (A : LocalOpInf) :
    ω.toFun (localStar A) = conj (ω.toFun A) := by
  have hre : (localStar A + A) = localStar (localStar A + A) := by
    rw [localStar_add, localStar_invol, add_comm]
  have him : Complex.I • (A - localStar A) = localStar (Complex.I • (A - localStar A)) := by
    rw [localStar_smul, localStar_sub, localStar_invol]
    simp only [Complex.conj_I, neg_smul]
    rw [← smul_neg, neg_sub]
  have h1 := state_real_of_hermitian ω hre.symm
  have h2 := state_real_of_hermitian ω him.symm
  rw [map_add] at h1
  rw [map_smul, map_sub, smul_eq_mul] at h2
  simp only [Complex.add_im] at h1
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.sub_re] at h2
  apply Complex.ext
  · simp; linarith
  · simp; linarith

lemma state_cauchy_schwarz (ω : InfChainState) (A : LocalOpInf) :
    ‖ω.toFun A‖ ^ 2 ≤ (ω.toFun (localMul (localStar A) A)).re := by
  set c : ℂ := ω.toFun A
  have hpos := (ω.pos (A - c • Finsupp.single 0 1)).1
  have hexp : localMul (localStar (A - c • Finsupp.single 0 1)) (A - c • Finsupp.single 0 1) =
      localMul (localStar A) A - conj c • A - c • localStar A + (conj c * c) • Finsupp.single 0 1 := by
    rw [localStar_sub, localStar_smul, localStar_one,
      localMul_sub_left, localMul_sub_right, localMul_sub_right,
      localMul_smul_left, localMul_smul_right, localMul_smul_right,
      localMul_one_right, localMul_smul_left, localMul_one_left, localMul_one_left, smul_smul,
      mul_comm c (conj c)]
    abel
  rw [hexp, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, ω.map_one,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, state_map_star] at hpos
  have hnorm : conj c * c = (‖c‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show c * conj c = conj c * c by ring, hnorm] at hpos
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hpos
  linarith

lemma state_norm_le_sqrt_sq (ω : InfChainState) (A : LocalOpInf) :
    ‖ω.toFun A‖ ≤ Real.sqrt (ω.toFun (localMul (localStar A) A)).re := by
  calc ‖ω.toFun A‖
      = Real.sqrt (‖ω.toFun A‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (ω.toFun (localMul (localStar A) A)).re :=
        Real.sqrt_le_sqrt (state_cauchy_schwarz ω A)

/-! ### `shiftPauli` and `shiftOpInf` -/

lemma shiftPauli_apply (k : ℤ) (p : PauliStringInf) (j : ℤ) :
    shiftPauli k p j = p (j - k) := by
  unfold shiftPauli
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => simp [Finsupp.mapDomain_add, h₁, h₂]
  | single i a =>
    rw [Finsupp.mapDomain_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : i + k = j
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma shiftPauli_zero (k : ℤ) : shiftPauli k 0 = 0 := by
  simp [shiftPauli]

lemma shiftPauli_add (k l : ℤ) (p : PauliStringInf) :
    shiftPauli k (shiftPauli l p) = shiftPauli (k + l) p := by
  ext j; simp [shiftPauli_apply, sub_sub]

lemma shiftPauli_zero_shift (p : PauliStringInf) : shiftPauli 0 p = p := by
  ext j; simp [shiftPauli_apply]

lemma shiftPauli_pauliSite (k j : ℤ) (a : Fin 4) :
    shiftPauli k (pauliSite j a) = pauliSite (j + k) a := by
  ext m
  rw [shiftPauli_apply]
  by_cases hm : m = j + k
  · subst hm; simp [pauliSite_apply_self]
  · have hm' : m - k ≠ j := by intro h; apply hm; omega
    rw [pauliSite_apply_ne hm', pauliSite_apply_ne hm]

lemma shiftPauli_mul (k : ℤ) (p q : PauliStringInf) :
    pauliStringMul (shiftPauli k p) (shiftPauli k q) =
    ((pauliStringMul p q).1, shiftPauli k (pauliStringMul p q).2) := by
  let S := (p.support ∪ q.support).image (· + k)
  have hS : (shiftPauli k p).support ∪ (shiftPauli k q).support ⊆ S := by
    intro j hj
    rcases Finset.mem_union.mp hj with hp | hq
    · rw [Finsupp.mem_support_iff, shiftPauli_apply] at hp
      exact Finset.mem_image.mpr ⟨j - k, Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hp), by omega⟩
    · rw [Finsupp.mem_support_iff, shiftPauli_apply] at hq
      exact Finset.mem_image.mpr ⟨j - k, Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hq), by omega⟩
  apply Prod.ext
  · rw [pauliStringMul_fst_eq_prod _ _ hS, pauliStringMul_fst_eq_prod p q Finset.Subset.rfl]
    rw [Finset.prod_image (fun _ _ _ _ h => by omega)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [shiftPauli_apply]
  · ext j
    simp [shiftPauli_apply, pauliStringMul_snd_apply]

noncomputable def shiftOpInf (k : ℤ) (A : LocalOpInf) : LocalOpInf :=
  A.sum fun p c => Finsupp.single (shiftPauli k p) c

lemma shiftOpInf_single (k : ℤ) (p : PauliStringInf) (c : ℂ) :
    shiftOpInf k (Finsupp.single p c) = Finsupp.single (shiftPauli k p) c := by
  unfold shiftOpInf; rw [Finsupp.sum_single_index (by simp)]

lemma shiftOpInf_add (k : ℤ) (A B : LocalOpInf) :
    shiftOpInf k (A + B) = shiftOpInf k A + shiftOpInf k B := by
  unfold shiftOpInf
  rw [Finsupp.sum_add_index' (by intro p; simp) (by intro p c₁ c₂; simp [Finsupp.single_add])]

lemma shiftOpInf_smul (k : ℤ) (c : ℂ) (A : LocalOpInf) :
    shiftOpInf k (c • A) = c • shiftOpInf k A := by
  unfold shiftOpInf
  rw [Finsupp.sum_smul_index' (by intro p; simp), Finsupp.smul_sum]
  congr 1; ext p ca; simp [Finsupp.smul_single]

lemma shiftOpInf_sub (k : ℤ) (A B : LocalOpInf) :
    shiftOpInf k (A - B) = shiftOpInf k A - shiftOpInf k B := by
  rw [sub_eq_add_neg, sub_eq_add_neg, shiftOpInf_add]
  congr 1
  have h : -B = (-1 : ℂ) • B := by simp
  rw [h, shiftOpInf_smul]; simp

lemma shiftOpInf_zero (k : ℤ) : shiftOpInf k 0 = 0 := by simp [shiftOpInf]

lemma shiftOpInf_one (k : ℤ) : shiftOpInf k (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  rw [shiftOpInf_single, shiftPauli_zero]

lemma shiftOpInf_zero_shift (A : LocalOpInf) : shiftOpInf 0 A = A := by
  induction A using Finsupp.induction_linear with
  | zero => simp [shiftOpInf_zero]
  | add a₁ a₂ h₁ h₂ => simp [shiftOpInf_add, h₁, h₂]
  | single p c => rw [shiftOpInf_single, shiftPauli_zero_shift]

lemma shiftOpInf_comp (k l : ℤ) (A : LocalOpInf) :
    shiftOpInf k (shiftOpInf l A) = shiftOpInf (k + l) A := by
  induction A using Finsupp.induction_linear with
  | zero => simp [shiftOpInf_zero]
  | add a₁ a₂ h₁ h₂ => simp [shiftOpInf_add, h₁, h₂]
  | single p c => simp [shiftOpInf_single, shiftPauli_add]

lemma shiftOpInf_one_eq : shiftOpInf 1 = shiftInf := rfl

lemma shiftOpInf_localMul (k : ℤ) (A B : LocalOpInf) :
    shiftOpInf k (localMul A B) = localMul (shiftOpInf k A) (shiftOpInf k B) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [localMul_zero_left, shiftOpInf_zero]
  | add a₁ a₂ h₁ h₂ => simp [localMul_add_left, shiftOpInf_add, h₁, h₂]
  | single p ca =>
    induction B using Finsupp.induction_linear with
    | zero => simp [localMul_zero_right, shiftOpInf_zero]
    | add b₁ b₂ h₁ h₂ => simp [localMul_add_right, shiftOpInf_add, h₁, h₂]
    | single q cb =>
      simp only [localMul_single, shiftOpInf_single, shiftPauli_mul]

lemma shiftOpInf_localStar (k : ℤ) (A : LocalOpInf) :
    shiftOpInf k (localStar A) = localStar (shiftOpInf k A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [localStar_zero, shiftOpInf_zero]
  | add a₁ a₂ h₁ h₂ => simp [localStar_add, shiftOpInf_add, h₁, h₂]
  | single p c => simp [localStar_single, shiftOpInf_single]

lemma shiftOpInf_inv (ω : InfChainState) (hsh : ∀ A, ω.toFun (shiftInf A) = ω.toFun A)
    (k : ℤ) (A : LocalOpInf) :
    ω.toFun (shiftOpInf k A) = ω.toFun A := by
  have h1 : ∀ B, ω.toFun (shiftOpInf 1 B) = ω.toFun B := hsh
  have hm1 : ∀ B, ω.toFun (shiftOpInf (-1) B) = ω.toFun B := fun B => by
    have := h1 (shiftOpInf (-1) B)
    rw [shiftOpInf_comp] at this; simpa [shiftOpInf_zero_shift] using this.symm
  induction k using Int.induction_on with
  | zero => simp [shiftOpInf_zero_shift]
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + n by omega, ← shiftOpInf_comp, h1, ih]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = (-1) + -(n : ℤ) by omega, ← shiftOpInf_comp, hm1, ih]

lemma shiftOpInf_inv_two (ω : InfChainState)
    (hsh2 : ∀ A, ω.toFun (shiftInf (shiftInf A)) = ω.toFun A)
    (m : ℤ) (A : LocalOpInf) :
    ω.toFun (shiftOpInf (2 * m) A) = ω.toFun A := by
  have h2 : ∀ B, ω.toFun (shiftOpInf 2 B) = ω.toFun B := fun B => by
    have h := hsh2 B
    change ω.toFun (shiftOpInf 1 (shiftOpInf 1 B)) = ω.toFun B at h
    rw [shiftOpInf_comp] at h
    exact h
  have hm2 : ∀ B, ω.toFun (shiftOpInf (-2) B) = ω.toFun B := fun B => by
    have := h2 (shiftOpInf (-2) B)
    rw [shiftOpInf_comp] at this; simpa [shiftOpInf_zero_shift] using this.symm
  induction m using Int.induction_on with
  | zero => simp [shiftOpInf_zero_shift]
  | succ n ih =>
    rw [show 2 * ((n : ℤ) + 1) = 2 + 2 * n by omega, ← shiftOpInf_comp, h2, ih]
  | pred n ih =>
    rw [show 2 * (-(n : ℤ) - 1) = (-2) + 2 * -(n : ℤ) by omega, ← shiftOpInf_comp, hm2, ih]

/-! ### `finset_sort` helpers and `applySiteChannel` -/

lemma finset_sort_pair (a b : ℤ) (hab : a < b) :
    ({a, b} : Finset ℤ).sort (· ≤ ·) = [a, b] := by
  have hnd : ([a, b] : List ℤ).Pairwise (· ≤ ·) := by simp [le_of_lt hab]
  have hnd' : ([a, b] : List ℤ).Nodup := by simp [ne_of_lt hab]
  have hperm : (({a, b} : Finset ℤ).sort (· ≤ ·)).Perm [a, b] :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd').mpr fun x => by simp
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) hnd hperm

lemma finset_sort_triple (a b c : ℤ) (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset ℤ).sort (· ≤ ·) = [a, b, c] := by
  have hnd : ([a, b, c] : List ℤ).Pairwise (· ≤ ·) := by
    simp [le_of_lt hab, le_of_lt hbc, le_of_lt (lt_trans hab hbc)]
  have hnd' : ([a, b, c] : List ℤ).Nodup := by
    simp [ne_of_lt hab, ne_of_lt hbc, ne_of_lt (lt_trans hab hbc)]
  have hperm : (({a, b, c} : Finset ℤ).sort (· ≤ ·)).Perm [a, b, c] :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd').mpr fun x => by simp
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) hnd hperm

lemma applySiteChannel_zero (f : ℤ → Fin 4 → LocalOpInf) :
    applySiteChannel f 0 = Finsupp.single 0 1 := by
  simp [applySiteChannel]

lemma applySiteChannel_singleton (f : ℤ → Fin 4 → LocalOpInf) (j : ℤ) {a : Fin 4} (ha : a ≠ 0) :
    applySiteChannel f (pauliSite j a) = f j a := by
  unfold applySiteChannel
  rw [pauliSite_support_eq j ha, Finset.sort_singleton, List.foldl_cons, List.foldl_nil,
      localMul_one_left, pauliSite_apply_self]

lemma applySiteChannel_pair (f : ℤ → Fin 4 → LocalOpInf) {j k : ℤ} (hjk : j < k)
    {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) :
    applySiteChannel f (pauliSite j a + pauliSite k b) = localMul (f j a) (f k b) := by
  unfold applySiteChannel
  have hsupp : (pauliSite j a + pauliSite k b).support = {j, k} := by
    ext m; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hm
      by_contra h; push Not at h
      rw [pauliSite_apply_ne h.1 a, pauliSite_apply_ne h.2 b, add_zero] at hm
      exact hm rfl
    · rintro (rfl | rfl)
      · rw [pauliSite_apply_self, pauliSite_apply_ne (ne_of_lt hjk) b, add_zero]; exact ha
      · rw [pauliSite_apply_ne (ne_of_gt hjk) a, pauliSite_apply_self, zero_add]; exact hb
  rw [hsupp, finset_sort_pair j k hjk, List.foldl_cons, List.foldl_cons, List.foldl_nil,
      localMul_one_left]
  simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (ne_of_lt hjk),
    pauliSite_apply_ne (ne_of_gt hjk)]

lemma applySiteChannel_triple (f : ℤ → Fin 4 → LocalOpInf) {i j k : ℤ}
    (hij : i < j) (hjk : j < k) {a b c : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    applySiteChannel f (pauliSite i a + pauliSite j b + pauliSite k c) =
      localMul (localMul (f i a) (f j b)) (f k c) := by
  unfold applySiteChannel
  have hsupp : (pauliSite i a + pauliSite j b + pauliSite k c).support = {i, j, k} := by
    ext m; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hm
      by_contra h; push Not at h
      rw [pauliSite_apply_ne h.1 a, pauliSite_apply_ne h.2.1 b, pauliSite_apply_ne h.2.2 c] at hm
      exact hm (by simp)
    · rintro (rfl | rfl | rfl)
      · rw [pauliSite_apply_self, pauliSite_apply_ne (ne_of_lt hij), pauliSite_apply_ne (ne_of_lt (lt_trans hij hjk))]
        simpa using ha
      · rw [pauliSite_apply_ne (ne_of_gt hij), pauliSite_apply_self, pauliSite_apply_ne (ne_of_lt hjk)]
        simpa using hb
      · rw [pauliSite_apply_ne (ne_of_gt (lt_trans hij hjk)), pauliSite_apply_ne (ne_of_gt hjk), pauliSite_apply_self]
        simpa using hc
  rw [hsupp, finset_sort_triple i j k hij hjk, List.foldl_cons, List.foldl_cons, List.foldl_cons,
      List.foldl_nil, localMul_one_left]
  simp [Finsupp.add_apply, pauliSite_apply_self,
    pauliSite_apply_ne (ne_of_lt hij), pauliSite_apply_ne (ne_of_gt hij),
    pauliSite_apply_ne (ne_of_lt hjk), pauliSite_apply_ne (ne_of_gt hjk),
    pauliSite_apply_ne (ne_of_lt (lt_trans hij hjk)),
    pauliSite_apply_ne (ne_of_gt (lt_trans hij hjk))]

lemma conjKbSite_pi_4 (j : ℤ) (a : Fin 4) :
    conjKbSite (Real.pi / 4) j a =
      match a with
      | 0 => Finsupp.single 0 1
      | 1 => Finsupp.single (pauliSite j 1) 1
      | 2 => Finsupp.single (pauliSite j 3) (-1)
      | 3 => Finsupp.single (pauliSite j 2) 1 := by
  fin_cases a <;>
    simp [conjKbSite, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two]

/-! ### `heisenbergUbhInf` and `tauUhInf` linearity -/

noncomputable def applyLinInf (f : PauliStringInf → LocalOpInf) (A : LocalOpInf) : LocalOpInf :=
  A.sum fun p c => c • f p

lemma applyLinInf_add (f : PauliStringInf → LocalOpInf) (A B : LocalOpInf) :
    applyLinInf f (A + B) = applyLinInf f A + applyLinInf f B := by
  unfold applyLinInf
  exact Finsupp.sum_add_index' (by intro p; simp) (by intro p c₁ c₂; simp [add_smul])

lemma applyLinInf_smul (f : PauliStringInf → LocalOpInf) (c : ℂ) (A : LocalOpInf) :
    applyLinInf f (c • A) = c • applyLinInf f A := by
  unfold applyLinInf
  rw [Finsupp.sum_smul_index' (by intro p; simp), Finsupp.smul_sum]
  congr 1; funext p ca; exact mul_smul c ca (f p)

lemma heisenbergUbhInf_eq_comp (b h : ℝ) (A : LocalOpInf) :
    heisenbergUbhInf b h A =
      applyLinInf (applySiteChannel (conjFhSite h))
        (applyLinInf conjDPauli
          (applyLinInf (applySiteChannel (conjKbSite b)) A)) := rfl

lemma heisenbergUbhInf_add (b h : ℝ) (A B : LocalOpInf) :
    heisenbergUbhInf b h (A + B) = heisenbergUbhInf b h A + heisenbergUbhInf b h B := by
  simp only [heisenbergUbhInf_eq_comp, applyLinInf_add]

lemma heisenbergUbhInf_smul (b h : ℝ) (c : ℂ) (A : LocalOpInf) :
    heisenbergUbhInf b h (c • A) = c • heisenbergUbhInf b h A := by
  simp only [heisenbergUbhInf_eq_comp, applyLinInf_smul]

lemma heisenbergUbhInf_sub (b h : ℝ) (A B : LocalOpInf) :
    heisenbergUbhInf b h (A - B) = heisenbergUbhInf b h A - heisenbergUbhInf b h B := by
  rw [sub_eq_add_neg, sub_eq_add_neg, heisenbergUbhInf_add]
  congr 1
  have h0 : -B = (-1 : ℂ) • B := by simp
  rw [h0, heisenbergUbhInf_smul]; simp

lemma tauUhInf_add (h : ℝ) (A B : LocalOpInf) :
    tauUhInf h (A + B) = tauUhInf h A + tauUhInf h B :=
  heisenbergUbhInf_add _ _ A B

lemma tauUhInf_smul (h : ℝ) (c : ℂ) (A : LocalOpInf) :
    tauUhInf h (c • A) = c • tauUhInf h A :=
  heisenbergUbhInf_smul _ _ c A

lemma tauUhInf_sub (h : ℝ) (A B : LocalOpInf) :
    tauUhInf h (A - B) = tauUhInf h A - tauUhInf h B :=
  heisenbergUbhInf_sub _ _ A B

lemma tauUhInf_zero (h : ℝ) : tauUhInf h 0 = 0 := by
  simp [tauUhInf, heisenbergUbhInf]

lemma conjDPauli_zero : conjDPauli 0 = Finsupp.single 0 1 := by
  simp [conjDPauli]

lemma tauUhInf_one (h : ℝ) : tauUhInf h (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  simp [tauUhInf, heisenbergUbhInf, Finsupp.sum_single_index, applySiteChannel_zero, conjDPauli_zero]

lemma tauUhInf_single_eq (h : ℝ) (p : PauliStringInf) :
    tauUhInf h (Finsupp.single p 1) =
      let A1 := applySiteChannel (conjKbSite (Real.pi / 4)) p
      let A2 := A1.sum fun q c => c • conjDPauli q
      A2.sum fun q c => c • applySiteChannel (conjFhSite h) q := by
  simp [tauUhInf, heisenbergUbhInf, Finsupp.sum_single_index]

/-! ### Explicit `conjDPauli` and `tauUhInf` on 1- and 2-site Paulis -/

lemma conjDPauli_foldl_eq_localMul (p : PauliStringInf) (L : List ℤ) (ph : ℂ) (q : PauliStringInf) :
    let res := L.foldl
      (fun (acc : ℂ × PauliStringInf) j =>
        if isInPlane (p j) != isInPlane (p (j + 1)) then
          let (p1, q1) := pauliStringMul acc.2 (pauliSite j 3)
          let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
          (acc.1 * Complex.I * p1 * p2, q2)
        else acc)
      (ph, q)
    Finsupp.single res.2 res.1 =
      L.foldl
        (fun acc j =>
          if isInPlane (p j) != isInPlane (p (j + 1)) then
            localMul acc (localMul (Finsupp.single (pauliSite j 3) Complex.I)
                                   (Finsupp.single (pauliSite (j + 1) 3) 1))
          else acc)
        (Finsupp.single q ph) := by
  induction L generalizing ph q with
  | nil => simp
  | cons j t ih =>
    simp only [List.foldl_cons]
    split_ifs with h
    · have hmul : localMul (Finsupp.single q ph)
          (localMul (Finsupp.single (pauliSite j 3) Complex.I)
                    (Finsupp.single (pauliSite (j + 1) 3) 1)) =
          Finsupp.single (pauliStringMul (pauliStringMul q (pauliSite j 3)).2 (pauliSite (j + 1) 3)).2
            (ph * Complex.I * (pauliStringMul q (pauliSite j 3)).1 *
              (pauliStringMul (pauliStringMul q (pauliSite j 3)).2 (pauliSite (j + 1) 3)).1) := by
        rw [← localMul_assoc, localMul_single, localMul_single]
        congr 1; ring
      rw [hmul]
      exact ih _ _
    · exact ih ph q

lemma localMul_zz_pair (j : ℤ) :
    localMul (Finsupp.single (pauliSite j 3) Complex.I)
             (Finsupp.single (pauliSite (j + 1) 3) 1) =
    Finsupp.single (pauliSite j 3 + pauliSite (j + 1) 3) Complex.I := by
  rw [localMul_single]
  have hdisj : Disjoint (pauliSite j 3).support (pauliSite (j + 1) 3).support := by
    rw [pauliSite_support_eq j (by decide), pauliSite_support_eq (j + 1) (by decide)]
    simp
  have ⟨hph, hstr⟩ := pauliStringMul_comm_disjoint _ _ hdisj
  rw [hph, hstr]; simp

lemma localMul_zz_two_adj (j : ℤ) :
    localMul (Finsupp.single (pauliSite (j - 1) 3 + pauliSite j 3) Complex.I)
             (Finsupp.single (pauliSite j 3 + pauliSite (j + 1) 3) Complex.I) =
    Finsupp.single (pauliSite (j - 1) 3 + pauliSite (j + 1) 3) (-1) := by
  rw [localMul_single]
  have hfst : (pauliStringMul (pauliSite (j - 1) 3 + pauliSite j 3)
      (pauliSite j 3 + pauliSite (j + 1) 3)).1 = 1 := by
    unfold pauliStringMul; dsimp only
    apply Finset.prod_eq_one; intro k _
    by_cases hk : k = j
    · subst hk
      rw [Finsupp.add_apply, Finsupp.add_apply,
          pauliSite_apply_ne (by omega : k ≠ k - 1), pauliSite_apply_self,
          pauliSite_apply_ne (by omega : k ≠ k + 1), zero_add, add_zero, pauliMulPhase_self]
    · by_cases hk1 : k = j - 1
      · subst hk1; simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : j - 1 ≠ j),
          pauliSite_apply_ne (by omega : j - 1 ≠ j + 1), pauliMulPhase_zero_right]
      · by_cases hk2 : k = j + 1
        · subst hk2; simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : j + 1 ≠ j),
            pauliSite_apply_ne (by omega : j + 1 ≠ j - 1), pauliMulPhase_zero_left]
        · simp [Finsupp.add_apply, pauliSite_apply_ne hk, pauliSite_apply_ne hk1, pauliSite_apply_ne hk2,
            pauliMulPhase_zero_left]
  have hsnd : (pauliStringMul (pauliSite (j - 1) 3 + pauliSite j 3)
      (pauliSite j 3 + pauliSite (j + 1) 3)).2 = pauliSite (j - 1) 3 + pauliSite (j + 1) 3 := by
    ext k; rw [pauliStringMul_snd_apply]
    by_cases hk : k = j
    · subst hk
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
          pauliSite_apply_ne (by omega : k ≠ k - 1), pauliSite_apply_self,
          pauliSite_apply_ne (by omega : k ≠ k + 1), zero_add, add_zero, pauliMulIdx_self]
      simp
    · by_cases hk1 : k = j - 1
      · subst hk1; simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : j - 1 ≠ j),
          pauliSite_apply_ne (by omega : j - 1 ≠ j + 1), pauliMulIdx_zero_right]
      · by_cases hk2 : k = j + 1
        · subst hk2; simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : j + 1 ≠ j),
            pauliSite_apply_ne (by omega : j + 1 ≠ j - 1), pauliMulIdx_zero_left]
        · simp [Finsupp.add_apply, pauliSite_apply_ne hk, pauliSite_apply_ne hk1, pauliSite_apply_ne hk2,
            pauliMulIdx_zero_left]
  rw [hfst, hsnd]; simp [Complex.I_mul_I]

lemma conjDPauli_eq_localMul (p : PauliStringInf) :
    conjDPauli p =
      ((p.support ∪ p.support.image (· - 1)).sort (· ≤ ·)).foldl
        (fun acc j =>
          if isInPlane (p j) != isInPlane (p (j + 1)) then
            localMul acc (Finsupp.single (pauliSite j 3 + pauliSite (j + 1) 3) Complex.I)
          else acc)
        (Finsupp.single p 1) := by
  have h := conjDPauli_foldl_eq_localMul p
    ((p.support ∪ p.support.image (· - 1)).sort (· ≤ ·)) 1 p
  have hfun : (fun acc j =>
      if isInPlane (p j) != isInPlane (p (j + 1)) then
        localMul acc (localMul (Finsupp.single (pauliSite j 3) Complex.I)
                               (Finsupp.single (pauliSite (j + 1) 3) 1))
      else acc) =
      (fun acc j =>
        if isInPlane (p j) != isInPlane (p (j + 1)) then
          localMul acc (Finsupp.single (pauliSite j 3 + pauliSite (j + 1) 3) Complex.I)
        else acc) := by
    funext acc j; simp only [localMul_zz_pair]
  rw [hfun] at h
  exact h

lemma conjDPauli_Z (j : ℤ) :
    conjDPauli (pauliSite j 3) = Finsupp.single (pauliSite j 3) 1 := by
  rw [conjDPauli_eq_localMul, pauliSite_support_eq j (by decide)]
  have hbonds : ({j} : Finset ℤ) ∪ ({j} : Finset ℤ).image (· - 1) = {j - 1, j} := by
    ext k; simp [or_comm]
  rw [hbonds, finset_sort_pair (j - 1) j (by omega), List.foldl_cons, List.foldl_cons, List.foldl_nil]
  simp [pauliSite_apply_ne (by omega : j - 1 ≠ j), pauliSite_apply_self,
    pauliSite_apply_ne (by omega : j + 1 ≠ j), isInPlane]

lemma conjDPauli_inPlane (j : ℤ) {a : Fin 4} (ha : a = 1 ∨ a = 2) :
    conjDPauli (pauliSite j a) =
      Finsupp.single (pauliSite (j - 1) 3 + pauliSite j a + pauliSite (j + 1) 3) (-1) := by
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> decide
  have hip : isInPlane a = true := by rcases ha with rfl | rfl <;> rfl
  rw [conjDPauli_eq_localMul, pauliSite_support_eq j ha0]
  have hbonds : ({j} : Finset ℤ) ∪ ({j} : Finset ℤ).image (· - 1) = {j - 1, j} := by
    ext k; simp [or_comm]
  rw [hbonds, finset_sort_pair (j - 1) j (by omega), List.foldl_cons, List.foldl_cons, List.foldl_nil]
  have h1 : (isInPlane ((pauliSite j a) (j - 1)) != isInPlane ((pauliSite j a) (j - 1 + 1))) = true := by
    simp [pauliSite_apply_ne (by omega : j - 1 ≠ j), pauliSite_apply_self, isInPlane]; exact ha
  have h2 : (isInPlane ((pauliSite j a) j) != isInPlane ((pauliSite j a) (j + 1))) = true := by
    simp [pauliSite_apply_self, pauliSite_apply_ne (by omega : j + 1 ≠ j), isInPlane]; exact ha
  rw [ite_eq_left h1, ite_eq_left h2, show j - 1 + 1 = j by omega, localMul_assoc, localMul_zz_two_adj, localMul_single]
  have hdisj : Disjoint (pauliSite j a).support (pauliSite (j - 1) 3 + pauliSite (j + 1) 3).support := by
    rw [pauliSite_support_eq j ha0, Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_singleton] at hk1; subst hk1
    rw [Finsupp.mem_support_iff, Finsupp.add_apply,
        pauliSite_apply_ne (by omega : k ≠ k - 1), pauliSite_apply_ne (by omega : k ≠ k + 1)] at hk2
    simp at hk2
  have ⟨hph, hstr⟩ := pauliStringMul_comm_disjoint _ _ hdisj
  rw [hph, hstr]
  congr 1
  · ext k; simp [Finsupp.add_apply]; abel_nf
  · ring

lemma conjDPauli_inPlane_Z (j : ℤ) {a : Fin 4} (ha : a = 1 ∨ a = 2) :
    conjDPauli (pauliSite j a + pauliSite (j + 1) 3) =
      Finsupp.single (pauliSite (j - 1) 3 + pauliSite j a) (-1) := by
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> decide
  have hip : isInPlane a = true := by rcases ha with rfl | rfl <;> rfl
  rw [conjDPauli_eq_localMul]
  have hsupp : (pauliSite j a + pauliSite (j + 1) 3).support = {j, j + 1} := by
    ext m; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hm; by_contra h; push Not at h
      rw [pauliSite_apply_ne h.1 a, pauliSite_apply_ne h.2 3, add_zero] at hm; exact hm rfl
    · rintro (rfl | rfl)
      · rw [pauliSite_apply_self, pauliSite_apply_ne (by omega : m ≠ m + 1), add_zero]; exact ha0
      · rw [pauliSite_apply_ne (by omega : j + 1 ≠ j), pauliSite_apply_self, zero_add]; decide
  have hbonds : ({j, j + 1} : Finset ℤ) ∪ ({j, j + 1} : Finset ℤ).image (· - 1) = {j - 1, j, j + 1} := by
    ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ((rfl | rfl) | ⟨m, rfl | rfl, rfl⟩) <;> omega
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨j, Or.inl rfl, by omega⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
  rw [hsupp, hbonds, finset_sort_triple (j - 1) j (j + 1) (by omega) (by omega),
      List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  have hval_m1 : (pauliSite j a + pauliSite (j + 1) 3) (j - 1) = 0 := by
    simp [Finsupp.add_apply, pauliSite_apply_ne (by omega : j - 1 ≠ j), pauliSite_apply_ne (by omega : j - 1 ≠ j + 1)]
  have hval_0 : (pauliSite j a + pauliSite (j + 1) 3) j = a := by
    simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : j ≠ j + 1)]
  have hval_1 : (pauliSite j a + pauliSite (j + 1) 3) (j + 1) = 3 := by
    simp [Finsupp.add_apply, pauliSite_apply_ne (by omega : j + 1 ≠ j), pauliSite_apply_self]
  have hval_2 : (pauliSite j a + pauliSite (j + 1) 3) (j + 1 + 1) = 0 := by
    simp [Finsupp.add_apply, pauliSite_apply_ne (by omega : j + 1 + 1 ≠ j), pauliSite_apply_ne (by omega : j + 1 + 1 ≠ j + 1)]
  rw [show j - 1 + 1 = j by omega, hval_m1, hval_0, hval_1, hval_2]
  have hcond1 : (isInPlane 0 != isInPlane a) = true := by simp [isInPlane]; exact ha
  have hcond2 : (isInPlane a != isInPlane 3) = true := by simp [isInPlane]; exact ha
  have hcond3 : (isInPlane 3 != isInPlane 0) = false := by decide
  rw [ite_eq_left hcond1, ite_eq_left hcond2, ite_eq_right (by rw [hcond3]; decide),
      localMul_assoc, localMul_zz_two_adj, localMul_single]
  have hfst : (pauliStringMul (pauliSite j a + pauliSite (j + 1) 3)
      (pauliSite (j - 1) 3 + pauliSite (j + 1) 3)).1 = 1 := by
    unfold pauliStringMul; dsimp only
    apply Finset.prod_eq_one; intro k _
    by_cases hk1 : k = j - 1
    · subst hk1; simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : j - 1 ≠ j),
        pauliSite_apply_ne (by omega : j - 1 ≠ j + 1), pauliMulPhase_zero_left]
    · by_cases hk2 : k = j
      · subst hk2
        rw [Finsupp.add_apply, Finsupp.add_apply,
            pauliSite_apply_self, pauliSite_apply_ne (by omega : k ≠ k + 1),
            pauliSite_apply_ne (by omega : k ≠ k - 1), add_zero, zero_add, pauliMulPhase_zero_right]
      · by_cases hk3 : k = j + 1
        · subst hk3; simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : j + 1 ≠ j - 1),
            pauliSite_apply_ne (by omega : j + 1 ≠ j), pauliMulPhase_self]
        · simp [Finsupp.add_apply, pauliSite_apply_ne hk1, pauliSite_apply_ne hk2, pauliSite_apply_ne hk3,
            pauliMulPhase_zero_left]
  have hsnd : (pauliStringMul (pauliSite j a + pauliSite (j + 1) 3)
      (pauliSite (j - 1) 3 + pauliSite (j + 1) 3)).2 = pauliSite (j - 1) 3 + pauliSite j a := by
    ext k; rw [pauliStringMul_snd_apply]
    by_cases hk1 : k = j - 1
    · subst hk1; simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : j - 1 ≠ j),
        pauliSite_apply_ne (by omega : j - 1 ≠ j + 1), pauliMulIdx_zero_left]
    · by_cases hk2 : k = j
      · subst hk2
        rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
            pauliSite_apply_self, pauliSite_apply_ne (by omega : k ≠ k + 1),
            pauliSite_apply_ne (by omega : k ≠ k - 1), add_zero, zero_add, pauliMulIdx_zero_right]
        simp
      · by_cases hk3 : k = j + 1
        · subst hk3; simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : j + 1 ≠ j - 1),
            pauliSite_apply_ne (by omega : j + 1 ≠ j), pauliMulIdx_self]
        · simp [Finsupp.add_apply, pauliSite_apply_ne hk1, pauliSite_apply_ne hk2, pauliSite_apply_ne hk3,
            pauliMulIdx_zero_left]
  rw [hfst, hsnd]; simp

lemma applyLinInf_single (f : PauliStringInf → LocalOpInf) (p : PauliStringInf) (c : ℂ) :
    applyLinInf f (Finsupp.single p c) = c • f p := by
  unfold applyLinInf; rw [Finsupp.sum_single_index (by simp)]

lemma applyLinInf_neg (f : PauliStringInf → LocalOpInf) (A : LocalOpInf) :
    applyLinInf f (-A) = -applyLinInf f A := by
  have : -A = (-1 : ℂ) • A := by simp
  rw [this, applyLinInf_smul]; simp

lemma tauUhInf_single_comp (h : ℝ) (p : PauliStringInf) :
    tauUhInf h (Finsupp.single p 1) =
      applyLinInf (applySiteChannel (conjFhSite h))
        (applyLinInf conjDPauli
          (applySiteChannel (conjKbSite (Real.pi / 4)) p)) := by
  unfold tauUhInf
  rw [heisenbergUbhInf_eq_comp, applyLinInf_single, one_smul]

lemma pauliStringMul_pair_disj {j k : ℤ} (hjk : j ≠ k) {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) :
    (pauliStringMul (pauliSite j a) (pauliSite k b)).1 = 1 ∧
    (pauliStringMul (pauliSite j a) (pauliSite k b)).2 = pauliSite j a + pauliSite k b :=
  pauliStringMul_comm_disjoint _ _ (by
    rw [pauliSite_support_eq j ha, pauliSite_support_eq k hb]; simp [hjk])

lemma tauUhInf_Y (h : ℝ) (j : ℤ) :
    tauUhInf h (Finsupp.single (pauliSite j 2) 1) = Finsupp.single (pauliSite j 3) (-1) := by
  rw [tauUhInf_single_comp, applySiteChannel_singleton _ j (by decide), conjKbSite_pi_4]
  dsimp only
  rw [applyLinInf_single, conjDPauli_Z, applyLinInf_smul, applyLinInf_single,
      applySiteChannel_singleton _ j (by decide), conjFhSite]
  simp


end StrongETHCircuits
