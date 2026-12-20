import ChallengeDefs

open scoped BigOperators Matrix ComplexConjugate

namespace StrongETHCircuits

/-! ## 1. Operator-Norm, Inner-Product, and Clique Lemmas -/

lemma innerProd_add_right {L : ℕ} (ψ φ₁ φ₂ : Config L → ℂ) :
    innerProd ψ (φ₁ + φ₂) = innerProd ψ φ₁ + innerProd ψ φ₂ := by
  simp [innerProd, mul_add, Finset.sum_add_distrib]

lemma innerProd_sub_right {L : ℕ} (ψ φ₁ φ₂ : Config L → ℂ) :
    innerProd ψ (φ₁ - φ₂) = innerProd ψ φ₁ - innerProd ψ φ₂ := by
  simp [innerProd, mul_sub, Finset.sum_sub_distrib]

lemma innerProd_smul_right {L : ℕ} (c : ℂ) (ψ φ : Config L → ℂ) :
    innerProd ψ (c • φ) = c * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; ext s; ring

lemma innerProd_smul_left {L : ℕ} (c : ℂ) (ψ φ : Config L → ℂ) :
    innerProd (c • ψ) φ = conj c * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  congr 1; ext s; ring

lemma innerProd_self_eq_vecNormSq {L : ℕ} (φ : Config L → ℂ) :
    innerProd φ φ = (vecNormSq φ : ℂ) := by
  simp only [innerProd, vecNormSq, Complex.ofReal_sum]
  congr 1; ext s
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma vecNormSq_nonneg {L : ℕ} (φ : Config L → ℂ) : 0 ≤ vecNormSq φ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNormSq_smul {L : ℕ} (c : ℂ) (φ : Config L → ℂ) :
    vecNormSq (c • φ) = ‖c‖ ^ 2 * vecNormSq φ := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma innerProd_conjTranspose_left {L : ℕ} (A : QubitOp L) (ψ φ : Config L → ℂ) :
    innerProd (A.mulVec ψ) φ = innerProd ψ (Aᴴ.mulVec φ) := by
  simp only [innerProd, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; ext s; congr 1; ext t
  rw [Complex.star_def]; ring

lemma innerProd_mulVec_unitary {L : ℕ} {U : QubitOp L} (hU : Uᴴ * U = 1) (ψ φ : Config L → ℂ) :
    innerProd (U.mulVec ψ) (U.mulVec φ) = innerProd ψ φ := by
  rw [innerProd_conjTranspose_left, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma cauchy_schwarz_innerProd {L : ℕ} (ψ φ : Config L → ℂ) :
    ‖innerProd ψ φ‖ ^ 2 ≤ vecNormSq ψ * vecNormSq φ := by
  have htri : ‖innerProd ψ φ‖ ≤ ∑ s : Config L, ‖ψ s‖ * ‖φ s‖ := by
    calc ‖∑ s : Config L, conj (ψ s) * φ s‖
        ≤ ∑ s : Config L, ‖conj (ψ s) * φ s‖ := norm_sum_le _ _
      _ = ∑ s : Config L, ‖ψ s‖ * ‖φ s‖ := by
          congr 1; ext s; rw [norm_mul, Complex.norm_conj]
  have hcs : (∑ s : Config L, ‖ψ s‖ * ‖φ s‖) ^ 2 ≤
      (∑ s : Config L, ‖ψ s‖ ^ 2) * (∑ s : Config L, ‖φ s‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => ‖ψ s‖) (fun s => ‖φ s‖)
  calc ‖innerProd ψ φ‖ ^ 2
      ≤ (∑ s : Config L, ‖ψ s‖ * ‖φ s‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ vecNormSq ψ * vecNormSq φ := hcs

lemma expectVal_le_opNorm {L : ℕ} {φ : Config L → ℂ} {A : QubitOp L} {C : ℝ}
    (hφ : isNormalized φ) (hA : OpNormLe A C) :
    ‖expectVal φ A‖ ≤ C := by
  have h1 : ‖expectVal φ A‖ ^ 2 ≤ vecNormSq φ * vecNormSq (A.mulVec φ) :=
    cauchy_schwarz_innerProd φ (A.mulVec φ)
  have h2 : vecNormSq (A.mulVec φ) ≤ C ^ 2 * vecNormSq φ := hA.2 φ
  rw [hφ] at h1 h2
  simp only [one_mul, mul_one] at h1 h2
  have hsq : ‖expectVal φ A‖ ^ 2 ≤ C ^ 2 := le_trans h1 h2
  nlinarith [norm_nonneg (expectVal φ A), hA.1]

lemma expectVal_add {L : ℕ} (φ : Config L → ℂ) (A B : QubitOp L) :
    expectVal φ (A + B) = expectVal φ A + expectVal φ B := by
  simp [expectVal, Matrix.add_mulVec, innerProd_add_right]

lemma expectVal_sub {L : ℕ} (φ : Config L → ℂ) (A B : QubitOp L) :
    expectVal φ (A - B) = expectVal φ A - expectVal φ B := by
  simp [expectVal, Matrix.sub_mulVec, innerProd_sub_right]

lemma expectVal_smul {L : ℕ} (φ : Config L → ℂ) (c : ℂ) (A : QubitOp L) :
    expectVal φ (c • A) = c * expectVal φ A := by
  simp [expectVal, Matrix.smul_mulVec, innerProd_smul_right]

lemma expectVal_one {L : ℕ} {φ : Config L → ℂ} (hφ : isNormalized φ) :
    expectVal φ 1 = 1 := by
  rw [expectVal, Matrix.one_mulVec, innerProd_self_eq_vecNormSq]
  exact_mod_cast hφ

lemma lem_pinch_coboundary {L : ℕ} {U : QubitOp L} (hU : Uᴴ * U = 1)
    {φ : Config L → ℂ} (hφ : isNormalized φ) {μ : ℂ} (hμ : U.mulVec φ = μ • φ)
    (O B : QubitOp L) :
    expectVal φ (O + (Uᴴ * B * U - B)) = expectVal φ O := by
  rw [expectVal_add, expectVal_sub]
  suffices h : expectVal φ (Uᴴ * B * U) = expectVal φ B by rw [h, sub_self, add_zero]
  have hnorm : ‖μ‖ ^ 2 = 1 := by
    have h1 : innerProd (U.mulVec φ) (U.mulVec φ) = innerProd φ φ :=
      innerProd_mulVec_unitary hU φ φ
    rw [hμ, innerProd_self_eq_vecNormSq, innerProd_self_eq_vecNormSq, vecNormSq_smul, hφ, mul_one] at h1
    exact_mod_cast h1
  have hmu : conj μ * μ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast hnorm
  calc expectVal φ (Uᴴ * B * U)
      = innerProd φ (Uᴴ.mulVec (B.mulVec (U.mulVec φ))) := by
        simp [expectVal, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = innerProd (U.mulVec φ) (B.mulVec (U.mulVec φ)) :=
        (innerProd_conjTranspose_left U φ _).symm
    _ = innerProd (μ • φ) (μ • B.mulVec φ) := by rw [hμ, Matrix.mulVec_smul]
    _ = conj μ * (μ * innerProd φ (B.mulVec φ)) := by rw [innerProd_smul_left, innerProd_smul_right]
    _ = (conj μ * μ) * expectVal φ B := by unfold expectVal; ring
    _ = expectVal φ B := by rw [hmu, one_mul]

lemma opNormLe_of_hermitian_sq {L : ℕ} {A : QubitOp L} {C : ℝ}
    (hC : 0 ≤ C) (hH : A.IsHermitian) (hsq : A * A = ((C ^ 2 : ℝ) : ℂ) • (1 : QubitOp L)) :
    OpNormLe A C := by
  refine ⟨hC, fun ψ => ?_⟩
  have h1 : innerProd (A.mulVec ψ) (A.mulVec ψ) = innerProd ψ ((A * A).mulVec ψ) := by
    rw [innerProd_conjTranspose_left, hH.eq, Matrix.mulVec_mulVec]
  rw [hsq, Matrix.smul_mulVec, Matrix.one_mulVec, innerProd_smul_right,
    innerProd_self_eq_vecNormSq, innerProd_self_eq_vecNormSq] at h1
  have h2 : vecNormSq (A.mulVec ψ) = C ^ 2 * vecNormSq ψ := by exact_mod_cast h1
  exact le_of_eq h2

lemma lem_clique_finite_opNorm {L m : ℕ} (Q : Fin m → QubitOp L) (c : Fin m → ℝ)
    (hH : ∀ i, (Q i).IsHermitian)
    (hsq : ∀ i, Q i * Q i = 1)
    (hanti : ∀ i j, i ≠ j → Q i * Q j + Q j * Q i = 0) :
    OpNormLe (∑ i : Fin m, (c i : ℂ) • Q i) (Real.sqrt (∑ i : Fin m, c i ^ 2)) := by
  set S : QubitOp L := ∑ i : Fin m, (c i : ℂ) • Q i
  have hSH : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    congr 1; ext i
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hH i).eq]
  have hSsq : S * S = ((∑ i : Fin m, c i ^ 2 : ℝ) : ℂ) • (1 : QubitOp L) := by
    have hexp : S * S = ∑ i : Fin m, ∑ j : Fin m, ((c i * c j : ℝ) : ℂ) • (Q i * Q j) := by
      simp only [S, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Complex.ofReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, ((c i * c j : ℝ) : ℂ) • (Q i * Q j) =
        ∑ i : Fin m, ((c i ^ 2 : ℝ) : ℂ) • (1 : QubitOp L) +
        ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then ((c i * c j : ℝ) : ℂ) • (Q i * Q j) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiag : ((c i ^ 2 : ℝ) : ℂ) • (1 : QubitOp L) =
          ∑ j : Fin m, if i = j then ((c i * c j : ℝ) : ℂ) • (Q i * Q j) else 0 := by
        simp [Finset.sum_ite_eq, hsq i, sq]
      rw [hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [h]
    have hoff : ∑ i : Fin m, ∑ j : Fin m,
        (if i ≠ j then ((c i * c j : ℝ) : ℂ) • (Q i * Q j) else 0) = 0 := by
      have hdup : (2 : ℂ) • ∑ i : Fin m, ∑ j : Fin m,
          (if i ≠ j then ((c i * c j : ℝ) : ℂ) • (Q i * Q j) else 0) = 0 := by
        have hswap : ∑ i : Fin m, ∑ j : Fin m,
            (if i ≠ j then ((c i * c j : ℝ) : ℂ) • (Q i * Q j) else 0) =
            ∑ i : Fin m, ∑ j : Fin m,
            (if i ≠ j then ((c i * c j : ℝ) : ℂ) • (Q j * Q i) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i = j
          · subst h; simp
          · simp [h, Ne.symm h, mul_comm]
        rw [two_smul]
        conv_lhs => rhs; rw [hswap]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro j _
        by_cases h : i ≠ j
        · rw [ite_eq_left h, ite_eq_left h, ← smul_add, hanti i j h, smul_zero]
        · simp [h]
      exact (smul_eq_zero.mp hdup).resolve_left two_ne_zero
    rw [hexp, hsplit, hoff, add_zero, ← Finset.sum_smul, Complex.ofReal_sum]
  have hnonneg : 0 ≤ ∑ i : Fin m, c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply opNormLe_of_hermitian_sq (Real.sqrt_nonneg _) hSH
  rw [Real.sq_sqrt hnonneg]
  exact hSsq

lemma rpow_neg_half_eq_sqrt_div {m : ℕ} (hm : 0 < m) :
    (m : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt (m : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Real.rpow_neg (le_of_lt hm_pos), ← Real.sqrt_eq_rpow]
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
  field_simp [hsqrt_ne]
  exact (Real.sq_sqrt (le_of_lt hm_pos)).symm

lemma lem_clique_finite {L m : ℕ} (hm : 0 < m) (Q : Fin m → QubitOp L)
    (hH : ∀ i, (Q i).IsHermitian)
    (hsq : ∀ i, Q i * Q i = 1)
    (hanti : ∀ i j, i ≠ j → Q i * Q j + Q j * Q i = 0)
    {φ : Config L → ℂ} (hφ : isNormalized φ) {q : ℂ}
    (hq : ∀ i, expectVal φ (Q i) = q) :
    ‖q‖ ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hnorm : OpNormLe (∑ i : Fin m, Q i) (Real.sqrt (m : ℝ)) := by
    have h := lem_clique_finite_opNorm Q (fun _ => (1 : ℝ)) hH hsq hanti
    simpa using h
  have hexp : expectVal φ (∑ i : Fin m, Q i) = (m : ℂ) * q := by
    have : ∀ (s : Finset (Fin m)), expectVal φ (∑ i ∈ s, Q i) = ∑ i ∈ s, expectVal φ (Q i) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp [expectVal, innerProd]
      | cons a s ha ih => rw [Finset.sum_cons, expectVal_add, ih, Finset.sum_cons]
    rw [this]; simp [hq]
  have hle : ‖(m : ℂ) * q‖ ≤ Real.sqrt (m : ℝ) := by
    rw [← hexp]; exact expectVal_le_opNorm hφ hnorm
  rw [norm_mul, Complex.norm_natCast] at hle
  rw [rpow_neg_half_eq_sqrt_div hm, le_div_iff₀ (Nat.cast_pos.mpr hm), mul_comm]
  exact hle

/-! ### Infinite-chain clique lemma -/

lemma localMul_add_left (A₁ A₂ B : LocalOpInf) :
    localMul (A₁ + A₂) B = localMul A₁ B + localMul A₂ B := by
  unfold localMul
  rw [Finsupp.sum_add_index' (by intro p; simp) (by intro p c₁ c₂; simp [add_mul, Finsupp.sum_add])]

lemma localMul_add_right (A B₁ B₂ : LocalOpInf) :
    localMul A (B₁ + B₂) = localMul A B₁ + localMul A B₂ := by
  unfold localMul
  rw [← Finsupp.sum_add]
  congr 1; ext p ca
  rw [Finsupp.sum_add_index' (by intro q; simp) (by
    intro q c₁ c₂
    cases h : pauliStringMul p q with
    | mk ph r => rw [← Finsupp.single_add]; dsimp only; congr 1; ring)]

lemma localMul_smul_left (c : ℂ) (A B : LocalOpInf) :
    localMul (c • A) B = c • localMul A B := by
  unfold localMul
  rw [Finsupp.sum_smul_index' (by intro p; simp), Finsupp.smul_sum]
  congr 1; funext p ca
  rw [Finsupp.smul_sum]
  congr 1; funext q cb
  simp [mul_assoc, Finsupp.smul_single]

lemma localMul_smul_right (c : ℂ) (A B : LocalOpInf) :
    localMul A (c • B) = c • localMul A B := by
  unfold localMul
  rw [Finsupp.smul_sum]
  congr 1; funext p ca
  rw [Finsupp.sum_smul_index' (by intro q; simp), Finsupp.smul_sum]
  congr 1; funext q cb
  simp only [Finsupp.smul_single, smul_eq_mul]
  congr 1; ring

lemma pauliStringMul_zero_left (q : PauliStringInf) : pauliStringMul 0 q = (1, q) := by
  simp only [pauliStringMul, Finsupp.support_zero, Finset.empty_union, Prod.mk.injEq]
  constructor
  · apply Finset.prod_eq_one; intro j _; simp [pauliMulPhase]
  · ext j
    have hsum : (q.support.sum fun k => pauliSite k (pauliMulIdx 0 (q k))) j =
        ∑ k ∈ q.support, pauliSite k (pauliMulIdx 0 (q k)) j :=
      Finsupp.finsetSum_apply _ _ _
    simp only [Finsupp.zero_apply]
    rw [hsum]
    by_cases hj : j ∈ q.support
    · rw [Finset.sum_eq_single j]
      · have hqj : q j ≠ 0 := Finsupp.mem_support_iff.mp hj
        simp [pauliMulIdx, pauliSite, hqj]
      · intro k _ hkj
        unfold pauliSite; split_ifs <;> simp [hkj]
      · intro h; exact absurd hj h
    · rw [Finsupp.notMem_support_iff.mp hj]
      suffices h : ∑ k ∈ q.support, pauliSite k (pauliMulIdx 0 (q k)) j = 0 by
        rw [h]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkj : k ≠ j := fun heq => hj (heq ▸ hk)
      unfold pauliSite; split_ifs <;> simp [hkj]

lemma pauliStringMul_zero_right (p : PauliStringInf) : pauliStringMul p 0 = (1, p) := by
  simp only [pauliStringMul, Finsupp.support_zero, Finset.union_empty, Prod.mk.injEq]
  constructor
  · apply Finset.prod_eq_one; intro j _; simp [pauliMulPhase]
  · ext j
    have hsum : (p.support.sum fun k => pauliSite k (pauliMulIdx (p k) 0)) j =
        ∑ k ∈ p.support, pauliSite k (pauliMulIdx (p k) 0) j :=
      Finsupp.finsetSum_apply _ _ _
    simp only [Finsupp.zero_apply]
    rw [hsum]
    by_cases hj : j ∈ p.support
    · rw [Finset.sum_eq_single j]
      · have hpj : p j ≠ 0 := Finsupp.mem_support_iff.mp hj
        simp [pauliMulIdx, pauliSite, hpj]
      · intro k _ hkj
        unfold pauliSite; split_ifs <;> simp [hkj]
      · intro h; exact absurd hj h
    · rw [Finsupp.notMem_support_iff.mp hj]
      suffices h : ∑ k ∈ p.support, pauliSite k (pauliMulIdx (p k) 0) j = 0 by
        rw [h]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkj : k ≠ j := fun heq => hj (heq ▸ hk)
      unfold pauliSite; split_ifs <;> simp [hkj]

lemma localMul_one_left (A : LocalOpInf) : localMul (Finsupp.single 0 1) A = A := by
  unfold localMul
  rw [Finsupp.sum_single_index (by simp)]
  conv_rhs => rw [← Finsupp.sum_single A]
  congr 1; ext q cb
  rw [pauliStringMul_zero_left q]; simp

lemma localMul_one_right (A : LocalOpInf) : localMul A (Finsupp.single 0 1) = A := by
  unfold localMul
  conv_rhs => rw [← Finsupp.sum_single A]
  congr 1; ext p ca
  rw [Finsupp.sum_single_index (by simp), pauliStringMul_zero_right p]; simp

lemma localMul_sum_left {ι : Type*} (s : Finset ι) (f : ι → LocalOpInf) (B : LocalOpInf) :
    localMul (∑ i ∈ s, f i) B = ∑ i ∈ s, localMul (f i) B := by
  induction s using Finset.cons_induction with
  | empty => simp [localMul]
  | cons a s ha ih => rw [Finset.sum_cons, localMul_add_left, ih, Finset.sum_cons]

lemma localMul_sum_right {ι : Type*} (s : Finset ι) (A : LocalOpInf) (f : ι → LocalOpInf) :
    localMul A (∑ i ∈ s, f i) = ∑ i ∈ s, localMul A (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [localMul]
  | cons a s ha ih => rw [Finset.sum_cons, localMul_add_right, ih, Finset.sum_cons]

lemma localStar_add (A B : LocalOpInf) : localStar (A + B) = localStar A + localStar B := by
  unfold localStar
  rw [Finsupp.sum_add_index' (by intro p; simp) (by intro p c₁ c₂; simp [map_add, Finsupp.single_add])]

lemma localStar_smul (c : ℂ) (A : LocalOpInf) : localStar (c • A) = conj c • localStar A := by
  unfold localStar
  rw [Finsupp.sum_smul_index' (by intro p; simp), Finsupp.smul_sum]
  congr 1; ext p ca
  simp [map_mul, Finsupp.smul_single]

lemma localStar_sub (A B : LocalOpInf) : localStar (A - B) = localStar A - localStar B := by
  rw [sub_eq_add_neg, sub_eq_add_neg, localStar_add]
  congr 1
  have : -B = (-1 : ℂ) • B := by simp
  rw [this, localStar_smul]; simp

lemma localStar_one : localStar (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  simp [localStar, Finsupp.sum_single_index]

lemma localStar_sum {ι : Type*} (s : Finset ι) (f : ι → LocalOpInf) :
    localStar (∑ i ∈ s, f i) = ∑ i ∈ s, localStar (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [localStar]
  | cons a s ha ih => rw [Finset.sum_cons, localStar_add, ih, Finset.sum_cons]

lemma localMul_sub_left (A₁ A₂ B : LocalOpInf) :
    localMul (A₁ - A₂) B = localMul A₁ B - localMul A₂ B := by
  rw [sub_eq_add_neg, sub_eq_add_neg, localMul_add_left]
  congr 1
  have : -A₂ = (-1 : ℂ) • A₂ := by simp
  rw [this, localMul_smul_left]; simp

lemma localMul_sub_right (A B₁ B₂ : LocalOpInf) :
    localMul A (B₁ - B₂) = localMul A B₁ - localMul A B₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, localMul_add_right]
  congr 1
  have : -B₂ = (-1 : ℂ) • B₂ := by simp
  rw [this, localMul_smul_right]; simp

lemma lem_clique_inf {m : ℕ} (hm : 0 < m) (ω : InfChainState) (Q : Fin m → LocalOpInf)
    (hH : ∀ i, localStar (Q i) = Q i)
    (hsq : ∀ i, localMul (Q i) (Q i) = Finsupp.single 0 1)
    (hanti : ∀ i j, i ≠ j → localMul (Q i) (Q j) + localMul (Q j) (Q i) = 0)
    {q : ℂ} (hq : ∀ i, ω.toFun (Q i) = q) :
    ‖q‖ ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  set S : LocalOpInf := ∑ i : Fin m, Q i
  have hSH : localStar S = S := by
    rw [localStar_sum]
    exact Finset.sum_congr rfl fun i _ => hH i
  have hSsq : localMul S S = (m : ℂ) • Finsupp.single 0 1 := by
    rw [localMul_sum_left]
    have hexp : ∑ i : Fin m, localMul (Q i) S =
        ∑ i : Fin m, ∑ j : Fin m, localMul (Q i) (Q j) :=
      Finset.sum_congr rfl fun i _ => localMul_sum_right _ _ _
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, localMul (Q i) (Q j) =
        ∑ i : Fin m, (Finsupp.single 0 1 : LocalOpInf) +
        ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then localMul (Q i) (Q j) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiag : (Finsupp.single 0 1 : LocalOpInf) =
          ∑ j : Fin m, if i = j then localMul (Q i) (Q j) else 0 := by
        simp [Finset.sum_ite_eq, hsq i]
      rw [hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [h]
    have hoff : ∑ i : Fin m, ∑ j : Fin m,
        (if i ≠ j then localMul (Q i) (Q j) else 0) = 0 := by
      have hdup : (2 : ℂ) • ∑ i : Fin m, ∑ j : Fin m,
          (if i ≠ j then localMul (Q i) (Q j) else 0) = 0 := by
        have hswap : ∑ i : Fin m, ∑ j : Fin m,
            (if i ≠ j then localMul (Q i) (Q j) else 0) =
            ∑ i : Fin m, ∑ j : Fin m,
            (if i ≠ j then localMul (Q j) (Q i) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i = j
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [two_smul]
        conv_lhs => rhs; rw [hswap]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro j _
        by_cases h : i ≠ j
        · rw [ite_eq_left h, ite_eq_left h, hanti i j h]
        · simp [h]
      exact (smul_eq_zero.mp hdup).resolve_left two_ne_zero
    rw [hexp, hsplit, hoff, add_zero, Finset.sum_const, Finset.card_fin]
    ext p; simp
  have hS_im : (ω.toFun S).im = 0 := by
    have hpos := (ω.pos (S + Finsupp.single 0 1)).2
    have hexp : localMul (localStar (S + Finsupp.single 0 1)) (S + Finsupp.single 0 1) =
        ((m : ℂ) + 1) • Finsupp.single 0 1 + (2 : ℂ) • S := by
      rw [localStar_add, hSH, localStar_one, localMul_add_left, localMul_add_right,
        localMul_add_right, hSsq, localMul_one_right, localMul_one_left, localMul_one_left]
      rw [two_smul, add_smul, one_smul]; abel
    rw [hexp, map_add, map_smul, map_smul, ω.map_one] at hpos
    simp only [smul_eq_mul, mul_one, Complex.add_im, Complex.natCast_im, Complex.one_im,
      Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, zero_add] at hpos
    linarith
  have hS_re_sq : (ω.toFun S).re ^ 2 ≤ (m : ℝ) := by
    set r : ℝ := (ω.toFun S).re
    have hpos := (ω.pos (S - (r : ℂ) • Finsupp.single 0 1)).1
    have hexp : localMul (localStar (S - (r : ℂ) • Finsupp.single 0 1))
        (S - (r : ℂ) • Finsupp.single 0 1) =
        ((m : ℂ) + (r : ℂ) ^ 2) • Finsupp.single 0 1 - (2 * (r : ℂ)) • S := by
      rw [localStar_sub, hSH, localStar_smul, Complex.conj_ofReal, localStar_one,
        localMul_sub_left, localMul_sub_right, localMul_sub_right,
        hSsq, localMul_smul_left, localMul_smul_right, localMul_smul_right,
        localMul_one_right, localMul_smul_left, localMul_one_left, localMul_one_left]
      rw [add_smul, sq, mul_smul, two_mul, add_smul]; abel
    rw [hexp, map_sub, map_smul, map_smul, ω.map_one] at hpos
    have hre_val : (((m : ℂ) + (r : ℂ) ^ 2) * 1 - (2 * (r : ℂ)) * ω.toFun S).re =
        (m : ℝ) + r ^ 2 - 2 * r * r := by
      simp only [mul_one, Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, sq,
        Complex.re_ofNat, Complex.im_ofNat]
      simp [r]
    rw [smul_eq_mul, smul_eq_mul, hre_val] at hpos
    nlinarith
  have hS_norm : ‖ω.toFun S‖ ≤ Real.sqrt (m : ℝ) := by
    have : ‖ω.toFun S‖ = |(ω.toFun S).re| := by
      rw [Complex.norm_def, Complex.normSq_apply, hS_im, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]
    rw [this]
    calc |(ω.toFun S).re|
        = Real.sqrt ((ω.toFun S).re ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hS_re_sq
  have hS_val : ω.toFun S = (m : ℂ) * q := by
    simp [S, map_sum, hq]
  rw [hS_val, norm_mul, Complex.norm_natCast] at hS_norm
  rw [rpow_neg_half_eq_sqrt_div hm, le_div_iff₀ (Nat.cast_pos.mpr hm), mul_comm]
  exact hS_norm

/-! ## 2. Pauli Algebra and Heisenberg Action `τ_h` on Finite Rings -/

/-- Ring Pauli string: assigns `0=I, 1=X, 2=Y, 3=Z` to each site in `Fin L`. -/
abbrev RingPauli (L : ℕ) := Fin L → Fin 4

/-- Operator corresponding to a Pauli string on `Fin L`. -/
def ringPauliOp {L : ℕ} (p : RingPauli L) : QubitOp L :=
  siteLayer L (fun j => pauliMat (p j))

/-- Previous site on a ring of length `L`. -/
def prevSite (L : ℕ) (j : Fin L) : Fin L :=
  ⟨(j.val + L - 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0)⟩

lemma nextSite_prevSite (L : ℕ) (j : Fin L) : nextSite L (prevSite L j) = j := by
  ext; simp only [nextSite, prevSite]
  have hL : 0 < L := Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0
  have hj := j.isLt
  by_cases h0 : j.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
      show L - 1 + 1 = L by omega, Nat.mod_self]
  · rw [show j.val + L - 1 = (j.val - 1) + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : j.val - 1 < L),
      show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]

lemma prevSite_nextSite (L : ℕ) (j : Fin L) : prevSite L (nextSite L j) = j := by
  ext; simp only [nextSite, prevSite]
  have hL : 0 < L := Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0
  have hj := j.isLt
  by_cases hlast : j.val + 1 = L
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < L),
      show j.val + 1 + L - 1 = j.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

lemma nextSite_injective (L : ℕ) : Function.Injective (nextSite L) := by
  intro a b h; have := congrArg (prevSite L) h; simpa [prevSite_nextSite] using this

lemma prevSite_injective (L : ℕ) : Function.Injective (prevSite L) := by
  intro a b h; have := congrArg (nextSite L) h; simpa [nextSite_prevSite] using this

lemma nextSite_ne_self {L : ℕ} (hL : 2 ≤ L) (j : Fin L) : nextSite L j ≠ j := by
  intro h; have hv := congrArg Fin.val h; simp only [nextSite] at hv; have hj := j.isLt
  by_cases hlast : j.val + 1 = L
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < L)] at hv; omega

lemma prevSite_ne_self {L : ℕ} (hL : 2 ≤ L) (j : Fin L) : prevSite L j ≠ j := by
  intro h; have hv := congrArg Fin.val h; simp only [prevSite] at hv; have hj := j.isLt
  by_cases h0 : j.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hv; omega
  · rw [show j.val + L - 1 = (j.val - 1) + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : j.val - 1 < L)] at hv; omega

lemma prevSite_ne_nextSite {L : ℕ} (hL : 3 ≤ L) (j : Fin L) : prevSite L j ≠ nextSite L j := by
  intro h; have hv := congrArg Fin.val h; simp only [prevSite, nextSite] at hv; have hj := j.isLt
  by_cases h0 : j.val = 0
  · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
      Nat.mod_eq_of_lt (by omega : 1 < L)] at hv; omega
  · by_cases hlast : j.val + 1 = L
    · rw [hlast, Nat.mod_self, show j.val + L - 1 = (j.val - 1) + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < L)] at hv; omega
    · rw [show j.val + L - 1 = (j.val - 1) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : j.val - 1 < L),
        Nat.mod_eq_of_lt (by omega : j.val + 1 < L)] at hv; omega

lemma pauliMat_mul (a b : Fin 4) :
    pauliMat a * pauliMat b = pauliMulPhase a b • pauliMat (pauliMulIdx a b) := by
  fin_cases a <;> fin_cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliI, pauliX, pauliY, pauliZ, pauliMulPhase, pauliMulIdx, Matrix.mul_apply]

lemma pauliMat_hermitian (a : Fin 4) : (pauliMat a).IsHermitian := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliI, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

lemma pauliMulIdx_comm (a b : Fin 4) : pauliMulIdx a b = pauliMulIdx b a := by
  fin_cases a <;> fin_cases b <;> rfl

lemma pauliMulPhase_swap (a b : Fin 4) :
    pauliMulPhase b a = (if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then (-1 : ℂ) else 1) * pauliMulPhase a b := by
  fin_cases a <;> fin_cases b <;> simp [pauliMulPhase]

lemma siteLayer_mul {L : ℕ} (f g : Fin L → Matrix (Fin 2) (Fin 2) ℂ) :
    siteLayer L f * siteLayer L g = siteLayer L (fun j => f j * g j) := by
  ext s t
  simp only [Matrix.mul_apply, siteLayer]
  trans ∑ u : Config L, ∏ j : Fin L, (f j (s j) (u j) * g j (u j) (t j))
  · congr 1; ext u; rw [← Finset.prod_mul_distrib]
  · rw [Fintype.prod_sum]

lemma siteLayer_one {L : ℕ} : siteLayer L (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext s t
  simp only [siteLayer, Matrix.one_apply]
  by_cases h : s = t
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ : ∃ j : Fin L, s j ≠ t j := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

lemma siteLayer_conjTranspose {L : ℕ} (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ) :
    (siteLayer L f)ᴴ = siteLayer L (fun j => (f j)ᴴ) := by
  ext s t; simp only [Matrix.conjTranspose_apply, siteLayer, star_prod]

lemma siteLayer_smul_update {L : ℕ} (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ)
    (j : Fin L) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteLayer L (Function.update f j (c • A)) = c • siteLayer L (Function.update f j A) := by
  ext s t
  simp only [siteLayer, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 1; congr 1
  apply Finset.prod_congr rfl; intro k hk
  simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

lemma siteLayer_add_update {L : ℕ} (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ)
    (j : Fin L) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteLayer L (Function.update f j (A + B)) =
      siteLayer L (Function.update f j A) + siteLayer L (Function.update f j B) := by
  ext s t
  simp only [siteLayer, Matrix.add_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self, Matrix.add_apply, add_mul]
  have hrest : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      ∏ k ∈ Finset.univ.erase j, Function.update f j M k (s k) (t k) =
      ∏ k ∈ Finset.univ.erase j, f k (s k) (t k) := by
    intro M; apply Finset.prod_congr rfl; intro k hk
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest A, hrest B, hrest (A + B)]

lemma tensorPow_eq_siteLayer {L : ℕ} (V : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPow L V = siteLayer L (fun _ => V) := rfl

lemma ringPauliOp_zero {L : ℕ} : ringPauliOp (fun _ : Fin L => (0 : Fin 4)) = 1 := by
  have h : (fun _ : Fin L => pauliMat 0) = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext _ a b; fin_cases a <;> fin_cases b <;> simp [pauliMat, pauliI]
  unfold ringPauliOp; rw [h]; exact siteLayer_one

lemma ringPauliOp_mul {L : ℕ} (p q : RingPauli L) :
    ringPauliOp p * ringPauliOp q =
      (∏ j : Fin L, pauliMulPhase (p j) (q j)) •
        ringPauliOp (fun j => pauliMulIdx (p j) (q j)) := by
  unfold ringPauliOp; rw [siteLayer_mul]
  ext s t
  simp only [siteLayer, Matrix.smul_apply, smul_eq_mul, pauliMat_mul, Finset.prod_mul_distrib]

lemma ringPauliOp_hermitian {L : ℕ} (p : RingPauli L) : (ringPauliOp p).IsHermitian := by
  rw [Matrix.IsHermitian, ringPauliOp, siteLayer_conjTranspose]
  have : (fun j => (pauliMat (p j))ᴴ) = fun j => pauliMat (p j) := by
    funext j; exact (pauliMat_hermitian (p j)).eq
  rw [this]

lemma ringPauliOp_sq {L : ℕ} (p : RingPauli L) : ringPauliOp p * ringPauliOp p = 1 := by
  rw [ringPauliOp_mul]
  have h1 : ∏ j : Fin L, pauliMulPhase (p j) (p j) = 1 :=
    Finset.prod_eq_one fun j _ => by generalize p j = a; fin_cases a <;> simp [pauliMulPhase]
  have h2 : (fun j => pauliMulIdx (p j) (p j)) = fun _ => 0 := by
    funext j; generalize p j = a; fin_cases a <;> rfl
  rw [h1, h2, one_smul, ringPauliOp_zero]

lemma ringPauliOp_comm_sign {L : ℕ} (p q : RingPauli L) :
    ringPauliOp q * ringPauliOp p =
      (∏ j : Fin L, (if p j ≠ 0 ∧ q j ≠ 0 ∧ p j ≠ q j then (-1 : ℂ) else 1)) •
        (ringPauliOp p * ringPauliOp q) := by
  rw [ringPauliOp_mul, ringPauliOp_mul, smul_smul]
  have hidx : (fun j => pauliMulIdx (q j) (p j)) = fun j => pauliMulIdx (p j) (q j) := by
    funext j; exact pauliMulIdx_comm _ _
  rw [hidx]; congr 1; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro j _; exact pauliMulPhase_swap (p j) (q j)

lemma ringPauliOp_anticomm_of_card_odd {L : ℕ} (p q : RingPauli L)
    (hodd : Odd (Finset.univ.filter (fun j : Fin L => p j ≠ 0 ∧ q j ≠ 0 ∧ p j ≠ q j)).card) :
    ringPauliOp p * ringPauliOp q + ringPauliOp q * ringPauliOp p = 0 := by
  rw [ringPauliOp_comm_sign p q]
  have hprod : ∏ j : Fin L, (if p j ≠ 0 ∧ q j ≠ 0 ∧ p j ≠ q j then (-1 : ℂ) else 1) = -1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    exact hodd.neg_one_pow
  rw [hprod, neg_one_smul, add_neg_cancel]

lemma embedOneSite_eq_siteLayer {L : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin L) :
    embedOneSite L A j = siteLayer L (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j A) := by
  ext s t
  simp only [embedOneSite, siteLayer]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  by_cases h : ∀ k : Fin L, k ≠ j → s k = t k
  · rw [ite_eq_left h]
    have hprod : ∏ k ∈ Finset.univ.erase j,
        Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j A k (s k) (t k) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        simp [Function.update_of_ne hkj, h k hkj]
    rw [hprod, mul_one]
  · rw [ite_eq_right h]; push Not at h; obtain ⟨k, hkj, hne⟩ := h
    have hzero : ∏ m ∈ Finset.univ.erase j,
        Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j A m (s m) (t m) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
        (by simp [Function.update_of_ne hkj, hne])
    rw [hzero, mul_zero]

lemma embedOneSite_pauli_eq_ringPauliOp {L : ℕ} (a : Fin 4) (j : Fin L) :
    embedOneSite L (pauliMat a) j = ringPauliOp (Function.update (fun _ => 0) j a) := by
  rw [embedOneSite_eq_siteLayer, ringPauliOp]
  congr 1; funext k
  by_cases h : k = j
  · subst h; simp
  · simp only [Function.update_of_ne h]
    ext a' b'; fin_cases a' <;> fin_cases b' <;> simp [pauliMat, pauliI]

lemma embedTwoSite_kron_eq_mul {L : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℂ) {j k : Fin L} (hjk : j ≠ k) :
    embedTwoSite L (twoSiteKron A B) j k = embedOneSite L A j * embedOneSite L B k := by
  rw [embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer, siteLayer_mul]
  ext s t
  simp only [embedTwoSite, twoSiteKron, siteLayer]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase _ _ hk_mem]
  simp only [Function.update_self, Function.update_of_ne hjk, Function.update_of_ne hjk.symm,
    Matrix.mul_one, Matrix.one_mul]
  by_cases h : ∀ m : Fin L, m ≠ j → m ≠ k → s m = t m
  · rw [ite_eq_left h]
    have hprod : ∏ m ∈ (Finset.univ.erase j).erase k,
        (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j A m *
         Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) k B m) (s m) (t m) = 1 :=
      Finset.prod_eq_one fun m hm => by
        have hmk : m ≠ k := Finset.ne_of_mem_erase hm
        have hmj : m ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        simp [Function.update_of_ne hmj, Function.update_of_ne hmk, h m hmj hmk]
    rw [hprod, mul_one]
  · rw [ite_eq_right h]; push Not at h; obtain ⟨m, hmj, hmk, hne⟩ := h
    have hm_mem : m ∈ (Finset.univ.erase j).erase k :=
      Finset.mem_erase.mpr ⟨hmk, Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩⟩
    have hzero : ∏ r ∈ (Finset.univ.erase j).erase k,
        (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j A r *
         Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) k B r) (s r) (t r) = 0 :=
      Finset.prod_eq_zero hm_mem (by simp [Function.update_of_ne hmj, Function.update_of_ne hmk, hne])
    rw [hzero, mul_zero, mul_zero]

/-! ### Unitarity of `shiftOp L` and `circuitUh L h` -/

lemma shiftOp_mulVec {L : ℕ} (φ : Config L → ℂ) (s : Config L) :
    (shiftOp L).mulVec φ s = φ (fun j => s (nextSite L j)) := by
  simp only [Matrix.mulVec, dotProduct, shiftOp]
  rw [Finset.sum_eq_single (fun j => s (nextSite L j))]
  · simp
  · intro t _ ht; rw [ite_eq_right, zero_mul]; intro h; exact ht (funext h)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma shiftOp_conjTranspose_mulVec {L : ℕ} (φ : Config L → ℂ) (t : Config L) :
    (shiftOp L)ᴴ.mulVec φ t = φ (fun j => t (prevSite L j)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, shiftOp]
  rw [Finset.sum_eq_single (fun j => t (prevSite L j))]
  · rw [ite_eq_left (fun j => by dsimp only; rw [prevSite_nextSite])]; simp
  · intro s _ hs
    have hne : ¬ ∀ j : Fin L, t j = s (nextSite L j) := fun h => by
      apply hs; ext j; rw [h (prevSite L j), nextSite_prevSite]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma shiftOp_unitary (L : ℕ) : (shiftOp L)ᴴ * shiftOp L = 1 := by
  ext s t
  have h1 : ((shiftOp L)ᴴ * shiftOp L).mulVec (fun u => if u = t then 1 else 0) s =
      (fun u => if u = t then 1 else 0) s := by
    rw [← Matrix.mulVec_mulVec, shiftOp_conjTranspose_mulVec, shiftOp_mulVec]
    have hcfg : (fun j => s (prevSite L (nextSite L j))) = s := by
      funext j; rw [prevSite_nextSite]
    simp only [hcfg]
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.one_apply] at h1 ⊢
  exact h1

lemma shiftOp_mul_conjTranspose (L : ℕ) : shiftOp L * (shiftOp L)ᴴ = 1 :=
  mul_eq_one_comm.mp (shiftOp_unitary L)

lemma shiftOp_conj_ringPauliOp {L : ℕ} (p : RingPauli L) :
    (shiftOp L)ᴴ * ringPauliOp p * shiftOp L = ringPauliOp (fun j => p (nextSite L j)) := by
  ext s t
  have h1 : ((shiftOp L)ᴴ * ringPauliOp p * shiftOp L).mulVec (fun u => if u = t then 1 else 0) s =
      (ringPauliOp (fun j => p (nextSite L j))).mulVec (fun u => if u = t then 1 else 0) s := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      shiftOp_conjTranspose_mulVec]
    simp only [Matrix.mulVec, dotProduct, ringPauliOp, siteLayer]
    refine Finset.sum_bij (fun u _ => fun m => u (nextSite L m)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ h; funext m
      have := congrFun h (prevSite L m); simpa [nextSite_prevSite] using this
    · intro v _; refine ⟨fun m => v (prevSite L m), Finset.mem_univ _, ?_⟩
      funext m; simp [prevSite_nextSite]
    · intro u _
      have hsh : ∑ x : Config L, shiftOp L u x * (if x = t then (1 : ℂ) else 0) =
          if (fun m => u (nextSite L m)) = t then 1 else 0 :=
        shiftOp_mulVec (fun x => if x = t then 1 else 0) u
      rw [hsh]; congr 1
      refine Finset.prod_bij (fun k _ => prevSite L k) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact prevSite_injective L h
      · intro m _; exact ⟨nextSite L m, Finset.mem_univ _, prevSite_nextSite L m⟩
      · intro k _; simp [nextSite_prevSite]
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h1
  exact h1

lemma kickGate_unitary (b : ℝ) : (kickGate b)ᴴ * kickGate b = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kickGate, pauliI, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal] <;>
    (try ring_nf; try simp [Complex.I_sq])

lemma fieldGate_unitary (h : ℝ) : (fieldGate h)ᴴ * fieldGate h = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fieldGate, pauliI, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal] <;>
    (try ring_nf; try simp [Complex.I_sq])

lemma tensorPow_unitary {L : ℕ} {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1) :
    (tensorPow L V)ᴴ * tensorPow L V = 1 := by
  rw [tensorPow_eq_siteLayer, siteLayer_conjTranspose, siteLayer_mul]
  simpa [hV] using siteLayer_one (L := L)

lemma isingDLayer_unitary (L : ℕ) : (isingDLayer L)ᴴ * isingDLayer L = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isingDLayer, Matrix.one_apply]
  by_cases h : s = t
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single s]
    · simp only [↓reduceIte, star_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have : conj (-Complex.I * (Real.pi / 4) * ((zSign (s j) : ℂ) * (zSign (s (nextSite L j)) : ℂ))) +
          (-Complex.I * (Real.pi / 4) * ((zSign (s j) : ℂ) * (zSign (s (nextSite L j)) : ℂ))) = 0 := by
        simp [map_mul, Complex.conj_ofReal, map_div₀, map_ofNat]
      rw [this, Complex.exp_zero]
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero; intro u _
    by_cases h1 : u = s
    · subst h1; simp [h]
    · simp [h1]

lemma circuitUh_unitary (L : ℕ) (h : ℝ) : (circuitUh L h)ᴴ * circuitUh L h = 1 := by
  unfold circuitUh circuitUbh
  simp only [Matrix.conjTranspose_mul]
  calc (tensorPow L (fieldGate h))ᴴ * ((isingDLayer L)ᴴ * (tensorPow L (kickGate (Real.pi / 4)))ᴴ) *
        (tensorPow L (kickGate (Real.pi / 4)) * isingDLayer L * tensorPow L (fieldGate h))
      = (tensorPow L (fieldGate h))ᴴ * (isingDLayer L)ᴴ *
          ((tensorPow L (kickGate (Real.pi / 4)))ᴴ * tensorPow L (kickGate (Real.pi / 4))) *
          isingDLayer L * tensorPow L (fieldGate h) := by simp only [Matrix.mul_assoc]
    _ = (tensorPow L (fieldGate h))ᴴ * ((isingDLayer L)ᴴ * isingDLayer L) *
          tensorPow L (fieldGate h) := by
          rw [tensorPow_unitary (kickGate_unitary _), Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [isingDLayer_unitary, Matrix.mul_one, tensorPow_unitary (fieldGate_unitary _)]


end StrongETHCircuits
