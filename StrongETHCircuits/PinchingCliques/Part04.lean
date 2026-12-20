import ChallengeDefs
import StrongETHCircuits.PinchingCliques.Part03

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits
theorem thm_rays_finite (h : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (φ : Config L → ℂ) (hφ : isJointEigenvec (circuitUh L h) (shiftOp L) φ) :
    ‖expectVal φ (embedOneSite L pauliX ⟨0, by omega⟩)‖ ≤
      (((L - 1) / 2 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    ‖expectVal φ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)‖ ≤
      (((L - 2) / 2 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    ‖expectVal φ (embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩)‖ ≤
      (((L - 2) / 2 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hLpos : 0 < L := by omega
  have hnorm : isNormalized φ := hφ.1
  have h01 : (⟨0, by omega⟩ : Fin L) ≠ ⟨1, by omega⟩ := by intro heq; simp at heq
  have hX_H : (embedOneSite L pauliX ⟨0, by omega⟩).IsHermitian :=
    embedOneSite_hermitian (pauliMat_hermitian 1) _
  have hX_sq : embedOneSite L pauliX ⟨0, by omega⟩ * embedOneSite L pauliX ⟨0, by omega⟩ = 1 := by
    rw [embedOneSite_mul_same, pauliX_sq, embedOneSite_eq_siteLayer, Function.update_eq_self, siteLayer_one]
  have hZZ_eq : embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩ =
      embedOneSite L pauliZ ⟨0, by omega⟩ * embedOneSite L pauliZ ⟨1, by omega⟩ :=
    embedTwoSite_kron_eq_mul _ _ h01
  have hYY_eq : embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩ =
      embedOneSite L pauliY ⟨0, by omega⟩ * embedOneSite L pauliY ⟨1, by omega⟩ :=
    embedTwoSite_kron_eq_mul _ _ h01
  have hZ_H_site : ∀ j : Fin L, (embedOneSite L pauliZ j).IsHermitian := fun j =>
    embedOneSite_hermitian (pauliMat_hermitian 3) j
  have hY_H_site : ∀ j : Fin L, (embedOneSite L pauliY j).IsHermitian := fun j =>
    embedOneSite_hermitian (pauliMat_hermitian 2) j
  have hZZ_H : (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩).IsHermitian := by
    rw [hZZ_eq, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      (hZ_H_site _).eq, (hZ_H_site _).eq, embedOneSite_comm_of_ne _ _ h01.symm]
  have hYY_H : (embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩).IsHermitian := by
    rw [hYY_eq, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      (hY_H_site _).eq, (hY_H_site _).eq, embedOneSite_comm_of_ne _ _ h01.symm]
  have hZZ_sq : embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩ *
      embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
    rw [hZZ_eq]
    calc embedOneSite L pauliZ ⟨0, by omega⟩ * embedOneSite L pauliZ ⟨1, by omega⟩ *
          (embedOneSite L pauliZ ⟨0, by omega⟩ * embedOneSite L pauliZ ⟨1, by omega⟩)
        = (embedOneSite L pauliZ ⟨0, by omega⟩ * embedOneSite L pauliZ ⟨0, by omega⟩) *
          (embedOneSite L pauliZ ⟨1, by omega⟩ * embedOneSite L pauliZ ⟨1, by omega⟩) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (embedOneSite L pauliZ ⟨1, by omega⟩),
              embedOneSite_comm_of_ne _ _ h01.symm, Matrix.mul_assoc]
      _ = 1 := by rw [embedOneSite_mul_same, pauliZ_sq, embedOneSite_mul_same, pauliZ_sq, embedOneSite_eq_siteLayer, Function.update_eq_self, siteLayer_one, one_mul, embedOneSite_eq_siteLayer, Function.update_eq_self, siteLayer_one]
  have hYY_sq : embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩ *
      embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
    rw [hYY_eq]
    calc embedOneSite L pauliY ⟨0, by omega⟩ * embedOneSite L pauliY ⟨1, by omega⟩ *
          (embedOneSite L pauliY ⟨0, by omega⟩ * embedOneSite L pauliY ⟨1, by omega⟩)
        = (embedOneSite L pauliY ⟨0, by omega⟩ * embedOneSite L pauliY ⟨0, by omega⟩) *
          (embedOneSite L pauliY ⟨1, by omega⟩ * embedOneSite L pauliY ⟨1, by omega⟩) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (embedOneSite L pauliY ⟨1, by omega⟩),
              embedOneSite_comm_of_ne _ _ h01.symm, Matrix.mul_assoc]
      _ = 1 := by rw [embedOneSite_mul_same, pauliY_sq, embedOneSite_mul_same, pauliY_sq, embedOneSite_eq_siteLayer, Function.update_eq_self, siteLayer_one, one_mul, embedOneSite_eq_siteLayer, Function.update_eq_self, siteLayer_one]
  have h0eq : (⟨0, by omega⟩ : Fin L) = modSite L hLpos 0 := by
    ext; simp only [modSite]; rfl
  have h1eq : (⟨1, by omega⟩ : Fin L) = modSite L hLpos 1 := by
    ext; simp only [modSite]
    have hmod1 : (1 : ℤ).emod (L : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod1]; rfl
  -- Helper: two-site Pauli embedding equals ringPauliOp
  have hpair_eq : ∀ (a : Fin 4),
      embedOneSite L (pauliMat a) ⟨0, by omega⟩ * embedOneSite L (pauliMat a) ⟨1, by omega⟩ =
      ringPauliOp (Function.update (Function.update (fun _ => 0) ⟨0, by omega⟩ a) ⟨1, by omega⟩ a) := by
    intro a
    rw [embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer, siteLayer_mul, ringPauliOp]
    congr 1; funext j
    by_cases hj1 : j = ⟨1, by omega⟩
    · subst hj1; simp
    · by_cases hj0 : j = ⟨0, by omega⟩
      · subst hj0; simp
      · simp only [Function.update_of_ne hj1, Function.update_of_ne hj0]
        ext r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> simp [pauliMat, pauliI]
  -- Anticommutativity lemmas
  have hanti_X : ∀ (d : ℕ), 1 ≤ d → 2 * d < L → ∀ O : QubitOp L,
      InPauliSpan L (RightEdgeCond L hLpos (-(2 * (d : ℤ))) 0) O →
      embedOneSite L pauliX ⟨0, by omega⟩ * O + O * embedOneSite L pauliX ⟨0, by omega⟩ = 0 := by
    intro d hd h2d O ⟨s, c, hOeq, hs⟩; rw [hOeq]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro p hp
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    have ⟨_, hz, _⟩ := hs p hp
    rw [← h0eq] at hz
    rw [show pauliX = pauliMat 1 from rfl, embedOneSite_pauli_eq_ringPauliOp 1 _]
    have hanti := ringPauliOp_anticomm_of_card_odd
      (Function.update (fun _ : Fin L => (0 : Fin 4)) ⟨0, by omega⟩ 1) p (by
        have hfilt : Finset.univ.filter (fun j : Fin L =>
            Function.update (fun _ : Fin L => (0 : Fin 4)) ⟨0, by omega⟩ 1 j ≠ 0 ∧ p j ≠ 0 ∧
            Function.update (fun _ : Fin L => (0 : Fin 4)) ⟨0, by omega⟩ 1 j ≠ p j) = {⟨0, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hj : j = ⟨0, by omega⟩
          · subst hj; simp [hz]
          · simp [hj]
        rw [hfilt, Finset.card_singleton]; exact odd_one)
    rw [hanti, smul_zero]
  have hanti_ZZ : ∀ (d : ℕ), 1 ≤ d → 2 * d + 2 ≤ L → ∀ O : QubitOp L,
      InPauliSpan L (RightEdgeCond L hLpos (-(2 * (d : ℤ))) 1) O →
      embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩ * O +
      O * embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
    intro d hd h2d O ⟨s, c, hOeq, hs⟩; rw [hOeq]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro p hp
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    have ⟨_, hz1, hin0⟩ := hs p hp
    rw [← h1eq] at hz1; rw [show (1 : ℤ) - 1 = 0 by ring, ← h0eq] at hin0
    rw [hZZ_eq, show pauliZ = pauliMat 3 from rfl, hpair_eq 3]
    have hanti := ringPauliOp_anticomm_of_card_odd
      (Function.update (Function.update (fun _ : Fin L => (0 : Fin 4)) ⟨0, by omega⟩ 3) ⟨1, by omega⟩ 3) p (by
        have hfilt : Finset.univ.filter (fun j : Fin L =>
            Function.update (Function.update (fun _ : Fin L => (0 : Fin 4)) ⟨0, by omega⟩ 3) ⟨1, by omega⟩ 3 j ≠ 0 ∧ p j ≠ 0 ∧
            Function.update (Function.update (fun _ : Fin L => (0 : Fin 4)) ⟨0, by omega⟩ 3) ⟨1, by omega⟩ 3 j ≠ p j) = {⟨0, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hj0 : j = ⟨0, by omega⟩
          · subst hj0; simp only [Function.update_of_ne h01, Function.update_self, iff_true]
            rcases hin0 with hin1 | hin2
            · simp [hin1]
            · simp [hin2]
          · by_cases hj1 : j = ⟨1, by omega⟩
            · subst hj1; simp [hz1, hj0]
            · simp [Function.update_of_ne hj1, hj0]
        rw [hfilt, Finset.card_singleton]; exact odd_one)
    rw [hanti, smul_zero]
  have hanti_YY : ∀ (d : ℕ), 1 ≤ d → 2 * d + 2 ≤ L → ∀ O : QubitOp L,
      InPauliSpan L (RightEdgeCond L hLpos (-(2 * (d : ℤ)) + 1) 0) O →
      embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩ * O +
      O * embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
    intro d hd h2d O ⟨s, c, hOeq, hs⟩; rw [hOeq]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro p hp
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    have ⟨hsupp, hz0, _⟩ := hs p hp
    rw [← h0eq] at hz0
    have hp1_zero : p ⟨1, by omega⟩ = 0 := by
      apply hsupp; intro k hk1 hk2 heq
      rw [h1eq] at heq
      have := modSite_injective_on_range hLpos (by omega : 1 - (-(2 * (d : ℤ)) + 1) < (L : ℤ))
        (by omega) (by omega) (by omega) (by omega) heq; omega
    rw [hYY_eq, show pauliY = pauliMat 2 from rfl, hpair_eq 2]
    have hanti := ringPauliOp_anticomm_of_card_odd
      (Function.update (Function.update (fun _ : Fin L => (0 : Fin 4)) ⟨0, by omega⟩ 2) ⟨1, by omega⟩ 2) p (by
        have hfilt : Finset.univ.filter (fun j : Fin L =>
            Function.update (Function.update (fun _ : Fin L => (0 : Fin 4)) ⟨0, by omega⟩ 2) ⟨1, by omega⟩ 2 j ≠ 0 ∧ p j ≠ 0 ∧
            Function.update (Function.update (fun _ : Fin L => (0 : Fin 4)) ⟨0, by omega⟩ 2) ⟨1, by omega⟩ 2 j ≠ p j) = {⟨0, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hj0 : j = ⟨0, by omega⟩
          · subst hj0; simp [hz0]
          · by_cases hj1 : j = ⟨1, by omega⟩
            · subst hj1; simp [hp1_zero, hj0]
            · simp [Function.update_of_ne hj1, hj0]
        rw [hfilt, Finset.card_singleton]; exact odd_one)
    rw [hanti, smul_zero]
  -- Light-cone propagation for X_0
  have hcone_X : ∀ (d : ℕ), 1 ≤ d → 2 * d < L →
      InPauliSpan L (RightEdgeCond L hLpos (-(2 * (d : ℤ))) 0)
        ((rayOp h)^[d] (embedOneSite L pauliX ⟨0, by omega⟩)) := by
    intro d hd h2d
    have hL3 : 3 ≤ L := by omega
    induction d with
    | zero => omega
    | succ d ih =>
        by_cases hd0 : d = 0
        · subst hd0
          rw [Function.iterate_one, rayOp, tauUh_embedOneSite_X hL3 h, h0eq,
            prevSite_modSite, nextSite_modSite]
          have hspan : InPauliSpan L (RightEdgeCond L hLpos (-1) 1)
              (-(embedOneSite L pauliZ (modSite L hLpos (0 - 1)) *
                ((Real.cos (2 * h) : ℂ) • embedOneSite L pauliX (modSite L hLpos 0) -
                 (Real.sin (2 * h) : ℂ) • embedOneSite L pauliY (modSite L hLpos 0)) *
                embedOneSite L pauliZ (modSite L hLpos (0 + 1)))) := by
            apply InPauliSpan.neg
            have hterm : ∀ (r : Fin 4), r = 1 ∨ r = 2 →
                InPauliSpan L (RightEdgeCond L hLpos (-1) 1)
                  (embedOneSite L pauliZ (modSite L hLpos (-1)) *
                   embedOneSite L (pauliMat r) (modSite L hLpos 0) *
                   embedOneSite L pauliZ (modSite L hLpos 1)) := by
              intro r hr
              have hne_1_0 : modSite L hLpos 1 ≠ modSite L hLpos 0 := fun heq => by
                have := modSite_injective_on_range hLpos (by omega : 1 - (-1) < (L : ℤ))
                  (by omega) (by omega) (by omega) (by omega) heq; omega
              have hne_1_m1 : modSite L hLpos 1 ≠ modSite L hLpos (-1) := fun heq => by
                have := modSite_injective_on_range hLpos (by omega : 1 - (-1) < (L : ℤ))
                  (by omega) (by omega) (by omega) (by omega) heq; omega
              have hne_0_m1 : modSite L hLpos 0 ≠ modSite L hLpos (-1) := fun heq => by
                have := modSite_injective_on_range hLpos (by omega : 1 - (-1) < (L : ℤ))
                  (by omega) (by omega) (by omega) (by omega) heq; omega
              have h1 : InPauliSpan L (fun q => (∀ j, (∀ k : ℤ, -1 ≤ k → k ≤ 1 → j ≠ modSite L hLpos k) → q j = 0) ∧ q (modSite L hLpos 1) = 0 ∧ q (modSite L hLpos 0) = 0)
                  (embedOneSite L (pauliMat 3) (modSite L hLpos (-1))) := by
                rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
                exact ⟨fun j hj => by simp [Function.update_of_ne (hj (-1) (by omega) (by omega))],
                  by simp [Function.update_of_ne hne_1_m1], by simp [Function.update_of_ne hne_0_m1]⟩
              have h2 : InPauliSpan L (fun q => (∀ j, (∀ k : ℤ, -1 ≤ k → k ≤ 1 → j ≠ modSite L hLpos k) → q j = 0) ∧ q (modSite L hLpos 1) = 0 ∧ (q (modSite L hLpos 0) = 1 ∨ q (modSite L hLpos 0) = 2))
                  (embedOneSite L (pauliMat r) (modSite L hLpos 0)) := by
                rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
                exact ⟨fun j hj => by simp [Function.update_of_ne (hj 0 (by omega) (by omega))],
                  by simp [Function.update_of_ne hne_1_0], by simpa using hr⟩
              have h3 : InPauliSpan L (fun q => (∀ j, (∀ k : ℤ, -1 ≤ k → k ≤ 1 → j ≠ modSite L hLpos k) → q j = 0) ∧ q (modSite L hLpos 1) = 3 ∧ q (modSite L hLpos 0) = 0)
                  (embedOneSite L (pauliMat 3) (modSite L hLpos 1)) := by
                rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
                exact ⟨fun j hj => by simp [Function.update_of_ne (hj 1 (by omega) (by omega))],
                  by simp, by simp [Function.update_of_ne hne_1_0.symm]⟩
              have h12 : InPauliSpan L (fun q => (∀ j, (∀ k : ℤ, -1 ≤ k → k ≤ 1 → j ≠ modSite L hLpos k) → q j = 0) ∧ q (modSite L hLpos 1) = 0 ∧ (q (modSite L hLpos 0) = 1 ∨ q (modSite L hLpos 0) = 2))
                  (embedOneSite L (pauliMat 3) (modSite L hLpos (-1)) * embedOneSite L (pauliMat r) (modSite L hLpos 0)) :=
                h1.mul h2 (fun q₁ q₂ h1 h2 =>
                  ⟨fun j hj => by dsimp only; rw [h1.1 j hj, h2.1 j hj]; rfl,
                   by dsimp only; rw [h1.2.1, h2.2.1]; rfl,
                   by dsimp only; rw [h1.2.2]; exact h2.2.2⟩)
              exact h12.mul h3 (fun q₁ q₂ h1 h2 =>
                ⟨fun j hj => by dsimp only; rw [h1.1 j hj, h2.1 j hj]; rfl,
                 by dsimp only; rw [h1.2.1, h2.2.1]; rfl,
                 by dsimp only; rw [show (1 : ℤ) - 1 = 0 by ring]; rcases h1.2.2 with h1' | h1' <;> rw [h1', h2.2.2] <;> simp [pauliMulIdx]⟩)
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring]
            exact ((hterm 1 (Or.inl rfl)).smul _).sub ((hterm 2 (Or.inr rfl)).smul _)
          have hsh := hspan.shift
          simp only [show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring] at hsh ⊢
          exact hsh
        · rw [Function.iterate_succ_apply']
          have hstep := (ih (by omega) (by omega)).tauUh_step hL3 h (by omega) (by omega)
          have hsh := hstep.shift
          rw [rayOp]
          simpa [show -(2 * (d : ℤ)) - 1 - 1 = -(2 * ((d + 1 : ℕ) : ℤ)) by push_cast; ring] using hsh
  -- Light-cone propagation for Z_0 Z_1
  have hcone_ZZ : ∀ (d : ℕ), 1 ≤ d → 2 * d + 2 ≤ L →
      InPauliSpan L (RightEdgeCond L hLpos (-(2 * (d : ℤ))) 1)
        ((rayOp h)^[d] (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)) := by
    intro d hd h2d
    have hL3 : 3 ≤ L := by omega
    induction d with
    | zero => omega
    | succ d ih =>
        by_cases hd0 : d = 0
        · subst hd0
          rw [Function.iterate_one, rayOp, hZZ_eq, tauUh_mul,
            tauUh_embedOneSite_Z hL3 h, tauUh_embedOneSite_Z hL3 h,
            h0eq, h1eq, prevSite_modSite, nextSite_modSite, prevSite_modSite, nextSite_modSite]
          simp only [show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring,
            show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring,
            Matrix.neg_mul, Matrix.mul_neg, neg_neg]
          have hspan : InPauliSpan L (RightEdgeCond L hLpos (-1) 2)
              ((embedOneSite L pauliZ (modSite L hLpos (-1)) *
                ((Real.sin (2 * h) : ℂ) • embedOneSite L pauliX (modSite L hLpos 0) +
                 (Real.cos (2 * h) : ℂ) • embedOneSite L pauliY (modSite L hLpos 0)) *
                embedOneSite L pauliZ (modSite L hLpos 1)) *
               (embedOneSite L pauliZ (modSite L hLpos 0) *
                ((Real.sin (2 * h) : ℂ) • embedOneSite L pauliX (modSite L hLpos 1) +
                 (Real.cos (2 * h) : ℂ) • embedOneSite L pauliY (modSite L hLpos 1)) *
                embedOneSite L pauliZ (modSite L hLpos 2))) := by
            have hne : ∀ x y : ℤ, -1 ≤ x → x ≤ 2 → -1 ≤ y → y ≤ 2 → x ≠ y →
                modSite L hLpos x ≠ modSite L hLpos y := fun x y hx1 hx2 hy1 hy2 hxy heq =>
              hxy (modSite_injective_on_range hLpos (by omega : 2 - (-1) < (L : ℤ)) hx1 hx2 hy1 hy2 heq)
            have hfac : ∀ (t : ℤ), t = 0 ∨ t = 1 →
                InPauliSpan L (fun q => (∀ j, (∀ k : ℤ, t - 1 ≤ k → k ≤ t + 1 → j ≠ modSite L hLpos k) → q j = 0) ∧
                  q (modSite L hLpos (t + 1)) = 3 ∧ (q (modSite L hLpos t) = 1 ∨ q (modSite L hLpos t) = 2))
                  (embedOneSite L pauliZ (modSite L hLpos (t - 1)) *
                   ((Real.sin (2 * h) : ℂ) • embedOneSite L pauliX (modSite L hLpos t) +
                    (Real.cos (2 * h) : ℂ) • embedOneSite L pauliY (modSite L hLpos t)) *
                   embedOneSite L pauliZ (modSite L hLpos (t + 1))) := by
              intro t ht
              have hterm : ∀ r : Fin 4, r = 1 ∨ r = 2 →
                  InPauliSpan L (fun q => (∀ j, (∀ k : ℤ, t - 1 ≤ k → k ≤ t + 1 → j ≠ modSite L hLpos k) → q j = 0) ∧
                    q (modSite L hLpos (t + 1)) = 3 ∧ (q (modSite L hLpos t) = 1 ∨ q (modSite L hLpos t) = 2))
                    (embedOneSite L pauliZ (modSite L hLpos (t - 1)) *
                     embedOneSite L (pauliMat r) (modSite L hLpos t) *
                     embedOneSite L pauliZ (modSite L hLpos (t + 1))) := by
                intro r hr
                have ht1 : modSite L hLpos (t + 1) ≠ modSite L hLpos t := hne (t + 1) t (by omega) (by omega) (by omega) (by omega) (by omega)
                have ht2 : modSite L hLpos (t + 1) ≠ modSite L hLpos (t - 1) := hne (t + 1) (t - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
                have ht3 : modSite L hLpos t ≠ modSite L hLpos (t - 1) := hne t (t - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
                have h1 : InPauliSpan L (fun q => (∀ j, (∀ k : ℤ, t - 1 ≤ k → k ≤ t + 1 → j ≠ modSite L hLpos k) → q j = 0) ∧ q (modSite L hLpos (t + 1)) = 0 ∧ q (modSite L hLpos t) = 0)
                    (embedOneSite L (pauliMat 3) (modSite L hLpos (t - 1))) := by
                  rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
                  exact ⟨fun j hj => by simp [Function.update_of_ne (hj (t - 1) (by omega) (by omega))],
                    by simp [Function.update_of_ne ht2], by simp [Function.update_of_ne ht3]⟩
                have h2 : InPauliSpan L (fun q => (∀ j, (∀ k : ℤ, t - 1 ≤ k → k ≤ t + 1 → j ≠ modSite L hLpos k) → q j = 0) ∧ q (modSite L hLpos (t + 1)) = 0 ∧ (q (modSite L hLpos t) = 1 ∨ q (modSite L hLpos t) = 2))
                    (embedOneSite L (pauliMat r) (modSite L hLpos t)) := by
                  rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
                  exact ⟨fun j hj => by simp [Function.update_of_ne (hj t (by omega) (by omega))],
                    by simp [Function.update_of_ne ht1], by simpa using hr⟩
                have h3 : InPauliSpan L (fun q => (∀ j, (∀ k : ℤ, t - 1 ≤ k → k ≤ t + 1 → j ≠ modSite L hLpos k) → q j = 0) ∧ q (modSite L hLpos (t + 1)) = 3 ∧ q (modSite L hLpos t) = 0)
                    (embedOneSite L (pauliMat 3) (modSite L hLpos (t + 1))) := by
                  rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
                  exact ⟨fun j hj => by simp [Function.update_of_ne (hj (t + 1) (by omega) (by omega))],
                    by simp, by simp [Function.update_of_ne ht1.symm]⟩
                have h12 : InPauliSpan L (fun q => (∀ j, (∀ k : ℤ, t - 1 ≤ k → k ≤ t + 1 → j ≠ modSite L hLpos k) → q j = 0) ∧ q (modSite L hLpos (t + 1)) = 0 ∧ (q (modSite L hLpos t) = 1 ∨ q (modSite L hLpos t) = 2))
                    (embedOneSite L (pauliMat 3) (modSite L hLpos (t - 1)) * embedOneSite L (pauliMat r) (modSite L hLpos t)) :=
                  h1.mul h2 (fun q₁ q₂ h1 h2 =>
                    ⟨fun j hj => by dsimp only; rw [h1.1 j hj, h2.1 j hj]; rfl,
                     by dsimp only; rw [h1.2.1, h2.2.1]; rfl,
                     by dsimp only; rw [h1.2.2]; exact h2.2.2⟩)
                exact h12.mul h3 (fun q₁ q₂ h1 h2 =>
                  ⟨fun j hj => by dsimp only; rw [h1.1 j hj, h2.1 j hj]; rfl,
                   by dsimp only; rw [h1.2.1, h2.2.1]; rfl,
                   by dsimp only; rcases h1.2.2 with h1' | h1' <;> rw [h1', h2.2.2] <;> simp [pauliMulIdx]⟩)
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
              exact ((hterm 1 (Or.inl rfl)).smul _).add ((hterm 2 (Or.inr rfl)).smul _)
            exact (hfac 0 (Or.inl rfl)).mul (hfac 1 (Or.inr rfl)) (fun q₁ q₂ h1 h2 =>
              ⟨fun j hj => by
                dsimp only
                have h10 : q₁ j = 0 := h1.1 j (fun k hk1 hk2 => hj k (by omega) (by omega))
                have h20 : q₂ j = 0 := h2.1 j (fun k hk1 hk2 => hj k (by omega) (by omega))
                rw [h10, h20]; rfl,
               by
                dsimp only
                have hq1_2 : q₁ (modSite L hLpos 2) = 0 := h1.1 _ (fun k hk1 hk2 heq => by
                  have := modSite_injective_on_range hLpos (by omega : 2 - (-1) < (L : ℤ))
                    (by omega) (by omega) (by omega) (by omega) heq; omega)
                have hq2_2 : q₂ (modSite L hLpos 2) = 3 := h2.2.1
                rw [hq1_2, hq2_2]; rfl,
               by
                dsimp only
                have hq1_1 : q₁ (modSite L hLpos 1) = 3 := h1.2.1
                rw [show (2 : ℤ) - 1 = 1 by ring]
                rcases h2.2.2 with h21 | h22
                · rw [hq1_1, h21]; simp [pauliMulIdx]
                · rw [hq1_1, h22]; simp [pauliMulIdx]⟩)
          simpa [show (-(1 : ℤ)) - 1 = -(2 * ((0 + 1 : ℕ) : ℤ)) by norm_num] using hspan.shift
        · rw [Function.iterate_succ_apply']
          have hstep := (ih (by omega) (by omega)).tauUh_step hL3 h (by omega) (by omega)
          have hsh := hstep.shift
          rw [rayOp]
          simpa [show -(2 * (d : ℤ)) - 1 - 1 = -(2 * ((d + 1 : ℕ) : ℤ)) by push_cast; ring] using hsh
  refine ⟨?_, ?_, ?_⟩
  · -- X_0 bound
    set m : ℕ := (L - 1) / 2 + 1
    let Q : Fin m → QubitOp L := fun k => (rayOp h)^[k.val] (embedOneSite L pauliX ⟨0, by omega⟩)
    apply lem_clique_finite (by omega : 0 < m) Q
      (fun k => rayOp_iter_hermitian h hX_H k.val)
      (fun k => rayOp_iter_sq h hX_sq k.val)
      (fun i j hij => by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have heq : j.val = i.val + (j.val - i.val) := by omega
          simp only [Q]; rw [heq, Function.iterate_add_apply]
          exact rayOp_iter_anticomm h (hanti_X (j.val - i.val) (by omega) (by omega) _
            (hcone_X (j.val - i.val) (by omega) (by omega))) i.val
        · have heq : i.val = j.val + (i.val - j.val) := by omega
          simp only [Q]; rw [heq, Function.iterate_add_apply, add_comm]
          exact rayOp_iter_anticomm h (hanti_X (i.val - j.val) (by omega) (by omega) _
            (hcone_X (i.val - j.val) (by omega) (by omega))) j.val)
      hnorm (fun k => expectVal_rayOp_iter h hφ _ k.val)
  · -- Z_0 Z_1 bound
    set m : ℕ := (L - 2) / 2 + 1
    let Q : Fin m → QubitOp L := fun k =>
      (rayOp h)^[k.val] (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)
    apply lem_clique_finite (by omega : 0 < m) Q
      (fun k => rayOp_iter_hermitian h hZZ_H k.val)
      (fun k => rayOp_iter_sq h hZZ_sq k.val)
      (fun i j hij => by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have heq : j.val = i.val + (j.val - i.val) := by omega
          simp only [Q]; rw [heq, Function.iterate_add_apply]
          exact rayOp_iter_anticomm h (hanti_ZZ (j.val - i.val) (by omega) (by omega) _
            (hcone_ZZ (j.val - i.val) (by omega) (by omega))) i.val
        · have heq : i.val = j.val + (i.val - j.val) := by omega
          simp only [Q]; rw [heq, Function.iterate_add_apply, add_comm]
          exact rayOp_iter_anticomm h (hanti_ZZ (i.val - j.val) (by omega) (by omega) _
            (hcone_ZZ (i.val - j.val) (by omega) (by omega))) j.val)
      hnorm (fun k => expectVal_rayOp_iter h hφ _ k.val)
  · -- Y_0 Y_1 bound
    set m : ℕ := (L - 2) / 2 + 1
    let Q : Fin m → QubitOp L := fun k =>
      (rayOp h)^[k.val] (embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩)
    have hR_YY : rayOp h (embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩) =
        (shiftOp L)ᴴ * embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩ * shiftOp L := by
      rw [rayOp, hYY_eq, tauUh_mul, tauUh_embedOneSite_Y, tauUh_embedOneSite_Y,
        hZZ_eq]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hanti_YY_pair : ∀ (d : ℕ), 1 ≤ d → 2 * d + 2 ≤ L →
        embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩ *
          (rayOp h)^[d] (embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩) +
        (rayOp h)^[d] (embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩) *
          embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
      intro d hd h2d
      by_cases hd1 : d = 1
      · subst hd1
        rw [Function.iterate_one, hR_YY, hZZ_eq, hYY_eq, show pauliZ = pauliMat 3 from rfl,
          hpair_eq 3, shiftOp_conj_ringPauliOp, show pauliY = pauliMat 2 from rfl, hpair_eq 2]
        have hne_01 : (⟨0, by omega⟩ : Fin L) ≠ ⟨1, by omega⟩ := h01
        have hne_n1_1 : nextSite L ⟨1, by omega⟩ ≠ ⟨1, by omega⟩ := nextSite_ne_self (by omega) _
        have hne_n1_0 : nextSite L ⟨1, by omega⟩ ≠ ⟨0, by omega⟩ := by
          intro heq; have hv := congrArg Fin.val heq; simp only [nextSite] at hv
          rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < L)] at hv; omega
        let pY : RingPauli L := Function.update (Function.update (fun _ => 0) ⟨0, by omega⟩ 2) ⟨1, by omega⟩ 2
        let pZ : RingPauli L := fun j => Function.update (Function.update (fun _ : Fin L => (0 : Fin 4)) ⟨0, by omega⟩ 3) ⟨1, by omega⟩ 3 (nextSite L j)
        have hanti := ringPauliOp_anticomm_of_card_odd pY pZ (by
          have hfilt : Finset.univ.filter (fun j : Fin L =>
              pY j ≠ 0 ∧ pZ j ≠ 0 ∧ pY j ≠ pZ j) = {⟨0, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hj0 : j = ⟨0, by omega⟩
            · subst hj0
              have hn0 : nextSite L ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
                ext; simp only [nextSite]; rw [Nat.mod_eq_of_lt (by omega)]
              simp [pY, pZ, hn0]
            · by_cases hj1 : j = ⟨1, by omega⟩
              · subst hj1; simp [pY, pZ, Function.update_of_ne hne_n1_1, Function.update_of_ne hne_n1_0, hj0]
              · simp [pY, pZ, Function.update_of_ne hj1, hj0]
          rw [hfilt, Finset.card_singleton]; exact odd_one)
        exact hanti
      · have heq : d = (d - 1) + 1 := by omega
        rw [heq, Function.iterate_add_apply, Function.iterate_one, hR_YY, rayOp_iter_comm_shift]
        have hsh := (hcone_ZZ (d - 1) (by omega) (by omega)).shift
        have hsh' : InPauliSpan L (RightEdgeCond L hLpos (-(2 * (d : ℤ)) + 1) 0)
            ((shiftOp L)ᴴ * (rayOp h)^[d - 1]
              (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩) * shiftOp L) := by
          have : -(2 * ((d - 1 : ℕ) : ℤ)) - 1 = -(2 * (d : ℤ)) + 1 := by omega
          simpa [this] using hsh
        exact hanti_YY d hd h2d _ hsh'
    apply lem_clique_finite (by omega : 0 < m) Q
      (fun k => rayOp_iter_hermitian h hYY_H k.val)
      (fun k => rayOp_iter_sq h hYY_sq k.val)
      (fun i j hij => by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have heq : j.val = i.val + (j.val - i.val) := by omega
          simp only [Q]; rw [heq, Function.iterate_add_apply]
          exact rayOp_iter_anticomm h (hanti_YY_pair (j.val - i.val) (by omega) (by omega)) i.val
        · have heq : i.val = j.val + (i.val - j.val) := by omega
          simp only [Q]; rw [heq, Function.iterate_add_apply, add_comm]
          exact rayOp_iter_anticomm h (hanti_YY_pair (i.val - j.val) (by omega) (by omega)) j.val)
      hnorm (fun k => expectVal_rayOp_iter h hφ _ k.val)

end StrongETHCircuits
