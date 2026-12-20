import ChallengeDefs
import StrongETHCircuits.NoLocalConservation

open scoped BigOperators Matrix

namespace StrongETHCircuits.NoLocalCons

/-! ## 12. Finite-Ring Embedding and Final Theorem `main1_part3_no_local_conservation` -/

namespace FiniteRingEmbed

def embedSite (L : ℕ) (hL : 0 < L) (j : ℤ) : Fin L :=
  ⟨(j.emod (L : ℤ)).toNat, by
    have h1 : 0 ≤ j.emod (L : ℤ) := Int.emod_nonneg j (by omega)
    have h2 : j.emod (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos j (by omega)
    omega⟩

lemma embedSite_eq_iff (L : ℕ) (hL : 0 < L) (j k : ℤ) :
    embedSite L hL j = embedSite L hL k ↔ j.emod (L : ℤ) = k.emod (L : ℤ) := by
  simp only [embedSite, Fin.mk.injEq]
  have hj : 0 ≤ j.emod (L : ℤ) := Int.emod_nonneg j (by omega)
  have hk : 0 ≤ k.emod (L : ℤ) := Int.emod_nonneg k (by omega)
  constructor <;> intro h <;> omega

lemma nextSite_embedSite (L : ℕ) (hL : 0 < L) (j : ℤ) :
    nextSite L (embedSite L hL j) = embedSite L hL (j + 1) := by
  ext
  simp only [nextSite, embedSite]
  have h1 : 0 ≤ j.emod (L : ℤ) := Int.emod_nonneg j (by omega)
  have h2 : j.emod (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos j (by omega)
  have h3 : 0 ≤ (j + 1).emod (L : ℤ) := Int.emod_nonneg (j + 1) (by omega)
  have h4 : (j + 1).emod (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos (j + 1) (by omega)
  have heq : (j + 1).emod (L : ℤ) = (j.emod (L : ℤ) + 1).emod (L : ℤ) := by
    change (j + 1) % (L : ℤ) = (j % (L : ℤ) + 1) % (L : ℤ)
    rw [Int.add_emod j 1 (L : ℤ)]
    conv_rhs => rw [Int.add_emod (j % (L : ℤ)) 1 (L : ℤ), Int.emod_emod]
  have hcast : (((j.emod (L : ℤ)).toNat + 1) % L : ℤ) = (j.emod (L : ℤ) + 1).emod (L : ℤ) := by
    have : (((j.emod (L : ℤ)).toNat + 1) % L : ℕ) = ((j.emod (L : ℤ)).toNat + 1 : ℤ) % (L : ℤ) := by
      exact_mod_cast rfl
    rw [Int.toNat_of_nonneg h1] at this
    exact this
  have htoNat : (((j.emod (L : ℤ)).toNat + 1) % L) = ((j.emod (L : ℤ) + 1).emod (L : ℤ)).toNat := by
    have := congrArg Int.toNat hcast
    exact_mod_cast this
  rw [htoNat, ← heq]

def prevSite (L : ℕ) (j : Fin L) : Fin L :=
  ⟨(j.val + L - 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0)⟩

lemma prevSite_nextSite (L : ℕ) (j : Fin L) : prevSite L (nextSite L j) = j := by
  ext; simp only [prevSite, nextSite]
  have hL : 0 < L := Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0
  by_cases hj : j.val + 1 = L
  · rw [hj, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have hlt : j.val + 1 < L := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : j.val + 1 + L - 1 = j.val + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

lemma nextSite_prevSite (L : ℕ) (j : Fin L) : nextSite L (prevSite L j) = j := by
  ext; simp only [prevSite, nextSite]
  have hL : 0 < L := Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0
  by_cases hj : j.val = 0
  · rw [hj, zero_add]
    have hlt : L - 1 < L := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : L - 1 + 1 = L := by omega
    rw [hsub, Nat.mod_self]
  · have hlt : j.val - 1 < L := by omega
    have : j.val + L - 1 = (j.val - 1) + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have : j.val - 1 + 1 = j.val := by omega
    rw [this, Nat.mod_eq_of_lt j.isLt]

lemma prevSite_embedSite (L : ℕ) (hL : 0 < L) (j : ℤ) :
    prevSite L (embedSite L hL j) = embedSite L hL (j - 1) := by
  have := nextSite_embedSite L hL (j - 1)
  simp only [sub_add_cancel] at this
  rw [← this, prevSite_nextSite]

lemma embedSite_inj_on_interval (L : ℕ) (hL : 0 < L) {a b j k : ℤ}
    (haj : a ≤ j) (hjb : j ≤ b) (hak : a ≤ k) (hkb : k ≤ b) (hlen : b - a < (L : ℤ))
    (heq : embedSite L hL j = embedSite L hL k) : j = k := by
  rw [embedSite_eq_iff] at heq
  have hdvd : (L : ℤ) ∣ (j - k) := Int.dvd_of_emod_eq_zero (by
    rw [Int.sub_emod]
    change (j.emod (L : ℤ) - k.emod (L : ℤ)).emod (L : ℤ) = 0
    rw [heq, sub_self]; exact Int.zero_emod _)
  obtain ⟨m, hm⟩ := hdvd
  have hlo : -(L : ℤ) < (L : ℤ) * m := by omega
  have hhi : (L : ℤ) * m < (L : ℤ) := by omega
  have hm0 : m = 0 := by nlinarith
  rw [hm0, mul_zero] at hm
  omega

lemma pauliMat_zero : pauliMat 0 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliMat, pauliI]

lemma pauliMat_conjTranspose (a : Fin 4) : (pauliMat a)ᴴ = pauliMat a := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliI, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

lemma pauliMat_mul (a b : Fin 4) :
    pauliMat a * pauliMat b = pauliMulPhase a b • pauliMat (pauliMulIdx a b) := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliI, pauliX, pauliY, pauliZ, pauliMulPhase, pauliMulIdx,
          Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliMat_trace (a : Fin 4) :
    Matrix.trace (pauliMat a) = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [pauliMat, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]
  norm_num

lemma pauliMat_ne_zero_iff (a : Fin 4) (s t : Fin 2) :
    pauliMat a s t ≠ 0 → (if isInPlane a then t ≠ s else t = s) := by
  fin_cases a <;> fin_cases s <;> fin_cases t <;>
    simp [pauliMat, pauliI, pauliX, pauliY, pauliZ, isInPlane]

/-! ### `siteLayer` algebra -/

lemma siteLayer_one (L : ℕ) : siteLayer L (fun _ => 1) = 1 := by
  ext s t
  simp only [siteLayer, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst; simp
  · rw [ite_eq_right hst]
    have hex : ∃ j : Fin L, s j ≠ t j := by
      by_contra hall; push Not at hall; exact hst (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma siteLayer_mul (L : ℕ) (f g : Fin L → Matrix (Fin 2) (Fin 2) ℂ) :
    siteLayer L f * siteLayer L g = siteLayer L (fun j => f j * g j) := by
  ext s t
  simp only [Matrix.mul_apply, siteLayer]
  have h := (Fintype.prod_sum (fun (j : Fin L) (a : Fin 2) => f j (s j) a * g j a (t j))).symm
  simp only [Finset.prod_mul_distrib] at h
  exact h

lemma siteLayer_conjTranspose (L : ℕ) (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ) :
    (siteLayer L f)ᴴ = siteLayer L (fun j => (f j)ᴴ) := by
  ext s t
  simp only [Matrix.conjTranspose_apply, siteLayer, Complex.star_def, map_prod]

lemma siteLayer_trace (L : ℕ) (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (siteLayer L f) = ∏ j : Fin L, Matrix.trace (f j) := by
  simp only [Matrix.trace, Matrix.diag_apply, siteLayer]
  exact (Fintype.prod_sum (fun (j : Fin L) (a : Fin 2) => f j a a)).symm

lemma tensorPow_eq_siteLayer (L : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPow L V = siteLayer L (fun _ => V) := rfl

lemma embedOneSite_eq_siteLayer (L : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin L) :
    embedOneSite L A k = siteLayer L (fun j => if j = k then A else 1) := by
  ext s t
  simp only [embedOneSite, siteLayer]
  by_cases h : ∀ j : Fin L, j ≠ k → s j = t j
  · rw [ite_eq_left h]
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk, Matrix.one_apply, h j hjk]
    · intro habs; exact absurd (Finset.mem_univ k) habs
  · rw [ite_eq_right h]; push Not at h
    obtain ⟨j, hjk, hst⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjk, hst])

lemma siteLayer_smul_at (L : ℕ) (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin L) (c : ℂ) :
    siteLayer L (Function.update f k (c • f k)) = c • siteLayer L f := by
  ext s t
  simp only [siteLayer, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun j => f j (s j) (t j)) (Finset.mem_univ k)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  simp [Function.update_of_ne hjk]

lemma siteLayer_add_at (L : ℕ) (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin L)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteLayer L (Function.update f k (A + B)) =
      siteLayer L (Function.update f k A) + siteLayer L (Function.update f k B) := by
  ext s t
  simp only [siteLayer, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun j => Function.update f k A j (s j) (t j)) (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun j => Function.update f k B j (s j) (t j)) (Finset.mem_univ k)]
  have heqA : ∏ j ∈ Finset.univ.erase k, Function.update f k A j (s j) (t j) =
      ∏ j ∈ Finset.univ.erase k, f j (s j) (t j) :=
    Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have heqB : ∏ j ∈ Finset.univ.erase k, Function.update f k B j (s j) (t j) =
      ∏ j ∈ Finset.univ.erase k, f j (s j) (t j) :=
    Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have heqAB : ∏ j ∈ Finset.univ.erase k, Function.update f k (A + B) j (s j) (t j) =
      ∏ j ∈ Finset.univ.erase k, f j (s j) (t j) :=
    Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [heqA, heqB, heqAB]
  simp only [Function.update_self, Matrix.add_apply, add_mul]

/-! ### `shiftOp` conjugation -/

lemma shiftOp_conj_siteLayer (L : ℕ) (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ) :
    shiftOp L * siteLayer L f * (shiftOp L)ᴴ = siteLayer L (fun j => f (prevSite L j)) := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftOp, siteLayer]
  rw [Finset.sum_eq_single (fun j => t (nextSite L j))]
  · rw [Finset.sum_eq_single (fun j => s (nextSite L j))]
    · simp only [implies_true, ↓reduceIte, one_mul, mul_one, star_one]
      let e : Fin L ≃ Fin L :=
        Equiv.mk (nextSite L) (prevSite L) (prevSite_nextSite L) (nextSite_prevSite L)
      refine Fintype.prod_equiv e (fun j => f j (s (nextSite L j)) (t (nextSite L j)))
        (fun j => f (prevSite L j) (s j) (t j)) ?_
      intro j; simp [e, prevSite_nextSite]
    · intro u _ hu
      have : ¬ ∀ j : Fin L, u j = s (nextSite L j) := fun h => hu (funext h)
      simp [this]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro v _ hv
    have : ¬ ∀ j : Fin L, v j = t (nextSite L j) := fun h => hv (funext h)
    simp [this]
  · intro habs; exact absurd (Finset.mem_univ _) habs

lemma shiftOp_pow_conj_siteLayer (L n : ℕ) (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ) :
    (shiftOp L) ^ n * siteLayer L f * ((shiftOp L) ^ n)ᴴ =
      siteLayer L (fun j => f ((prevSite L)^[n] j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.conjTranspose_mul]
    calc (shiftOp L * (shiftOp L) ^ n) * siteLayer L f * (((shiftOp L) ^ n)ᴴ * (shiftOp L)ᴴ)
        = shiftOp L * ((shiftOp L) ^ n * siteLayer L f * ((shiftOp L) ^ n)ᴴ) * (shiftOp L)ᴴ := by
            simp only [mul_assoc]
      _ = shiftOp L * siteLayer L (fun j => f ((prevSite L)^[n] j)) * (shiftOp L)ᴴ := by rw [ih]
      _ = siteLayer L (fun j => f ((prevSite L)^[n] (prevSite L j))) := shiftOp_conj_siteLayer L _
      _ = siteLayer L (fun j => f ((prevSite L)^[n + 1] j)) := by
            simp only [Function.iterate_succ_apply]

lemma shiftOp_conj_isingDLayer (L : ℕ) :
    shiftOp L * isingDLayer L * (shiftOp L)ᴴ = isingDLayer L := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftOp, isingDLayer]
  rw [Finset.sum_eq_single (fun j => t (nextSite L j))]
  · rw [Finset.sum_eq_single (fun j => s (nextSite L j))]
    · simp only [implies_true, ↓reduceIte, one_mul, mul_one, star_one]
      by_cases hst : s = t
      · subst hst; simp only [ite_true]
        let e : Fin L ≃ Fin L :=
          Equiv.mk (nextSite L) (prevSite L) (prevSite_nextSite L) (nextSite_prevSite L)
        refine Fintype.prod_equiv e
          (fun j => Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s (nextSite L j)) * zSign (s (nextSite L (nextSite L j))))))
          (fun j => Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j))))) ?_
        intro j; simp [e]
      · have hne : (fun j => s (nextSite L j)) ≠ (fun j => t (nextSite L j)) := fun h =>
          hst (funext fun j => by
            have := congrFun h (prevSite L j)
            simpa [nextSite_prevSite] using this)
        simp [hst, hne]
    · intro u _ hu; simp [show ¬ ∀ j, u j = s (nextSite L j) from fun h => hu (funext h)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro v _ hv; simp [show ¬ ∀ j, v j = t (nextSite L j) from fun h => hv (funext h)]
  · intro habs; exact absurd (Finset.mem_univ _) habs

lemma shiftOp_unitary (L : ℕ) : shiftOp L * (shiftOp L)ᴴ = 1 ∧ (shiftOp L)ᴴ * shiftOp L = 1 := by
  constructor
  · have := shiftOp_conj_siteLayer L (fun _ => 1)
    rwa [siteLayer_one, mul_one] at this
  · ext s t
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftOp, Matrix.one_apply]
    rw [Finset.sum_eq_single (fun j => s (prevSite L j))]
    · by_cases hst : s = t
      · subst hst; simp [prevSite_nextSite]
      · rw [ite_eq_right hst]
        have h1 : ∀ j : Fin L, s j = s (prevSite L (nextSite L j)) := fun j => by
          rw [prevSite_nextSite]
        have h2 : ¬ ∀ j : Fin L, t j = s (prevSite L (nextSite L j)) := fun h =>
          hst (funext fun j => by rw [h j, prevSite_nextSite])
        rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · intro u _ hu
      have : ¬ ∀ j : Fin L, s j = u (nextSite L j) := fun h =>
        hu (funext fun j => by have := h (prevSite L j); rw [nextSite_prevSite] at this; exact this.symm)
      simp only [this, ite_false, star_zero, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ _) habs

lemma shiftOp_comm_circuitUbh (L : ℕ) (b h : ℝ) :
    shiftOp L * circuitUbh L b h = circuitUbh L b h * shiftOp L := by
  have hS := (shiftOp_unitary L).2
  have hcomm_of_conj : ∀ A : QubitOp L, shiftOp L * A * (shiftOp L)ᴴ = A → shiftOp L * A = A * shiftOp L := by
    intro A hA
    calc shiftOp L * A = shiftOp L * A * 1 := (mul_one _).symm
      _ = shiftOp L * A * ((shiftOp L)ᴴ * shiftOp L) := by rw [hS]
      _ = (shiftOp L * A * (shiftOp L)ᴴ) * shiftOp L := by simp only [mul_assoc]
      _ = A * shiftOp L := by rw [hA]
  have hK : shiftOp L * tensorPow L (kickGate b) = tensorPow L (kickGate b) * shiftOp L :=
    hcomm_of_conj _ (by simpa [tensorPow_eq_siteLayer] using shiftOp_conj_siteLayer L (fun _ => kickGate b))
  have hF : shiftOp L * tensorPow L (fieldGate h) = tensorPow L (fieldGate h) * shiftOp L :=
    hcomm_of_conj _ (by simpa [tensorPow_eq_siteLayer] using shiftOp_conj_siteLayer L (fun _ => fieldGate h))
  have hD : shiftOp L * isingDLayer L = isingDLayer L * shiftOp L :=
    hcomm_of_conj _ (shiftOp_conj_isingDLayer L)
  simp only [circuitUbh]
  calc shiftOp L * (tensorPow L (kickGate b) * isingDLayer L * tensorPow L (fieldGate h))
      = (shiftOp L * tensorPow L (kickGate b)) * isingDLayer L * tensorPow L (fieldGate h) := by simp only [mul_assoc]
    _ = tensorPow L (kickGate b) * (shiftOp L * isingDLayer L) * tensorPow L (fieldGate h) := by rw [hK]; simp only [mul_assoc]
    _ = tensorPow L (kickGate b) * isingDLayer L * (shiftOp L * tensorPow L (fieldGate h)) := by rw [hD]; simp only [mul_assoc]
    _ = tensorPow L (kickGate b) * isingDLayer L * tensorPow L (fieldGate h) * shiftOp L := by rw [hF]; simp only [mul_assoc]

lemma shiftOp_pow_comm_circuitUbh (L n : ℕ) (b h : ℝ) :
    (shiftOp L) ^ n * circuitUbh L b h = circuitUbh L b h * (shiftOp L) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, shiftOp_comm_circuitUbh, ← mul_assoc, ih, mul_assoc]

/-! ### `embedPauliRing` representation as `siteLayer` -/

noncomputable def ringPauli (L : ℕ) (hL : 0 < L) (p : PauliStringInf) (j : Fin L) : Fin 4 :=
  if h : ∃ k ∈ p.support, embedSite L hL k = j then p (Classical.choose h) else 0

lemma ringPauli_embedSite (L : ℕ) (hL : 0 < L) (p : PauliStringInf)
    (hinj : ∀ j ∈ p.support, ∀ k ∈ p.support, embedSite L hL j = embedSite L hL k → j = k)
    (k : ℤ) (hk : k ∈ p.support) :
    ringPauli L hL p (embedSite L hL k) = p k := by
  have hex : ∃ m ∈ p.support, embedSite L hL m = embedSite L hL k := ⟨k, hk, rfl⟩
  simp only [ringPauli, dite_eq_left hex]
  congr 1
  exact hinj _ (Classical.choose_spec hex).1 k hk (Classical.choose_spec hex).2

lemma ringPauli_eq_zero_of_not_mem (L : ℕ) (hL : 0 < L) (p : PauliStringInf) (j : Fin L)
    (hnot : ∀ k ∈ p.support, embedSite L hL k ≠ j) :
    ringPauli L hL p j = 0 := by
  simp only [ringPauli, dite_eq_right (show ¬ ∃ k ∈ p.support, embedSite L hL k = j from fun ⟨k, hk, heq⟩ => hnot k hk heq)]

lemma ringPauli_zero (L : ℕ) (hL : 0 < L) : ringPauli L hL 0 = fun _ => 0 := by
  funext j; exact ringPauli_eq_zero_of_not_mem L hL 0 j (by simp)

lemma embedPauliRing_eq_siteLayer (L : ℕ) (hL : 0 < L) (p : PauliStringInf)
    (hinj : ∀ j ∈ p.support, ∀ k ∈ p.support, embedSite L hL j = embedSite L hL k → j = k) :
    embedPauliRing L p = siteLayer L (fun j => pauliMat (ringPauli L hL p j)) := by
  have hfold : ∀ (l : List ℤ), l.Nodup → (∀ k ∈ l, k ∈ p.support) →
      ∀ (f : Fin L → Fin 4),
        (∀ k ∈ l, ∀ j, embedSite L hL k = j → f j = 0) →
        l.foldl (fun acc k => acc * embedOneSite L (pauliMat (p k)) (embedSite L hL k))
          (siteLayer L (fun j => pauliMat (f j))) =
        siteLayer L (fun j => pauliMat (if h : ∃ k ∈ l, embedSite L hL k = j then p (Classical.choose h) else f j)) := by
    intro l
    induction l with
    | nil =>
      intro _ _ f _; simp
    | cons a l ih =>
      intro hnd hsub f hf0
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      rw [embedOneSite_eq_siteLayer L (pauliMat (p a)) (embedSite L hL a), siteLayer_mul]
      have hf_eq : (fun j => pauliMat (f j) * (if j = embedSite L hL a then pauliMat (p a) else 1)) =
          (fun j => pauliMat (Function.update f (embedSite L hL a) (p a) j)) := by
        funext j
        by_cases hj : j = embedSite L hL a
        · subst hj
          have hfa : f (embedSite L hL a) = 0 := hf0 a (List.mem_cons_self ..) _ rfl
          simp [hfa, pauliMat_zero]
        · simp [hj]
      rw [hf_eq, ih hnd.2 (fun k hk => hsub k (List.mem_cons_of_mem a hk))]
      · congr 1; funext j; congr 1
        by_cases hex : ∃ k ∈ l, embedSite L hL k = j
        · have hex' : ∃ k ∈ a :: l, embedSite L hL k = j :=
            ⟨Classical.choose hex, List.mem_cons_of_mem a (Classical.choose_spec hex).1, (Classical.choose_spec hex).2⟩
          simp only [dite_eq_left hex, dite_eq_left hex']
          congr 1
          exact hinj _ (hsub _ (List.mem_cons_of_mem a (Classical.choose_spec hex).1)) _ (hsub _ (Classical.choose_spec hex').1)
            ((Classical.choose_spec hex).2.trans (Classical.choose_spec hex').2.symm)
        · simp only [dite_eq_right hex]
          by_cases hja : embedSite L hL a = j
          · subst hja
            have hex' : ∃ k ∈ a :: l, embedSite L hL k = embedSite L hL a := ⟨a, List.mem_cons_self .., rfl⟩
            simp only [dite_eq_left hex', Function.update_self]
            congr 1
            exact hinj a (hsub a (List.mem_cons_self ..)) _ (hsub _ (Classical.choose_spec hex').1)
              (Classical.choose_spec hex').2.symm
          · have hnot' : ¬ ∃ k ∈ a :: l, embedSite L hL k = j := by
              rintro ⟨k, hk, hkj⟩
              rcases List.mem_cons.mp hk with rfl | hkl
              · exact hja hkj
              · exact hex ⟨k, hkl, hkj⟩
            simp only [dite_eq_right hnot', Function.update_of_ne (Ne.symm hja)]
      · intro k hk j hkj
        have hka : embedSite L hL k ≠ embedSite L hL a := fun heq =>
          hnd.1 ((hinj k (hsub k (List.mem_cons_of_mem a hk)) a (hsub a (List.mem_cons_self ..)) heq) ▸ hk)
        rw [Function.update_of_ne (hkj ▸ hka)]
        exact hf0 k (List.mem_cons_of_mem a hk) j hkj
  have h1 : embedPauliRing L p =
      (p.support.sort (· ≤ ·)).foldl
        (fun acc k => acc * embedOneSite L (pauliMat (p k)) (embedSite L hL k))
        (siteLayer L (fun _ => pauliMat 0)) := by
    simp only [embedPauliRing, embedSite, dite_eq_left hL, pauliMat_zero, siteLayer_one]
  rw [h1, hfold (p.support.sort (· ≤ ·)) (Finset.sort_nodup _ _) (fun k hk => (Finset.mem_sort _).mp hk)
        (fun _ => 0) (fun _ _ _ _ => rfl)]
  congr 1; funext j; congr 1
  simp only [ringPauli]
  by_cases hex : ∃ k ∈ p.support, embedSite L hL k = j
  · have hex' : ∃ k ∈ p.support.sort (· ≤ ·), embedSite L hL k = j :=
      ⟨Classical.choose hex, (Finset.mem_sort _).mpr (Classical.choose_spec hex).1, (Classical.choose_spec hex).2⟩
    simp only [dite_eq_left hex, dite_eq_left hex']
    congr 1
    exact hinj _ ((Finset.mem_sort _).mp (Classical.choose_spec hex').1) _ (Classical.choose_spec hex).1
      ((Classical.choose_spec hex').2.trans (Classical.choose_spec hex).2.symm)
  · have hnot' : ¬ ∃ k ∈ p.support.sort (· ≤ ·), embedSite L hL k = j :=
      fun ⟨k, hk, hkj⟩ => hex ⟨k, (Finset.mem_sort _).mp hk, hkj⟩
    simp only [dite_eq_right hex, dite_eq_right hnot']

lemma embedPauliRing_zero (L : ℕ) (hL : 0 < L) : embedPauliRing L 0 = 1 := by
  rw [embedPauliRing_eq_siteLayer L hL 0 (by simp), ringPauli_zero]
  simp [pauliMat_zero, siteLayer_one]

lemma embedLocalRing_add (L : ℕ) (A B : LocalOpInf) :
    embedLocalRing L (A + B) = embedLocalRing L A + embedLocalRing L B := by
  simp only [embedLocalRing]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

lemma embedLocalRing_smul (L : ℕ) (c : ℂ) (A : LocalOpInf) :
    embedLocalRing L (c • A) = c • embedLocalRing L A := by
  simp only [embedLocalRing]
  rw [Finsupp.sum_smul_index' (fun p => zero_smul ℂ (embedPauliRing L p))]
  rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => by simp only [smul_eq_mul, smul_smul]

lemma embedLocalRing_single (L : ℕ) (p : PauliStringInf) (c : ℂ) :
    embedLocalRing L (Finsupp.single p c) = c • embedPauliRing L p := by
  simp [embedLocalRing]

lemma embedLocalRing_zero (L : ℕ) : embedLocalRing L 0 = 0 := by
  simp [embedLocalRing]

lemma embedLocalRing_sub (L : ℕ) (A B : LocalOpInf) :
    embedLocalRing L (A - B) = embedLocalRing L A - embedLocalRing L B := by
  rw [sub_eq_add_neg, embedLocalRing_add, show -B = (-1 : ℂ) • B by simp, embedLocalRing_smul,
      neg_one_smul, ← sub_eq_add_neg]

lemma embedPauliRing_mul (L : ℕ) (hL : 0 < L) (p q : PauliStringInf)
    (hinj : ∀ j ∈ p.support ∪ q.support, ∀ k ∈ p.support ∪ q.support,
      embedSite L hL j = embedSite L hL k → j = k) :
    embedPauliRing L p * embedPauliRing L q =
      (pauliStringMul p q).1 • embedPauliRing L (pauliStringMul p q).2 := by
  have hp_inj : ∀ j ∈ p.support, ∀ k ∈ p.support, embedSite L hL j = embedSite L hL k → j = k :=
    fun j hj k hk => hinj j (Finset.mem_union_left _ hj) k (Finset.mem_union_left _ hk)
  have hq_inj : ∀ j ∈ q.support, ∀ k ∈ q.support, embedSite L hL j = embedSite L hL k → j = k :=
    fun j hj k hk => hinj j (Finset.mem_union_right _ hj) k (Finset.mem_union_right _ hk)
  have hsub : (pauliStringMul p q).2.support ⊆ p.support ∪ q.support := by
    intro k hk
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    have h0 := pauliStringMul_snd_apply p q k
    rw [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2, pauliMulIdx_zero_left] at h0
    exact (Finsupp.mem_support_iff.mp hk) h0
  have hr_inj : ∀ j ∈ (pauliStringMul p q).2.support, ∀ k ∈ (pauliStringMul p q).2.support,
      embedSite L hL j = embedSite L hL k → j = k :=
    fun j hj k hk => hinj j (hsub hj) k (hsub hk)
  rw [embedPauliRing_eq_siteLayer L hL p hp_inj, embedPauliRing_eq_siteLayer L hL q hq_inj,
      embedPauliRing_eq_siteLayer L hL _ hr_inj, siteLayer_mul]
  have hsite : ∀ j : Fin L, pauliMat (ringPauli L hL p j) * pauliMat (ringPauli L hL q j) =
      pauliMulPhase (ringPauli L hL p j) (ringPauli L hL q j) • pauliMat (ringPauli L hL (pauliStringMul p q).2 j) := by
    intro j
    rw [pauliMat_mul]
    congr 2
    by_cases hmem : ∃ k ∈ p.support ∪ q.support, embedSite L hL k = j
    · obtain ⟨k, hk, rfl⟩ := hmem
      have hrp : ringPauli L hL p (embedSite L hL k) = p k := by
        by_cases hkp : k ∈ p.support
        · exact ringPauli_embedSite L hL p hp_inj k hkp
        · rw [Finsupp.notMem_support_iff.mp hkp]
          exact ringPauli_eq_zero_of_not_mem L hL p _ (fun m hm heq => hkp ((hinj m (Finset.mem_union_left _ hm) k hk heq) ▸ hm))
      have hrq : ringPauli L hL q (embedSite L hL k) = q k := by
        by_cases hkq : k ∈ q.support
        · exact ringPauli_embedSite L hL q hq_inj k hkq
        · rw [Finsupp.notMem_support_iff.mp hkq]
          exact ringPauli_eq_zero_of_not_mem L hL q _ (fun m hm heq => hkq ((hinj m (Finset.mem_union_right _ hm) k hk heq) ▸ hm))
      have hrr : ringPauli L hL (pauliStringMul p q).2 (embedSite L hL k) = pauliMulIdx (p k) (q k) := by
        by_cases hkr : k ∈ (pauliStringMul p q).2.support
        · rw [ringPauli_embedSite L hL _ hr_inj k hkr, pauliStringMul_snd_apply]
        · rw [ringPauli_eq_zero_of_not_mem L hL _ _ (fun m hm heq => hkr ((hinj m (hsub hm) k hk heq) ▸ hm))]
          have := pauliStringMul_snd_apply p q k
          rw [Finsupp.notMem_support_iff.mp hkr] at this
          exact this
      rw [hrp, hrq, hrr]
    · push Not at hmem
      rw [ringPauli_eq_zero_of_not_mem L hL p j (fun k hk => hmem k (Finset.mem_union_left _ hk)),
          ringPauli_eq_zero_of_not_mem L hL q j (fun k hk => hmem k (Finset.mem_union_right _ hk)),
          ringPauli_eq_zero_of_not_mem L hL _ j (fun k hk => hmem k (hsub hk))]
      rfl
  ext s t
  simp only [siteLayer, hsite, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  congr 1
  have hph : (pauliStringMul p q).1 = ∏ k ∈ p.support ∪ q.support, pauliMulPhase (p k) (q k) := rfl
  rw [hph]
  symm
  rw [← Finset.prod_subset (Finset.subset_univ ((p.support ∪ q.support).image (embedSite L hL)))]
  · rw [Finset.prod_image (fun j hj k hk heq => hinj j hj k hk heq)]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hrp : ringPauli L hL p (embedSite L hL k) = p k := by
      by_cases hkp : k ∈ p.support
      · exact ringPauli_embedSite L hL p hp_inj k hkp
      · rw [Finsupp.notMem_support_iff.mp hkp]
        exact ringPauli_eq_zero_of_not_mem L hL p _ (fun m hm heq => hkp ((hinj m (Finset.mem_union_left _ hm) k hk heq) ▸ hm))
    have hrq : ringPauli L hL q (embedSite L hL k) = q k := by
      by_cases hkq : k ∈ q.support
      · exact ringPauli_embedSite L hL q hq_inj k hkq
      · rw [Finsupp.notMem_support_iff.mp hkq]
        exact ringPauli_eq_zero_of_not_mem L hL q _ (fun m hm heq => hkq ((hinj m (Finset.mem_union_right _ hm) k hk heq) ▸ hm))
    rw [hrp, hrq]
  · intro j _ hnot
    have hp0 : ringPauli L hL p j = 0 :=
      ringPauli_eq_zero_of_not_mem L hL p j (fun k hk heq => hnot (Finset.mem_image.mpr ⟨k, Finset.mem_union_left _ hk, heq⟩))
    have hq0 : ringPauli L hL q j = 0 :=
      ringPauli_eq_zero_of_not_mem L hL q j (fun k hk heq => hnot (Finset.mem_image.mpr ⟨k, Finset.mem_union_right _ hk, heq⟩))
    simp [hp0, hq0, pauliMulPhase]

lemma embedLocalRing_sum {ι : Type*} (L : ℕ) (S : Finset ι) (g : ι → LocalOpInf) :
    embedLocalRing L (∑ x ∈ S, g x) = ∑ x ∈ S, embedLocalRing L (g x) := by
  induction S using Finset.cons_induction with
  | empty => simp [embedLocalRing_zero]
  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, embedLocalRing_add, ih]

lemma embedLocalRing_mul_of_interval (L : ℕ) (hL : 0 < L) {a b : ℤ} (hlen : b - a < (L : ℤ))
    (A B : LocalOpInf) (hA : SupportInInterval A a b) (hB : SupportInInterval B a b) :
    embedLocalRing L (localMul A B) = embedLocalRing L A * embedLocalRing L B := by
  unfold localMul
  rw [show (A.sum fun p ap => B.sum fun q bq =>
        Finsupp.single (pauliStringMul p q).2 (ap * bq * (pauliStringMul p q).1)) =
      ∑ p ∈ A.support, ∑ q ∈ B.support,
        Finsupp.single (pauliStringMul p q).2 (A p * B q * (pauliStringMul p q).1) from rfl]
  rw [embedLocalRing_sum]
  rw [embedLocalRing, embedLocalRing, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [embedLocalRing_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [embedLocalRing_single, smul_mul_smul_comm]
  rw [embedPauliRing_mul L hL p q (fun j hj k hk heq => by
    have hj_b : a ≤ j ∧ j ≤ b := by
      rcases Finset.mem_union.mp hj with h | h
      · exact hA p hp j (Finsupp.mem_support_iff.mp h)
      · exact hB q hq j (Finsupp.mem_support_iff.mp h)
    have hk_b : a ≤ k ∧ k ≤ b := by
      rcases Finset.mem_union.mp hk with h | h
      · exact hA p hp k (Finsupp.mem_support_iff.mp h)
      · exact hB q hq k (Finsupp.mem_support_iff.mp h)
    exact embedSite_inj_on_interval L hL hj_b.1 hj_b.2 hk_b.1 hk_b.2 hlen heq), smul_smul]

/-! ### Single-layer conjugations matching `heisenbergUbhInf` -/

lemma kickGate_conj (b : ℝ) (a : Fin 4) :
    (kickGate b)ᴴ * pauliMat a * kickGate b =
      match a with
      | 0 => pauliMat 0
      | 1 => pauliMat 1
      | 2 => (Real.cos (2 * b) : ℂ) • pauliMat 2 + (-Real.sin (2 * b) : ℂ) • pauliMat 3
      | 3 => (Real.sin (2 * b) : ℂ) • pauliMat 2 + (Real.cos (2 * b) : ℂ) • pauliMat 3 := by
  have hcs : Complex.cos (b : ℂ) ^ 2 + Complex.sin (b : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (b : ℂ)
  have hcos2 : (Real.cos (2 * b) : ℂ) = (Real.cos b : ℂ) ^ 2 - (Real.sin b : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul' b
  have hsin2 : (Real.sin (2 * b) : ℂ) = 2 * (Real.sin b : ℂ) * (Real.cos b : ℂ) := by
    exact_mod_cast Real.sin_two_mul b
  have hconj_cos : starRingEnd ℂ (Complex.cos (b : ℂ)) = Complex.cos (b : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hconj_sin : starRingEnd ℂ (Complex.sin (b : ℂ)) = Complex.sin (b : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [kickGate, pauliMat, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, hcos2, hsin2, hconj_cos, hconj_sin] <;>
    (try ring_nf; try simp only [Complex.I_pow_three, Complex.I_sq]; ring_nf;
     try linear_combination hcs)

lemma fieldGate_conj (h : ℝ) (a : Fin 4) :
    (fieldGate h)ᴴ * pauliMat a * fieldGate h =
      match a with
      | 0 => pauliMat 0
      | 1 => (Real.cos (2 * h) : ℂ) • pauliMat 1 + (-Real.sin (2 * h) : ℂ) • pauliMat 2
      | 2 => (Real.sin (2 * h) : ℂ) • pauliMat 1 + (Real.cos (2 * h) : ℂ) • pauliMat 2
      | 3 => pauliMat 3 := by
  have hcs : Complex.cos (h : ℂ) ^ 2 + Complex.sin (h : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (h : ℂ)
  have hcos2 : (Real.cos (2 * h) : ℂ) = (Real.cos h : ℂ) ^ 2 - (Real.sin h : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul' h
  have hsin2 : (Real.sin (2 * h) : ℂ) = 2 * (Real.sin h : ℂ) * (Real.cos h : ℂ) := by
    exact_mod_cast Real.sin_two_mul h
  have hconj_cos : starRingEnd ℂ (Complex.cos (h : ℂ)) = Complex.cos (h : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hconj_sin : starRingEnd ℂ (Complex.sin (h : ℂ)) = Complex.sin (h : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [fieldGate, pauliMat, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, hcos2, hsin2, hconj_cos, hconj_sin] <;>
    (try ring_nf; try simp only [Complex.I_pow_three, Complex.I_sq]; ring_nf;
     try linear_combination hcs
     try linear_combination -hcs)

lemma embedPauliRing_pauliSite (L : ℕ) (hL : 0 < L) (j : ℤ) (c : Fin 4) :
    embedPauliRing L (pauliSite j c) = embedOneSite L (pauliMat c) (embedSite L hL j) := by
  by_cases hc : c = 0
  · subst hc; simp [pauliSite, embedPauliRing_zero L hL, pauliMat_zero, embedOneSite_eq_siteLayer, siteLayer_one]
  · rw [embedPauliRing_eq_siteLayer L hL (pauliSite j c) (fun x hx y hy _ => by
      simp [pauliSite, hc] at hx hy; omega), embedOneSite_eq_siteLayer]
    congr 1; funext k
    by_cases hk : k = embedSite L hL j
    · subst hk; rw [ringPauli_embedSite L hL _ (fun x hx y hy _ => by simp [pauliSite, hc] at hx hy; omega) j (by simp [pauliSite, hc])]
      simp [pauliSite, hc]
    · rw [ringPauli_eq_zero_of_not_mem L hL _ k (fun x hx => by simp [pauliSite, hc] at hx; subst hx; exact Ne.symm hk)]
      simp [hk, pauliMat_zero]

lemma embedOneSite_add_smul (L : ℕ) (k : Fin L) (c1 c2 : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedOneSite L (c1 • A + c2 • B) k = c1 • embedOneSite L A k + c2 • embedOneSite L B k := by
  simp only [embedOneSite_eq_siteLayer]
  rw [show (fun j => if j = k then c1 • A + c2 • B else 1) =
        Function.update (fun _ => 1) k (c1 • A + c2 • B) from by funext j; by_cases hj : j = k <;> simp [hj]]
  rw [siteLayer_add_at]
  congr 1
  · have hA : Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) k (c1 • A) =
        Function.update (fun j => if j = k then A else 1) k (c1 • (fun j => if j = k then A else 1) k) := by
      funext j; by_cases hj : j = k <;> simp [hj]
    rw [hA, siteLayer_smul_at]
  · have hB : Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) k (c2 • B) =
        Function.update (fun j => if j = k then B else 1) k (c2 • (fun j => if j = k then B else 1) k) := by
      funext j; by_cases hj : j = k <;> simp [hj]
    rw [hB, siteLayer_smul_at]

lemma embedLocalRing_conjKbSite (L : ℕ) (hL : 0 < L) (b : ℝ) (j : ℤ) (a : Fin 4) :
    embedLocalRing L (conjKbSite b j a) =
      embedOneSite L ((kickGate b)ᴴ * pauliMat a * kickGate b) (embedSite L hL j) := by
  fin_cases a
  · have hk0 : (kickGate b)ᴴ * kickGate b = 1 := by
      have := kickGate_conj b 0; simpa [pauliMat_zero] using this
    simp [conjKbSite, embedLocalRing_single, embedPauliRing_zero L hL, pauliMat_zero, hk0,
          embedOneSite_eq_siteLayer, siteLayer_one]
  · simp [conjKbSite, embedLocalRing_single, embedPauliRing_pauliSite L hL, kickGate_conj]
  · simp only [conjKbSite, embedLocalRing_add, embedLocalRing_single,
               embedPauliRing_pauliSite L hL, kickGate_conj, embedOneSite_add_smul]
  · simp only [conjKbSite, embedLocalRing_add, embedLocalRing_single,
               embedPauliRing_pauliSite L hL, kickGate_conj, embedOneSite_add_smul]

lemma embedLocalRing_conjFhSite (L : ℕ) (hL : 0 < L) (h : ℝ) (j : ℤ) (a : Fin 4) :
    embedLocalRing L (conjFhSite h j a) =
      embedOneSite L ((fieldGate h)ᴴ * pauliMat a * fieldGate h) (embedSite L hL j) := by
  fin_cases a
  · have hf0 : (fieldGate h)ᴴ * fieldGate h = 1 := by
      have := fieldGate_conj h 0; simpa [pauliMat_zero] using this
    simp [conjFhSite, embedLocalRing_single, embedPauliRing_zero L hL, pauliMat_zero, hf0,
          embedOneSite_eq_siteLayer, siteLayer_one]
  · simp only [conjFhSite, embedLocalRing_add, embedLocalRing_single,
               embedPauliRing_pauliSite L hL, fieldGate_conj, embedOneSite_add_smul]
  · simp only [conjFhSite, embedLocalRing_add, embedLocalRing_single,
               embedPauliRing_pauliSite L hL, fieldGate_conj, embedOneSite_add_smul]
  · simp [conjFhSite, embedLocalRing_single, embedPauliRing_pauliSite L hL, fieldGate_conj]

lemma supp_conjKbSite (b : ℝ) (j : ℤ) (a : Fin 4) :
    ∀ r ∈ (conjKbSite b j a).support, ∀ k : ℤ, r k ≠ 0 → k = j := by
  intro r hr k hk
  fin_cases a
  · simp only [conjKbSite] at hr; simp at hr; subst hr; simp at hk
  · simp only [conjKbSite] at hr; simp at hr; subst hr
    by_contra hne; exact hk (by simp [pauliSite, Finsupp.single_eq_of_ne hne])
  · simp only [conjKbSite] at hr
    rcases Finset.mem_union.mp (Finsupp.support_add hr) with h1 | h2
    · have := Finsupp.support_single_subset h1; simp at this; subst this
      by_contra hne; exact hk (by simp [pauliSite, Finsupp.single_eq_of_ne hne])
    · have := Finsupp.support_single_subset h2; simp at this; subst this
      by_contra hne; exact hk (by simp [pauliSite, Finsupp.single_eq_of_ne hne])
  · simp only [conjKbSite] at hr
    rcases Finset.mem_union.mp (Finsupp.support_add hr) with h1 | h2
    · have := Finsupp.support_single_subset h1; simp at this; subst this
      by_contra hne; exact hk (by simp [pauliSite, Finsupp.single_eq_of_ne hne])
    · have := Finsupp.support_single_subset h2; simp at this; subst this
      by_contra hne; exact hk (by simp [pauliSite, Finsupp.single_eq_of_ne hne])

lemma supp_conjFhSite (h : ℝ) (j : ℤ) (a : Fin 4) :
    ∀ r ∈ (conjFhSite h j a).support, ∀ k : ℤ, r k ≠ 0 → k = j := by
  intro r hr k hk
  fin_cases a
  · simp only [conjFhSite] at hr; simp at hr; subst hr; simp at hk
  · simp only [conjFhSite] at hr
    rcases Finset.mem_union.mp (Finsupp.support_add hr) with h1 | h2
    · have := Finsupp.support_single_subset h1; simp at this; subst this
      by_contra hne; exact hk (by simp [pauliSite, Finsupp.single_eq_of_ne hne])
    · have := Finsupp.support_single_subset h2; simp at this; subst this
      by_contra hne; exact hk (by simp [pauliSite, Finsupp.single_eq_of_ne hne])
  · simp only [conjFhSite] at hr
    rcases Finset.mem_union.mp (Finsupp.support_add hr) with h1 | h2
    · have := Finsupp.support_single_subset h1; simp at this; subst this
      by_contra hne; exact hk (by simp [pauliSite, Finsupp.single_eq_of_ne hne])
    · have := Finsupp.support_single_subset h2; simp at this; subst this
      by_contra hne; exact hk (by simp [pauliSite, Finsupp.single_eq_of_ne hne])
  · simp only [conjFhSite] at hr; simp at hr; subst hr
    by_contra hne; exact hk (by simp [pauliSite, Finsupp.single_eq_of_ne hne])


end FiniteRingEmbed
end StrongETHCircuits.NoLocalCons
