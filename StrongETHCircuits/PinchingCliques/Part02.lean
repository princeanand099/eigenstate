import ChallengeDefs
import StrongETHCircuits.PinchingCliques.Part01

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits
lemma circuitUh_comm_shiftOp (L : ℕ) (h : ℝ) :
    circuitUh L h * shiftOp L = shiftOp L * circuitUh L h := by
  have hshift_tp : ∀ V : Matrix (Fin 2) (Fin 2) ℂ, tensorPow L V * shiftOp L = shiftOp L * tensorPow L V := by
    intro V
    have h1 : (shiftOp L)ᴴ * tensorPow L V * shiftOp L = tensorPow L V := by
      ext s t
      have hf : ((shiftOp L)ᴴ * tensorPow L V * shiftOp L).mulVec (fun u => if u = t then 1 else 0) s =
          (tensorPow L V).mulVec (fun u => if u = t then 1 else 0) s := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          shiftOp_conjTranspose_mulVec]
        simp only [Matrix.mulVec, dotProduct, tensorPow]
        refine Finset.sum_bij (fun u _ => fun m => u (nextSite L m)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u₁ _ u₂ _ heq; funext m
          have := congrFun heq (prevSite L m); simpa [nextSite_prevSite] using this
        · intro v _; refine ⟨fun m => v (prevSite L m), Finset.mem_univ _, ?_⟩
          funext m; simp [prevSite_nextSite]
        · intro u _
          have hsh : ∑ x : Config L, shiftOp L u x * (if x = t then (1 : ℂ) else 0) =
              if (fun m => u (nextSite L m)) = t then 1 else 0 :=
            shiftOp_mulVec (fun x => if x = t then 1 else 0) u
          rw [hsh]; congr 1
          refine Finset.prod_bij (fun k _ => prevSite L k) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ heq; exact prevSite_injective L heq
          · intro m _; exact ⟨nextSite L m, Finset.mem_univ _, prevSite_nextSite L m⟩
          · intro k _; simp [nextSite_prevSite]
      simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hf
      exact hf
    calc tensorPow L V * shiftOp L
        = (shiftOp L * (shiftOp L)ᴴ) * (tensorPow L V * shiftOp L) := by
          rw [shiftOp_mul_conjTranspose, Matrix.one_mul]
      _ = shiftOp L * ((shiftOp L)ᴴ * tensorPow L V * shiftOp L) := by simp only [Matrix.mul_assoc]
      _ = shiftOp L * tensorPow L V := by rw [h1]
  have hshift_D : isingDLayer L * shiftOp L = shiftOp L * isingDLayer L := by
    ext s t
    simp only [Matrix.mul_apply, isingDLayer, shiftOp]
    rw [Finset.sum_eq_single s, Finset.sum_eq_single t]
    · simp only [↓reduceIte]
      by_cases hst : ∀ j : Fin L, t j = s (nextSite L j)
      · rw [ite_eq_left hst, mul_one, one_mul]
        refine Finset.prod_bij (fun j _ => prevSite L j) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ heq; exact prevSite_injective L heq
        · intro m _; exact ⟨nextSite L m, Finset.mem_univ _, prevSite_nextSite L m⟩
        · intro j _; rw [hst (prevSite L j), hst (nextSite L (prevSite L j)), nextSite_prevSite]
      · simp [hst]
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu; simp [Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold circuitUh circuitUbh
  calc tensorPow L (kickGate (Real.pi / 4)) * isingDLayer L * tensorPow L (fieldGate h) * shiftOp L
      = tensorPow L (kickGate (Real.pi / 4)) * isingDLayer L * (shiftOp L * tensorPow L (fieldGate h)) := by
          rw [Matrix.mul_assoc, hshift_tp]
    _ = tensorPow L (kickGate (Real.pi / 4)) * (isingDLayer L * shiftOp L) * tensorPow L (fieldGate h) := by
          simp only [Matrix.mul_assoc]
    _ = (tensorPow L (kickGate (Real.pi / 4)) * shiftOp L) * isingDLayer L * tensorPow L (fieldGate h) := by
          rw [hshift_D]; simp only [Matrix.mul_assoc]
    _ = shiftOp L * (tensorPow L (kickGate (Real.pi / 4)) * isingDLayer L * tensorPow L (fieldGate h)) := by
          rw [hshift_tp]; simp only [Matrix.mul_assoc]

/-! ### Exact Heisenberg action `tauUh` on single-site Paulis (for `L ≥ 3`) -/

noncomputable def tauUh {L : ℕ} (h : ℝ) (A : QubitOp L) : QubitOp L :=
  (circuitUh L h)ᴴ * A * circuitUh L h

lemma tauUh_mul {L : ℕ} (h : ℝ) (A B : QubitOp L) :
    tauUh h (A * B) = tauUh h A * tauUh h B := by
  unfold tauUh
  have h1 : circuitUh L h * (circuitUh L h)ᴴ = 1 :=
    mul_eq_one_comm.mp (circuitUh_unitary L h)
  calc (circuitUh L h)ᴴ * (A * B) * circuitUh L h
      = (circuitUh L h)ᴴ * A * (circuitUh L h * (circuitUh L h)ᴴ) * B * circuitUh L h := by
          rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (circuitUh L h)ᴴ * A * circuitUh L h * ((circuitUh L h)ᴴ * B * circuitUh L h) := by
          simp only [Matrix.mul_assoc]

lemma tauUh_one {L : ℕ} (h : ℝ) : tauUh h (1 : QubitOp L) = 1 := by
  unfold tauUh; rw [Matrix.mul_one, circuitUh_unitary]

lemma tauUh_add {L : ℕ} (h : ℝ) (A B : QubitOp L) :
    tauUh h (A + B) = tauUh h A + tauUh h B := by
  simp [tauUh, Matrix.mul_add, Matrix.add_mul]

lemma tauUh_smul {L : ℕ} (h : ℝ) (c : ℂ) (A : QubitOp L) :
    tauUh h (c • A) = c • tauUh h A := by
  simp [tauUh]

lemma tauUh_sum {L : ℕ} {ι : Type*} (h : ℝ) (s : Finset ι) (f : ι → QubitOp L) :
    tauUh h (∑ i ∈ s, f i) = ∑ i ∈ s, tauUh h (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [tauUh]
  | cons a s ha ih => rw [Finset.sum_cons, tauUh_add, ih, Finset.sum_cons]

lemma kickGate_conj_pauliX : (kickGate (Real.pi / 4))ᴴ * pauliX * kickGate (Real.pi / 4) = pauliX := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kickGate, pauliI, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Real.cos_pi_div_four, Real.sin_pi_div_four, map_div₀, map_ofNat] <;>
    ring_nf <;> simp [Complex.I_sq, hsq] <;> norm_num

lemma kickGate_conj_pauliY : (kickGate (Real.pi / 4))ᴴ * pauliY * kickGate (Real.pi / 4) = -pauliZ := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kickGate, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Real.cos_pi_div_four, Real.sin_pi_div_four, map_div₀, map_ofNat] <;>
    ring_nf <;> simp [Complex.I_sq, hsq]; norm_num

lemma kickGate_conj_pauliZ : (kickGate (Real.pi / 4))ᴴ * pauliZ * kickGate (Real.pi / 4) = pauliY := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kickGate, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Real.cos_pi_div_four, Real.sin_pi_div_four, map_div₀, map_ofNat] <;>
    ring_nf <;> (try simp only [Complex.I_sq, hsq]) <;> ring

lemma fieldGate_conj_pauliX (h : ℝ) :
    (fieldGate h)ᴴ * pauliX * fieldGate h =
      (Real.cos (2 * h) : ℂ) • pauliX - (Real.sin (2 * h) : ℂ) • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fieldGate, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal, Real.cos_two_mul', Real.sin_two_mul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma fieldGate_conj_pauliY (h : ℝ) :
    (fieldGate h)ᴴ * pauliY * fieldGate h =
      (Real.sin (2 * h) : ℂ) • pauliX + (Real.cos (2 * h) : ℂ) • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fieldGate, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal, Real.cos_two_mul', Real.sin_two_mul] <;>
    ring_nf <;> (try simp [Complex.I_sq]); ring

lemma fieldGate_conj_pauliZ (h : ℝ) :
    (fieldGate h)ᴴ * pauliZ * fieldGate h = pauliZ := by
  have htrig : ((Real.sin h : ℂ) ^ 2 + (Real.cos h : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fieldGate, pauliI, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal] <;>
    ring_nf <;> simp [Complex.I_sq];
    simp only [Complex.ofReal_cos, Complex.ofReal_sin] at htrig;
    (rw [← htrig]; ring)

lemma tensorPow_conj_embedOneSite {L : ℕ} {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin L) :
    (tensorPow L V)ᴴ * embedOneSite L A j * tensorPow L V = embedOneSite L (Vᴴ * A * V) j := by
  rw [tensorPow_eq_siteLayer, siteLayer_conjTranspose, embedOneSite_eq_siteLayer,
    siteLayer_mul, siteLayer_mul, embedOneSite_eq_siteLayer]
  congr 1; ext k
  by_cases h : k = j
  · subst h; simp
  · simp [Function.update_of_ne h, hV]

lemma zSign_flip (a : Fin 2) : zSign (1 - a) = -zSign a := by
  fin_cases a <;> simp [zSign]

lemma isingDLayer_conj_embedOneSite_Z {L : ℕ} (j : Fin L) :
    (isingDLayer L)ᴴ * embedOneSite L pauliZ j * isingDLayer L = embedOneSite L pauliZ j := by
  have hcomm : isingDLayer L * embedOneSite L pauliZ j = embedOneSite L pauliZ j * isingDLayer L := by
    ext s t
    simp only [Matrix.mul_apply, isingDLayer, embedOneSite]
    rw [Finset.sum_eq_single s, Finset.sum_eq_single t]
    · simp only [↓reduceIte]
      by_cases h : ∀ k, k ≠ j → s k = t k
      · rw [ite_eq_left h]
        by_cases hj : s j = t j
        · have : s = t := funext fun k => if hk : k = j then hk ▸ hj else h k hk
          subst this; ring
        · have hz : pauliZ (s j) (t j) = 0 := by
            have := hj
            generalize s j = a at this ⊢; generalize t j = b at this ⊢
            fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
          simp [hz]
      · simp [h]
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu; simp [Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, isingDLayer_unitary, Matrix.one_mul]

/-- Ratio of diagonal `isingDLayer` entries when flipping bit `j` (for `L ≥ 3`). -/
lemma isingDLayer_flip_ratio {L : ℕ} (hL : 3 ≤ L) (s : Config L) (j : Fin L) :
    let s' := Function.update s j (1 - s j)
    (∏ k : Fin L, conj (Complex.exp (-Complex.I * (Real.pi / 4) * ((zSign (s k) : ℂ) * (zSign (s (nextSite L k)) : ℂ))))) *
    (∏ k : Fin L, Complex.exp (-Complex.I * (Real.pi / 4) * ((zSign (s' k) : ℂ) * (zSign (s' (nextSite L k)) : ℂ)))) =
    -((zSign (s (prevSite L j)) * zSign (s (nextSite L j)) : ℝ) : ℂ) := by
  intro s'
  have hne_prev : prevSite L j ≠ j := prevSite_ne_self (by omega) j
  have hne_next : nextSite L j ≠ j := nextSite_ne_self (by omega) j
  rw [← Finset.prod_mul_distrib]
  have hother : ∀ k : Fin L, k ≠ j → k ≠ prevSite L j →
      conj (Complex.exp (-Complex.I * (Real.pi / 4) * ((zSign (s k) : ℂ) * (zSign (s (nextSite L k)) : ℂ)))) *
      Complex.exp (-Complex.I * (Real.pi / 4) * ((zSign (s' k) : ℂ) * (zSign (s' (nextSite L k)) : ℂ))) = 1 := by
    intro k hk1 hk2
    have hnk : nextSite L k ≠ j := fun heq => hk2 (by rw [← heq, prevSite_nextSite])
    have hs1 : s' k = s k := Function.update_of_ne hk1 _ _
    have hs2 : s' (nextSite L k) = s (nextSite L k) := Function.update_of_ne hnk _ _
    rw [hs1, hs2, ← Complex.exp_conj, ← Complex.exp_add]
    have : conj (-Complex.I * (Real.pi / 4) * ((zSign (s k) : ℂ) * (zSign (s (nextSite L k)) : ℂ))) +
        (-Complex.I * (Real.pi / 4) * ((zSign (s k) : ℂ) * (zSign (s (nextSite L k)) : ℂ))) = 0 := by
      simp [map_mul, Complex.conj_ofReal, map_div₀, map_ofNat]
    rw [this, Complex.exp_zero]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hp_mem : prevSite L j ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne_prev, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hp_mem]
  have hrest : ∏ k ∈ (Finset.univ.erase j).erase (prevSite L j),
      conj (Complex.exp (-Complex.I * (Real.pi / 4) * ((zSign (s k) : ℂ) * (zSign (s (nextSite L k)) : ℂ)))) *
      Complex.exp (-Complex.I * (Real.pi / 4) * ((zSign (s' k) : ℂ) * (zSign (s' (nextSite L k)) : ℂ))) = 1 :=
    Finset.prod_eq_one fun k hk =>
      hother k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
  rw [hrest, mul_one]
  simp only [s', Function.update_self, Function.update_of_ne hne_next, Function.update_of_ne hne_prev,
    nextSite_prevSite, zSign_flip]
  rw [← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have hexp :
      conj (-Complex.I * (Real.pi / 4) * ((zSign (s j) : ℂ) * (zSign (s (nextSite L j)) : ℂ))) +
      (-Complex.I * (Real.pi / 4) * ((-(zSign (s j)) : ℝ) * (zSign (s (nextSite L j)) : ℂ))) +
      (conj (-Complex.I * (Real.pi / 4) * ((zSign (s (prevSite L j)) : ℂ) * (zSign (s j) : ℂ))) +
       (-Complex.I * (Real.pi / 4) * ((zSign (s (prevSite L j)) : ℂ) * (-(zSign (s j)) : ℝ)))) =
      Complex.I * (Real.pi / 2) *
        ((zSign (s j) : ℂ) * ((zSign (s (prevSite L j)) : ℂ) + (zSign (s (nextSite L j)) : ℂ))) := by
    simp [map_mul, Complex.conj_ofReal, map_div₀, map_ofNat]; ring
  rw [hexp]
  have hcases : ∀ a b c : Fin 2,
      Complex.exp (Complex.I * (Real.pi / 2) * ((zSign a : ℂ) * ((zSign b : ℂ) + (zSign c : ℂ)))) =
      -((zSign b * zSign c : ℝ) : ℂ) := by
    have hpos_pi : Complex.exp (Complex.I * (Real.pi / 2) * (1 + 1)) = -1 := by
      rw [show Complex.I * (Real.pi / 2) * (1 + 1) = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_pi, Complex.sin_pi]; norm_num
    have hneg_pi : Complex.exp (Complex.I * (Real.pi / 2) * (-1 + -1)) = -1 := by
      rw [show Complex.I * (Real.pi / 2) * (-1 + -1) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_mul_I, Complex.cos_pi, Complex.sin_pi]; norm_num
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [zSign, hpos_pi, hneg_pi]
  exact hcases (s j) (s (prevSite L j)) (s (nextSite L j))

lemma isingDLayer_conj_embedOneSite_X {L : ℕ} (hL : 3 ≤ L) (j : Fin L) :
    (isingDLayer L)ᴴ * embedOneSite L pauliX j * isingDLayer L =
      -(embedOneSite L pauliZ (prevSite L j) * embedOneSite L pauliX j *
        embedOneSite L pauliZ (nextSite L j)) := by
  have hrhs_fn : ∀ s t : Config L,
      (embedOneSite L pauliZ (prevSite L j) * embedOneSite L pauliX j *
        embedOneSite L pauliZ (nextSite L j)) s t =
      (if ∀ k, k ≠ j → s k = t k then pauliX (s j) (t j) else 0) *
      ((zSign (s (prevSite L j)) * zSign (s (nextSite L j)) : ℝ) : ℂ) := by
    intro s t
    rw [embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer,
      siteLayer_mul, siteLayer_mul]
    simp only [siteLayer]
    have hne_prev : prevSite L j ≠ j := prevSite_ne_self (by omega) j
    have hne_next : nextSite L j ≠ j := nextSite_ne_self (by omega) j
    have hne_pn : prevSite L j ≠ nextSite L j := prevSite_ne_nextSite hL j
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hp_mem : prevSite L j ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne_prev, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hp_mem]
    have hn_mem : nextSite L j ∈ (Finset.univ.erase j).erase (prevSite L j) :=
      Finset.mem_erase.mpr ⟨hne_pn.symm, Finset.mem_erase.mpr ⟨hne_next, Finset.mem_univ _⟩⟩
    rw [← Finset.mul_prod_erase _ _ hn_mem]
    simp only [Function.update_self, Function.update_of_ne hne_prev, Function.update_of_ne hne_next,
      Function.update_of_ne hne_pn, Function.update_of_ne hne_pn.symm,
      Function.update_of_ne hne_prev.symm, Function.update_of_ne hne_next.symm,
      Matrix.mul_one, Matrix.one_mul]
    by_cases h : ∀ k, k ≠ j → s k = t k
    · rw [ite_eq_left h]
      have hpz : pauliZ (s (prevSite L j)) (t (prevSite L j)) = (zSign (s (prevSite L j)) : ℂ) := by
        rw [← h _ hne_prev]; generalize s (prevSite L j) = a; fin_cases a <;> simp [pauliZ, zSign]
      have hnz : pauliZ (s (nextSite L j)) (t (nextSite L j)) = (zSign (s (nextSite L j)) : ℂ) := by
        rw [← h _ hne_next]; generalize s (nextSite L j) = a; fin_cases a <;> simp [pauliZ, zSign]
      have hrest : ∏ k ∈ ((Finset.univ.erase j).erase (prevSite L j)).erase (nextSite L j),
          (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (prevSite L j) pauliZ k *
           Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j pauliX k *
           Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (nextSite L j) pauliZ k) (s k) (t k) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hk1 := Finset.ne_of_mem_erase hk
          have hk2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          have hk3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
          simp [Function.update_of_ne hk1, Function.update_of_ne hk2, Function.update_of_ne hk3, h k hk3]
      rw [hpz, hnz, hrest, mul_one, Complex.ofReal_mul]
    · rw [ite_eq_right h, zero_mul]; push Not at h; obtain ⟨k, hkj, hne⟩ := h
      by_cases hkp : k = prevSite L j
      · subst hkp
        have : pauliZ (s (prevSite L j)) (t (prevSite L j)) = 0 := by
          generalize s (prevSite L j) = a at hne ⊢; generalize t (prevSite L j) = b at hne ⊢
          fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
        simp [this]
      · by_cases hkn : k = nextSite L j
        · subst hkn
          have : pauliZ (s (nextSite L j)) (t (nextSite L j)) = 0 := by
            generalize s (nextSite L j) = a at hne ⊢; generalize t (nextSite L j) = b at hne ⊢
            fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
          simp [this]
        · have hk_mem : k ∈ ((Finset.univ.erase j).erase (prevSite L j)).erase (nextSite L j) :=
            Finset.mem_erase.mpr ⟨hkn, Finset.mem_erase.mpr ⟨hkp, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩⟩⟩
          have hrest : ∏ m ∈ ((Finset.univ.erase j).erase (prevSite L j)).erase (nextSite L j),
              (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (prevSite L j) pauliZ m *
               Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j pauliX m *
               Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (nextSite L j) pauliZ m) (s m) (t m) = 0 :=
            Finset.prod_eq_zero hk_mem (by simp [Function.update_of_ne hkp, Function.update_of_ne hkj, Function.update_of_ne hkn, hne])
          simp [hrest]
  ext s t
  rw [Matrix.neg_apply, hrhs_fn s t]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isingDLayer]
  rw [Finset.sum_eq_single t]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single s]
    · simp only [↓reduceIte, star_prod, embedOneSite]
      by_cases h : ∀ k, k ≠ j → s k = t k
      · rw [ite_eq_left h]
        by_cases hj : s j = t j
        · have hx : pauliX (s j) (t j) = 0 := by
            rw [hj]; generalize t j = a; fin_cases a <;> simp [pauliX]
          simp [hx]
        · have ht_eq : t = Function.update s j (1 - s j) := by
            ext k
            by_cases hk : k = j
            · subst hk; simp only [Function.update_self]
              generalize s k = a at hj ⊢; generalize t k = b at hj ⊢
              fin_cases a <;> fin_cases b <;> simp_all
            · simp [Function.update_of_ne hk, h k hk]
          rw [ht_eq]
          have hrat := isingDLayer_flip_ratio hL s j
          dsimp only at hrat
          calc (∏ k : Fin L, conj (Complex.exp (-Complex.I * (Real.pi / 4) * ((zSign (s k) : ℂ) * (zSign (s (nextSite L k)) : ℂ))))) *
                pauliX (s j) (Function.update s j (1 - s j) j) *
                (∏ k : Fin L, Complex.exp (-Complex.I * (Real.pi / 4) *
                  ((zSign (Function.update s j (1 - s j) k) : ℂ) * (zSign (Function.update s j (1 - s j) (nextSite L k)) : ℂ))))
              = ((∏ k : Fin L, conj (Complex.exp (-Complex.I * (Real.pi / 4) * ((zSign (s k) : ℂ) * (zSign (s (nextSite L k)) : ℂ))))) *
                 (∏ k : Fin L, Complex.exp (-Complex.I * (Real.pi / 4) *
                  ((zSign (Function.update s j (1 - s j) k) : ℂ) * (zSign (Function.update s j (1 - s j) (nextSite L k)) : ℂ))))) *
                pauliX (s j) (Function.update s j (1 - s j) j) := by ring
            _ = _ := by rw [hrat]; ring
      · rw [ite_eq_right h]; simp
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isingDLayer_conj_embedOneSite_Y {L : ℕ} (hL : 3 ≤ L) (j : Fin L) :
    (isingDLayer L)ᴴ * embedOneSite L pauliY j * isingDLayer L =
      -(embedOneSite L pauliZ (prevSite L j) * embedOneSite L pauliY j *
        embedOneSite L pauliZ (nextSite L j)) := by
  have hy : embedOneSite L pauliY j =
      (-Complex.I) • (embedOneSite L pauliZ j * embedOneSite L pauliX j) := by
    rw [embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer,
      siteLayer_mul]
    rw [show (fun k => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j pauliZ k *
          Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j pauliX k) =
        Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j (pauliZ * pauliX) by
      funext k; by_cases h : k = j <;> simp [h]]
    rw [← siteLayer_smul_update]
    congr 1; funext k
    by_cases h : k = j
    · subst h; simp only [Function.update_self]
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ]
    · simp [Function.update_of_ne h]
  rw [hy, Matrix.mul_smul, Matrix.smul_mul]
  have hconj : (isingDLayer L)ᴴ * (embedOneSite L pauliZ j * embedOneSite L pauliX j) * isingDLayer L =
      ((isingDLayer L)ᴴ * embedOneSite L pauliZ j * isingDLayer L) *
      ((isingDLayer L)ᴴ * embedOneSite L pauliX j * isingDLayer L) := by
    have h1 : isingDLayer L * (isingDLayer L)ᴴ = 1 :=
      mul_eq_one_comm.mp (isingDLayer_unitary L)
    calc (isingDLayer L)ᴴ * (embedOneSite L pauliZ j * embedOneSite L pauliX j) * isingDLayer L
        = (isingDLayer L)ᴴ * embedOneSite L pauliZ j * (isingDLayer L * (isingDLayer L)ᴴ) *
            embedOneSite L pauliX j * isingDLayer L := by
            rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hconj, isingDLayer_conj_embedOneSite_Z, isingDLayer_conj_embedOneSite_X hL,
    Matrix.mul_neg, smul_neg]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul]
  have hzx : embedOneSite L pauliZ j * (embedOneSite L pauliZ (prevSite L j) * embedOneSite L pauliX j *
      embedOneSite L pauliZ (nextSite L j)) =
      embedOneSite L pauliZ (prevSite L j) * (embedOneSite L pauliZ j * embedOneSite L pauliX j) *
      embedOneSite L pauliZ (nextSite L j) := by
    simp only [embedOneSite_eq_siteLayer, siteLayer_mul]
    congr 1; funext k
    have hne_prev : prevSite L j ≠ j := prevSite_ne_self (by omega) j
    have hne_next : nextSite L j ≠ j := nextSite_ne_self (by omega) j
    by_cases hk : k = j
    · subst hk; simp [hne_prev.symm, hne_next.symm]
    · by_cases hkp : k = prevSite L j
      · subst hkp; simp [hk]
      · by_cases hkn : k = nextSite L j
        · subst hkn; simp [hk, hkp]
        · simp [hk, hkp, hkn]
  rw [hzx, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hy]

lemma embedOneSite_add {L : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin L) :
    embedOneSite L (A + B) j = embedOneSite L A j + embedOneSite L B j := by
  rw [embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer,
    siteLayer_add_update]

lemma embedOneSite_sub {L : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin L) :
    embedOneSite L (A - B) j = embedOneSite L A j - embedOneSite L B j := by
  ext s t; simp only [embedOneSite, Matrix.sub_apply]; split_ifs <;> simp

lemma embedOneSite_neg {L : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin L) :
    embedOneSite L (-A) j = -embedOneSite L A j := by
  ext s t; simp only [embedOneSite, Matrix.neg_apply]; split_ifs <;> simp

lemma embedOneSite_smul {L : ℕ} (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin L) :
    embedOneSite L (c • A) j = c • embedOneSite L A j := by
  ext s t; simp only [embedOneSite, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma tauUh_eq_layers {L : ℕ} (h : ℝ) (A : QubitOp L) :
    tauUh h A =
      (tensorPow L (fieldGate h))ᴴ *
        ((isingDLayer L)ᴴ *
          ((tensorPow L (kickGate (Real.pi / 4)))ᴴ * A * tensorPow L (kickGate (Real.pi / 4))) *
          isingDLayer L) *
        tensorPow L (fieldGate h) := by
  unfold tauUh circuitUh circuitUbh
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma tauUh_embedOneSite_Y {L : ℕ} (h : ℝ) (j : Fin L) :
    tauUh h (embedOneSite L pauliY j) = -embedOneSite L pauliZ j := by
  rw [tauUh_eq_layers,
    tensorPow_conj_embedOneSite (kickGate_unitary _) pauliY j,
    kickGate_conj_pauliY, embedOneSite_neg,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul,
    isingDLayer_conj_embedOneSite_Z,
    tensorPow_conj_embedOneSite (fieldGate_unitary _) pauliZ j,
    fieldGate_conj_pauliZ]

lemma tauUh_embedOneSite_X {L : ℕ} (hL : 3 ≤ L) (h : ℝ) (j : Fin L) :
    tauUh h (embedOneSite L pauliX j) =
      -(embedOneSite L pauliZ (prevSite L j) *
        ((Real.cos (2 * h) : ℂ) • embedOneSite L pauliX j -
         (Real.sin (2 * h) : ℂ) • embedOneSite L pauliY j) *
        embedOneSite L pauliZ (nextSite L j)) := by
  rw [tauUh_eq_layers,
    tensorPow_conj_embedOneSite (kickGate_unitary _) pauliX j,
    kickGate_conj_pauliX,
    isingDLayer_conj_embedOneSite_X hL j,
    Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  have hF : tensorPow L (fieldGate h) * (tensorPow L (fieldGate h))ᴴ = 1 :=
    mul_eq_one_comm.mp (tensorPow_unitary (fieldGate_unitary h))
  calc (tensorPow L (fieldGate h))ᴴ *
        (embedOneSite L pauliZ (prevSite L j) * embedOneSite L pauliX j *
          embedOneSite L pauliZ (nextSite L j)) *
        tensorPow L (fieldGate h)
      = ((tensorPow L (fieldGate h))ᴴ * embedOneSite L pauliZ (prevSite L j) * tensorPow L (fieldGate h)) *
        ((tensorPow L (fieldGate h))ᴴ * embedOneSite L pauliX j * tensorPow L (fieldGate h)) *
        ((tensorPow L (fieldGate h))ᴴ * embedOneSite L pauliZ (nextSite L j) * tensorPow L (fieldGate h)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (tensorPow L (fieldGate h)) (tensorPow L (fieldGate h))ᴴ, hF, Matrix.one_mul]
          rw [← Matrix.mul_assoc (tensorPow L (fieldGate h)) (tensorPow L (fieldGate h))ᴴ, hF, Matrix.one_mul]
    _ = _ := by
          rw [tensorPow_conj_embedOneSite (fieldGate_unitary _) pauliZ _,
              tensorPow_conj_embedOneSite (fieldGate_unitary _) pauliX _,
              tensorPow_conj_embedOneSite (fieldGate_unitary _) pauliZ _,
              fieldGate_conj_pauliZ, fieldGate_conj_pauliX,
              embedOneSite_sub, embedOneSite_smul, embedOneSite_smul]

lemma tauUh_embedOneSite_Z {L : ℕ} (hL : 3 ≤ L) (h : ℝ) (j : Fin L) :
    tauUh h (embedOneSite L pauliZ j) =
      -(embedOneSite L pauliZ (prevSite L j) *
        ((Real.sin (2 * h) : ℂ) • embedOneSite L pauliX j +
         (Real.cos (2 * h) : ℂ) • embedOneSite L pauliY j) *
        embedOneSite L pauliZ (nextSite L j)) := by
  rw [tauUh_eq_layers,
    tensorPow_conj_embedOneSite (kickGate_unitary _) pauliZ j,
    kickGate_conj_pauliZ,
    isingDLayer_conj_embedOneSite_Y hL j,
    Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  have hF : tensorPow L (fieldGate h) * (tensorPow L (fieldGate h))ᴴ = 1 :=
    mul_eq_one_comm.mp (tensorPow_unitary (fieldGate_unitary h))
  calc (tensorPow L (fieldGate h))ᴴ *
        (embedOneSite L pauliZ (prevSite L j) * embedOneSite L pauliY j *
          embedOneSite L pauliZ (nextSite L j)) *
        tensorPow L (fieldGate h)
      = ((tensorPow L (fieldGate h))ᴴ * embedOneSite L pauliZ (prevSite L j) * tensorPow L (fieldGate h)) *
        ((tensorPow L (fieldGate h))ᴴ * embedOneSite L pauliY j * tensorPow L (fieldGate h)) *
        ((tensorPow L (fieldGate h))ᴴ * embedOneSite L pauliZ (nextSite L j) * tensorPow L (fieldGate h)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (tensorPow L (fieldGate h)) (tensorPow L (fieldGate h))ᴴ, hF, Matrix.one_mul]
          rw [← Matrix.mul_assoc (tensorPow L (fieldGate h)) (tensorPow L (fieldGate h))ᴴ, hF, Matrix.one_mul]
    _ = _ := by
          rw [tensorPow_conj_embedOneSite (fieldGate_unitary _) pauliZ _,
              tensorPow_conj_embedOneSite (fieldGate_unitary _) pauliY _,
              tensorPow_conj_embedOneSite (fieldGate_unitary _) pauliZ _,
              fieldGate_conj_pauliZ, fieldGate_conj_pauliY,
              embedOneSite_add, embedOneSite_smul, embedOneSite_smul]

/-! ## 3. Every-Eigenvector Magnetization Bound (`thm:everyeig`) -/

lemma embedOneSite_comm_of_ne {L : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℂ) {j k : Fin L} (hjk : j ≠ k) :
    embedOneSite L A j * embedOneSite L B k = embedOneSite L B k * embedOneSite L A j := by
  rw [embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer, siteLayer_mul, siteLayer_mul]
  congr 1; ext m
  by_cases h1 : m = j
  · subst h1; simp [Function.update_of_ne hjk]
  · by_cases h2 : m = k
    · subst h2; simp [Function.update_of_ne hjk.symm]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

lemma embedOneSite_mul_same {L : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin L) :
    embedOneSite L A j * embedOneSite L B j = embedOneSite L (A * B) j := by
  rw [embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer, siteLayer_mul]
  congr 1; ext m
  by_cases h : m = j
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma embedOneSite_hermitian {L : ℕ} {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) (j : Fin L) :
    (embedOneSite L A j).IsHermitian := by
  rw [Matrix.IsHermitian, embedOneSite_eq_siteLayer, siteLayer_conjTranspose]
  congr 1; funext m
  by_cases h : m = j
  · subst h; simp only [Function.update_self]; exact hA.eq
  · simp only [Function.update_of_ne h]; exact Matrix.conjTranspose_one

lemma embedOneSite_zero {L : ℕ} (j : Fin L) : embedOneSite L 0 j = 0 := by
  ext s t; simp [embedOneSite]

lemma pauliX_sq : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply]
lemma pauliY_sq : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply]
lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply]
lemma pauliXY_anti : pauliX * pauliY + pauliY * pauliX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY]
lemma pauliXZ_anti : pauliX * pauliZ + pauliZ * pauliX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ]
lemma pauliYZ_anti : pauliY * pauliZ + pauliZ * pauliY = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ]

theorem thm_everyeig (h : ℝ) (L : ℕ) (hL : 3 ≤ L)
    (φ : Config L → ℂ) (hφ : isNormalized φ) (heig : ∃ μ : ℂ, (circuitUh L h).mulVec φ = μ • φ) :
    ‖expectVal φ (embedOneSite L pauliZ ⟨0, by omega⟩)‖ ≤
      Real.sqrt ((1 + |Real.cos (2 * h)|) / (3 + |Real.cos (2 * h)|)) ∧
    Real.sqrt ((1 + |Real.cos (2 * h)|) / (3 + |Real.cos (2 * h)|)) ≤ 1 / Real.sqrt 2 := by
  set κ : ℝ := |Real.cos (2 * h)|
  have hκ_nonneg : 0 ≤ κ := abs_nonneg _
  have hκ_le : κ ≤ 1 := Real.abs_cos_le_one _
  constructor
  · obtain ⟨μ, hμ⟩ := heig
    set j0 : Fin L := ⟨0, by omega⟩
    set jp : Fin L := prevSite L j0
    set jn : Fin L := nextSite L j0
    have hjp_ne : jp ≠ j0 := prevSite_ne_self (by omega) j0
    have hjn_ne : jn ≠ j0 := nextSite_ne_self (by omega) j0
    have hjpn_ne : jp ≠ jn := prevSite_ne_nextSite hL j0
    set X0 := embedOneSite L pauliX j0
    set Y0 := embedOneSite L pauliY j0
    set Z0 := embedOneSite L pauliZ j0
    set E := embedOneSite L pauliZ jp * embedOneSite L pauliZ jn
    have hX0H : X0.IsHermitian := embedOneSite_hermitian (pauliMat_hermitian 1) j0
    have hY0H : Y0.IsHermitian := embedOneSite_hermitian (pauliMat_hermitian 2) j0
    have hZ0H : Z0.IsHermitian := embedOneSite_hermitian (pauliMat_hermitian 3) j0
    have hZpH : (embedOneSite L pauliZ jp).IsHermitian := embedOneSite_hermitian (pauliMat_hermitian 3) jp
    have hZnH : (embedOneSite L pauliZ jn).IsHermitian := embedOneSite_hermitian (pauliMat_hermitian 3) jn
    have hEH : E.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hZnH.eq, hZpH.eq,
        embedOneSite_comm_of_ne _ _ hjpn_ne.symm]
    have hEsq : E * E = 1 := by
      calc E * E = (embedOneSite L pauliZ jp * embedOneSite L pauliZ jp) *
            (embedOneSite L pauliZ jn * embedOneSite L pauliZ jn) := by
            simp only [E, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (embedOneSite L pauliZ jn),
              embedOneSite_comm_of_ne _ _ hjpn_ne.symm, Matrix.mul_assoc]
        _ = 1 := by
            rw [embedOneSite_mul_same, embedOneSite_mul_same, pauliZ_sq,
              embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer]
            simp only [Function.update_eq_self, siteLayer_one, Matrix.mul_one]
    have hEX : E * X0 = X0 * E := by
      simp only [E, X0, Matrix.mul_assoc]
      rw [embedOneSite_comm_of_ne _ _ hjn_ne, ← Matrix.mul_assoc,
        embedOneSite_comm_of_ne _ _ hjp_ne, Matrix.mul_assoc]
    have hEY : E * Y0 = Y0 * E := by
      simp only [E, Y0, Matrix.mul_assoc]
      rw [embedOneSite_comm_of_ne _ _ hjn_ne, ← Matrix.mul_assoc,
        embedOneSite_comm_of_ne _ _ hjp_ne, Matrix.mul_assoc]
    have hEZ : E * Z0 = Z0 * E := by
      simp only [E, Z0, Matrix.mul_assoc]
      rw [embedOneSite_comm_of_ne _ _ hjn_ne, ← Matrix.mul_assoc,
        embedOneSite_comm_of_ne _ _ hjp_ne, Matrix.mul_assoc]
    have hX0sq : X0 * X0 = 1 := by
      rw [embedOneSite_mul_same, pauliX_sq, embedOneSite_eq_siteLayer, Function.update_eq_self, siteLayer_one]
    have hY0sq : Y0 * Y0 = 1 := by
      rw [embedOneSite_mul_same, pauliY_sq, embedOneSite_eq_siteLayer, Function.update_eq_self, siteLayer_one]
    have hZ0sq : Z0 * Z0 = 1 := by
      rw [embedOneSite_mul_same, pauliZ_sq, embedOneSite_eq_siteLayer, Function.update_eq_self, siteLayer_one]
    have hXY : X0 * Y0 + Y0 * X0 = 0 := by
      rw [embedOneSite_mul_same, embedOneSite_mul_same, ← embedOneSite_add, pauliXY_anti, embedOneSite_zero]
    have hXZ : X0 * Z0 + Z0 * X0 = 0 := by
      rw [embedOneSite_mul_same, embedOneSite_mul_same, ← embedOneSite_add, pauliXZ_anti, embedOneSite_zero]
    have hYZ : Y0 * Z0 + Z0 * Y0 = 0 := by
      rw [embedOneSite_mul_same, embedOneSite_mul_same, ← embedOneSite_add, pauliYZ_anti, embedOneSite_zero]
    set a : ℝ := 1 / (3 + κ)
    set B : QubitOp L := (a : ℂ) • (Y0 + Z0)
    set M : QubitOp L := Z0 + (tauUh h B - B)
    have hpinch : expectVal φ M = expectVal φ Z0 :=
      lem_pinch_coboundary (circuitUh_unitary L h) hφ hμ Z0 B
    have htauY : tauUh h Y0 = -Z0 := tauUh_embedOneSite_Y h j0
    have htauZ : tauUh h Z0 =
        -((Real.sin (2 * h) : ℂ) • X0 + (Real.cos (2 * h) : ℂ) • Y0) * E := by
      rw [tauUh_embedOneSite_Z hL h j0]
      simp only [E, X0, Y0, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      rw [embedOneSite_comm_of_ne pauliZ pauliX hjp_ne,
        embedOneSite_comm_of_ne pauliZ pauliY hjp_ne]
      simp only [Matrix.mul_assoc, neg_add, jp, jn]
    have hM_eq : M = ((1 - 2 * a : ℝ) : ℂ) • Z0 + ((-a : ℝ) : ℂ) • Y0 +
        ((-a * Real.sin (2 * h) : ℝ) : ℂ) • (X0 * E) +
        ((-a * Real.cos (2 * h) : ℝ) : ℂ) • (Y0 * E) := by
      simp only [M, B, tauUh_smul, tauUh_add, htauY, htauZ,
        smul_add, smul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.smul_mul, smul_smul,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_ofNat]
      module
    have hMH : M.IsHermitian := by
      rw [hM_eq]
      have hXE : (X0 * E).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hEH.eq, hX0H.eq, hEX]
      have hYE : (Y0 * E).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hEH.eq, hY0H.eq, hEY]
      simp [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        -Complex.ofReal_sin, -Complex.ofReal_cos, Complex.conj_ofReal,
        hZ0H.eq, hY0H.eq, hXE.eq, hYE.eq]
    have hMsq : M * M = (((1 - 2 * a) ^ 2 + 2 * a ^ 2 : ℝ) : ℂ) • (1 : QubitOp L) +
        ((2 * a ^ 2 * Real.cos (2 * h) : ℝ) : ℂ) • E := by
      rw [hM_eq]
      have h_Z_Y : Z0 * Y0 = -(Y0 * Z0) := eq_neg_of_add_eq_zero_right hYZ
      have h_Z_X : Z0 * X0 = -(X0 * Z0) := eq_neg_of_add_eq_zero_right hXZ
      have h_Y_X : Y0 * X0 = -(X0 * Y0) := eq_neg_of_add_eq_zero_right hXY
      have hEXE : X0 * E * (X0 * E) = 1 := by
        calc X0 * E * (X0 * E) = X0 * (E * X0) * E := by simp only [Matrix.mul_assoc]
          _ = (X0 * X0) * (E * E) := by rw [hEX]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hX0sq, hEsq, Matrix.mul_one]
      have hEYE : Y0 * E * (Y0 * E) = 1 := by
        calc Y0 * E * (Y0 * E) = Y0 * (E * Y0) * E := by simp only [Matrix.mul_assoc]
          _ = (Y0 * Y0) * (E * E) := by rw [hEY]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hY0sq, hEsq, Matrix.mul_one]
      have hXE_YE : X0 * E * (Y0 * E) + Y0 * E * (X0 * E) = 0 := by
        have h1 : X0 * E * (Y0 * E) = X0 * Y0 := by
          calc X0 * E * (Y0 * E) = X0 * (E * Y0) * E := by simp only [Matrix.mul_assoc]
            _ = X0 * Y0 * (E * E) := by rw [hEY]; simp only [Matrix.mul_assoc]
            _ = X0 * Y0 := by rw [hEsq, Matrix.mul_one]
        have h2 : Y0 * E * (X0 * E) = Y0 * X0 := by
          calc Y0 * E * (X0 * E) = Y0 * (E * X0) * E := by simp only [Matrix.mul_assoc]
            _ = Y0 * X0 * (E * E) := by rw [hEX]; simp only [Matrix.mul_assoc]
            _ = Y0 * X0 := by rw [hEsq, Matrix.mul_one]
        rw [h1, h2, hXY]
      have hZ_XE : Z0 * (X0 * E) + X0 * E * Z0 = 0 := by
        rw [← Matrix.mul_assoc Z0 X0 E, Matrix.mul_assoc X0 E Z0, hEZ,
          ← Matrix.mul_assoc X0 Z0 E, ← Matrix.add_mul, eq_neg_of_add_eq_zero_right hXZ,
          neg_add_cancel, Matrix.zero_mul]
      have hZ_YE : Z0 * (Y0 * E) + Y0 * E * Z0 = 0 := by
        rw [← Matrix.mul_assoc Z0 Y0 E, Matrix.mul_assoc Y0 E Z0, hEZ,
          ← Matrix.mul_assoc Y0 Z0 E, ← Matrix.add_mul, eq_neg_of_add_eq_zero_right hYZ,
          neg_add_cancel, Matrix.zero_mul]
      have hY_XE : Y0 * (X0 * E) + X0 * E * Y0 = 0 := by
        rw [← Matrix.mul_assoc Y0 X0 E, Matrix.mul_assoc X0 E Y0, hEY,
          ← Matrix.mul_assoc X0 Y0 E, ← Matrix.add_mul, eq_neg_of_add_eq_zero_right hXY,
          neg_add_cancel, Matrix.zero_mul]
      have hY_YE : Y0 * (Y0 * E) = E := by rw [← Matrix.mul_assoc, hY0sq, Matrix.one_mul]
      have hYE_Y : Y0 * E * Y0 = E := by rw [Matrix.mul_assoc, hEY, ← Matrix.mul_assoc, hY0sq, Matrix.one_mul]
      have htrig : Real.sin (2 * h) ^ 2 + Real.cos (2 * h) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      set cZ : ℂ := ((1 - 2 * a : ℝ) : ℂ)
      set cY : ℂ := ((-a : ℝ) : ℂ)
      set cX : ℂ := ((-a * Real.sin (2 * h) : ℝ) : ℂ)
      set cYE : ℂ := ((-a * Real.cos (2 * h) : ℝ) : ℂ)
      have h1 : (cZ • Z0 + cY • Y0 + cX • (X0 * E) + cYE • (Y0 * E)) *
          (cZ • Z0 + cY • Y0 + cX • (X0 * E) + cYE • (Y0 * E)) =
          (cZ * cZ + cY * cY + cX * cX + cYE * cYE) • (1 : QubitOp L) +
          (2 * cY * cYE) • E := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          hZ0sq, hY0sq, hEXE, hEYE, hY_YE, hYE_Y, h_Z_Y, smul_neg]
        have hZ_XE' : Z0 * (X0 * E) = -(X0 * E * Z0) := eq_neg_of_add_eq_zero_left hZ_XE
        have hZ_YE' : Z0 * (Y0 * E) = -(Y0 * E * Z0) := eq_neg_of_add_eq_zero_left hZ_YE
        have hY_XE' : Y0 * (X0 * E) = -(X0 * E * Y0) := eq_neg_of_add_eq_zero_left hY_XE
        have hXE_YE' : X0 * E * (Y0 * E) = -(Y0 * E * (X0 * E)) := eq_neg_of_add_eq_zero_left hXE_YE
        rw [hZ_XE', hZ_YE', hY_XE', hXE_YE']
        simp only [smul_neg]
        module
      rw [h1]
      have hc1 : cZ * cZ + cY * cY + cX * cX + cYE * cYE = (((1 - 2 * a) ^ 2 + 2 * a ^ 2 : ℝ) : ℂ) := by
        simp only [cZ, cY, cX, cYE]; norm_cast; nlinarith [htrig]
      have hc2 : 2 * cY * cYE = ((2 * a ^ 2 * Real.cos (2 * h) : ℝ) : ℂ) := by
        simp only [cY, cYE]; norm_cast; ring
      rw [hc1, hc2]
    have hE_norm : ‖expectVal φ E‖ ≤ 1 :=
      expectVal_le_opNorm hφ (opNormLe_of_hermitian_sq zero_le_one hEH (by simpa using hEsq))
    have hM_normSq : vecNormSq (M.mulVec φ) ≤ (1 + κ) / (3 + κ) := by
      have h1 : innerProd (M.mulVec φ) (M.mulVec φ) = expectVal φ (M * M) := by
        rw [innerProd_conjTranspose_left, hMH.eq, Matrix.mulVec_mulVec]; rfl
      rw [innerProd_self_eq_vecNormSq, hMsq, expectVal_add, expectVal_smul, expectVal_smul,
        expectVal_one hφ, mul_one] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      have hE_abs : |(expectVal φ E).re| ≤ 1 := le_trans (Complex.abs_re_le_norm _) hE_norm
      have hbound : ((1 - 2 * a) ^ 2 + 2 * a ^ 2) + 2 * a ^ 2 * Real.cos (2 * h) * (expectVal φ E).re ≤
          (1 - 2 * a) ^ 2 + 2 * a ^ 2 * (1 + κ) := by
        have hmul : Real.cos (2 * h) * (expectVal φ E).re ≤ κ := by
          calc Real.cos (2 * h) * (expectVal φ E).re
              ≤ |Real.cos (2 * h) * (expectVal φ E).re| := le_abs_self _
            _ = κ * |(expectVal φ E).re| := abs_mul _ _
            _ ≤ κ * 1 := mul_le_mul_of_nonneg_left hE_abs hκ_nonneg
            _ = κ := mul_one _
        nlinarith [sq_nonneg a]
      have hval : (1 - 2 * a) ^ 2 + 2 * a ^ 2 * (1 + κ) = (1 + κ) / (3 + κ) := by
        have hden : 3 + κ ≠ 0 := by linarith
        simp only [a]; field_simp [hden]; ring
      linarith
    have hcs : ‖expectVal φ M‖ ^ 2 ≤ (1 + κ) / (3 + κ) := by
      have h1 := cauchy_schwarz_innerProd φ (M.mulVec φ)
      rw [hφ, one_mul] at h1
      exact le_trans h1 hM_normSq
    rw [hpinch] at hcs
    calc ‖expectVal φ Z0‖
        = Real.sqrt (‖expectVal φ Z0‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((1 + κ) / (3 + κ)) := Real.sqrt_le_sqrt hcs
  · have hle : (1 + κ) / (3 + κ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc Real.sqrt ((1 + κ) / (3 + κ))
        ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hle
      _ = 1 / Real.sqrt 2 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

/-! ## 4. Light-Cone Ray Thermalization (`thm:rays`, finite rings) -/

/-- Light-cone shift automorphism `R(A) = Sᴴ Uᴴ A U S`. -/
noncomputable def rayOp {L : ℕ} (h : ℝ) (A : QubitOp L) : QubitOp L :=
  (shiftOp L)ᴴ * tauUh h A * shiftOp L

lemma rayOp_mul {L : ℕ} (h : ℝ) (A B : QubitOp L) :
    rayOp h (A * B) = rayOp h A * rayOp h B := by
  unfold rayOp; rw [tauUh_mul]
  calc (shiftOp L)ᴴ * (tauUh h A * tauUh h B) * shiftOp L
      = (shiftOp L)ᴴ * tauUh h A * (shiftOp L * (shiftOp L)ᴴ) * tauUh h B * shiftOp L := by
          rw [shiftOp_mul_conjTranspose, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = ((shiftOp L)ᴴ * tauUh h A * shiftOp L) * ((shiftOp L)ᴴ * tauUh h B * shiftOp L) := by
          simp only [Matrix.mul_assoc]

lemma rayOp_add {L : ℕ} (h : ℝ) (A B : QubitOp L) :
    rayOp h (A + B) = rayOp h A + rayOp h B := by
  simp [rayOp, tauUh_add, Matrix.mul_add, Matrix.add_mul]

lemma rayOp_hermitian {L : ℕ} (h : ℝ) {A : QubitOp L} (hA : A.IsHermitian) :
    (rayOp h A).IsHermitian := by
  unfold rayOp tauUh; rw [Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

lemma rayOp_sq {L : ℕ} (h : ℝ) {A : QubitOp L} (hA : A * A = 1) :
    rayOp h A * rayOp h A = 1 := by
  rw [← rayOp_mul, hA]; unfold rayOp; rw [tauUh_one, Matrix.mul_one, shiftOp_unitary]


end StrongETHCircuits
