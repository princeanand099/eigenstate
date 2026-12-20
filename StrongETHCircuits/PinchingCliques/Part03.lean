import ChallengeDefs
import StrongETHCircuits.PinchingCliques.Part02

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits
lemma rayOp_comm_shift {L : ℕ} (h : ℝ) (X : QubitOp L) :
    rayOp h ((shiftOp L)ᴴ * X * shiftOp L) = (shiftOp L)ᴴ * rayOp h X * shiftOp L := by
  have hSU := circuitUh_comm_shiftOp L h
  have hSU' : (circuitUh L h)ᴴ * (shiftOp L)ᴴ = (shiftOp L)ᴴ * (circuitUh L h)ᴴ := by
    have := congrArg Matrix.conjTranspose hSU
    simpa [Matrix.conjTranspose_mul] using this.symm
  unfold rayOp tauUh
  calc (shiftOp L)ᴴ * ((circuitUh L h)ᴴ * ((shiftOp L)ᴴ * X * shiftOp L) * circuitUh L h) * shiftOp L
      = (shiftOp L)ᴴ * (((circuitUh L h)ᴴ * (shiftOp L)ᴴ) * X * (shiftOp L * circuitUh L h)) * shiftOp L := by
          simp only [Matrix.mul_assoc]
    _ = (shiftOp L)ᴴ * (((shiftOp L)ᴴ * (circuitUh L h)ᴴ) * X * (circuitUh L h * shiftOp L)) * shiftOp L := by
          rw [hSU', ← hSU]
    _ = (shiftOp L)ᴴ * ((shiftOp L)ᴴ * ((circuitUh L h)ᴴ * X * circuitUh L h) * shiftOp L) * shiftOp L := by
          simp only [Matrix.mul_assoc]

lemma rayOp_iter_comm_shift {L : ℕ} (h : ℝ) (n : ℕ) (X : QubitOp L) :
    (rayOp h)^[n] ((shiftOp L)ᴴ * X * shiftOp L) = (shiftOp L)ᴴ * (rayOp h)^[n] X * shiftOp L := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, rayOp_comm_shift, ih, ← Function.iterate_succ_apply]

lemma expectVal_rayOp {L : ℕ} (h : ℝ) {φ : Config L → ℂ} (hφ : isJointEigenvec (circuitUh L h) (shiftOp L) φ)
    (A : QubitOp L) :
    expectVal φ (rayOp h A) = expectVal φ A := by
  obtain ⟨hnorm, ⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := hφ
  have h1 : expectVal φ (rayOp h A) = expectVal φ (tauUh h A) := by
    have := lem_pinch_coboundary (shiftOp_unitary L) hnorm hν (tauUh h A) (tauUh h A)
    simpa [rayOp] using this
  have h2 : expectVal φ (tauUh h A) = expectVal φ A := by
    have := lem_pinch_coboundary (circuitUh_unitary L h) hnorm hμ A A
    simpa [tauUh] using this
  rw [h1, h2]

lemma expectVal_rayOp_iter {L : ℕ} (h : ℝ) {φ : Config L → ℂ}
    (hφ : isJointEigenvec (circuitUh L h) (shiftOp L) φ) (A : QubitOp L) (k : ℕ) :
    expectVal φ ((rayOp h)^[k] A) = expectVal φ A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, expectVal_rayOp h hφ]

lemma rayOp_iter_hermitian {L : ℕ} (h : ℝ) {A : QubitOp L} (hA : A.IsHermitian) (k : ℕ) :
    ((rayOp h)^[k] A).IsHermitian := by
  induction k generalizing A with
  | zero => exact hA
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (rayOp_hermitian h hA)

lemma rayOp_iter_sq {L : ℕ} (h : ℝ) {A : QubitOp L} (hA : A * A = 1) (k : ℕ) :
    (rayOp h)^[k] A * (rayOp h)^[k] A = 1 := by
  induction k generalizing A with
  | zero => exact hA
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (rayOp_sq h hA)

lemma rayOp_iter_anticomm {L : ℕ} (h : ℝ) {A B : QubitOp L} (hAB : A * B + B * A = 0) (k : ℕ) :
    (rayOp h)^[k] A * (rayOp h)^[k] B + (rayOp h)^[k] B * (rayOp h)^[k] A = 0 := by
  induction k generalizing A B with
  | zero => exact hAB
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      apply ih
      rw [← rayOp_mul, ← rayOp_mul, ← rayOp_add, hAB]
      simp [rayOp, tauUh]

/-- Map an integer site offset `k` to `Fin L`. -/
def modSite (L : ℕ) (hL : 0 < L) (k : ℤ) : Fin L :=
  ⟨(k.emod (L : ℤ)).toNat, by
    have h1 : 0 ≤ k.emod (L : ℤ) := Int.emod_nonneg k (by omega)
    have h2 : k.emod (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos k (by omega)
    omega⟩

lemma nextSite_modSite (L : ℕ) (hL : 0 < L) (k : ℤ) :
    nextSite L (modSite L hL k) = modSite L hL (k + 1) := by
  ext; simp only [nextSite, modSite]
  have h1 : 0 ≤ k.emod (L : ℤ) := Int.emod_nonneg k (by omega)
  have hcast : (((((k.emod (L : ℤ)).toNat + 1) % L : ℕ) : ℤ)) = (k + 1).emod (L : ℤ) := by
    rw [Int.natCast_emod, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg h1]
    change (k % (L : ℤ) + 1) % (L : ℤ) = (k + 1) % (L : ℤ)
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have h3 : 0 ≤ (k + 1).emod (L : ℤ) := Int.emod_nonneg (k + 1) (by omega)
  omega

lemma prevSite_modSite (L : ℕ) (hL : 0 < L) (k : ℤ) :
    prevSite L (modSite L hL k) = modSite L hL (k - 1) := by
  ext; simp only [prevSite, modSite]
  have h1 : 0 ≤ k.emod (L : ℤ) := Int.emod_nonneg k (by omega)
  have h2 : k.emod (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos k (by omega)
  have hcast : (((((k.emod (L : ℤ)).toNat + L - 1) % L : ℕ) : ℤ)) = (k - 1).emod (L : ℤ) := by
    rw [Int.natCast_emod]
    have hnat : (((k.emod (L : ℤ)).toNat + L - 1 : ℕ) : ℤ) = k.emod (L : ℤ) + (L : ℤ) - 1 := by omega
    rw [hnat]
    exact (by
      rw [show k % (L : ℤ) + (L : ℤ) - 1 = (k % (L : ℤ) - 1) + (L : ℤ) by ring,
        Int.add_emod_right, Int.sub_emod, Int.emod_emod, ← Int.sub_emod] :
      (k % (L : ℤ) + (L : ℤ) - 1) % (L : ℤ) = (k - 1) % (L : ℤ))
  have h3 : 0 ≤ (k - 1).emod (L : ℤ) := Int.emod_nonneg (k - 1) (by omega)
  omega

lemma modSite_injective_on_range {L : ℕ} (hL : 0 < L) {a b : ℤ} (hwidth : b - a < (L : ℤ))
    {x y : ℤ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : a ≤ y) (hy2 : y ≤ b)
    (heq : modSite L hL x = modSite L hL y) : x = y := by
  have hv := congrArg Fin.val heq
  simp only [modSite] at hv
  have h1 : 0 ≤ x.emod (L : ℤ) := Int.emod_nonneg x (by omega)
  have h2 : 0 ≤ y.emod (L : ℤ) := Int.emod_nonneg y (by omega)
  have he : x.emod (L : ℤ) = y.emod (L : ℤ) := by omega
  have hdvd : (L : ℤ) ∣ x - y :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  obtain ⟨k, hk⟩ := hdvd
  have hbd : -(L : ℤ) < x - y ∧ x - y < (L : ℤ) := by omega
  rw [hk] at hbd
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

/-- Product of single-site Pauli embeddings over `a, a+1, ..., a+n-1` (avoids `CommMonoid`). -/
def siteRangeProd (L : ℕ) (hL : 0 < L) (p : RingPauli L) (a : ℤ) : ℕ → QubitOp L
  | 0 => 1
  | n + 1 =>
      embedOneSite L (pauliMat (p (modSite L hL a))) (modSite L hL a) *
      siteRangeProd L hL p (a + 1) n

lemma siteRangeProd_eq_siteLayer {L : ℕ} (hL : 0 < L) (p : RingPauli L) (a : ℤ) :
    ∀ n : ℕ, (n : ℤ) ≤ (L : ℤ) →
    siteRangeProd L hL p a n =
    siteLayer L (fun j => by classical exact if ∃ k : ℤ, a ≤ k ∧ k < a + (n : ℤ) ∧ j = modSite L hL k then pauliMat (p j) else 1)
  | 0, _ => by
      classical
      simp only [siteRangeProd]
      rw [← siteLayer_one]; congr 1; funext j
      have : ¬ ∃ k : ℤ, a ≤ k ∧ k < a + ((0 : ℕ) : ℤ) ∧ j = modSite L hL k := by rintro ⟨k, h1, h2, _⟩; omega
      rw [ite_eq_right this]
  | n + 1, hn => by
      classical
      simp only [siteRangeProd]
      rw [siteRangeProd_eq_siteLayer hL p (a + 1) n (by omega),
        embedOneSite_eq_siteLayer, siteLayer_mul]
      congr 1; funext j
      by_cases hja : j = modSite L hL a
      · subst hja
        have hnot : ¬ ∃ k : ℤ, a + 1 ≤ k ∧ k < a + 1 + (n : ℤ) ∧ modSite L hL a = modSite L hL k := by
          rintro ⟨k, hk1, hk2, heq⟩
          have := modSite_injective_on_range hL (by omega : a + (n : ℤ) - a < (L : ℤ))
            (by omega) (by omega) (by omega) (by omega) heq
          omega
        have hhas : ∃ k : ℤ, a ≤ k ∧ k < a + ((n + 1 : ℕ) : ℤ) ∧ modSite L hL a = modSite L hL k :=
          ⟨a, le_refl _, by omega, rfl⟩
        rw [Function.update_self, ite_eq_right hnot, ite_eq_left hhas, mul_one]
      · have hiff : (∃ k : ℤ, a + 1 ≤ k ∧ k < a + 1 + (n : ℤ) ∧ j = modSite L hL k) ↔
            (∃ k : ℤ, a ≤ k ∧ k < a + ((n + 1 : ℕ) : ℤ) ∧ j = modSite L hL k) := by
          constructor
          · rintro ⟨k, hk1, hk2, heq⟩; exact ⟨k, by omega, by omega, heq⟩
          · rintro ⟨k, hk1, hk2, heq⟩
            by_cases hka : k = a
            · subst hka; exact absurd heq hja
            · exact ⟨k, by omega, by omega, heq⟩
        rw [Function.update_of_ne hja, one_mul]
        by_cases hcond : ∃ k : ℤ, a + 1 ≤ k ∧ k < a + 1 + (n : ℤ) ∧ j = modSite L hL k
        · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
        · rw [ite_eq_right hcond, ite_eq_right (fun hh => hcond (hiff.mpr hh))]

/-- Pauli string supported in `[a, b] mod L` with `Z` at `b` and in-plane (`X`/`Y`) at `b-1`. -/
def RightEdgeCond (L : ℕ) (hL : 0 < L) (a b : ℤ) (p : RingPauli L) : Prop :=
  (∀ j : Fin L, (∀ k : ℤ, a ≤ k → k ≤ b → j ≠ modSite L hL k) → p j = 0) ∧
  p (modSite L hL b) = 3 ∧
  (p (modSite L hL (b - 1)) = 1 ∨ p (modSite L hL (b - 1)) = 2)

/-- `O` is a finite `ℂ`-linear combination of Pauli strings satisfying `P`. -/
def InPauliSpan (L : ℕ) (P : RingPauli L → Prop) (O : QubitOp L) : Prop :=
  ∃ (s : Finset (RingPauli L)) (c : RingPauli L → ℂ),
    O = ∑ p ∈ s, c p • ringPauliOp p ∧ ∀ p ∈ s, P p

lemma InPauliSpan.zero {L : ℕ} (P : RingPauli L → Prop) : InPauliSpan L P 0 :=
  ⟨∅, fun _ => 0, by simp, by simp⟩

lemma InPauliSpan.single {L : ℕ} {P : RingPauli L → Prop} {p : RingPauli L} (hp : P p) :
    InPauliSpan L P (ringPauliOp p) :=
  ⟨{p}, fun _ => 1, by simp, by simpa using hp⟩

lemma InPauliSpan.smul {L : ℕ} {P : RingPauli L → Prop} (c : ℂ) {O : QubitOp L}
    (hO : InPauliSpan L P O) : InPauliSpan L P (c • O) := by
  obtain ⟨s, f, rfl, hf⟩ := hO
  exact ⟨s, fun p => c * f p, by rw [Finset.smul_sum]; simp [smul_smul], hf⟩

lemma InPauliSpan.neg {L : ℕ} {P : RingPauli L → Prop} {O : QubitOp L}
    (hO : InPauliSpan L P O) : InPauliSpan L P (-O) := by
  simpa using hO.smul (-1)

lemma InPauliSpan.add {L : ℕ} {P : RingPauli L → Prop} {O₁ O₂ : QubitOp L}
    (h₁ : InPauliSpan L P O₁) (h₂ : InPauliSpan L P O₂) : InPauliSpan L P (O₁ + O₂) := by
  classical
  obtain ⟨s₁, f₁, rfl, hf₁⟩ := h₁
  obtain ⟨s₂, f₂, rfl, hf₂⟩ := h₂
  refine ⟨s₁ ∪ s₂, fun p => (if p ∈ s₁ then f₁ p else 0) + (if p ∈ s₂ then f₂ p else 0), ?_, ?_⟩
  · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    congr 1
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hf₁ p h
    · exact hf₂ p h

lemma InPauliSpan.sub {L : ℕ} {P : RingPauli L → Prop} {O₁ O₂ : QubitOp L}
    (h₁ : InPauliSpan L P O₁) (h₂ : InPauliSpan L P O₂) : InPauliSpan L P (O₁ - O₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

lemma InPauliSpan.mul {L : ℕ} {P₁ P₂ P : RingPauli L → Prop} {O₁ O₂ : QubitOp L}
    (h₁ : InPauliSpan L P₁ O₁) (h₂ : InPauliSpan L P₂ O₂)
    (hmul : ∀ p q, P₁ p → P₂ q → P (fun j => pauliMulIdx (p j) (q j))) :
    InPauliSpan L P (O₁ * O₂) := by
  obtain ⟨s₁, f₁, rfl, hf₁⟩ := h₁
  obtain ⟨s₂, f₂, rfl, hf₂⟩ := h₂
  rw [Finset.sum_mul]
  induction s₁ using Finset.cons_induction with
  | empty => exact InPauliSpan.zero P
  | cons p s₁ hp ih =>
      rw [Finset.sum_cons]
      apply InPauliSpan.add
      · rw [Finset.mul_sum]
        have hinner : ∀ (t : Finset (RingPauli L)), (∀ r ∈ t, P₂ r) →
            InPauliSpan L P (∑ q ∈ t, f₁ p • ringPauliOp p * (f₂ q • ringPauliOp q)) := by
          intro t
          induction t using Finset.cons_induction with
          | empty => intro _; exact InPauliSpan.zero P
          | cons q t hq ih2 =>
              intro ht
              rw [Finset.sum_cons]
              apply InPauliSpan.add
              · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ringPauliOp_mul, smul_smul]
                exact (InPauliSpan.single (hmul p q (hf₁ p (Finset.mem_cons_self _ _))
                  (ht q (Finset.mem_cons_self _ _)))).smul _
              · exact ih2 (fun r hr => ht r (Finset.mem_cons_of_mem hr))
        exact hinner s₂ hf₂
      · exact ih (fun r hr => hf₁ r (Finset.mem_cons_of_mem hr))

lemma InPauliSpan.mono {L : ℕ} {P₁ P₂ : RingPauli L → Prop} {O : QubitOp L}
    (hO : InPauliSpan L P₁ O) (himpl : ∀ p, P₁ p → P₂ p) : InPauliSpan L P₂ O := by
  obtain ⟨s, c, rfl, hs⟩ := hO
  exact ⟨s, c, rfl, fun p hp => himpl p (hs p hp)⟩

lemma InPauliSpan.shift {L : ℕ} {hL : 0 < L} {a b : ℤ} {O : QubitOp L}
    (hO : InPauliSpan L (RightEdgeCond L hL a b) O) :
    InPauliSpan L (RightEdgeCond L hL (a - 1) (b - 1)) ((shiftOp L)ᴴ * O * shiftOp L) := by
  obtain ⟨s, c, rfl, hs⟩ := hO
  rw [Finset.mul_sum, Finset.sum_mul]
  induction s using Finset.cons_induction with
  | empty => exact InPauliSpan.zero _
  | cons p s hp ih =>
      rw [Finset.sum_cons]
      apply InPauliSpan.add
      · rw [Matrix.mul_smul, Matrix.smul_mul, shiftOp_conj_ringPauliOp]
        apply InPauliSpan.smul
        apply InPauliSpan.single
        have ⟨hsupp, hz, hin⟩ := hs p (Finset.mem_cons_self _ _)
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          apply hsupp (nextSite L j)
          intro k hk1 hk2 heq
          apply hj (k - 1) (by omega) (by omega)
          have := congrArg (prevSite L) heq
          rw [prevSite_nextSite, prevSite_modSite] at this
          exact this
        · dsimp only; rw [nextSite_modSite, show b - 1 + 1 = b by ring]; exact hz
        · dsimp only; rw [nextSite_modSite, show b - 1 - 1 + 1 = b - 1 by ring]; exact hin
      · exact ih (fun r hr => hs r (Finset.mem_cons_of_mem hr))

lemma InPauliSpan.tauUh_step {L : ℕ} (hL : 3 ≤ L) (h : ℝ) {a b : ℤ}
    (hab : a ≤ b - 1) (hwidth : b - a + 2 < (L : ℤ))
    {O : QubitOp L} (hO : InPauliSpan L (RightEdgeCond L (by omega) a b) O) :
    InPauliSpan L (RightEdgeCond L (by omega) (a - 1) (b + 1)) (tauUh h O) := by
  have hLpos : 0 < L := by omega
  let Supp (x y : ℤ) (p : RingPauli L) : Prop :=
    ∀ j : Fin L, (∀ k : ℤ, x ≤ k → k ≤ y → j ≠ modSite L hLpos k) → p j = 0
  have htau_single : ∀ (k : ℤ) (q : Fin 4), q ≠ 0 →
      InPauliSpan L (Supp (k - 1) (k + 1)) (tauUh h (embedOneSite L (pauliMat q) (modSite L hLpos k))) := by
    intro k q hq
    have hterm_gen : ∀ (r : Fin 4),
        InPauliSpan L (Supp (k - 1) (k + 1))
          (embedOneSite L pauliZ (modSite L hLpos (k - 1)) *
           embedOneSite L (pauliMat r) (modSite L hLpos k) *
           embedOneSite L pauliZ (modSite L hLpos (k + 1))) := by
      intro r
      have hs : ∀ (x : ℤ) (rx : Fin 4), k - 1 ≤ x → x ≤ k + 1 →
          InPauliSpan L (Supp (k - 1) (k + 1)) (embedOneSite L (pauliMat rx) (modSite L hLpos x)) := by
        intro x rx hx1 hx2
        rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
        intro j hj; simp [Function.update_of_ne (hj x hx1 hx2)]
      exact ((hs (k - 1) 3 (by omega) (by omega)).mul (P := Supp (k - 1) (k + 1)) (hs k r (by omega) (by omega))
        (fun p q hp hq j hj => by dsimp only; rw [hp j hj, hq j hj]; rfl)).mul (P := Supp (k - 1) (k + 1))
        (hs (k + 1) 3 (by omega) (by omega))
        (fun p q hp hq j hj => by dsimp only; rw [hp j hj, hq j hj]; rfl)
    fin_cases q
    · exact absurd rfl hq
    · dsimp only
      change InPauliSpan L (Supp (k - 1) (k + 1)) (tauUh h (embedOneSite L pauliX (modSite L hLpos k)))
      rw [tauUh_embedOneSite_X hL h (modSite L hLpos k),
        prevSite_modSite, nextSite_modSite]
      apply InPauliSpan.neg
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      exact ((hterm_gen 1).smul _).sub ((hterm_gen 2).smul _)
    · dsimp only
      change InPauliSpan L (Supp (k - 1) (k + 1)) (tauUh h (embedOneSite L pauliY (modSite L hLpos k)))
      rw [tauUh_embedOneSite_Y h (modSite L hLpos k)]
      apply InPauliSpan.neg
      rw [show pauliZ = pauliMat 3 from rfl, embedOneSite_pauli_eq_ringPauliOp]
      apply InPauliSpan.single
      intro j hj; simp [Function.update_of_ne (hj k (by omega) (by omega))]
    · dsimp only
      change InPauliSpan L (Supp (k - 1) (k + 1)) (tauUh h (embedOneSite L pauliZ (modSite L hLpos k)))
      rw [tauUh_embedOneSite_Z hL h (modSite L hLpos k),
        prevSite_modSite, nextSite_modSite]
      apply InPauliSpan.neg
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      exact ((hterm_gen 1).smul _).add ((hterm_gen 2).smul _)
  obtain ⟨s, c, rfl, hs⟩ := hO
  rw [tauUh_sum]
  induction s using Finset.cons_induction with
  | empty => exact InPauliSpan.zero _
  | cons p s hp ih =>
      rw [Finset.sum_cons]
      apply InPauliSpan.add
      · rw [tauUh_smul]; apply InPauliSpan.smul
        have ⟨hsupp, hzb, hinb⟩ := hs p (Finset.mem_cons_self _ _)
        let mb := modSite L hLpos b
        let mb1 := modSite L hLpos (b - 1)
        let mbp := modSite L hLpos (b + 1)
        have hne_b_b1 : mb ≠ mb1 := fun heq => by
          have := modSite_injective_on_range hLpos (by omega : b + 1 - (a - 1) < (L : ℤ))
            (by omega) (by omega) (by omega) (by omega) heq; omega
        have hne_bp_b : mbp ≠ mb := fun heq => by
          have := modSite_injective_on_range hLpos (by omega : b + 1 - (a - 1) < (L : ℤ))
            (by omega) (by omega) (by omega) (by omega) heq; omega
        have hne_bp_b1 : mbp ≠ mb1 := fun heq => by
          have := modSite_injective_on_range hLpos (by omega : b + 1 - (a - 1) < (L : ℤ))
            (by omega) (by omega) (by omega) (by omega) heq; omega
        let P_low (q : RingPauli L) : Prop := Supp (a - 1) (b - 1) q
        let P_mid (q : RingPauli L) : Prop := Supp (a - 1) b q ∧ (q mb = 0 ∨ q mb = 3)
        let P_z (q : RingPauli L) : Prop :=
          Supp (b - 1) (b + 1) q ∧ q mbp = 3 ∧ (q mb = 1 ∨ q mb = 2)
        let p0 : RingPauli L := Function.update (Function.update p mb 0) mb1 0
        have hp_low : InPauliSpan L P_low (tauUh h (ringPauliOp p0)) := by
          have h0_supp : ∀ j : Fin L, (¬ ∃ k : ℤ, a ≤ k ∧ k < a + ((b - 1 - a).toNat : ℤ) ∧ j = modSite L hLpos k) → p0 j = 0 := by
            intro j hj
            by_cases hjb : j = mb
            · subst hjb; simp [p0, Function.update_of_ne hne_b_b1]
            · by_cases hjb1 : j = mb1
              · subst hjb1; simp [p0]
              · simp only [p0, Function.update_of_ne hjb1, Function.update_of_ne hjb]
                apply hsupp; intro k hk1 hk2 heq
                by_cases hkb : k = b
                · subst hkb; exact hjb heq
                · by_cases hkb1 : k = b - 1
                  · subst hkb1; exact hjb1 heq
                  · exact hj ⟨k, hk1, by omega, heq⟩
          have hprod_eq : ringPauliOp p0 = siteRangeProd L hLpos p0 a (b - 1 - a).toNat := by
            rw [siteRangeProd_eq_siteLayer hLpos p0 a (b - 1 - a).toNat (by omega)]
            unfold ringPauliOp; congr 1; funext j
            by_cases hmem : ∃ k : ℤ, a ≤ k ∧ k < a + ((b - 1 - a).toNat : ℤ) ∧ j = modSite L hLpos k
            · rw [ite_eq_left hmem]
            · rw [ite_eq_right hmem, h0_supp j hmem]
              ext r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> simp [pauliMat, pauliI]
          rw [hprod_eq]
          have hfold : ∀ (n : ℕ) (x : ℤ), a ≤ x → x + (n : ℤ) ≤ b - 1 →
              InPauliSpan L P_low (tauUh h (siteRangeProd L hLpos p0 x n)) := by
            intro n
            induction n with
            | zero =>
                intro x _ _
                simp only [siteRangeProd]
                have hzero_op : ringPauliOp (fun _ : Fin L => (0 : Fin 4)) = 1 := ringPauliOp_zero
                rw [tauUh_one, ← hzero_op]
                exact InPauliSpan.single (P := P_low) (fun _ _ => rfl)
            | succ n iht =>
                intro x hx1 hx2
                simp only [siteRangeProd, tauUh_mul]
                have hsingle : InPauliSpan L P_low (tauUh h (embedOneSite L (pauliMat (p0 (modSite L hLpos x))) (modSite L hLpos x))) := by
                  by_cases hk0 : p0 (modSite L hLpos x) = 0
                  · rw [hk0, embedOneSite_pauli_eq_ringPauliOp]
                    have hzero : Function.update (fun _ : Fin L => (0 : Fin 4)) (modSite L hLpos x) 0 = fun _ => 0 := by
                      ext m; by_cases hm : m = modSite L hLpos x <;> simp [hm]
                    rw [hzero, ringPauliOp_zero, tauUh_one, ← ringPauliOp_zero]
                    exact InPauliSpan.single (P := P_low) (fun _ _ => rfl)
                  · exact (htau_single x _ hk0).mono fun q hq j hj =>
                      hq j (fun y hy1 hy2 => hj y (by omega) (by omega))
                exact hsingle.mul (iht (x + 1) (by omega) (by omega))
                  (fun q₁ q₂ h1 h2 j hj => by dsimp only; rw [h1 j hj, h2 j hj]; rfl)
          exact hfold (b - 1 - a).toNat a (le_refl _) (by omega)
        have hp_mid : InPauliSpan L P_mid (tauUh h (embedOneSite L (pauliMat (p mb1)) mb1)) := by
          rcases hinb with hX | hY
          · rw [hX, show pauliMat 1 = pauliX from rfl, tauUh_embedOneSite_X hL h mb1]
            simp only [mb1, prevSite_modSite, nextSite_modSite, show b - 1 + 1 = b by ring]
            apply InPauliSpan.neg
            have hterm : ∀ (r : Fin 4),
                InPauliSpan L P_mid
                  (embedOneSite L pauliZ (modSite L hLpos (b - 1 - 1)) *
                   embedOneSite L (pauliMat r) (modSite L hLpos (b - 1)) *
                   embedOneSite L pauliZ mb) := by
              intro r
              have h1 : InPauliSpan L (fun q => Supp (a - 1) b q ∧ q mb = 0)
                  (embedOneSite L (pauliMat 3) (modSite L hLpos (b - 1 - 1))) := by
                rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
                refine ⟨fun j hj => by simp [Function.update_of_ne (hj (b - 1 - 1) (by omega) (by omega))], ?_⟩
                have hne : mb ≠ modSite L hLpos (b - 1 - 1) := fun heq => by
                  have := modSite_injective_on_range hLpos (by omega : b + 1 - (a - 1) < (L : ℤ))
                    (by omega) (by omega) (by omega) (by omega) heq; omega
                simp [Function.update_of_ne hne]
              have h2 : InPauliSpan L (fun q => Supp (a - 1) b q ∧ q mb = 0)
                  (embedOneSite L (pauliMat r) (modSite L hLpos (b - 1))) := by
                rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
                exact ⟨fun j hj => by rw [Function.update_of_ne (hj (b - 1) (by omega) (by omega))],
                  by rw [Function.update_of_ne hne_b_b1]⟩
              have h3 : InPauliSpan L (fun q => Supp (a - 1) b q ∧ q mb = 3)
                  (embedOneSite L (pauliMat 3) mb) := by
                rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
                exact ⟨fun j hj => by rw [Function.update_of_ne (hj b (by omega) (by omega))], by simp⟩
              have h12 : InPauliSpan L (fun q => Supp (a - 1) b q ∧ q mb = 0)
                  (embedOneSite L (pauliMat 3) (modSite L hLpos (b - 1 - 1)) *
                   embedOneSite L (pauliMat r) (modSite L hLpos (b - 1))) :=
                h1.mul h2 (fun q₁ q₂ h1 h2 =>
                  ⟨fun j hj => by dsimp only; rw [h1.1 j hj, h2.1 j hj]; rfl,
                   by dsimp only; rw [h1.2, h2.2]; rfl⟩)
              exact h12.mul h3 (fun q₁ q₂ h1 h2 =>
                ⟨fun j hj => by dsimp only; rw [h1.1 j hj, h2.1 j hj]; rfl,
                 Or.inr (by dsimp only; rw [h1.2, h2.2]; rfl)⟩)
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
            exact ((hterm 1).smul _).sub ((hterm 2).smul _)
          · rw [hY, show pauliMat 2 = pauliY from rfl, tauUh_embedOneSite_Y h mb1]
            apply InPauliSpan.neg
            rw [show pauliZ = pauliMat 3 from rfl, embedOneSite_pauli_eq_ringPauliOp]
            apply InPauliSpan.single
            exact ⟨fun j hj => by rw [Function.update_of_ne (hj (b - 1) (by omega) (by omega))],
              Or.inl (by simp [Function.update_of_ne hne_b_b1])⟩
        have hp_z : InPauliSpan L P_z (tauUh h (embedOneSite L (pauliMat (p mb)) mb)) := by
          rw [hzb, show pauliMat 3 = pauliZ from rfl, tauUh_embedOneSite_Z hL h mb]
          simp only [mb, prevSite_modSite, nextSite_modSite]
          apply InPauliSpan.neg
          have hterm : ∀ (r : Fin 4), r = 1 ∨ r = 2 →
              InPauliSpan L P_z
                (embedOneSite L pauliZ mb1 *
                 embedOneSite L (pauliMat r) mb *
                 embedOneSite L pauliZ mbp) := by
            intro r hr
            have h1 : InPauliSpan L (fun q => Supp (b - 1) (b + 1) q ∧ q mbp = 0 ∧ q mb = 0)
                (embedOneSite L (pauliMat 3) mb1) := by
              rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
              exact ⟨fun j hj => by rw [Function.update_of_ne (hj (b - 1) (by omega) (by omega))],
                by simp [Function.update_of_ne hne_bp_b1], by simp [Function.update_of_ne hne_b_b1]⟩
            have h2 : InPauliSpan L (fun q => Supp (b - 1) (b + 1) q ∧ q mbp = 0 ∧ (q mb = 1 ∨ q mb = 2))
                (embedOneSite L (pauliMat r) mb) := by
              rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
              exact ⟨fun j hj => by rw [Function.update_of_ne (hj b (by omega) (by omega))],
                by simp [Function.update_of_ne hne_bp_b], by simpa using hr⟩
            have h3 : InPauliSpan L (fun q => Supp (b - 1) (b + 1) q ∧ q mbp = 3 ∧ q mb = 0)
                (embedOneSite L (pauliMat 3) mbp) := by
              rw [embedOneSite_pauli_eq_ringPauliOp]; apply InPauliSpan.single
              exact ⟨fun j hj => by rw [Function.update_of_ne (hj (b + 1) (by omega) (by omega))],
                by simp, by simp [Function.update_of_ne hne_bp_b.symm]⟩
            have h12 : InPauliSpan L (fun q => Supp (b - 1) (b + 1) q ∧ q mbp = 0 ∧ (q mb = 1 ∨ q mb = 2))
                (embedOneSite L (pauliMat 3) mb1 * embedOneSite L (pauliMat r) mb) :=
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
        have hdecomp : ringPauliOp p =
            ringPauliOp p0 *
            embedOneSite L (pauliMat (p mb1)) mb1 *
            embedOneSite L (pauliMat (p mb)) mb := by
          rw [embedOneSite_eq_siteLayer, embedOneSite_eq_siteLayer, ringPauliOp, ringPauliOp,
            siteLayer_mul, siteLayer_mul]
          congr 1; funext j
          by_cases h1 : j = mb
          · subst h1; simp only [p0, Function.update_of_ne hne_b_b1, Function.update_self]
            have h0m : pauliMat 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by ext r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> simp [pauliMat, pauliI]
            rw [h0m, one_mul, one_mul]
          · by_cases h2 : j = mb1
            · subst h2; simp only [p0, Function.update_self, Function.update_of_ne h1]
              have h0m : pauliMat 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by ext r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> simp [pauliMat, pauliI]
              rw [h0m, one_mul, mul_one]
            · simp [p0, Function.update_of_ne h1, Function.update_of_ne h2]
        rw [hdecomp, tauUh_mul, tauUh_mul]
        have hlow_mid : InPauliSpan L P_mid
            (tauUh h (ringPauliOp p0) * tauUh h (embedOneSite L (pauliMat (p mb1)) mb1)) :=
          hp_low.mul hp_mid (fun q₁ q₂ h1 h2 =>
            ⟨fun j hj => by
              dsimp only
              have := h1 j (fun k hk1 hk2 => hj k hk1 (by omega))
              rw [this, h2.1 j hj]; rfl,
             by
              dsimp only
              have hmb0 : q₁ mb = 0 := h1 mb (fun k hk1 hk2 heq => by
                have := modSite_injective_on_range hLpos (by omega : b + 1 - (a - 1) < (L : ℤ))
                  (by omega) (by omega) (by omega) (by omega) heq; omega)
              rw [hmb0]; exact h2.2⟩)
        exact hlow_mid.mul hp_z (fun q₁ q₂ h1 h2 =>
          ⟨fun j hj => by
            dsimp only
            have h10 : q₁ j = 0 := h1.1 j (fun k hk1 hk2 => hj k hk1 (by omega))
            have h20 : q₂ j = 0 := h2.1 j (fun k hk1 hk2 => hj k (by omega) hk2)
            rw [h10, h20]; rfl,
           by
            dsimp only
            have hmbp0 : q₁ mbp = 0 := h1.1 mbp (fun k hk1 hk2 heq => by
              have := modSite_injective_on_range hLpos (by omega : b + 1 - (a - 1) < (L : ℤ))
                (by omega) (by omega) (by omega) (by omega) heq; omega)
            rw [hmbp0, h2.2.1]; rfl,
           by
            dsimp only
            have hsub : b + 1 - 1 = b := by ring
            rw [hsub]
            rcases h1.2 with h0 | h3 <;> rcases h2.2.2 with h1' | h2'
            · rw [h0, h1']; simp [pauliMulIdx]
            · rw [h0, h2']; simp [pauliMulIdx]
            · rw [h3, h1']; simp [pauliMulIdx]
            · rw [h3, h2']; simp [pauliMulIdx]⟩)
      · exact ih (fun r hr => hs r (Finset.mem_cons_of_mem hr))


end StrongETHCircuits
