import ChallengeDefs
import CliffordETH.CartierChevalley
import CliffordETH.KickedIsingRenorm
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import CliffordETH.KickedIsingThermal.Part01

namespace CliffordETH
open scoped Matrix
section WeylStateHelpers
/-- Anticommuting clique bound on a `WeylState 2 d m`:
if `u : Fin K → PauliVec 2 d m` pairwise anticommute and `σ i * ω.val (u i) = μ`
with `σ i = 1 ∨ σ i = -1`, then `‖μ‖ ^ 2 ≤ 1 / K`. -/
lemma weylState_clique_bound {d m K : ℕ} (hK : 1 ≤ K)
    (ω : WeylState 2 d m)
    (u : Fin K → PauliVec 2 d m)
    (σ : Fin K → ℂ)
    (μ : ℂ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hval : ∀ i, σ i * ω.val (u i) = μ)
    (hanti : ∀ i j, i ≠ j → symplecticPairing (u i) (u j) = 1) :
    ‖μ‖ ^ 2 ≤ 1 / (K : ℝ) := by
  by_cases hK1 : K = 1
  · subst hK1
    have h0 := hval ⟨0, by omega⟩
    have hσn : ‖σ ⟨0, by omega⟩‖ = 1 := by
      rcases hσ ⟨0, by omega⟩ with h | h
      · rw [h, norm_one]
      · rw [h, norm_neg, norm_one]
    have hnorm : ‖μ‖ = ‖ω.val (u ⟨0, by omega⟩)‖ := by rw [← h0, norm_mul, hσn, one_mul]
    rw [hnorm]
    have hle := weylState_norm_le_one ω (u ⟨0, by omega⟩)
    simp only [Nat.cast_one, div_one]
    nlinarith [norm_nonneg (ω.val (u ⟨0, by omega⟩))]
  · have hK2 : 2 ≤ K := by omega
    have hu_inj : Function.Injective u := by
      intro i j hij
      by_contra hne
      have h1 := hanti i j hne
      rw [hij] at h1
      have h0 : symplecticPairing (u j) (u j) = 0 := by
        rw [symplecticPairing2_eq_sum]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun q _ => ?_
        have hcomm : (u j (Sum.inr q)).coeff a * (u j (Sum.inl q)).coeff a =
            (u j (Sum.inl q)).coeff a * (u j (Sum.inr q)).coeff a := mul_comm _ _
        rw [hcomm, CharTwo.add_self_eq_zero]
      rw [h0] at h1
      exact absurd h1 (by decide)
    have hu_ne0 : ∀ i, u i ≠ 0 := by
      intro i hi
      let j : Fin K := ⟨(i.val + 1) % K, Nat.mod_lt _ (by omega)⟩
      have hne : i ≠ j := by
        intro heq
        have hv : i.val = (i.val + 1) % K := congr_arg Fin.val heq
        by_cases hlast : i.val + 1 < K
        · rw [Nat.mod_eq_of_lt hlast] at hv; omega
        · have : i.val + 1 = K := by omega
          rw [this, Nat.mod_self] at hv; omega
      have h1 := hanti i j hne
      rw [hi] at h1
      have h0 : symplecticPairing (0 : PauliVec 2 d m) (u j) = 0 := by
        unfold symplecticPairing; simp
      rw [h0] at h1
      exact absurd h1 (by decide)
    classical
    let img := Finset.univ.image u
    have h0_not_mem : (0 : PauliVec 2 d m) ∉ img := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hu_ne0 i hi
    let s := insert (0 : PauliVec 2 d m) img
    let c : PauliVec 2 d m → ℂ := fun x =>
      if x = 0 then -μ
      else ∑ i : Fin K, if u i = x then (K : ℂ)⁻¹ * σ i else 0
    have hpos := (ω.pos s c).2
    have hc0 : c 0 = -μ := by simp [c]
    have hcu : ∀ i : Fin K, c (u i) = (K : ℂ)⁻¹ * σ i := by
      intro i
      simp only [c, hu_ne0 i, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [show u j ≠ u i from fun h => hj (hu_inj h)]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hμ_star : starRingEnd ℂ μ = μ := by
      have h0 := hval ⟨0, by omega⟩
      rw [← h0, map_mul, weylState_val_star]
      rcases hσ ⟨0, by omega⟩ with h | h <;> simp [h]
    have hσ_star : ∀ i, starRingEnd ℂ (σ i) = σ i := fun i => by
      rcases hσ i with h | h <;> simp [h]
    have hσ_sq : ∀ i, σ i * σ i = 1 := fun i => by
      rcases hσ i with h | h <;> simp [h]
    have hμ_sq : μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', hμ_star]
    have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_eq :
        (∑ x ∈ s, ∑ y ∈ s,
          starRingEnd ℂ (c x) * c y * weylCocycle (-x) y * ω.val (y - x)) =
        ((1 / (K : ℝ) - ‖μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_insert h0_not_mem]
      rw [Finset.sum_insert h0_not_mem]
      rw [Finset.sum_image (fun i _ j _ h => hu_inj h)]
      rw [Finset.sum_image (fun i _ j _ h => hu_inj h)]
      have hinner : ∀ x ∈ img,
          ∑ y ∈ s, starRingEnd ℂ (c x) * c y * weylCocycle (-x) y * ω.val (y - x) =
          starRingEnd ℂ (c x) * c 0 * weylCocycle (-x) 0 * ω.val (0 - x) +
          ∑ j : Fin K, starRingEnd ℂ (c x) * c (u j) * weylCocycle (-x) (u j) * ω.val (u j - x) := by
        intro x _
        rw [Finset.sum_insert h0_not_mem, Finset.sum_image (fun i _ j _ h => hu_inj h)]
      rw [Finset.sum_congr rfl (fun i _ => hinner (u i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
      simp only [hc0, hcu, weylCocycle2_zero_left, weylCocycle2_zero_right,
        weylCocycle2_neg_eq, weylCocycle2_sub_eq_add, zero_add, add_zero,
        ω.val_zero, map_neg, hμ_star, map_mul, map_inv₀,
        map_natCast, hσ_star, mul_one]
      have hcross1 : ∑ j : Fin K, (-μ) * ((K : ℂ)⁻¹ * σ j) * ω.val (u j) = -(μ * μ) := by
        have hterm : ∀ j : Fin K, (-μ) * ((K : ℂ)⁻¹ * σ j) * ω.val (u j) = -(K : ℂ)⁻¹ * (μ * μ) := by
          intro j
          calc (-μ) * ((K : ℂ)⁻¹ * σ j) * ω.val (u j)
              = -(K : ℂ)⁻¹ * μ * (σ j * ω.val (u j)) := by ring
            _ = -(K : ℂ)⁻¹ * (μ * μ) := by rw [hval j]; ring
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hK_ne]
      have hcross2 : ∑ i : Fin K, (K : ℂ)⁻¹ * σ i * (-μ) * ω.val (u i) = -(μ * μ) := by
        have hterm : ∀ i : Fin K, (K : ℂ)⁻¹ * σ i * (-μ) * ω.val (u i) = -(K : ℂ)⁻¹ * (μ * μ) := by
          intro i
          calc (K : ℂ)⁻¹ * σ i * (-μ) * ω.val (u i)
              = -(K : ℂ)⁻¹ * μ * (σ i * ω.val (u i)) := by ring
            _ = -(K : ℂ)⁻¹ * (μ * μ) := by rw [hval i]; ring
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hK_ne]
      have hdouble :
          ∑ i : Fin K, ∑ j : Fin K,
            (K : ℂ)⁻¹ * σ i * ((K : ℂ)⁻¹ * σ j) *
              weylCocycle (u i) (u j) * ω.val (u j + u i) = (K : ℂ)⁻¹ := by
        let F : Fin K → Fin K → ℂ := fun i j =>
          (K : ℂ)⁻¹ * σ i * ((K : ℂ)⁻¹ * σ j) * weylCocycle (u i) (u j) * ω.val (u j + u i)
        have hdiag : ∀ i : Fin K, F i i = (K : ℂ)⁻¹ * (K : ℂ)⁻¹ := by
          intro i
          simp only [F, weylCocycle2_self, weylCocycle2_add_self, ω.val_zero, mul_one]
          calc (K : ℂ)⁻¹ * σ i * ((K : ℂ)⁻¹ * σ i)
              = (K : ℂ)⁻¹ * (K : ℂ)⁻¹ * (σ i * σ i) := by ring
            _ = (K : ℂ)⁻¹ * (K : ℂ)⁻¹ := by rw [hσ_sq i, mul_one]
        have hoff : ∀ i j : Fin K, i ≠ j → F i j = -(F j i) := by
          intro i j hij
          simp only [F]
          have hcomm := weylCocycle2_comm (u i) (u j)
          rw [hanti i j hij, show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_mul] at hcomm
          rw [hcomm, add_comm (u j) (u i)]
          ring
        have h2_sum : (2 : ℂ) * ∑ i : Fin K, ∑ j : Fin K, F i j =
            (2 : ℂ) * ∑ i : Fin K, F i i := by
          have hsym : ∑ i : Fin K, ∑ j : Fin K, F i j =
              ∑ i : Fin K, ∑ j : Fin K, F j i := Finset.sum_comm
          have hadd : (∑ i : Fin K, ∑ j : Fin K, F i j) +
              (∑ i : Fin K, ∑ j : Fin K, F j i) =
              ∑ i : Fin K, ∑ j : Fin K, (F i j + F j i) := by
            simp_rw [← Finset.sum_add_distrib]
          calc (2 : ℂ) * ∑ i : Fin K, ∑ j : Fin K, F i j
              = (∑ i : Fin K, ∑ j : Fin K, F i j) + (∑ i : Fin K, ∑ j : Fin K, F j i) := by
                rw [hsym, two_mul]
            _ = ∑ i : Fin K, ∑ j : Fin K, (F i j + F j i) := hadd
            _ = ∑ i : Fin K, (F i i + F i i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_eq_single i]
                · intro j _ hj; rw [hoff i j (Ne.symm hj), neg_add_cancel]
                · intro h; exact absurd (Finset.mem_univ i) h
            _ = (2 : ℂ) * ∑ i : Fin K, F i i := by
                simp_rw [← two_mul, ← Finset.mul_sum]
        have hsum_eq' : ∑ i : Fin K, ∑ j : Fin K, F i j = ∑ i : Fin K, F i i :=
          mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2_sum
        change ∑ i : Fin K, ∑ j : Fin K, F i j = (K : ℂ)⁻¹
        rw [hsum_eq']
        simp_rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hK_ne]
      rw [hcross1, Finset.sum_add_distrib, hcross2, hdouble]
      have hcast : ((‖μ‖ ^ 2 : ℝ) : ℂ) = μ * μ := hμ_sq.symm
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, hcast]
      ring
    rw [hsum_eq, Complex.ofReal_re] at hpos
    linarith

end WeylStateHelpers

/-! ## 3. Finite Ring `kiRingWeyl` Algebra, Conjugation, and Clique Bound -/

section RingAlgebra

/-- Helper: `1D` site embedding into `TorusSite (fun _ : Fin 1 => L)`. -/
abbrev RingSite (L : ℕ) := TorusSite (fun _ : Fin 1 => L)

/-- Helper: `1D` ring operator type. -/
abbrev RingOp (L : ℕ) := TorusOp 2 1 (fun _ : Fin 1 => L)

/-- Helper: `1D` ring basis type. -/
abbrev RingBasis (L : ℕ) := TorusBasis 2 1 (fun _ : Fin 1 => L)

/-- Single-qubit Pauli `W(x, z)` for `ℓ = 2` is Hermitian. -/
lemma singleQuditWeyl2_conjTranspose (x z : ZMod 2) :
    (singleQuditWeyl 2 x z)ᴴ = singleQuditWeyl 2 x z := by
  ext j k
  simp only [Matrix.conjTranspose_apply, singleQuditWeyl, ↓reduceIte]
  rcases zmod2_eq_0_or_1 x with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 z with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 j with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 k with rfl | rfl <;>
  simp [ZMod.val_zero, ZMod.val_one, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Single-qubit Pauli multiplication rule for `ℓ = 2`. -/
lemma singleQuditWeyl2_mul (x₁ z₁ x₂ z₂ : ZMod 2) :
    singleQuditWeyl 2 x₁ z₁ * singleQuditWeyl 2 x₂ z₂ =
    singleWeylCocycle 2 x₁ z₁ x₂ z₂ • singleQuditWeyl 2 (x₁ + x₂) (z₁ + z₂) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, singleQuditWeyl, ↓reduceIte]
  have hsum : (∑ m : ZMod 2,
      (if j = m + x₁ then Complex.I ^ (x₁.val * z₁.val) * (-1 : ℂ) ^ (z₁.val * m.val) else 0) *
      (if m = k + x₂ then Complex.I ^ (x₂.val * z₂.val) * (-1 : ℂ) ^ (z₂.val * k.val) else 0)) =
      (if j = k + (x₁ + x₂) then
        (Complex.I ^ (x₁.val * z₁.val) * (-1 : ℂ) ^ (z₁.val * (k + x₂).val)) *
        (Complex.I ^ (x₂.val * z₂.val) * (-1 : ℂ) ^ (z₂.val * k.val)) else 0) := by
    rw [Finset.sum_eq_single (k + x₂)]
    · by_cases hj : j = k + (x₁ + x₂)
      · have hj' : j = k + x₂ + x₁ := by rw [hj]; abel
        simp [hj, show k + x₂ + x₁ = k + (x₁ + x₂) by abel]
      · have hj' : j ≠ k + x₂ + x₁ := fun h => hj (by rw [h]; abel)
        simp [hj, hj']
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  by_cases hj : j = k + (x₁ + x₂)
  · simp only [hj, ↓reduceIte, singleWeylCocycle2_eq_sW2]
    rcases zmod2_eq_0_or_1 x₁ with rfl | rfl <;>
    rcases zmod2_eq_0_or_1 z₁ with rfl | rfl <;>
    rcases zmod2_eq_0_or_1 x₂ with rfl | rfl <;>
    rcases zmod2_eq_0_or_1 z₂ with rfl | rfl <;>
    rcases zmod2_eq_0_or_1 k with rfl | rfl <;>
    simp [sW2, ZMod.val_zero, ZMod.val_one, show (1 : ZMod 2) + 1 = 0 by decide]
  · simp [hj]

lemma singleQuditWeyl2_zero : singleQuditWeyl 2 0 0 = 1 := by
  ext j k
  simp [singleQuditWeyl, Matrix.one_apply]

lemma singleQuditWeyl2_sq (x z : ZMod 2) :
    singleQuditWeyl 2 x z * singleQuditWeyl 2 x z = 1 := by
  rw [singleQuditWeyl2_mul, singleWeylCocycle2_self, one_smul,
      CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, singleQuditWeyl2_zero]

lemma singleWeylCocycle2_in_four (a b c d : ZMod 2) :
    singleWeylCocycle 2 a b c d = 1 ∨ singleWeylCocycle 2 a b c d = -1 ∨
    singleWeylCocycle 2 a b c d = Complex.I ∨ singleWeylCocycle 2 a b c d = -Complex.I := by
  rw [singleWeylCocycle2_eq_sW2]
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 c with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 d with rfl | rfl <;>
  simp [sW2]

/-- Ring Weyl cocycle for two phase-space vectors on the 1D ring `ℤ/L`. -/
noncomputable def ringWeylCocycle (L : ℕ) [NeZero L] (u w : PauliVec 2 1 1) : ℂ :=
  ∏ s : RingSite L,
    singleWeylCocycle 2
      (foldCoord (fun _ : Fin 1 => L) (u (Sum.inl 0)) s)
      (foldCoord (fun _ : Fin 1 => L) (u (Sum.inr 0)) s)
      (foldCoord (fun _ : Fin 1 => L) (w (Sum.inl 0)) s)
      (foldCoord (fun _ : Fin 1 => L) (w (Sum.inr 0)) s)

lemma ringWeylCocycle_ne_zero (L : ℕ) [NeZero L] (u w : PauliVec 2 1 1) :
    ringWeylCocycle L u w ≠ 0 := by
  unfold ringWeylCocycle
  refine Finset.prod_ne_zero_iff.mpr fun s _ => ?_
  rcases singleWeylCocycle2_in_four
      (foldCoord (fun _ : Fin 1 => L) (u (Sum.inl 0)) s)
      (foldCoord (fun _ : Fin 1 => L) (u (Sum.inr 0)) s)
      (foldCoord (fun _ : Fin 1 => L) (w (Sum.inl 0)) s)
      (foldCoord (fun _ : Fin 1 => L) (w (Sum.inr 0)) s) with h | h | h | h <;>
    simp [h, Complex.I_ne_zero]

/-- Ring symplectic pairing on `ℤ/L`. -/
noncomputable def ringPairing (L : ℕ) [NeZero L] (u w : PauliVec 2 1 1) : ZMod 2 :=
  ∑ s : RingSite L,
    (foldCoord (fun _ : Fin 1 => L) (u (Sum.inl 0)) s *
       foldCoord (fun _ : Fin 1 => L) (w (Sum.inr 0)) s +
     foldCoord (fun _ : Fin 1 => L) (u (Sum.inr 0)) s *
       foldCoord (fun _ : Fin 1 => L) (w (Sum.inl 0)) s)

lemma ki_foldCoord_zero (L : ℕ) (s : RingSite L) :
    foldCoord (fun _ : Fin 1 => L) (0 : LaurentPoly 2 1) s = 0 := by
  simp [foldCoord]

lemma ki_foldCoord_add (L : ℕ) (f g : LaurentPoly 2 1) (s : RingSite L) :
    foldCoord (fun _ : Fin 1 => L) (f + g) s =
    foldCoord (fun _ : Fin 1 => L) f s + foldCoord (fun _ : Fin 1 => L) g s := by
  classical
  have hcoeff : ∀ a, (f + g).coeff a = f.coeff a + g.coeff a := fun a => by
    simp [AddMonoidAlgebra.coeff_add]
  have hsub1 : f.coeff.support ⊆ f.coeff.support ∪ g.coeff.support := Finset.subset_union_left
  have hsub2 : g.coeff.support ⊆ f.coeff.support ∪ g.coeff.support := Finset.subset_union_right
  have hsub12 : (f + g).coeff.support ⊆ f.coeff.support ∪ g.coeff.support := by
    intro a ha
    rw [Finsupp.mem_support_iff] at ha
    by_contra hnot
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
    exact ha (by rw [hcoeff, hnot.1, hnot.2, add_zero])
  unfold foldCoord
  rw [Finset.sum_subset hsub12 (fun a _ ha => by
    rw [Finsupp.mem_support_iff, not_not] at ha
    rw [ite_eq_right_iff.mpr fun _ => ha])]
  rw [Finset.sum_subset hsub1 (fun a _ ha => by
    rw [Finsupp.mem_support_iff, not_not] at ha
    rw [ite_eq_right_iff.mpr fun _ => ha])]
  rw [Finset.sum_subset hsub2 (fun a _ ha => by
    rw [Finsupp.mem_support_iff, not_not] at ha
    rw [ite_eq_right_iff.mpr fun _ => ha])]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : ∀ i : Fin 1, (a i : ZMod L) = s i
  · simp only [h]; exact hcoeff a
  · simp [h]

lemma torusWeyl2_zero (L : ℕ) [NeZero L] :
    torusWeyl 2 1 (fun _ : Fin 1 => L) 0 = 1 := by
  ext b' b
  simp only [torusWeyl, Matrix.one_apply, Pi.zero_apply, ki_foldCoord_zero,
    Finset.univ_unique, Finset.prod_singleton, singleQuditWeyl2_zero]
  by_cases h : b' = b
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)]
    have hex : ∃ s : RingSite L, b' (s, 0) ≠ b (s, 0) := by
      by_contra hall
      push Not at hall
      apply h
      funext ⟨s, q⟩
      fin_cases q
      exact hall s
    rcases hex with ⟨s, hs⟩
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

lemma torusWeyl2_conjTranspose (L : ℕ) [NeZero L] (u : PauliVec 2 1 1) :
    (torusWeyl 2 1 (fun _ : Fin 1 => L) u)ᴴ = torusWeyl 2 1 (fun _ : Fin 1 => L) u := by
  ext b' b
  simp only [Matrix.conjTranspose_apply, torusWeyl, Finset.univ_unique, Finset.prod_singleton]
  change (starRingEnd ℂ) (∏ s : RingSite L, singleQuditWeyl 2 _ _ (b (s, 0)) (b' (s, 0))) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  have := congr_fun (congr_fun (singleQuditWeyl2_conjTranspose
    (foldCoord (fun _ : Fin 1 => L) (u (Sum.inl 0)) s)
    (foldCoord (fun _ : Fin 1 => L) (u (Sum.inr 0)) s)) (b' (s, 0))) (b (s, 0))
  simpa [Matrix.conjTranspose_apply] using this

lemma torusWeyl2_mul (L : ℕ) [NeZero L] (u w : PauliVec 2 1 1) :
    torusWeyl 2 1 (fun _ : Fin 1 => L) u * torusWeyl 2 1 (fun _ : Fin 1 => L) w =
    ringWeylCocycle L u w • torusWeyl 2 1 (fun _ : Fin 1 => L) (u + w) := by
  ext b' b
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, torusWeyl,
    Finset.univ_unique, Finset.prod_singleton, ringWeylCocycle, Pi.add_apply, ki_foldCoord_add]
  let e : RingBasis L ≃ (RingSite L → ZMod 2) :=
    { toFun := fun f s => f (s, 0)
      invFun := fun g p => g p.1
      left_inv := fun f => by funext ⟨s, q⟩; fin_cases q; rfl
      right_inv := fun g => rfl }
  have h1 :
      ∑ m : RingBasis L,
        (∏ s : RingSite L,
          singleQuditWeyl 2 (foldCoord (fun _ : Fin 1 => L) (u (Sum.inl 0)) s)
            (foldCoord (fun _ : Fin 1 => L) (u (Sum.inr 0)) s) (b' (s, 0)) (m (s, 0))) *
        (∏ s : RingSite L,
          singleQuditWeyl 2 (foldCoord (fun _ : Fin 1 => L) (w (Sum.inl 0)) s)
            (foldCoord (fun _ : Fin 1 => L) (w (Sum.inr 0)) s) (m (s, 0)) (b (s, 0))) =
      ∑ m : RingSite L → ZMod 2,
        ∏ s : RingSite L,
          singleQuditWeyl 2 (foldCoord (fun _ : Fin 1 => L) (u (Sum.inl 0)) s)
            (foldCoord (fun _ : Fin 1 => L) (u (Sum.inr 0)) s) (b' (s, 0)) (m s) *
          singleQuditWeyl 2 (foldCoord (fun _ : Fin 1 => L) (w (Sum.inl 0)) s)
            (foldCoord (fun _ : Fin 1 => L) (w (Sum.inr 0)) s) (m s) (b (s, 0)) := by
    refine Fintype.sum_equiv e _ _ fun m => ?_
    exact (Finset.prod_mul_distrib).symm
  have hd : (default : Fin 1) = 0 := Subsingleton.elim _ _
  simp only [hd]
  rw [h1]
  have hps :
      ∏ s : RingSite L, ∑ ms : ZMod 2,
        singleQuditWeyl 2 (foldCoord (fun _ : Fin 1 => L) (u (Sum.inl 0)) s)
          (foldCoord (fun _ : Fin 1 => L) (u (Sum.inr 0)) s) (b' (s, 0)) ms *
        singleQuditWeyl 2 (foldCoord (fun _ : Fin 1 => L) (w (Sum.inl 0)) s)
          (foldCoord (fun _ : Fin 1 => L) (w (Sum.inr 0)) s) ms (b (s, 0)) =
      ∑ m : RingSite L → ZMod 2, ∏ s : RingSite L,
        singleQuditWeyl 2 (foldCoord (fun _ : Fin 1 => L) (u (Sum.inl 0)) s)
          (foldCoord (fun _ : Fin 1 => L) (u (Sum.inr 0)) s) (b' (s, 0)) (m s) *
        singleQuditWeyl 2 (foldCoord (fun _ : Fin 1 => L) (w (Sum.inl 0)) s)
          (foldCoord (fun _ : Fin 1 => L) (w (Sum.inr 0)) s) (m s) (b (s, 0)) :=
    Fintype.prod_sum (fun s ms =>
      singleQuditWeyl 2 (foldCoord (fun _ : Fin 1 => L) (u (Sum.inl 0)) s)
        (foldCoord (fun _ : Fin 1 => L) (u (Sum.inr 0)) s) (b' (s, 0)) ms *
      singleQuditWeyl 2 (foldCoord (fun _ : Fin 1 => L) (w (Sum.inl 0)) s)
        (foldCoord (fun _ : Fin 1 => L) (w (Sum.inr 0)) s) ms (b (s, 0)))
  rw [← hps, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  have := congr_fun (congr_fun (singleQuditWeyl2_mul
    (foldCoord (fun _ : Fin 1 => L) (u (Sum.inl 0)) s)
    (foldCoord (fun _ : Fin 1 => L) (u (Sum.inr 0)) s)
    (foldCoord (fun _ : Fin 1 => L) (w (Sum.inl 0)) s)
    (foldCoord (fun _ : Fin 1 => L) (w (Sum.inr 0)) s)) (b' (s, 0))) (b (s, 0))
  simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using this

lemma torusWeyl2_sq (L : ℕ) [NeZero L] (u : PauliVec 2 1 1) :
    torusWeyl 2 1 (fun _ : Fin 1 => L) u * torusWeyl 2 1 (fun _ : Fin 1 => L) u = 1 := by
  rw [torusWeyl2_mul]
  have hc : ringWeylCocycle L u u = 1 := by
    unfold ringWeylCocycle
    exact Finset.prod_eq_one fun s _ => singleWeylCocycle2_self _ _
  have hadd : u + u = 0 := by
    funext i; exact CharTwo.add_self_eq_zero _
  rw [hc, one_smul, hadd, torusWeyl2_zero]

lemma ringWeylCocycle_comm (L : ℕ) [NeZero L] (u w : PauliVec 2 1 1) :
    ringWeylCocycle L u w = (-1 : ℂ) ^ (ringPairing L u w).val * ringWeylCocycle L w u := by
  unfold ringWeylCocycle ringPairing
  rw [neg_one_pow_zmod2_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [add_comm]
  exact singleWeylCocycle2_comm _ _ _ _

lemma torusWeyl2_comm (L : ℕ) [NeZero L] (u w : PauliVec 2 1 1) :
    torusWeyl 2 1 (fun _ : Fin 1 => L) u * torusWeyl 2 1 (fun _ : Fin 1 => L) w =
    (-1 : ℂ) ^ (ringPairing L u w).val •
      (torusWeyl 2 1 (fun _ : Fin 1 => L) w * torusWeyl 2 1 (fun _ : Fin 1 => L) u) := by
  rw [torusWeyl2_mul, torusWeyl2_mul, add_comm w u, ringWeylCocycle_comm, smul_smul]

lemma torusWeyl2_anticomm_of_pairing_one (L : ℕ) [NeZero L] (u w : PauliVec 2 1 1)
    (h : ringPairing L u w = 1) :
    torusWeyl 2 1 (fun _ : Fin 1 => L) u * torusWeyl 2 1 (fun _ : Fin 1 => L) w =
    -(torusWeyl 2 1 (fun _ : Fin 1 => L) w * torusWeyl 2 1 (fun _ : Fin 1 => L) u) := by
  rw [torusWeyl2_comm, h, show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul]

/-- `expectVal` is invariant under conjugation by a unitary with eigenvector `ψ`. -/
lemma expectVal_conj_eigenvector {α : Type*} [Fintype α]
    (U O : Matrix α α ℂ) (ψ : α → ℂ) (lam : ℂ)
    (hlam_norm : ‖lam‖ = 1) (heig : U.mulVec ψ = lam • ψ) :
    expectVal ψ (Uᴴ * O * U) = expectVal ψ O := by
  have h1 : ∀ x : α, ∑ y : α, U x y * ψ y = lam * ψ x := fun x => by
    have := congr_fun heig x
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
  have h2 : ∀ x : α, ∑ y : α, starRingEnd ℂ (ψ y) * Uᴴ y x = starRingEnd ℂ lam * starRingEnd ℂ (ψ x) := by
    intro x
    have := congr_arg (starRingEnd ℂ) (h1 x)
    simp only [map_sum, map_mul, Matrix.conjTranspose_apply] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun y _ => mul_comm _ _
  calc expectVal ψ (Uᴴ * O * U)
      = ∑ b, ∑ b', ∑ c, ∑ d,
          starRingEnd ℂ (ψ b) * (Uᴴ b d * O d c * U c b') * ψ b' := by
          unfold expectVal
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ d, ∑ c, ∑ b, ∑ b',
          (starRingEnd ℂ (ψ b) * Uᴴ b d) * O d c * (U c b' * ψ b') := by
          calc ∑ b, ∑ b', ∑ c, ∑ d,
                starRingEnd ℂ (ψ b) * (Uᴴ b d * O d c * U c b') * ψ b'
              = ∑ b, ∑ c, ∑ b', ∑ d,
                starRingEnd ℂ (ψ b) * (Uᴴ b d * O d c * U c b') * ψ b' := by
                  refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
            _ = ∑ b, ∑ c, ∑ d, ∑ b',
                starRingEnd ℂ (ψ b) * (Uᴴ b d * O d c * U c b') * ψ b' := by
                  refine Finset.sum_congr rfl fun b _ =>
                    Finset.sum_congr rfl fun c _ => Finset.sum_comm
            _ = ∑ c, ∑ b, ∑ d, ∑ b',
                starRingEnd ℂ (ψ b) * (Uᴴ b d * O d c * U c b') * ψ b' := Finset.sum_comm
            _ = ∑ c, ∑ d, ∑ b, ∑ b',
                starRingEnd ℂ (ψ b) * (Uᴴ b d * O d c * U c b') * ψ b' := by
                  refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
            _ = ∑ d, ∑ c, ∑ b, ∑ b',
                starRingEnd ℂ (ψ b) * (Uᴴ b d * O d c * U c b') * ψ b' := Finset.sum_comm
            _ = _ := by
                  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ =>
                    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
    _ = ∑ d, ∑ c, (∑ b, starRingEnd ℂ (ψ b) * Uᴴ b d) * O d c * (∑ b', U c b' * ψ b') := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ d, ∑ c, (starRingEnd ℂ lam * lam) * (starRingEnd ℂ (ψ d) * O d c * ψ c) := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
          rw [h2 d, h1 c]; ring
    _ = expectVal ψ O := by
          have hlam1 : starRingEnd ℂ lam * lam = 1 := by
            rw [Complex.conj_mul', hlam_norm]; norm_num
          simp [expectVal, hlam1]

/-- Helper: `expectVal ψ (Tᴴ * T)` for an eigenvector `T.mulVec ψ = lam • ψ`. -/
lemma expectVal_unitary_eig_norm {α : Type*} [Fintype α] [DecidableEq α]
    (T : Matrix α α ℂ) (ψ : α → ℂ) (lam : ℂ)
    (hunit : ∑ b, ‖ψ b‖ ^ 2 = 1)
    (hThT : Tᴴ * T = 1) (hTeig : T.mulVec ψ = lam • ψ) :
    ‖lam‖ = 1 := by
  have h1 : expectVal ψ 1 = 1 := by
    calc expectVal ψ 1 = ∑ b, starRingEnd ℂ (ψ b) * ψ b := by simp [expectVal, Matrix.one_apply]
      _ = ((∑ b, ‖ψ b‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun b _ => by rw [Complex.conj_mul', Complex.ofReal_pow]
      _ = 1 := by rw [hunit]; norm_num
  have ht : ∀ b, ∑ b', T b b' * ψ b' = lam * ψ b := fun b => by
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congr_fun hTeig b
  have h2 : ∀ c, ∑ b, starRingEnd ℂ (ψ b) * Tᴴ b c = starRingEnd ℂ lam * starRingEnd ℂ (ψ c) := by
    intro c
    have := congr_arg (starRingEnd ℂ) (ht c)
    simp only [map_sum, map_mul, Matrix.conjTranspose_apply] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun b _ => mul_comm _ _
  have h3 : expectVal ψ (Tᴴ * T) = starRingEnd ℂ lam * lam * expectVal ψ 1 := by
    calc expectVal ψ (Tᴴ * T)
        = ∑ b, ∑ b', ∑ c, starRingEnd ℂ (ψ b) * (Tᴴ b c * T c b') * ψ b' := by
            unfold expectVal
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
            simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ c, ∑ b, ∑ b', (starRingEnd ℂ (ψ b) * Tᴴ b c) * (T c b' * ψ b') := by
            calc ∑ b, ∑ b', ∑ c, starRingEnd ℂ (ψ b) * (Tᴴ b c * T c b') * ψ b'
                = ∑ b, ∑ c, ∑ b', starRingEnd ℂ (ψ b) * (Tᴴ b c * T c b') * ψ b' := by
                    refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
              _ = ∑ c, ∑ b, ∑ b', starRingEnd ℂ (ψ b) * (Tᴴ b c * T c b') * ψ b' :=
                    Finset.sum_comm
              _ = _ := by
                    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
                      Finset.sum_congr rfl fun b' _ => by ring
      _ = ∑ c, (∑ b, starRingEnd ℂ (ψ b) * Tᴴ b c) * (∑ b', T c b' * ψ b') := by
            refine Finset.sum_congr rfl fun c _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ c, (starRingEnd ℂ lam * lam) * (starRingEnd ℂ (ψ c) * ψ c) := by
            refine Finset.sum_congr rfl fun c _ => by rw [h2 c, ht c]; ring
      _ = starRingEnd ℂ lam * lam * expectVal ψ 1 := by
            simp only [expectVal, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single c]
            · simp
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro h; exact absurd (Finset.mem_univ _) h
  rw [hThT, h1, mul_one] at h3
  have hre : ‖lam‖ ^ 2 = 1 := by
    have := congr_arg Complex.re h3
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at this
    exact this.symm
  nlinarith [norm_nonneg lam]

/-- Helper equivalence shifting a `RingBasis L`. -/
def ringBasisShiftEquiv (L : ℕ) [NeZero L] (a : Fin 1 → ℤ) : RingBasis L ≃ RingBasis L where
  toFun b p := b (fun i => p.1 i - (a i : ZMod L), p.2)
  invFun b p := b (fun i => p.1 i + (a i : ZMod L), p.2)
  left_inv b := by
    funext ⟨s, q⟩
    change b (fun i => (s i + (a i : ZMod L)) - (a i : ZMod L), q) = b (s, q)
    exact congr_arg b (Prod.ext (funext fun i => by simp) rfl)
  right_inv b := by
    funext ⟨s, q⟩
    change b (fun i => (s i - (a i : ZMod L)) + (a i : ZMod L), q) = b (s, q)
    exact congr_arg b (Prod.ext (funext fun i => by simp) rfl)

lemma torusShift2_apply (L : ℕ) [NeZero L] (a : Fin 1 → ℤ) (b' b : RingBasis L) :
    torusShift 2 1 (fun _ : Fin 1 => L) a b' b =
    if b' = ringBasisShiftEquiv L a b then 1 else 0 := by
  simp only [torusShift]
  have hiff : (∀ s q, b' (s, q) = b (fun i => s i - (a i : ZMod L), q)) ↔
      b' = ringBasisShiftEquiv L a b := by
    constructor
    · intro h; funext ⟨s, q⟩; exact h s q
    · intro h s q; rw [h]; rfl
  by_cases h : b' = ringBasisShiftEquiv L a b
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

lemma torusShift2_unitary (L : ℕ) [NeZero L] (a : Fin 1 → ℤ) :
    torusShift 2 1 (fun _ : Fin 1 => L) a * (torusShift 2 1 (fun _ : Fin 1 => L) a)ᴴ = 1 ∧
    (torusShift 2 1 (fun _ : Fin 1 => L) a)ᴴ * torusShift 2 1 (fun _ : Fin 1 => L) a = 1 := by
  let shiftB := ringBasisShiftEquiv L a
  constructor
  · ext b' b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, torusShift2_apply]
    rw [Finset.sum_eq_single (shiftB.symm b')]
    · change (if b' = shiftB (shiftB.symm b') then (1 : ℂ) else 0) *
          star (if b = shiftB (shiftB.symm b') then (1 : ℂ) else 0) = if b' = b then 1 else 0
      rw [Equiv.apply_symm_apply, ite_eq_left rfl, one_mul]
      by_cases h : b' = b
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro c _ hc
      have hne : b' ≠ shiftB c := fun heq => hc (by rw [heq, Equiv.symm_apply_apply])
      change (if b' = shiftB c then (1 : ℂ) else 0) * _ = 0
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext b' b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, torusShift2_apply]
    rw [Finset.sum_eq_single (shiftB b')]
    · change star (if shiftB b' = shiftB b' then (1 : ℂ) else 0) *
          (if shiftB b' = shiftB b then (1 : ℂ) else 0) = if b' = b then 1 else 0
      rw [ite_eq_left rfl, star_one, one_mul]
      by_cases h : b' = b
      · subst h; simp
      · simp [h, show shiftB b' ≠ shiftB b from fun heq => h (shiftB.injective heq)]
    · intro c _ hc
      change star (if c = shiftB b' then (1 : ℂ) else 0) * _ = 0
      rw [ite_eq_right hc, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma ki_foldCoord_shift (L : ℕ) [NeZero L] (a : Fin 1 → ℤ) (f : LaurentPoly 2 1) (s : RingSite L) :
    foldCoord (fun _ : Fin 1 => L) (shiftMonomial a * f) s =
    foldCoord (fun _ : Fin 1 => L) f (fun i => s i - (a i : ZMod L)) := by
  classical
  unfold foldCoord
  have hsupp : (shiftMonomial a * f).coeff.support = f.coeff.support.image (· + a) := by
    ext b
    simp only [Finsupp.mem_support_iff, shiftMonomial_mul_coeff, Finset.mem_image]
    constructor
    · intro hb; exact ⟨b - a, hb, by abel⟩
    · rintro ⟨c, hc, rfl⟩; simpa [add_sub_cancel_right] using hc
  rw [hsupp, Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [shiftMonomial_mul_coeff, add_sub_cancel_right]
  have hiff : (∀ i : Fin 1, ((c + a) i : ZMod L) = s i) ↔
      (∀ i : Fin 1, (c i : ZMod L) = s i - (a i : ZMod L)) := by
    refine forall_congr' fun i => ?_
    simp only [Pi.add_apply, Int.cast_add]
    constructor
    · intro h; rw [← h]; ring
    · intro h; rw [h]; ring
  by_cases hc : ∀ i : Fin 1, (c i : ZMod L) = s i - (a i : ZMod L)
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

lemma torusShift2_conj_torusWeyl (L : ℕ) [NeZero L] (a : Fin 1 → ℤ) (v : PauliVec 2 1 1) :
    (torusShift 2 1 (fun _ : Fin 1 => L) a)ᴴ *
      torusWeyl 2 1 (fun _ : Fin 1 => L) v *
      torusShift 2 1 (fun _ : Fin 1 => L) a =
    torusWeyl 2 1 (fun _ : Fin 1 => L) (shiftVec (-a) v) := by
  let shiftB := ringBasisShiftEquiv L a
  let shiftS : RingSite L ≃ RingSite L :=
    { toFun := fun s i => s i + (a i : ZMod L)
      invFun := fun s i => s i - (a i : ZMod L)
      left_inv := fun s => by funext i; simp
      right_inv := fun s => by funext i; simp }
  ext b' b
  have hlhs :
      ((torusShift 2 1 (fun _ : Fin 1 => L) a)ᴴ *
        torusWeyl 2 1 (fun _ : Fin 1 => L) v *
        torusShift 2 1 (fun _ : Fin 1 => L) a) b' b =
      torusWeyl 2 1 (fun _ : Fin 1 => L) v (shiftB b') (shiftB b) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, torusShift2_apply]
    rw [Finset.sum_eq_single (shiftB b)]
    · change (∑ d : RingBasis L,
          star (if d = shiftB b' then (1 : ℂ) else 0) * torusWeyl 2 1 (fun _ : Fin 1 => L) v d (shiftB b)) *
          (if shiftB b = shiftB b then (1 : ℂ) else 0) = _
      rw [ite_eq_left rfl, mul_one, Finset.sum_eq_single (shiftB b')]
      · simp
      · intro d _ hd; simp [hd]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      change _ * (if c = shiftB b then (1 : ℂ) else 0) = 0
      rw [ite_eq_right hc, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs]
  simp only [torusWeyl, Finset.univ_unique, Finset.prod_singleton, shiftVec]
  refine (Fintype.prod_equiv shiftS _ _ fun s => ?_).symm
  have h1 := ki_foldCoord_shift L (-a) (v (Sum.inl 0)) s
  have h2 := ki_foldCoord_shift L (-a) (v (Sum.inr 0)) s
  have hs_eq : (fun i : Fin 1 => s i - ((-a) i : ZMod L)) = shiftS s := by
    funext i; simp [shiftS]
  have hb1 : (shiftB b') (shiftS s, 0) = b' (s, 0) := by
    change b' (fun i => (s i + (a i : ZMod L)) - (a i : ZMod L), 0) = b' (s, 0)
    exact congr_arg b' (Prod.ext (funext fun i => by simp) rfl)
  have hb2 : (shiftB b) (shiftS s, 0) = b (s, 0) := by
    change b (fun i => (s i + (a i : ZMod L)) - (a i : ZMod L), 0) = b (s, 0)
    exact congr_arg b (Prod.ext (funext fun i => by simp) rfl)
  change singleQuditWeyl 2 (foldCoord (fun _ : Fin 1 => L) (shiftMonomial (-a) * v (Sum.inl 0)) s)
      (foldCoord (fun _ : Fin 1 => L) (shiftMonomial (-a) * v (Sum.inr 0)) s) (b' (s, 0)) (b (s, 0)) =
    singleQuditWeyl 2 (foldCoord (fun _ : Fin 1 => L) (v (Sum.inl 0)) (shiftS s))
      (foldCoord (fun _ : Fin 1 => L) (v (Sum.inr 0)) (shiftS s))
      (shiftB b' (shiftS s, 0)) (shiftB b (shiftS s, 0))
  rw [h1, h2, hs_eq, hb1, hb2]

/-- Single-site Pauli vector on `ℤ` with `x` and `z` components at site `j`. -/
noncomputable def kiSiteVec (x z : ZMod 2) (j : ℤ) : Fin 2 → Laurent1 :=
  fun i =>
    match i with
    | 0 => AddMonoidAlgebra.single j x
    | 1 => AddMonoidAlgebra.single j z

/-- `mapDomain` is additive on `Laurent1`. -/
lemma mapDomain1_add (f g : Laurent1) :
    AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) (f + g) =
    AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) f +
    AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) g := by
  exact AddMonoidAlgebra.mapDomain_add _ _ _

/-- `kiRingWeyl` respects multiplication up to `ringWeylCocycle`. -/
lemma kiRingWeyl_mul (L : ℕ) [NeZero L] (u w : Fin 2 → Laurent1) :
    kiRingWeyl L u * kiRingWeyl L w =
    ringWeylCocycle L (vec1ToPauli u) (vec1ToPauli w) • kiRingWeyl L (u + w) := by
  have hadd : vec1ToPauli (u + w) = vec1ToPauli u + vec1ToPauli w := by
    funext i
    cases i with
    | inl q => fin_cases q; exact mapDomain1_add (u 0) (w 0)
    | inr q => fin_cases q; exact mapDomain1_add (u 1) (w 1)
  unfold kiRingWeyl
  rw [torusWeyl2_mul, hadd]

lemma kiRingWeyl_zero (L : ℕ) [NeZero L] : kiRingWeyl L 0 = 1 := by
  have h0 : vec1ToPauli (0 : Fin 2 → Laurent1) = 0 := by
    funext i
    cases i with
    | inl q => fin_cases q; simp [vec1ToPauli]
    | inr q => fin_cases q; simp [vec1ToPauli]
  unfold kiRingWeyl
  rw [h0, torusWeyl2_zero]

lemma kiRingWeyl_sq (L : ℕ) [NeZero L] (u : Fin 2 → Laurent1) :
    kiRingWeyl L u * kiRingWeyl L u = 1 :=
  torusWeyl2_sq L (vec1ToPauli u)

lemma kiRingWeyl_conjTranspose (L : ℕ) [NeZero L] (u : Fin 2 → Laurent1) :
    (kiRingWeyl L u)ᴴ = kiRingWeyl L u :=
  torusWeyl2_conjTranspose L (vec1ToPauli u)

/-- Helper: `foldCoord` of an embedded 1D Laurent polynomial. -/
lemma foldCoord_vec1 (L : ℕ) [NeZero L] (f : Laurent1) (s : RingSite L) :
    foldCoord (fun _ : Fin 1 => L) (AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) f) s =
    ∑ a ∈ f.coeff.support, if (a : ZMod L) = s 0 then f.coeff a else 0 := by
  let emb : ℤ ↪ (Fin 1 → ℤ) :=
    { toFun := fun n _ => n
      inj' := fun a b h => congr_fun h 0 }
  have hcoeff : ∀ a : ℤ,
      (AddMonoidAlgebra.mapDomain emb f).coeff (emb a) = f.coeff a := fun a => by
    change (Finsupp.mapDomain (⇑emb) f.coeff) (emb a) = f.coeff a
    exact Finsupp.mapDomain_apply_of_injective emb.injective f.coeff a
  have hsupp : (AddMonoidAlgebra.mapDomain emb f).coeff.support = f.coeff.support.image emb := by
    ext p
    simp only [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hp
      have heq : p = emb (p 0) := by funext i; fin_cases i; rfl
      refine ⟨p 0, ?_, heq.symm⟩
      rw [heq] at hp
      rwa [hcoeff] at hp
    · rintro ⟨a, ha, rfl⟩
      rwa [hcoeff]
  unfold foldCoord
  change ∑ p ∈ (AddMonoidAlgebra.mapDomain emb f).coeff.support,
      (if ∀ i : Fin 1, (p i : ZMod L) = s i then (AddMonoidAlgebra.mapDomain emb f).coeff p else 0) = _
  rw [hsupp, Finset.sum_image (fun x _ y _ h => emb.injective h)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hcoeff a]
  have hcond : (∀ i : Fin 1, (emb a i : ZMod L) = s i) ↔ (a : ZMod L) = s 0 :=
    ⟨fun h => h 0, fun h i => by fin_cases i; exact h⟩
  simp [hcond]

/-- Two 1D vectors with disjoint supports modulo `L` have ring cocycle `1`. -/
lemma ringWeylCocycle_eq_one_of_disjoint (L : ℕ) [NeZero L] (u w : Fin 2 → Laurent1)
    (hdisj : ∀ a ∈ kiSupport u, ∀ b ∈ kiSupport w, (a : ZMod L) ≠ (b : ZMod L)) :
    ringWeylCocycle L (vec1ToPauli u) (vec1ToPauli w) = 1 := by
  unfold ringWeylCocycle
  refine Finset.prod_eq_one fun s _ => ?_
  have hex_fold : ∀ (f : Fin 2 → Laurent1),
      (foldCoord (fun _ : Fin 1 => L) (vec1ToPauli f (Sum.inl 0)) s ≠ 0 ∨
       foldCoord (fun _ : Fin 1 => L) (vec1ToPauli f (Sum.inr 0)) s ≠ 0) →
      ∃ a ∈ kiSupport f, (a : ZMod L) = s 0 := by
    intro f hf
    rcases hf with h0 | h1
    · simp only [vec1ToPauli, foldCoord_vec1] at h0
      by_contra hall; push Not at hall; apply h0
      refine Finset.sum_eq_zero fun a ha => ?_
      simp [hall a (Finset.mem_union_left _ ha)]
    · simp only [vec1ToPauli, foldCoord_vec1] at h1
      by_contra hall; push Not at hall; apply h1
      refine Finset.sum_eq_zero fun a ha => ?_
      simp [hall a (Finset.mem_union_right _ ha)]
  by_cases hu : foldCoord (fun _ : Fin 1 => L) (vec1ToPauli u (Sum.inl 0)) s = 0 ∧
      foldCoord (fun _ : Fin 1 => L) (vec1ToPauli u (Sum.inr 0)) s = 0
  · rw [hu.1, hu.2, singleWeylCocycle2_zero_left]
  · have hw : foldCoord (fun _ : Fin 1 => L) (vec1ToPauli w (Sum.inl 0)) s = 0 ∧
        foldCoord (fun _ : Fin 1 => L) (vec1ToPauli w (Sum.inr 0)) s = 0 := by
      by_contra hw'
      rcases hex_fold u (by tauto) with ⟨a, ha, hsa⟩
      rcases hex_fold w (by tauto) with ⟨b, hb, hsb⟩
      exact hdisj a ha b hb (by rw [hsa, hsb])
    rw [hw.1, hw.2, singleWeylCocycle2_zero_right]

lemma zmod_ne_of_abs_le_two (L : ℕ) [NeZero L] (hL : 3 ≤ L) (a b : ℤ)
    (habs : (a - b).natAbs ≤ 2) (hne : a ≠ b) : (a : ZMod L) ≠ (b : ZMod L) := by
  intro heq
  have hdvd : (L : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) L).mp (by
    push_cast; rw [heq, sub_self])
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hqne
    have h1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hqne
    have h2 : (a - b).natAbs = L * q.natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
    nlinarith
  rw [hq0, mul_zero] at hq
  exact hne (sub_eq_zero.mp hq)

lemma kiSupport_kiSiteVec_subset (x z : ZMod 2) (j : ℤ) :
    ∀ a ∈ kiSupport (kiSiteVec x z j), a = j := by
  intro a ha
  simp only [kiSupport, kiSiteVec, Finset.mem_union, Finsupp.mem_support_iff] at ha
  by_contra hne
  rcases ha with h | h
  · apply h
    change Finsupp.single j x a = 0
    simp [Ne.symm hne]
  · apply h
    change Finsupp.single j z a = 0
    simp [Ne.symm hne]

lemma kiSupport_add_subset (u w : Fin 2 → Laurent1) :
    kiSupport (u + w) ⊆ kiSupport u ∪ kiSupport w := by
  intro a ha
  simp only [kiSupport, Pi.add_apply, Finset.mem_union, Finsupp.mem_support_iff] at ha ⊢
  by_contra hnot
  push Not at hnot
  have h0 : (u 0 + w 0).coeff a = 0 := by
    simp [AddMonoidAlgebra.coeff_add, hnot.1.1, hnot.2.1]
  have h1 : (u 1 + w 1).coeff a = 0 := by
    simp [AddMonoidAlgebra.coeff_add, hnot.1.2, hnot.2.2]
  rcases ha with h | h
  · exact h h0
  · exact h h1


end RingAlgebra
end CliffordETH
