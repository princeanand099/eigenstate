import ChallengeDefs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring
import CliffordETH.KickedIsingRenorm.Part01

namespace CliffordETH
open scoped Matrix

lemma kiC_4i3 (i : ℤ) : kiC (4 * i + 3) = kiG i := by
  unfold kiC kiG kiE'
  rw [show 4 * i + 3 = 2 * (2 * i + 1) + 1 by omega, kiD_2m_2i1]
  rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
      kiD_2m1_2i1 (2 * i + 1) i, kiD_2m1_2i (2 * i + 1) (i + 1)]
  rw [zero_add, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
  rfl

lemma kiE_2l (l : ℤ) : kiE (2 * l) = kiE l + kiC l := by
  unfold kiE kiC
  rw [kiD_2m1_2i (2 * l) l, add_comm]

lemma kiE_2l1 (l : ℤ) : kiE (2 * l + 1) = 0 := by
  unfold kiE
  rw [kiD_2m1_2i1]

lemma kiE'_2l (l : ℤ) : kiE' (2 * l) = 0 := by
  unfold kiE'
  rw [kiD_2m1_2i1]

lemma kiE'_2l1 (l : ℤ) : kiE' (2 * l + 1) = kiC (l + 1) + kiE' l := by
  unfold kiE' kiC
  rw [show 2 * l + 1 + 1 = 2 * (l + 1) by omega, kiD_2m1_2i]
  rw [show 2 * l + 1 + 1 = 2 * (l + 1) by omega]

lemma kiF_4 (n : ℤ) : kiF (4 * n) = kiF n := by
  unfold kiF
  rw [show 4 * n = 2 * (2 * n) by omega, kiC_2m, kiC_2m, kiE_2l, kiE_2l]
  ring_nf
  simp [CharTwo.two_eq_zero, add_comm]
  rw [show n * 2 = 2 * n by omega, kiC_2m]; exact add_comm _ _

lemma kiF_4_1 (n : ℤ) : kiF (4 * n + 1) = kiF n := by
  unfold kiF
  rw [kiC_4i1, show 4 * n + 1 = 2 * (2 * n) + 1 by omega, kiE_2l1, add_zero]
  rfl

lemma kiF_4_m1 (n : ℤ) : kiF (4 * n - 1) = kiG (n - 1) := by
  unfold kiF
  rw [show 4 * n - 1 = 4 * (n - 1) + 3 by omega, kiC_4i3,
      show 4 * (n - 1) + 3 = 2 * (2 * (n - 1) + 1) + 1 by omega, kiE_2l1, add_zero]

lemma kiG_4_m1 (n : ℤ) : kiG (4 * n - 1) = kiG (n - 1) := by
  unfold kiG
  rw [show 4 * n - 1 + 1 = 2 * (2 * n) by omega, kiC_2m, kiC_2m,
      show 4 * n - 1 = 2 * (2 * (n - 1) + 1) + 1 by omega, kiE'_2l1]
  rw [show 2 * (n - 1) + 1 + 1 = 2 * n by omega,
      show n - 1 + 1 = n by omega,
      kiE'_2l1 (n - 1), show n - 1 + 1 = n by omega]
  ring_nf
  rw [show n * 2 = 2 * n by omega, kiC_2m]
  simp [CharTwo.two_eq_zero, add_comm]

lemma kiG_4_m2 (n : ℤ) : kiG (4 * n - 2) = kiG (n - 1) := by
  unfold kiG
  rw [show 4 * n - 2 + 1 = 4 * (n - 1) + 3 by omega, kiC_4i3,
      show 4 * n - 2 = 2 * (2 * n - 1) by omega, kiE'_2l, add_zero]
  rfl

lemma kiG_4 (n : ℤ) : kiG (4 * n) = kiF n := by
  unfold kiG
  rw [kiC_4i1, show 4 * n = 2 * (2 * n) by omega, kiE'_2l, add_zero]

lemma kiF_zero : kiF 0 = 1 := by
  unfold kiF kiC kiE kiD
  simp [kiCheb_zero, kiCheb_one]

lemma kiG_zero : kiG 0 = 1 := by
  unfold kiG kiC kiE' kiD
  rw [show 2 * (0 + 1) = (2 : ℤ) by omega, kiCheb_two,
      show 2 * (0 : ℤ) + 1 = (1 : ℤ) by omega, kiCheb_one]
  simp [kiTrace, yInv, yVar]

lemma kiFG_balanced (N : ℤ) (hN : IsBalancedBase4 N) :
    (0 ≤ N → kiF N = 1) ∧ (1 ≤ N → kiG (N - 1) = 1) := by
  induction hN with
  | zero =>
    exact ⟨fun _ => kiF_zero, fun h => by omega⟩
  | step ε hε m hm ih =>
    rcases hε with rfl | rfl | rfl
    · constructor
      · intro hpos
        rw [show -1 + 4 * m = 4 * m - 1 by omega, kiF_4_m1]
        exact ih.2 (by omega)
      · intro hpos
        rw [show -1 + 4 * m - 1 = 4 * m - 2 by omega, kiG_4_m2]
        exact ih.2 (by omega)
    · constructor
      · intro hpos
        rw [zero_add, kiF_4]
        exact ih.1 (by omega)
      · intro hpos
        rw [zero_add, kiG_4_m1]
        exact ih.2 (by omega)
    · constructor
      · intro hpos
        rw [show 1 + 4 * m = 4 * m + 1 by omega, kiF_4_1]
        exact ih.1 (by omega)
      · intro hpos
        rw [show 1 + 4 * m - 1 = 4 * m by omega, kiG_4]
        exact ih.1 (by omega)

lemma prop_base_case2 (n : ℤ) (hn : n ≠ 0) (hb : IsBalancedBase4 n) :
    (kiCheb (2 * n)).coeff n = 1 := by
  have hpos : ∀ m : ℤ, 0 < m → IsBalancedBase4 m → kiC m = 1 := by
    intro m hm hbm
    induction hbm with
    | zero => omega
    | step ε hε q hq ih =>
      rcases hε with rfl | rfl | rfl
      · rw [show -1 + 4 * q = 4 * (q - 1) + 3 by omega, kiC_4i3]
        exact (kiFG_balanced q hq).2 (by omega)
      · rw [zero_add, show 4 * q = 2 * (2 * q) by omega, kiC_2m, kiC_2m]
        exact ih (by omega)
      · rw [show 1 + 4 * q = 4 * q + 1 by omega, kiC_4i1]
        exact (kiFG_balanced q hq).1 (by omega)
  rcases Int.lt_or_gt_of_ne hn with hlt | hgt
  · have hsym : antipode1 (kiCheb (2 * n)) = kiCheb (2 * n) := kiCheb_antipode (2 * n)
    have hc := congr_arg (fun f : Laurent1 => f.coeff (-n)) hsym
    rw [antipode1_coeff, neg_neg] at hc
    rw [hc, show 2 * n = -(2 * (-n)) by omega, kiCheb_neg]
    exact hpos (-n) (by omega) (isBalancedBase4_neg hb)
  · exact hpos n hgt hb

/-- Proposition 4.6: Anticommuting rays for the three base pairs. -/
lemma prop_base :
    (∀ γ : Laurent1, (γ = yInv + yVar ∨ γ = kiTrace) →
      ∀ n : ℤ, n ≠ 0 → (γ * kiCheb n).coeff n = 1) ∧
    (∀ n : ℤ, n ≠ 0 → IsBalancedBase4 n → (kiCheb (2 * n)).coeff n = 1) :=
  ⟨prop_base_case1, prop_base_case2⟩

/-! ## 7. Field Theory: Irreducibility and Square-Freeness (Lemma 4.8) -/

section FieldTheory

open Polynomial

/-- A degree-2 polynomial over a field with no root is irreducible. -/
lemma irreducible_of_natDeg_two_no_root {F : Type*} [Field F] {f : Polynomial F}
    (hd : f.natDegree = 2) (hno : ∀ x : F, f.eval x ≠ 0) : Irreducible f := by
  have hne : f ≠ 0 := by intro h; rw [h, natDegree_zero] at hd; omega
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha : a ≠ 0 := fun h => hne (by rw [hab, h, zero_mul])
    have hb : b ≠ 0 := fun h => hne (by rw [hab, h, mul_zero])
    have hdeg : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha hb, ← hab, hd]
    by_cases ha0 : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp ha0 |> fun hle => le_antisymm hle (Polynomial.zero_le_degree_iff.mpr ha))
    · by_cases hb0 : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hb0 |> fun hle => le_antisymm hle (Polynomial.zero_le_degree_iff.mpr hb))
      · have ha1 : a.natDegree = 1 := by omega
        exfalso
        have hroot : ∃ x : F, a.eval x = 0 := by
          let c1 := a.coeff 1
          let c0 := a.coeff 0
          refine ⟨-c0 / c1, ?_⟩
          have ha_eq : a = C c1 * X + C c0 :=
            Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)
          have hc1 : c1 ≠ 0 := by
            rw [show c1 = a.leadingCoeff by simp [c1, ← ha1]]
            exact Polynomial.leadingCoeff_ne_zero.mpr ha
          rw [ha_eq]
          simp only [eval_add, eval_mul, eval_C, eval_X]
          field_simp [hc1]
          ring
        rcases hroot with ⟨x, hx⟩
        apply hno x
        rw [hab, eval_mul, hx, zero_mul]

/-- The rational function field `𝔽₂(y)`. -/
abbrev F2Y := RatFunc (ZMod 2)

/-- The generator `y ∈ 𝔽₂(y)`. -/
noncomputable def yF : F2Y := algebraMap (Polynomial (ZMod 2)) F2Y Polynomial.X

/-- The trace element `t = y⁻¹ + 1 + y ∈ 𝔽₂(y)`. -/
noncomputable def tF : F2Y := yF⁻¹ + 1 + yF

/-- The irreducible polynomial `1 + y + y^2 ∈ 𝔽₂[y]`. -/
noncomputable def piPoly : Polynomial (ZMod 2) := 1 + X + X ^ 2

/-- The minimal polynomial `T^2 + t T + 1 ∈ 𝔽₂(y)[T]`. -/
noncomputable def kiMinPoly : Polynomial F2Y := X ^ 2 + C tF * X + 1

lemma poly_eq_of_frac_eq {a b : Polynomial (ZMod 2)}
    (h : algebraMap (Polynomial (ZMod 2)) F2Y a = algebraMap (Polynomial (ZMod 2)) F2Y b) :
    a = b :=
  IsFractionRing.injective (Polynomial (ZMod 2)) F2Y h

lemma yF_ne_zero : yF ≠ 0 := by
  intro h
  simp [yF] at h

lemma piPoly_ne_zero : piPoly ≠ 0 := by
  intro h
  have := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 2) h
  simp [piPoly, coeff_X_of_ne_one (show (2 : ℕ) ≠ 1 by omega),
        coeff_one] at this

lemma piPoly_natDegree : piPoly.natDegree = 2 := by
  unfold piPoly
  compute_degree!

lemma piPoly_irreducible : Irreducible piPoly := by
  refine irreducible_of_natDeg_two_no_root piPoly_natDegree ?_
  intro x
  fin_cases x
  · change (1 + X + X ^ 2 : Polynomial (ZMod 2)).eval 0 ≠ 0
    simp only [eval_add, eval_one, eval_X, eval_pow]
    decide
  · change (1 + X + X ^ 2 : Polynomial (ZMod 2)).eval 1 ≠ 0
    simp only [eval_add, eval_one, eval_X, eval_pow]
    decide

lemma piPoly_prime : Prime piPoly :=
  piPoly_irreducible.prime

lemma piPoly_not_dvd_X : ¬ piPoly ∣ (X : Polynomial (ZMod 2)) := by
  intro h
  have hd := Polynomial.natDegree_le_of_dvd h Polynomial.X_ne_zero
  rw [piPoly_natDegree, Polynomial.natDegree_X] at hd
  omega

lemma piPoly_map_eq :
    algebraMap (Polynomial (ZMod 2)) F2Y piPoly = yF * tF := by
  simp only [piPoly, tF, map_add, map_one, map_pow]
  change 1 + yF + yF ^ 2 = yF * (yF⁻¹ + 1 + yF)
  field_simp [yF_ne_zero]

lemma tF_ne_zero : tF ≠ 0 := by
  intro h
  have h1 := piPoly_map_eq
  rw [h, mul_zero] at h1
  exact piPoly_ne_zero (poly_eq_of_frac_eq (by simpa using h1))

lemma exists_coprime_repr (z : F2Y) :
    ∃ p q : Polynomial (ZMod 2), q ≠ 0 ∧ IsCoprime p q ∧
      z = algebraMap (Polynomial (ZMod 2)) F2Y p / algebraMap (Polynomial (ZMod 2)) F2Y q := by
  refine ⟨z.num, z.denom, RatFunc.denom_ne_zero z, RatFunc.isCoprime_num_denom z,
          (RatFunc.num_div_denom z).symm⟩

/-- `T^2 + t T + 1` has no root in `𝔽₂(y)`. -/
lemma kiMinPoly_no_root (u : F2Y) : u ^ 2 + tF * u + 1 ≠ 0 := by
  intro hu
  let Z : F2Y := u / tF + tF⁻¹
  have h2 : (2 : F2Y) = 0 := CharTwo.two_eq_zero
  have hZ : Z ^ 2 + Z = tF⁻¹ := by
    have h_u : (u / tF) ^ 2 + u / tF = (tF⁻¹) ^ 2 := by
      field_simp [tF_ne_zero]
      linear_combination hu - h2
    calc Z ^ 2 + Z
        = ((u / tF) ^ 2 + (tF⁻¹) ^ 2) + (u / tF + tF⁻¹) := by
          simp only [Z, add_pow_two, h2, zero_mul, add_zero]
      _ = ((u / tF) ^ 2 + u / tF) + (tF⁻¹) ^ 2 + tF⁻¹ := by ring
      _ = (tF⁻¹) ^ 2 + (tF⁻¹) ^ 2 + tF⁻¹ := by rw [h_u]
      _ = tF⁻¹ := by rw [CharTwo.add_self_eq_zero, zero_add]
  rcases exists_coprime_repr Z with ⟨p, q, hq, hcop, hZeq⟩
  rw [hZeq] at hZ
  have hqF : algebraMap (Polynomial (ZMod 2)) F2Y q ≠ 0 := fun h =>
    hq (poly_eq_of_frac_eq (by simpa using h))
  have ht_inv : tF⁻¹ = algebraMap (Polynomial (ZMod 2)) F2Y X /
      algebraMap (Polynomial (ZMod 2)) F2Y piPoly := by
    rw [piPoly_map_eq]
    field_simp [yF_ne_zero, tF_ne_zero]
    rfl
  rw [ht_inv] at hZ
  have hpiF : algebraMap (Polynomial (ZMod 2)) F2Y piPoly ≠ 0 := fun h =>
    piPoly_ne_zero (poly_eq_of_frac_eq (by simpa using h))
  have hpolyF : algebraMap (Polynomial (ZMod 2)) F2Y ((p ^ 2 + p * q) * piPoly) =
      algebraMap (Polynomial (ZMod 2)) F2Y (X * q ^ 2) := by
    simp only [map_mul, map_add, map_pow]
    field_simp [hqF, hpiF] at hZ
    linear_combination hZ
  have hpoly : (p ^ 2 + p * q) * piPoly = X * q ^ 2 := poly_eq_of_frac_eq hpolyF
  have hdvd_q2 : piPoly ∣ q ^ 2 := by
    have hd : piPoly ∣ X * q ^ 2 := ⟨p ^ 2 + p * q, by rw [← hpoly, mul_comm]⟩
    exact (piPoly_prime.dvd_or_dvd hd).resolve_left piPoly_not_dvd_X
  have hdvd_q : piPoly ∣ q := piPoly_prime.dvd_of_dvd_pow hdvd_q2
  rcases hdvd_q with ⟨q₁, hq₁⟩
  have hdvd_p2 : piPoly ∣ p ^ 2 := by
    rw [hq₁] at hpoly
    have hq2_eq : X * (piPoly * q₁) ^ 2 = piPoly * (X * piPoly * q₁ ^ 2) := by ring
    rw [hq2_eq] at hpoly
    have hcancel : p ^ 2 + p * (piPoly * q₁) = X * piPoly * q₁ ^ 2 :=
      mul_left_cancel₀ piPoly_ne_zero (by rw [← hpoly, mul_comm])
    exact ⟨X * q₁ ^ 2 - p * q₁, by linear_combination hcancel⟩
  have hdvd_p : piPoly ∣ p := piPoly_prime.dvd_of_dvd_pow hdvd_p2
  exact piPoly_irreducible.not_isUnit (hcop.isUnit_of_dvd' hdvd_p ⟨q₁, hq₁⟩)

lemma kiMinPoly_natDegree : kiMinPoly.natDegree = 2 := by
  unfold kiMinPoly
  compute_degree!

lemma kiMinPoly_monic : kiMinPoly.Monic := by
  unfold kiMinPoly
  monicity!

/-- Lemma 4.8(1): `T^2 + t T + 1` is irreducible over `𝔽₂(y)`. -/
lemma lem_field_irreducible : Irreducible kiMinPoly := by
  refine irreducible_of_natDeg_two_no_root kiMinPoly_natDegree ?_
  intro u hu
  rw [kiMinPoly] at hu
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one] at hu
  exact kiMinPoly_no_root u hu

instance instFactIrreducibleKiMinPoly : Fact (Irreducible kiMinPoly) :=
  ⟨lem_field_irreducible⟩

/-- The quadratic extension `K = 𝔽₂(y)[λ]/(λ^2 + tλ + 1)`. -/
abbrev KiField := AdjoinRoot kiMinPoly

/-- The generator `λ ∈ K`. -/
noncomputable def lamK : KiField := AdjoinRoot.root kiMinPoly

/-- Embedding of `y ∈ 𝔽₂(y)` into `K`. -/
noncomputable def yK : KiField := AdjoinRoot.of kiMinPoly yF

lemma kiField_two_eq_zero : (2 : KiField) = 0 := by
  have h2 : (2 : F2Y) = 0 := CharTwo.two_eq_zero
  calc (2 : KiField) = AdjoinRoot.of kiMinPoly 2 := by
        rw [show (2 : F2Y) = 1 + 1 by norm_num, map_add, map_one]; norm_num
    _ = 0 := by rw [h2, map_zero]

lemma kiField_char2 (x : KiField) : x + x = 0 := by
  calc x + x = 2 * x := by ring
    _ = 0 := by rw [kiField_two_eq_zero, zero_mul]

lemma lamK_sq : lamK ^ 2 = AdjoinRoot.of kiMinPoly tF * lamK + 1 := by
  have h : kiMinPoly.eval₂ (AdjoinRoot.of kiMinPoly) (AdjoinRoot.root kiMinPoly) = 0 :=
    AdjoinRoot.eval₂_root kiMinPoly
  have hev : kiMinPoly.eval₂ (AdjoinRoot.of kiMinPoly) (AdjoinRoot.root kiMinPoly) =
      lamK ^ 2 + AdjoinRoot.of kiMinPoly tF * lamK + 1 := by
    unfold kiMinPoly
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, lamK]
    rfl
  rw [hev] at h
  linear_combination h - kiField_two_eq_zero * (AdjoinRoot.of kiMinPoly tF * lamK + 1)

lemma kiField_repr (z : KiField) :
    ∃ a b : F2Y, z = AdjoinRoot.of kiMinPoly a + AdjoinRoot.of kiMinPoly b * lamK := by
  let pb := AdjoinRoot.powerBasis lem_field_irreducible.ne_zero
  have hdim : pb.dim = 2 := by
    change kiMinPoly.natDegree = 2
    exact kiMinPoly_natDegree
  let c := pb.basis.repr z
  refine ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩, ?_⟩
  have hsum := pb.basis.sum_repr z
  rw [← hsum]
  have h01 : (Finset.univ : Finset (Fin pb.dim)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    rcases hi with h0 | h1
    · left; exact Fin.ext h0
    · right; exact Fin.ext h1
  rw [h01, Finset.sum_pair (by intro h; have := congr_arg Fin.val h; simp at this)]
  simp only [pb.basis_eq_pow, pow_zero, pow_one, Algebra.smul_def,
    AdjoinRoot.algebraMap_eq, lamK, mul_one]
  rfl

lemma kiField_basis_inj {a₁ b₁ a₂ b₂ : F2Y}
    (h : AdjoinRoot.of kiMinPoly a₁ + AdjoinRoot.of kiMinPoly b₁ * lamK =
         AdjoinRoot.of kiMinPoly a₂ + AdjoinRoot.of kiMinPoly b₂ * lamK) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    by_contra hne
    have hlam : lamK = AdjoinRoot.of kiMinPoly ((a₂ - a₁) / (b₁ - b₂)) := by
      have hsub : AdjoinRoot.of kiMinPoly (b₁ - b₂) * lamK =
          AdjoinRoot.of kiMinPoly (a₂ - a₁) := by
        simp only [map_sub]; linear_combination h
      have hne' : AdjoinRoot.of kiMinPoly (b₁ - b₂) ≠ 0 := by
        intro hz
        exact sub_ne_zero.mpr hne ((AdjoinRoot.of kiMinPoly).injective (by simpa using hz))
      rw [map_div₀]
      exact (eq_div_iff hne').mpr (by rw [mul_comm]; exact hsub)
    have hroot : kiMinPoly.eval ((a₂ - a₁) / (b₁ - b₂)) = 0 := by
      apply (AdjoinRoot.of kiMinPoly).injective
      rw [map_zero]
      have h1 : kiMinPoly.eval₂ (AdjoinRoot.of kiMinPoly) lamK = 0 :=
        AdjoinRoot.eval₂_root kiMinPoly
      rw [hlam] at h1
      rw [Polynomial.eval, Polynomial.hom_eval₂]
      exact h1
    rw [kiMinPoly] at hroot
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one] at hroot
    exact kiMinPoly_no_root _ hroot
  refine ⟨?_, hb⟩
  subst hb
  have : AdjoinRoot.of kiMinPoly a₁ = AdjoinRoot.of kiMinPoly a₂ := by
    linear_combination h
  exact (AdjoinRoot.of kiMinPoly).injective this

lemma kiField_sq_formula (a b : F2Y) :
    (AdjoinRoot.of kiMinPoly a + AdjoinRoot.of kiMinPoly b * lamK) ^ 2 =
    AdjoinRoot.of kiMinPoly (a ^ 2 + b ^ 2) +
    AdjoinRoot.of kiMinPoly (b ^ 2 * tF) * lamK := by
  rw [add_pow_two, kiField_two_eq_zero, zero_mul, zero_mul, add_zero, mul_pow, lamK_sq]
  simp only [map_add, map_mul, map_pow]
  ring

lemma yF_not_square (a : F2Y) : a ^ 2 ≠ yF := by
  intro ha
  rcases exists_coprime_repr a with ⟨p, q, hq, _, rfl⟩
  have hqF : algebraMap (Polynomial (ZMod 2)) F2Y q ≠ 0 := fun h =>
    hq (poly_eq_of_frac_eq (by simpa using h))
  have hpoly : p ^ 2 = X * q ^ 2 := by
    apply poly_eq_of_frac_eq
    simp only [map_pow, map_mul]
    field_simp [hqF] at ha
    calc algebraMap (Polynomial (ZMod 2)) F2Y p ^ 2
        = algebraMap (Polynomial (ZMod 2)) F2Y q ^ 2 * yF := ha
      _ = yF * algebraMap (Polynomial (ZMod 2)) F2Y q ^ 2 := mul_comm _ _
  have hp : p ≠ 0 := by
    intro hp0; rw [hp0, zero_pow (by norm_num)] at hpoly
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hq) hpoly.symm
  have hd := congr_arg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq),
      Polynomial.natDegree_X, Polynomial.natDegree_pow] at hd
  omega

lemma piPoly_not_square (b : F2Y) : b ^ 2 * tF ≠ yF := by
  intro hb
  rcases exists_coprime_repr b with ⟨p, q, hq, hcop, hbeq⟩
  rw [hbeq] at hb
  have hqF : algebraMap (Polynomial (ZMod 2)) F2Y q ≠ 0 := fun h =>
    hq (poly_eq_of_frac_eq (by simpa using h))
  have hpoly : p ^ 2 * piPoly = X ^ 2 * q ^ 2 := by
    apply poly_eq_of_frac_eq
    simp only [map_mul, map_pow, piPoly_map_eq]
    field_simp [hqF] at hb
    calc algebraMap (Polynomial (ZMod 2)) F2Y p ^ 2 * (yF * tF)
        = yF * (algebraMap (Polynomial (ZMod 2)) F2Y p ^ 2 * tF) := by ring
      _ = yF * (algebraMap (Polynomial (ZMod 2)) F2Y q ^ 2 * yF) := by rw [hb]
      _ = yF ^ 2 * algebraMap (Polynomial (ZMod 2)) F2Y q ^ 2 := by ring
  have hdvd_q2 : piPoly ∣ q ^ 2 := by
    have hd : piPoly ∣ X ^ 2 * q ^ 2 := ⟨p ^ 2, by rw [← hpoly, mul_comm]⟩
    exact (piPoly_prime.dvd_or_dvd hd).resolve_left (fun h =>
      piPoly_not_dvd_X (piPoly_prime.dvd_of_dvd_pow h))
  have hdvd_q : piPoly ∣ q := piPoly_prime.dvd_of_dvd_pow hdvd_q2
  rcases hdvd_q with ⟨q₁, hq₁⟩
  have hdvd_p2 : piPoly ∣ p ^ 2 := by
    rw [hq₁] at hpoly
    have hq2_eq : X ^ 2 * (piPoly * q₁) ^ 2 = piPoly * (X ^ 2 * piPoly * q₁ ^ 2) := by ring
    rw [hq2_eq] at hpoly
    have hcancel : p ^ 2 = X ^ 2 * piPoly * q₁ ^ 2 :=
      mul_left_cancel₀ piPoly_ne_zero (by rw [← hpoly, mul_comm])
    exact ⟨X ^ 2 * q₁ ^ 2, by rw [hcancel]; ring⟩
  have hdvd_p : piPoly ∣ p := piPoly_prime.dvd_of_dvd_pow hdvd_p2
  exact piPoly_irreducible.not_isUnit (hcop.isUnit_of_dvd' hdvd_p ⟨q₁, hq₁⟩)

lemma yK_not_square : ∀ z : KiField, z ^ 2 ≠ yK := by
  intro z hz
  rcases kiField_repr z with ⟨a, b, rfl⟩
  rw [kiField_sq_formula] at hz
  have h1 := kiField_basis_inj (a₁ := a ^ 2 + b ^ 2) (b₁ := b ^ 2 * tF) (a₂ := yF) (b₂ := 0) (by
    rw [map_zero, zero_mul, add_zero]; exact hz)
  have hb0 : b = 0 := by
    by_contra hne
    exact mul_ne_zero (pow_ne_zero 2 hne) tF_ne_zero h1.2
  have ha2 : a ^ 2 = yF := by simpa [hb0] using h1.1
  exact yF_not_square a ha2

lemma lamK_not_square : ∀ z : KiField, z ^ 2 ≠ lamK := by
  intro z hz
  rcases kiField_repr z with ⟨a, b, rfl⟩
  rw [kiField_sq_formula] at hz
  have h1 := kiField_basis_inj (a₁ := a ^ 2 + b ^ 2) (b₁ := b ^ 2 * tF) (a₂ := 0) (b₂ := 1) (by
    rw [map_zero, zero_add, map_one, one_mul]; exact hz)
  rcases exists_coprime_repr b with ⟨p, q, hq, _, hbeq⟩
  have hqF : algebraMap (Polynomial (ZMod 2)) F2Y q ≠ 0 := fun h =>
    hq (poly_eq_of_frac_eq (by simpa using h))
  have hpoly : p ^ 2 * piPoly = X * q ^ 2 := by
    apply poly_eq_of_frac_eq
    simp only [map_mul, map_pow, piPoly_map_eq]
    have hb2 : (algebraMap (Polynomial (ZMod 2)) F2Y p /
        algebraMap (Polynomial (ZMod 2)) F2Y q) ^ 2 * tF = 1 := by
      rw [← hbeq]; exact h1.2
    field_simp [hqF] at hb2
    calc algebraMap (Polynomial (ZMod 2)) F2Y p ^ 2 * (yF * tF)
        = yF * (algebraMap (Polynomial (ZMod 2)) F2Y p ^ 2 * tF) := by ring
      _ = yF * algebraMap (Polynomial (ZMod 2)) F2Y q ^ 2 := by rw [hb2]
  have hp : p ≠ 0 := by
    intro hp0; rw [hp0, zero_pow (by norm_num), zero_mul] at hpoly
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hq) hpoly.symm
  have hd := congr_arg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul (pow_ne_zero 2 hp) piPoly_ne_zero,
      Polynomial.natDegree_pow, piPoly_natDegree,
      Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq),
      Polynomial.natDegree_X, Polynomial.natDegree_pow] at hd
  omega

lemma yK_lamK_not_square : ∀ z : KiField, z ^ 2 ≠ yK * lamK := by
  intro z hz
  rcases kiField_repr z with ⟨a, b, rfl⟩
  rw [kiField_sq_formula] at hz
  have h1 := kiField_basis_inj (a₁ := a ^ 2 + b ^ 2) (b₁ := b ^ 2 * tF) (a₂ := 0) (b₂ := yF) (by
    rw [map_zero, zero_add]; exact hz)
  exact piPoly_not_square b h1.2

lemma yK_ne_zero : yK ≠ 0 := by
  intro h
  exact yF_ne_zero ((AdjoinRoot.of kiMinPoly).injective (by simpa [yK] using h))

lemma lamK_ne_zero : lamK ≠ 0 := by
  intro h
  have h1 := lamK_sq
  rw [h] at h1
  simp at h1

/-- Lemma 4.8(2): If `y^a λ^k` is a `2^j`-th power in `K`, then `2^j ∣ a` and `2^j ∣ k`. -/
lemma lem_field (a k : ℤ) (j : ℕ) (z : KiField)
    (h : yK ^ a * lamK ^ k = z ^ (2 ^ j)) :
    ((2 : ℤ) ^ j ∣ a) ∧ ((2 : ℤ) ^ j ∣ k) := by
  induction j generalizing a k z with
  | zero => simp
  | succ j ih =>
    have hw : yK ^ a * lamK ^ k = (z ^ (2 ^ j)) ^ 2 := by
      rw [h, ← pow_mul, pow_succ]
    let a' : ℤ := a / 2
    let r₁ : ℤ := a % 2
    let k' : ℤ := k / 2
    let r₂ : ℤ := k % 2
    have ha : a = 2 * a' + r₁ := by omega
    have hk : k = 2 * k' + r₂ := by omega
    have hr₁ : r₁ = 0 ∨ r₁ = 1 := by omega
    have hr₂ : r₂ = 0 ∨ r₂ = 1 := by omega
    have hred : yK ^ r₁ * lamK ^ r₂ = (z ^ (2 ^ j) * yK ^ (-a') * lamK ^ (-k')) ^ 2 := by
      have h1 : yK ^ r₁ = yK ^ a * (yK ^ (-a')) ^ 2 := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ yK_ne_zero]
        congr 1; omega
      have h2 : lamK ^ r₂ = lamK ^ k * (lamK ^ (-k')) ^ 2 := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ lamK_ne_zero]
        congr 1; omega
      calc yK ^ r₁ * lamK ^ r₂
          = (yK ^ a * lamK ^ k) * (yK ^ (-a')) ^ 2 * (lamK ^ (-k')) ^ 2 := by
            rw [h1, h2]; ring
        _ = (z ^ (2 ^ j)) ^ 2 * (yK ^ (-a')) ^ 2 * (lamK ^ (-k')) ^ 2 := by rw [hw]
        _ = (z ^ (2 ^ j) * yK ^ (-a') * lamK ^ (-k')) ^ 2 := by ring
    have hr10 : r₁ = 0 := by
      rcases hr₁ with h0 | h1
      · exact h0
      · rcases hr₂ with h0' | h1'
        · exfalso; apply yK_not_square (z ^ (2 ^ j) * yK ^ (-a') * lamK ^ (-k'))
          rw [← hred, h1, h0']; simp
        · exfalso; apply yK_lamK_not_square (z ^ (2 ^ j) * yK ^ (-a') * lamK ^ (-k'))
          rw [← hred, h1, h1']; simp
    have hr20 : r₂ = 0 := by
      rcases hr₂ with h0 | h1
      · exact h0
      · exfalso; apply lamK_not_square (z ^ (2 ^ j) * yK ^ (-a') * lamK ^ (-k'))
        rw [← hred, hr10, h1]; simp
    have hsq_eq : (yK ^ a' * lamK ^ k') ^ 2 = (z ^ (2 ^ j)) ^ 2 := by
      have ha' : yK ^ a = (yK ^ a') ^ 2 := by
        rw [ha, hr10, add_zero, ← zpow_natCast, ← zpow_mul]; congr 1; omega
      have hk' : lamK ^ k = (lamK ^ k') ^ 2 := by
        rw [hk, hr20, add_zero, ← zpow_natCast, ← zpow_mul]; congr 1; omega
      rw [mul_pow, ← ha', ← hk', hw]
    have heq : yK ^ a' * lamK ^ k' = z ^ (2 ^ j) := by
      have hdiff : (yK ^ a' * lamK ^ k' - z ^ (2 ^ j)) ^ 2 = 0 := by
        rw [sub_eq_add_neg, add_pow_two, kiField_two_eq_zero, zero_mul, zero_mul, add_zero,
            neg_sq, hsq_eq]
        exact kiField_char2 _
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp hdiff)
    have hih := ih a' k' z heq
    constructor
    · rcases hih.1 with ⟨m, hm⟩
      exact ⟨m, by rw [ha, hr10, add_zero, hm]; ring⟩
    · rcases hih.2 with ⟨m, hm⟩
      exact ⟨m, by rw [hk, hr20, add_zero, hm]; ring⟩

end FieldTheory


end CliffordETH
