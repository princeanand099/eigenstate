import ChallengeDefs
import CliffordETH.CartierChevalley
import CliffordETH.KickedIsingRenorm
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace CliffordETH

open scoped Matrix

/-! ## 1. Single-Qubit and Multi-Qubit Weyl Cocycle (`ℓ = 2`) -/

section WeylCocycle2

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by fin_cases a <;> rfl
lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by fin_cases a <;> fin_cases b <;> rfl

lemma zmod2_val_eq (x : ZMod 2) : x.val = 0 ∨ x.val = 1 := by
  have := x.val_lt; omega

lemma zmod2_eq_0_or_1 (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases zmod2_val_eq x with h | h
  · left; exact (ZMod.val_eq_zero x).mp h
  · right; have : (x : ZMod 2) = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm; rw [h] at this; exact this

/-- Simple explicit evaluation using `Bool` so kernel checks are instant. -/
def sW2 (x1 z1 x2 z2 : Bool) : ℂ :=
  Complex.I ^ (x1.toNat * z1.toNat + x2.toNat * z2.toNat) *
  (-1 : ℂ) ^ (z1.toNat * x2.toNat) *
  (-Complex.I) ^ ((xor x1 x2).toNat * (xor z1 z2).toNat)

lemma singleWeylCocycle2_eq_sW2 (x1 z1 x2 z2 : ZMod 2) :
    singleWeylCocycle 2 x1 z1 x2 z2 =
      sW2 (decide (x1 = 1)) (decide (z1 = 1)) (decide (x2 = 1)) (decide (z2 = 1)) := by
  rcases zmod2_eq_0_or_1 x1 with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 z1 with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 x2 with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 z2 with rfl | rfl <;>
  simp [singleWeylCocycle, sW2, show (1 : ZMod 2) + 1 = 0 by decide,
        ZMod.val_zero, ZMod.val_one]

lemma zmod2_decide_add (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
  decide

lemma singleWeylCocycle2_zero_left (x z : ZMod 2) :
    singleWeylCocycle 2 0 0 x z = 1 := by
  rw [singleWeylCocycle2_eq_sW2]
  cases decide (x = 1) <;> cases decide (z = 1) <;> simp [sW2]

lemma singleWeylCocycle2_zero_right (x z : ZMod 2) :
    singleWeylCocycle 2 x z 0 0 = 1 := by
  rw [singleWeylCocycle2_eq_sW2]
  cases decide (x = 1) <;> cases decide (z = 1) <;> simp [sW2]

lemma singleWeylCocycle2_self (x z : ZMod 2) :
    singleWeylCocycle 2 x z x z = 1 := by
  rw [singleWeylCocycle2_eq_sW2]
  cases decide (x = 1) <;> cases decide (z = 1) <;> simp [sW2]

lemma singleWeylCocycle2_comm (x1 z1 x2 z2 : ZMod 2) :
    singleWeylCocycle 2 x1 z1 x2 z2 =
      (-1 : ℂ) ^ (z1 * x2 + x1 * z2).val * singleWeylCocycle 2 x2 z2 x1 z1 := by
  rw [singleWeylCocycle2_eq_sW2, singleWeylCocycle2_eq_sW2]
  rcases zmod2_eq_0_or_1 x1 with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 z1 with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 x2 with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 z2 with rfl | rfl <;>
  simp [sW2, show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_zero, ZMod.val_one]

lemma singleWeylCocycle2_assoc (x1 z1 x2 z2 x3 z3 : ZMod 2) :
    singleWeylCocycle 2 x1 z1 x2 z2 * singleWeylCocycle 2 (x1 + x2) (z1 + z2) x3 z3 =
    singleWeylCocycle 2 x2 z2 x3 z3 * singleWeylCocycle 2 x1 z1 (x2 + x3) (z2 + z3) := by
  simp_rw [singleWeylCocycle2_eq_sW2, zmod2_decide_add]
  suffices ∀ a1 b1 a2 b2 a3 b3 : Bool,
      sW2 a1 b1 a2 b2 * sW2 (xor a1 a2) (xor b1 b2) a3 b3 =
      sW2 a2 b2 a3 b3 * sW2 a1 b1 (xor a2 a3) (xor b2 b3) by
    exact this _ _ _ _ _ _
  intro a1 b1 a2 b2 a3 b3
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;>
    simp [sW2, pow_succ]

lemma singleWeylCocycle2_star (x1 z1 x2 z2 : ZMod 2) :
    starRingEnd ℂ (singleWeylCocycle 2 x1 z1 x2 z2) = singleWeylCocycle 2 x2 z2 x1 z1 := by
  rw [singleWeylCocycle2_eq_sW2, singleWeylCocycle2_eq_sW2]
  cases decide (x1 = 1) <;> cases decide (z1 = 1) <;>
  cases decide (x2 = 1) <;> cases decide (z2 = 1) <;> simp [sW2]

lemma singleWeylCocycle2_norm (x1 z1 x2 z2 : ZMod 2) :
    ‖singleWeylCocycle 2 x1 z1 x2 z2‖ = 1 := by
  rw [singleWeylCocycle2_eq_sW2]
  cases decide (x1 = 1) <;> cases decide (z1 = 1) <;>
  cases decide (x2 = 1) <;> cases decide (z2 = 1) <;> simp [sW2]

lemma singleWeylCocycle2_mul_conj (x1 z1 x2 z2 : ZMod 2) :
    singleWeylCocycle 2 x1 z1 x2 z2 * singleWeylCocycle 2 x2 z2 x1 z1 = 1 := by
  rw [singleWeylCocycle2_eq_sW2, singleWeylCocycle2_eq_sW2]
  cases decide (x1 = 1) <;> cases decide (z1 = 1) <;>
  cases decide (x2 = 1) <;> cases decide (z2 = 1) <;> simp [sW2]

lemma natCast_laurentPoly2 {d : ℕ} (n : ℕ) :
    (n : LaurentPoly 2 d) = AddMonoidAlgebra.single 0 (n : ZMod 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ih, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add, Nat.cast_succ]

instance instCharPLaurentPoly2 {d : ℕ} : CharP (LaurentPoly 2 d) 2 :=
  ⟨fun n => by
    rw [natCast_laurentPoly2, AddMonoidAlgebra.single_eq_zero]
    exact CharP.cast_eq_zero_iff (ZMod 2) 2 n⟩

lemma weylCocycle2_eq_prod_of_subset {d m : ℕ} (u w : PauliVec 2 d m)
    (S : Finset (Fin d → ℤ)) (hS : pairSupport u w ⊆ S) :
    weylCocycle u w =
      ∏ a ∈ S, ∏ q : Fin m,
        singleWeylCocycle 2
          ((u (Sum.inl q)).coeff a) ((u (Sum.inr q)).coeff a)
          ((w (Sum.inl q)).coeff a) ((w (Sum.inr q)).coeff a) := by
  unfold weylCocycle
  refine Finset.prod_subset hS ?_
  intro a _ ha
  have hu : ∀ i, (u i).coeff a = 0 := fun i => by
    by_contra h
    exact ha (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h)⟩)
  refine Finset.prod_eq_one fun q _ => ?_
  rw [hu (Sum.inl q), hu (Sum.inr q), singleWeylCocycle2_zero_left]

lemma weylCocycle2_zero_left {d m : ℕ} (w : PauliVec 2 d m) :
    weylCocycle 0 w = 1 := by
  unfold weylCocycle
  refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun q _ => ?_
  simp [singleWeylCocycle2_zero_left]

lemma weylCocycle2_zero_right {d m : ℕ} (u : PauliVec 2 d m) :
    weylCocycle u 0 = 1 := by
  unfold weylCocycle
  refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun q _ => ?_
  simp [singleWeylCocycle2_zero_right]

lemma weylCocycle2_self {d m : ℕ} (u : PauliVec 2 d m) :
    weylCocycle u u = 1 := by
  unfold weylCocycle
  refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun q _ => ?_
  exact singleWeylCocycle2_self _ _

lemma weylCocycle2_star {d m : ℕ} (u w : PauliVec 2 d m) :
    starRingEnd ℂ (weylCocycle u w) = weylCocycle w u := by
  have hS : pairSupport u w = pairSupport w u := by
    ext a; simp [pairSupport, or_comm]
  rw [weylCocycle, map_prod]
  conv_rhs => rw [weylCocycle, ← hS]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun q _ => singleWeylCocycle2_star _ _ _ _

lemma weylCocycle2_mul_reverse {d m : ℕ} (u w : PauliVec 2 d m) :
    weylCocycle u w * weylCocycle w u = 1 := by
  have hS : pairSupport u w = pairSupport w u := by
    ext a; simp [pairSupport, or_comm]
  rw [weylCocycle, weylCocycle, ← hS, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun q _ => singleWeylCocycle2_mul_conj _ _ _ _

lemma weylCocycle2_norm {d m : ℕ} (u w : PauliVec 2 d m) :
    ‖weylCocycle u w‖ = 1 := by
  unfold weylCocycle
  rw [norm_prod]
  refine Finset.prod_eq_one fun a _ => ?_
  rw [norm_prod]
  refine Finset.prod_eq_one fun q _ => singleWeylCocycle2_norm _ _ _ _

lemma weylCocycle2_assoc {d m : ℕ} (a b c : PauliVec 2 d m) :
    weylCocycle a b * weylCocycle (a + b) c =
    weylCocycle b c * weylCocycle a (b + c) := by
  let S := pairSupport a b ∪ pairSupport (a + b) c ∪ pairSupport b c ∪ pairSupport a (b + c)
  rw [weylCocycle2_eq_prod_of_subset a b S (by intro x hx; simp [S, hx]),
      weylCocycle2_eq_prod_of_subset (a + b) c S (by intro x hx; simp [S, hx]),
      weylCocycle2_eq_prod_of_subset b c S (by intro x hx; simp [S, hx]),
      weylCocycle2_eq_prod_of_subset a (b + c) S (by intro x hx; simp [S, hx])]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  exact singleWeylCocycle2_assoc _ _ _ _ _ _

lemma weylCocycle2_neg_eq {d m : ℕ} (u : PauliVec 2 d m) : -u = u := by
  funext i
  exact CharTwo.neg_eq (u i)

lemma weylCocycle2_sub_eq_add {d m : ℕ} (u w : PauliVec 2 d m) : u - w = u + w := by
  rw [sub_eq_add_neg, weylCocycle2_neg_eq]

lemma weylCocycle2_add_self {d m : ℕ} (u : PauliVec 2 d m) : u + u = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (u i)

lemma symplecticPairing2_eq_sum {d m : ℕ} (u w : PauliVec 2 d m) :
    symplecticPairing u w =
      ∑ a ∈ pairSupport u w, ∑ q : Fin m,
        ((u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a +
         (u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a) := by
  have hmul : ∀ (f g : LaurentPoly 2 d),
      (antipode f * g).coeff 0 =
        ∑ a ∈ f.coeff.support ∪ g.coeff.support, f.coeff a * g.coeff a := by
    intro f g
    have hf : f = ∑ a ∈ f.coeff.support, f.coeff a • shiftMonomial a :=
      laurent_eq_sum_support f
    conv_lhs => rw [hf, map_sum, Finset.sum_mul, laurent_coeff_sum]
    have hterm : ∀ a : Fin d → ℤ,
        (antipode (f.coeff a • shiftMonomial a) * g).coeff 0 =
          f.coeff a * g.coeff a := by
      intro a
      rw [show f.coeff a • shiftMonomial (ℓ := 2) (d := d) a =
            AddMonoidAlgebra.single 0 (f.coeff a) * shiftMonomial a by
            rw [shiftMonomial, AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
                AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one],
          map_mul, antipode_shiftMonomial, antipode_single, neg_zero, mul_assoc]
      have hconst : ∀ (c : ZMod 2) (h : LaurentPoly 2 d),
          (AddMonoidAlgebra.single 0 c * h).coeff 0 = c * h.coeff 0 := by
        intro c h
        refine AddMonoidAlgebra.induction_linear h ?_ ?_ ?_
        · simp
        · intro x y hx hy; simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
        · intro b r
          rw [AddMonoidAlgebra.single_mul_single, zero_add,
              AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
              Finsupp.single_apply, Finsupp.single_apply]
          split_ifs <;> simp
      rw [hconst, shiftMonomial_mul_coeff, zero_sub, neg_neg]
    simp_rw [hterm]
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro a _ ha
    rw [Finsupp.mem_support_iff, not_not] at ha
    rw [ha, zero_mul]
  have hpair : symplecticPairing u w =
      ∑ q : Fin m, ((antipode (u (Sum.inl q)) * w (Sum.inr q)).coeff 0 +
                    (antipode (u (Sum.inr q)) * w (Sum.inl q)).coeff 0) := by
    unfold symplecticPairing
    rw [laurent_coeff_sum]
    simp only [Fintype.sum_sum_type]
    have hJ : ∀ q₁ q₂ : Fin m,
        Matrix.J (Fin m) (LaurentPoly 2 d) (Sum.inl q₁) (Sum.inl q₂) = 0 ∧
        Matrix.J (Fin m) (LaurentPoly 2 d) (Sum.inr q₁) (Sum.inr q₂) = 0 ∧
        Matrix.J (Fin m) (LaurentPoly 2 d) (Sum.inl q₁) (Sum.inr q₂) =
          (if q₁ = q₂ then 1 else 0) ∧
        Matrix.J (Fin m) (LaurentPoly 2 d) (Sum.inr q₁) (Sum.inl q₂) =
          (if q₁ = q₂ then 1 else 0) := by
      intro q₁ q₂
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [Matrix.J]
      · simp [Matrix.J]
      · simp only [Matrix.J, Matrix.fromBlocks_apply₁₂]
        change - (if q₁ = q₂ then (1 : LaurentPoly 2 d) else 0) = if q₁ = q₂ then 1 else 0
        exact CharTwo.neg_eq _
      · simp [Matrix.J, Matrix.one_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    simp_rw [(hJ q₁ _).1, (hJ q₁ _).2.1, (hJ q₁ _).2.2.1, (hJ q₁ _).2.2.2]
    simp [mul_ite, ite_mul]
  rw [hpair, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hmul, hmul]
  have hsub1 : (u (Sum.inl q)).coeff.support ∪ (w (Sum.inr q)).coeff.support ⊆ pairSupport u w := by
    intro a ha
    rcases Finset.mem_union.mp ha with h1 | h2
    · exact Finset.mem_biUnion.mpr ⟨Sum.inl q, Finset.mem_univ _, Finset.mem_union_left _ h1⟩
    · exact Finset.mem_biUnion.mpr ⟨Sum.inr q, Finset.mem_univ _, Finset.mem_union_right _ h2⟩
  have hsub2 : (u (Sum.inr q)).coeff.support ∪ (w (Sum.inl q)).coeff.support ⊆ pairSupport u w := by
    intro a ha
    rcases Finset.mem_union.mp ha with h1 | h2
    · exact Finset.mem_biUnion.mpr ⟨Sum.inr q, Finset.mem_univ _, Finset.mem_union_left _ h1⟩
    · exact Finset.mem_biUnion.mpr ⟨Sum.inl q, Finset.mem_univ _, Finset.mem_union_right _ h2⟩
  rw [Finset.sum_subset hsub1 (fun a _ ha => by
    have hu : (u (Sum.inl q)).coeff a = 0 := by
      by_contra h; exact ha (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
    rw [hu, zero_mul])]
  rw [Finset.sum_subset hsub2 (fun a _ ha => by
    have hu : (u (Sum.inr q)).coeff a = 0 := by
      by_contra h; exact ha (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
    rw [hu, zero_mul])]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => add_comm _ _

lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_0_or_1 a with rfl | rfl <;>
  rcases zmod2_eq_0_or_1 b with rfl | rfl <;>
  simp [show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_zero, ZMod.val_one]

lemma neg_one_pow_zmod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℂ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, neg_one_pow_zmod2_add, ih]

lemma weylCocycle2_comm {d m : ℕ} (u w : PauliVec 2 d m) :
    weylCocycle u w = (-1 : ℂ) ^ (symplecticPairing u w).val * weylCocycle w u := by
  have hS : pairSupport u w = pairSupport w u := by
    ext a; simp [pairSupport, or_comm]
  rw [symplecticPairing2_eq_sum, neg_one_pow_zmod2_sum]
  rw [weylCocycle, weylCocycle, ← hS, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [neg_one_pow_zmod2_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => singleWeylCocycle2_comm _ _ _ _

lemma weylCocycle2_shift {d m : ℕ} (a : Fin d → ℤ) (u w : PauliVec 2 d m) :
    weylCocycle (shiftVec a u) (shiftVec a w) = weylCocycle u w := by
  let S := (pairSupport u w).image (· + a)
  have hsub : pairSupport (shiftVec a u) (shiftVec a w) ⊆ S := by
    intro b hb
    simp only [pairSupport, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_union, Finsupp.mem_support_iff, shiftVec, shiftMonomial_mul_coeff] at hb
    rcases hb with ⟨i, hi | hi⟩
    · exact Finset.mem_image.mpr ⟨b - a, Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hi)⟩,
        by abel⟩
    · exact Finset.mem_image.mpr ⟨b - a, Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hi)⟩,
        by abel⟩
  rw [weylCocycle2_eq_prod_of_subset _ _ S hsub, weylCocycle]
  rw [Finset.prod_image (fun x _ y _ hxy => add_right_cancel hxy)]
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun q _ => ?_
  simp only [shiftVec, shiftMonomial_mul_coeff, add_sub_cancel_right]

end WeylCocycle2

/-! ## 2. `WeylState` Constructions and Anticommuting Clique Bound -/

section WeylStateHelpers

lemma weylState_val_star {d m : ℕ} (ω : WeylState 2 d m) (u : PauliVec 2 d m) :
    starRingEnd ℂ (ω.val u) = ω.val u := by
  have h1 := ω.pos {0, u} (fun x => if x = 0 then 1 else if x = u then 1 else 0)
  by_cases hu : u = 0
  · subst hu; rw [ω.val_zero]; simp
  · have hq1_im : (ω.val u + ω.val u).im = 0 := by
      have := h1.1
      rw [Finset.sum_pair (Ne.symm hu)] at this
      simp only [Finset.sum_pair (Ne.symm hu), ↓reduceIte, hu,
        weylCocycle2_zero_left, weylCocycle2_zero_right, weylCocycle2_self,
        weylCocycle2_neg_eq, weylCocycle2_sub_eq_add, weylCocycle2_add_self,
        zero_add, add_zero, ω.val_zero, map_one, one_mul, mul_one] at this
      simp only [Complex.add_im, Complex.one_im] at this ⊢
      linarith
    have him_zero : (ω.val u).im = 0 := by
      simp only [Complex.add_im] at hq1_im; linarith
    exact Complex.ext (by simp) (by simp [him_zero])

lemma weylState_norm_le_one {d m : ℕ} (ω : WeylState 2 d m) (u : PauliVec 2 d m) :
    ‖ω.val u‖ ≤ 1 := by
  by_cases hu : u = 0
  · subst hu; simp [ω.val_zero]
  · have hpos := ω.pos {0, u} (fun x => if x = 0 then -(ω.val u) else 1)
    have hre := hpos.2
    rw [Finset.sum_pair (Ne.symm hu)] at hre
    simp only [Finset.sum_pair (Ne.symm hu), ↓reduceIte, hu,
      weylCocycle2_zero_left, weylCocycle2_zero_right, weylCocycle2_self,
      weylCocycle2_neg_eq, weylCocycle2_sub_eq_add, weylCocycle2_add_self,
      zero_add, add_zero, ω.val_zero, map_one, one_mul, mul_one,
      map_neg, weylState_val_star] at hre
    have hval_sq : (ω.val u * ω.val u).re = ‖ω.val u‖ ^ 2 := by
      have hconj := weylState_val_star ω u
      have : ω.val u * ω.val u = ((‖ω.val u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', hconj]
      rw [this, Complex.ofReal_re]
    have hsimpl : 1 - ‖ω.val u‖ ^ 2 ≥ 0 := by
      have heq : (-(ω.val u) * -(ω.val u) + -(ω.val u) * ω.val u +
          (-(ω.val u) * ω.val u + 1)).re = 1 - ‖ω.val u‖ ^ 2 := by
        have : -(ω.val u) * -(ω.val u) + -(ω.val u) * ω.val u +
            (-(ω.val u) * ω.val u + 1) = 1 - ω.val u * ω.val u := by ring
        rw [this, Complex.sub_re, Complex.one_re, hval_sq]
      linarith
    nlinarith [norm_nonneg (ω.val u)]

/-- Pullback of a `WeylState` along a Clifford circuit `α`. -/
noncomputable def weylStatePullbackCircuit {d m : ℕ}
    (α : CliffordCircuit 2 d m) (ω : WeylState 2 d m) : WeylState 2 d m where
  val u := α.phase u * ω.val (α.M.mulVec u)
  val_zero := by simp [α.phase_zero, ω.val_zero]
  pos s c := by
    classical
    let img := s.image α.M.mulVec
    let c' : PauliVec 2 d m → ℂ := fun y =>
      ∑ u ∈ s, if α.M.mulVec u = y then c u * α.phase u else 0
    have hpos := ω.pos img c'
    have heq :
        (∑ u ∈ s, ∑ w ∈ s,
          starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
            (α.phase (w - u) * ω.val (α.M.mulVec (w - u)))) =
        (∑ x ∈ img, ∑ y ∈ img,
          starRingEnd ℂ (c' x) * c' y * weylCocycle (-x) y * ω.val (y - x)) := by
      have hphase : ∀ u w : PauliVec 2 d m,
          weylCocycle (-u) w * α.phase (w - u) =
          starRingEnd ℂ (α.phase u) * α.phase w *
            weylCocycle (-(α.M.mulVec u)) (α.M.mulVec w) := by
        intro u w
        have hhom := α.phase_hom u w
        have hstar : starRingEnd ℂ (α.phase u) = α.phase u := by
          rw [← α.phase_star, weylCocycle2_neg_eq]
        rw [weylCocycle2_neg_eq, weylCocycle2_neg_eq, weylCocycle2_sub_eq_add, add_comm w u, hstar]
        exact hhom.symm
      trans (∑ u ∈ s, ∑ w ∈ s,
        starRingEnd ℂ (c u * α.phase u) * (c w * α.phase w) *
          weylCocycle (-(α.M.mulVec u)) (α.M.mulVec w) *
            ω.val (α.M.mulVec w - α.M.mulVec u))
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
        rw [Matrix.mulVec_sub, map_mul]
        calc starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
              (α.phase (w - u) * ω.val (α.M.mulVec w - α.M.mulVec u))
            = starRingEnd ℂ (c u) * c w * (weylCocycle (-u) w * α.phase (w - u)) *
              ω.val (α.M.mulVec w - α.M.mulVec u) := by ring
          _ = starRingEnd ℂ (c u) * c w *
              (starRingEnd ℂ (α.phase u) * α.phase w *
                weylCocycle (-(α.M.mulVec u)) (α.M.mulVec w)) *
              ω.val (α.M.mulVec w - α.M.mulVec u) := by rw [hphase]
          _ = starRingEnd ℂ (c u) * starRingEnd ℂ (α.phase u) * (c w * α.phase w) *
              weylCocycle (-(α.M.mulVec u)) (α.M.mulVec w) *
              ω.val (α.M.mulVec w - α.M.mulVec u) := by ring
      · have hrhs :
            (∑ x ∈ img, ∑ y ∈ img,
              starRingEnd ℂ (c' x) * c' y * weylCocycle (-x) y * ω.val (y - x)) =
            ∑ u ∈ s, ∑ w ∈ s,
              ∑ x ∈ img, ∑ y ∈ img,
                (if α.M.mulVec u = x ∧ α.M.mulVec w = y then
                  starRingEnd ℂ (c u * α.phase u) * (c w * α.phase w) *
                    weylCocycle (-x) y * ω.val (y - x) else 0) := by
          have hstep1 :
              (∑ x ∈ img, ∑ y ∈ img,
                starRingEnd ℂ (c' x) * c' y * weylCocycle (-x) y * ω.val (y - x)) =
              ∑ x ∈ img, ∑ y ∈ img, ∑ u ∈ s, ∑ w ∈ s,
                starRingEnd ℂ (if α.M.mulVec u = x then c u * α.phase u else 0) *
                (if α.M.mulVec w = y then c w * α.phase w else 0) *
                weylCocycle (-x) y * ω.val (y - x) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            simp only [c', map_sum, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
          rw [hstep1]
          calc ∑ x ∈ img, ∑ y ∈ img, ∑ u ∈ s, ∑ w ∈ s,
                starRingEnd ℂ (if α.M.mulVec u = x then c u * α.phase u else 0) *
                (if α.M.mulVec w = y then c w * α.phase w else 0) *
                weylCocycle (-x) y * ω.val (y - x)
              = ∑ x ∈ img, ∑ u ∈ s, ∑ y ∈ img, ∑ w ∈ s,
                starRingEnd ℂ (if α.M.mulVec u = x then c u * α.phase u else 0) *
                (if α.M.mulVec w = y then c w * α.phase w else 0) *
                weylCocycle (-x) y * ω.val (y - x) := by
                  refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = ∑ u ∈ s, ∑ x ∈ img, ∑ y ∈ img, ∑ w ∈ s,
                starRingEnd ℂ (if α.M.mulVec u = x then c u * α.phase u else 0) *
                (if α.M.mulVec w = y then c w * α.phase w else 0) *
                weylCocycle (-x) y * ω.val (y - x) := Finset.sum_comm
            _ = ∑ u ∈ s, ∑ x ∈ img, ∑ w ∈ s, ∑ y ∈ img,
                starRingEnd ℂ (if α.M.mulVec u = x then c u * α.phase u else 0) *
                (if α.M.mulVec w = y then c w * α.phase w else 0) *
                weylCocycle (-x) y * ω.val (y - x) := by
                  refine Finset.sum_congr rfl fun u _ =>
                    Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = ∑ u ∈ s, ∑ w ∈ s, ∑ x ∈ img, ∑ y ∈ img,
                starRingEnd ℂ (if α.M.mulVec u = x then c u * α.phase u else 0) *
                (if α.M.mulVec w = y then c w * α.phase w else 0) *
                weylCocycle (-x) y * ω.val (y - x) := by
                  refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
            _ = _ := by
                  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ =>
                    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                  by_cases hx : α.M.mulVec u = x <;> by_cases hy : α.M.mulVec w = y <;>
                    simp [hx, hy]
        rw [hrhs]
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => ?_
        rw [Finset.sum_eq_single (α.M.mulVec u)]
        · rw [Finset.sum_eq_single (α.M.mulVec w)]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_image_of_mem _ hw) h
        · intro x _ hx
          refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_image_of_mem _ hu) h
    rw [heq]
    exact hpos

/-- Pullback of a `WeylState` along a spatial shift `T_a`. -/
noncomputable def weylStatePullbackShift {d m : ℕ}
    (a : Fin d → ℤ) (ω : WeylState 2 d m) : WeylState 2 d m where
  val u := ω.val (shiftVec a u)
  val_zero := by
    have : shiftVec a (0 : PauliVec 2 d m) = 0 := by funext i; simp [shiftVec]
    rw [this, ω.val_zero]
  pos s c := by
    classical
    have hinj : Function.Injective (shiftVec (ℓ := 2) (d := d) (m := m) a) := by
      intro u w h
      funext i
      have hi := congr_fun h i
      have := congr_arg (fun f => shiftMonomial (-a) * f) hi
      simp only [shiftVec, ← mul_assoc, shiftMonomial_mul, neg_add_cancel,
        shiftMonomial_zero, one_mul] at this
      exact this
    let img := s.image (shiftVec a)
    let c' : PauliVec 2 d m → ℂ := fun y =>
      ∑ u ∈ s, if shiftVec a u = y then c u else 0
    have hpos := ω.pos img c'
    have heq :
        (∑ u ∈ s, ∑ w ∈ s,
          starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * ω.val (shiftVec a (w - u))) =
        (∑ x ∈ img, ∑ y ∈ img,
          starRingEnd ℂ (c' x) * c' y * weylCocycle (-x) y * ω.val (y - x)) := by
      have hsub : ∀ u w : PauliVec 2 d m, shiftVec a (w - u) = shiftVec a w - shiftVec a u := by
        intro u w; funext i; simp [shiftVec, mul_sub]
      have hneg : ∀ u : PauliVec 2 d m, shiftVec a (-u) = -(shiftVec a u) := by
        intro u; funext i; simp [shiftVec]
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hcu : c' (shiftVec a u) = c u := by
        simp only [c']
        rw [Finset.sum_eq_single u]
        · simp
        · intro u' _ hu'; simp [show shiftVec a u' ≠ shiftVec a u from fun h => hu' (hinj h)]
        · intro h; exact absurd hu h
      have hcw : c' (shiftVec a w) = c w := by
        simp only [c']
        rw [Finset.sum_eq_single w]
        · simp
        · intro w' _ hw'; simp [show shiftVec a w' ≠ shiftVec a w from fun h => hw' (hinj h)]
        · intro h; exact absurd hw h
      rw [hcu, hcw, hsub, ← hneg, weylCocycle2_shift]
    rw [heq]
    exact hpos

/-- Finite average of `WeylState`s. -/
noncomputable def weylStateAverage {ι : Type*} {d m : ℕ}
    (S : Finset ι) (hS : S.Nonempty) (ωs : ι → WeylState 2 d m) : WeylState 2 d m where
  val u := (S.card : ℂ)⁻¹ * ∑ i ∈ S, (ωs i).val u
  val_zero := by
    simp only [(ωs _).val_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
    exact inv_mul_cancel₀ hne
  pos s c := by
    have heq :
        (∑ u ∈ s, ∑ w ∈ s,
          starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
            ((S.card : ℂ)⁻¹ * ∑ i ∈ S, (ωs i).val (w - u))) =
        (S.card : ℂ)⁻¹ * ∑ i ∈ S, ∑ u ∈ s, ∑ w ∈ s,
          starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (ωs i).val (w - u) := by
      simp_rw [Finset.mul_sum]
      calc ∑ u ∈ s, ∑ w ∈ s, ∑ i ∈ S,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
              ((S.card : ℂ)⁻¹ * (ωs i).val (w - u))
          = ∑ u ∈ s, ∑ i ∈ S, ∑ w ∈ s,
            (S.card : ℂ)⁻¹ * (starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
              (ωs i).val (w - u)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => by ring
        _ = ∑ i ∈ S, ∑ u ∈ s, ∑ w ∈ s,
            (S.card : ℂ)⁻¹ * (starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
              (ωs i).val (w - u)) := Finset.sum_comm
    rw [heq]
    have hinv_re : ((S.card : ℂ)⁻¹).im = 0 ∧ 0 ≤ ((S.card : ℂ)⁻¹).re := by
      rw [show (S.card : ℂ)⁻¹ = (((S.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
    constructor
    · rw [Complex.mul_im, hinv_re.1, zero_mul, add_zero, Complex.im_sum]
      rw [Finset.sum_eq_zero fun i _ => ((ωs i).pos s c).1, mul_zero]
    · rw [Complex.mul_re, hinv_re.1, zero_mul, sub_zero, Complex.re_sum]
      exact mul_nonneg hinv_re.2 (Finset.sum_nonneg fun i _ => ((ωs i).pos s c).2)

/-- Stabilizer `WeylState` built from an isotropic subgroup `H` and a projective character `χ`. -/
noncomputable def weylStateOfIsotropic {d m : ℕ}
    (H : AddSubgroup (PauliVec 2 d m))
    (χ : PauliVec 2 d m → ℂ)
    (hχ0 : χ 0 = 1)
    (hχmul : ∀ u ∈ H, ∀ w ∈ H, χ u * χ w = weylCocycle u w * χ (u + w))
    (hχstar : ∀ u ∈ H, starRingEnd ℂ (χ u) = χ u)
    (_hiso : ∀ u ∈ H, ∀ w ∈ H, symplecticPairing u w = 0) :
    WeylState 2 d m where
  val u := by
    letI := Classical.dec (u ∈ H)
    exact if u ∈ H then χ u else 0
  val_zero := by simp [H.zero_mem, hχ0]
  pos s c := by
    classical
    let Q := PauliVec 2 d m ⧸ H
    let cosets : Finset Q := s.image (QuotientAddGroup.mk' H)
    let rep : Q → PauliVec 2 d m := fun q => Quotient.out q
    have hrep_mk : ∀ q : Q, QuotientAddGroup.mk' H (rep q) = q := fun q =>
      Quotient.out_eq q
    have hmem_iff : ∀ u : PauliVec 2 d m, ∀ q : Q,
        QuotientAddGroup.mk' H u = q ↔ u - rep q ∈ H := by
      intro u q
      rw [← hrep_mk q]
      have : (QuotientAddGroup.mk' H u = QuotientAddGroup.mk' H (rep q)) ↔
          -u + rep q ∈ H := QuotientAddGroup.eq
      rw [this, hrep_mk q]
      have heq_sub : -u + rep q = -(u - rep q) := by abel
      rw [heq_sub, AddSubgroup.neg_mem_iff]
    have hcoc_eq : ∀ r a b : PauliVec 2 d m,
        weylCocycle (r + a) (r + b) = weylCocycle r a * weylCocycle b r * weylCocycle a b := by
      intro r a b
      have h1 : weylCocycle a r * weylCocycle (a + r) (r + b) =
          weylCocycle r (r + b) * weylCocycle a (r + (r + b)) :=
        weylCocycle2_assoc a r (r + b)
      have h2 : weylCocycle r r * weylCocycle (r + r) b =
          weylCocycle r b * weylCocycle r (r + b) :=
        weylCocycle2_assoc r r b
      rw [weylCocycle2_self, one_mul, weylCocycle2_add_self, weylCocycle2_zero_left] at h2
      have hr_rb : weylCocycle r (r + b) = weylCocycle b r := by
        have := congr_arg (weylCocycle b r * ·) h2
        rw [mul_one, ← mul_assoc, weylCocycle2_mul_reverse, one_mul] at this
        exact this.symm
      rw [show a + r = r + a by abel,
          show r + (r + b) = (r + r) + b by abel,
          weylCocycle2_add_self, zero_add, hr_rb] at h1
      have := congr_arg (weylCocycle r a * ·) h1
      rw [← mul_assoc, weylCocycle2_mul_reverse, one_mul] at this
      rw [this]; ring
    have hterm : ∀ (q : Q) (u w : PauliVec 2 d m),
        u - rep q ∈ H → w - rep q ∈ H →
        weylCocycle (-u) w * χ (w - u) =
          starRingEnd ℂ (weylCocycle (u - rep q) (rep q) * χ (u - rep q)) *
          (weylCocycle (w - rep q) (rep q) * χ (w - rep q)) := by
      intro q u w hu hw
      set r := rep q
      set a := u - r
      set b := w - r
      have hu_eq : u = r + a := by dsimp [a]; abel
      have hw_eq : w = r + b := by dsimp [b]; abel
      have hwa : w - u = a + b := by
        rw [weylCocycle2_sub_eq_add, hu_eq, hw_eq]
        have : r + b + (r + a) = (r + r) + (a + b) := by abel
        rw [this, weylCocycle2_add_self, zero_add]
      rw [hwa, weylCocycle2_neg_eq, hu_eq, hw_eq, map_mul, weylCocycle2_star, hχstar a hu]
      rw [hcoc_eq r a b]
      calc weylCocycle r a * weylCocycle b r * weylCocycle a b * χ (a + b)
          = weylCocycle r a * weylCocycle b r * (weylCocycle a b * χ (a + b)) := by ring
        _ = weylCocycle r a * weylCocycle b r * (χ a * χ b) := by rw [← hχmul a hu b hw]
        _ = weylCocycle r a * χ a * (weylCocycle b r * χ b) := by ring
    let f : Q → PauliVec 2 d m → ℂ := fun q u =>
      c u * (weylCocycle (u - rep q) (rep q) * χ (u - rep q))
    have hsum_eq :
        (∑ u ∈ s, ∑ w ∈ s,
          starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (if w - u ∈ H then χ (w - u) else 0)) =
        ∑ q ∈ cosets, starRingEnd ℂ (∑ u ∈ s.filter (fun u => QuotientAddGroup.mk' H u = q), f q u) *
          (∑ w ∈ s.filter (fun w => QuotientAddGroup.mk' H w = q), f q w) := by
      have hreord :
          (∑ q ∈ cosets, starRingEnd ℂ (∑ u ∈ s.filter (fun u => QuotientAddGroup.mk' H u = q), f q u) *
            (∑ w ∈ s.filter (fun w => QuotientAddGroup.mk' H w = q), f q w)) =
          ∑ u ∈ s, ∑ w ∈ s, ∑ q ∈ cosets,
            if QuotientAddGroup.mk' H u = q ∧ QuotientAddGroup.mk' H w = q then
              starRingEnd ℂ (f q u) * f q w else 0 := by
        simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
        calc ∑ q ∈ cosets, ∑ u ∈ s,
              (if (QuotientAddGroup.mk' H) u = q then
                ∑ w ∈ s, if (QuotientAddGroup.mk' H) w = q then starRingEnd ℂ (f q u) * f q w else 0
              else 0)
            = ∑ q ∈ cosets, ∑ u ∈ s, ∑ w ∈ s,
              (if (QuotientAddGroup.mk' H) u = q ∧ (QuotientAddGroup.mk' H) w = q then
                starRingEnd ℂ (f q u) * f q w else 0) := by
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ => ?_
                by_cases hu : (QuotientAddGroup.mk' H) u = q
                · simp only [QuotientAddGroup.mk'_apply] at hu ⊢
                  simp only [hu, true_and, ↓reduceIte]
                  refine Finset.sum_congr rfl fun w _ => by by_cases hw : (w : Q) = q <;> simp [hw]
                · simp only [QuotientAddGroup.mk'_apply] at hu ⊢
                  simp [hu]
          _ = ∑ u ∈ s, ∑ q ∈ cosets, ∑ w ∈ s,
              (if (QuotientAddGroup.mk' H) u = q ∧ (QuotientAddGroup.mk' H) w = q then
                starRingEnd ℂ (f q u) * f q w else 0) := Finset.sum_comm
          _ = ∑ u ∈ s, ∑ w ∈ s, ∑ q ∈ cosets,
              (if (QuotientAddGroup.mk' H) u = q ∧ (QuotientAddGroup.mk' H) w = q then
                starRingEnd ℂ (f q u) * f q w else 0) := by
                refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [hreord]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.sum_eq_single (QuotientAddGroup.mk' H u)]
      · have hru : u - rep (QuotientAddGroup.mk' H u) ∈ H := (hmem_iff u _).mp rfl
        have hiff : w - u ∈ H ↔ QuotientAddGroup.mk' H w = QuotientAddGroup.mk' H u := by
          rw [hmem_iff w (QuotientAddGroup.mk' H u)]
          constructor
          · intro h
            have : w - rep (QuotientAddGroup.mk' H u) = (w - u) + (u - rep (QuotientAddGroup.mk' H u)) := by abel
            rw [this]; exact H.add_mem h hru
          · intro h
            have : w - u = (w - rep (QuotientAddGroup.mk' H u)) - (u - rep (QuotientAddGroup.mk' H u)) := by abel
            rw [this]; exact H.sub_mem h hru
        by_cases hwu : w - u ∈ H
        · have hrw : w - rep (QuotientAddGroup.mk' H u) ∈ H := (hmem_iff w _).mp (hiff.mp hwu)
          simp only [hwu, hiff.mp hwu, and_self, ↓reduceIte, f, map_mul]
          rw [show starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * χ (w - u) =
              starRingEnd ℂ (c u) * c w * (weylCocycle (-u) w * χ (w - u)) by ring]
          rw [hterm _ u w hru hrw, map_mul]
          ring
        · have hne : QuotientAddGroup.mk' H w ≠ QuotientAddGroup.mk' H u := mt hiff.mpr hwu
          simp only [hwu, true_and, hne, ↓reduceIte, mul_zero]
      · intro q _ hq
        simp only [show ¬(QuotientAddGroup.mk' H u = q ∧ QuotientAddGroup.mk' H w = q) from
          fun h => hq h.1.symm, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_image_of_mem _ hu) h
    rw [hsum_eq]
    constructor
    · rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
    · rw [Complex.re_sum]
      refine Finset.sum_nonneg fun q _ => ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      positivity


end WeylStateHelpers
end CliffordETH
