import ChallengeDefs
import CliffordETH.CartierChevalley
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import CliffordETH.StabilizerDoubling.Part03

namespace CliffordETH
open scoped Matrix ComplexOrder
section FiniteTorus
variable {ℓ d m : ℕ}
set_option maxHeartbeats 800000 in
/-- Finite-torus joint eigenvector theorem for the doubled vector `w = doubleOp hd p v`. -/
theorem exists_joint_eigenvector_doubled [Fact (Nat.Prime ℓ)]
    (hd : 1 ≤ d) (α : CliffordCircuit ℓ d m)
    (v : PauliVec ℓ d m) (p : ℕ) (hp : 0 < p)
    (hsupp : ∀ (i : Fin m ⊕ Fin m) (a : Fin d → ℤ),
      a ∈ (v i).coeff.support → ∀ r : Fin d, 0 ≤ a r ∧ a r < p)
    (hiso : ∀ (j₁ j₂ : Fin d → ℤ) (k₁ k₂ : ℤ),
      symplecticPairing
        (shiftVec (fun r => (p : ℤ) * j₁ r) ((symplecticPow α.M ((p : ℤ) * k₁)).mulVec v))
        (shiftVec (fun r => (p : ℤ) * j₂ r) ((symplecticPow α.M ((p : ℤ) * k₂)).mulVec v)) = 0)
    (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (hdiv : ∀ i, p ∣ L i)
    (hL0 : 2 * p ≤ L ⟨0, by omega⟩)
    (U : TorusOp ℓ m L) (hU : ImplementsOnTorus α L U) :
    ∃ ψ : TorusBasis ℓ m L → ℂ,
      IsJointEigenvectorTorus p L U ψ ∧
      (1 : ℝ) / (p : ℝ) ≤ (expectVal ψ (torusWeyl ℓ m L (doubleOp hd p v))).re := by
  classical
  let s := axisVec d hd p
  let S₀ := isotropicSubgroup α v p
  let A : PauliVec ℓ d m → TorusOp ℓ m L := fun u =>
    torusWeyl ℓ m L u * torusWeyl ℓ m L (-shiftVec s u)
  have hS₀_iso_tor : ∀ u ∈ S₀, ∀ w ∈ S₀, torusSymplecticPairing ℓ m L u w = 0 := by
    intro u hu w hw
    apply torusSymplecticPairing_eq_zero_of_isotropic L p hdiv
    intro j
    exact isotropicSubgroup_comm hiso (isotropicSubgroup_shift_mem j hu) hw
  have htor_pair_neg_left : ∀ u w : PauliVec ℓ d m,
      torusSymplecticPairing ℓ m L (-u) w = -torusSymplecticPairing ℓ m L u w := by
    intro u w
    unfold torusSymplecticPairing
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro t _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro q _
    simp only [Pi.neg_apply, foldCoord_neg]; ring
  have htor_pair_neg_right : ∀ u w : PauliVec ℓ d m,
      torusSymplecticPairing ℓ m L u (-w) = -torusSymplecticPairing ℓ m L u w := by
    intro u w
    unfold torusSymplecticPairing
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro t _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro q _
    simp only [Pi.neg_apply, foldCoord_neg]; ring
  have htor_pair_add_left : ∀ u₁ u₂ w : PauliVec ℓ d m,
      torusSymplecticPairing ℓ m L (u₁ + u₂) w =
        torusSymplecticPairing ℓ m L u₁ w + torusSymplecticPairing ℓ m L u₂ w := by
    intro u₁ u₂ w
    unfold torusSymplecticPairing
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _
    simp only [Pi.add_apply, foldCoord_add]; ring
  have htor_pair_add_right : ∀ u w₁ w₂ : PauliVec ℓ d m,
      torusSymplecticPairing ℓ m L u (w₁ + w₂) =
        torusSymplecticPairing ℓ m L u w₁ + torusSymplecticPairing ℓ m L u w₂ := by
    intro u w₁ w₂
    unfold torusSymplecticPairing
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _
    simp only [Pi.add_apply, foldCoord_add]; ring
  have htor_pair_self : ∀ u : PauliVec ℓ d m, torusSymplecticPairing ℓ m L u u = 0 := by
    intro u
    unfold torusSymplecticPairing
    apply Finset.sum_eq_zero; intro t _
    apply Finset.sum_eq_zero; intro q _
    ring
  have htor_pair_swap : ∀ u w : PauliVec ℓ d m,
      torusSymplecticPairing ℓ m L u w = -torusSymplecticPairing ℓ m L w u := by
    intro u w
    unfold torusSymplecticPairing
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro t _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro q _
    ring
  have htor_pair_shift : ∀ (a : Fin d → ℤ) (u w : PauliVec ℓ d m),
      torusSymplecticPairing ℓ m L (shiftVec a u) (shiftVec a w) =
        torusSymplecticPairing ℓ m L u w := by
    intro a u w
    unfold torusSymplecticPairing
    refine Finset.sum_bij (fun t _ => fun i => t i - (a i : ZMod (L i))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ _ t₂ _ heq; funext i; exact sub_left_injective (congr_fun heq i)
    · intro t _; refine ⟨fun i => t i + (a i : ZMod (L i)), Finset.mem_univ _, by funext i; ring⟩
    · intro t _
      apply Finset.sum_congr rfl; intro q _
      simp only [shiftVec, foldCoord_shift]
  have hs_mem : ∀ u ∈ S₀, shiftVec s u ∈ S₀ := by
    intro u hu
    have hs_eq : s = fun i => (p : ℤ) * (if i = ⟨0, by omega⟩ then 1 else 0) := by
      funext i; simp [s, axisVec]
    rw [hs_eq]; exact isotropicSubgroup_shift_mem _ hu
  have hA_mul : ∀ u ∈ S₀, ∀ w ∈ S₀, A u * A w = A (u + w) := by
    intro u hu w hw
    have hsh_u : shiftVec s u ∈ S₀ := hs_mem u hu
    have hcomm_bc : torusSymplecticPairing ℓ m L (-shiftVec s u) w = 0 := by
      rw [htor_pair_neg_left, hS₀_iso_tor _ hsh_u w hw, neg_zero]
    have hW_comm : torusWeyl ℓ m L (-shiftVec s u) * torusWeyl ℓ m L w =
        torusWeyl ℓ m L w * torusWeyl ℓ m L (-shiftVec s u) := by
      rw [torusWeyl_mul, torusWeyl_mul, torusWeylCocycle_comm L hcomm_bc, add_comm]
    have hsh_add : -shiftVec s u + -shiftVec s w = -shiftVec s (u + w) := by
      funext i; simp [shiftVec, mul_add]; ring
    have hcancel : torusWeylCocycle ℓ m L u w *
        torusWeylCocycle ℓ m L (-shiftVec s u) (-shiftVec s w) = 1 := by
      have h1 : -shiftVec s u = shiftVec s (-u) := by funext i; simp [shiftVec, mul_neg]
      have h2 : -shiftVec s w = shiftVec s (-w) := by funext i; simp [shiftVec, mul_neg]
      rw [h1, h2, torusWeylCocycle_shiftVec, torusWeylCocycle_star]
      have hcomm_uw : torusSymplecticPairing ℓ m L w u = 0 := hS₀_iso_tor w hw u hu
      rw [← torusWeylCocycle_comm L hcomm_uw, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        torusWeylCocycle_norm]; norm_num
    calc A u * A w
        = torusWeyl ℓ m L u * (torusWeyl ℓ m L (-shiftVec s u) * torusWeyl ℓ m L w) *
            torusWeyl ℓ m L (-shiftVec s w) := by simp only [A, Matrix.mul_assoc]
      _ = (torusWeyl ℓ m L u * torusWeyl ℓ m L w) *
            (torusWeyl ℓ m L (-shiftVec s u) * torusWeyl ℓ m L (-shiftVec s w)) := by
          rw [hW_comm]; simp only [Matrix.mul_assoc]
      _ = (torusWeylCocycle ℓ m L u w * torusWeylCocycle ℓ m L (-shiftVec s u) (-shiftVec s w)) •
            (torusWeyl ℓ m L (u + w) * torusWeyl ℓ m L (-shiftVec s (u + w))) := by
          rw [torusWeyl_mul, torusWeyl_mul, hsh_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = A (u + w) := by rw [hcancel, one_smul]
  have hA_zero : A 0 = 1 := by
    have hsh0 : shiftVec s (0 : PauliVec ℓ d m) = 0 := by funext i; simp [shiftVec]
    simp [A, hsh0, torusWeyl_zero]
  have hA_unit : ∀ u : PauliVec ℓ d m, A u * (A u)ᴴ = 1 ∧ (A u)ᴴ * A u = 1 := by
    intro u
    constructor
    · simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (torusWeyl ℓ m L (-shiftVec s u)),
        (torusWeyl_unitary L _).1, Matrix.one_mul, (torusWeyl_unitary L _).1]
    · simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (torusWeyl ℓ m L u)ᴴ,
        (torusWeyl_unitary L _).2, Matrix.one_mul, (torusWeyl_unitary L _).2]
  have hA_conj : ∀ u ∈ S₀, (A u)ᴴ = A (-u) := by
    intro u hu
    calc (A u)ᴴ = 1 * (A u)ᴴ := (Matrix.one_mul _).symm
      _ = (A (-u) * A u) * (A u)ᴴ := by
          rw [hA_mul (-u) (S₀.neg_mem hu) u hu, neg_add_cancel, hA_zero]
      _ = A (-u) * (A u * (A u)ᴴ) := by rw [Matrix.mul_assoc]
      _ = A (-u) := by rw [(hA_unit u).1, Matrix.mul_one]
  -- `G` is the finite image `{A u | u ∈ S₀}` in `TorusOp ℓ m L`
  have hA_finite : (Set.image A (S₀ : Set (PauliVec ℓ d m))).Finite := by
    let TorusState := TorusSite L → Fin m → ZMod ℓ × ZMod ℓ
    let foldState : PauliVec ℓ d m → TorusState := fun u t q =>
      (foldCoord L (u (Sum.inl q)) t, foldCoord L (u (Sum.inr q)) t)
    have hA_eq_of_fold : ∀ u w, foldState u = foldState w → A u = A w := by
      intro u w heq
      have hwu : torusWeyl ℓ m L u = torusWeyl ℓ m L w := by
        ext b' b; unfold torusWeyl
        apply Finset.prod_congr rfl; intro t _
        apply Finset.prod_congr rfl; intro q _
        have h := congr_fun (congr_fun heq t) q
        have hx := congr_arg Prod.fst h
        have hz := congr_arg Prod.snd h
        dsimp only [foldState] at hx hz
        rw [hx, hz]
      have hwsh : torusWeyl ℓ m L (-shiftVec s u) = torusWeyl ℓ m L (-shiftVec s w) := by
        ext b' b; unfold torusWeyl
        apply Finset.prod_congr rfl; intro t _
        apply Finset.prod_congr rfl; intro q _
        have h := congr_fun (congr_fun heq (fun i => t i - (s i : ZMod (L i)))) q
        have hx := congr_arg Prod.fst h
        have hz := congr_arg Prod.snd h
        dsimp only [foldState] at hx hz
        simp only [Pi.neg_apply, foldCoord_neg, shiftVec, foldCoord_shift, hx, hz]
      simp only [A, hwu, hwsh]
    let f : TorusState → TorusOp ℓ m L := fun st =>
      if h : ∃ u ∈ S₀, foldState u = st then A h.choose else 0
    apply (Set.finite_range f).subset
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨foldState u, ?_⟩
    have hex : ∃ u' ∈ S₀, foldState u' = foldState u := ⟨u, hu, rfl⟩
    simp only [f, dite_eq_left hex]
    exact hA_eq_of_fold _ _ hex.choose_spec.2
  let G : Finset (TorusOp ℓ m L) := hA_finite.toFinset
  have h1_mem_G : (1 : TorusOp ℓ m L) ∈ G := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨0, S₀.zero_mem, hA_zero⟩
  have hG_pos : 0 < G.card := Finset.card_pos.mpr ⟨1, h1_mem_G⟩
  -- Define projector P = (1/|G|) ∑_{g ∈ G} g
  let P : TorusOp ℓ m L := ((G.card : ℂ)⁻¹) • ∑ g ∈ G, g
  have hG_mul_eq : ∀ u ∈ S₀, A u * P = P := by
    intro u hu
    simp only [P, Matrix.mul_smul, Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun g _ => A u * g) ?_ ?_ ?_ ?_
    · intro g hg
      rw [Set.Finite.mem_toFinset] at hg ⊢
      obtain ⟨w, hw, rfl⟩ := hg
      exact ⟨u + w, S₀.add_mem hu hw, (hA_mul u hu w hw).symm⟩
    · intro g₁ hg₁ g₂ hg₂ heq
      have hleft : A (-u) * (A u * g₁) = A (-u) * (A u * g₂) := congr_arg _ heq
      simp only [← Matrix.mul_assoc, hA_mul (-u) (S₀.neg_mem hu) u hu, neg_add_cancel,
        hA_zero, Matrix.one_mul] at hleft
      exact hleft
    · intro g hg
      rw [Set.Finite.mem_toFinset] at hg
      obtain ⟨w, hw, rfl⟩ := hg
      refine ⟨A (-u + w), hA_finite.mem_toFinset.mpr ⟨-u + w, S₀.add_mem (S₀.neg_mem hu) hw, rfl⟩, ?_⟩
      rw [hA_mul u hu _ (S₀.add_mem (S₀.neg_mem hu) hw), ← add_assoc, add_neg_cancel, zero_add]
    · intro _ _; rfl
  have hP_idem : P * P = P := by
    calc P * P = ((G.card : ℂ)⁻¹) • ∑ g ∈ G, g * P := by
          simp only [P, Matrix.smul_mul, Finset.sum_mul]
      _ = ((G.card : ℂ)⁻¹) • ∑ _g ∈ G, P := by
          congr 1; apply Finset.sum_congr rfl; intro g hg
          rw [Set.Finite.mem_toFinset] at hg
          obtain ⟨u, hu, rfl⟩ := hg
          exact hG_mul_eq u hu
      _ = P := by
          rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hG_pos.ne'), one_smul]
  have hP_herm : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hstar : star (G.card : ℂ)⁻¹ = (G.card : ℂ)⁻¹ := by simp [star_inv₀]
    rw [hstar]; congr 1
    refine Finset.sum_bij (fun g _ => gᴴ) ?_ ?_ ?_ ?_
    · intro g hg
      rw [Set.Finite.mem_toFinset] at hg ⊢
      obtain ⟨u, hu, rfl⟩ := hg
      exact ⟨-u, S₀.neg_mem hu, (hA_conj u hu).symm⟩
    · intro _ _ _ _ heq; exact Matrix.conjTranspose_injective heq
    · intro g hg
      rw [Set.Finite.mem_toFinset] at hg
      obtain ⟨u, hu, rfl⟩ := hg
      refine ⟨A (-u), hA_finite.mem_toFinset.mpr ⟨-u, S₀.neg_mem hu, rfl⟩, ?_⟩
      rw [hA_conj (-u) (S₀.neg_mem hu), neg_neg]
    · intro _ _; rfl
  have hP_mul_g : ∀ u ∈ S₀, P * A u = P := by
    intro u hu
    calc P * A u = Pᴴ * (A (-u))ᴴ := by rw [hP_herm, hA_conj (-u) (S₀.neg_mem hu), neg_neg]
      _ = (A (-u) * P)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = P := by rw [hG_mul_eq (-u) (S₀.neg_mem hu), hP_herm]
  -- Every `g ∈ G` with `g ≠ 1` has `trace g = 0`
  have htr_g : ∀ g ∈ G, g ≠ 1 → Matrix.trace g = 0 := by
    intro g hg hne
    rw [Set.Finite.mem_toFinset] at hg
    obtain ⟨u, hu, rfl⟩ := hg
    change Matrix.trace (torusWeyl ℓ m L u * torusWeyl ℓ m L (-shiftVec s u)) = 0
    rw [torusWeyl_mul, Matrix.trace_smul, smul_eq_mul, torusWeyl_trace]
    split_ifs with h0
    · exfalso; apply hne
      have heq_f : ∀ t q, foldCoord L (shiftVec s u (Sum.inl q)) t =
            foldCoord L (u (Sum.inl q)) t ∧
          foldCoord L (shiftVec s u (Sum.inr q)) t = foldCoord L (u (Sum.inr q)) t := by
        intro t q
        have hx := (h0 t q).1; have hz := (h0 t q).2
        rw [show u + -shiftVec s u = u - shiftVec s u by abel, sub_eq_add_neg,
          Pi.add_apply, Pi.neg_apply, foldCoord_add, foldCoord_neg, ← sub_eq_add_neg] at hx hz
        exact ⟨(eq_of_sub_eq_zero hx).symm, (eq_of_sub_eq_zero hz).symm⟩
      have hW_eq : torusWeyl ℓ m L (-shiftVec s u) = torusWeyl ℓ m L (-u) := by
        ext b' b; unfold torusWeyl
        apply Finset.prod_congr rfl; intro t _
        apply Finset.prod_congr rfl; intro q _
        simp only [Pi.neg_apply, foldCoord_neg, (heq_f t q).1, (heq_f t q).2]
      change torusWeyl ℓ m L u * torusWeyl ℓ m L (-shiftVec s u) = 1
      rw [hW_eq, ← torusWeyl_conjTranspose, (torusWeyl_unitary L u).1]
    · simp
  have htr_P : Matrix.trace P = (Fintype.card (TorusBasis ℓ m L) : ℂ) / (G.card : ℂ) := by
    simp only [P, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    rw [Finset.sum_eq_single 1]
    · simp [Matrix.trace, Matrix.diag, div_eq_inv_mul]
    · intro g hg hne; exact htr_g g hg hne
    · intro h; exact absurd h1_mem_G h
  -- Conjugation of `A u` by `U ^ r` cancels phase identically
  have hUr_conj_A : ∀ (r : ℕ) (u : PauliVec ℓ d m),
      (U ^ r)ᴴ * A u * U ^ r = A ((circuitPow α r).M.mulVec u) := by
    intro r u
    have hr_imp := implementsOnTorus_pow α L U hU r
    have hc1 := hr_imp.2.2 u
    have hc2 := hr_imp.2.2 (-shiftVec s u)
    rw [Matrix.mulVec_neg, shiftVec_mulVec, (circuitPow α r).phase_star,
      (circuitPow α r).phase_shift] at hc2
    have hunit : (circuitPow α r).phase u * starRingEnd ℂ ((circuitPow α r).phase u) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (circuitPow α r).phase_unit]; norm_num
    let Ur := U ^ r
    have hUr_id : Ur * Urᴴ = 1 := hr_imp.1
    have h1 : (Urᴴ * torusWeyl ℓ m L u * Ur) *
        (Urᴴ * torusWeyl ℓ m L (-shiftVec s u) * Ur) =
        Urᴴ * (torusWeyl ℓ m L u * torusWeyl ℓ m L (-shiftVec s u)) * Ur := by
      have hassoc : Urᴴ * torusWeyl ℓ m L u * Ur * (Urᴴ * torusWeyl ℓ m L (-shiftVec s u) * Ur) =
          Urᴴ * (torusWeyl ℓ m L u * ((Ur * Urᴴ) * torusWeyl ℓ m L (-shiftVec s u))) * Ur := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hUr_id, Matrix.one_mul]
    calc Urᴴ * A u * Ur
        = Urᴴ * (torusWeyl ℓ m L u * torusWeyl ℓ m L (-shiftVec s u)) * Ur := rfl
      _ = (Urᴴ * torusWeyl ℓ m L u * Ur) * (Urᴴ * torusWeyl ℓ m L (-shiftVec s u) * Ur) := h1.symm
      _ = ((circuitPow α r).phase u • torusWeyl ℓ m L ((circuitPow α r).M.mulVec u)) *
          (starRingEnd ℂ ((circuitPow α r).phase u) •
            torusWeyl ℓ m L (-shiftVec s ((circuitPow α r).M.mulVec u))) := by rw [hc1, hc2]
      _ = ((circuitPow α r).phase u * starRingEnd ℂ ((circuitPow α r).phase u)) •
            A ((circuitPow α r).M.mulVec u) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = A ((circuitPow α r).M.mulVec u) := by rw [hunit, one_smul]
  -- `Up := U ^ p` and `T_i := torusShift (p • e_i)` commute with `P` and with each other
  let Up := U ^ p
  have hUp_unit : Up * Upᴴ = 1 ∧ Upᴴ * Up = 1 :=
    ⟨(implementsOnTorus_pow α L U hU p).1, (implementsOnTorus_pow α L U hU p).2.1⟩
  have hUp_comm_P : P * Up = Up * P := by
    have hconj_P : Upᴴ * P * Up = P := by
      simp only [P, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      have hMp : (circuitPow α p).M = symplecticPow α.M ((p : ℤ) * 1) := by
        rw [mul_one, symplecticPow_natCast]; exact circuitPow_M α p
      have hMinv : ∀ w ∈ S₀, (symplecticPow α.M ((p : ℤ) * (-1))).mulVec w ∈ S₀ :=
        fun w hw => isotropicSubgroup_mulVec_mem (-1) hw
      refine Finset.sum_bij (fun g _ => Upᴴ * g * Up) ?_ ?_ ?_ ?_
      · intro g hg
        rw [Set.Finite.mem_toFinset] at hg ⊢
        obtain ⟨u, hu, rfl⟩ := hg
        rw [hUr_conj_A p u, hMp]
        exact ⟨_, isotropicSubgroup_mulVec_mem 1 hu, rfl⟩
      · intro g₁ _ g₂ _ heq
        calc g₁ = Up * (Upᴴ * g₁ * Up) * Upᴴ := by
              simp only [← Matrix.mul_assoc, hUp_unit.1, Matrix.one_mul]
              rw [Matrix.mul_assoc, hUp_unit.1, Matrix.mul_one]
          _ = Up * (Upᴴ * g₂ * Up) * Upᴴ := by rw [heq]
          _ = g₂ := by
              simp only [← Matrix.mul_assoc, hUp_unit.1, Matrix.one_mul]
              rw [Matrix.mul_assoc, hUp_unit.1, Matrix.mul_one]
      · intro g hg
        rw [Set.Finite.mem_toFinset] at hg
        obtain ⟨w, hw, rfl⟩ := hg
        refine ⟨A ((symplecticPow α.M ((p : ℤ) * (-1))).mulVec w),
          hA_finite.mem_toFinset.mpr ⟨_, hMinv w hw, rfl⟩, ?_⟩
        rw [hUr_conj_A p _, hMp, Matrix.mulVec_mulVec, ← symplecticPow_add α.symplectic]
        have : (p : ℤ) * 1 + (p : ℤ) * (-1) = 0 := by ring
        rw [this, symplecticPow_zero, Matrix.one_mulVec]
      · intro _ _; rfl
    calc P * Up = (Up * Upᴴ) * P * Up := by rw [hUp_unit.1, Matrix.one_mul]
      _ = Up * (Upᴴ * P * Up) := by simp only [Matrix.mul_assoc]
      _ = Up * P := by rw [hconj_P]
  let ei : Fin d → (Fin d → ℤ) := fun i j => if j = i then (p : ℤ) else 0
  let Ti : Fin d → TorusOp ℓ m L := fun i => torusShift ℓ m L (ei i)
  have hTi_conj_A : ∀ (i : Fin d) (u : PauliVec ℓ d m),
      Ti i * A u * (Ti i)ᴴ = A (shiftVec (ei i) u) := by
    intro i u
    have h1 := torusShift_mul_torusWeyl L (ei i) u
    have h2 := torusShift_mul_torusWeyl L (ei i) (-shiftVec s u)
    have hsh_neg : shiftVec (ei i) (-shiftVec s u) = -shiftVec s (shiftVec (ei i) u) := by
      funext k
      simp only [shiftVec, Pi.neg_apply, mul_neg, ← mul_assoc, shiftMonomial_mul]
      rw [show ei i + s = s + ei i by abel]
    calc Ti i * A u * (Ti i)ᴴ
        = (Ti i * torusWeyl ℓ m L u * (Ti i)ᴴ) *
            (Ti i * torusWeyl ℓ m L (-shiftVec s u) * (Ti i)ᴴ) := by
          simp only [A, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Ti i)ᴴ (Ti i), (torusShift_unitary ℓ m L (ei i)).2, Matrix.one_mul]
      _ = torusWeyl ℓ m L (shiftVec (ei i) u) *
            torusWeyl ℓ m L (shiftVec (ei i) (-shiftVec s u)) := by
          rw [h1, h2]
      _ = A (shiftVec (ei i) u) := by
          rw [hsh_neg]
  have hTi_comm_P : ∀ i : Fin d, P * Ti i = Ti i * P := by
    intro i
    have hconj_P : Ti i * P * (Ti i)ᴴ = P := by
      simp only [P, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      have hei_mem : ∀ w ∈ S₀, shiftVec (ei i) w ∈ S₀ := by
        intro w hw
        have : ei i = fun j => (p : ℤ) * (if j = i then 1 else 0) := by
          funext j; simp [ei]
        rw [this]; exact isotropicSubgroup_shift_mem _ hw
      have hnei_mem : ∀ w ∈ S₀, shiftVec (-ei i) w ∈ S₀ := by
        intro w hw
        have : -ei i = fun j => (p : ℤ) * (if j = i then -1 else 0) := by
          funext j; simp [ei]; split_ifs <;> ring
        rw [this]; exact isotropicSubgroup_shift_mem _ hw
      refine Finset.sum_bij (fun g _ => Ti i * g * (Ti i)ᴴ) ?_ ?_ ?_ ?_
      · intro g hg
        rw [Set.Finite.mem_toFinset] at hg ⊢
        obtain ⟨u, hu, rfl⟩ := hg
        rw [hTi_conj_A i u]
        exact ⟨_, hei_mem u hu, rfl⟩
      · intro g₁ _ g₂ _ heq
        have hu := torusShift_unitary ℓ m L (ei i)
        calc g₁ = (Ti i)ᴴ * (Ti i * g₁ * (Ti i)ᴴ) * Ti i := by
              rw [show (Ti i)ᴴ * (Ti i * g₁ * (Ti i)ᴴ) * Ti i =
                ((Ti i)ᴴ * Ti i) * g₁ * ((Ti i)ᴴ * Ti i) by simp only [Matrix.mul_assoc],
                hu.2, Matrix.one_mul, Matrix.mul_one]
          _ = (Ti i)ᴴ * (Ti i * g₂ * (Ti i)ᴴ) * Ti i := by rw [heq]
          _ = g₂ := by
              rw [show (Ti i)ᴴ * (Ti i * g₂ * (Ti i)ᴴ) * Ti i =
                ((Ti i)ᴴ * Ti i) * g₂ * ((Ti i)ᴴ * Ti i) by simp only [Matrix.mul_assoc],
                hu.2, Matrix.one_mul, Matrix.mul_one]
      · intro g hg
        rw [Set.Finite.mem_toFinset] at hg
        obtain ⟨w, hw, rfl⟩ := hg
        refine ⟨A (shiftVec (-ei i) w), hA_finite.mem_toFinset.mpr ⟨_, hnei_mem w hw, rfl⟩, ?_⟩
        have hsh_add : ∀ (a b : Fin d → ℤ) (u : PauliVec ℓ d m),
            shiftVec a (shiftVec b u) = shiftVec (a + b) u := fun a b u => by
          funext k; simp only [shiftVec, ← mul_assoc, shiftMonomial_mul]
        rw [hTi_conj_A i _, hsh_add, show ei i + -ei i = 0 by abel, shiftVec_zero]
      · intro _ _; rfl
    calc P * Ti i = (Ti i * P * (Ti i)ᴴ) * Ti i := by rw [hconj_P]
      _ = Ti i * P := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, (torusShift_unitary ℓ m L (ei i)).2, Matrix.mul_one]
  -- Non-negativity of `(trace (P * A w)).re` for every `w : PauliVec ℓ d m`
  have htr_PA_nonneg : ∀ w : PauliVec ℓ d m, 0 ≤ (Matrix.trace (P * A w)).re := by
    intro w
    by_cases hcomm_all : ∀ u ∈ S₀, A u * A w = A w * A u
    · simp only [P, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum,
        smul_eq_mul]
      rw [show (G.card : ℂ)⁻¹ = (((G.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      rw [Complex.re_sum]
      apply Finset.sum_nonneg
      intro g hg
      rw [Set.Finite.mem_toFinset] at hg
      obtain ⟨u, hu, rfl⟩ := hg
      have hterm_re : ∀ u' ∈ S₀, 0 ≤ (Matrix.trace (A u' * A w)).re := by
        intro u' hu'
        have hphase : A u' * A w =
            omega ℓ ^ (torusSymplecticPairing ℓ m L w (u' - shiftVec s u')).val •
            A (u' + w) := by
          have hsw1 : torusWeyl ℓ m L (-shiftVec s u') * torusWeyl ℓ m L w =
              omega ℓ ^ (torusSymplecticPairing ℓ m L w (-shiftVec s u')).val •
              (torusWeyl ℓ m L w * torusWeyl ℓ m L (-shiftVec s u')) := by
            rw [torusWeyl_mul, torusWeyl_mul, torusWeylCocycle_comm_ratio, add_comm, smul_smul]
          have hc_eq : torusWeylCocycle ℓ m L u' w *
              torusWeylCocycle ℓ m L (-shiftVec s u') (-shiftVec s w) =
              omega ℓ ^ (torusSymplecticPairing ℓ m L w u').val := by
            have hn1 : -shiftVec s u' = shiftVec s (-u') := by funext i; simp [shiftVec, mul_neg]
            have hn2 : -shiftVec s w = shiftVec s (-w) := by funext i; simp [shiftVec, mul_neg]
            rw [hn1, hn2, torusWeylCocycle_shiftVec, torusWeylCocycle_star,
              torusWeylCocycle_comm_ratio L u' w]
            calc omega ℓ ^ (torusSymplecticPairing ℓ m L w u').val *
                  torusWeylCocycle ℓ m L w u' *
                  (starRingEnd ℂ) (torusWeylCocycle ℓ m L w u')
                = omega ℓ ^ (torusSymplecticPairing ℓ m L w u').val *
                    (torusWeylCocycle ℓ m L w u' *
                      (starRingEnd ℂ) (torusWeylCocycle ℓ m L w u')) := by ring
              _ = omega ℓ ^ (torusSymplecticPairing ℓ m L w u').val *
                    ((‖torusWeylCocycle ℓ m L w u'‖ ^ 2 : ℝ) : ℂ) := by
                  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
              _ = omega ℓ ^ (torusSymplecticPairing ℓ m L w u').val := by
                  rw [torusWeylCocycle_norm]; simp
          have hsh_add : -shiftVec s u' + -shiftVec s w = -shiftVec s (u' + w) := by
            funext i; simp [shiftVec, mul_add]; ring
          calc A u' * A w
              = torusWeyl ℓ m L u' * (torusWeyl ℓ m L (-shiftVec s u') * torusWeyl ℓ m L w) *
                  torusWeyl ℓ m L (-shiftVec s w) := by simp only [A, Matrix.mul_assoc]
            _ = omega ℓ ^ (torusSymplecticPairing ℓ m L w (-shiftVec s u')).val •
                  ((torusWeyl ℓ m L u' * torusWeyl ℓ m L w) *
                   (torusWeyl ℓ m L (-shiftVec s u') * torusWeyl ℓ m L (-shiftVec s w))) := by
                rw [hsw1]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
            _ = (omega ℓ ^ (torusSymplecticPairing ℓ m L w (-shiftVec s u')).val *
                 omega ℓ ^ (torusSymplecticPairing ℓ m L w u').val) • A (u' + w) := by
                rw [torusWeyl_mul, torusWeyl_mul, hsh_add, Matrix.smul_mul, Matrix.mul_smul,
                  smul_smul, smul_smul, mul_assoc, hc_eq]
            _ = omega ℓ ^ (torusSymplecticPairing ℓ m L w (u' - shiftVec s u')).val •
                  A (u' + w) := by
                rw [← omega_pow_zmod_add, show u' - shiftVec s u' = -shiftVec s u' + u' by abel,
                  htor_pair_add_right]
        rw [hphase, show A (u' + w) = torusWeylCocycle ℓ m L (u' + w) (-shiftVec s (u' + w)) •
            torusWeyl ℓ m L ((u' + w) - shiftVec s (u' + w)) by
              simp only [A, torusWeyl_mul, sub_eq_add_neg],
          smul_smul, Matrix.trace_smul, smul_eq_mul, torusWeyl_trace]
        split_ifs with h0
        · -- `z := u' + w` is `shiftVec s`-periodic mod `L`
          have hper : ∀ t q, foldCoord L (shiftVec s (u' + w) (Sum.inl q)) t =
                foldCoord L ((u' + w) (Sum.inl q)) t ∧
              foldCoord L (shiftVec s (u' + w) (Sum.inr q)) t =
                foldCoord L ((u' + w) (Sum.inr q)) t := by
            intro t q
            have hx := (h0 t q).1; have hz := (h0 t q).2
            rw [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply, foldCoord_add, foldCoord_neg,
              ← sub_eq_add_neg] at hx hz
            exact ⟨(eq_of_sub_eq_zero hx).symm, (eq_of_sub_eq_zero hz).symm⟩
          have hc1 : torusWeylCocycle ℓ m L (u' + w) (-shiftVec s (u' + w)) = 1 := by
            unfold torusWeylCocycle
            apply Finset.prod_eq_one; intro t _
            apply Finset.prod_eq_one; intro q _
            simp only [Pi.neg_apply, foldCoord_neg, (hper t q).1, (hper t q).2]
            have h := singleWeylCocycle_neg_self ℓ
              (-foldCoord L ((u' + w) (Sum.inl q)) t) (-foldCoord L ((u' + w) (Sum.inr q)) t)
            simpa [neg_neg] using h
          have hpair0 : torusSymplecticPairing ℓ m L w (u' - shiftVec s u') = 0 := by
            have heq_sub : ∀ t q,
                foldCoord L ((u' - shiftVec s u') (Sum.inl q)) t =
                  foldCoord L ((shiftVec s w - w) (Sum.inl q)) t ∧
                foldCoord L ((u' - shiftVec s u') (Sum.inr q)) t =
                  foldCoord L ((shiftVec s w - w) (Sum.inr q)) t := by
              intro t q
              have hx := (hper t q).1; have hz := (hper t q).2
              simp only [Pi.add_apply, Pi.sub_apply, shiftVec, mul_add,
                sub_eq_add_neg, foldCoord_add, foldCoord_neg] at hx hz ⊢
              exact ⟨by linear_combination -hx, by linear_combination -hz⟩
            have h1 : torusSymplecticPairing ℓ m L w (u' - shiftVec s u') =
                torusSymplecticPairing ℓ m L w (shiftVec s w - w) := by
              unfold torusSymplecticPairing
              apply Finset.sum_congr rfl; intro t _
              apply Finset.sum_congr rfl; intro q _
              rw [(heq_sub t q).1, (heq_sub t q).2]
            rw [h1, sub_eq_add_neg, htor_pair_add_right, htor_pair_neg_right,
              htor_pair_self, neg_zero, add_zero]
            -- Now show `⟨w, shiftVec s w⟩ = 0` using `z = u' + w` being `s`-periodic
            have hw_eq : ∀ t q,
                foldCoord L (w (Sum.inl q)) t =
                  foldCoord L ((u' + w) (Sum.inl q)) t - foldCoord L (u' (Sum.inl q)) t ∧
                foldCoord L (w (Sum.inr q)) t =
                  foldCoord L ((u' + w) (Sum.inr q)) t - foldCoord L (u' (Sum.inr q)) t := by
              intro t q
              simp only [Pi.add_apply, foldCoord_add]
              exact ⟨by ring, by ring⟩
            let z := u' + w
            have hz_per : ∀ t q,
                foldCoord L (shiftVec s z (Sum.inl q)) t = foldCoord L (z (Sum.inl q)) t ∧
                foldCoord L (shiftVec s z (Sum.inr q)) t = foldCoord L (z (Sum.inr q)) t := hper
            have hpair_eq : torusSymplecticPairing ℓ m L w (shiftVec s w) =
                torusSymplecticPairing ℓ m L (z - u') (shiftVec s (z - u')) := by
              have : z - u' = w := by simp [z]
              rw [this]
            have hpair_z : torusSymplecticPairing ℓ m L (z - u') (shiftVec s (z - u')) =
                torusSymplecticPairing ℓ m L z (shiftVec s z) -
                torusSymplecticPairing ℓ m L z (shiftVec s u') -
                torusSymplecticPairing ℓ m L u' (shiftVec s z) +
                torusSymplecticPairing ℓ m L u' (shiftVec s u') := by
              have hsh_sub : shiftVec s (z - u') = shiftVec s z - shiftVec s u' := by
                funext k; simp [shiftVec, sub_eq_add_neg, mul_add]
              rw [hsh_sub, sub_eq_add_neg, sub_eq_add_neg, htor_pair_add_left,
                htor_pair_add_right, htor_pair_add_right, htor_pair_neg_left,
                htor_pair_neg_right, htor_pair_neg_right, htor_pair_neg_left]
              ring
            have hzz : torusSymplecticPairing ℓ m L z (shiftVec s z) = 0 := by
              have : torusSymplecticPairing ℓ m L z (shiftVec s z) =
                  torusSymplecticPairing ℓ m L z z := by
                unfold torusSymplecticPairing
                apply Finset.sum_congr rfl; intro t _
                apply Finset.sum_congr rfl; intro q _
                rw [(hz_per t q).1, (hz_per t q).2]
              rw [this, htor_pair_self]
            have hzu : torusSymplecticPairing ℓ m L z (shiftVec s u') =
                torusSymplecticPairing ℓ m L z u' := by
              have h1' : torusSymplecticPairing ℓ m L (shiftVec s z) (shiftVec s u') =
                  torusSymplecticPairing ℓ m L z (shiftVec s u') := by
                unfold torusSymplecticPairing
                apply Finset.sum_congr rfl; intro t _
                apply Finset.sum_congr rfl; intro q _
                rw [(hz_per t q).1, (hz_per t q).2]
              rw [← h1', htor_pair_shift]
            have huz : torusSymplecticPairing ℓ m L u' (shiftVec s z) =
                torusSymplecticPairing ℓ m L u' z := by
              unfold torusSymplecticPairing
              apply Finset.sum_congr rfl; intro t _
              apply Finset.sum_congr rfl; intro q _
              rw [(hz_per t q).1, (hz_per t q).2]
            have huu : torusSymplecticPairing ℓ m L u' (shiftVec s u') = 0 :=
              hS₀_iso_tor u' hu' (shiftVec s u') (hs_mem u' hu')
            rw [hpair_eq, hpair_z, hzz, hzu, huz, huu, htor_pair_swap z u']
            ring
          rw [hc1, hpair0, ZMod.val_zero, pow_zero, one_mul, one_mul]
          exact Nat.cast_nonneg _
        · simp
      exact hterm_re u hu
    · push Not at hcomm_all
      obtain ⟨u₀, hu₀, hne⟩ := hcomm_all
      have hratio : ∃ ζ : ℂ, ζ ≠ 1 ∧ A u₀ * A w = ζ • (A w * A u₀) := by
        -- Compute commutation phase of `A u₀` and `A w`
        let k := torusSymplecticPairing ℓ m L w u₀ -
          torusSymplecticPairing ℓ m L w (shiftVec s u₀) -
          torusSymplecticPairing ℓ m L (shiftVec s w) u₀ +
          torusSymplecticPairing ℓ m L (shiftVec s w) (shiftVec s u₀)
        refine ⟨omega ℓ ^ k.val, ?_, ?_⟩
        · intro h1; apply hne
          -- If ζ = 1 then they commute
          have hcomm_mat : A u₀ * A w = omega ℓ ^ k.val • (A w * A u₀) := by
            have hc_pair : ∀ x y : PauliVec ℓ d m,
                torusWeyl ℓ m L x * torusWeyl ℓ m L y =
                omega ℓ ^ (torusSymplecticPairing ℓ m L y x).val •
                (torusWeyl ℓ m L y * torusWeyl ℓ m L x) := fun x y => by
              rw [torusWeyl_mul, torusWeyl_mul, torusWeylCocycle_comm_ratio, add_comm, smul_smul]
            calc A u₀ * A w
                = torusWeyl ℓ m L u₀ * (torusWeyl ℓ m L (-shiftVec s u₀) * torusWeyl ℓ m L w) *
                    torusWeyl ℓ m L (-shiftVec s w) := by simp only [A, Matrix.mul_assoc]
              _ = omega ℓ ^ (torusSymplecticPairing ℓ m L w (-shiftVec s u₀)).val •
                    ((torusWeyl ℓ m L u₀ * torusWeyl ℓ m L w) *
                     (torusWeyl ℓ m L (-shiftVec s u₀) * torusWeyl ℓ m L (-shiftVec s w))) := by
                  rw [hc_pair]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
              _ = (omega ℓ ^ (torusSymplecticPairing ℓ m L w (-shiftVec s u₀)).val *
                   omega ℓ ^ (torusSymplecticPairing ℓ m L w u₀).val *
                   omega ℓ ^ (torusSymplecticPairing ℓ m L (-shiftVec s w) (-shiftVec s u₀)).val) •
                    (torusWeyl ℓ m L w * (torusWeyl ℓ m L u₀ * torusWeyl ℓ m L (-shiftVec s w)) *
                     torusWeyl ℓ m L (-shiftVec s u₀)) := by
                  rw [hc_pair u₀ w, hc_pair (-shiftVec s u₀) (-shiftVec s w)]
                  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
                  congr 1; ring
              _ = (omega ℓ ^ (torusSymplecticPairing ℓ m L w (-shiftVec s u₀)).val *
                   omega ℓ ^ (torusSymplecticPairing ℓ m L w u₀).val *
                   omega ℓ ^ (torusSymplecticPairing ℓ m L (-shiftVec s w) (-shiftVec s u₀)).val *
                   omega ℓ ^ (torusSymplecticPairing ℓ m L (-shiftVec s w) u₀).val) •
                    (A w * A u₀) := by
                  rw [hc_pair u₀ (-shiftVec s w)]
                  simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
              _ = omega ℓ ^ k.val • (A w * A u₀) := by
                  rw [← omega_pow_zmod_add, ← omega_pow_zmod_add, ← omega_pow_zmod_add]
                  congr 2
                  simp only [k, htor_pair_neg_left, htor_pair_neg_right]; ring_nf
          rw [hcomm_mat, h1, one_smul]
        · have hc_pair : ∀ x y : PauliVec ℓ d m,
              torusWeyl ℓ m L x * torusWeyl ℓ m L y =
              omega ℓ ^ (torusSymplecticPairing ℓ m L y x).val •
              (torusWeyl ℓ m L y * torusWeyl ℓ m L x) := fun x y => by
            rw [torusWeyl_mul, torusWeyl_mul, torusWeylCocycle_comm_ratio, add_comm, smul_smul]
          calc A u₀ * A w
              = torusWeyl ℓ m L u₀ * (torusWeyl ℓ m L (-shiftVec s u₀) * torusWeyl ℓ m L w) *
                  torusWeyl ℓ m L (-shiftVec s w) := by simp only [A, Matrix.mul_assoc]
            _ = omega ℓ ^ (torusSymplecticPairing ℓ m L w (-shiftVec s u₀)).val •
                  ((torusWeyl ℓ m L u₀ * torusWeyl ℓ m L w) *
                   (torusWeyl ℓ m L (-shiftVec s u₀) * torusWeyl ℓ m L (-shiftVec s w))) := by
                rw [hc_pair]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
            _ = (omega ℓ ^ (torusSymplecticPairing ℓ m L w (-shiftVec s u₀)).val *
                 omega ℓ ^ (torusSymplecticPairing ℓ m L w u₀).val *
                 omega ℓ ^ (torusSymplecticPairing ℓ m L (-shiftVec s w) (-shiftVec s u₀)).val) •
                  (torusWeyl ℓ m L w * (torusWeyl ℓ m L u₀ * torusWeyl ℓ m L (-shiftVec s w)) *
                   torusWeyl ℓ m L (-shiftVec s u₀)) := by
                rw [hc_pair u₀ w, hc_pair (-shiftVec s u₀) (-shiftVec s w)]
                simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
                congr 1; ring
            _ = (omega ℓ ^ (torusSymplecticPairing ℓ m L w (-shiftVec s u₀)).val *
                 omega ℓ ^ (torusSymplecticPairing ℓ m L w u₀).val *
                 omega ℓ ^ (torusSymplecticPairing ℓ m L (-shiftVec s w) (-shiftVec s u₀)).val *
                 omega ℓ ^ (torusSymplecticPairing ℓ m L (-shiftVec s w) u₀).val) •
                  (A w * A u₀) := by
                rw [hc_pair u₀ (-shiftVec s w)]
                simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
            _ = omega ℓ ^ k.val • (A w * A u₀) := by
                rw [← omega_pow_zmod_add, ← omega_pow_zmod_add, ← omega_pow_zmod_add]
                congr 2
                simp only [k, htor_pair_neg_left, htor_pair_neg_right]; ring_nf
      obtain ⟨ζ, hζ, hcomm_ζ⟩ := hratio
      have hPAP : P * A w * P = 0 := by
        have heq : P * A w * P = ζ • (P * A w * P) := by
          calc P * A w * P = (P * A u₀) * A w * P := by rw [hP_mul_g u₀ hu₀]
            _ = P * (A u₀ * A w) * P := by simp only [Matrix.mul_assoc]
            _ = ζ • (P * A w * (A u₀ * P)) := by
                rw [hcomm_ζ]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
            _ = ζ • (P * A w * P) := by rw [hG_mul_eq u₀ hu₀]
        have hzero : (1 - ζ) • (P * A w * P) = 0 := by
          rw [sub_smul, one_smul, ← heq, sub_self]
        exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hζ.symm)
      have htr0 : Matrix.trace (P * A w) = 0 := by
        calc Matrix.trace (P * A w) = Matrix.trace ((P * P) * A w) := by rw [hP_idem]
          _ = Matrix.trace (P * (P * A w)) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace ((P * A w) * P) := Matrix.trace_mul_comm _ _
          _ = 0 := by rw [hPAP, Matrix.trace_zero]
      rw [htr0]; simp
  -- Because `v` is supported in `[0, p)^d` and `L_0 ≥ 2p`, `torusWeyl (doubleOp hd p v) = A v`
  have hcoc_v : torusWeylCocycle ℓ m L v (-shiftVec s v) = 1 := by
    unfold torusWeylCocycle
    apply Finset.prod_eq_one; intro t _
    apply Finset.prod_eq_one; intro q _
    by_cases hv0 : foldCoord L (v (Sum.inl q)) t = 0 ∧ foldCoord L (v (Sum.inr q)) t = 0
    · simp only [hv0.1, hv0.2, singleWeylCocycle]
      split_ifs <;> simp [← mul_pow]
    · have hsh0 : foldCoord L (shiftVec s v (Sum.inl q)) t = 0 ∧
          foldCoord L (shiftVec s v (Sum.inr q)) t = 0 := by
        have hsupp_t : (t ⟨0, by omega⟩).val < p := by
          have hex : ∃ a ∈ (v (Sum.inl q)).coeff.support ∪ (v (Sum.inr q)).coeff.support,
              (∀ i, (a i : ZMod (L i)) = t i) := by
            by_contra h; push Not at h
            apply hv0
            constructor
            · unfold foldCoord; apply Finset.sum_eq_zero; intro a ha
              rw [ite_eq_right (not_forall.mpr (h a (Finset.mem_union_left _ ha)))]
            · unfold foldCoord; apply Finset.sum_eq_zero; intro a ha
              rw [ite_eq_right (not_forall.mpr (h a (Finset.mem_union_right _ ha)))]
          obtain ⟨a, ha, hat⟩ := hex
          have hb : 0 ≤ a ⟨0, by omega⟩ ∧ a ⟨0, by omega⟩ < p := by
            rcases Finset.mem_union.mp ha with ha1 | ha2
            · exact hsupp (Sum.inl q) a ha1 ⟨0, by omega⟩
            · exact hsupp (Sum.inr q) a ha2 ⟨0, by omega⟩
          have hval : ((a ⟨0, by omega⟩ : ZMod (L ⟨0, by omega⟩))).val =
              (a ⟨0, by omega⟩).toNat := by
            have : a ⟨0, by omega⟩ = ((a ⟨0, by omega⟩).toNat : ℤ) :=
              (Int.toNat_of_nonneg hb.1).symm
            conv_lhs => rw [this]
            rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [← hat ⟨0, by omega⟩, hval]; omega
        have hzero_f : ∀ i : Fin m ⊕ Fin m, foldCoord L (shiftVec s v i) t = 0 := by
          intro i
          unfold foldCoord
          apply Finset.sum_eq_zero; intro a ha
          simp only [shiftVec, Finsupp.mem_support_iff, shiftMonomial_mul_coeff] at ha
          have hb := hsupp i (a - s) (Finsupp.mem_support_iff.mpr ha) ⟨0, by omega⟩
          simp only [Pi.sub_apply, s, axisVec, ↓reduceIte] at hb
          apply ite_eq_right
          intro heq
          have h0 := heq ⟨0, by omega⟩
          have hval : ((a ⟨0, by omega⟩ : ZMod (L ⟨0, by omega⟩))).val =
              (a ⟨0, by omega⟩).toNat := by
            have : a ⟨0, by omega⟩ = ((a ⟨0, by omega⟩).toNat : ℤ) :=
              (Int.toNat_of_nonneg (by omega)).symm
            conv_lhs => rw [this]
            rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have : (t ⟨0, by omega⟩).val = (a ⟨0, by omega⟩).toNat := by rw [← h0, hval]
          omega
        exact ⟨hzero_f (Sum.inl q), hzero_f (Sum.inr q)⟩
      simp only [Pi.neg_apply, foldCoord_neg, hsh0.1, hsh0.2, neg_zero, singleWeylCocycle]
      split_ifs <;> simp [← mul_pow]
  have hW_eq_Av : torusWeyl ℓ m L (doubleOp hd p v) = A v := by
    have hd_eq : doubleOp hd p v = v + -shiftVec s v := by
      change v - shiftVec (axisVec d hd p) v = v + -shiftVec s v
      exact sub_eq_add_neg _ _
    rw [hd_eq]; simp only [A, torusWeyl_mul, hcoc_v, one_smul]
  -- Average observable `O = (1/p) ∑_{r=0}^{p-1} (U^r)ᴴ W_L(w) U^r`
  let O : TorusOp ℓ m L := ((p : ℂ)⁻¹) • ∑ r : Fin p, (U ^ r.val)ᴴ * A v * U ^ r.val
  have htr_PO_ge : (1 : ℝ) / (p : ℝ) * (Matrix.trace P).re ≤ (Matrix.trace (P * O)).re := by
    have hv_mem : v ∈ S₀ := by
      apply AddSubgroup.subset_closure
      refine ⟨0, 0, ?_⟩
      simp only [mul_zero, symplecticPow_zero, Matrix.one_mulVec]
      exact (shiftVec_zero v).symm
    have hsum_ge : (Matrix.trace P).re ≤
        (∑ r : Fin p, Matrix.trace (P * ((U ^ r.val)ᴴ * A v * U ^ r.val))).re := by
      rw [Complex.re_sum]
      calc (Matrix.trace P).re
          = (Matrix.trace (P * ((U ^ 0)ᴴ * A v * U ^ 0))).re := by
            rw [hUr_conj_A 0 v, show (circuitPow α 0).M = 1 from rfl, Matrix.one_mulVec,
              hP_mul_g v hv_mem]
        _ ≤ ∑ r : Fin p, (Matrix.trace (P * ((U ^ r.val)ᴴ * A v * U ^ r.val))).re := by
            apply Finset.single_le_sum (f := fun r : Fin p =>
              (Matrix.trace (P * ((U ^ r.val)ᴴ * A v * U ^ r.val))).re) _ (Finset.mem_univ ⟨0, hp⟩)
            intro r _
            rw [hUr_conj_A r.val v]
            exact htr_PA_nonneg _
    simp only [O, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum,
      smul_eq_mul]
    rw [show (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, one_div]
    exact mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (Nat.cast_nonneg p))
  -- Apply `exists_common_onb_of_commuting_unitaries` to `V = Im(P)` and `ops = Up :: List.ofFn Ti`
  let V : Submodule ℂ (EuclideanSpace ℂ (TorusBasis ℓ m L)) :=
    { carrier := {x | P.mulVec x.ofLp = x.ofLp}
      add_mem' := fun {a b} ha hb => by
        change P.mulVec (a.ofLp + b.ofLp) = a.ofLp + b.ofLp
        rw [Matrix.mulVec_add, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        change P.mulVec (c • x.ofLp) = c • x.ofLp
        rw [Matrix.mulVec_smul, hx] }
  let ops : List (TorusOp ℓ m L) := Up :: List.ofFn Ti
  have hops_unit : ∀ B ∈ ops, B * Bᴴ = 1 ∧ Bᴴ * B = 1 := by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact hUp_unit
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB'
      exact torusShift_unitary ℓ m L (ei i)
  have hUp_comm_Ti : ∀ i : Fin d, Up * Ti i = Ti i * Up := by
    intro i
    have hcomm1 : Commute U (Ti i) := implementsOnTorus_comm_torusShift α L U hU (ei i)
    exact (hcomm1.pow_left p).eq
  have hops_comm : ∀ B₁ ∈ ops, ∀ B₂ ∈ ops, B₁ * B₂ = B₂ * B₁ := by
    intro B₁ hB₁ B₂ hB₂
    rcases List.mem_cons.mp hB₁ with rfl | hB₁'
    · rcases List.mem_cons.mp hB₂ with rfl | hB₂'
      · rfl
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB₂'; exact hUp_comm_Ti i
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB₁'
      rcases List.mem_cons.mp hB₂ with rfl | hB₂'
      · exact (hUp_comm_Ti i).symm
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hB₂'; exact torusShift_comm ℓ m L (ei i) (ei j)
  have hV_inv : ∀ B ∈ ops, ∀ x ∈ V, WithLp.toLp 2 (B.mulVec x.ofLp) ∈ V := by
    intro B hB x hx
    have hPB : P * B = B * P := by
      rcases List.mem_cons.mp hB with rfl | hB'
      · exact hUp_comm_P
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB'; exact hTi_comm_P i
    change P.mulVec (B.mulVec x.ofLp) = B.mulVec x.ofLp
    rw [Matrix.mulVec_mulVec, hPB, ← Matrix.mulVec_mulVec, hx]
  let k := Module.finrank ℂ V
  obtain ⟨b, hb_on, hb_mem, hb_eig⟩ :=
    exists_common_onb_of_commuting_unitaries ops hops_unit hops_comm k V rfl hV_inv
  -- Compute `trace (P * M) = ∑ j, expectVal (b j).ofLp M` via ONB of `V` and `Vᗮ`
  let k' := Module.finrank ℂ (Vᗮ)
  obtain ⟨b', hb'_on, hb'_mem, _⟩ :=
    exists_common_onb_of_commuting_unitaries (ι := TorusBasis ℓ m L) []
      (fun _ h => absurd h (List.not_mem_nil)) (fun _ h => absurd h (List.not_mem_nil)) k' (Vᗮ) rfl
      (fun _ h => absurd h (List.not_mem_nil))
  have hk_sum : k + k' = Fintype.card (TorusBasis ℓ m L) := by
    have h := Submodule.finrank_add_finrank_orthogonal V
    simpa [k, k', finrank_euclideanSpace] using h
  have htr_proj : ∀ M : TorusOp ℓ m L,
      Matrix.trace (P * M) = ∑ j : Fin k, expectVal (b j).ofLp M := by
    intro M
    let allb : Fin k ⊕ Fin k' → EuclideanSpace ℂ (TorusBasis ℓ m L) := Sum.elim b b'
    have hallb_on : Orthonormal ℂ allb := by
      rw [orthonormal_iff_ite]
      intro i j
      cases i with
      | inl i =>
        cases j with
        | inl j => simpa [allb] using orthonormal_iff_ite.mp hb_on i j
        | inr j =>
          simp only [allb, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
          exact (hb'_mem j) (b i) (hb_mem i)
      | inr i =>
        cases j with
        | inl j =>
          simp only [allb, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
          exact inner_eq_zero_symm.mpr ((hb'_mem i) (b j) (hb_mem j))
        | inr j => simpa [allb] using orthonormal_iff_ite.mp hb'_on i j
    let e : (Fin k ⊕ Fin k') ≃ TorusBasis ℓ m L :=
      Fintype.equivOfCardEq (by simp [Fintype.card_sum, hk_sum])
    let Q : TorusOp ℓ m L := Matrix.of (fun r c => (allb (e.symm c)).ofLp r)
    have hQhQ : Qᴴ * Q = 1 := by
      ext c₁ c₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h := orthonormal_iff_ite.mp hallb_on (e.symm c₁) (e.symm c₂)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa [Q, dotProduct, Matrix.conjTranspose_apply, e.symm.injective.eq_iff] using h
    have hQQh : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQhQ
    have hP_zero_orth : ∀ j : Fin k', P.mulVec (b' j).ofLp = 0 := by
      intro j
      have hmem_V : WithLp.toLp 2 (P.mulVec (b' j).ofLp) ∈ V := by
        change P.mulVec (P.mulVec (b' j).ofLp) = P.mulVec (b' j).ofLp
        rw [Matrix.mulVec_mulVec, hP_idem]
      have hinner0 : inner ℂ (WithLp.toLp 2 (P.mulVec (b' j).ofLp))
          (WithLp.toLp 2 (P.mulVec (b' j).ofLp)) = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        calc star (P.mulVec (b' j).ofLp) ⬝ᵥ P.mulVec (b' j).ofLp
            = (star (b' j).ofLp ᵥ* Pᴴ) ⬝ᵥ P.mulVec (b' j).ofLp := by rw [Matrix.star_mulVec]
          _ = star (b' j).ofLp ⬝ᵥ (P.mulVec (P.mulVec (b' j).ofLp)) := by
              rw [hP_herm, ← Matrix.dotProduct_mulVec]
          _ = star (b' j).ofLp ⬝ᵥ (P.mulVec (b' j).ofLp) := by
              rw [Matrix.mulVec_mulVec, hP_idem]
          _ = inner ℂ (b' j) (WithLp.toLp 2 (P.mulVec (b' j).ofLp)) := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          _ = 0 := inner_eq_zero_symm.mpr ((hb'_mem j) _ hmem_V)
      exact congr_arg WithLp.ofLp (inner_self_eq_zero.mp hinner0)
    have htrace_eq : Matrix.trace (P * M) = Matrix.trace (Qᴴ * (P * M) * Q) := by
      rw [Matrix.trace_mul_comm (Qᴴ * (P * M)) Q, ← Matrix.mul_assoc, hQQh, Matrix.one_mul]
    rw [htrace_eq]
    unfold Matrix.trace Matrix.diag
    have hsum_e : ∑ c : TorusBasis ℓ m L, (Qᴴ * (P * M) * Q) c c =
        ∑ idx : Fin k ⊕ Fin k', (Qᴴ * (P * M) * Q) (e idx) (e idx) :=
      (Equiv.sum_comp e _).symm
    rw [hsum_e, Fintype.sum_sum_type]
    have hterm : ∀ idx : Fin k ⊕ Fin k',
        (Qᴴ * (P * M) * Q) (e idx) (e idx) =
        expectVal (P.mulVec (allb idx).ofLp) M := by
      intro idx
      have hE : ∀ u : TorusBasis ℓ m L → ℂ, expectVal u M = star u ⬝ᵥ M.mulVec u := by
        intro u
        simp only [expectVal, dotProduct, Matrix.mulVec, Pi.star_apply]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        simp [mul_assoc]
      rw [hE]
      have hcol : (Qᴴ * (P * M) * Q) (e idx) (e idx) =
          star (allb idx).ofLp ⬝ᵥ (P * M).mulVec (allb idx).ofLp := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q, Matrix.of_apply,
          Equiv.symm_apply_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro x _
        ring
      rw [hcol, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show star (allb idx).ofLp ᵥ* P = star (P.mulVec (allb idx).ofLp) by
          rw [Matrix.star_mulVec, hP_herm]]
      cases idx with
      | inl j => rw [show allb (Sum.inl j) = b j from rfl, hb_mem j]
      | inr j => rw [show allb (Sum.inr j) = b' j from rfl, hP_zero_orth j]; simp
    have hsum_k' : ∑ j : Fin k', (Qᴴ * (P * M) * Q) (e (Sum.inr j)) (e (Sum.inr j)) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [hterm (Sum.inr j), show allb (Sum.inr j) = b' j from rfl, hP_zero_orth j]
      simp [expectVal]
    rw [hsum_k', add_zero]
    apply Finset.sum_congr rfl; intro j _
    rw [hterm (Sum.inl j), show allb (Sum.inl j) = b j from rfl, hb_mem j]
  -- Rank `k = (trace P).re > 0`
  have hk_eq_tr : (k : ℝ) = (Matrix.trace P).re := by
    have h1 := htr_proj 1
    rw [Matrix.mul_one] at h1
    have hsum1 : ∑ j : Fin k, expectVal (b j).ofLp 1 = (k : ℂ) := by
      calc ∑ j : Fin k, expectVal (b j).ofLp 1
          = ∑ j : Fin k, inner ℂ (b j) (b j) := by
            apply Finset.sum_congr rfl; intro j _
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
            simp [expectVal, dotProduct, Matrix.one_apply]
        _ = ∑ _j : Fin k, (1 : ℂ) := by
            apply Finset.sum_congr rfl; intro j _
            have h := orthonormal_iff_ite.mp hb_on j j
            simpa using h
        _ = (k : ℂ) := by simp
    rw [h1, hsum1]; simp
  have hk_pos : 0 < k := by
    have htr_pos : 0 < (Matrix.trace P).re := by
      rw [htr_P]
      have hcard_pos : (0 : ℝ) < Fintype.card (TorusBasis ℓ m L) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hG_rpos : (0 : ℝ) < G.card := Nat.cast_pos.mpr hG_pos
      rw [show (Fintype.card (TorusBasis ℓ m L) : ℂ) / (G.card : ℂ) =
        (((Fintype.card (TorusBasis ℓ m L) : ℝ) / (G.card : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
      exact div_pos hcard_pos hG_rpos
    rw [← hk_eq_tr] at htr_pos
    exact_mod_cast htr_pos
  -- Pigeonhole over `j : Fin k` to find a unit joint eigenvector `ϕ ∈ Im(P)` with `Re ⟨ϕ, O ϕ⟩ ≥ 1/p`
  have hex_phi : ∃ j : Fin k, (1 : ℝ) / (p : ℝ) ≤ (expectVal (b j).ofLp O).re := by
    by_contra h
    push Not at h
    have hlt : ∑ j : Fin k, (expectVal (b j).ofLp O).re < ∑ _j : Fin k, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩ (fun j _ => h j)
    rw [← Complex.re_sum, ← htr_proj O, Finset.sum_const, nsmul_eq_mul, Finset.card_fin,
      mul_comm, hk_eq_tr] at hlt
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_phi
  let phi : TorusBasis ℓ m L → ℂ := (b j₀).ofLp
  have hphi_norm : ∑ q, Complex.normSq (phi q) = 1 := by
    have h := orthonormal_iff_ite.mp hb_on j₀ j₀
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at h
    have hre := congr_arg Complex.re h
    simpa [phi, dotProduct, Complex.mul_conj, Complex.re_sum] using hre
  obtain ⟨lam, hUp_phi⟩ := hb_eig Up (List.mem_cons_self ..) j₀
  have hlam_norm : ‖lam‖ = 1 := by
    have h1 : expectVal (Up.mulVec phi) 1 = expectVal phi 1 := by
      have hE1 : ∀ u : TorusBasis ℓ m L → ℂ, expectVal u 1 = star u ⬝ᵥ u := fun u => by
        simp [expectVal, dotProduct, Matrix.one_apply]
      rw [hE1, hE1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUp_unit.2,
        Matrix.vecMul_one]
    rw [hUp_phi] at h1
    have h2 : starRingEnd ℂ lam * lam = 1 := by
      have hphi1 : expectVal phi 1 = 1 := by
        have h := orthonormal_iff_ite.mp hb_on j₀ j₀
        simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at h
        simpa [expectVal, phi, dotProduct, Matrix.one_apply, mul_comm] using h
      have h1' : starRingEnd ℂ lam * lam * expectVal phi 1 = expectVal phi 1 := by
        simpa [expectVal, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm] using h1
      rw [hphi1, mul_one] at h1'; exact h1'
    have hsq : ‖lam‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      simpa [mul_comm, Complex.mul_conj, Complex.normSq_apply] using congr_arg Complex.re h2
    nlinarith [norm_nonneg lam]
  have hTi_phi : ∀ i : Fin d, ∃ τ : ℂ, (Ti i).mulVec phi = τ • phi := fun i =>
    hb_eig (Ti i) (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) j₀
  -- Pick a `p`-th root `μ` of `lam` with `‖μ‖ = 1`
  have hμ_ex : ∃ μ : ℂ, μ ^ p = lam ∧ ‖μ‖ = 1 := by
    have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hlam_norm]; norm_num)
    refine ⟨Complex.exp (Complex.log lam / (p : ℂ)), ?_, ?_⟩
    · rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne'),
        Complex.exp_log hlam_ne]
    · rw [Complex.norm_exp, show (Complex.log lam / (p : ℂ)).re = (Complex.log lam).re / (p : ℝ) by
        rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re],
        Complex.log_re, hlam_norm, Real.log_one, zero_div, Real.exp_zero]
  obtain ⟨μ, hμp, hμ_norm⟩ := hμ_ex
  -- Fourier transform: `ψ_t = ∑ r : Fin p, (μ * ω_p^t)^{-r} U^r phi`
  let eig_t : Fin p → ℂ := fun t => μ * omega p ^ t.val
  have heig_t_norm : ∀ t : Fin p, ‖eig_t t‖ = 1 := fun t => by
    simp [eig_t, norm_pow, hμ_norm, omega_norm]
  have heig_t_pow : ∀ t : Fin p, eig_t t ^ p = lam := fun t => by
    simp only [eig_t, mul_pow, hμp]
    rw [← pow_mul, mul_comm t.val p, pow_mul, omega_pow_self p hp.ne', one_pow, mul_one]
  let psi : Fin p → (TorusBasis ℓ m L → ℂ) := fun t =>
    ∑ r : Fin p, (eig_t t)⁻¹ ^ r.val • (U ^ r.val).mulVec phi
  -- Each `ψ_t` is a joint eigenvector of `U` and all `Ti i`
  have hpsi_U : ∀ t : Fin p, U.mulVec (psi t) = eig_t t • psi t := by
    intro t
    have hne : eig_t t ≠ 0 := norm_ne_zero_iff.mp (by rw [heig_t_norm t]; norm_num)
    simp only [psi, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum, smul_smul]
    have hstep : ∀ r : Fin p, U.mulVec ((U ^ r.val).mulVec phi) = (U ^ (r.val + 1)).mulVec phi := by
      intro r; rw [Matrix.mulVec_mulVec, ← pow_succ']
    simp_rw [hstep]
    refine Finset.sum_bij (fun r _ => ⟨(r.val + 1) % p, Nat.mod_lt _ hp⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ heq
      have h1 : (r₁.val + 1) % p = (r₂.val + 1) % p := congr_arg Fin.val heq
      apply Fin.ext
      by_cases hr₁ : r₁.val + 1 < p <;> by_cases hr₂ : r₂.val + 1 < p
      · rw [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at h1; omega
      · rw [Nat.mod_eq_of_lt hr₁, show r₂.val + 1 = p by omega, Nat.mod_self] at h1; omega
      · rw [show r₁.val + 1 = p by omega, Nat.mod_self, Nat.mod_eq_of_lt hr₂] at h1; omega
      · omega
    · intro r _
      by_cases h0 : r.val = 0
      · refine ⟨⟨p - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; simp [h0, show p - 1 + 1 = p by omega]
      · refine ⟨⟨r.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        dsimp only
        rw [show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt r.isLt]
    · intro r _
      by_cases hlast : r.val + 1 < p
      · simp only [Nat.mod_eq_of_lt hlast, pow_succ']
        congr 1
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      · have hpeq : r.val + 1 = p := by omega
        have hUp_eq : U ^ p = Up := rfl
        rw [hpeq, hUp_eq, hUp_phi, smul_smul]
        simp only [Nat.mod_self, pow_zero]
        congr 1
        rw [← heig_t_pow t]
        have : r.val = p - 1 := by omega
        rw [this, show eig_t t ^ p = eig_t t * eig_t t ^ (p - 1) by
          rw [← pow_succ', show p - 1 + 1 = p by omega]]
        have hc : (eig_t t)⁻¹ ^ (p - 1) * (eig_t t * eig_t t ^ (p - 1)) = eig_t t := by
          calc (eig_t t)⁻¹ ^ (p - 1) * (eig_t t * eig_t t ^ (p - 1))
              = eig_t t * ((eig_t t)⁻¹ * eig_t t) ^ (p - 1) := by rw [mul_pow]; ring
            _ = eig_t t := by rw [inv_mul_cancel₀ hne, one_pow, mul_one]
        rw [hc, mul_one]
        simp only [phi, Matrix.one_mulVec]
  have hpsi_Ti : ∀ (t : Fin p) (i : Fin d), ∃ τ : ℂ, (Ti i).mulVec (psi t) = τ • psi t := by
    intro t i
    obtain ⟨τ, hτ⟩ := hTi_phi i
    refine ⟨τ, ?_⟩
    simp only [psi, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro r _
    have hcomm_r : Ti i * U ^ r.val = U ^ r.val * Ti i :=
      ((show Commute U (Ti i) from implementsOnTorus_comm_torusShift α L U hU (ei i)).symm.pow_right r.val).eq
    rw [Matrix.mulVec_mulVec, hcomm_r, ← Matrix.mulVec_mulVec, hτ, Matrix.mulVec_smul, smul_comm]
  -- Discrete Fourier orthogonality: `∑ t : Fin p, star (eig_t t)⁻¹^r₁ * (eig_t t)⁻¹^r₂ = p * δ_{r₁,r₂}`
  have hfourier : ∀ r₁ r₂ : Fin p,
      ∑ t : Fin p, starRingEnd ℂ ((eig_t t)⁻¹ ^ r₁.val) * ((eig_t t)⁻¹ ^ r₂.val) =
      if r₁ = r₂ then (p : ℂ) else 0 := by
    intro r₁ r₂
    have hμ_inv_norm : ‖μ‖ = 1 := hμ_norm
    have hstar_eq : ∀ t : Fin p,
        starRingEnd ℂ ((eig_t t)⁻¹ ^ r₁.val) * ((eig_t t)⁻¹ ^ r₂.val) =
        μ ^ (r₁.val : ℤ) * μ ^ (-(r₂.val : ℤ)) *
        (omega p ^ (r₁.val - r₂.val : ℤ)) ^ t.val := by
      intro t
      have hne_μ : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ_norm]; norm_num)
      have hne_w : omega p ^ t.val ≠ 0 := norm_ne_zero_iff.mp (by simp [norm_pow, omega_norm])
      have hstar_μ : starRingEnd ℂ μ⁻¹ = μ := by
        have h := Complex.mul_conj μ
        rw [Complex.normSq_eq_norm_sq, hμ_norm] at h
        have h' : μ * starRingEnd ℂ μ = 1 := by simpa using h
        rw [map_inv₀]
        exact inv_eq_of_mul_eq_one_right (by simpa [mul_comm] using h')
      have hstar_w : starRingEnd ℂ ((omega p ^ t.val)⁻¹) = omega p ^ t.val := by
        have hnorm : ‖omega p ^ t.val‖ = 1 := by simp [norm_pow, omega_norm]
        have h := Complex.mul_conj (omega p ^ t.val)
        rw [Complex.normSq_eq_norm_sq, hnorm] at h
        have h' : omega p ^ t.val * starRingEnd ℂ (omega p ^ t.val) = 1 := by simpa using h
        rw [map_inv₀]
        exact inv_eq_of_mul_eq_one_right (by simpa [mul_comm] using h')
      simp only [eig_t, mul_inv, mul_pow, map_mul, map_pow, hstar_μ, hstar_w]
      simp only [zpow_natCast, zpow_neg, inv_pow]
      rw [← pow_mul, ← pow_mul, zpow_sub₀ (omega_ne_zero p), zpow_natCast, zpow_natCast,
        div_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv,
        mul_comm t.val r₁.val, mul_comm t.val r₂.val]
      ring
    simp_rw [hstar_eq, ← Finset.mul_sum]
    split_ifs with heq
    · subst heq
      simp only [sub_self, zpow_zero, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one]
      have hne_μ : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ_norm]; norm_num)
      rw [← zpow_add₀ hne_μ, add_neg_cancel, zpow_zero, one_mul]
    · have : NeZero p := ⟨hp.ne'⟩
      have homega_pow_ne : ∀ k : ℕ, 0 < k → k < p → omega p ^ k ≠ 1 := by
        intro k hk0 hkp hk1
        have hz : ((k : ZMod p)).val = k := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkp]
        rw [← hz] at hk1
        have h0 : (k : ZMod p) = 0 := (omega_pow_zmod_eq_one_iff (k : ZMod p)).mp hk1
        have : (k : ZMod p).val = 0 := by rw [h0, ZMod.val_zero]
        omega
      have hζ_ne : omega p ^ (r₁.val - r₂.val : ℤ) ≠ 1 := by
        intro h1
        have hlt1 := r₁.isLt; have hlt2 := r₂.isLt
        have hne_val : r₁.val ≠ r₂.val := fun h => heq (Fin.ext h)
        by_cases hgt : r₂.val < r₁.val
        · have hpos : r₁.val - r₂.val < p := by omega
          have hpos' : 0 < r₁.val - r₂.val := by omega
          rw [show (r₁.val : ℤ) - (r₂.val : ℤ) = ((r₁.val - r₂.val : ℕ) : ℤ) by omega,
            zpow_natCast] at h1
          exact homega_pow_ne (r₁.val - r₂.val) hpos' hpos h1
        · have hpos : r₂.val - r₁.val < p := by omega
          have hpos' : 0 < r₂.val - r₁.val := by omega
          rw [show (r₁.val : ℤ) - (r₂.val : ℤ) = -((r₂.val - r₁.val : ℕ) : ℤ) by omega,
            zpow_neg, zpow_natCast, inv_eq_one] at h1
          exact homega_pow_ne (r₂.val - r₁.val) hpos' hpos h1
      have hgeom : ∑ t : Fin p, (omega p ^ (r₁.val - r₂.val : ℤ)) ^ t.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun n => (omega p ^ (r₁.val - r₂.val : ℤ)) ^ n)]
        rw [geom_sum_eq hζ_ne]
        have hζp : (omega p ^ (r₁.val - r₂.val : ℤ)) ^ p = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
            omega_pow_self p hp.ne', one_zpow]
        rw [hζp, sub_self, zero_div]
      rw [hgeom, mul_zero]
  -- Parseval for `expectVal (psi t) M`
  have hparseval : ∀ M : TorusOp ℓ m L,
      ∑ t : Fin p, expectVal (psi t) M =
      (p : ℂ) * ∑ r : Fin p, expectVal phi ((U ^ r.val)ᴴ * M * U ^ r.val) := by
    intro M
    have hexp2 : ∀ t : Fin p, expectVal (psi t) M =
        ∑ r₁ : Fin p, ∑ r₂ : Fin p,
          (starRingEnd ℂ ((eig_t t)⁻¹ ^ r₁.val) * (eig_t t)⁻¹ ^ r₂.val) *
          (star ((U ^ r₁.val).mulVec phi) ⬝ᵥ M.mulVec ((U ^ r₂.val).mulVec phi)) := by
      intro t
      have hE : ∀ u : TorusBasis ℓ m L → ℂ, expectVal u M = star u ⬝ᵥ M.mulVec u := by
        intro u
        simp only [expectVal, dotProduct, Matrix.mulVec, Pi.star_apply]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b' _
        simp [mul_assoc]
      rw [hE (psi t)]
      simp only [psi, star_sum, star_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
        sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r₁ _
      apply Finset.sum_congr rfl; intro r₂ _
      simp only [Complex.star_def]; ring
    simp_rw [hexp2]
    rw [Finset.sum_comm]
    calc ∑ r₁ : Fin p, ∑ t : Fin p, ∑ r₂ : Fin p,
            (starRingEnd ℂ ((eig_t t)⁻¹ ^ r₁.val) * (eig_t t)⁻¹ ^ r₂.val) *
            (star ((U ^ r₁.val).mulVec phi) ⬝ᵥ M.mulVec ((U ^ r₂.val).mulVec phi))
        = ∑ r₁ : Fin p, ∑ r₂ : Fin p,
            (∑ t : Fin p, starRingEnd ℂ ((eig_t t)⁻¹ ^ r₁.val) * (eig_t t)⁻¹ ^ r₂.val) *
            (star ((U ^ r₁.val).mulVec phi) ⬝ᵥ M.mulVec ((U ^ r₂.val).mulVec phi)) := by
          apply Finset.sum_congr rfl; intro r₁ _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r₂ _
          rw [Finset.sum_mul]
      _ = ∑ r₁ : Fin p, (p : ℂ) *
            (star ((U ^ r₁.val).mulVec phi) ⬝ᵥ M.mulVec ((U ^ r₁.val).mulVec phi)) := by
          apply Finset.sum_congr rfl; intro r₁ _
          rw [Finset.sum_eq_single r₁]
          · rw [hfourier r₁ r₁, ite_eq_left rfl]
          · intro r₂ _ hne; rw [hfourier r₁ r₂, ite_eq_right (Ne.symm hne), zero_mul]
          · intro h; exact absurd (Finset.mem_univ r₁) h
      _ = (p : ℂ) * ∑ r : Fin p, expectVal phi ((U ^ r.val)ᴴ * M * U ^ r.val) := by
          rw [← Finset.mul_sum]
          refine congr_arg ((p : ℂ) * ·) ?_
          apply Finset.sum_congr rfl; intro r _
          let Ur : TorusOp ℓ m L := U ^ r.val
          have hE' : expectVal phi (Urᴴ * M * Ur) = star phi ⬝ᵥ (Urᴴ * M * Ur).mulVec phi := by
            simp only [expectVal, dotProduct, Matrix.mulVec, Pi.star_apply]
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b' _
            simp [mul_assoc]
          have hmul : star phi ⬝ᵥ (Urᴴ * M * Ur).mulVec phi =
              star (Ur.mulVec phi) ⬝ᵥ M.mulVec (Ur.mulVec phi) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, Matrix.star_mulVec]
          exact (hE'.trans hmul).symm
  -- Evaluate Parseval at `M = A v` and `M = 1`
  have hnorm_sum : ∑ t : Fin p, (expectVal (psi t) 1).re = (p : ℝ) ^ 2 := by
    have h := hparseval 1
    have h1 : ∀ r : Fin p, (U ^ r.val)ᴴ * 1 * U ^ r.val = 1 := fun r => by
      rw [Matrix.mul_one, (implementsOnTorus_pow α L U hU r.val).2.1]
    simp_rw [h1] at h
    have hexp_one_re : ∀ u : TorusBasis ℓ m L → ℂ,
        (expectVal u 1).re = ∑ b, Complex.normSq (u b) := fun u => by
      simp only [expectVal, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have hphi1 : (expectVal phi 1).re = 1 := by rw [hexp_one_re, hphi_norm]
    have hre := congr_arg Complex.re h
    rw [Complex.re_sum, show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum] at hre
    simp_rw [hphi1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hre
    linarith [sq (p : ℝ)]
  have hAv_sum : (1 : ℝ) / (p : ℝ) * ∑ t : Fin p, (expectVal (psi t) 1).re ≤
      ∑ t : Fin p, (expectVal (psi t) (A v)).re := by
    have h := hparseval (A v)
    have hre := congr_arg Complex.re h
    rw [Complex.re_sum, show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hO_c : expectVal phi O =
        ((p : ℝ)⁻¹ : ℂ) * ∑ r : Fin p, expectVal phi ((U ^ r.val)ᴴ * A v * U ^ r.val) := by
      have hexp_smul : ∀ (c : ℂ) (M : TorusOp ℓ m L), expectVal phi (c • M) = c * expectVal phi M := by
        intro c M; simp only [expectVal, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro b' _; ring
      have hexp_sum : ∀ (f : Fin p → TorusOp ℓ m L),
          expectVal phi (∑ r : Fin p, f r) = ∑ r : Fin p, expectVal phi (f r) := by
        intro f; simp only [expectVal, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        calc ∑ b, ∑ b', ∑ r : Fin p, starRingEnd ℂ (phi b) * f r b b' * phi b'
            = ∑ b, ∑ r : Fin p, ∑ b', starRingEnd ℂ (phi b) * f r b b' * phi b' :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : Fin p, ∑ b, ∑ b', starRingEnd ℂ (phi b) * f r b b' * phi b' :=
              Finset.sum_comm
      change expectVal phi ((p : ℂ)⁻¹ • ∑ r : Fin p, (U ^ r.val)ᴴ * A v * U ^ r.val) = _
      rw [hexp_smul, hexp_sum]; push_cast; rfl
    have hO_re : (expectVal phi O).re =
        (p : ℝ)⁻¹ * (∑ r : Fin p, expectVal phi ((U ^ r.val)ᴴ * A v * U ^ r.val)).re := by
      rw [hO_c, show ((p : ℝ)⁻¹ : ℂ) = (((p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsum_ge : (1 : ℝ) ≤ (∑ r : Fin p, expectVal phi ((U ^ r.val)ᴴ * A v * U ^ r.val)).re := by
      have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      rw [hO_re, one_div] at hj₀
      have := mul_le_mul_of_nonneg_left hj₀ hp_rpos.le
      rw [mul_inv_cancel₀ hp_rpos.ne', ← mul_assoc, mul_inv_cancel₀ hp_rpos.ne', one_mul] at this
      exact this
    rw [hnorm_sum, hre]
    have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    calc (1 : ℝ) / (p : ℝ) * (p : ℝ) ^ 2 = (p : ℝ) := by field_simp [hp_rpos.ne']
      _ ≤ (p : ℝ) * (∑ r : Fin p, expectVal phi ((U ^ r.val)ᴴ * A v * U ^ r.val)).re := by
          nlinarith
  -- Pigeonhole over `t : Fin p`
  have hex_t : ∃ t : Fin p, 0 < (expectVal (psi t) 1).re ∧
      (1 : ℝ) / (p : ℝ) * (expectVal (psi t) 1).re ≤ (expectVal (psi t) (A v)).re := by
    by_contra h
    push Not at h
    have hle : ∑ t : Fin p, (expectVal (psi t) (A v)).re ≤
        ∑ t : Fin p, (1 : ℝ) / (p : ℝ) * (expectVal (psi t) 1).re := by
      apply Finset.sum_le_sum; intro t _
      by_cases hpos : 0 < (expectVal (psi t) 1).re
      · exact (h t hpos).le
      · have h0 : psi t = 0 := by
          have hnn : ∀ b, 0 ≤ Complex.normSq (psi t b) := fun b => Complex.normSq_nonneg _
          have heq0 : ∑ b, Complex.normSq (psi t b) = 0 := by
            have h' : (expectVal (psi t) 1).re = ∑ b, Complex.normSq (psi t b) := by
              simp only [expectVal, Matrix.one_apply, mul_ite, mul_one, mul_zero,
                ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
            have hsum_nn : 0 ≤ ∑ b, Complex.normSq (psi t b) :=
              Finset.sum_nonneg (fun b _ => hnn b)
            linarith
          funext b
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn b)).mp heq0 b (Finset.mem_univ b)
          exact Complex.normSq_eq_zero.mp this
        simp [h0, expectVal]
    have hex_pos : ∃ t₀ : Fin p, 0 < (expectVal (psi t₀) 1).re := by
      by_contra h0; push Not at h0
      have hle0 : ∑ t : Fin p, (expectVal (psi t) 1).re ≤ 0 :=
        Finset.sum_nonpos (fun t _ => h0 t)
      rw [hnorm_sum] at hle0
      have : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      linarith
    obtain ⟨t₀, ht₀⟩ := hex_pos
    have hlt : ∑ t : Fin p, (expectVal (psi t) (A v)).re <
        ∑ t : Fin p, (1 : ℝ) / (p : ℝ) * (expectVal (psi t) 1).re := by
      apply Finset.sum_lt_sum
      · intro t _
        by_cases hpos : 0 < (expectVal (psi t) 1).re
        · exact (h t hpos).le
        · have h0 : psi t = 0 := by
            have hnn : ∀ b, 0 ≤ Complex.normSq (psi t b) := fun b => Complex.normSq_nonneg _
            have heq0 : ∑ b, Complex.normSq (psi t b) = 0 := by
              have hsum_nn : 0 ≤ ∑ b, Complex.normSq (psi t b) :=
                Finset.sum_nonneg (fun b _ => hnn b)
              have h' : (expectVal (psi t) 1).re = ∑ b, Complex.normSq (psi t b) := by
                simp only [expectVal, Matrix.one_apply, mul_ite, mul_one, mul_zero,
                  ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
              linarith
            funext b
            exact Complex.normSq_eq_zero.mp
              ((Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn b)).mp heq0 b (Finset.mem_univ b))
          simp [h0, expectVal]
      · exact ⟨t₀, Finset.mem_univ t₀, h t₀ ht₀⟩
    rw [← Finset.mul_sum] at hlt
    linarith
  obtain ⟨t₀, ht₀_pos, ht₀_ge⟩ := hex_t
  let nrm : ℝ := Real.sqrt (expectVal (psi t₀) 1).re
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr ht₀_pos
  let ψ : TorusBasis ℓ m L → ℂ := (nrm : ℂ)⁻¹ • psi t₀
  refine ⟨ψ, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · -- unit norm
      have h1 : ∑ b, Complex.normSq (ψ b) = (nrm ^ 2)⁻¹ * ∑ b, Complex.normSq (psi t₀ b) := by
        simp only [ψ, Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_inv,
          Complex.normSq_ofReal, ← Finset.mul_sum, sq]
      have hns : ∑ b, ‖ψ b‖ ^ 2 = ∑ b, Complex.normSq (ψ b) :=
        Finset.sum_congr rfl fun b _ => (Complex.normSq_eq_norm_sq (ψ b)).symm
      rw [hns, h1, Real.sq_sqrt ht₀_pos.le,
        show ∑ b, Complex.normSq (psi t₀ b) = (expectVal (psi t₀) 1).re by
          simp only [expectVal, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]]
      exact inv_mul_cancel₀ ht₀_pos.ne'
    · -- eigenvector of U
      refine ⟨eig_t t₀, ?_⟩
      change U.mulVec ((nrm : ℂ)⁻¹ • psi t₀) = eig_t t₀ • ((nrm : ℂ)⁻¹ • psi t₀)
      rw [Matrix.mulVec_smul, hpsi_U t₀, smul_comm]
    · -- eigenvector of each `T_i`
      intro i
      obtain ⟨τ, hτ⟩ := hpsi_Ti t₀ i
      refine ⟨τ, ?_⟩
      have hTi_eq : torusShift ℓ m L (fun j => if j = i then (p : ℤ) else 0) = Ti i := rfl
      rw [hTi_eq]
      change (Ti i).mulVec ((nrm : ℂ)⁻¹ • psi t₀) = τ • ((nrm : ℂ)⁻¹ • psi t₀)
      rw [Matrix.mulVec_smul, hτ, smul_comm]
  · -- expectation value lower bound
    rw [hW_eq_Av]
    have hexp_scale : (expectVal ψ (A v)).re = (nrm ^ 2)⁻¹ * (expectVal (psi t₀) (A v)).re := by
      have h : expectVal ψ (A v) = (((nrm ^ 2)⁻¹ : ℝ) : ℂ) * expectVal (psi t₀) (A v) := by
        simp only [ψ, expectVal, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
          Complex.conj_ofReal, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro b' _
        push_cast; ring
      rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hexp_scale, Real.sq_sqrt ht₀_pos.le]
    have := mul_le_mul_of_nonneg_left ht₀_ge (inv_nonneg.mpr ht₀_pos.le)
    calc (1 : ℝ) / (p : ℝ)
        = (expectVal (psi t₀) 1).re⁻¹ * ((1 : ℝ) / (p : ℝ) * (expectVal (psi t₀) 1).re) := by
          field_simp [ht₀_pos.ne']
      _ ≤ (expectVal (psi t₀) 1).re⁻¹ * (expectVal (psi t₀) (A v)).re := this

end FiniteTorus


end CliffordETH
