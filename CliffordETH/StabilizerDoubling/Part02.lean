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
import CliffordETH.StabilizerDoubling.Part01

namespace CliffordETH
open scoped Matrix ComplexOrder
section Doubling
variable {ℓ d m : ℕ}

/-- Pullback of a `WeylState` along a Clifford circuit `β`. -/
noncomputable def pullbackState [Fact (Nat.Prime ℓ)]
    (β : CliffordCircuit ℓ d m) (ω : WeylState ℓ d m) : WeylState ℓ d m where
  val u := β.phase u * ω.val (β.M.mulVec u)
  val_zero := by simp [β.phase_zero, ω.val_zero]
  pos s c := by
    classical
    let q : ℂ := ∑ u ∈ s, ∑ w ∈ s,
      starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
        (β.phase (w - u) * ω.val (β.M.mulVec (w - u)))
    change q.im = 0 ∧ 0 ≤ q.re
    let f : PauliVec ℓ d m → ℂ := fun u => c u * β.phase u
    have hq_eq : q = ∑ u ∈ s, ∑ w ∈ s,
        starRingEnd ℂ (f u) * f w * weylCocycle (-(β.M.mulVec u)) (β.M.mulVec w) *
          ω.val (β.M.mulVec w - β.M.mulVec u) := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro w _
      have hhom := β.phase_hom (-u) w
      rw [β.phase_star, Matrix.mulVec_neg, show -u + w = w - u by abel] at hhom
      simp only [f, map_mul]
      calc
        starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
            (β.phase (w - u) * ω.val (β.M.mulVec (w - u)))
          = starRingEnd ℂ (c u) * c w * (weylCocycle (-u) w * β.phase (w - u)) *
              ω.val (β.M.mulVec (w - u)) := by ring
        _ = starRingEnd ℂ (c u) * c w *
              (starRingEnd ℂ (β.phase u) * β.phase w *
                weylCocycle (-(β.M.mulVec u)) (β.M.mulVec w)) *
              ω.val (β.M.mulVec w - β.M.mulVec u) := by
            rw [← hhom, Matrix.mulVec_sub]
        _ = _ := by ring
    let s' := s.image (β.M.mulVec)
    have hinj : Set.InjOn (β.M.mulVec) (s : Set (PauliVec ℓ d m)) := by
      intro u _ w _ heq
      have := congr_arg (symplecticInv β.M).mulVec heq
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, symplecticInv_mul β.symplectic,
        Matrix.one_mulVec, Matrix.one_mulVec] at this
      exact this
    let c' : PauliVec ℓ d m → ℂ := fun x =>
      if h : ∃ u ∈ s, β.M.mulVec u = x then f h.choose else 0
    have hc'_app : ∀ u ∈ s, c' (β.M.mulVec u) = f u := by
      intro u hu
      have hex : ∃ u' ∈ s, β.M.mulVec u' = β.M.mulVec u := ⟨u, hu, rfl⟩
      simp only [c', dite_eq_left hex]
      congr 1
      exact hinj hex.choose_spec.1 hu hex.choose_spec.2
    have hq_reidx : q = ∑ x ∈ s', ∑ y ∈ s',
        starRingEnd ℂ (c' x) * c' y * weylCocycle (-x) y * ω.val (y - x) := by
      rw [hq_eq]
      symm
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl; intro u hu
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl; intro w hw
      rw [hc'_app u hu, hc'_app w hw]
    rw [hq_reidx]
    exact ω.pos s' c'

/-- Uniform average of a nonempty finite family of `WeylState`s. -/
noncomputable def avgState {p : ℕ} (hp : 0 < p) (ω : Fin p → WeylState ℓ d m) :
    WeylState ℓ d m where
  val u := (p : ℂ)⁻¹ * ∑ r : Fin p, (ω r).val u
  val_zero := by
    simp only [WeylState.val_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne')
  pos s c := by
    have hsum :
        (∑ u ∈ s, ∑ w ∈ s, starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
          ((p : ℂ)⁻¹ * ∑ r : Fin p, (ω r).val (w - u))) =
        ((p : ℝ)⁻¹ : ℂ) * ∑ r : Fin p,
          (∑ u ∈ s, ∑ w ∈ s, starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (ω r).val (w - u)) := by
      have hp_inv : (p : ℂ)⁻¹ = ((p : ℝ)⁻¹ : ℂ) := by push_cast; rfl
      rw [hp_inv]
      simp_rw [Finset.mul_sum]
      calc
        ∑ u ∈ s, ∑ w ∈ s, ∑ r : Fin p,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * ((((p : ℝ)⁻¹ : ℂ)) * (ω r).val (w - u))
          = ∑ u ∈ s, ∑ r : Fin p, ∑ w ∈ s,
              starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * ((((p : ℝ)⁻¹ : ℂ)) * (ω r).val (w - u)) := by
            apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
        _ = ∑ r : Fin p, ∑ u ∈ s, ∑ w ∈ s,
              starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * ((((p : ℝ)⁻¹ : ℂ)) * (ω r).val (w - u)) :=
            Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro r _
            apply Finset.sum_congr rfl; intro u _
            apply Finset.sum_congr rfl; intro w _
            ring
    rw [hsum]
    have hterm_im : ∀ r : Fin p,
        (∑ u ∈ s, ∑ w ∈ s, starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (ω r).val (w - u)).im = 0 :=
      fun r => ((ω r).pos s c).1
    have hterm_re : ∀ r : Fin p,
        0 ≤ (∑ u ∈ s, ∑ w ∈ s, starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (ω r).val (w - u)).re :=
      fun r => ((ω r).pos s c).2
    constructor
    · rw [Complex.mul_im, Complex.im_sum]
      have hre : (((p : ℝ)⁻¹ : ℝ) : ℂ).re = (p : ℝ)⁻¹ := Complex.ofReal_re _
      have him : (((p : ℝ)⁻¹ : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
      have hcast : ((p : ℝ)⁻¹ : ℂ) = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, hre, him]
      simp [hterm_im]
    · rw [Complex.mul_re, Complex.re_sum]
      have hre : (((p : ℝ)⁻¹ : ℝ) : ℂ).re = (p : ℝ)⁻¹ := Complex.ofReal_re _
      have him : (((p : ℝ)⁻¹ : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
      have hcast : ((p : ℝ)⁻¹ : ℂ) = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, hre, him, zero_mul, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (Finset.sum_nonneg fun r _ => hterm_re r)

/-- Key cocycle identity for a commuting quadruple of vectors:
`θ(a, b) θ(c, d) θ(a+b, c+d) = θ(a, c) θ(b, d) θ(a+c, b+d)`. -/
lemma weylCocycle_comm_quad [Fact (Nat.Prime ℓ)]
    (a b c d : PauliVec ℓ d m)
    (hbc : symplecticPairing b c = 0) :
    weylCocycle a b * weylCocycle c d * weylCocycle (a + b) (c + d) =
      weylCocycle a c * weylCocycle b d * weylCocycle (a + c) (b + d) := by
  have h1 := weylCocycle_cocycle a b (c + d)
  have h2 := weylCocycle_cocycle b c d
  have h3 := weylCocycle_cocycle c b d
  have h4 := weylCocycle_cocycle a c (b + d)
  have hbc_c := weylCocycle_comm hbc
  have hbc_add : b + c = c + b := add_comm b c
  rw [hbc_add] at h2
  have hcancel : weylCocycle a (b + (c + d)) = weylCocycle a (c + (b + d)) := by
    rw [show b + (c + d) = c + (b + d) by abel]
  calc
    weylCocycle a b * weylCocycle c d * weylCocycle (a + b) (c + d)
      = weylCocycle c d * (weylCocycle a b * weylCocycle (a + b) (c + d)) := by ring
    _ = weylCocycle c d * (weylCocycle b (c + d) * weylCocycle a (b + (c + d))) := by rw [h1]
    _ = (weylCocycle c d * weylCocycle b (c + d)) * weylCocycle a (c + (b + d)) := by
        rw [hcancel]; ring
    _ = (weylCocycle b c * weylCocycle (c + b) d) * weylCocycle a (c + (b + d)) := by rw [← h2]
    _ = (weylCocycle c b * weylCocycle (c + b) d) * weylCocycle a (c + (b + d)) := by rw [hbc_c]
    _ = (weylCocycle b d * weylCocycle c (b + d)) * weylCocycle a (c + (b + d)) := by rw [h3]
    _ = weylCocycle b d * (weylCocycle c (b + d) * weylCocycle a (c + (b + d))) := by ring
    _ = weylCocycle b d * (weylCocycle a c * weylCocycle (a + c) (b + d)) := by rw [← h4]
    _ = weylCocycle a c * weylCocycle b d * weylCocycle (a + c) (b + d) := by ring

/-- The isotropic subgroup generated by the `pℤ^d × pℤ` sub-orbit of `v`. -/
noncomputable def isotropicSubgroup (α : CliffordCircuit ℓ d m) (v : PauliVec ℓ d m) (p : ℕ) :
    AddSubgroup (PauliVec ℓ d m) :=
  AddSubgroup.closure
    { u | ∃ (j : Fin d → ℤ) (k : ℤ),
        u = shiftVec (fun r => (p : ℤ) * j r) ((symplecticPow α.M ((p : ℤ) * k)).mulVec v) }

lemma symplecticPairing_add_left (u₁ u₂ w : PauliVec ℓ d m) :
    symplecticPairing (u₁ + u₂) w = symplecticPairing u₁ w + symplecticPairing u₂ w := by
  simp only [symplecticPairing_eq_coeff_zero, sympForm, Pi.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]
  rfl

lemma symplecticPairing_add_right (u w₁ w₂ : PauliVec ℓ d m) :
    symplecticPairing u (w₁ + w₂) = symplecticPairing u w₁ + symplecticPairing u w₂ := by
  simp only [symplecticPairing_eq_coeff_zero, sympForm, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
  rfl

lemma symplecticPairing_zero_left (w : PauliVec ℓ d m) :
    symplecticPairing 0 w = 0 := by
  simp [symplecticPairing_eq_coeff_zero, sympForm]

lemma symplecticPairing_zero_right (u : PauliVec ℓ d m) :
    symplecticPairing u 0 = 0 := by
  simp [symplecticPairing_eq_coeff_zero, sympForm]

lemma symplecticPairing_neg_left (u w : PauliVec ℓ d m) :
    symplecticPairing (-u) w = -symplecticPairing u w := by
  simp only [symplecticPairing_eq_coeff_zero, sympForm, Pi.neg_apply, map_neg, neg_mul,
    Finset.sum_neg_distrib]
  rfl

lemma symplecticPairing_neg_right (u w : PauliVec ℓ d m) :
    symplecticPairing u (-w) = -symplecticPairing u w := by
  simp only [symplecticPairing_eq_coeff_zero, sympForm, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]
  rfl

lemma isotropicSubgroup_comm {α : CliffordCircuit ℓ d m} {v : PauliVec ℓ d m} {p : ℕ}
    (hiso : ∀ (j₁ j₂ : Fin d → ℤ) (k₁ k₂ : ℤ),
      symplecticPairing
        (shiftVec (fun r => (p : ℤ) * j₁ r) ((symplecticPow α.M ((p : ℤ) * k₁)).mulVec v))
        (shiftVec (fun r => (p : ℤ) * j₂ r) ((symplecticPow α.M ((p : ℤ) * k₂)).mulVec v)) = 0)
    {a b : PauliVec ℓ d m}
    (ha : a ∈ isotropicSubgroup α v p) (hb : b ∈ isotropicSubgroup α v p) :
    symplecticPairing a b = 0 := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j₁, k₁, rfl⟩ := hx
    induction hb using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j₂, k₂, rfl⟩ := hy
      exact hiso j₁ j₂ k₁ k₂
    | zero => exact symplecticPairing_zero_right _
    | add y₁ y₂ _ _ ih1 ih2 => rw [symplecticPairing_add_right, ih1, ih2, add_zero]
    | neg y _ ih => rw [symplecticPairing_neg_right, ih, neg_zero]
  | zero => exact symplecticPairing_zero_left _
  | add x₁ x₂ _ _ ih1 ih2 => rw [symplecticPairing_add_left, ih1, ih2, add_zero]
  | neg x _ ih => rw [symplecticPairing_neg_left, ih, neg_zero]

lemma isotropicSubgroup_shift_mem {α : CliffordCircuit ℓ d m} {v : PauliVec ℓ d m} {p : ℕ}
    (a : Fin d → ℤ) {u : PauliVec ℓ d m} (hu : u ∈ isotropicSubgroup α v p) :
    shiftVec (fun r => (p : ℤ) * a r) u ∈ isotropicSubgroup α v p := by
  induction hu using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, k, rfl⟩ := hx
    apply AddSubgroup.subset_closure
    refine ⟨a + j, k, ?_⟩
    rw [shiftVec_shiftVec]
    congr 1; funext r; simp [mul_add]
  | zero =>
    have : shiftVec (fun r => (p : ℤ) * a r) (0 : PauliVec ℓ d m) = 0 := by
      funext i; simp [shiftVec]
    rw [this]; exact (isotropicSubgroup α v p).zero_mem
  | add x y _ _ ihx ihy =>
    have : shiftVec (fun r => (p : ℤ) * a r) (x + y) =
        shiftVec (fun r => (p : ℤ) * a r) x + shiftVec (fun r => (p : ℤ) * a r) y := by
      funext i; simp [shiftVec, mul_add]
    rw [this]; exact (isotropicSubgroup α v p).add_mem ihx ihy
  | neg x _ ihx =>
    have : shiftVec (fun r => (p : ℤ) * a r) (-x) =
        -shiftVec (fun r => (p : ℤ) * a r) x := by
      funext i; simp [shiftVec, mul_neg]
    rw [this]; exact (isotropicSubgroup α v p).neg_mem ihx

lemma isotropicSubgroup_mulVec_mem {α : CliffordCircuit ℓ d m} {v : PauliVec ℓ d m} {p : ℕ}
    (k : ℤ) {u : PauliVec ℓ d m} (hu : u ∈ isotropicSubgroup α v p) :
    (symplecticPow α.M ((p : ℤ) * k)).mulVec u ∈ isotropicSubgroup α v p := by
  induction hu using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, k', rfl⟩ := hx
    apply AddSubgroup.subset_closure
    refine ⟨j, k + k', ?_⟩
    rw [shiftVec_mulVec, Matrix.mulVec_mulVec, ← symplecticPow_add α.symplectic]
    congr 3; ring
  | zero =>
    rw [Matrix.mulVec_zero]; exact (isotropicSubgroup α v p).zero_mem
  | add x y _ _ ihx ihy =>
    rw [Matrix.mulVec_add]; exact (isotropicSubgroup α v p).add_mem ihx ihy
  | neg x _ ihx =>
    rw [Matrix.mulVec_neg]; exact (isotropicSubgroup α v p).neg_mem ihx

/-- Construct the `α`-invariant, `pℤ^d`-invariant `WeylState` with `Re ω(doubleOp v) ≥ 1/p`
from an isotropic `pℤ^d × pℤ` sub-orbit of `v`. -/
theorem exists_invariant_state_doubled [Fact (Nat.Prime ℓ)]
    (hd : 1 ≤ d) (α : CliffordCircuit ℓ d m) (v : PauliVec ℓ d m) (hv_ne : v ≠ 0)
    {p : ℕ} (hp : 0 < p)
    (hdisj : ∀ a : Fin d → ℤ, (∃ i, (v i).coeff a ≠ 0) →
      ∀ i, ((shiftVec (axisVec d hd p) v) i).coeff a = 0)
    (hiso : ∀ (j₁ j₂ : Fin d → ℤ) (k₁ k₂ : ℤ),
      symplecticPairing
        (shiftVec (fun r => (p : ℤ) * j₁ r) ((symplecticPow α.M ((p : ℤ) * k₁)).mulVec v))
        (shiftVec (fun r => (p : ℤ) * j₂ r) ((symplecticPow α.M ((p : ℤ) * k₂)).mulVec v)) = 0) :
    let w := doubleOp hd p v
    ∃ ω : WeylState ℓ d m,
      IsCircuitInvariant α ω ∧
      IsSublatticeTransInvariant p ω ∧
      (1 : ℝ) / (p : ℝ) ≤ (ω.val w).re ∧
      ∃ ω' : WeylState ℓ d m, IsCircuitInvariant α ω' ∧ ω'.val w ≠ ω.val w := by
  classical
  intro w
  let s := axisVec d hd p
  let S₀ := isotropicSubgroup α v p
  let S := S₀.map (doubleOp hd p)
  have hS_inj : Function.Injective (doubleOp (ℓ := ℓ) (m := m) hd p) :=
    doubleOp_injective hd hp
  have hs_shift : ∀ u ∈ S₀, shiftVec s u ∈ S₀ := by
    intro u hu
    have : s = fun r => (p : ℤ) * (if r = ⟨0, hd⟩ then 1 else 0) := by
      funext r; simp [s, axisVec]
    rw [this]; exact isotropicSubgroup_shift_mem _ hu
  let χ : PauliVec ℓ d m → ℂ := fun x =>
    if h : ∃ u ∈ S₀, doubleOp hd p u = x then
      starRingEnd ℂ (weylCocycle h.choose (-shiftVec s h.choose))
    else 0
  have hχ_app : ∀ u ∈ S₀, χ (doubleOp hd p u) = starRingEnd ℂ (weylCocycle u (-shiftVec s u)) := by
    intro u hu
    have hex : ∃ u' ∈ S₀, doubleOp hd p u' = doubleOp hd p u := ⟨u, hu, rfl⟩
    simp only [χ, dite_eq_left hex]
    have heq : hex.choose = u := hS_inj hex.choose_spec.2
    rw [heq]
  have hχ_zero : χ 0 = 1 := by
    have := hχ_app 0 S₀.zero_mem
    simpa [shiftVec] using this
  have hχ_star : ∀ x ∈ S, χ (-x) = starRingEnd ℂ (χ x) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [← map_neg, hχ_app (-u) (S₀.neg_mem hu), hχ_app u hu]
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [weylCocycle_star]
    have hcomm : symplecticPairing (-shiftVec s u) u = 0 := by
      rw [symplecticPairing_neg_left, isotropicSubgroup_comm hiso (hs_shift u hu) hu, neg_zero]
    have hneg_sh : -shiftVec s (-u) = shiftVec s u := by
      funext i; simp [shiftVec, mul_neg]
    rw [hneg_sh, neg_neg, weylCocycle_comm hcomm]
  have hχ_hom : ∀ x ∈ S, ∀ y ∈ S, χ x * χ y = weylCocycle x y * χ (x + y) := by
    intro x hx y hy
    obtain ⟨u₁, hu₁, rfl⟩ := hx
    obtain ⟨u₂, hu₂, rfl⟩ := hy
    rw [← map_add, hχ_app u₁ hu₁, hχ_app u₂ hu₂, hχ_app (u₁ + u₂) (S₀.add_mem hu₁ hu₂)]
    have hcomm_bc : symplecticPairing (-shiftVec s u₁) u₂ = 0 := by
      rw [symplecticPairing_neg_left, isotropicSubgroup_comm hiso (hs_shift u₁ hu₁) hu₂, neg_zero]
    have hquad := weylCocycle_comm_quad u₁ (-shiftVec s u₁) u₂ (-shiftVec s u₂) hcomm_bc
    have hsh_add : -shiftVec s u₁ + -shiftVec s u₂ = -shiftVec s (u₁ + u₂) := by
      funext i; simp [shiftVec, mul_add]; ring
    have hd1 : u₁ + -shiftVec s u₁ = doubleOp hd p u₁ := by
      rw [doubleOp_apply, sub_eq_add_neg]
    have hd2 : u₂ + -shiftVec s u₂ = doubleOp hd p u₂ := by
      rw [doubleOp_apply, sub_eq_add_neg]
    rw [hsh_add, hd1, hd2] at hquad
    have hcancel : weylCocycle u₁ u₂ * weylCocycle (-shiftVec s u₁) (-shiftVec s u₂) = 1 := by
      have hsh : weylCocycle (-shiftVec s u₁) (-shiftVec s u₂) = weylCocycle (-u₁) (-u₂) := by
        have h1 : -shiftVec s u₁ = shiftVec s (-u₁) := by funext i; simp [shiftVec, mul_neg]
        have h2 : -shiftVec s u₂ = shiftVec s (-u₂) := by funext i; simp [shiftVec, mul_neg]
        rw [h1, h2, weylCocycle_shiftVec]
      rw [hsh]
      have hcomm12 : symplecticPairing (-u₂) (-u₁) = 0 := by
        rw [symplecticPairing_neg_left, symplecticPairing_neg_right, neg_neg,
          isotropicSubgroup_comm hiso hu₂ hu₁]
      rw [← weylCocycle_comm hcomm12, ← weylCocycle_star]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, weylCocycle_norm]; norm_num
    rw [hcancel, one_mul] at hquad
    have hstar_quad := congr_arg (starRingEnd ℂ) hquad
    simp only [map_mul] at hstar_quad
    have hmul : weylCocycle (doubleOp hd p u₁) (doubleOp hd p u₂) *
        starRingEnd ℂ (weylCocycle (doubleOp hd p u₁) (doubleOp hd p u₂)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, weylCocycle_norm]; norm_num
    calc
      starRingEnd ℂ (weylCocycle u₁ (-shiftVec s u₁)) *
          starRingEnd ℂ (weylCocycle u₂ (-shiftVec s u₂))
        = (weylCocycle (doubleOp hd p u₁) (doubleOp hd p u₂) *
            starRingEnd ℂ (weylCocycle (doubleOp hd p u₁) (doubleOp hd p u₂))) *
          (starRingEnd ℂ (weylCocycle u₁ (-shiftVec s u₁)) *
            starRingEnd ℂ (weylCocycle u₂ (-shiftVec s u₂))) := by rw [hmul, one_mul]
      _ = weylCocycle (doubleOp hd p u₁) (doubleOp hd p u₂) *
          (starRingEnd ℂ (weylCocycle u₁ (-shiftVec s u₁)) *
            starRingEnd ℂ (weylCocycle u₂ (-shiftVec s u₂)) *
            starRingEnd ℂ (weylCocycle (doubleOp hd p u₁) (doubleOp hd p u₂))) := by ring
      _ = weylCocycle (doubleOp hd p u₁) (doubleOp hd p u₂) *
            starRingEnd ℂ (weylCocycle (u₁ + u₂) (-shiftVec s (u₁ + u₂))) := by rw [hstar_quad]
  let ω₀ : WeylState ℓ d m := stabilizerState S χ hχ_zero hχ_star hχ_hom
  have hω₀_trans : IsSublatticeTransInvariant p ω₀ := by
    intro a x
    simp only [ω₀, stabilizerState]
    have hmem_iff : shiftVec (fun i => (p : ℤ) * a i) x ∈ S ↔ x ∈ S := by
      constructor
      · intro h
        obtain ⟨u, hu, heq⟩ := h
        refine ⟨shiftVec (fun i => (p : ℤ) * (-a i)) u, isotropicSubgroup_shift_mem (-a) hu, ?_⟩
        rw [doubleOp_shiftVec, heq, shiftVec_shiftVec]
        have : (fun i => (p : ℤ) * (-a i)) + (fun i => (p : ℤ) * a i) = 0 := by
          funext i; simp [mul_neg]
        rw [this, shiftVec_zero]
      · intro h
        obtain ⟨u, hu, rfl⟩ := h
        exact ⟨shiftVec (fun i => (p : ℤ) * a i) u, isotropicSubgroup_shift_mem a hu,
          doubleOp_shiftVec hd p _ u⟩
    by_cases hx : x ∈ S
    · obtain ⟨u, hu, rfl⟩ := hx
      rw [ite_eq_left (hmem_iff.mpr ⟨u, hu, rfl⟩), ite_eq_left ⟨u, hu, rfl⟩,
        ← doubleOp_shiftVec, hχ_app _ (isotropicSubgroup_shift_mem a hu), hχ_app u hu]
      congr 1
      have hcomm_sh : -shiftVec s (shiftVec (fun i => (p : ℤ) * a i) u) =
          shiftVec (fun i => (p : ℤ) * a i) (-shiftVec s u) := by
        have hneg : ∀ y : PauliVec ℓ d m, -shiftVec (fun i => (p : ℤ) * a i) y =
            shiftVec (fun i => (p : ℤ) * a i) (-y) := fun y => by
          funext i; simp [shiftVec, mul_neg]
        rw [← hneg, shiftVec_shiftVec, shiftVec_shiftVec, add_comm]
      rw [hcomm_sh, weylCocycle_shiftVec]
    · rw [ite_eq_right (mt hmem_iff.mp hx), ite_eq_right hx]
  have hω₀_pow_p : IsCircuitInvariant (circuitPow α p) ω₀ := by
    intro x
    simp only [ω₀, stabilizerState]
    have hMp : (circuitPow α p).M = symplecticPow α.M ((p : ℤ) * 1) := by
      rw [circuitPow_M, mul_one, symplecticPow_natCast]
    have hmem_iff : (circuitPow α p).M.mulVec x ∈ S ↔ x ∈ S := by
      rw [hMp]
      constructor
      · intro h
        obtain ⟨u, hu, heq⟩ := h
        refine ⟨(symplecticPow α.M ((p : ℤ) * (-1))).mulVec u,
          isotropicSubgroup_mulVec_mem (-1) hu, ?_⟩
        rw [← doubleOp_mulVec, heq, Matrix.mulVec_mulVec, ← symplecticPow_add α.symplectic]
        have : (p : ℤ) * (-1) + (p : ℤ) * 1 = 0 := by ring
        rw [this, symplecticPow_zero, Matrix.one_mulVec]
      · intro h
        obtain ⟨u, hu, rfl⟩ := h
        exact ⟨(symplecticPow α.M ((p : ℤ) * 1)).mulVec u,
          isotropicSubgroup_mulVec_mem 1 hu, (doubleOp_mulVec hd p _ u).symm⟩
    by_cases hx : x ∈ S
    · obtain ⟨u, hu, rfl⟩ := hx
      rw [ite_eq_left (hmem_iff.mpr ⟨u, hu, rfl⟩), ite_eq_left ⟨u, hu, rfl⟩,
        doubleOp_mulVec, hχ_app _ (by rw [hMp]; exact isotropicSubgroup_mulVec_mem 1 hu),
        hχ_app u hu]
      exact circuitPow_phase_doubleOp_star (circuitPow α p) hd p u
    · rw [ite_eq_right (mt hmem_iff.mp hx), ite_eq_right hx, mul_zero]
  let ωs : Fin p → WeylState ℓ d m := fun r => pullbackState (circuitPow α r.val) ω₀
  let ω := avgState hp ωs
  have hdisj_w : weylCocycle v (-shiftVec s v) = 1 :=
    weylCocycle_disjoint fun a ha i => by
      have h0 : (shiftVec s v i).coeff a = 0 := hdisj a ha i
      change (-(shiftVec s v i)).coeff a = 0
      rw [show (-(shiftVec s v i)).coeff a = -(shiftVec s v i).coeff a by simp]
      rw [h0, neg_zero]
  have hre_ge : (1 : ℝ) / (p : ℝ) ≤ (ω.val w).re := by
    have hv_mem : v ∈ S₀ := by
      apply AddSubgroup.subset_closure
      refine ⟨0, 0, ?_⟩
      simp only [mul_zero, symplecticPow_zero, Matrix.one_mulVec]
      exact (shiftVec_zero v).symm
    have hterm_nonneg : ∀ r : Fin p, (ωs r).val w = 0 ∨ (ωs r).val w = 1 := by
      intro r
      simp only [ωs, pullbackState, ω₀, stabilizerState]
      by_cases hm : (circuitPow α r.val).M.mulVec w ∈ S
      · right
        rw [ite_eq_left hm]
        obtain ⟨u, hu, heq⟩ := hm
        rw [show w = doubleOp hd p v from rfl, doubleOp_mulVec] at heq
        have hu_eq : u = (circuitPow α r.val).M.mulVec v := hS_inj heq
        rw [show w = doubleOp hd p v from rfl, doubleOp_mulVec,
          hχ_app _ (hu_eq ▸ hu),
          circuitPow_phase_doubleOp_star (circuitPow α r.val) hd p v,
          hdisj_w, map_one]
      · left; rw [ite_eq_right hm, mul_zero]
    have h0_eq : (ωs ⟨0, hp⟩).val w = 1 := by
      change (circuitPow α 0).phase w * ω₀.val ((circuitPow α 0).M.mulVec w) = 1
      change (1 : ℂ) * ω₀.val ((1 : Matrix _ _ _).mulVec w) = 1
      rw [one_mul, Matrix.one_mulVec]
      simp only [ω₀, stabilizerState]
      rw [ite_eq_left ⟨v, hv_mem, rfl⟩, show w = doubleOp hd p v from rfl,
        hχ_app v hv_mem, hdisj_w, map_one]
    have hsum_ge : (1 : ℝ) ≤ (∑ r : Fin p, (ωs r).val w).re := by
      rw [Complex.re_sum]
      calc
        (1 : ℝ) = ((ωs ⟨0, hp⟩).val w).re := by rw [h0_eq]; simp
        _ ≤ ∑ r : Fin p, ((ωs r).val w).re := by
            apply Finset.single_le_sum (f := fun r : Fin p => ((ωs r).val w).re)
              (fun r _ => ?_) (Finset.mem_univ ⟨0, hp⟩)
            rcases hterm_nonneg r with h | h <;> simp [h]
    change (1 : ℝ) / (p : ℝ) ≤ ((p : ℂ)⁻¹ * ∑ r : Fin p, (ωs r).val w).re
    rw [show (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re]
    have hre : (((p : ℝ)⁻¹ : ℝ) : ℂ).re = (p : ℝ)⁻¹ := Complex.ofReal_re _
    have him : (((p : ℝ)⁻¹ : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
    rw [hre, him, zero_mul, sub_zero, one_div]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (Nat.cast_nonneg p))
  refine ⟨ω, ?_, ?_, hre_ge, tracialState, tracialState_invariant α, ?_⟩
  · -- IsCircuitInvariant α ω
    intro x
    change α.phase x * ((p : ℂ)⁻¹ * ∑ r : Fin p, (ωs r).val (α.M.mulVec x)) =
      (p : ℂ)⁻¹ * ∑ r : Fin p, (ωs r).val x
    rw [← mul_assoc, mul_comm (α.phase x) (p : ℂ)⁻¹, mul_assoc, Finset.mul_sum]
    congr 1
    have hshift : ∀ r : ℕ,
        α.phase x * (circuitPow α r).phase (α.M.mulVec x) *
          ω₀.val ((circuitPow α r).M.mulVec (α.M.mulVec x)) =
        (circuitPow α (r + 1)).phase x * ω₀.val ((circuitPow α (r + 1)).M.mulVec x) := by
      intro r
      have hcomm : (circuitPow α r).M.mulVec (α.M.mulVec x) =
          (α.M * (circuitPow α r).M).mulVec x := by
        rw [Matrix.mulVec_mulVec, circuitPow_M α r, ← pow_succ, pow_succ', ← circuitPow_M α r]
      have hphase_eq : (circuitPow α (r + 1)).phase x =
          α.phase x * (circuitPow α r).phase (α.M.mulVec x) := by
        clear hcomm
        induction r generalizing x with
        | zero => simp [circuitPow]
        | succ r ih =>
          change (circuitPow α (r + 1)).phase x * α.phase ((circuitPow α (r + 1)).M.mulVec x) =
            α.phase x * ((circuitPow α r).phase (α.M.mulVec x) *
              α.phase ((circuitPow α r).M.mulVec (α.M.mulVec x)))
          rw [ih x, circuitPow_M α (r + 1), circuitPow_M α r, Matrix.mulVec_mulVec,
            ← pow_succ, pow_succ', ← Matrix.mulVec_mulVec]
          ring
      rw [hphase_eq]
      change _ = _ * ω₀.val ((α.M * (circuitPow α r).M).mulVec x)
      rw [hcomm]
    have hsum_eq : ∑ r : Fin p, α.phase x * (ωs r).val (α.M.mulVec x) =
        ∑ r ∈ Finset.range p, (circuitPow α (r + 1)).phase x *
          ω₀.val ((circuitPow α (r + 1)).M.mulVec x) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro r _
      simpa only [ωs, pullbackState, mul_assoc] using hshift r.val
    rw [hsum_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_bij (fun r _ => ⟨(r.val + 1) % p, Nat.mod_lt _ hp⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r1 _ r2 _ heq
      ext
      have h := congr_arg Fin.val heq
      dsimp only at h
      have hr1 := r1.isLt; have hr2 := r2.isLt
      by_cases h1 : r1.val + 1 < p <;> by_cases h2 : r2.val + 1 < p
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
      · have : r2.val + 1 = p := by omega
        rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at h; omega
      · have : r1.val + 1 = p := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
      · omega
    · intro r _
      refine ⟨⟨(r.val + p - 1) % p, Nat.mod_lt _ hp⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp only
      have hr := r.isLt
      by_cases h0 : r.val = 0
      · simp [h0, Nat.sub_add_cancel hp]
      · have hpos : 0 < r.val := Nat.pos_of_ne_zero h0
        have : r.val + p - 1 = (r.val - 1) + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show r.val - 1 < p by omega),
          Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hr]
    · intro r _
      dsimp only [ωs, pullbackState]
      by_cases hlt : r.val + 1 < p
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : r.val + 1 = p := by omega
        rw [heq, Nat.mod_self]
        change (circuitPow α p).phase x * ω₀.val ((circuitPow α p).M.mulVec x) =
          (1 : ℂ) * ω₀.val ((1 : Matrix _ _ _).mulVec x)
        rw [one_mul, Matrix.one_mulVec]
        exact hω₀_pow_p x
  · -- IsSublatticeTransInvariant p ω
    intro a x
    change (p : ℂ)⁻¹ * ∑ r : Fin p, (ωs r).val (shiftVec (fun i => (p : ℤ) * a i) x) =
      (p : ℂ)⁻¹ * ∑ r : Fin p, (ωs r).val x
    congr 1
    apply Finset.sum_congr rfl; intro r _
    change (circuitPow α r.val).phase (shiftVec (fun i => (p : ℤ) * a i) x) *
        ω₀.val ((circuitPow α r.val).M.mulVec (shiftVec (fun i => (p : ℤ) * a i) x)) =
      (circuitPow α r.val).phase x * ω₀.val ((circuitPow α r.val).M.mulVec x)
    rw [(circuitPow α r.val).phase_shift, shiftVec_mulVec, hω₀_trans a]
  · -- tracialState.val w ≠ ω.val w
    have hw_ne : w ≠ 0 := by
      intro h
      exact hv_ne (hS_inj (by simpa [w] using h))
    simp only [tracialState, stabilizerState, AddSubgroup.mem_bot, hw_ne, ↓reduceIte]
    intro heq
    have hre0 : (ω.val w).re = 0 := by rw [← heq]; simp
    have hpos : (0 : ℝ) < (1 : ℝ) / (p : ℝ) := by positivity
    linarith

end Doubling

/-! ## 5. Finite-Torus Weyl Algebra, Commutation, and Joint Eigenvector Construction -/

section FiniteTorus

variable {ℓ d m : ℕ}

lemma foldCoord_zero (L : Fin d → ℕ) (s : TorusSite L) :
    foldCoord L (0 : LaurentPoly ℓ d) s = 0 := by
  simp [foldCoord]

lemma foldCoord_add (L : Fin d → ℕ) (f g : LaurentPoly ℓ d) (s : TorusSite L) :
    foldCoord L (f + g) s = foldCoord L f s + foldCoord L g s := by
  classical
  unfold foldCoord
  have hsub1 : (f + g).coeff.support ⊆ f.coeff.support ∪ g.coeff.support :=
    Finsupp.support_add
  have hsum_fg :
      ∑ a ∈ (f + g).coeff.support, (if ∀ i, (a i : ZMod (L i)) = s i then (f + g).coeff a else 0) =
      ∑ a ∈ f.coeff.support ∪ g.coeff.support,
        (if ∀ i, (a i : ZMod (L i)) = s i then (f + g).coeff a else 0) := by
    apply Finset.sum_subset hsub1
    intro a _ ha
    simp only [Finsupp.mem_support_iff, not_not] at ha
    have : f.coeff a + g.coeff a = 0 := ha
    split_ifs <;> [exact this; rfl]
  have hsum_f :
      ∑ a ∈ f.coeff.support, (if ∀ i, (a i : ZMod (L i)) = s i then f.coeff a else 0) =
      ∑ a ∈ f.coeff.support ∪ g.coeff.support,
        (if ∀ i, (a i : ZMod (L i)) = s i then f.coeff a else 0) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro a _ ha
    simp only [Finsupp.mem_support_iff, not_not] at ha
    simp [ha]
  have hsum_g :
      ∑ a ∈ g.coeff.support, (if ∀ i, (a i : ZMod (L i)) = s i then g.coeff a else 0) =
      ∑ a ∈ f.coeff.support ∪ g.coeff.support,
        (if ∀ i, (a i : ZMod (L i)) = s i then g.coeff a else 0) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro a _ ha
    simp only [Finsupp.mem_support_iff, not_not] at ha
    simp [ha]
  rw [hsum_fg, hsum_f, hsum_g, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  split_ifs with h
  · exact Finsupp.add_apply f.coeff g.coeff a
  · simp

lemma foldCoord_neg (L : Fin d → ℕ) (f : LaurentPoly ℓ d) (s : TorusSite L) :
    foldCoord L (-f) s = -foldCoord L f s := by
  have h := foldCoord_add L f (-f) s
  rw [add_neg_cancel, foldCoord_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma foldCoord_shift (L : Fin d → ℕ) (a : Fin d → ℤ) (f : LaurentPoly ℓ d) (s : TorusSite L) :
    foldCoord L (shiftMonomial a * f) s =
      foldCoord L f (fun i => s i - (a i : ZMod (L i))) := by
  classical
  unfold foldCoord
  refine Finset.sum_bij (fun b _ => b - a) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finsupp.mem_support_iff] at hb ⊢
    rw [shiftMonomial_mul_coeff] at hb
    exact hb
  · intro b₁ _ b₂ _ heq
    exact sub_left_injective heq
  · intro c hc
    refine ⟨c + a, ?_, by abel⟩
    rw [Finsupp.mem_support_iff] at hc ⊢
    rw [shiftMonomial_mul_coeff, add_sub_cancel_right]
    exact hc
  · intro b _
    have hiff : (∀ i, (b i : ZMod (L i)) = s i) ↔
        (∀ i, ((b - a) i : ZMod (L i)) = s i - (a i : ZMod (L i))) := by
      constructor
      · intro h i; simp [Pi.sub_apply, h i]
      · intro h i
        have hi := h i
        simp only [Pi.sub_apply, Int.cast_sub] at hi
        exact sub_left_injective hi
    by_cases h : ∀ i, (b i : ZMod (L i)) = s i
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h), shiftMonomial_mul_coeff]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Cocycle for multiplying two `torusWeyl` operators on the finite torus `L`. -/
noncomputable def torusWeylCocycle (ℓ : ℕ) {d : ℕ} (m : ℕ) (L : Fin d → ℕ)
    [∀ i, NeZero (L i)] [NeZero ℓ] (u w : PauliVec ℓ d m) : ℂ :=
  ∏ s : TorusSite L, ∏ q : Fin m,
    singleWeylCocycle ℓ
      (foldCoord L (u (Sum.inl q)) s) (foldCoord L (u (Sum.inr q)) s)
      (foldCoord L (w (Sum.inl q)) s) (foldCoord L (w (Sum.inr q)) s)

/-- Symplectic pairing of two Pauli vectors folded onto the finite torus `L`. -/
noncomputable def torusSymplecticPairing (ℓ : ℕ) {d : ℕ} (m : ℕ) (L : Fin d → ℕ)
    [∀ i, NeZero (L i)] (u w : PauliVec ℓ d m) : ZMod ℓ :=
  ∑ s : TorusSite L, ∑ q : Fin m,
    (foldCoord L (u (Sum.inl q)) s * foldCoord L (w (Sum.inr q)) s -
      foldCoord L (u (Sum.inr q)) s * foldCoord L (w (Sum.inl q)) s)

lemma torusWeyl_zero [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)] :
    torusWeyl ℓ m L 0 = 1 := by
  ext b' b
  unfold torusWeyl
  simp only [Pi.zero_apply, foldCoord_zero, singleQuditWeyl_zero]
  by_cases h : b' = b
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    have hex : ∃ sq : TorusSite L × Fin m, b' sq ≠ b sq := by
      by_contra h'
      push Not at h'
      exact h (funext h')
    obtain ⟨⟨s₀, q₀⟩, hsq⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ s₀)
    apply Finset.prod_eq_zero (Finset.mem_univ q₀)
    exact ite_eq_right hsq

lemma torusWeyl_mul [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (u w : PauliVec ℓ d m) :
    torusWeyl ℓ m L u * torusWeyl ℓ m L w =
      torusWeylCocycle ℓ m L u w • torusWeyl ℓ m L (u + w) := by
  ext b' b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  unfold torusWeyl torusWeylCocycle
  simp_rw [← Finset.prod_product']
  have hL :
      (∑ c : TorusBasis ℓ m L,
        (∏ x ∈ (Finset.univ : Finset (TorusSite L)) ×ˢ (Finset.univ : Finset (Fin m)),
          singleQuditWeyl ℓ (foldCoord L (u (Sum.inl x.2)) x.1)
            (foldCoord L (u (Sum.inr x.2)) x.1) (b' (x.1, x.2)) (c (x.1, x.2))) *
        (∏ x ∈ (Finset.univ : Finset (TorusSite L)) ×ˢ (Finset.univ : Finset (Fin m)),
          singleQuditWeyl ℓ (foldCoord L (w (Sum.inl x.2)) x.1)
            (foldCoord L (w (Sum.inr x.2)) x.1) (c (x.1, x.2)) (b (x.1, x.2)))) =
      ∑ c : TorusSite L × Fin m → ZMod ℓ,
        ∏ x : TorusSite L × Fin m,
          (singleQuditWeyl ℓ (foldCoord L (u (Sum.inl x.2)) x.1)
            (foldCoord L (u (Sum.inr x.2)) x.1) (b' x) (c x) *
           singleQuditWeyl ℓ (foldCoord L (w (Sum.inl x.2)) x.1)
            (foldCoord L (w (Sum.inr x.2)) x.1) (c x) (b x)) := by
    apply Finset.sum_congr rfl; intro c _
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [hL, ← Fintype.prod_sum (fun (x : TorusSite L × Fin m) (k : ZMod ℓ) =>
    singleQuditWeyl ℓ (foldCoord L (u (Sum.inl x.2)) x.1)
      (foldCoord L (u (Sum.inr x.2)) x.1) (b' x) k *
    singleQuditWeyl ℓ (foldCoord L (w (Sum.inl x.2)) x.1)
      (foldCoord L (w (Sum.inr x.2)) x.1) k (b x))]
  have hmul : ∀ x : TorusSite L × Fin m,
      ∑ k : ZMod ℓ,
        singleQuditWeyl ℓ (foldCoord L (u (Sum.inl x.2)) x.1)
          (foldCoord L (u (Sum.inr x.2)) x.1) (b' x) k *
        singleQuditWeyl ℓ (foldCoord L (w (Sum.inl x.2)) x.1)
          (foldCoord L (w (Sum.inr x.2)) x.1) k (b x) =
      singleWeylCocycle ℓ (foldCoord L (u (Sum.inl x.2)) x.1)
          (foldCoord L (u (Sum.inr x.2)) x.1)
          (foldCoord L (w (Sum.inl x.2)) x.1)
          (foldCoord L (w (Sum.inr x.2)) x.1) *
        singleQuditWeyl ℓ
          (foldCoord L ((u + w) (Sum.inl x.2)) x.1)
          (foldCoord L ((u + w) (Sum.inr x.2)) x.1) (b' x) (b x) := by
    intro x
    have h := congr_fun (congr_fun
      (singleQuditWeyl_mul
        (foldCoord L (u (Sum.inl x.2)) x.1) (foldCoord L (u (Sum.inr x.2)) x.1)
        (foldCoord L (w (Sum.inl x.2)) x.1) (foldCoord L (w (Sum.inr x.2)) x.1)) (b' x)) (b x)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [Pi.add_apply, Pi.add_apply, foldCoord_add, foldCoord_add]
    exact h
  simp_rw [hmul, Finset.prod_mul_distrib]
  rfl

lemma torusWeyl_conjTranspose [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (u : PauliVec ℓ d m) :
    (torusWeyl ℓ m L u)ᴴ = torusWeyl ℓ m L (-u) := by
  ext b' b
  rw [Matrix.conjTranspose_apply]
  unfold torusWeyl
  change starRingEnd ℂ (∏ s : TorusSite L, ∏ q : Fin m,
      singleQuditWeyl ℓ (foldCoord L (u (Sum.inl q)) s)
        (foldCoord L (u (Sum.inr q)) s) (b (s, q)) (b' (s, q))) = _
  simp only [map_prod, Pi.neg_apply, foldCoord_neg]
  apply Finset.prod_congr rfl; intro s _
  apply Finset.prod_congr rfl; intro q _
  have h := congr_fun (congr_fun
    (singleQuditWeyl_conjTranspose
      (foldCoord L (u (Sum.inl q)) s) (foldCoord L (u (Sum.inr q)) s)) (b' (s, q))) (b (s, q))
  rw [Matrix.conjTranspose_apply] at h
  exact h

lemma torusWeyl_unitary [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (u : PauliVec ℓ d m) :
    torusWeyl ℓ m L u * (torusWeyl ℓ m L u)ᴴ = 1 ∧
      (torusWeyl ℓ m L u)ᴴ * torusWeyl ℓ m L u = 1 := by
  have hc : ∀ w : PauliVec ℓ d m, torusWeylCocycle ℓ m L w (-w) = 1 := by
    intro w
    unfold torusWeylCocycle
    apply Finset.prod_eq_one; intro s _
    apply Finset.prod_eq_one; intro q _
    simp only [Pi.neg_apply, foldCoord_neg]
    have h := singleWeylCocycle_neg_self ℓ
      (-foldCoord L (w (Sum.inl q)) s) (-foldCoord L (w (Sum.inr q)) s)
    simpa [neg_neg] using h
  constructor
  · rw [torusWeyl_conjTranspose, torusWeyl_mul, hc u, one_smul, add_neg_cancel, torusWeyl_zero]
  · rw [torusWeyl_conjTranspose, torusWeyl_mul, show -u + u = 0 by abel,
      show torusWeylCocycle ℓ m L (-u) u = torusWeylCocycle ℓ m L (-u) (-(-u)) by simp,
      hc (-u), one_smul, torusWeyl_zero]

lemma torusWeylCocycle_norm [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (u w : PauliVec ℓ d m) :
    ‖torusWeylCocycle ℓ m L u w‖ = 1 := by
  unfold torusWeylCocycle
  rw [norm_prod]
  apply Finset.prod_eq_one; intro s _
  rw [norm_prod]
  apply Finset.prod_eq_one; intro q _
  exact singleWeylCocycle_norm ℓ _ _ _ _

lemma torusWeylCocycle_shiftVec [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (a : Fin d → ℤ) (u w : PauliVec ℓ d m) :
    torusWeylCocycle ℓ m L (shiftVec a u) (shiftVec a w) = torusWeylCocycle ℓ m L u w := by
  unfold torusWeylCocycle
  refine Finset.prod_bij (fun s _ => fun i => s i - (a i : ZMod (L i))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro s₁ _ s₂ _ heq
    funext i; exact sub_left_injective (congr_fun heq i)
  · intro s _
    refine ⟨fun i => s i + (a i : ZMod (L i)), Finset.mem_univ _, ?_⟩
    funext i; ring
  · intro s _
    apply Finset.prod_congr rfl; intro q _
    simp only [shiftVec, foldCoord_shift]

lemma torusWeylCocycle_star [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (u w : PauliVec ℓ d m) :
    torusWeylCocycle ℓ m L (-u) (-w) = starRingEnd ℂ (torusWeylCocycle ℓ m L w u) := by
  unfold torusWeylCocycle
  rw [map_prod]
  apply Finset.prod_congr rfl; intro s _
  rw [map_prod]
  apply Finset.prod_congr rfl; intro q _
  simp only [Pi.neg_apply, foldCoord_neg]
  exact (singleWeylCocycle_star ℓ _ _ _ _).symm

lemma torusWeylCocycle_comm_ratio [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (u w : PauliVec ℓ d m) :
    torusWeylCocycle ℓ m L u w =
      omega ℓ ^ (torusSymplecticPairing ℓ m L w u).val * torusWeylCocycle ℓ m L w u := by
  unfold torusWeylCocycle torusSymplecticPairing
  rw [omega_pow_zmod_sum]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro s _
  rw [omega_pow_zmod_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro q _
  have h := singleWeylCocycle_comm_ratio
    (foldCoord L (u (Sum.inl q)) s) (foldCoord L (u (Sum.inr q)) s)
    (foldCoord L (w (Sum.inl q)) s) (foldCoord L (w (Sum.inr q)) s)
  rw [h]
  congr 2; ring_nf

lemma torusWeylCocycle_comm [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    {u w : PauliVec ℓ d m} (hcomm : torusSymplecticPairing ℓ m L u w = 0) :
    torusWeylCocycle ℓ m L u w = torusWeylCocycle ℓ m L w u := by
  have hanti : torusSymplecticPairing ℓ m L w u = -torusSymplecticPairing ℓ m L u w := by
    unfold torusSymplecticPairing
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro s _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro q _
    ring
  rw [torusWeylCocycle_comm_ratio L u w, hanti, hcomm, neg_zero, ZMod.val_zero, pow_zero, one_mul]

lemma torusSymplecticPairing_eq_zero_of_isotropic [Fact (Nat.Prime ℓ)]
    (L : Fin d → ℕ) [∀ i, NeZero (L i)] (p : ℕ)
    (hdiv : ∀ i, p ∣ L i)
    {u w : PauliVec ℓ d m}
    (hiso : ∀ j : Fin d → ℤ,
      symplecticPairing (shiftVec (fun i => (p : ℤ) * j i) u) w = 0) :
    torusSymplecticPairing ℓ m L u w = 0 := by
  classical
  -- Express `torusSymplecticPairing` as a finite sum over `a ∈ sup(u), b ∈ sup(w)`
  -- whose site projections agree mod L; group by the quotient `j = (b - a) / L`.
  let supU : Finset (Fin d → ℤ) :=
    Finset.univ.biUnion fun q : Fin m =>
      (u (Sum.inl q)).coeff.support ∪ (u (Sum.inr q)).coeff.support
  let supW : Finset (Fin d → ℤ) :=
    Finset.univ.biUnion fun q : Fin m =>
      (w (Sum.inl q)).coeff.support ∪ (w (Sum.inr q)).coeff.support
  let js : Finset (Fin d → ℤ) :=
    (supU ×ˢ supW).image fun ab => fun i => (ab.2 i - ab.1 i) / (L i : ℤ)
  have hL_pos : ∀ i, (0 : ℤ) < (L i : ℤ) := fun i =>
    Int.natCast_pos.mpr (NeZero.pos (L i))
  have hzero : ∑ j ∈ js,
      symplecticPairing (shiftVec (fun i => (L i : ℤ) * j i) u) w = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    let j' : Fin d → ℤ := fun i => ((L i / p : ℕ) : ℤ) * j i
    have heq : (fun i => (L i : ℤ) * j i) = (fun i => (p : ℤ) * j' i) := by
      funext i
      have hLi : (L i : ℤ) = (p : ℤ) * ((L i / p : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (hdiv i)).symm
      simp only [j', hLi]; ring
    rw [heq]; exact hiso j'
  -- Expand `torusSymplecticPairing` and match term-by-term with the sum over `js`.
  have hpair_expand : ∀ j : Fin d → ℤ,
      symplecticPairing (shiftVec (fun i => (L i : ℤ) * j i) u) w =
      ∑ q : Fin m, ∑ b ∈ supW,
        (if b - (fun i => (L i : ℤ) * j i) ∈ supU then
          ((u (Sum.inr q)).coeff (b - fun i => (L i : ℤ) * j i) * (w (Sum.inl q)).coeff b -
            (u (Sum.inl q)).coeff (b - fun i => (L i : ℤ) * j i) * (w (Sum.inr q)).coeff b)
        else 0) := by
    intro j
    rw [symplecticPairing_eq_sum_support]
    have hsub_ps : pairSupport (shiftVec (fun i => (L i : ℤ) * j i) u) w ⊆
        supW ∪ supU.image (fun a => a + fun i => (L i : ℤ) * j i) := by
      intro b hb
      simp only [pairSupport, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_union] at hb
      obtain ⟨i, hi⟩ := hb
      rcases hi with hi | hi
      · apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨b - fun k => (L k : ℤ) * j k, ?_, by abel⟩
        simp only [shiftVec, Finsupp.mem_support_iff, shiftMonomial_mul_coeff] at hi
        cases i with
        | inl q => exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
            Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hi)⟩
        | inr q => exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
            Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hi)⟩
      · apply Finset.mem_union_left
        cases i with
        | inl q => exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_union_left _ hi⟩
        | inr q => exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_union_right _ hi⟩
    have hsum_eq :
        ∑ a ∈ pairSupport (shiftVec (fun i => (L i : ℤ) * j i) u) w, ∑ q : Fin m,
          ((shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a -
           (shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a) =
        ∑ a ∈ supW, ∑ q : Fin m,
          ((shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a -
           (shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a) := by
      have h1 :
          ∑ a ∈ pairSupport (shiftVec (fun i => (L i : ℤ) * j i) u) w, ∑ q : Fin m,
            ((shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a -
             (shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a) =
          ∑ a ∈ supW ∪ supU.image (fun a => a + fun i => (L i : ℤ) * j i), ∑ q : Fin m,
            ((shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a -
             (shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a) :=
        Finset.sum_subset hsub_ps fun b _ hb => by
          apply Finset.sum_eq_zero; intro q _
          have hx : (shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inl q)).coeff b = 0 := by
            by_contra h; exact hb (Finset.mem_biUnion.mpr ⟨Sum.inl q, Finset.mem_univ _,
              Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h)⟩)
          have hz : (shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inr q)).coeff b = 0 := by
            by_contra h; exact hb (Finset.mem_biUnion.mpr ⟨Sum.inr q, Finset.mem_univ _,
              Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h)⟩)
          simp [hx, hz]
      have h2 :
          ∑ a ∈ supW, ∑ q : Fin m,
            ((shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a -
             (shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a) =
          ∑ a ∈ supW ∪ supU.image (fun a => a + fun i => (L i : ℤ) * j i), ∑ q : Fin m,
            ((shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff a -
             (shiftVec (fun i => (L i : ℤ) * j i) u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff a) :=
        Finset.sum_subset Finset.subset_union_left fun b _ hb => by
          apply Finset.sum_eq_zero; intro q _
          have hx : (w (Sum.inl q)).coeff b = 0 := by
            by_contra h; exact hb (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
              Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h)⟩)
          have hz : (w (Sum.inr q)).coeff b = 0 := by
            by_contra h; exact hb (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
              Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h)⟩)
          simp [hx, hz]
      exact h1.trans h2.symm
    rw [hsum_eq, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro b _
    simp only [shiftVec, shiftMonomial_mul_coeff]
    split_ifs with h
    · ring
    · have h0x : (u (Sum.inl q)).coeff (b - fun i => (L i : ℤ) * j i) = 0 := by
        by_contra hne
        exact h (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
          Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hne)⟩)
      have h0z : (u (Sum.inr q)).coeff (b - fun i => (L i : ℤ) * j i) = 0 := by
        by_contra hne
        exact h (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
          Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hne)⟩)
      simp [h0x, h0z]
  -- Also expand `torusSymplecticPairing` over `supU × supW` with `mod L` equality condition.
  have htor_eq : torusSymplecticPairing ℓ m L u w =
      ∑ q : Fin m, ∑ a ∈ supU, ∑ b ∈ supW,
        (if ∀ i, (a i : ZMod (L i)) = (b i : ZMod (L i)) then
          ((u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff b -
            (u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff b)
        else 0) := by
    unfold torusSymplecticPairing
    have hf_sub : ∀ (f : LaurentPoly ℓ d) (hsub : f.coeff.support ⊆ supU) (s : TorusSite L),
        foldCoord L f s = ∑ a ∈ supU, if (∀ i, (a i : ZMod (L i)) = s i) then f.coeff a else 0 := by
      intro f hsub s
      unfold foldCoord
      exact Finset.sum_subset hsub fun a _ ha => by
        simp only [Finsupp.mem_support_iff, not_not] at ha; simp [ha]
    have hg_sub : ∀ (g : LaurentPoly ℓ d) (hsub : g.coeff.support ⊆ supW) (s : TorusSite L),
        foldCoord L g s = ∑ b ∈ supW, if (∀ i, (b i : ZMod (L i)) = s i) then g.coeff b else 0 := by
      intro g hsub s
      unfold foldCoord
      exact Finset.sum_subset hsub fun b _ hb => by
        simp only [Finsupp.mem_support_iff, not_not] at hb; simp [hb]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    have hux : (u (Sum.inl q)).coeff.support ⊆ supU := fun a ha =>
      Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_union_left _ ha⟩
    have huz : (u (Sum.inr q)).coeff.support ⊆ supU := fun a ha =>
      Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_union_right _ ha⟩
    have hwx : (w (Sum.inl q)).coeff.support ⊆ supW := fun b hb =>
      Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_union_left _ hb⟩
    have hwz : (w (Sum.inr q)).coeff.support ⊆ supW := fun b hb =>
      Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_union_right _ hb⟩
    simp_rw [hf_sub _ hux, hf_sub _ huz, hg_sub _ hwx, hg_sub _ hwz,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    let sa : TorusSite L := fun i => (a i : ZMod (L i))
    rw [Finset.sum_eq_single sa]
    · by_cases h : ∀ i, (a i : ZMod (L i)) = (b i : ZMod (L i))
      · have hb_eq : ∀ i, (b i : ZMod (L i)) = sa i := fun i => (h i).symm
        rw [ite_eq_left h]
        have ha_eq : ∀ i, (a i : ZMod (L i)) = sa i := fun _ => rfl
        simp only [ite_eq_left ha_eq, ite_eq_left hb_eq]
      · have hb_ne : ¬∀ i, (b i : ZMod (L i)) = sa i := fun hb => h (fun i => (hb i).symm)
        rw [ite_eq_right h]
        have ha_eq : ∀ i, (a i : ZMod (L i)) = sa i := fun _ => rfl
        simp only [ite_eq_left ha_eq, ite_eq_right hb_ne, mul_zero, sub_self]
    · intro s _ hs
      have ha_ne : ¬∀ i, (a i : ZMod (L i)) = s i := fun h => hs (funext h).symm
      simp only [ite_eq_right ha_ne, zero_mul, sub_self]
    · intro h; exact absurd (Finset.mem_univ sa) h
  have hneg_zero : ∑ j ∈ js,
      ∑ q : Fin m, ∑ b ∈ supW,
        (if b - (fun i => (L i : ℤ) * j i) ∈ supU then
          ((u (Sum.inr q)).coeff (b - fun i => (L i : ℤ) * j i) * (w (Sum.inl q)).coeff b -
            (u (Sum.inl q)).coeff (b - fun i => (L i : ℤ) * j i) * (w (Sum.inr q)).coeff b)
        else 0) = 0 := by
    calc ∑ j ∈ js, ∑ q : Fin m, ∑ b ∈ supW,
          (if b - (fun i => (L i : ℤ) * j i) ∈ supU then
            ((u (Sum.inr q)).coeff (b - fun i => (L i : ℤ) * j i) * (w (Sum.inl q)).coeff b -
              (u (Sum.inl q)).coeff (b - fun i => (L i : ℤ) * j i) * (w (Sum.inr q)).coeff b)
          else 0)
        = ∑ j ∈ js, symplecticPairing (shiftVec (fun i => (L i : ℤ) * j i) u) w :=
          Finset.sum_congr rfl fun j _ => (hpair_expand j).symm
      _ = 0 := hzero
  have hswap_l : ∑ q : Fin m, ∑ a ∈ supU, ∑ b ∈ supW,
      (if ∀ i, (a i : ZMod (L i)) = (b i : ZMod (L i)) then
        (u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff b -
          (u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff b
       else 0) =
      -(∑ q : Fin m, ∑ a ∈ supU, ∑ b ∈ supW,
      (if ∀ i, (a i : ZMod (L i)) = (b i : ZMod (L i)) then
        (u (Sum.inr q)).coeff a * (w (Sum.inl q)).coeff b -
          (u (Sum.inl q)).coeff a * (w (Sum.inr q)).coeff b
       else 0)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro q _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro b _
    split_ifs <;> ring
  rw [htor_eq, hswap_l, neg_eq_zero]
  refine Eq.trans ?_ hneg_zero
  rw [Finset.sum_comm (s := js)]
  exact Finset.sum_congr rfl fun q _ => by
    rw [Finset.sum_comm (s := supU), Finset.sum_comm (s := js)]
    refine Finset.sum_congr rfl fun b hb => ?_
    refine Finset.sum_bij_ne_zero (fun a _ _ => fun i => (b i - a i) / (L i : ℤ)) ?_ ?_ ?_ ?_
    · intro a ha hne
      have hmod : ∀ i, (a i : ZMod (L i)) = (b i : ZMod (L i)) := by
        by_contra h; exact hne (ite_eq_right h)
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    · intro a₁ _ hne₁ a₂ _ hne₂ heq
      have hm1 : ∀ i, (a₁ i : ZMod (L i)) = (b i : ZMod (L i)) := by
        by_contra h; exact hne₁ (ite_eq_right h)
      have hm2 : ∀ i, (a₂ i : ZMod (L i)) = (b i : ZMod (L i)) := by
        by_contra h; exact hne₂ (ite_eq_right h)
      funext i
      have hd1 : (L i : ℤ) ∣ (b i - a₁ i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hm1 i, sub_self]
      have hd2 : (L i : ℤ) ∣ (b i - a₂ i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hm2 i, sub_self]
      have hi := congr_arg (fun f : Fin d → ℤ => (L i : ℤ) * f i) heq
      rw [Int.mul_ediv_cancel' hd1, Int.mul_ediv_cancel' hd2] at hi
      omega
    · intro j hj hne
      have hmem : b - (fun i => (L i : ℤ) * j i) ∈ supU := by
        by_contra h; exact hne (ite_eq_right h)
      let a := b - (fun i => (L i : ℤ) * j i)
      have hmod : ∀ i, (a i : ZMod (L i)) = (b i : ZMod (L i)) := fun i => by
        simp [a, Pi.sub_apply]
      refine ⟨a, hmem, ?_, ?_⟩
      · rw [ite_eq_left hmem] at hne
        rw [ite_eq_left hmod]
        exact hne
      · funext i
        simp only [a, Pi.sub_apply, sub_sub_cancel]
        exact Int.mul_ediv_cancel_left _ (ne_of_gt (hL_pos i))
    · intro a ha hne
      have hmod : ∀ i, (a i : ZMod (L i)) = (b i : ZMod (L i)) := by
        by_contra h; exact hne (ite_eq_right h)
      have hsub : b - (fun i => (L i : ℤ) * ((b i - a i) / (L i : ℤ))) = a := by
        funext i
        have hdvd : (L i : ℤ) ∣ (b i - a i) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod i, sub_self]
        have := Int.mul_ediv_cancel' hdvd
        simp only [Pi.sub_apply]; omega
      rw [ite_eq_left hmod, hsub, ite_eq_left ha]

lemma torusWeyl_trace [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (u : PauliVec ℓ d m) :
    Matrix.trace (torusWeyl ℓ m L u) =
      if (∀ s q, foldCoord L (u (Sum.inl q)) s = 0 ∧ foldCoord L (u (Sum.inr q)) s = 0) then
        (Fintype.card (TorusBasis ℓ m L) : ℂ)
      else 0 := by
  by_cases h0 : ∀ s q, foldCoord L (u (Sum.inl q)) s = 0 ∧ foldCoord L (u (Sum.inr q)) s = 0
  · rw [ite_eq_left h0]
    unfold Matrix.trace Matrix.diag torusWeyl
    have hdiag : ∀ b : TorusBasis ℓ m L,
        ∏ s : TorusSite L, ∏ q : Fin m,
          singleQuditWeyl ℓ (foldCoord L (u (Sum.inl q)) s)
            (foldCoord L (u (Sum.inr q)) s) (b (s, q)) (b (s, q)) = 1 := by
      intro b
      apply Finset.prod_eq_one; intro s _
      apply Finset.prod_eq_one; intro q _
      rw [(h0 s q).1, (h0 s q).2, singleQuditWeyl_zero, Matrix.one_apply_eq]
    simp [hdiag]
  · rw [ite_eq_right h0]
    unfold Matrix.trace Matrix.diag torusWeyl
    have hL :
        (∑ b : TorusBasis ℓ m L,
          ∏ s : TorusSite L, ∏ q : Fin m,
            singleQuditWeyl ℓ (foldCoord L (u (Sum.inl q)) s)
              (foldCoord L (u (Sum.inr q)) s) (b (s, q)) (b (s, q))) =
        ∑ b : TorusSite L × Fin m → ZMod ℓ,
          ∏ x : TorusSite L × Fin m,
            singleQuditWeyl ℓ (foldCoord L (u (Sum.inl x.2)) x.1)
              (foldCoord L (u (Sum.inr x.2)) x.1) (b x) (b x) := by
      apply Finset.sum_congr rfl; intro b _
      exact (Finset.prod_product' Finset.univ Finset.univ _).symm
    rw [hL, ← Fintype.prod_sum (fun (x : TorusSite L × Fin m) (k : ZMod ℓ) =>
      singleQuditWeyl ℓ (foldCoord L (u (Sum.inl x.2)) x.1)
        (foldCoord L (u (Sum.inr x.2)) x.1) k k)]
    push Not at h0
    obtain ⟨s₀, q₀, hne⟩ := h0
    apply Finset.prod_eq_zero (Finset.mem_univ (s₀, q₀))
    have htr := singleQuditWeyl_trace
      (foldCoord L (u (Sum.inl q₀)) s₀) (foldCoord L (u (Sum.inr q₀)) s₀)
    unfold Matrix.trace Matrix.diag at htr
    rw [htr]
    split_ifs with hpair
    · exact absurd (hpair.2) (hne hpair.1)
    · rfl

lemma torusWeyl_ne_one_of_fold_ne_zero [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    {u : PauliVec ℓ d m}
    (h : ∃ s q, foldCoord L (u (Sum.inl q)) s ≠ 0 ∨ foldCoord L (u (Sum.inr q)) s ≠ 0) :
    torusWeyl ℓ m L u ≠ 1 := by
  intro heq
  have htr1 : Matrix.trace (torusWeyl ℓ m L u) = 0 := by
    rw [torusWeyl_trace]
    refine ite_eq_right ?_
    intro hall
    obtain ⟨s, q, hq⟩ := h
    rcases hq with hx | hz
    · exact hx (hall s q).1
    · exact hz (hall s q).2
  have htr2 : Matrix.trace (1 : TorusOp ℓ m L) = (Fintype.card (TorusBasis ℓ m L) : ℂ) := by
    simp [Matrix.trace, Matrix.diag]
  rw [heq, htr2] at htr1
  have hpos : 0 < Fintype.card (TorusBasis ℓ m L) := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨fun _ => 0⟩
  exact Nat.cast_ne_zero.mpr hpos.ne' htr1


end FiniteTorus
end CliffordETH
