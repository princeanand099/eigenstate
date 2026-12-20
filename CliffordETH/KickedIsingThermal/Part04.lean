import ChallengeDefs
import CliffordETH.CartierChevalley
import CliffordETH.KickedIsingRenorm
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import CliffordETH.KickedIsingThermal.Part03

namespace CliffordETH
open scoped Matrix
section Case2Thermal
/-- Support of `shiftVec1 s u` is shifted by `s`. -/
lemma kiSupport_shiftVec1 (s : ℤ) (u : Fin 2 → Laurent1) (b : ℤ)
    (hb : b ∈ kiSupport (fun i => AddMonoidAlgebra.single s (1 : ZMod 2) * u i)) :
    b - s ∈ kiSupport u := by
  have hshift_coeff : ∀ f : Laurent1,
      (AddMonoidAlgebra.single s (1 : ZMod 2) * f).coeff b = f.coeff (b - s) :=
    fun f => laurent1_single_one_mul_coeff s b f
  simp only [kiSupport, Finset.mem_union, Finsupp.mem_support_iff] at hb ⊢
  rwa [hshift_coeff, hshift_coeff] at hb

/-- 1D shift helper. -/
noncomputable def kiShiftVec1 (s : ℤ) (u : Fin 2 → Laurent1) : Fin 2 → Laurent1 :=
  fun i => AddMonoidAlgebra.single s (1 : ZMod 2) * u i

lemma vec1ToPauli_kiShiftVec1 (s : ℤ) (u : Fin 2 → Laurent1) :
    vec1ToPauli (kiShiftVec1 s u) = shiftVec (fun _ : Fin 1 => s) (vec1ToPauli u) := by
  have hsm : shiftMonomial (fun _ : Fin 1 => s) =
      AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) (AddMonoidAlgebra.single s (1 : ZMod 2)) := by
    unfold shiftMonomial; rw [AddMonoidAlgebra.mapDomain_single]
  let hom : Laurent1 →+* LaurentPoly 2 1 :=
    AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
  funext i
  cases i with
  | inl q => fin_cases q; simp only [vec1ToPauli, kiShiftVec1, shiftVec, hsm]; exact map_mul hom _ _
  | inr q => fin_cases q; simp only [vec1ToPauli, kiShiftVec1, shiftVec, hsm]; exact map_mul hom _ _

lemma kiShiftVec1_mulVec (s : ℤ) (M : Matrix (Fin 2) (Fin 2) Laurent1) (u : Fin 2 → Laurent1) :
    kiShiftVec1 s (M.mulVec u) = M.mulVec (kiShiftVec1 s u) := by
  funext i
  simp only [kiShiftVec1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_add]
  ring

lemma kiShiftVec1_add (s₁ s₂ : ℤ) (u : Fin 2 → Laurent1) :
    kiShiftVec1 s₁ (kiShiftVec1 s₂ u) = kiShiftVec1 (s₁ + s₂) u := by
  funext i
  simp only [kiShiftVec1, ← mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one]

/-- `kiLambda` pairing is invariant under simultaneous shift. -/
lemma kiLambda_kiShiftVec1_both (s : ℤ) (u w : Fin 2 → Laurent1) :
    kiLambda (kiShiftVec1 s u) (kiShiftVec1 s w) = kiLambda u w := by
  have hterm : ∀ f g : Laurent1,
      antipode1 (AddMonoidAlgebra.single s (1 : ZMod 2) * f) *
        (AddMonoidAlgebra.single s (1 : ZMod 2) * g) = antipode1 f * g := by
    intro f g
    rw [map_mul]
    have hant : antipode1 (AddMonoidAlgebra.single s (1 : ZMod 2)) =
        AddMonoidAlgebra.single (-s) (1 : ZMod 2) := by
      unfold antipode1
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      rfl
    rw [hant]
    calc AddMonoidAlgebra.single (-s) 1 * antipode1 f * (AddMonoidAlgebra.single s 1 * g)
        = (AddMonoidAlgebra.single (-s) 1 * AddMonoidAlgebra.single s 1) * (antipode1 f * g) := by
            ring
      _ = antipode1 f * g := by
            rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
                ← AddMonoidAlgebra.one_def, one_mul]
  unfold kiLambda kiShiftVec1
  rw [hterm, hterm]

/-- `kiLambda` pairing is invariant under simultaneous `kiMatrixPow` action. -/
lemma kiLambda_kiMatrixPow_both (k : ℤ) (u w : Fin 2 → Laurent1) :
    kiLambda ((kiMatrixPow k).mulVec u) ((kiMatrixPow k).mulVec w) = kiLambda u w := by
  have hbase : ∀ u' w' : Fin 2 → Laurent1,
      kiLambda (kiMatrix.mulVec u') (kiMatrix.mulVec w') = kiLambda u' w' := by
    intro u' w'
    have h0 : ∀ v : Fin 2 → Laurent1, (kiMatrix.mulVec v) 0 = v 0 + v 1 := fun v => by
      simp [Matrix.mulVec, dotProduct, kiMatrix, Fin.sum_univ_two]
    have h1 : ∀ v : Fin 2 → Laurent1, (kiMatrix.mulVec v) 1 = kiTrace * v 0 + (kiTrace + 1) * v 1 :=
      fun v => by simp [Matrix.mulVec, dotProduct, kiMatrix, Fin.sum_univ_two]
    have hkiTrace_sym : antipode1 kiTrace = kiTrace := by
      have ha : antipode1 (AddMonoidAlgebra.single (-1) (1 : ZMod 2)) =
          AddMonoidAlgebra.single 1 (1 : ZMod 2) := by
        unfold antipode1
        rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
        rfl
      have hb : antipode1 (AddMonoidAlgebra.single 1 (1 : ZMod 2)) =
          AddMonoidAlgebra.single (-1) (1 : ZMod 2) := by
        unfold antipode1
        rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
        rfl
      simp only [kiTrace, yInv, yVar, map_add, map_one, ha, hb]
      abel
    unfold kiLambda
    rw [h0 u', h1 u', h0 w', h1 w']
    simp only [map_add, map_mul, map_one, hkiTrace_sym]
    ring_nf
    simp [CharTwo.two_eq_zero]
  have hnat : ∀ (n : ℕ) (u' w' : Fin 2 → Laurent1),
      kiLambda ((kiMatrixPow (n : ℤ)).mulVec u') ((kiMatrixPow (n : ℤ)).mulVec w') = kiLambda u' w' := by
    intro n
    induction n with
    | zero => intro u' w'; simp [kiMatrixPow]
    | succ n ih =>
      intro u' w'
      have hstep : ∀ v : Fin 2 → Laurent1,
          (kiMatrixPow ((n + 1 : ℕ) : ℤ)).mulVec v = kiMatrix.mulVec ((kiMatrixPow (n : ℤ)).mulVec v) := by
        intro v
        change (kiMatrix ^ (n + 1)).mulVec v = kiMatrix.mulVec ((kiMatrix ^ n).mulVec v)
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hstep u', hstep w', hbase, ih]
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk; exact hnat k u w
  · have hpos : 0 ≤ -k := by omega
    lift -k to ℕ using hpos with n hn
    have hinv : kiMatrixPow (n : ℤ) * kiMatrixPow k = 1 := by
      rw [← kiMatrixPow_add, show (n : ℤ) + k = 0 by omega]; simp [kiMatrixPow]
    have := hnat n ((kiMatrixPow k).mulVec u) ((kiMatrixPow k).mulVec w)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.one_mulVec] at this
    exact this.symm

/-- `ringPairing` is invariant under simultaneous shift. -/
lemma ringPairing_kiShiftVec1_both (L : ℕ) [NeZero L] (s : ℤ) (u w : Fin 2 → Laurent1) :
    ringPairing L (vec1ToPauli (kiShiftVec1 s u)) (vec1ToPauli (kiShiftVec1 s w)) =
    ringPairing L (vec1ToPauli u) (vec1ToPauli w) := by
  let shiftS : RingSite L ≃ RingSite L :=
    { toFun := fun x i => x i + (s : ZMod L)
      invFun := fun x i => x i - (s : ZMod L)
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  unfold ringPairing
  rw [vec1ToPauli_kiShiftVec1, vec1ToPauli_kiShiftVec1]
  simp only [shiftVec]
  refine Fintype.sum_equiv shiftS.symm _ _ fun x => ?_
  have h1 := ki_foldCoord_shift L (fun _ => s) (vec1ToPauli u (Sum.inl 0)) x
  have h2 := ki_foldCoord_shift L (fun _ => s) (vec1ToPauli u (Sum.inr 0)) x
  have h3 := ki_foldCoord_shift L (fun _ => s) (vec1ToPauli w (Sum.inl 0)) x
  have h4 := ki_foldCoord_shift L (fun _ => s) (vec1ToPauli w (Sum.inr 0)) x
  rw [h1, h2, h3, h4]
  rfl

/-- `ringPairing` is invariant under simultaneous `kiMatrix` action (for `L ≥ 3`). -/
lemma ringPairing_kiMatrix_both (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (U : RingOp L) (hU : ImplementsKickedIsingOnRing L U)
    (u w : Fin 2 → Laurent1) :
    ringPairing L (vec1ToPauli (kiMatrix.mulVec u)) (vec1ToPauli (kiMatrix.mulVec w)) =
    ringPairing L (vec1ToPauli u) (vec1ToPauli w) := by
  rcases kiRing_conj_U_exists_sign L hL U hU u with ⟨σu, hσu, hu⟩
  rcases kiRing_conj_U_exists_sign L hL U hU w with ⟨σw, hσw, hw⟩
  have hcomm_lhs : kiRingWeyl L u * kiRingWeyl L w =
      ((-1 : ℂ) ^ (ringPairing L (vec1ToPauli u) (vec1ToPauli w)).val) •
        (kiRingWeyl L w * kiRingWeyl L u) :=
    torusWeyl2_comm L (vec1ToPauli u) (vec1ToPauli w)
  have hcomm_rhs : kiRingWeyl L (kiMatrix.mulVec u) * kiRingWeyl L (kiMatrix.mulVec w) =
      ((-1 : ℂ) ^ (ringPairing L (vec1ToPauli (kiMatrix.mulVec u)) (vec1ToPauli (kiMatrix.mulVec w))).val) •
        (kiRingWeyl L (kiMatrix.mulVec w) * kiRingWeyl L (kiMatrix.mulVec u)) :=
    torusWeyl2_comm L (vec1ToPauli (kiMatrix.mulVec u)) (vec1ToPauli (kiMatrix.mulVec w))
  have hconj : (Uᴴ * kiRingWeyl L u * U) * (Uᴴ * kiRingWeyl L w * U) =
      ((-1 : ℂ) ^ (ringPairing L (vec1ToPauli u) (vec1ToPauli w)).val) •
        ((Uᴴ * kiRingWeyl L w * U) * (Uᴴ * kiRingWeyl L u * U)) := by
    calc (Uᴴ * kiRingWeyl L u * U) * (Uᴴ * kiRingWeyl L w * U)
        = Uᴴ * (kiRingWeyl L u * kiRingWeyl L w) * U := by
            rw [show Uᴴ * kiRingWeyl L u * U * (Uᴴ * kiRingWeyl L w * U) =
              Uᴴ * kiRingWeyl L u * (U * Uᴴ) * kiRingWeyl L w * U by simp only [Matrix.mul_assoc],
              hU.1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = ((-1 : ℂ) ^ (ringPairing L (vec1ToPauli u) (vec1ToPauli w)).val) •
            (Uᴴ * (kiRingWeyl L w * kiRingWeyl L u) * U) := by
            rw [hcomm_lhs, Matrix.mul_smul, Matrix.smul_mul]
      _ = ((-1 : ℂ) ^ (ringPairing L (vec1ToPauli u) (vec1ToPauli w)).val) •
            ((Uᴴ * kiRingWeyl L w * U) * (Uᴴ * kiRingWeyl L u * U)) := by
            refine congr_arg (((-1 : ℂ) ^ (ringPairing L (vec1ToPauli u) (vec1ToPauli w)).val) • ·) ?_
            calc Uᴴ * (kiRingWeyl L w * kiRingWeyl L u) * U
                = Uᴴ * kiRingWeyl L w * 1 * kiRingWeyl L u * U := by
                    simp only [Matrix.mul_one, Matrix.mul_assoc]
              _ = Uᴴ * kiRingWeyl L w * (U * Uᴴ) * kiRingWeyl L u * U := by rw [hU.1]
              _ = (Uᴴ * kiRingWeyl L w * U) * (Uᴴ * kiRingWeyl L u * U) := by
                    simp only [Matrix.mul_assoc]
  rw [hu, hw, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul] at hconj
  rw [hcomm_rhs, smul_smul] at hconj
  have hσ_ne : σu * σw ≠ 0 := by
    rcases hσu with rfl | rfl <;> rcases hσw with rfl | rfl <;> norm_num
  have hnz : kiRingWeyl L (kiMatrix.mulVec w) * kiRingWeyl L (kiMatrix.mulVec u) ≠ 0 := by
    intro h0
    have h1 : (kiRingWeyl L (kiMatrix.mulVec w) * kiRingWeyl L (kiMatrix.mulVec u)) *
        (kiRingWeyl L (kiMatrix.mulVec u) * kiRingWeyl L (kiMatrix.mulVec w)) = 1 := by
      calc _ = kiRingWeyl L (kiMatrix.mulVec w) *
              (kiRingWeyl L (kiMatrix.mulVec u) * kiRingWeyl L (kiMatrix.mulVec u)) *
              kiRingWeyl L (kiMatrix.mulVec w) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [kiRingWeyl_sq, Matrix.mul_one, kiRingWeyl_sq]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hscalar : σu * σw * ((-1 : ℂ) ^ (ringPairing L (vec1ToPauli (kiMatrix.mulVec u)) (vec1ToPauli (kiMatrix.mulVec w))).val) =
      ((-1 : ℂ) ^ (ringPairing L (vec1ToPauli u) (vec1ToPauli w)).val) * (σw * σu) := by
    by_contra hne
    have hsub : (σu * σw * ((-1 : ℂ) ^ (ringPairing L (vec1ToPauli (kiMatrix.mulVec u)) (vec1ToPauli (kiMatrix.mulVec w))).val) -
        ((-1 : ℂ) ^ (ringPairing L (vec1ToPauli u) (vec1ToPauli w)).val) * (σw * σu)) •
        (kiRingWeyl L (kiMatrix.mulVec w) * kiRingWeyl L (kiMatrix.mulVec u)) = 0 := by
      rw [sub_smul, hconj, sub_eq_zero]
      congr 1; ring
    exact hnz ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne))
  have hpow_eq : ((-1 : ℂ) ^ (ringPairing L (vec1ToPauli (kiMatrix.mulVec u)) (vec1ToPauli (kiMatrix.mulVec w))).val) =
      ((-1 : ℂ) ^ (ringPairing L (vec1ToPauli u) (vec1ToPauli w)).val) := by
    apply mul_left_cancel₀ hσ_ne
    calc _ = _ := hscalar
      _ = σu * σw * ((-1 : ℂ) ^ (ringPairing L (vec1ToPauli u) (vec1ToPauli w)).val) := by ring
  rcases zmod2_eq_0_or_1 (ringPairing L (vec1ToPauli (kiMatrix.mulVec u)) (vec1ToPauli (kiMatrix.mulVec w))) with h1 | h1 <;>
  rcases zmod2_eq_0_or_1 (ringPairing L (vec1ToPauli u) (vec1ToPauli w)) with h2 | h2 <;>
  rw [h1, h2] at hpow_eq ⊢
  · exfalso; norm_num [ZMod.val_zero, ZMod.val_one] at hpow_eq
  · exfalso; norm_num [ZMod.val_zero, ZMod.val_one] at hpow_eq

/-- `ringPairing` is invariant under simultaneous `kiMatrixPow k` action (for `L ≥ 3`). -/
lemma ringPairing_kiMatrixPow_both (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (U : RingOp L) (hU : ImplementsKickedIsingOnRing L U)
    (k : ℤ) (u w : Fin 2 → Laurent1) :
    ringPairing L (vec1ToPauli ((kiMatrixPow k).mulVec u)) (vec1ToPauli ((kiMatrixPow k).mulVec w)) =
    ringPairing L (vec1ToPauli u) (vec1ToPauli w) := by
  have hnat : ∀ (n : ℕ) (u' w' : Fin 2 → Laurent1),
      ringPairing L (vec1ToPauli ((kiMatrixPow (n : ℤ)).mulVec u'))
        (vec1ToPauli ((kiMatrixPow (n : ℤ)).mulVec w')) =
      ringPairing L (vec1ToPauli u') (vec1ToPauli w') := by
    intro n
    induction n with
    | zero => intro u' w'; simp [kiMatrixPow]
    | succ n ih =>
      intro u' w'
      have hstep : ∀ v : Fin 2 → Laurent1,
          (kiMatrixPow ((n + 1 : ℕ) : ℤ)).mulVec v = kiMatrix.mulVec ((kiMatrixPow (n : ℤ)).mulVec v) := by
        intro v
        change (kiMatrix ^ (n + 1)).mulVec v = kiMatrix.mulVec ((kiMatrix ^ n).mulVec v)
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hstep u', hstep w', ringPairing_kiMatrix_both L hL U hU, ih]
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk; exact hnat k u w
  · have hpos : 0 ≤ -k := by omega
    lift -k to ℕ using hpos with n hn
    have hinv : kiMatrixPow (n : ℤ) * kiMatrixPow k = 1 := by
      rw [← kiMatrixPow_add, show (n : ℤ) + k = 0 by omega]; simp [kiMatrixPow]
    have := hnat n ((kiMatrixPow k).mulVec u) ((kiMatrixPow k).mulVec w)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.one_mulVec] at this
    exact this.symm

/-- For a kicked Ising circuit `α`, `α.M` acts as `kiMatrix` on `vec1ToPauli`. -/
lemma ki_symplecticPow_vec1ToPauli (α : CliffordCircuit 2 1 1) (hα : IsKickedIsingCircuit α)
    (k : ℤ) (v : Fin 2 → Laurent1) :
    (symplecticPow α.M k).mulVec (vec1ToPauli v) = vec1ToPauli ((kiMatrixPow k).mulVec v) := by
  let hom : Laurent1 →+* LaurentPoly 2 1 :=
    AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
  have h1 : ∀ w : Fin 2 → Laurent1, α.M.mulVec (vec1ToPauli w) = vec1ToPauli (kiMatrix.mulVec w) := by
    intro w
    funext i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
    cases i with
    | inl q =>
      fin_cases q
      change α.M (Sum.inl 0) (Sum.inl 0) * hom (w 0) + α.M (Sum.inl 0) (Sum.inr 0) * hom (w 1) =
        hom ((kiMatrix.mulVec w) 0)
      rw [hα.1 (Sum.inl 0) (Sum.inl 0), hα.1 (Sum.inl 0) (Sum.inr 0)]
      dsimp only
      change hom 1 * hom (w 0) + hom 1 * hom (w 1) = hom ((kiMatrix.mulVec w) 0)
      rw [← map_mul, ← map_mul, ← map_add]
      congr 1; simp [kiMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | inr q =>
      fin_cases q
      change α.M (Sum.inr 0) (Sum.inl 0) * hom (w 0) + α.M (Sum.inr 0) (Sum.inr 0) * hom (w 1) =
        hom ((kiMatrix.mulVec w) 1)
      rw [hα.1 (Sum.inr 0) (Sum.inl 0), hα.1 (Sum.inr 0) (Sum.inr 0)]
      dsimp only
      change hom kiTrace * hom (w 0) + hom (kiTrace + 1) * hom (w 1) = hom ((kiMatrix.mulVec w) 1)
      rw [← map_mul, ← map_mul, ← map_add]
      congr 1; simp [kiMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnat : ∀ (n : ℕ) (w : Fin 2 → Laurent1),
      (symplecticPow α.M (n : ℤ)).mulVec (vec1ToPauli w) = vec1ToPauli ((kiMatrixPow (n : ℤ)).mulVec w) := by
    intro n
    induction n with
    | zero => intro w; simp [symplecticPow, kiMatrixPow]
    | succ n ih =>
      intro w
      rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by omega,
          symplecticPow_add α.symplectic 1 (n : ℤ), ← Matrix.mulVec_mulVec, ih w]
      have hM1 : (symplecticPow α.M 1).mulVec (vec1ToPauli ((kiMatrixPow (n : ℤ)).mulVec w)) =
          α.M.mulVec (vec1ToPauli ((kiMatrixPow (n : ℤ)).mulVec w)) := by
        simp [symplecticPow]
      rw [hM1, h1]
      congr 1
      rw [show (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) by omega]
      change kiMatrix.mulVec ((kiMatrix ^ n).mulVec w) = (kiMatrix ^ (n + 1)).mulVec w
      rw [pow_succ', Matrix.mulVec_mulVec]
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk; exact hnat k v
  · have hpos : 0 ≤ -k := by omega
    lift -k to ℕ using hpos with n hn
    have hinv_M : symplecticPow α.M (n : ℤ) * symplecticPow α.M k = 1 := by
      rw [← symplecticPow_add α.symplectic (n : ℤ) k, show (n : ℤ) + k = 0 by omega, symplecticPow_zero]
    have hinv_ki : kiMatrixPow (n : ℤ) * kiMatrixPow k = 1 := by
      rw [← kiMatrixPow_add, show (n : ℤ) + k = 0 by omega]; simp [kiMatrixPow]
    have hcancel : (symplecticPow α.M (n : ℤ)).mulVec ((symplecticPow α.M k).mulVec (vec1ToPauli v)) =
        vec1ToPauli v := by
      rw [Matrix.mulVec_mulVec, hinv_M, Matrix.one_mulVec]
    have hcancel2 := hnat n ((kiMatrixPow k).mulVec v)
    rw [Matrix.mulVec_mulVec, hinv_ki, Matrix.one_mulVec] at hcancel2
    have hinv_inj : Function.Injective (symplecticPow α.M (n : ℤ)).mulVec := by
      intro x y hxy
      have := congr_arg (symplecticPow α.M k).mulVec hxy
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          show symplecticPow α.M k * symplecticPow α.M (n : ℤ) = 1 by
            rw [← symplecticPow_add α.symplectic k (n : ℤ), show k + (n : ℤ) = 0 by omega, symplecticPow_zero],
          Matrix.one_mulVec, Matrix.one_mulVec] at this
      exact this
    exact hinv_inj (by rw [hcancel, hcancel2])

/-- `symplecticPairing` on `vec1ToPauli` equals the constant term of `kiLambda`. -/
lemma symplecticPairing_vec1ToPauli_eq_kiLambda (u w : Fin 2 → Laurent1) :
    symplecticPairing (vec1ToPauli u) (vec1ToPauli w) = (kiLambda u w).coeff 0 := by
  simp only [symplecticPairing, kiLambda, vec1ToPauli,
    Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.J, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.one_apply_eq, Matrix.neg_apply]
  let emb : ℤ ↪ (Fin 1 → ℤ) := ⟨fun n _ => n, fun a b h => congr_fun h 0⟩
  let hom : Laurent1 →+* LaurentPoly 2 1 :=
    AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
  have hemb_c : ∀ f : Laurent1, (AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) f).coeff 0 = f.coeff 0 := by
    intro f
    change (Finsupp.mapDomain (⇑emb) f.coeff) (emb 0) = f.coeff 0
    exact Finsupp.mapDomain_apply_of_injective emb.injective f.coeff 0
  have hbar : ∀ f : Laurent1, antipode (hom f) = hom (antipode1 f) := by
    intro f
    have hcomp : ∀ {A B C : Type} (g₁ : A → B) (g₂ : B → C) (x : A →₀ ZMod 2),
        Finsupp.mapDomain g₂ (Finsupp.mapDomain g₁ x) = Finsupp.mapDomain (g₂ ∘ g₁) x := by
      intro A B C g₁ g₂ x
      exact (Finsupp.mapDomain_comp (f := g₁) (g := g₂) (v := x)).symm
    unfold antipode antipode1
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomainRingHom_apply]
    simp only [AddMonoidAlgebra.mapDomain]
    exact congrArg AddMonoidAlgebra.ofCoeff (by
      rw [hcomp, hcomp]
      rfl)
  have hcalc : hom (antipode1 (u 0) * w 1 + antipode1 (u 1) * w 0) =
      antipode (hom (u 0)) * hom (w 1) + antipode (hom (u 1)) * hom (w 0) := by
    rw [map_add, map_mul, map_mul, hbar, hbar]
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, CharTwo.neg_eq]
  have hlhs_eq :
      (antipode (AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) (u 0) : LaurentPoly 2 1) *
        (AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) (w 1) : LaurentPoly 2 1) +
        antipode (AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) (u 1) : LaurentPoly 2 1) *
        (AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) (w 0) : LaurentPoly 2 1)).coeff (0 : Fin 1 → ℤ) =
      (hom (antipode1 (u 0) * w 1 + antipode1 (u 1) * w 0)).coeff (0 : Fin 1 → ℤ) := by
    rw [hcalc]
    simp only [hom, AddMonoidAlgebra.mapDomainRingHom_apply]
    rfl
  rw [hlhs_eq]
  exact hemb_c _

/-- Case 2 (Thermal) infinite-chain vanishing: if `(kiRenorm^[j] (kiInit v)).2 = 0` and
`isThermalBase (kiRenorm^[j] (kiInit v)).1`, then every circuit- and shift-invariant
`WeylState 2 1 1` vanishes at `vec1ToPauli v`. -/
lemma case2_infinite_vanish
    (α : CliffordCircuit 2 1 1) (hα : IsKickedIsingCircuit α)
    (v : Fin 2 → Laurent1) (j : ℕ)
    (hβ : (kiRenorm^[j] (kiInit v)).2 = 0)
    (hγ : isThermalBase (kiRenorm^[j] (kiInit v)).1)
    (ω : WeylState 2 1 1)
    (hinv : IsCircuitInvariant α ω)
    (htrans : IsSublatticeTransInvariant 1 ω) :
    ω.val (vec1ToPauli v) = 0 := by
  let p : ℤ := (2 ^ j : ℤ)
  let γ : Laurent1 := (kiRenorm^[j] (kiInit v)).1
  let c : ℤ := if γ = 1 then 2 else 1
  have hpair : ∀ n : ℤ, n ≠ 0 → IsBalancedBase4 n →
      symplecticPairing (vec1ToPauli v)
        (vec1ToPauli (kiShiftVec1 (p * n) ((kiMatrixPow (p * (c * n))).mulVec v))) = 1 := by
    intro n hn hb
    have hnot_comm : ¬ kiShiftsCommute v 0 0 (p * (c * n)) (p * n) := by
      rw [kiShiftsCommute_iff]
      simp only [sub_zero, zero_sub]
      have hrest := lem_restrict_iter j (kiInit v).1 (kiInit v).2 (c * n) (-n)
      have hneg : (-(p * n)) = (2 : ℤ) ^ j * (-n) := by ring
      rw [show p * (c * n) = (2 : ℤ) ^ j * (c * n) from rfl, hneg, hrest, hβ, zero_mul, add_zero]
      have hγ_coeff : (γ * kiCheb (c * n)).coeff (-n) = 1 := by
        by_cases hγ1 : γ = 1
        · simp only [c, hγ1, ↓reduceIte, one_mul]
          rw [show (2 * n : ℤ) = -(2 * (-n)) by ring, kiCheb_neg]
          exact prop_base.2 (-n) (by omega) (isBalancedBase4_neg hb)
        · have hγ_other : γ = yInv + yVar ∨ γ = kiTrace := by
            rcases hγ with h | h | h
            · exact absurd h hγ1
            · exact Or.inl h
            · exact Or.inr h
          simp only [c, hγ1, ↓reduceIte, one_mul]
          rw [← kiCheb_neg n]
          exact prop_base.1 γ hγ_other (-n) (by omega)
      change (γ * kiCheb (c * n)).coeff (-n) ≠ 0
      rw [hγ_coeff]; decide
    have hne : (kiLambda v (kiShiftVec1 (p * n) ((kiMatrixPow (p * (c * n))).mulVec v))).coeff 0 ≠ 0 := by
      have h0_eq : (kiMatrixPow 0).mulVec v = v := by simp [kiMatrixPow]
      have hs0_eq : (fun i : Fin 2 => AddMonoidAlgebra.single (0 : ℤ) (1 : ZMod 2) * v i) = v := by
        funext i; simp [← AddMonoidAlgebra.one_def]
      unfold kiShiftsCommute at hnot_comm
      rw [h0_eq, hs0_eq] at hnot_comm
      exact hnot_comm
    rcases zmod2_eq_0_or_1 (symplecticPairing (vec1ToPauli v)
        (vec1ToPauli (kiShiftVec1 (p * n) ((kiMatrixPow (p * (c * n))).mulVec v)))) with h0 | h1
    · rw [symplecticPairing_vec1ToPauli_eq_kiLambda] at h0; exact absurd h0 hne
    · exact h1
  have hval_sign : ∀ (k : ℤ) (a : ℤ),
      ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
        ω.val (vec1ToPauli (kiShiftVec1 a ((kiMatrixPow k).mulVec v))) =
          σ * ω.val (vec1ToPauli v) := by
    intro k a
    have hshift : ω.val (vec1ToPauli (kiShiftVec1 a ((kiMatrixPow k).mulVec v))) =
        ω.val (vec1ToPauli ((kiMatrixPow k).mulVec v)) := by
      rw [vec1ToPauli_kiShiftVec1]
      simpa using htrans (fun _ => a) (vec1ToPauli ((kiMatrixPow k).mulVec v))
    rw [hshift, ← ki_symplecticPow_vec1ToPauli α hα k v]
    have hnat : ∀ (m : ℕ) (w : PauliVec 2 1 1),
        ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ω.val ((symplecticPow α.M (m : ℤ)).mulVec w) = σ * ω.val w := by
      intro m
      induction m with
      | zero => intro w; exact ⟨1, Or.inl rfl, by simp [symplecticPow]⟩
      | succ m ih =>
        intro w
        rcases ih (α.M.mulVec w) with ⟨σ₂, hσ₂, h2⟩
        have h1 : α.phase w * ω.val (α.M.mulVec w) = ω.val w := hinv w
        have hσ1 : α.phase w = 1 ∨ α.phase w = -1 := sq_eq_one_iff.mp (α.phase_order w)
        have hpow : (symplecticPow α.M ((m + 1 : ℕ) : ℤ)).mulVec w =
            (symplecticPow α.M (m : ℤ)).mulVec (α.M.mulVec w) := by
          rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega,
              symplecticPow_add α.symplectic (m : ℤ) 1, Matrix.mulVec_mulVec]
          congr 1; simp [symplecticPow]
        rw [hpow, h2]
        refine ⟨σ₂ * α.phase w, by rcases hσ₂ with rfl | rfl <;> rcases hσ1 with h | h <;> simp [h], ?_⟩
        calc σ₂ * ω.val (α.M.mulVec w)
            = σ₂ * (α.phase w * (α.phase w * ω.val (α.M.mulVec w))) := by
                rcases hσ1 with h | h <;> rw [h] <;> ring
          _ = σ₂ * α.phase w * ω.val w := by rw [h1]; ring
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk; exact hnat k (vec1ToPauli v)
    · have hpos : 0 ≤ -k := by omega
      lift -k to ℕ using hpos with m hm
      rcases hnat m ((symplecticPow α.M k).mulVec (vec1ToPauli v)) with ⟨σ, hσ, h⟩
      rw [Matrix.mulVec_mulVec, ← symplecticPow_add α.symplectic (m : ℤ) k,
          show (m : ℤ) + k = 0 by omega, symplecticPow_zero, Matrix.one_mulVec] at h
      refine ⟨σ, hσ, ?_⟩
      rcases hσ with rfl | rfl
      · simpa using h.symm
      · simp only [neg_one_mul] at h ⊢; rw [h, neg_neg]
  have hnorm_le : ∀ J : ℕ, ‖ω.val (vec1ToPauli v)‖ ^ 2 ≤ 1 / ((2 ^ J : ℕ) : ℝ) := by
    intro J
    let e : Fin (2 ^ J) ≃ (Fin J → Bool) :=
      Fintype.equivOfCardEq (by simp [Fintype.card_pi])
    let uVec : Fin (2 ^ J) → (Fin 2 → Laurent1) := fun i =>
      let n := balancedSum J (e i)
      kiShiftVec1 (p * n) ((kiMatrixPow (p * (c * n))).mulVec v)
    let u : Fin (2 ^ J) → PauliVec 2 1 1 := fun i => vec1ToPauli (uVec i)
    have hσ_ex : ∀ i : Fin (2 ^ J), ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
        σ * ω.val (u i) = ω.val (vec1ToPauli v) := by
      intro i
      rcases hval_sign (p * (c * balancedSum J (e i))) (p * balancedSum J (e i)) with ⟨σ, hσ, h⟩
      refine ⟨σ, hσ, ?_⟩
      change σ * ω.val (vec1ToPauli (kiShiftVec1 (p * balancedSum J (e i))
        ((kiMatrixPow (p * (c * balancedSum J (e i)))).mulVec v))) = ω.val (vec1ToPauli v)
      rw [h]
      rcases hσ with rfl | rfl <;> ring
    choose σ hσ hσ_val using hσ_ex
    have hanti : ∀ i l : Fin (2 ^ J), i ≠ l → symplecticPairing (u i) (u l) = 1 := by
      intro i l hil
      have he_ne : e i ≠ e l := fun heq => hil (e.injective heq)
      have hdiff := balancedSum_diff_props J (e l) (e i)
      set d : ℤ := balancedSum J (e l) - balancedSum J (e i)
      have hdn : d ≠ 0 := hdiff.1 (Ne.symm he_ne)
      have hdb : IsBalancedBase4 d := hdiff.2.1
      have hsym_inv :
          symplecticPairing (u i) (u l) =
          symplecticPairing (vec1ToPauli v)
            (vec1ToPauli (kiShiftVec1 (p * d) ((kiMatrixPow (p * (c * d))).mulVec v))) := by
        show symplecticPairing (vec1ToPauli (uVec i)) (vec1ToPauli (uVec l)) = _
        rw [symplecticPairing_vec1ToPauli_eq_kiLambda, symplecticPairing_vec1ToPauli_eq_kiLambda]
        refine congr_arg (fun f : Laurent1 => f.coeff 0) ?_
        have h1 : kiLambda (uVec i) (uVec l) =
            kiLambda ((kiMatrixPow (p * (c * balancedSum J (e i)))).mulVec v)
              (kiShiftVec1 (p * d) ((kiMatrixPow (p * (c * balancedSum J (e l)))).mulVec v)) := by
          have hsh := kiLambda_kiShiftVec1_both (-(p * balancedSum J (e i))) (uVec i) (uVec l)
          have hui : kiShiftVec1 (-(p * balancedSum J (e i))) (uVec i) =
              (kiMatrixPow (p * (c * balancedSum J (e i)))).mulVec v := by
            dsimp only [uVec]; rw [kiShiftVec1_add, neg_add_cancel]
            funext q; simp [kiShiftVec1, ← AddMonoidAlgebra.one_def]
          have hul : kiShiftVec1 (-(p * balancedSum J (e i))) (uVec l) =
              kiShiftVec1 (p * d) ((kiMatrixPow (p * (c * balancedSum J (e l)))).mulVec v) := by
            dsimp only [uVec]; rw [kiShiftVec1_add]
            congr 1; ring
          rw [hui, hul] at hsh
          exact hsh.symm
        rw [h1]
        have hmat := kiLambda_kiMatrixPow_both (-(p * (c * balancedSum J (e i))))
          ((kiMatrixPow (p * (c * balancedSum J (e i)))).mulVec v)
          (kiShiftVec1 (p * d) ((kiMatrixPow (p * (c * balancedSum J (e l)))).mulVec v))
        rw [Matrix.mulVec_mulVec, ← kiMatrixPow_add, neg_add_cancel,
            show kiMatrixPow 0 = 1 from by simp [kiMatrixPow], Matrix.one_mulVec] at hmat
        rw [← kiShiftVec1_mulVec, Matrix.mulVec_mulVec, ← kiMatrixPow_add,
            show -(p * (c * balancedSum J (e i))) + p * (c * balancedSum J (e l)) =
              p * (c * d) by ring] at hmat
        exact hmat.symm
      rw [hsym_inv]
      exact hpair d hdn hdb
    exact weylState_clique_bound (Nat.one_le_pow J 2 (by norm_num)) ω u σ (ω.val (vec1ToPauli v))
      hσ hσ_val hanti
  have hsq0 : ‖ω.val (vec1ToPauli v)‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖ω.val (vec1ToPauli v)‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    rcases exists_nat_gt (1 / (‖ω.val (vec1ToPauli v)‖ ^ 2)) with ⟨J, hJ⟩
    have hle := hnorm_le J
    have hpow_gt : (J : ℝ) < ((2 ^ J : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_two_pow_self
    have hlt : 1 / ((2 ^ J : ℕ) : ℝ) < ‖ω.val (vec1ToPauli v)‖ ^ 2 := by
      have hposJ : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := by positivity
      have h1 : 1 / (‖ω.val (vec1ToPauli v)‖ ^ 2) < ((2 ^ J : ℕ) : ℝ) := lt_trans hJ hpow_gt
      exact (div_lt_iff₀ hposJ).mpr (by
        have := (div_lt_iff₀ hpos).mp h1
        linarith)
    linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Case 2 (Thermal) finite-ring decay bound (Corollary 4.9 / Theorem 4.10(2)). -/
lemma case2_ring_bound
    (v : Fin 2 → Laurent1) (len : ℕ) (hlen : HasLength v len)
    (j : ℕ)
    (hβ : (kiRenorm^[j] (kiInit v)).2 = 0)
    (hγ : isThermalBase (kiRenorm^[j] (kiInit v)).1)
    (L : ℕ) [NeZero L] (hL_gt : 2 ^ j + len + 1 < L)
    (U : RingOp L) (hU : ImplementsKickedIsingOnRing L U)
    (ψ : RingBasis L → ℂ)
    (hψ : IsJointEigenvectorTorus 1 (fun _ : Fin 1 => L) U ψ) :
    ‖expectVal ψ (kiRingWeyl L v)‖ ≤
      2 * ((2 : ℝ) ^ j / ((L : ℝ) - (len : ℝ) - 1)) ^ ((1 : ℝ) / 4) := by
  have hL3 : 3 ≤ L := by have := Nat.one_le_pow j 2 (by norm_num); omega
  let p : ℤ := (2 ^ j : ℤ)
  let γ : Laurent1 := (kiRenorm^[j] (kiInit v)).1
  let c : ℤ := if γ = 1 then 2 else 1
  have hc_le : c ≤ 2 := by dsimp [c]; split_ifs <;> omega
  have hc_pos : 1 ≤ c := by dsimp [c]; split_ifs <;> omega
  -- Choose maximal J such that 2^j * 4^J < L - len - 1
  let M : ℕ := L - len - 1
  have hM_gt : 2 ^ j < M := by omega
  have hex_J : ∃ J : ℕ, 2 ^ j * 4 ^ J < M ∧ M ≤ 2 ^ j * 4 ^ (J + 1) := by
    have hfin : ∃ J : ℕ, M ≤ 2 ^ j * 4 ^ (J + 1) := by
      refine ⟨M, ?_⟩
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have h2 : M < 4 ^ (M + 1) := by
        calc M < 2 ^ M := Nat.lt_two_pow_self
          _ ≤ 4 ^ M := Nat.pow_le_pow_left (by norm_num) M
          _ ≤ 4 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    let J := Nat.find hfin
    refine ⟨J, ?_, Nat.find_spec hfin⟩
    cases hJ : J with
    | zero => simpa using hM_gt
    | succ J' =>
      have hnot := Nat.find_min hfin (show J' < J by omega)
      omega
  rcases hex_J with ⟨J, hJ_lt, hJ_ge⟩
  let e : Fin (2 ^ J) ≃ (Fin J → Bool) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_pi])
  let uVec : Fin (2 ^ J) → (Fin 2 → Laurent1) := fun i =>
    let n := balancedSum J (e i)
    kiShiftVec1 (p * n) ((kiMatrixPow (p * (c * n))).mulVec v)
  have hσ_ex : ∀ i : Fin (2 ^ J), ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      expectVal ψ (kiRingWeyl L (uVec i)) = σ * expectVal ψ (kiRingWeyl L v) := by
    intro i
    let n := balancedSum J (e i)
    let k : ℤ := p * (c * n)
    have hnat_ex : ∀ (m : ℕ) (w : Fin 2 → Laurent1) (a : ℤ), ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
        σ * expectVal ψ (kiRingWeyl L (kiShiftVec1 a ((kiMatrixPow (m : ℤ)).mulVec w))) =
          expectVal ψ (kiRingWeyl L w) := fun m w a =>
      kiRing_expectVal_shift_pow L hL3 U hU ψ hψ w m a
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk with m hm
      rcases hnat_ex m v (p * n) with ⟨σ, hσ, h⟩
      refine ⟨σ, hσ, ?_⟩
      change expectVal ψ (kiRingWeyl L (kiShiftVec1 (p * n) ((kiMatrixPow k).mulVec v))) = _
      rw [← hm]
      rcases hσ with rfl | rfl
      · simpa using h
      · simp only [neg_one_mul] at h ⊢; rw [← h, neg_neg]
    · have hneg : 0 ≤ -k := by omega
      lift -k to ℕ using hneg with m hm
      have hinv : (kiMatrixPow (m : ℤ)).mulVec ((kiMatrixPow k).mulVec v) = v := by
        rw [Matrix.mulVec_mulVec, ← kiMatrixPow_add, show (m : ℤ) + k = 0 by omega]
        simp [kiMatrixPow]
      rcases hnat_ex m (kiShiftVec1 (p * n) ((kiMatrixPow k).mulVec v)) (-(p * n)) with ⟨σ, hσ, h⟩
      have hsimp : kiShiftVec1 (-(p * n)) ((kiMatrixPow (m : ℤ)).mulVec (kiShiftVec1 (p * n) ((kiMatrixPow k).mulVec v))) = v := by
        rw [← kiShiftVec1_mulVec, kiShiftVec1_add, neg_add_cancel, hinv]
        funext idx; simp [kiShiftVec1, ← AddMonoidAlgebra.one_def]
      rw [hsimp] at h
      refine ⟨σ, hσ, ?_⟩
      change expectVal ψ (kiRingWeyl L (kiShiftVec1 (p * n) ((kiMatrixPow k).mulVec v))) = _
      exact h.symm
  choose σ hσ hσ_val using hσ_ex
  let A : Fin (2 ^ J) → RingOp L := fun i => σ i • kiRingWeyl L (uVec i)
  have hA_herm : ∀ i, (A i)ᴴ = A i := by
    intro i
    simp only [A, Matrix.conjTranspose_smul, kiRingWeyl_conjTranspose]
    rcases hσ i with h | h <;> simp [h]
  have hA_sq : ∀ i, A i * A i = 1 := by
    intro i
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, kiRingWeyl_sq]
    rcases hσ i with h | h <;> simp [h]
  have hA_val : ∀ i, expectVal ψ (A i) = expectVal ψ (kiRingWeyl L v) := by
    intro i
    have hsm : expectVal ψ (σ i • kiRingWeyl L (uVec i)) = σ i * expectVal ψ (kiRingWeyl L (uVec i)) := by
      simp only [expectVal, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
    change expectVal ψ (σ i • kiRingWeyl L (uVec i)) = _
    rw [hsm, hσ_val i]
    rcases hσ i with h | h <;> simp [h]
  have hA_anti : ∀ i l : Fin (2 ^ J), i ≠ l → A i * A l = -(A l * A i) := by
    intro i l hil
    have he_ne : e i ≠ e l := fun heq => hil (e.injective heq)
    have hdiff := balancedSum_diff_props J (e l) (e i)
    set d : ℤ := balancedSum J (e l) - balancedSum J (e i)
    have hdn : d ≠ 0 := hdiff.1 (Ne.symm he_ne)
    have hdb : IsBalancedBase4 d := hdiff.2.1
    have h3d : 3 * d.natAbs ≤ 4 ^ J - 1 := hdiff.2.2
    have hpair_eq : ringPairing L (vec1ToPauli (uVec i)) (vec1ToPauli (uVec l)) = 1 := by
      -- Reduce to ringPairing L v (shift (p * d) (M^(p * c * d) v))
      have hsh := ringPairing_kiShiftVec1_both L (-(p * balancedSum J (e i))) (uVec i) (uVec l)
      have hu_i_sh : kiShiftVec1 (-(p * balancedSum J (e i))) (uVec i) =
          (kiMatrixPow (p * (c * balancedSum J (e i)))).mulVec v := by
        dsimp only [uVec]; rw [kiShiftVec1_add, neg_add_cancel]
        funext idx; simp [kiShiftVec1, ← AddMonoidAlgebra.one_def]
      have hu_l_sh : kiShiftVec1 (-(p * balancedSum J (e i))) (uVec l) =
          kiShiftVec1 (p * d) ((kiMatrixPow (p * (c * balancedSum J (e l)))).mulVec v) := by
        dsimp only [uVec]; rw [kiShiftVec1_add]
        congr 1; ring
      rw [hu_i_sh, hu_l_sh] at hsh
      rw [← hsh]
      have hmat := ringPairing_kiMatrixPow_both L hL3 U hU (-(p * (c * balancedSum J (e i))))
        ((kiMatrixPow (p * (c * balancedSum J (e i)))).mulVec v)
        (kiShiftVec1 (p * d) ((kiMatrixPow (p * (c * balancedSum J (e l)))).mulVec v))
      rw [Matrix.mulVec_mulVec, ← kiMatrixPow_add, neg_add_cancel,
          show kiMatrixPow 0 = 1 from by simp [kiMatrixPow], Matrix.one_mulVec] at hmat
      rw [← kiShiftVec1_mulVec, Matrix.mulVec_mulVec, ← kiMatrixPow_add,
          show -(p * (c * balancedSum J (e i))) + p * (c * balancedSum J (e l)) =
            p * (c * d) by ring] at hmat
      rw [← hmat]
      -- Now apply ringPairing_eq_kiLambda_coeff_zero using the support bound
      have hnowrap : ∀ a ∈ kiSupport v,
          ∀ b ∈ kiSupport (kiShiftVec1 (p * d) ((kiMatrixPow (p * (c * d))).mulVec v)),
          (a - b).natAbs < L := by
        intro a ha b hb
        have hb' := kiSupport_shiftVec1 (p * d) _ b hb
        rcases kiSupport_kiMatrixPow_int_mulVec (p * (c * d)) v (b - p * d) hb' with ⟨a', ha', hdist⟩
        have hlen_ab : (a - a').natAbs ≤ len := by
          rcases hlen.2 with ⟨a0, hsub⟩
          have ha_in := hsub a ha
          have ha'_in := hsub a' ha'
          omega
        have hp_nat : p.natAbs = 2 ^ j := by simp [p]
        have hc_nat : c.natAbs ≤ 2 := by dsimp [c]; split_ifs <;> decide
        have hpd : (p * d).natAbs = 2 ^ j * d.natAbs := by
          rw [Int.natAbs_mul, hp_nat]
        have hpcd : (p * (c * d)).natAbs ≤ 2 ^ j * (2 * d.natAbs) := by
          rw [Int.natAbs_mul, Int.natAbs_mul, hp_nat]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc_nat)
        have htri : (a - b).natAbs ≤ (a - a').natAbs + (b - p * d - a').natAbs + (p * d).natAbs := by
          omega
        have hbound : (a - b).natAbs ≤ len + 2 ^ j * (3 * d.natAbs) := by
          calc (a - b).natAbs
              ≤ len + 2 ^ j * (2 * d.natAbs) + 2 ^ j * d.natAbs := by omega
            _ = len + 2 ^ j * (3 * d.natAbs) := by ring
        have h4pos : 1 ≤ 4 ^ J := Nat.one_le_pow J 4 (by norm_num)
        calc (a - b).natAbs
            ≤ len + 2 ^ j * (3 * d.natAbs) := hbound
          _ ≤ len + 2 ^ j * (4 ^ J - 1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h3d) len
          _ ≤ len + 2 ^ j * 4 ^ J := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) len
          _ < len + M := Nat.add_lt_add_left hJ_lt len
          _ < L := by omega
      rw [ringPairing_eq_kiLambda_coeff_zero L _ _ hnowrap]
      have hrest := lem_restrict_iter j (kiInit v).1 (kiInit v).2 (c * d) (-d)
      rw [hβ, zero_mul, add_zero] at hrest
      have hki_eq : (kiLambda v (kiShiftVec1 (p * d) ((kiMatrixPow (p * (c * d))).mulVec v))).coeff 0 =
          ((kiInit v).1 * kiCheb (p * (c * d)) + (kiInit v).2 * kiCheb (p * (c * d) - 1)).coeff (-(p * d)) := by
        have hv0 : kiLambda v (kiShiftVec1 (p * d) ((kiMatrixPow (p * (c * d))).mulVec v)) =
            AddMonoidAlgebra.single (p * d) (1 : ZMod 2) * kiLambda v ((kiMatrixPow (p * (c * d))).mulVec v) := by
          unfold kiLambda kiShiftVec1
          ring
        rw [hv0, laurent1_single_one_mul_coeff, zero_sub]
        have hcheb : kiLambda v ((kiMatrixPow (p * (c * d))).mulVec v) =
            (kiInit v).1 * kiCheb (p * (c * d)) + (kiInit v).2 * kiCheb (p * (c * d) - 1) := by
          rw [kiMatrixPow_eq_cheb, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
              Matrix.one_mulVec, kiLambda_add_right, kiLambda_smul_right, kiLambda_smul_right]
          change kiCheb (p * (c * d)) * (kiInit v).1 + kiCheb (p * (c * d) - 1) * (kiInit v).2 = _
          ring
        rw [hcheb]
      rw [hki_eq, show (-(p * d)) = (2 : ℤ) ^ j * (-d) by ring, hrest]
      change (γ * kiCheb (c * d)).coeff (-d) = 1
      by_cases hγ1 : γ = 1
      · simp only [c, hγ1, ↓reduceIte, one_mul]
        rw [show (2 * d : ℤ) = -(2 * (-d)) by ring, kiCheb_neg]
        exact prop_base.2 (-d) (by omega) (isBalancedBase4_neg hdb)
      · have hγ_other : γ = yInv + yVar ∨ γ = kiTrace := by
          rcases hγ with h | h | h
          · exact absurd h hγ1
          · exact Or.inl h
          · exact Or.inr h
        simp only [c, hγ1, ↓reduceIte, one_mul]
        rw [← kiCheb_neg d]
        exact prop_base.1 γ hγ_other (-d) (by omega)
    have hcomm := torusWeyl2_anticomm_of_pairing_one L (vec1ToPauli (uVec i)) (vec1ToPauli (uVec l)) hpair_eq
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    change (σ l * σ i) • (kiRingWeyl L (uVec i) * kiRingWeyl L (uVec l)) =
      -((σ i * σ l) • (kiRingWeyl L (uVec l) * kiRingWeyl L (uVec i)))
    unfold kiRingWeyl
    rw [hcomm, smul_neg, mul_comm (σ l) (σ i)]
  have hsq_bound : ‖expectVal ψ (kiRingWeyl L v)‖ ^ 2 ≤ 1 / ((2 ^ J : ℕ) : ℝ) :=
    ring_clique_bound (Nat.one_le_pow J 2 (by norm_num)) A ψ (expectVal ψ (kiRingWeyl L v))
      hψ.1 hA_herm hA_sq hA_anti hA_val
  have hM_pos : (0 : ℝ) < (L : ℝ) - (len : ℝ) - 1 := by
    have : (len + 1 : ℕ) < L := by omega
    have hcast : ((len + 1 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have hM_le_real : (L : ℝ) - (len : ℝ) - 1 ≤ 4 * (2 : ℝ) ^ j * (4 : ℝ) ^ J := by
    have hcast : (M : ℝ) ≤ ((2 ^ j * 4 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast hJ_ge
    have hM_eq : (M : ℝ) = (L : ℝ) - (len : ℝ) - 1 := by
      have : len + 1 ≤ L := by omega
      dsimp [M]
      rw [Nat.cast_sub (by omega : 1 ≤ L - len), Nat.cast_sub (by omega : len ≤ L)]
      push_cast; ring
    rw [hM_eq] at hcast
    push_cast at hcast
    linarith [show (2 : ℝ) ^ j * (4 : ℝ) ^ (J + 1) = 4 * (2 : ℝ) ^ j * (4 : ℝ) ^ J by ring]
  have hinv_le : 1 / ((2 ^ J : ℕ) : ℝ) ≤
      (2 * ((2 : ℝ) ^ j / ((L : ℝ) - (len : ℝ) - 1)) ^ ((1 : ℝ) / 4)) ^ 2 := by
    have h4J_pos : (0 : ℝ) < (4 : ℝ) ^ J := by positivity
    have h2J_pos : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := by positivity
    have h2J_sq : ((2 ^ J : ℕ) : ℝ) ^ 2 = (4 : ℝ) ^ J := by
      push_cast; rw [← pow_mul, mul_comm J 2, pow_mul]; norm_num
    have hrat_pos : 0 < (2 : ℝ) ^ j / ((L : ℝ) - (len : ℝ) - 1) := by positivity
    have hrhs_eq : (2 * ((2 : ℝ) ^ j / ((L : ℝ) - (len : ℝ) - 1)) ^ ((1 : ℝ) / 4)) ^ 2 =
        4 * ((2 : ℝ) ^ j / ((L : ℝ) - (len : ℝ) - 1)) ^ ((1 : ℝ) / 2) := by
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      congr 1
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hrat_pos)]
      norm_num
    rw [hrhs_eq]
    have hstep1 : 1 / (4 : ℝ) ^ J ≤ 4 * (2 : ℝ) ^ j / ((L : ℝ) - (len : ℝ) - 1) := by
      rw [div_le_div_iff₀ h4J_pos hM_pos]
      linarith
    have hstep2 : (1 / (4 : ℝ) ^ J) ^ ((1 : ℝ) / 2) ≤
        (4 * ((2 : ℝ) ^ j / ((L : ℝ) - (len : ℝ) - 1))) ^ ((1 : ℝ) / 2) := by
      apply Real.rpow_le_rpow (by positivity)
      · simpa [mul_div_assoc] using hstep1
      · norm_num
    have hlhs_rpow : (1 / (4 : ℝ) ^ J) ^ ((1 : ℝ) / 2) = 1 / ((2 ^ J : ℕ) : ℝ) := by
      rw [show 1 / (4 : ℝ) ^ J = (1 / ((2 ^ J : ℕ) : ℝ)) ^ (2 : ℕ) by rw [div_pow, one_pow, h2J_sq]]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hlhs_rpow] at hstep2
    have hrhs_le : (4 * ((2 : ℝ) ^ j / ((L : ℝ) - (len : ℝ) - 1))) ^ ((1 : ℝ) / 2) ≤
        4 * ((2 : ℝ) ^ j / ((L : ℝ) - (len : ℝ) - 1)) ^ ((1 : ℝ) / 2) := by
      rw [Real.mul_rpow (by norm_num) (le_of_lt hrat_pos)]
      have h4sqrt : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4sqrt]
      have hnn : 0 ≤ ((2 : ℝ) ^ j / ((L : ℝ) - (len : ℝ) - 1)) ^ ((1 : ℝ) / 2) := by positivity
      linarith
    exact le_trans hstep2 hrhs_le
  have hrhs_nn : 0 ≤ 2 * ((2 : ℝ) ^ j / ((L : ℝ) - (len : ℝ) - 1)) ^ ((1 : ℝ) / 4) := by positivity
  nlinarith [norm_nonneg (expectVal ψ (kiRingWeyl L v)), hsq_bound, hinv_le, hrhs_nn]

end Case2Thermal

/-! ## Section 5: Case 1 (Non-thermal) — Orbit Stabilizer State & Averaging -/

section Case1NonThermal

/-- Iterated Frobenius endomorphism `frob2^[j]` equals raising to the `2^j`-th power. -/
lemma frob2_iter_eq_pow (j : ℕ) (f : Laurent1) : frob2^[j] f = f ^ (2 ^ j) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, frob2_eq_sq, ih, ← pow_mul, pow_succ']

/-- `frob2^[j]` as a ring homomorphism on `Laurent1`. -/
noncomputable def frob2Iter (j : ℕ) : Laurent1 →+* Laurent1 :=
  (frob2 : Laurent1 →+* Laurent1) ^ j

lemma frob2Iter_apply (j : ℕ) (f : Laurent1) : frob2Iter j f = frob2^[j] f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [frob2Iter, pow_succ', Function.iterate_succ_apply']
    exact congr_arg frob2 ih


end Case1NonThermal
end CliffordETH
