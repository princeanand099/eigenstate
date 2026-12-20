import ChallengeDefs
import CliffordETH
import Solution

namespace CliffordETH.SanityChecks

/-- Concrete nontrivial witness: the 1D spatial shift Clifford QCA `M = y • I₂` on qubits
(non-identity symplectic Laurent matrix with trivial phase). -/
noncomputable def shiftQCAWitness : CliffordCircuit 2 1 1 where
  M := (shiftMonomial (ℓ := 2) (d := 1) (fun _ => (1 : ℤ))) •
       (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (LaurentPoly 2 1))
  symplectic := by
    have hmul : shiftMonomial (ℓ := 2) (d := 1) (-fun _ => (1 : ℤ)) *
        shiftMonomial (ℓ := 2) (d := 1) (fun _ => (1 : ℤ)) = 1 := by
      simp [shiftMonomial, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
    ext i j
    rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
    all_goals
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0
      simp only [adjointMat, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.map_apply,
        Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      simp [antipode, shiftMonomial, negVecAddHom, AddMonoidAlgebra.mapDomainRingHom_apply,
            AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.one_def]
  phase := fun _ => 1
  phase_zero := rfl
  phase_shift := fun _ _ => rfl
  phase_unit := fun _ => by simp
  phase_star := fun _ => by simp
  phase_hom := fun u w => by
    have hsmul : ∀ v : PauliVec 2 1 1,
        ((shiftMonomial (ℓ := 2) (d := 1) (fun _ => (1 : ℤ))) •
          (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (LaurentPoly 2 1))).mulVec v =
        shiftVec (fun _ => (1 : ℤ)) v := by
      intro v; funext k; simp [Matrix.smul_mulVec, shiftVec]
    rw [one_mul, one_mul, mul_one, hsmul u, hsmul w]
    exact weylCocycle_shiftVec (fun _ => (1 : ℤ)) u w
  phase_order := fun _ => by simp

/-- Non-vacuity check: `Z_0` is a nonzero local Pauli observable of length 1. -/
theorem pauliZ0_hasLength :
    let v : Fin 2 → Laurent1 := ![0, 1]
    v ≠ 0 ∧ HasLength v 1 := by
  refine ⟨?_, ⟨le_refl 1, 0, ?_⟩⟩
  · intro h
    have h1 := congr_fun h 1
    simp at h1
  · intro a ha
    simp only [kiSupport, Finset.mem_union, Matrix.cons_val_zero, Matrix.cons_val_one,
      AddMonoidAlgebra.coeff_zero, Finsupp.support_zero,
      Finset.notMem_empty, false_or] at ha
    have h1 : (1 : Laurent1).coeff = Finsupp.single (0 : ℤ) (1 : ZMod 2) := rfl
    rw [h1, Finsupp.support_single _ (by decide)] at ha
    simp only [Finset.mem_singleton] at ha
    omega

/-- Non-vacuity check: `kiInit` on `Z_0` is nonzero and thermalizes in 0 steps
(`(1, 0)` with `isThermalBase 1`). -/
theorem pauliZ0_thermal_base :
    let v : Fin 2 → Laurent1 := ![0, 1]
    (kiInit v).2 = 0 ∧ isThermalBase (kiInit v).1 := by
  dsimp only [kiInit, kiLambda, isThermalBase]
  constructor
  · simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  · left
    simp [kiMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]

end CliffordETH.SanityChecks
