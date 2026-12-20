import ChallengeDefs
import StrongETHCircuits
import Solution

namespace StrongETHCircuits.SanityChecks

/-- Concrete nontrivial witness: `pauliX` is in `unitaryGroup (Fin 2) ℂ` and does not commute with `pauliZ`. -/
theorem pauliX_mem_unitary_noncomm :
    pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ pauliX * pauliZ ≠ pauliZ * pauliX := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01

/-- Non-vacuity witness for Main Theorem 2(2): there exist concrete `b, h : ℝ` with
`tan b = 3/5` and `tan h = 3/4`. -/
theorem strict_witness_params_exist :
    ∃ b h : ℝ, Real.tan b = 3 / 5 ∧ Real.tan h = 3 / 4 :=
  ⟨Real.arctan (3 / 5), Real.arctan (3 / 4), Real.tan_arctan _, Real.tan_arctan _⟩

/-- Non-vacuity witness for Main Theorem 3(2b): `isTauShiftInvariant 0` is inhabited by a
genuine invariant infinite-chain state with `‖ω(Z₀)‖ = 1/2`. -/
theorem inv_state_witness_exists :
    ∃ ω : InfChainState, isTauShiftInvariant 0 ω ∧ ‖ω.toFun pauliZ0‖ = 1 / 2 := by
  simpa using thm_rank1_equality 0

end StrongETHCircuits.SanityChecks
