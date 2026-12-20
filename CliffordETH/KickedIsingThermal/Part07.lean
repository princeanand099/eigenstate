import ChallengeDefs
import CliffordETH.CartierChevalley
import CliffordETH.KickedIsingRenorm
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import CliffordETH.KickedIsingThermal.Part06

namespace CliffordETH
open scoped Matrix
/-! ## Section 6: Mutual Exclusivity and Main Theorem `main_classif_proved` -/

/-- Exact statement of `CliffordETH.main_classif` in `comparator/Challenge.lean`, proved
completely with zero `sorry`. -/
theorem main_classif_proved
    (α : CliffordCircuit 2 1 1)
    (hα : IsKickedIsingCircuit α) :
    ∃ C : ℕ,
      ∀ (v : Fin 2 → Laurent1) (len : ℕ),
        v ≠ 0 →
        HasLength v len →
        let case1 : Prop :=
          ∃ j : ℕ,
            j ≤ C * (Nat.log 2 len + 1) ∧
            kiRenorm^[j] (kiInit v) = (0, 0) ∧
            (∀ j' < j, kiRenorm^[j'] (kiInit v) ≠ (0, 0)) ∧
            (∀ k₁ a₁ k₂ a₂ : ℤ,
              kiShiftsCommute v ((2 ^ j : ℤ) * k₁) ((2 ^ j : ℤ) * a₁)
                                ((2 ^ j : ℤ) * k₂) ((2 ^ j : ℤ) * a₂)) ∧
            (∃ ω : WeylState 2 1 1,
              IsCircuitInvariant α ω ∧
              IsSublatticeTransInvariant 1 ω ∧
              ‖ω.val (vec1ToPauli v)‖ = (4 : ℝ) ^ (-(j : ℤ)))
        let case2 : Prop :=
          ∃ j : ℕ,
            j ≤ C * (Nat.log 2 len + 1) ∧
            (kiRenorm^[j] (kiInit v)).2 = 0 ∧
            isThermalBase (kiRenorm^[j] (kiInit v)).1 ∧
            (∀ ω : WeylState 2 1 1,
              IsCircuitInvariant α ω →
              IsSublatticeTransInvariant 1 ω →
              ω.val (vec1ToPauli v) = 0) ∧
            (∀ (L : ℕ) [NeZero L],
              2 ^ j + len + 1 < L →
              ∀ (U : TorusOp 2 1 (fun _ : Fin 1 => L)),
                ImplementsKickedIsingOnRing L U →
                ∀ ψ : TorusBasis 2 1 (fun _ : Fin 1 => L) → ℂ,
                  IsJointEigenvectorTorus 1 (fun _ : Fin 1 => L) U ψ →
                  ‖expectVal ψ (kiRingWeyl L v)‖ ≤
                    2 * ((2 : ℝ) ^ j / ((L : ℝ) - (len : ℝ) - 1)) ^ ((1 : ℝ) / 4))
        (case1 ∧ ¬case2) ∨ (case2 ∧ ¬case1) := by
  obtain ⟨C, hC⟩ := lem_term
  refine ⟨C, ?_⟩
  intro v len hv hlen
  -- Mutual exclusivity helper: (0, 0) and (γ, 0) with `isThermalBase γ` are distinct fixed points.
  have hmutex : ∀ (j₁ j₂ : ℕ),
      kiRenorm^[j₁] (kiInit v) = (0, 0) →
      (kiRenorm^[j₂] (kiInit v)).2 = 0 →
      isThermalBase (kiRenorm^[j₂] (kiInit v)).1 →
      False := by
    intro j₁ j₂ h1 h2β h2γ
    have hfix1 : ∀ k : ℕ, kiRenorm^[j₁ + k] (kiInit v) = (0, 0) := by
      intro k; induction k with
      | zero => simpa using h1
      | succ k ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih, kiRenorm_fixed_zero]
    have hfix2 : ∀ k : ℕ, kiRenorm^[j₂ + k] (kiInit v) = kiRenorm^[j₂] (kiInit v) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.add_succ, Function.iterate_succ_apply', ih]
        have heq : kiRenorm^[j₂] (kiInit v) = ((kiRenorm^[j₂] (kiInit v)).1, 0) :=
          Prod.ext rfl h2β
        rw [heq]; exact kiRenorm_fixed_thermal _ h2γ
    have hsame : kiRenorm^[j₂] (kiInit v) = (0, 0) := by
      have ha := hfix1 j₂
      have hb := hfix2 j₁
      rw [add_comm j₂ j₁] at hb
      exact hb.symm.trans ha
    have hγ0 : (kiRenorm^[j₂] (kiInit v)).1 = 0 := congr_arg Prod.fst hsame
    rw [hγ0] at h2γ
    rcases h2γ with h | h | h
    · exact zero_ne_one h
    · have := congr_arg (fun f : Laurent1 => f.coeff 1) h
      simp [yInv, yVar] at this
    · have := congr_arg (fun f : Laurent1 => f.coeff 0) h
      simp [yInv, yVar] at this
  have hterm_ex := hC v len hlen
  rcases hterm_ex with ⟨j₀, hj₀_le, hterm⟩
  rcases hterm with hzero | ⟨hβ, hγ⟩
  · -- Case 1: non-thermal
    left
    classical
    let ex : ∃ j : ℕ, kiRenorm^[j] (kiInit v) = (0, 0) := ⟨j₀, hzero⟩
    let j : ℕ := Nat.find ex
    have hj_zero : kiRenorm^[j] (kiInit v) = (0, 0) := Nat.find_spec ex
    have hj_le : j ≤ C * (Nat.log 2 len + 1) := le_trans (Nat.find_min' ex hzero) hj₀_le
    have hj_min : ∀ j' < j, kiRenorm^[j'] (kiInit v) ≠ (0, 0) := fun j' hj' => Nat.find_min ex hj'
    have hcomm : ∀ k₁ a₁ k₂ a₂ : ℤ,
        kiShiftsCommute v ((2 ^ j : ℤ) * k₁) ((2 ^ j : ℤ) * a₁)
                          ((2 ^ j : ℤ) * k₂) ((2 ^ j : ℤ) * a₂) :=
      kiRenorm_zero_imp_commute v j hj_zero
    have hω := case1_nonthermal_state α hα v hv j hcomm
    refine ⟨⟨j, hj_le, hj_zero, hj_min, hcomm, hω⟩, ?_⟩
    rintro ⟨j₂, _, h2β, h2γ, _, _⟩
    exact hmutex j j₂ hj_zero h2β h2γ
  · -- Case 2: thermal
    right
    refine ⟨⟨j₀, hj₀_le, hβ, hγ,
      fun ω hinv htrans => case2_infinite_vanish α hα v j₀ hβ hγ ω hinv htrans,
      fun L _ hL_gt U hU ψ hψ => case2_ring_bound v len hlen j₀ hβ hγ L hL_gt U hU ψ hψ⟩, ?_⟩
    rintro ⟨j₁, _, h1zero, _, _, _⟩
    exact hmutex j₁ j₀ h1zero hβ hγ

end CliffordETH
