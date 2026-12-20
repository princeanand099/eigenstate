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
import CliffordETH.StabilizerDoubling.Part04

namespace CliffordETH
open scoped Matrix ComplexOrder

/-! ## 6. Main Theorem (`thm:main_nogo`) -/

/-- **Main Theorem 1 (`thm:main_nogo`) — Universal failure of unique ergodicity and strong ETH.** -/
theorem main_nogo_proved
    (d m ℓ e e' : ℕ)
    (hd : 1 ≤ d)
    (hm : 1 ≤ m)
    [Fact (Nat.Prime ℓ)]
    (α : CliffordCircuit ℓ d m)
    (he : polyCoordDegLE (charPencil α.M).det e)
    (he' : ∀ i j, polyCoordDegLE ((charPencil α.M).adjugate i j) e') :
    ∃ (v : PauliVec ℓ d m) (J : ℕ),
      let p : ℕ := ℓ ^ J
      v ≠ 0 ∧
      p < ℓ * (4 * e + 2 * e' + 9) ∧
      (∃ ω : WeylState ℓ d m,
        IsCircuitInvariant α ω ∧
        IsSublatticeTransInvariant p ω ∧
        (1 : ℝ) / (p : ℝ) ≤ (ω.val v).re ∧
        ∃ ω' : WeylState ℓ d m, IsCircuitInvariant α ω' ∧ ω'.val v ≠ ω.val v) ∧
      (∀ (L : Fin d → ℕ) [∀ i, NeZero (L i)],
        (∀ i, p ∣ L i) →
        2 * p ≤ L ⟨0, by omega⟩ →
        ∀ (U : TorusOp ℓ m L),
          ImplementsOnTorus α L U →
          torusWeyl ℓ m L v ≠ 1 ∧
          ∃ ψ : TorusBasis ℓ m L → ℂ,
            IsJointEigenvectorTorus p L U ψ ∧
            (1 : ℝ) / (p : ℝ) ≤ (expectVal ψ (torusWeyl ℓ m L v)).re) ∧
      (ℓ = 2 →
        ∃ u : PauliVec ℓ d m, u ≠ 0 ∧
          ∀ S : Finset ℤ,
            (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ →
              symplecticPairing
                ((symplecticPow α.M t₁).mulVec u)
                ((symplecticPow α.M t₂).mulVec u) = 1) →
            S.card ≤ p) := by
  obtain ⟨v, J, hv_ne, hbound, hsupp, hiso⟩ :=
    exists_isotropic_suborbit hd hm α he he'
  let p : ℕ := ℓ ^ J
  have hp : 0 < p := pow_pos (Fact.out : Nat.Prime ℓ).pos J
  let w : PauliVec ℓ d m := doubleOp hd p v
  have hw_ne : w ≠ 0 := by
    intro h
    exact hv_ne (doubleOp_injective hd hp (by simpa [w] using h))
  have hdisj : ∀ a : Fin d → ℤ, (∃ i, (v i).coeff a ≠ 0) →
      ∀ i : Fin m ⊕ Fin m, (shiftVec (axisVec d hd p) v i).coeff a = 0 := by
    intro a ⟨i₀, hi₀⟩ i
    simp only [shiftVec, shiftMonomial_mul_coeff]
    by_contra hne
    have ha1 := hsupp i (a - axisVec d hd p) (Finsupp.mem_support_iff.mpr hne) ⟨0, by omega⟩
    have ha2 := hsupp i₀ a (Finsupp.mem_support_iff.mpr hi₀) ⟨0, by omega⟩
    simp only [Pi.sub_apply, axisVec] at ha1
    change 0 ≤ a ⟨0, by omega⟩ - (p : ℤ) ∧ a ⟨0, by omega⟩ - (p : ℤ) < (p : ℤ) at ha1
    omega
  refine ⟨w, J, hw_ne, hbound,
    exists_invariant_state_doubled hd α v hv_ne hp hdisj hiso,
    fun L _ hdiv hL0 U hU =>
      ⟨torusWeyl_doubleOp_ne_one hd v hv_ne p hp hsupp L hdiv hL0,
       exists_joint_eigenvector_doubled hd α v p hp hsupp hiso L hdiv hL0 U hU⟩,
    fun hℓ => ⟨v, hv_ne, bounded_anticommuting_cliques hℓ α v p hp hiso⟩⟩


end CliffordETH
