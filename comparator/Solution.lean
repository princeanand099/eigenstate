import ChallengeDefs
import StrongETHCircuits
import CliffordETH

/-! # Paper I — Eigenstate Thermalization and Its Failure in Chaotic Local Quantum Circuits -/

section PaperI
open scoped BigOperators Matrix

namespace StrongETHCircuits

/-- **Main Theorem 1 (`thm:main1`) — Failure of strong ETH for controlled-`Z` circuits.** -/
theorem main_theorem_cz_failure :
    -- (1a) General uniform CZ circuit
    (∀ (V : Matrix (Fin 2) (Fin 2) ℂ), V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      ∃ (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (c : ℝ),
        O.IsHermitian ∧ O.trace = 0 ∧ OpNormLe O 2 ∧ 0 < c ∧
        ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
          ∃ φ : Config L → ℂ,
            isJointEigenvec (circuitUV L V) (shiftOp L) φ ∧
            c ≤ ‖expectVal φ (embedTwoSite L O ⟨0, by omega⟩ ⟨1, by omega⟩)‖) ∧
    -- (1b) Self-dual kicked Ising specialization
    (∀ (h : ℝ) (L : ℕ), (hL : 4 ≤ L) → Even L →
      (∃ φ : Config L → ℂ,
        isJointEigenvec (circuitUh L h) (shiftOp L) φ ∧
        (1 / 2 : ℝ) * |Real.cos (2 * h)| ≤
          ‖expectVal φ (embedTwoSite L (twoSiteKron pauliX pauliX) ⟨0, by omega⟩ ⟨1, by omega⟩)‖) ∧
      (∃ φ : Config L → ℂ,
        isJointEigenvec (circuitUh L h) (shiftOp L) φ ∧
        (1 / 4 : ℝ) * |Real.sin (2 * h)| ≤
          ‖expectVal φ (embedTwoSite L (twoSiteKron pauliX pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩)‖)) ∧
    -- (2) Involution factorization and 2^{L/2} degeneracy
    (∀ (V : Matrix (Fin 2) (Fin 2) ℂ), V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
        (∃ A B : QubitOp L,
          A * A = 1 ∧ B * B = 1 ∧
          A * shiftOp L = shiftOp L * A ∧
          B * shiftOp L = shiftOp L * B ∧
          circuitUV L V = (V.det ^ (L / 2)) • (A * B)) ∧
        2 ^ (L / 2) ≤
          Polynomial.rootMultiplicity (V.det ^ (L / 2)) (circuitUV L V).charpoly +
          Polynomial.rootMultiplicity (-(V.det ^ (L / 2))) (circuitUV L V).charpoly) ∧
    -- (3) Absence of local conservation laws on the J = π/4 plane
    (∀ (b h : ℝ),
      Real.cos (2 * b) * Real.sin (2 * b) * Real.sin (2 * h) ≠ 0 →
      ∀ (W : ℕ) (q : LocalOpInf) (lam : ℂ),
        q 0 = 0 →
        (∀ p ∈ q.support, pauliRange p ≤ W) →
        ((∃ p : PauliStringInf, transInvCoeff q p ≠ 0) →
          ¬ ∀ p : PauliStringInf,
            transInvCoeff (heisenbergUbhInf b h q) p = lam * transInvCoeff q p) ∧
        (∀ (L : ℕ), 2 * W + 3 ≤ L →
          transInvRingOp L q ≠ 0 →
          (circuitUbh L b h)ᴴ * transInvRingOp L q * circuitUbh L b h ≠
            lam • transInvRingOp L q)) :=
  ⟨DimerScars.main1_part1a_cz,
   DimerScars.main1_part1b_sdki,
   InvolutionIndex.main1_part2_involution_index_corrected,
   NoLocalCons.main1_part3_no_local_conservation⟩

/-- **Main Theorem 2 (`thm:main2`) — Lifting degeneracy and a strict counterexample.** -/
theorem main_theorem_degeneracy_lifted :
    -- (1) Perturbation-selected eigenbases
    (∀ (b h : ℝ),
      |b| < Real.pi / 4 →
      4 * T_param b > (beta_h b h) ^ 2 →
      Real.cos h ≠ 0 →
      ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
      ∀ (φ : ℝ → Fin (2 ^ L) → Config L → ℂ) (lam : ℝ → Fin (2 ^ L) → ℂ) (ε : ℝ),
        0 < ε →
        (∀ i, AnalyticAt ℝ (fun δ => φ δ i) 0) →
        (∀ i, AnalyticAt ℝ (fun δ => lam δ i) 0) →
        (∀ δ, |δ| < ε → isOrthonormalBasis (φ δ)) →
        (∀ δ, |δ| < ε → ∀ i,
          (circuitUbhDelta L b h δ).mulVec (φ δ i) = lam δ i • φ δ i) →
        (∀ δ, |δ| < ε → ∀ i, ∃ ν : ℂ, (shiftOp L).mulVec (φ δ i) = ν • φ δ i) →
        ∃ i : Fin (2 ^ L),
          isJointEigenvec (circuitUbh L b h) (shiftOp L) (φ 0 i) ∧
          (expectVal (φ 0 i) (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re ≤
            -(4 * T_param b - (beta_h b h) ^ 2) / (1 + T_param b) ^ 2) ∧
    -- (2) Certified simple-eigenvalue strict counterexample
    (∀ (b h : ℝ),
      Real.tan b = 3 / 5 →
      Real.tan h = 3 / 4 →
      ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
        let U := circuitU2 L b h (1 / 3) * circuitU1 L b h (1 / 3)
        let ψ := scarStateEven L b h
        U * (shiftOp L * shiftOp L) = (shiftOp L * shiftOp L) * U ∧
        ∃ lam : ℂ,
          Polynomial.rootMultiplicity lam U.charpoly = 1 ∧
          isNormalized ψ ∧
          U.mulVec ψ = lam • ψ ∧
          ‖expectVal ψ (embedOneSite L pauliZ ⟨0, by omega⟩)‖ = Real.sqrt 7 / 4 ∧
          (expectVal ψ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re = -(7 / 16 : ℝ) ∧
          (∀ e : Fin (2 ^ L) → Config L → ℂ, isEigenbasis U e →
            ∃ k : Fin (2 ^ L),
              ‖expectVal (e k) (embedOneSite L pauliZ ⟨0, by omega⟩)‖ = Real.sqrt 7 / 4 ∧
              (expectVal (e k) (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)).re = -(7 / 16 : ℝ))) :=
  main_theorem_degeneracy_lifted_proved

/-- **Main Theorem 3 (`thm:main3`) — Thermalizing observables and magnetization bounds.** -/
theorem main_theorem_sdki_thermalization :
    -- (1) Light-cone ray thermalization at every field
    (∀ (h : ℝ) (L : ℕ), (hL : 2 ≤ L) →
      ∀ φ : Config L → ℂ, isJointEigenvec (circuitUh L h) (shiftOp L) φ →
        ‖expectVal φ (embedOneSite L pauliX ⟨0, by omega⟩)‖ ≤
          (((L - 1) / 2 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ∧
        ‖expectVal φ (embedTwoSite L (twoSiteKron pauliZ pauliZ) ⟨0, by omega⟩ ⟨1, by omega⟩)‖ ≤
          (((L - 2) / 2 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ∧
        ‖expectVal φ (embedTwoSite L (twoSiteKron pauliY pauliY) ⟨0, by omega⟩ ⟨1, by omega⟩)‖ ≤
          (((L - 2) / 2 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    -- (2a) Every-eigenvector magnetization bound (no translation symmetry assumed)
    (∀ (h : ℝ) (L : ℕ), (hL : 3 ≤ L) →
      ∀ φ : Config L → ℂ, isNormalized φ → (∃ μ : ℂ, (circuitUh L h).mulVec φ = μ • φ) →
        ‖expectVal φ (embedOneSite L pauliZ ⟨0, by omega⟩)‖ ≤
          Real.sqrt ((1 + |Real.cos (2 * h)|) / (3 + |Real.cos (2 * h)|)) ∧
        Real.sqrt ((1 + |Real.cos (2 * h)|) / (3 + |Real.cos (2 * h)|)) ≤ 1 / Real.sqrt 2) ∧
    -- (2b) Rank-one invariant-state bound with equality at h ∈ πℤ
    (∀ (h : ℝ) (ω : InfChainState), isTauShiftInvariant h ω →
      ‖ω.toFun pauliZ0‖ ≤ lambdaBound h ∧ lambdaBound h ≤ 1 / 2) ∧
    (∀ k : ℤ, ∃ ω : InfChainState,
      isTauShiftInvariant ((k : ℝ) * Real.pi) ω ∧ ‖ω.toFun pauliZ0‖ = 1 / 2) ∧
    -- (3a) Universal 1/√2 gap at h = π/4
    (∀ (ω : InfChainState), isTauShiftInvariant (Real.pi / 4) ω →
      ∀ p : PauliStringInf, p ≠ 0 →
        ‖ω.toFun (Finsupp.single p 1)‖ ≤ 1 / Real.sqrt 2) ∧
    -- (3b) Hölder continuity near h = π/4
    (∀ (h : ℝ) (ω : InfChainState), isTau2Shift2Invariant h ω →
      ‖ω.toFun pauliX0‖ ≤ 2 * (distToClifford h) ^ ((1 : ℝ) / 5) ∧
      ‖ω.toFun pauliZ0‖ ≤ (3 / 2 : ℝ) * (distToClifford h) ^ ((1 : ℝ) / 9) ∧
      ‖ω.toFun pauliY0‖ ≤ (3 / 2 : ℝ) * (distToClifford h) ^ ((1 : ℝ) / 9)) :=
  ⟨thm_rays_finite,
   thm_everyeig,
   thm_rank1_bound,
   thm_rank1_equality,
   thm_gap_pi_4,
   thm_holder_bounds⟩

end StrongETHCircuits
end PaperI

/-! # Paper II — Translation-Invariant Clifford Circuits: Failure of Unique Ergodicity and Classification of Thermalizing Observables -/

section PaperII
namespace CliffordETH

section
attribute [-instance] ZMod.instField

/-- **Main Theorem 1 (`thm:main_nogo`) — Universal failure of unique ergodicity and strong ETH.** -/
theorem main_nogo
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
      -- (1) Invariant state with Re ω(P) ≥ 1/p and failure of unique ergodicity
      (∃ ω : WeylState ℓ d m,
        IsCircuitInvariant α ω ∧
        IsSublatticeTransInvariant p ω ∧
        (1 : ℝ) / (p : ℝ) ≤ (ω.val v).re ∧
        ∃ ω' : WeylState ℓ d m, IsCircuitInvariant α ω' ∧ ω'.val v ≠ ω.val v) ∧
      -- (2) Non-thermal joint eigenvector on every p-divisible torus with L₁ ≥ 2p
      (∀ (L : Fin d → ℕ) [∀ i, NeZero (L i)],
        (∀ i, p ∣ L i) →
        2 * p ≤ L ⟨0, by omega⟩ →
        ∀ (U : TorusOp ℓ m L),
          ImplementsOnTorus α L U →
          torusWeyl ℓ m L v ≠ 1 ∧
          ∃ ψ : TorusBasis ℓ m L → ℂ,
            IsJointEigenvectorTorus p L U ψ ∧
            (1 : ℝ) / (p : ℝ) ≤ (expectVal ψ (torusWeyl ℓ m L v)).re) ∧
      -- (3) For qubits (ℓ = 2), bounded anticommuting cliques for some local Pauli string
      (ℓ = 2 →
        ∃ u : PauliVec ℓ d m, u ≠ 0 ∧
          ∀ S : Finset ℤ,
            (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ →
              symplecticPairing
                ((symplecticPow α.M t₁).mulVec u)
                ((symplecticPow α.M t₂).mulVec u) = 1) →
            S.card ≤ p) :=
  main_nogo_proved d m ℓ e e' hd hm α he he'

end

/-- **Main Theorem 2 (`thm:main_classif`) — Complete classification for the Clifford kicked Ising chain.** -/
theorem main_classif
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
        (case1 ∧ ¬case2) ∨ (case2 ∧ ¬case1) :=
  main_classif_proved α hα

end CliffordETH
end PaperII
