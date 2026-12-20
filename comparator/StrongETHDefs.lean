import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Data.Finsupp.Basic

open scoped BigOperators Matrix ComplexConjugate

namespace StrongETHCircuits

/-! ## 1. Single-Qubit Pauli Matrices and Finite-Ring Hilbert Space -/

def pauliI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliI
  | 1 => pauliX
  | 2 => pauliY
  | 3 => pauliZ

def zSign (a : Fin 2) : ℝ := if a = 0 then 1 else -1

/-- Computational-basis configurations on a ring of `L` qubits. -/
abbrev Config (L : ℕ) := Fin L → Fin 2

/-- Linear operators on the `L`-qubit Hilbert space `Config L → ℂ`. -/
abbrev QubitOp (L : ℕ) := Matrix (Config L) (Config L) ℂ

/-- Next site on a ring of length `L`. -/
def nextSite (L : ℕ) (j : Fin L) : Fin L :=
  ⟨(j.val + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0)⟩

/-- Euclidean inner product on `Config L → ℂ` (conjugate-linear in the first slot). -/
def innerProd {L : ℕ} (ψ φ : Config L → ℂ) : ℂ :=
  ∑ s : Config L, conj (ψ s) * φ s

noncomputable def vecNormSq {L : ℕ} (φ : Config L → ℂ) : ℝ :=
  ∑ s : Config L, ‖φ s‖ ^ 2

def isNormalized {L : ℕ} (φ : Config L → ℂ) : Prop :=
  vecNormSq φ = 1

/-- Expectation value `⟨φ | O | φ⟩`. -/
def expectVal {L : ℕ} (φ : Config L → ℂ) (O : QubitOp L) : ℂ :=
  innerProd φ (O.mulVec φ)

/-- Single-qubit expectation value `⟨w | A | w⟩`. -/
def expectVal1 (w : Fin 2 → ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ a : Fin 2, conj (w a) * (A.mulVec w a)

/-- Spectral `L²` operator-norm bound `‖A‖_op ≤ C`. -/
def OpNormLe {α : Type*} [Fintype α] (A : Matrix α α ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ψ : α → ℂ, ∑ s, ‖A.mulVec ψ s‖ ^ 2 ≤ C ^ 2 * ∑ s, ‖ψ s‖ ^ 2

/-- Orthonormal basis of `Config L → ℂ`. -/
def isOrthonormalBasis {L : ℕ} (b : Fin (2 ^ L) → Config L → ℂ) : Prop :=
  ∀ i j : Fin (2 ^ L), innerProd (b i) (b j) = if i = j then 1 else 0

/-- Eigenbasis of a matrix `U` on `L` qubits. -/
def isEigenbasis {L : ℕ} (U : QubitOp L) (b : Fin (2 ^ L) → Config L → ℂ) : Prop :=
  isOrthonormalBasis b ∧ ∀ i : Fin (2 ^ L), ∃ μ : ℂ, U.mulVec (b i) = μ • b i

/-- Normalized joint eigenvector of `U` and `S`. -/
def isJointEigenvec {L : ℕ} (U S : QubitOp L) (φ : Config L → ℂ) : Prop :=
  isNormalized φ ∧
  (∃ μ : ℂ, U.mulVec φ = μ • φ) ∧
  (∃ ν : ℂ, S.mulVec φ = ν • φ)

/-- One-site translation operator `S` on the ring `ℤ/L`. -/
def shiftOp (L : ℕ) : QubitOp L :=
  fun s t => if ∀ j : Fin L, t j = s (nextSite L j) then 1 else 0

/-- Tensor power `V^{⊗ L}`. -/
def tensorPow (L : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) : QubitOp L :=
  fun s t => ∏ j : Fin L, V (s j) (t j)

/-- Site-dependent product of single-qubit gates. -/
def siteLayer (L : ℕ) (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ) : QubitOp L :=
  fun s t => ∏ j : Fin L, f j (s j) (t j)

/-- Embed a single-site operator `A` at site `j`. -/
def embedOneSite (L : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin L) : QubitOp L :=
  fun s t => if ∀ k : Fin L, k ≠ j → s k = t k then A (s j) (t j) else 0

/-- Embed a two-site operator `A` on ordered sites `(j, k)`. -/
def embedTwoSite (L : ℕ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (j k : Fin L) : QubitOp L :=
  fun s t =>
    if ∀ m : Fin L, m ≠ j → m ≠ k → s m = t m then A (s j, s k) (t j, t k) else 0

/-- Kronecker product of two `2 × 2` matrices as a two-site matrix. -/
def twoSiteKron (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-! ## 2. Concrete Quantum Circuits -/

/-- Layer of controlled-`Z` gates `∏_{j ∈ ℤ/L} CZ_{j, j+1}`. -/
def czLayer (L : ℕ) : QubitOp L :=
  fun s t =>
    if s = t then
      ∏ j : Fin L, (if s j = 1 ∧ s (nextSite L j) = 1 then (-1 : ℂ) else 1)
    else 0

/-- Uniform controlled-`Z` circuit `U_V := V^{⊗ L} ∏_j CZ_{j, j+1}`. -/
def circuitUV (L : ℕ) (V : Matrix (Fin 2) (Fin 2) ℂ) : QubitOp L :=
  tensorPow L V * czLayer L

/-- Single-qubit `X`-rotation `k_b := e^{-i b X}`. -/
noncomputable def kickGate (b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos b : ℂ) • pauliI - (Complex.I * Real.sin b) • pauliX

/-- Single-qubit `Z`-rotation `F_h := e^{-i h Z}`. -/
noncomputable def fieldGate (h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos h : ℂ) • pauliI - (Complex.I * Real.sin h) • pauliZ

/-- Full Ising layer `D := ∏_{j ∈ ℤ/L} e^{-i (π/4) Z_j Z_{j+1}}`. -/
noncomputable def isingDLayer (L : ℕ) : QubitOp L :=
  fun s t =>
    if s = t then
      ∏ j : Fin L, Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j))))
    else 0

/-- Even-bond Ising half-layer `D_e`. -/
noncomputable def isingDEvenLayer (L : ℕ) : QubitOp L :=
  fun s t =>
    if s = t then
      ∏ j : Fin L,
        if j.val % 2 = 0 then
          Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j))))
        else 1
    else 0

/-- Odd-bond Ising half-layer `D_o`. -/
noncomputable def isingDOddLayer (L : ℕ) : QubitOp L :=
  fun s t =>
    if s = t then
      ∏ j : Fin L,
        if j.val % 2 = 1 then
          Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j))))
        else 1
    else 0

/-- Two-parameter `J = π/4` kicked Ising circuit `U_{b, h}`. -/
noncomputable def circuitUbh (L : ℕ) (b h : ℝ) : QubitOp L :=
  tensorPow L (kickGate b) * isingDLayer L * tensorPow L (fieldGate h)

/-- Self-dual kicked Ising circuit `U_h := U_{π/4, h}`. -/
noncomputable def circuitUh (L : ℕ) (h : ℝ) : QubitOp L :=
  circuitUbh L (Real.pi / 4) h

/-- Diagonal perturbation `e^{-i δ ∑_j Z_j Z_{j+1}}`. -/
noncomputable def diagZZExp (L : ℕ) (δ : ℝ) : QubitOp L :=
  fun s t =>
    if s = t then
      Complex.exp (-Complex.I * δ * ∑ j : Fin L, (zSign (s j) * zSign (s (nextSite L j)) : ℂ))
    else 0

/-- Perturbed circuit `U_δ := U_{b, h} e^{-i δ ∑_j Z_j Z_{j+1}}`. -/
noncomputable def circuitUbhDelta (L : ℕ) (b h δ : ℝ) : QubitOp L :=
  circuitUbh L b h * diagZZExp L δ

/-! ## 3. Parameters and Two-Step Circuit `U_2 U_1` (Section `sec:strict`) -/

noncomputable def T_param (b : ℝ) : ℝ :=
  Real.tan (Real.pi / 4 - b)

noncomputable def beta_h (b h : ℝ) : ℝ :=
  Real.tan h * (1 - T_param b)

/-- Möbius action of `F = e^{-i h Z}` on projective ratios in the `X`-basis `{|+⟩, |-⟩}`. -/
noncomputable def mobius (h : ℝ) (r : ℂ) : ℂ :=
  (r * Real.cos h - Complex.I * Real.sin h) / (Real.cos h - Complex.I * r * Real.sin h)

/-- Root `x` of `x^2 - i β_h x - T = 0` in the region `4T > β_h^2`. -/
noncomputable def dimerRatioX (b h : ℝ) : ℂ :=
  ((Real.sqrt (4 * T_param b - (beta_h b h) ^ 2) : ℂ) + Complex.I * (beta_h b h : ℂ)) / 2

noncomputable def dimerRatioY (b h : ℝ) : ℂ :=
  -(T_param b : ℂ) / dimerRatioX b h

/-- Normalized single-qubit state `(r|+⟩ + |-⟩) / √(1 + |r|²)`. -/
noncomputable def qubitFromRatio (r : ℂ) : Fin 2 → ℂ :=
  ((1 / Real.sqrt (2 * (1 + ‖r‖ ^ 2)) : ℝ) : ℂ) • ![r + 1, r - 1]

/-- Bloch vector `(⟨X⟩, ⟨Y⟩, ⟨Z⟩)` of a single-qubit state. -/
noncomputable def blochVec (w : Fin 2 → ℂ) : ℝ × ℝ × ℝ :=
  ((expectVal1 w pauliX).re, (expectVal1 w pauliY).re, (expectVal1 w pauliZ).re)

/-- Single-qubit rotation `R_φ(n) := e^{-i φ n · σ}`. -/
noncomputable def rotGate (φ : ℝ) (n : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos φ : ℂ) • pauliI -
    (Complex.I * Real.sin φ) •
      ((n.1 : ℂ) • pauliX + (n.2.1 : ℂ) • pauliY + (n.2.2 : ℂ) • pauliZ)

noncomputable def rotLayer1 (L : ℕ) (b h φ : ℝ) : QubitOp L :=
  let u := qubitFromRatio (dimerRatioX b h)
  let v := qubitFromRatio (dimerRatioY b h)
  let nEven := blochVec ((fieldGate h).mulVec u)
  let nOdd  := blochVec ((fieldGate h).mulVec v)
  siteLayer L fun j => if j.val % 2 = 0 then rotGate φ nEven else rotGate φ nOdd

noncomputable def rotLayer2 (L : ℕ) (b h φ : ℝ) : QubitOp L :=
  let a := qubitFromRatio (-mobius h (dimerRatioX b h))
  let c := qubitFromRatio (-mobius h (dimerRatioY b h))
  let nEven := blochVec ((fieldGate h).mulVec c)
  let nOdd  := blochVec ((fieldGate h).mulVec a)
  siteLayer L fun j => if j.val % 2 = 0 then rotGate φ nEven else rotGate φ nOdd

noncomputable def circuitU1 (L : ℕ) (b h φ : ℝ) : QubitOp L :=
  tensorPow L (kickGate b) * isingDOddLayer L * rotLayer1 L b h φ *
    isingDEvenLayer L * tensorPow L (fieldGate h)

noncomputable def circuitU2 (L : ℕ) (b h φ : ℝ) : QubitOp L :=
  tensorPow L (kickGate b) * isingDEvenLayer L * rotLayer2 L b h φ *
    isingDOddLayer L * tensorPow L (fieldGate h)

noncomputable def dimerVec (u v : Fin 2 → ℂ) (a b : Fin 2) : ℂ :=
  Complex.exp (Complex.I * (Real.pi / 4) * (zSign a * zSign b)) * u a * v b

noncomputable def dimerEvenState (L : ℕ) (u v : Fin 2 → ℂ) : Config L → ℂ :=
  fun s =>
    ∏ m : Fin (L / 2),
      if h : 2 * m.val + 1 < L then
        dimerVec u v (s ⟨2 * m.val, by omega⟩) (s ⟨2 * m.val + 1, h⟩)
      else 1

noncomputable def scarStateEven (L : ℕ) (b h : ℝ) : Config L → ℂ :=
  dimerEvenState L (qubitFromRatio (dimerRatioX b h)) (qubitFromRatio (dimerRatioY b h))

/-! ## 4. Infinite-Chain Pauli `*-`Algebra, States, and Heisenberg Automorphism -/

/-- Finitely supported Pauli string on `ℤ`: `0 = I, 1 = X, 2 = Y, 3 = Z`. -/
abbrev PauliStringInf := ℤ →₀ Fin 4

/-- Finite complex linear combinations of Pauli strings on `ℤ`. -/
abbrev LocalOpInf := PauliStringInf →₀ ℂ

noncomputable def pauliSite (j : ℤ) (a : Fin 4) : PauliStringInf :=
  if a = 0 then 0 else Finsupp.single j a

noncomputable def pauliX0 : LocalOpInf := Finsupp.single (pauliSite 0 1) 1
noncomputable def pauliY0 : LocalOpInf := Finsupp.single (pauliSite 0 2) 1
noncomputable def pauliZ0 : LocalOpInf := Finsupp.single (pauliSite 0 3) 1

/-- Range (length of minimal containing interval) of a Pauli string. -/
noncomputable def pauliRange (p : PauliStringInf) : ℕ :=
  if h : p.support.Nonempty then
    (p.support.max' h - p.support.min' h + 1).toNat
  else 0

def pauliMulIdx : Fin 4 → Fin 4 → Fin 4
  | 0, b => b
  | a, 0 => a
  | 1, 1 => 0 | 2, 2 => 0 | 3, 3 => 0
  | 1, 2 => 3 | 2, 1 => 3
  | 2, 3 => 1 | 3, 2 => 1
  | 3, 1 => 2 | 1, 3 => 2
  | _, _ => 0

def pauliMulPhase : Fin 4 → Fin 4 → ℂ
  | 1, 2 => Complex.I  | 2, 1 => -Complex.I
  | 2, 3 => Complex.I  | 3, 2 => -Complex.I
  | 3, 1 => Complex.I  | 1, 3 => -Complex.I
  | _, _ => 1

noncomputable def pauliStringMul (p q : PauliStringInf) : ℂ × PauliStringInf :=
  let sites := p.support ∪ q.support
  let phase := ∏ j ∈ sites, pauliMulPhase (p j) (q j)
  let prod := sites.sum fun j => pauliSite j (pauliMulIdx (p j) (q j))
  (phase, prod)

noncomputable def localMul (A B : LocalOpInf) : LocalOpInf :=
  A.sum fun p ca =>
    B.sum fun q cb =>
      let (ph, r) := pauliStringMul p q
      Finsupp.single r (ca * cb * ph)

noncomputable def localStar (A : LocalOpInf) : LocalOpInf :=
  A.sum fun p c => Finsupp.single p (conj c)

noncomputable def shiftPauli (k : ℤ) (p : PauliStringInf) : PauliStringInf :=
  p.mapDomain (· + k)

noncomputable def shiftInf (A : LocalOpInf) : LocalOpInf :=
  A.sum fun p c => Finsupp.single (shiftPauli 1 p) c

/-- Coefficient of Pauli string `p` in the formal translation-invariant sum `∑_j S^j(q)`. -/
noncomputable def transInvCoeff (q : LocalOpInf) (p : PauliStringInf) : ℂ :=
  q.sum fun r c =>
    letI := Classical.dec (∃ k : ℤ, shiftPauli k r = p)
    if ∃ k : ℤ, shiftPauli k r = p then c else 0

noncomputable def conjKbSite (b : ℝ) (j : ℤ) : Fin 4 → LocalOpInf
  | 0 => Finsupp.single 0 1
  | 1 => Finsupp.single (pauliSite j 1) 1
  | 2 => Finsupp.single (pauliSite j 2) (Real.cos (2 * b) : ℂ) +
         Finsupp.single (pauliSite j 3) (-Real.sin (2 * b) : ℂ)
  | 3 => Finsupp.single (pauliSite j 2) (Real.sin (2 * b) : ℂ) +
         Finsupp.single (pauliSite j 3) (Real.cos (2 * b) : ℂ)

noncomputable def conjFhSite (h : ℝ) (j : ℤ) : Fin 4 → LocalOpInf
  | 0 => Finsupp.single 0 1
  | 1 => Finsupp.single (pauliSite j 1) (Real.cos (2 * h) : ℂ) +
         Finsupp.single (pauliSite j 2) (-Real.sin (2 * h) : ℂ)
  | 2 => Finsupp.single (pauliSite j 1) (Real.sin (2 * h) : ℂ) +
         Finsupp.single (pauliSite j 2) (Real.cos (2 * h) : ℂ)
  | 3 => Finsupp.single (pauliSite j 3) 1

def isInPlane (a : Fin 4) : Bool := a == 1 || a == 2

noncomputable def applySiteChannel (f : ℤ → Fin 4 → LocalOpInf) (p : PauliStringInf) :
    LocalOpInf :=
  (p.support.sort (· ≤ ·)).foldl (fun acc j => localMul acc (f j (p j))) (Finsupp.single 0 1)

noncomputable def conjDPauli (p : PauliStringInf) : LocalOpInf :=
  let bonds := p.support ∪ p.support.image (· - 1)
  let (ph, out) :=
    (bonds.sort (· ≤ ·)).foldl
      (fun (acc : ℂ × PauliStringInf) j =>
        if isInPlane (p j) != isInPlane (p (j + 1)) then
          let (p1, q1) := pauliStringMul acc.2 (pauliSite j 3)
          let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
          (acc.1 * Complex.I * p1 * p2, q2)
        else acc)
      (1, p)
  Finsupp.single out ph

noncomputable def heisenbergUbhInf (b h : ℝ) (A : LocalOpInf) : LocalOpInf :=
  let A1 := A.sum fun p c => c • applySiteChannel (conjKbSite b) p
  let A2 := A1.sum fun p c => c • conjDPauli p
  A2.sum fun p c => c • applySiteChannel (conjFhSite h) p

noncomputable def tauUhInf (h : ℝ) (A : LocalOpInf) : LocalOpInf :=
  heisenbergUbhInf (Real.pi / 4) h A

noncomputable def embedPauliRing (L : ℕ) (p : PauliStringInf) : QubitOp L :=
  (p.support.sort (· ≤ ·)).foldl
    (fun acc j =>
      if h : 0 < L then
        acc * embedOneSite L (pauliMat (p j)) ⟨(j.emod (L : ℤ)).toNat, by
          have h1 : 0 ≤ j.emod (L : ℤ) := Int.emod_nonneg j (by omega)
          have h2 : j.emod (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos j (by omega)
          omega⟩
      else acc)
    1

noncomputable def embedLocalRing (L : ℕ) (q : LocalOpInf) : QubitOp L :=
  q.sum fun p c => c • embedPauliRing L p

noncomputable def transInvRingOp (L : ℕ) (q : LocalOpInf) : QubitOp L :=
  ∑ j : Fin L, (shiftOp L) ^ j.val * embedLocalRing L q * ((shiftOp L) ^ j.val)ᴴ

structure InfChainState where
  toFun : LocalOpInf →ₗ[ℂ] ℂ
  map_one : toFun (Finsupp.single 0 1) = 1
  pos : ∀ A : LocalOpInf,
    0 ≤ (toFun (localMul (localStar A) A)).re ∧
    (toFun (localMul (localStar A) A)).im = 0

def isTauShiftInvariant (h : ℝ) (ω : InfChainState) : Prop :=
  (∀ A : LocalOpInf, ω.toFun (tauUhInf h A) = ω.toFun A) ∧
  (∀ A : LocalOpInf, ω.toFun (shiftInf A) = ω.toFun A)

def isTau2Shift2Invariant (h : ℝ) (ω : InfChainState) : Prop :=
  (∀ A : LocalOpInf, ω.toFun (tauUhInf h (tauUhInf h A)) = ω.toFun A) ∧
  (∀ A : LocalOpInf, ω.toFun (shiftInf (shiftInf A)) = ω.toFun A)

noncomputable def distToClifford (h : ℝ) : ℝ :=
  sInf { d : ℝ | ∃ k : ℤ, d = |h - (Real.pi / 4 + (k : ℝ) * (Real.pi / 2))| }

noncomputable def lambdaBound (h : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt ((1 + |Real.sin h|) / (1 + 3 * |Real.sin h|))

end StrongETHCircuits
