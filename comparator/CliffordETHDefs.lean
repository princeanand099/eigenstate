import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.SymplecticGroup

namespace CliffordETH

open scoped Matrix

/-! ## 1. Laurent Polynomials and Symplectic Geometry over `ℤ^d` -/

/-- Multivariate Laurent polynomial ring `𝔽_ℓ[y₁^{±1}, …, y_d^{±1}]`. -/
abbrev LaurentPoly (ℓ d : ℕ) := AddMonoidAlgebra (ZMod ℓ) (Fin d → ℤ)

/-- Univariate Laurent polynomial ring `𝔽₂[y^{±1}]`. -/
abbrev Laurent1 := AddMonoidAlgebra (ZMod 2) ℤ

/-- Negation additive monoid homomorphism on `Fin d → ℤ`. -/
def negVecAddHom (d : ℕ) : (Fin d → ℤ) →+ (Fin d → ℤ) where
  toFun := fun a => -a
  map_zero' := neg_zero
  map_add' := fun a b => neg_add a b

/-- Negation additive monoid homomorphism on `ℤ`. -/
def negIntAddHom : ℤ →+ ℤ where
  toFun := fun a => -a
  map_zero' := neg_zero
  map_add' := fun a b => neg_add a b

/-- Antipode involution `f(y₁, …, y_d) ↦ f(y₁⁻¹, …, y_d⁻¹)` on `LaurentPoly ℓ d`. -/
noncomputable def antipode {ℓ d : ℕ} : LaurentPoly ℓ d →+* LaurentPoly ℓ d :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod ℓ) (negVecAddHom d)

/-- Antipode involution `f(y) ↦ f(y⁻¹)` on `Laurent1`. -/
noncomputable def antipode1 : Laurent1 →+* Laurent1 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) negIntAddHom

/-- Shift monomial `y^a` in `LaurentPoly ℓ d`. -/
noncomputable def shiftMonomial {ℓ d : ℕ} (a : Fin d → ℤ) : LaurentPoly ℓ d :=
  AddMonoidAlgebra.single a 1

/-- Phase-space vector over `LaurentPoly ℓ d` for `m` qudits per unit cell. -/
abbrev PauliVec (ℓ d m : ℕ) := Fin m ⊕ Fin m → LaurentPoly ℓ d

/-- Spatial translation of a phase-space vector by `a ∈ ℤ^d`. -/
noncomputable def shiftVec {ℓ d m : ℕ} (a : Fin d → ℤ) (v : PauliVec ℓ d m) : PauliVec ℓ d m :=
  fun i => shiftMonomial a * v i

/-- Conjugate transpose with respect to the antipode involution: `(M†)_{ij}(y) = M_{ji}(y⁻¹)`. -/
noncomputable def adjointMat {ℓ d m : ℕ}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d) :=
  (M.map antipode).transpose

/-- `†`-symplectic condition `M† J M = J` for translation-invariant Clifford QCAs. -/
def IsSymplecticLaurent {ℓ d m : ℕ}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) : Prop :=
  adjointMat M * Matrix.J (Fin m) (LaurentPoly ℓ d) * M = Matrix.J (Fin m) (LaurentPoly ℓ d)

/-- Explicit inverse `M⁻¹ = -J M† J` of a `†`-symplectic matrix. -/
noncomputable def symplecticInv {ℓ d m : ℕ}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d) :=
  (-Matrix.J (Fin m) (LaurentPoly ℓ d)) * adjointMat M * Matrix.J (Fin m) (LaurentPoly ℓ d)

/-- Integer power `M^t` (`t ∈ ℤ`) using the explicit symplectic inverse for negative `t`. -/
noncomputable def symplecticPow {ℓ d m : ℕ}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) :
    ℤ → Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)
  | Int.ofNat n => M ^ n
  | Int.negSucc n => (symplecticInv M) ^ (n + 1)

/-- `𝔽_ℓ`-valued symplectic pairing `ω(u, w) = [y⁰](ūᵀ J w)`. -/
noncomputable def symplecticPairing {ℓ d m : ℕ} (u w : PauliVec ℓ d m) : ZMod ℓ :=
  (∑ i : Fin m ⊕ Fin m, ∑ j : Fin m ⊕ Fin m,
    antipode (u i) * Matrix.J (Fin m) (LaurentPoly ℓ d) i j * w j).coeff 0

/-- Coordinate Laurent degree bound: every exponent in `f` satisfies `|a_i| ≤ e`. -/
def coordDegLE {ℓ d : ℕ} (f : LaurentPoly ℓ d) (e : ℕ) : Prop :=
  ∀ a ∈ f.coeff.support, ∀ i : Fin d, (a i).natAbs ≤ e

/-- Coordinate Laurent degree bound for all `s`-coefficients of `P ∈ R_d[s]`. -/
def polyCoordDegLE {ℓ d : ℕ} (P : Polynomial (LaurentPoly ℓ d)) (e : ℕ) : Prop :=
  ∀ k : ℕ, coordDegLE (P.coeff k) e

/-- Characteristic pencil `I - sM` over `R_d[s]`. -/
noncomputable def charPencil {ℓ d m : ℕ}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (Polynomial (LaurentPoly ℓ d)) :=
  1 - (Polynomial.X : Polynomial (LaurentPoly ℓ d)) • M.map Polynomial.C

/-! ## 2. Concrete Weyl / Pauli Operators and Cocycles -/

/-- Primitive `ℓ`-th root of unity `ω_ℓ = exp(2πi / ℓ)`. -/
noncomputable def omega (ℓ : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ))

/-- Single-qudit Weyl matrix `W(x, z) ∈ M_ℓ(ℂ)`:
- for `ℓ = 2`: `i^{xz} X^x Z^z` (Hermitian Pauli operators `I, X, Y, Z`);
- for odd `ℓ`: `ω_ℓ^{2⁻¹ xz} X^x Z^z` with `2⁻¹ = (ℓ + 1) / 2 mod ℓ`. -/
noncomputable def singleQuditWeyl (ℓ : ℕ) (x z : ZMod ℓ) : Matrix (ZMod ℓ) (ZMod ℓ) ℂ :=
  fun j k =>
    if j = k + x then
      if ℓ = 2 then
        Complex.I ^ (x.val * z.val) * (-1 : ℂ) ^ (z.val * k.val)
      else
        omega ℓ ^ (((2 : ZMod ℓ)⁻¹ * x * z + z * k).val)
    else 0

/-- Single-qudit Weyl multiplication cocycle `θ_ℓ` satisfying
`W(x₁, z₁) W(x₂, z₂) = θ_ℓ(x₁, z₁, x₂, z₂) W(x₁ + x₂, z₁ + z₂)`. -/
noncomputable def singleWeylCocycle (ℓ : ℕ) (x1 z1 x2 z2 : ZMod ℓ) : ℂ :=
  if ℓ = 2 then
    Complex.I ^ (x1.val * z1.val + x2.val * z2.val) *
    (-1 : ℂ) ^ (z1.val * x2.val) *
    (-Complex.I) ^ ((x1 + x2).val * (z1 + z2).val)
  else
    omega ℓ ^ (((2 : ZMod ℓ)⁻¹ * (z1 * x2 - x1 * z2)).val)

/-- Finite spatial support of a pair of phase-space vectors in `ℤ^d`. -/
noncomputable def pairSupport {ℓ d m : ℕ} (u w : PauliVec ℓ d m) : Finset (Fin d → ℤ) :=
  Finset.univ.biUnion fun i => (u i).coeff.support ∪ (w i).coeff.support

/-- Multi-qudit Weyl cocycle `θ(u, w)` on the infinite lattice `ℤ^d`. -/
noncomputable def weylCocycle {ℓ d m : ℕ} (u w : PauliVec ℓ d m) : ℂ :=
  ∏ a ∈ pairSupport u w,
    ∏ q : Fin m,
      singleWeylCocycle ℓ
        ((u (Sum.inl q)).coeff a) ((u (Sum.inr q)).coeff a)
        ((w (Sum.inl q)).coeff a) ((w (Sum.inr q)).coeff a)

/-! ## 3. Translation-Invariant Clifford Circuits and Infinite-Lattice States -/

/-- A translation-invariant Clifford circuit on `ℤ^d` with `m` qudits of dimension `ℓ` per cell,
acting by `α(W(v)) = phase(v) · W(M v)`. -/
structure CliffordCircuit (ℓ d m : ℕ) where
  M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)
  symplectic : IsSymplecticLaurent M
  phase : PauliVec ℓ d m → ℂ
  phase_zero : phase 0 = 1
  phase_shift : ∀ (a : Fin d → ℤ) (v : PauliVec ℓ d m), phase (shiftVec a v) = phase v
  phase_unit : ∀ v : PauliVec ℓ d m, ‖phase v‖ = 1
  phase_star : ∀ v : PauliVec ℓ d m, phase (-v) = starRingEnd ℂ (phase v)
  phase_hom : ∀ u w : PauliVec ℓ d m,
    phase u * phase w * weylCocycle (M.mulVec u) (M.mulVec w) =
    weylCocycle u w * phase (u + w)
  phase_order : ∀ v : PauliVec ℓ d m, phase v ^ ℓ = 1

/-- A state on the quasi-local Weyl algebra of `ℤ^d`, represented concretely by its
expectation values `val(v) = ω(W(v))` on the Weyl basis. -/
structure WeylState (ℓ d m : ℕ) where
  val : PauliVec ℓ d m → ℂ
  val_zero : val 0 = 1
  pos : ∀ (s : Finset (PauliVec ℓ d m)) (c : PauliVec ℓ d m → ℂ),
    let q := ∑ u ∈ s, ∑ w ∈ s,
      starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * val (w - u)
    q.im = 0 ∧ 0 ≤ q.re

/-- `ω` is invariant under the Clifford circuit `α`: `ω(α(W(u))) = ω(W(u))`. -/
def IsCircuitInvariant {ℓ d m : ℕ} (α : CliffordCircuit ℓ d m) (ω : WeylState ℓ d m) : Prop :=
  ∀ u : PauliVec ℓ d m, α.phase u * ω.val (α.M.mulVec u) = ω.val u

/-- `ω` is invariant under translations by `pℤ^d`. -/
def IsSublatticeTransInvariant {ℓ d m : ℕ} (p : ℕ) (ω : WeylState ℓ d m) : Prop :=
  ∀ (a : Fin d → ℤ) (u : PauliVec ℓ d m),
    ω.val (shiftVec (fun i => (p : ℤ) * a i) u) = ω.val u

/-! ## 4. Finite Tori `∏_{i=1}^d ℤ/L_i` and Joint Eigenvectors -/

/-- Sites on the finite torus `∏_{i=1}^d ℤ/L_i`. -/
abbrev TorusSite {d : ℕ} (L : Fin d → ℕ) := (i : Fin d) → ZMod (L i)

/-- Computational basis of the Hilbert space on the torus `∏_i ℤ/L_i` with `m` qudits per site. -/
abbrev TorusBasis (ℓ : ℕ) {d : ℕ} (m : ℕ) (L : Fin d → ℕ) :=
  TorusSite L × Fin m → ZMod ℓ

/-- Operator algebra on the finite torus Hilbert space. -/
abbrev TorusOp (ℓ : ℕ) {d : ℕ} (m : ℕ) (L : Fin d → ℕ) :=
  Matrix (TorusBasis ℓ m L) (TorusBasis ℓ m L) ℂ

/-- Fold a Laurent polynomial coefficient modulo `L_i` in each coordinate onto the torus. -/
noncomputable def foldCoord {ℓ d : ℕ} (L : Fin d → ℕ) (f : LaurentPoly ℓ d) (s : TorusSite L) :
    ZMod ℓ :=
  ∑ a ∈ f.coeff.support,
    if (∀ i : Fin d, (a i : ZMod (L i)) = s i) then f.coeff a else 0

/-- Concrete Weyl operator `W_L(v)` on the finite torus `∏_i ℤ/L_i`. -/
noncomputable def torusWeyl (ℓ : ℕ) {d : ℕ} (m : ℕ) (L : Fin d → ℕ)
    [∀ i, NeZero (L i)] [NeZero ℓ] (v : PauliVec ℓ d m) : TorusOp ℓ m L :=
  fun b' b =>
    ∏ s : TorusSite L, ∏ q : Fin m,
      singleQuditWeyl ℓ
        (foldCoord L (v (Sum.inl q)) s)
        (foldCoord L (v (Sum.inr q)) s)
        (b' (s, q)) (b (s, q))

/-- Lattice translation operator `T_a` on the finite torus Hilbert space. -/
noncomputable def torusShift (ℓ : ℕ) {d : ℕ} (m : ℕ) (L : Fin d → ℕ) (a : Fin d → ℤ) : TorusOp ℓ m L :=
  fun b' b =>
    letI := Classical.dec (∀ s q, b' (s, q) = b (fun i => s i - (a i : ZMod (L i)), q))
    if (∀ s q, b' (s, q) = b (fun i => s i - (a i : ZMod (L i)), q)) then 1 else 0

/-- A unitary matrix `U` implements `α` on the torus `∏_i ℤ/L_i` if `U† W_L(v) U = φ(v) W_L(Mv)`. -/
def ImplementsOnTorus {ℓ d m : ℕ} (α : CliffordCircuit ℓ d m) (L : Fin d → ℕ)
    [∀ i, NeZero (L i)] [NeZero ℓ] (U : TorusOp ℓ m L) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
  ∀ v : PauliVec ℓ d m,
    Uᴴ * torusWeyl ℓ m L v * U = α.phase v • torusWeyl ℓ m L (α.M.mulVec v)

/-- Quantum expectation value `⟨ψ | O | ψ⟩`. -/
def expectVal {α : Type*} [Fintype α] (ψ : α → ℂ) (O : Matrix α α ℂ) : ℂ :=
  ∑ b, ∑ b', starRingEnd ℂ (ψ b) * O b b' * ψ b'

/-- Unit-norm joint eigenvector of `U` and all translations by `p` along every coordinate axis. -/
def IsJointEigenvectorTorus {ℓ d m : ℕ} (p : ℕ) (L : Fin d → ℕ)
    [∀ i, NeZero (L i)] [NeZero ℓ] (U : TorusOp ℓ m L) (ψ : TorusBasis ℓ m L → ℂ) : Prop :=
  (∑ b, ‖ψ b‖ ^ 2 = 1) ∧
  (∃ lam : ℂ, U.mulVec ψ = lam • ψ) ∧
  (∀ i : Fin d, ∃ mu : ℂ,
    (torusShift ℓ m L (fun j => if j = i then (p : ℤ) else 0)).mulVec ψ = mu • ψ)

/-! ## 5. Self-Dual Clifford Kicked Ising Chain (Theorem 1.2) -/

/-- The generator `y` in `𝔽₂[y^{±1}]`. -/
noncomputable def yVar : Laurent1 := AddMonoidAlgebra.single 1 1

/-- The generator `y⁻¹` in `𝔽₂[y^{±1}]`. -/
noncomputable def yInv : Laurent1 := AddMonoidAlgebra.single (-1) 1

/-- Trace polynomial `t = y⁻¹ + 1 + y` of the self-dual Clifford kicked Ising chain. -/
noncomputable def kiTrace : Laurent1 := yInv + 1 + yVar

/-- Symplectic matrix `M = [[1, 1], [t, t + 1]]` of the Clifford kicked Ising chain. -/
noncomputable def kiMatrix : Matrix (Fin 2) (Fin 2) Laurent1 :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => kiTrace
    | 1, 1 => kiTrace + 1

/-- Integer power `kiMatrix^k` for `k ∈ ℤ` (`M⁻¹ = [[t+1, 1], [t, 1]]` over `𝔽₂`). -/
noncomputable def kiMatrixPow : ℤ → Matrix (Fin 2) (Fin 2) Laurent1
  | Int.ofNat n => kiMatrix ^ n
  | Int.negSucc n =>
    (Matrix.of fun i j =>
      match i, j with
      | 0, 0 => kiTrace + 1
      | 0, 1 => 1
      | 1, 0 => kiTrace
      | 1, 1 => 1) ^ (n + 1)

/-- Convert a 1D vector `(v_x, v_z)` to `PauliVec 2 1 1`. -/
noncomputable def vec1ToPauli (v : Fin 2 → Laurent1) : PauliVec 2 1 1
  | Sum.inl 0 => AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) (v 0)
  | Sum.inr 0 => AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) (v 1)

/-- Symplectic pairing on `Laurent1` vectors: `Λ(u, w) = u_x(y⁻¹) w_z(y) + u_z(y⁻¹) w_x(y)`. -/
noncomputable def kiLambda (u w : Fin 2 → Laurent1) : Laurent1 :=
  antipode1 (u 0) * w 1 + antipode1 (u 1) * w 0

/-- Even part operator `F_ev(Y) = ∑_b ([y^{2b}] F) Y^b` on `𝔽₂[y^{±1}]`. -/
noncomputable def evenPart (f : Laurent1) : Laurent1 :=
  AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset
      ((f.coeff.support.filter fun n : ℤ => 2 ∣ n).image (· / 2))
      (fun b => f.coeff (2 * b))
      (by
        intro b hb
        refine Finset.mem_image.mpr ⟨2 * b, ?_, by omega⟩
        exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hb, dvd_mul_right 2 b⟩)

/-- Renormalization map `R(γ, β) := ((tγ + β)_ev, β_ev)`. -/
noncomputable def kiRenorm (p : Laurent1 × Laurent1) : Laurent1 × Laurent1 :=
  (evenPart (kiTrace * p.1 + p.2), evenPart p.2)

/-- Initial pair `(γ, β) := (Λ(v, Mv), Λ(v, v))` associated to a Pauli string vector `v`. -/
noncomputable def kiInit (v : Fin 2 → Laurent1) : Laurent1 × Laurent1 :=
  (kiLambda v (kiMatrix.mulVec v), kiLambda v v)

/-- The three thermal base polynomials `{1, y⁻¹ + y, y⁻¹ + 1 + y}`. -/
def isThermalBase (γ : Laurent1) : Prop :=
  γ = 1 ∨ γ = yInv + yVar ∨ γ = yInv + 1 + yVar

/-- Spatial support of a 1D Pauli string vector `v = (v_x, v_z)`. -/
noncomputable def kiSupport (v : Fin 2 → Laurent1) : Finset ℤ :=
  (v 0).coeff.support ∪ (v 1).coeff.support

/-- A Pauli string vector `v` has length `len` if `len ≥ 1` and its support fits in `len` consecutive sites. -/
def HasLength (v : Fin 2 → Laurent1) (len : ℕ) : Prop :=
  1 ≤ len ∧ ∃ s : ℤ, ∀ a ∈ kiSupport v, s ≤ a ∧ a < s + (len : ℤ)

/-- Commutation of two space-time shifts `O_{(k₁,a₁)}` and `O_{(k₂,a₂)}` of `P_v`. -/
def kiShiftsCommute (v : Fin 2 → Laurent1) (k1 a1 k2 a2 : ℤ) : Prop :=
  (kiLambda
    (fun i => AddMonoidAlgebra.single a1 1 * (kiMatrixPow k1).mulVec v i)
    (fun i => AddMonoidAlgebra.single a2 1 * (kiMatrixPow k2).mulVec v i)).coeff 0 = 0

/-- Single-qubit Pauli string `W_L(v)` on the ring `ℤ/L`. -/
noncomputable def kiRingWeyl (L : ℕ) [NeZero L] (v : Fin 2 → Laurent1) :
    TorusOp 2 1 (fun _ : Fin 1 => L) :=
  torusWeyl 2 1 (fun _ : Fin 1 => L) (vec1ToPauli v)

/-- Single-qubit Pauli `X_j`, `Z_j`, `Y_j` on the ring `ℤ/L`. -/
noncomputable def kiRingX (L : ℕ) [NeZero L] (j : ℤ) : TorusOp 2 1 (fun _ : Fin 1 => L) :=
  kiRingWeyl L (fun i => match i with | 0 => AddMonoidAlgebra.single j 1 | 1 => 0)

noncomputable def kiRingZ (L : ℕ) [NeZero L] (j : ℤ) : TorusOp 2 1 (fun _ : Fin 1 => L) :=
  kiRingWeyl L (fun i => match i with | 0 => 0 | 1 => AddMonoidAlgebra.single j 1)

noncomputable def kiRingY (L : ℕ) [NeZero L] (j : ℤ) : TorusOp 2 1 (fun _ : Fin 1 => L) :=
  kiRingWeyl L (fun _ => AddMonoidAlgebra.single j 1)

/-- A unitary `U` on the ring `ℤ/L` implements the self-dual Clifford kicked Ising automorphism. -/
def ImplementsKickedIsingOnRing (L : ℕ) [NeZero L] (U : TorusOp 2 1 (fun _ : Fin 1 => L)) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
  (∀ j : ℤ, Uᴴ * kiRingX L j * U = kiRingZ L (j - 1) * kiRingY L j * kiRingZ L (j + 1)) ∧
  (∀ j : ℤ, Uᴴ * kiRingZ L j * U = -(kiRingZ L (j - 1) * kiRingX L j * kiRingZ L (j + 1)))

/-- A `CliffordCircuit 2 1 1` is the kicked Ising chain if its matrix is `kiMatrix` and
its single-site action is `τ(X_0) = +Z_{-1} Y_0 Z_1`, `τ(Z_0) = -Z_{-1} X_0 Z_1`. -/
def IsKickedIsingCircuit (α : CliffordCircuit 2 1 1) : Prop :=
  (∀ i j : Fin 1 ⊕ Fin 1,
    α.M i j =
      match i, j with
      | Sum.inl 0, Sum.inl 0 => AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) 1
      | Sum.inl 0, Sum.inr 0 => AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) 1
      | Sum.inr 0, Sum.inl 0 => AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) kiTrace
      | Sum.inr 0, Sum.inr 0 => AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) (kiTrace + 1)) ∧
  α.phase (vec1ToPauli (fun i => match i with | 0 => 1 | 1 => 0)) = 1 ∧
  α.phase (vec1ToPauli (fun i => match i with | 0 => 0 | 1 => 1)) = -1

end CliffordETH
