import ChallengeDefs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.RingTheory.PowerSeries.Basic

namespace CliffordETH
open scoped Matrix

/-! ## 1. Basic Antipode, Adjoint, and Symplectic Lemmas -/

section Symplectic

variable {ℓ d m : ℕ}

@[simp]
lemma antipode_single (a : Fin d → ℤ) (c : ZMod ℓ) :
    antipode (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (-a) c := by
  simp [antipode, negVecAddHom]

lemma antipode_apply_coeff (f : LaurentPoly ℓ d) (a : Fin d → ℤ) :
    (antipode f).coeff a = f.coeff (-a) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add]
    change (antipode x).coeff a + (antipode y).coeff a = x.coeff (-a) + y.coeff (-a)
    rw [hx, hy]
  | single x c =>
    rw [antipode_single]
    change Finsupp.single (-x) c a = Finsupp.single x c (-a)
    simp only [Finsupp.single_apply]
    by_cases h : x = -a
    · subst h; simp
    · have h' : -x ≠ a := fun heq => h (by simpa using congr_arg Neg.neg heq)
      simp [h, h']

@[simp]
lemma antipode_shiftMonomial (a : Fin d → ℤ) :
    antipode (shiftMonomial (ℓ := ℓ) a) = shiftMonomial (-a) := by
  simp [shiftMonomial]

@[simp]
lemma antipode_antipode (f : LaurentPoly ℓ d) : antipode (antipode f) = f := by
  ext a
  simp [antipode_apply_coeff]

lemma shiftMonomial_mul (a b : Fin d → ℤ) :
    shiftMonomial (ℓ := ℓ) a * shiftMonomial b = shiftMonomial (a + b) := by
  simp [shiftMonomial, AddMonoidAlgebra.single_mul_single]

@[simp]
lemma shiftMonomial_zero :
    shiftMonomial (ℓ := ℓ) (0 : Fin d → ℤ) = 1 := by
  simp [shiftMonomial, AddMonoidAlgebra.one_def]

lemma shiftMonomial_pow (a : Fin d → ℤ) (n : ℕ) :
    (shiftMonomial (ℓ := ℓ) a) ^ n = shiftMonomial (n • a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, shiftMonomial_mul, succ_nsmul]

lemma mul_shiftMonomial_coeff (f : LaurentPoly ℓ d) (a b : Fin d → ℤ) :
    (f * shiftMonomial a).coeff b = f.coeff (b - a) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [add_mul]
    change (x * shiftMonomial a).coeff b + (y * shiftMonomial a).coeff b =
      x.coeff (b - a) + y.coeff (b - a)
    rw [hx, hy]
  | single x c =>
    have : AddMonoidAlgebra.single x c * shiftMonomial a = AddMonoidAlgebra.single (x + a) c := by
      simp [shiftMonomial, AddMonoidAlgebra.single_mul_single]
    rw [this]
    change Finsupp.single (x + a) c b = Finsupp.single x c (b - a)
    simp only [Finsupp.single_apply]
    by_cases h : x = b - a
    · subst h; simp
    · have h' : x + a ≠ b := fun heq => h (eq_sub_of_add_eq heq)
      simp [h, h']

lemma shiftMonomial_mul_coeff (a b : Fin d → ℤ) (f : LaurentPoly ℓ d) :
    (shiftMonomial a * f).coeff b = f.coeff (b - a) := by
  rw [mul_comm, mul_shiftMonomial_coeff]

@[simp]
lemma adjointMat_mul
    (A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) :
    adjointMat (A * B) = adjointMat B * adjointMat A := by
  ext i j
  simp [adjointMat, Matrix.mul_apply, mul_comm]

@[simp]
lemma adjointMat_adjointMat
    (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) :
    adjointMat (adjointMat A) = A := by
  ext i j
  simp [adjointMat]

@[simp]
lemma adjointMat_one :
    adjointMat (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) = 1 := by
  funext i j
  by_cases h : i = j
  · subst h; simp [adjointMat]
  · change antipode ((1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) j i) =
      (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) i j
    rw [Matrix.one_apply_ne (Ne.symm h), Matrix.one_apply_ne h, map_zero]

@[simp]
lemma adjointMat_neg
    (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) :
    adjointMat (-A) = -adjointMat A := by
  ext i j
  simp [adjointMat]

lemma J_map_antipode :
    (Matrix.J (Fin m) (LaurentPoly ℓ d)).map antipode = Matrix.J (Fin m) (LaurentPoly ℓ d) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [Matrix.J, Matrix.fromBlocks]
    | inr j =>
      by_cases h : i = j
      · subst h; simp [Matrix.J, Matrix.fromBlocks]
      · simp [Matrix.J, Matrix.fromBlocks, h]
  | inr i =>
    cases j with
    | inl j =>
      by_cases h : i = j
      · subst h; simp [Matrix.J, Matrix.fromBlocks]
      · simp [Matrix.J, Matrix.fromBlocks, h]
    | inr j => simp [Matrix.J, Matrix.fromBlocks]

@[simp]
lemma adjointMat_J :
    adjointMat (Matrix.J (Fin m) (LaurentPoly ℓ d)) = -Matrix.J (Fin m) (LaurentPoly ℓ d) := by
  rw [adjointMat, J_map_antipode, Matrix.J_transpose]

lemma neg_J_mul_J :
    (-Matrix.J (Fin m) (LaurentPoly ℓ d)) * Matrix.J (Fin m) (LaurentPoly ℓ d) = 1 := by
  simp [Matrix.J_squared]

lemma J_mul_neg_J :
    Matrix.J (Fin m) (LaurentPoly ℓ d) * (-Matrix.J (Fin m) (LaurentPoly ℓ d)) = 1 := by
  simp [Matrix.J_squared]

/-- Explicit left inverse of a `†`-symplectic Laurent matrix. -/
lemma symplecticInv_mul
    {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)}
    (hM : IsSymplecticLaurent M) :
    symplecticInv M * M = 1 := by
  unfold symplecticInv IsSymplecticLaurent at *
  calc
    (-Matrix.J (Fin m) (LaurentPoly ℓ d)) * adjointMat M * Matrix.J (Fin m) (LaurentPoly ℓ d) * M
      = (-Matrix.J (Fin m) (LaurentPoly ℓ d)) *
          (adjointMat M * Matrix.J (Fin m) (LaurentPoly ℓ d) * M) := by simp [Matrix.mul_assoc]
    _ = (-Matrix.J (Fin m) (LaurentPoly ℓ d)) * Matrix.J (Fin m) (LaurentPoly ℓ d) := by rw [hM]
    _ = 1 := neg_J_mul_J

/-- Explicit right inverse of a `†`-symplectic Laurent matrix. -/
lemma mul_symplecticInv
    {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)}
    (hM : IsSymplecticLaurent M) :
    M * symplecticInv M = 1 :=
  mul_eq_one_comm.mp (symplecticInv_mul hM)

lemma isSymplecticLaurent_one :
    IsSymplecticLaurent (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) := by
  simp [IsSymplecticLaurent]

lemma isSymplecticLaurent_mul
    {A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)}
    (hA : IsSymplecticLaurent A) (hB : IsSymplecticLaurent B) :
    IsSymplecticLaurent (A * B) := by
  unfold IsSymplecticLaurent at *
  rw [adjointMat_mul]
  calc
    adjointMat B * adjointMat A * Matrix.J (Fin m) (LaurentPoly ℓ d) * (A * B)
      = adjointMat B * (adjointMat A * Matrix.J (Fin m) (LaurentPoly ℓ d) * A) * B := by
        simp [Matrix.mul_assoc]
    _ = adjointMat B * Matrix.J (Fin m) (LaurentPoly ℓ d) * B := by rw [hA]
    _ = Matrix.J (Fin m) (LaurentPoly ℓ d) := hB

lemma isSymplecticLaurent_symplecticInv
    {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)}
    (hM : IsSymplecticLaurent M) :
    IsSymplecticLaurent (symplecticInv M) := by
  unfold IsSymplecticLaurent
  have h1 : adjointMat (symplecticInv M) * Matrix.J (Fin m) (LaurentPoly ℓ d) * symplecticInv M * M =
      Matrix.J (Fin m) (LaurentPoly ℓ d) * M := by
    rw [Matrix.mul_assoc, symplecticInv_mul hM, Matrix.mul_one]
    calc
      adjointMat (symplecticInv M) * Matrix.J (Fin m) (LaurentPoly ℓ d)
        = (-Matrix.J (Fin m) (LaurentPoly ℓ d)) * M * Matrix.J (Fin m) (LaurentPoly ℓ d) *
            Matrix.J (Fin m) (LaurentPoly ℓ d) := by
          simp [symplecticInv, Matrix.mul_assoc]
      _ = (-Matrix.J (Fin m) (LaurentPoly ℓ d)) * M *
            (Matrix.J (Fin m) (LaurentPoly ℓ d) * Matrix.J (Fin m) (LaurentPoly ℓ d)) := by
          simp [Matrix.mul_assoc]
      _ = Matrix.J (Fin m) (LaurentPoly ℓ d) * M := by
          rw [Matrix.J_squared]
          simp
  calc
    adjointMat (symplecticInv M) * Matrix.J (Fin m) (LaurentPoly ℓ d) * symplecticInv M
      = adjointMat (symplecticInv M) * Matrix.J (Fin m) (LaurentPoly ℓ d) * symplecticInv M *
          (M * symplecticInv M) := by rw [mul_symplecticInv hM, Matrix.mul_one]
    _ = (adjointMat (symplecticInv M) * Matrix.J (Fin m) (LaurentPoly ℓ d) * symplecticInv M * M) *
          symplecticInv M := by simp [Matrix.mul_assoc]
    _ = (Matrix.J (Fin m) (LaurentPoly ℓ d) * M) * symplecticInv M := by rw [h1]
    _ = Matrix.J (Fin m) (LaurentPoly ℓ d) * (M * symplecticInv M) := by simp [Matrix.mul_assoc]
    _ = Matrix.J (Fin m) (LaurentPoly ℓ d) := by rw [mul_symplecticInv hM, Matrix.mul_one]

lemma isSymplecticLaurent_pow
    {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)}
    (hM : IsSymplecticLaurent M) :
    ∀ n : ℕ, IsSymplecticLaurent (M ^ n)
  | 0 => isSymplecticLaurent_one
  | n + 1 => by
    rw [pow_succ]
    exact isSymplecticLaurent_mul (isSymplecticLaurent_pow hM n) hM

lemma isSymplecticLaurent_symplecticPow
    {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)}
    (hM : IsSymplecticLaurent M) :
    ∀ t : ℤ, IsSymplecticLaurent (symplecticPow M t)
  | Int.ofNat n => isSymplecticLaurent_pow hM n
  | Int.negSucc n => isSymplecticLaurent_pow (isSymplecticLaurent_symplecticInv hM) (n + 1)

lemma symplecticPow_zero
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) :
    symplecticPow M 0 = 1 := rfl

lemma symplecticPow_natCast
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) (n : ℕ) :
    symplecticPow M (n : ℤ) = M ^ n := rfl

lemma symplecticPow_neg_natCast
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) (n : ℕ) :
    symplecticPow M (-(n : ℤ)) = (symplecticInv M) ^ n := by
  cases n with
  | zero => simp [symplecticPow]
  | succ n => rfl

lemma symplecticPow_add
    {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)}
    (hM : IsSymplecticLaurent M) (a b : ℤ) :
    symplecticPow M (a + b) = symplecticPow M a * symplecticPow M b := by
  let u : (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d))ˣ :=
    ⟨M, symplecticInv M, mul_symplecticInv hM, symplecticInv_mul hM⟩
  have hpow : ∀ t : ℤ, symplecticPow M t = (u ^ t).val := by
    intro t
    cases t with
    | ofNat n =>
      change M ^ n = (u ^ (n : ℤ)).val
      simp [u]
    | negSucc n =>
      change (symplecticInv M) ^ (n + 1) = (u ^ Int.negSucc n).val
      rw [zpow_negSucc]
      simp [u]
  rw [hpow (a + b), hpow a, hpow b, zpow_add, Units.val_mul]

/-- The Laurent-valued symplectic sesquilinear form `ūᵀ J w`. -/
noncomputable def sympForm (u w : PauliVec ℓ d m) : LaurentPoly ℓ d :=
  ∑ i : Fin m ⊕ Fin m, ∑ j : Fin m ⊕ Fin m,
    antipode (u i) * Matrix.J (Fin m) (LaurentPoly ℓ d) i j * w j

lemma symplecticPairing_eq_coeff_zero (u w : PauliVec ℓ d m) :
    symplecticPairing u w = (sympForm u w).coeff 0 := rfl

lemma sympForm_mulVec
    {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)}
    (hM : IsSymplecticLaurent M) (u w : PauliVec ℓ d m) :
    sympForm (M.mulVec u) (M.mulVec w) = sympForm u w := by
  have hlhs : sympForm (M.mulVec u) (M.mulVec w) =
      ∑ a, ∑ b, antipode (u a) * (adjointMat M * Matrix.J (Fin m) (LaurentPoly ℓ d) * M) a b * w b := by
    calc
      sympForm (M.mulVec u) (M.mulVec w)
        = ∑ i, ∑ j, ∑ a, ∑ b,
            antipode (u a) * (antipode (M i a) * Matrix.J (Fin m) (LaurentPoly ℓ d) i j * M j b) * w b := by
          simp only [sympForm, Matrix.mulVec, dotProduct, map_sum, map_mul]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          ring
      _ = ∑ a, ∑ b, ∑ j, ∑ i,
            antipode (u a) * (antipode (M i a) * Matrix.J (Fin m) (LaurentPoly ℓ d) i j * M j b) * w b := by
          trans ∑ i, ∑ a, ∑ j, ∑ b,
            antipode (u a) * (antipode (M i a) * Matrix.J (Fin m) (LaurentPoly ℓ d) i j * M j b) * w b
          · apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
          trans ∑ a, ∑ i, ∑ j, ∑ b,
            antipode (u a) * (antipode (M i a) * Matrix.J (Fin m) (LaurentPoly ℓ d) i j * M j b) * w b
          · exact Finset.sum_comm
          apply Finset.sum_congr rfl; intro a _
          trans ∑ i, ∑ b, ∑ j,
            antipode (u a) * (antipode (M i a) * Matrix.J (Fin m) (LaurentPoly ℓ d) i j * M j b) * w b
          · apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
          trans ∑ b, ∑ i, ∑ j,
            antipode (u a) * (antipode (M i a) * Matrix.J (Fin m) (LaurentPoly ℓ d) i j * M j b) * w b
          · exact Finset.sum_comm
          apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm
      _ = ∑ a, ∑ b, antipode (u a) * (adjointMat M * Matrix.J (Fin m) (LaurentPoly ℓ d) * M) a b * w b := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          simp only [adjointMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
            Finset.sum_mul, Finset.mul_sum]
  rw [hlhs, hM]
  rfl

/-- Symplectic invariance of the `𝔽_ℓ`-valued pairing `ω`. -/
lemma symplecticPairing_mulVec
    {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)}
    (hM : IsSymplecticLaurent M) (u w : PauliVec ℓ d m) :
    symplecticPairing (M.mulVec u) (M.mulVec w) = symplecticPairing u w := by
  simp [symplecticPairing_eq_coeff_zero, sympForm_mulVec hM]

lemma sympForm_shiftVec_left (a : Fin d → ℤ) (u w : PauliVec ℓ d m) :
    sympForm (shiftVec a u) w = shiftMonomial (-a) * sympForm u w := by
  simp only [sympForm, shiftVec, map_mul, antipode_shiftMonomial, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma sympForm_shiftVec_right (a : Fin d → ℤ) (u w : PauliVec ℓ d m) :
    sympForm u (shiftVec a w) = shiftMonomial a * sympForm u w := by
  simp only [sympForm, shiftVec, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma symplecticPairing_shiftVec_left (a : Fin d → ℤ) (u w : PauliVec ℓ d m) :
    symplecticPairing (shiftVec a u) w = (sympForm u w).coeff a := by
  rw [symplecticPairing_eq_coeff_zero, sympForm_shiftVec_left, shiftMonomial_mul_coeff]
  simp

/-- Translation invariance of the `𝔽_ℓ`-valued symplectic pairing `ω`. -/
lemma symplecticPairing_shiftVec (a : Fin d → ℤ) (u w : PauliVec ℓ d m) :
    symplecticPairing (shiftVec a u) (shiftVec a w) = symplecticPairing u w := by
  simp only [symplecticPairing_eq_coeff_zero, sympForm_shiftVec_left, sympForm_shiftVec_right]
  rw [← mul_assoc, shiftMonomial_mul, add_neg_cancel, shiftMonomial_zero, one_mul]

lemma shiftVec_mulVec (a : Fin d → ℤ)
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) (v : PauliVec ℓ d m) :
    M.mulVec (shiftVec a v) = shiftVec a (M.mulVec v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, shiftVec, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma shiftVec_shiftVec (a b : Fin d → ℤ) (v : PauliVec ℓ d m) :
    shiftVec a (shiftVec b v) = shiftVec (a + b) v := by
  funext i
  simp only [shiftVec, ← mul_assoc, shiftMonomial_mul]

@[simp]
lemma shiftVec_zero (v : PauliVec ℓ d m) : shiftVec 0 v = v := by
  funext i
  simp [shiftVec]

lemma antipode_sympForm (u w : PauliVec ℓ d m) :
    antipode (sympForm u w) = -sympForm w u := by
  simp only [sympForm, map_sum, map_mul, antipode_antipode, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have hJ : antipode (Matrix.J (Fin m) (LaurentPoly ℓ d) j i) =
      -Matrix.J (Fin m) (LaurentPoly ℓ d) i j := by
    have hmap := congr_fun (congr_fun (J_map_antipode (ℓ := ℓ) (d := d) (m := m)) j) i
    have htr := congr_fun (congr_fun (Matrix.J_transpose (Fin m) (LaurentPoly ℓ d)) i) j
    rw [Matrix.map_apply] at hmap
    rw [Matrix.transpose_apply] at htr
    rw [hmap, htr]
    simp
  rw [hJ]
  ring

/-- Antisymmetry of the `𝔽_ℓ`-valued symplectic pairing `ω`. -/
lemma symplecticPairing_antisymm (u w : PauliVec ℓ d m) :
    symplecticPairing u w = -symplecticPairing w u := by
  rw [symplecticPairing_eq_coeff_zero, symplecticPairing_eq_coeff_zero]
  have h := congr_arg (fun f : LaurentPoly ℓ d => f.coeff 0) (antipode_sympForm u w)
  rw [antipode_apply_coeff, neg_zero] at h
  simpa using h

end Symplectic

/-! ## 2. Multivariate Cartier Operator and Lemma 3.1 (`cartier_criterion`) -/

section Cartier

variable {ℓ d m : ℕ}

/-- Spatial Cartier operator `Λ_y^J`: keeps exponents in `(pℤ)^d` and divides them by `p`. -/
noncomputable def cartierCoeff (p : ℕ) (f : LaurentPoly ℓ d) : LaurentPoly ℓ d :=
  if hp : p = 0 then 0
  else
    AddMonoidAlgebra.ofCoeff <|
      Finsupp.onFinset
        ((f.coeff.support.filter fun a : Fin d → ℤ => ∀ r : Fin d, (p : ℤ) ∣ a r).image
          (fun a r => a r / (p : ℤ)))
        (fun b => f.coeff (fun r => (p : ℤ) * b r))
        (by
          intro b hb
          refine Finset.mem_image.mpr ⟨fun r => (p : ℤ) * b r, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hb, fun r => dvd_mul_right _ _⟩
          · ext r
            exact Int.mul_ediv_cancel_left (b r) (Int.natCast_ne_zero.mpr hp))

lemma cartierCoeff_apply (p : ℕ) (hp : p ≠ 0) (f : LaurentPoly ℓ d) (b : Fin d → ℤ) :
    (cartierCoeff p f).coeff b = f.coeff (fun r => (p : ℤ) * b r) := by
  simp [cartierCoeff, hp]

lemma cartierCoeff_zero (p : ℕ) : cartierCoeff (ℓ := ℓ) (d := d) p 0 = 0 := by
  by_cases hp : p = 0
  · simp [cartierCoeff, hp]
  · ext b; simp [cartierCoeff_apply p hp]

lemma cartierCoeff_add (p : ℕ) (f g : LaurentPoly ℓ d) :
    cartierCoeff p (f + g) = cartierCoeff p f + cartierCoeff p g := by
  by_cases hp : p = 0
  · simp [cartierCoeff, hp]
  · ext b; simp [cartierCoeff_apply p hp]

lemma cartierCoeff_sum {ι : Type*} (p : ℕ) (s : Finset ι) (f : ι → LaurentPoly ℓ d) :
    cartierCoeff p (∑ i ∈ s, f i) = ∑ i ∈ s, cartierCoeff p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cartierCoeff_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, cartierCoeff_add, ih]

lemma cartierCoeff_smul (p : ℕ) (c : ZMod ℓ) (f : LaurentPoly ℓ d) :
    cartierCoeff p (c • f) = c • cartierCoeff p f := by
  by_cases hp : p = 0
  · simp [cartierCoeff, hp]
  · ext b; simp [cartierCoeff_apply p hp]

lemma cartierCoeff_mul_shiftMonomial (p : ℕ) (hp : p ≠ 0) (f : LaurentPoly ℓ d) (c : Fin d → ℤ) :
    cartierCoeff p (f * shiftMonomial (fun r => (p : ℤ) * c r)) =
      cartierCoeff p f * shiftMonomial c := by
  ext b
  rw [cartierCoeff_apply p hp, mul_shiftMonomial_coeff, mul_shiftMonomial_coeff,
    cartierCoeff_apply p hp]
  congr 1
  ext r
  simp [mul_sub]

/-- Multivariate Cartier operator `Λ^J` on `Polynomial (LaurentPoly ℓ d)` for `p = ℓ^J`. -/
noncomputable def cartierOp (J : ℕ) (Q : Polynomial (LaurentPoly ℓ d)) :
    Polynomial (LaurentPoly ℓ d) :=
  ∑ k ∈ Q.support.image (· / (ℓ ^ J)),
    Polynomial.monomial k (cartierCoeff (ℓ ^ J) (Q.coeff (ℓ ^ J * k)))

lemma cartierOp_coeff [Fact (Nat.Prime ℓ)] (J : ℕ) (Q : Polynomial (LaurentPoly ℓ d)) (k : ℕ) :
    (cartierOp J Q).coeff k = cartierCoeff (ℓ ^ J) (Q.coeff (ℓ ^ J * k)) := by
  have hp : ℓ ^ J ≠ 0 := pow_ne_zero J (Fact.out : Nat.Prime ℓ).ne_zero
  simp only [cartierOp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hmem : k ∈ Q.support.image (· / (ℓ ^ J))
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro hk; exact absurd hmem hk
  · rw [Finset.sum_eq_zero]
    · have hzero : Q.coeff (ℓ ^ J * k) = 0 := by
        by_contra hne
        have hsup : ℓ ^ J * k ∈ Q.support := Polynomial.mem_support_iff.mpr hne
        apply hmem
        exact Finset.mem_image.mpr ⟨ℓ ^ J * k, hsup, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hp)⟩
      rw [hzero, cartierCoeff_zero]
    · intro b hb
      have hbk : b ≠ k := fun h => hmem (h ▸ hb)
      simp [hbk]

lemma charP_laurent [Fact (Nat.Prime ℓ)] : CharP (LaurentPoly ℓ d) ℓ :=
  charP_of_injective_ringHom
    (f := (Algebra.ofId (ZMod ℓ) (LaurentPoly ℓ d)).toRingHom)
    (fun a b h => by
      have := congr_arg (fun g : LaurentPoly ℓ d => g.coeff 0) h
      simpa [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def] using this)
    ℓ

lemma laurent_eq_sum_support (f : LaurentPoly ℓ d) :
    f = ∑ c ∈ f.coeff.support, f.coeff c • shiftMonomial c := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro b
  simp [shiftMonomial, Finsupp.single_apply]

lemma laurent_pow_char_pow [Fact (Nat.Prime ℓ)] (J : ℕ) (f : LaurentPoly ℓ d) :
    f ^ (ℓ ^ J) = ∑ c ∈ f.coeff.support, f.coeff c • shiftMonomial (fun r => ((ℓ ^ J : ℕ) : ℤ) * c r) := by
  have : CharP (LaurentPoly ℓ d) ℓ := charP_laurent
  have hf := laurent_eq_sum_support f
  conv_lhs => rw [hf]
  have hsum : (∑ c ∈ f.coeff.support, f.coeff c • shiftMonomial (ℓ := ℓ) c) ^ (ℓ ^ J) =
      ∑ c ∈ f.coeff.support, (f.coeff c • shiftMonomial (ℓ := ℓ) c) ^ (ℓ ^ J) := by
    have hmap := map_sum (iterateFrobenius (LaurentPoly ℓ d) ℓ J)
      (fun c => f.coeff c • shiftMonomial (ℓ := ℓ) c) f.coeff.support
    simpa only [iterateFrobenius_def] using hmap
  rw [hsum]
  apply Finset.sum_congr rfl
  intro c _
  have hsmul : (f.coeff c • shiftMonomial (ℓ := ℓ) c) ^ (ℓ ^ J) =
      (f.coeff c) ^ (ℓ ^ J) • (shiftMonomial (ℓ := ℓ) c) ^ (ℓ ^ J) := by
    rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def]
  rw [hsmul, ZMod.pow_card_pow, shiftMonomial_pow]
  rfl

lemma cartierCoeff_mul_pow [Fact (Nat.Prime ℓ)] (J : ℕ) (f g : LaurentPoly ℓ d) :
    cartierCoeff (ℓ ^ J) (f * g ^ (ℓ ^ J)) = cartierCoeff (ℓ ^ J) f * g := by
  have hp : ℓ ^ J ≠ 0 := pow_ne_zero J (Fact.out : Nat.Prime ℓ).ne_zero
  rw [laurent_pow_char_pow J g, Finset.mul_sum, cartierCoeff_sum]
  have hg := laurent_eq_sum_support g
  conv_rhs => rw [hg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_smul_comm, cartierCoeff_smul, cartierCoeff_mul_shiftMonomial (ℓ ^ J) hp, mul_smul_comm]

lemma poly_pow_char_pow_coeff [Fact (Nat.Prime ℓ)] (J : ℕ)
    (D : Polynomial (LaurentPoly ℓ d)) (t : ℕ) :
    (D ^ (ℓ ^ J)).coeff t =
      if ℓ ^ J ∣ t then (D.coeff (t / ℓ ^ J)) ^ (ℓ ^ J) else 0 := by
  have hp : ℓ ^ J ≠ 0 := pow_ne_zero J (Fact.out : Nat.Prime ℓ).ne_zero
  have : CharP (LaurentPoly ℓ d) ℓ := charP_laurent
  have : CharP (Polynomial (LaurentPoly ℓ d)) ℓ := Polynomial.charP
  have hD : D = ∑ r ∈ D.support, Polynomial.monomial r (D.coeff r) := D.as_sum_support
  have hsum : D ^ (ℓ ^ J) = ∑ r ∈ D.support, (Polynomial.monomial r (D.coeff r)) ^ (ℓ ^ J) := by
    conv_lhs => rw [hD]
    have hmap := map_sum (iterateFrobenius (Polynomial (LaurentPoly ℓ d)) ℓ J)
      (fun r => Polynomial.monomial r (D.coeff r)) D.support
    simpa only [iterateFrobenius_def] using hmap
  rw [hsum, Polynomial.finsetSum_coeff]
  have hterm : ∀ r, ((Polynomial.monomial r (D.coeff r)) ^ (ℓ ^ J)).coeff t =
      if ℓ ^ J * r = t then (D.coeff r) ^ (ℓ ^ J) else 0 := by
    intro r
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial, mul_comm r (ℓ ^ J)]
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hp)]
    by_cases hk : k ∈ D.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk
        have hne : ℓ ^ J * r ≠ ℓ ^ J * k := fun h => hrk (mul_left_cancel₀ hp h)
        rw [ite_eq_right hne]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · have : D.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        simp [this, zero_pow hp]
      · intro r hr
        have hrk : r ≠ k := fun h => hk (h ▸ hr)
        have hne : ℓ ^ J * r ≠ ℓ ^ J * k := fun h => hrk (mul_left_cancel₀ hp h)
        rw [ite_eq_right hne]
  · apply Finset.sum_eq_zero
    intro r _
    have : ℓ ^ J * r ≠ t := fun h => hdvd ⟨r, h.symm⟩
    rw [ite_eq_right this]

/-- Numerator `N_v(s, y) = v̄ᵀ J adj(I - sM) v ∈ R_d[s]`. -/
noncomputable def numPoly
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d))
    (v : PauliVec ℓ d m) : Polynomial (LaurentPoly ℓ d) :=
  ∑ i : Fin m ⊕ Fin m, ∑ j : Fin m ⊕ Fin m, ∑ i' : Fin m ⊕ Fin m,
    Polynomial.C (antipode (v i) * Matrix.J (Fin m) (LaurentPoly ℓ d) i i') *
      (charPencil M).adjugate i' j * Polynomial.C (v j)

/-- The polynomial `Q_v = N_v · D^{p-1}` appearing in Lemma 3.1. -/
noncomputable def qPoly
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d))
    (p : ℕ) (v : PauliVec ℓ d m) : Polynomial (LaurentPoly ℓ d) :=
  numPoly M v * (charPencil M).det ^ (p - 1)

lemma charPencil_det_coeff_zero
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) :
    (charPencil M).det.coeff 0 = 1 := by
  have h := RingHom.map_det (Polynomial.evalRingHom (0 : LaurentPoly ℓ d)) (charPencil M)
  have hmap : (Polynomial.evalRingHom (0 : LaurentPoly ℓ d)).mapMatrix (charPencil M) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [charPencil, Polynomial.evalRingHom]
    · simp [charPencil, Polynomial.evalRingHom, hij]
  rw [hmap, Matrix.det_one] at h
  change (charPencil M).det.eval 0 = 1 at h
  rwa [Polynomial.coeff_zero_eq_eval_zero]

/-- **Lemma 3.1 (`cartier_criterion`)**: if `cartierOp J (qPoly M (ℓ^J) v) = 0`, then
`ω(y^{p j} v, M^{p k} v) = 0` for all `j ∈ ℤ^d` and `k ∈ ℕ`. -/
theorem cartier_criterion [Fact (Nat.Prime ℓ)]
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d))
    (J : ℕ) (v : PauliVec ℓ d m)
    (hQ : cartierOp J (qPoly M (ℓ ^ J) v) = 0) :
    ∀ (j : Fin d → ℤ) (k : ℕ),
      symplecticPairing
        (shiftVec (fun r => ((ℓ ^ J : ℕ) : ℤ) * j r) v)
        ((M ^ (ℓ ^ J * k)).mulVec v) = 0 := by
  set p : ℕ := ℓ ^ J
  have hp : p ≠ 0 := pow_ne_zero J (Fact.out : Nat.Prime ℓ).ne_zero
  have hp_def : p = ℓ ^ J := rfl
  let R := LaurentPoly ℓ d
  let toPS : Polynomial R →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  let F_ps : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (PowerSeries R) := toPS.mapMatrix (charPencil M)
  let adj_ps : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (PowerSeries R) :=
    toPS.mapMatrix (charPencil M).adjugate
  let D_ps : PowerSeries R := toPS (charPencil M).det
  let G_ps : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (PowerSeries R) :=
    fun i j => PowerSeries.mk (fun k => (M ^ k) i j)
  have hFG : F_ps * G_ps = 1 := by
    funext i j
    apply PowerSeries.ext
    intro k
    simp only [Matrix.mul_apply, Matrix.one_apply, map_sum]
    cases k with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, G_ps, F_ps, toPS,
        RingHom.mapMatrix_apply, Matrix.map_apply, charPencil, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, map_sub, map_mul,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.constantCoeff_coe,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_X, Polynomial.eval_C,
        zero_mul, sub_zero, PowerSeries.constantCoeff_mk, pow_zero]
      by_cases h : i = j <;> simp [h]
    | succ k =>
      have hterm : ∀ r, (PowerSeries.coeff (k + 1)) (F_ps i r * G_ps r j) =
          (if i = r then (M ^ (k + 1)) r j else 0) - M i r * (M ^ k) r j := by
        intro r
        have hF : F_ps i r = (if i = r then (1 : PowerSeries R) else 0) -
            PowerSeries.X * PowerSeries.C (M i r) := by
          change toPS ((if i = r then (1 : Polynomial R) else 0) -
            Polynomial.X * Polynomial.C (M i r)) = _
          rw [map_sub, map_mul]
          congr 1
          · by_cases h : i = r <;> simp [h, toPS]
          · change toPS Polynomial.X * toPS (Polynomial.C (M i r)) = PowerSeries.X * PowerSeries.C (M i r)
            simp only [toPS, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C]
        rw [hF, sub_mul, map_sub, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
        congr 1
        · by_cases h : i = r <;> simp [h, G_ps, PowerSeries.coeff_mk]
        · simp [G_ps, PowerSeries.coeff_mk]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      change (M ^ (k + 1)) i j - (M * M ^ k) i j = (PowerSeries.coeff (k + 1)) (if i = j then 1 else 0)
      rw [← pow_succ', sub_self]
      by_cases h : i = j <;> simp [h, PowerSeries.coeff_one]
  have hadj_mul : adj_ps * F_ps = D_ps • 1 := by
    have h := congr_arg toPS.mapMatrix (Matrix.adjugate_mul (charPencil M))
    simpa [adj_ps, F_ps, D_ps, Matrix.map_mul, Matrix.smul_eq_diagonal_mul] using h
  have hadj_eq : adj_ps = D_ps • G_ps := by
    calc
      adj_ps = adj_ps * 1 := (Matrix.mul_one adj_ps).symm
      _ = adj_ps * (F_ps * G_ps) := by rw [hFG]
      _ = (adj_ps * F_ps) * G_ps := (Matrix.mul_assoc _ _ _).symm
      _ = (D_ps • 1) * G_ps := by rw [hadj_mul]
      _ = D_ps • G_ps := by simp
  let S_ps : PowerSeries R := PowerSeries.mk (fun k => sympForm v ((M ^ k).mulVec v))
  have hQ_ps : toPS (qPoly M p v) = D_ps ^ p * S_ps := by
    have hnum_ps : toPS (numPoly M v) = D_ps * S_ps := by
      have htoPS_C : ∀ c : R, toPS (Polynomial.C c) = PowerSeries.C c := fun c => by
        change (Polynomial.C c : PowerSeries R) = PowerSeries.C c
        exact Polynomial.coe_C c
      have hsum_eq : toPS (numPoly M v) =
          ∑ i, ∑ j, ∑ i',
            PowerSeries.C (antipode (v i) * Matrix.J (Fin m) R i i') *
              (D_ps * G_ps i' j) * PowerSeries.C (v j) := by
        unfold numPoly
        simp only [map_sum, map_mul]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i' _
        have h : toPS ((charPencil M).adjugate i' j) = D_ps * G_ps i' j := by
          have := congr_fun (congr_fun hadj_eq i') j
          simpa [adj_ps, smul_eq_mul] using this
        have hvj : toPS (Polynomial.C (v j)) = PowerSeries.C (v j) := htoPS_C (v j)
        rw [htoPS_C, htoPS_C, hvj, h, ← map_mul]
      rw [hsum_eq]
      apply PowerSeries.ext
      intro k
      simp only [map_sum]
      have hterm_coeff : ∀ i j i',
          (PowerSeries.coeff k)
            (PowerSeries.C (antipode (v i) * Matrix.J (Fin m) R i i') *
              (D_ps * G_ps i' j) * PowerSeries.C (v j)) =
          antipode (v i) * Matrix.J (Fin m) R i i' *
            (∑ x ∈ Finset.antidiagonal k,
              (PowerSeries.coeff x.1) (toPS (charPencil M).det) * (PowerSeries.coeff x.2) (G_ps i' j)) *
            v j := by
        intro i j i'
        rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
      simp_rw [hterm_coeff, PowerSeries.coeff_mul]
      have hreorder :
          ∑ i, ∑ j, ∑ i', antipode (v i) * Matrix.J (Fin m) R i i' *
            (∑ x ∈ Finset.antidiagonal k,
              (PowerSeries.coeff x.1) (toPS (charPencil M).det) * (PowerSeries.coeff x.2) (G_ps i' j)) *
            v j =
          ∑ x ∈ Finset.antidiagonal k,
            (PowerSeries.coeff x.1) (toPS (charPencil M).det) *
              (∑ i, ∑ i', ∑ j, antipode (v i) * Matrix.J (Fin m) R i i' * (M ^ x.2) i' j * v j) := by
        calc
          ∑ i, ∑ j, ∑ i', antipode (v i) * Matrix.J (Fin m) R i i' *
              (∑ x ∈ Finset.antidiagonal k,
                (PowerSeries.coeff x.1) (toPS (charPencil M).det) * (PowerSeries.coeff x.2) (G_ps i' j)) *
              v j
            = ∑ i, ∑ j, ∑ i', ∑ x ∈ Finset.antidiagonal k,
                (PowerSeries.coeff x.1) (toPS (charPencil M).det) *
                  (antipode (v i) * Matrix.J (Fin m) R i i' * (M ^ x.2) i' j * v j) := by
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro i' _
              simp_rw [G_ps, PowerSeries.coeff_mk, Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro x _
              ring
          _ = ∑ x ∈ Finset.antidiagonal k, ∑ i, ∑ i', ∑ j,
                (PowerSeries.coeff x.1) (toPS (charPencil M).det) *
                  (antipode (v i) * Matrix.J (Fin m) R i i' * (M ^ x.2) i' j * v j) := by
              let f := fun i j i' (x : ℕ × ℕ) =>
                (PowerSeries.coeff x.1) (toPS (charPencil M).det) *
                  (antipode (v i) * Matrix.J (Fin m) R i i' * (M ^ x.2) i' j * v j)
              change ∑ i, ∑ j, ∑ i', ∑ x ∈ Finset.antidiagonal k, f i j i' x =
                ∑ x ∈ Finset.antidiagonal k, ∑ i, ∑ i', ∑ j, f i j i' x
              conv_lhs =>
                arg 2; ext i; arg 2; ext j
                rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext i
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro i _
              exact Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro x _
              simp_rw [← Finset.mul_sum]
      rw [hreorder]
      apply Finset.sum_congr rfl; intro x _
      congr 1
      rw [PowerSeries.coeff_mk]
      simp only [sympForm, Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro i' _
      apply Finset.sum_congr rfl; intro j _
      ring
    calc
      toPS (qPoly M p v) = toPS (numPoly M v) * D_ps ^ (p - 1) := by
        simp [qPoly, D_ps, map_mul, map_pow]
      _ = D_ps * S_ps * D_ps ^ (p - 1) := by rw [hnum_ps]
      _ = (D_ps ^ 1 * D_ps ^ (p - 1)) * S_ps := by ring
      _ = D_ps ^ p * S_ps := by
        rw [← pow_add, show 1 + (p - 1) = p by omega]
  have hconv : ∀ k : ℕ,
      ∑ r ∈ Finset.range (k + 1),
        (charPencil M).det.coeff r * cartierCoeff p (sympForm v ((M ^ (p * (k - r))).mulVec v)) = 0 := by
    intro k
    have hzero : cartierCoeff p ((PowerSeries.coeff (p * k)) (toPS (qPoly M p v))) = 0 := by
      have hc : (PowerSeries.coeff (p * k)) (toPS (qPoly M p v)) = (qPoly M p v).coeff (p * k) :=
        Polynomial.coeff_coe _ _
      rw [hc, ← cartierOp_coeff J (qPoly M p v) k, hQ, Polynomial.coeff_zero]
    rw [hQ_ps, PowerSeries.coeff_mul, cartierCoeff_sum] at hzero
    have hDpow : ∀ t, (PowerSeries.coeff t) (D_ps ^ p) =
        if p ∣ t then ((charPencil M).det.coeff (t / p)) ^ p else 0 := by
      intro t
      have hc : (PowerSeries.coeff t) (toPS ((charPencil M).det ^ p)) =
          ((charPencil M).det ^ p).coeff t := Polynomial.coeff_coe _ _
      rw [← map_pow, hc, poly_pow_char_pow_coeff J (charPencil M).det t]
    have hsum_eq :
        ∑ x ∈ Finset.antidiagonal (p * k),
          cartierCoeff p ((PowerSeries.coeff x.1) (D_ps ^ p) * (PowerSeries.coeff x.2) S_ps) =
        ∑ r ∈ Finset.range (k + 1),
          (charPencil M).det.coeff r * cartierCoeff p (sympForm v ((M ^ (p * (k - r))).mulVec v)) := by
      have hfilter :
          ∑ x ∈ Finset.antidiagonal (p * k),
            cartierCoeff p ((PowerSeries.coeff x.1) (D_ps ^ p) * (PowerSeries.coeff x.2) S_ps) =
          ∑ x ∈ (Finset.antidiagonal (p * k)).filter (fun x => p ∣ x.1),
            cartierCoeff p ((PowerSeries.coeff x.1) (D_ps ^ p) * (PowerSeries.coeff x.2) S_ps) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hx hnot
        have hndvd : ¬ p ∣ x.1 := fun h => hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
        rw [hDpow x.1, ite_eq_right hndvd, zero_mul, cartierCoeff_zero]
      rw [hfilter]
      symm
      refine Finset.sum_bij (fun r _ => (p * r, p * (k - r))) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, dvd_mul_right p r⟩
        calc
          p * r + p * (k - r) = p * (r + (k - r)) := (mul_add p r (k - r)).symm
          _ = p * k := by rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ hr)]
      · intro r₁ _ r₂ _ h
        exact mul_left_cancel₀ hp (congr_arg Prod.fst h)
      · intro x hx
        obtain ⟨hanti, ⟨r, hr⟩⟩ := Finset.mem_filter.mp hx
        rw [Finset.mem_antidiagonal] at hanti
        have hrk : r ≤ k := by
          have : p * r ≤ p * k := by rw [← hr]; omega
          exact Nat.le_of_mul_le_mul_left this (Nat.pos_of_ne_zero hp)
        refine ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hrk), ?_⟩
        apply Prod.ext
        · exact hr.symm
        · have : p * (k - r) + p * r = p * k := by
            calc
              p * (k - r) + p * r = p * ((k - r) + r) := (mul_add p (k - r) r).symm
              _ = p * k := by rw [Nat.sub_add_cancel hrk]
          omega
      · intro r _
        dsimp only
        rw [hDpow (p * r), ite_eq_left (dvd_mul_right p r),
          Nat.mul_div_cancel_left r (Nat.pos_of_ne_zero hp),
          mul_comm ((charPencil M).det.coeff r ^ p),
          cartierCoeff_mul_pow J ((PowerSeries.coeff (p * (k - r))) S_ps) ((charPencil M).det.coeff r),
          mul_comm]
        simp [p, S_ps, PowerSeries.coeff_mk]
    rw [← hsum_eq, hzero]
  have hvanish : ∀ k : ℕ, cartierCoeff p (sympForm v ((M ^ (p * k)).mulVec v)) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hk := hconv k
      rw [Finset.sum_range_succ'] at hk
      have hrest : ∑ r ∈ Finset.range k,
          (charPencil M).det.coeff (r + 1) *
            cartierCoeff p (sympForm v ((M ^ (p * (k - (r + 1)))).mulVec v)) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.mem_range] at hr
        rw [ih (k - (r + 1)) (by omega), mul_zero]
      rw [hrest, zero_add, charPencil_det_coeff_zero, one_mul, Nat.sub_zero] at hk
      exact hk
  intro j k
  rw [symplecticPairing_shiftVec_left, ← cartierCoeff_apply p hp, hvanish k]
  simp

end Cartier

/-! ## 3. Coordinate Degree Bounds and Chevalley–Warning Existence -/

section Bounds

variable {ℓ d m : ℕ}

lemma coordDegLE_zero (e : ℕ) : coordDegLE (0 : LaurentPoly ℓ d) e := by
  intro a ha
  simp at ha

lemma laurent_coeff_sum {α : Type*} (s : Finset α) (f : α → LaurentPoly ℓ d) (c : Fin d → ℤ) :
    (∑ x ∈ s, f x).coeff c = ∑ x ∈ s, (f x).coeff c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).coeff c + (∑ x ∈ s, f x).coeff c = _
    rw [ih]

lemma coordDegLE_one (e : ℕ) : coordDegLE (1 : LaurentPoly ℓ d) e := by
  intro a ha i
  have : a = 0 := by
    by_contra h
    have : (1 : LaurentPoly ℓ d).coeff a = 0 := by
      simp [AddMonoidAlgebra.one_def, Ne.symm h]
    exact Finsupp.mem_support_iff.mp ha this
  subst this
  simp

lemma coordDegLE_mono {f : LaurentPoly ℓ d} {e₁ e₂ : ℕ} (hf : coordDegLE f e₁) (h : e₁ ≤ e₂) :
    coordDegLE f e₂ := fun a ha i => le_trans (hf a ha i) h

lemma coordDegLE_add {f g : LaurentPoly ℓ d} {e : ℕ}
    (hf : coordDegLE f e) (hg : coordDegLE g e) : coordDegLE (f + g) e := by
  intro a ha i
  by_cases h1 : a ∈ f.coeff.support
  · exact hf a h1 i
  · have h2 : a ∈ g.coeff.support := by
      by_contra h2
      have : (f + g).coeff a = 0 := by
        change f.coeff a + g.coeff a = 0
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2, add_zero]
      exact Finsupp.mem_support_iff.mp ha this
    exact hg a h2 i

lemma coordDegLE_neg {f : LaurentPoly ℓ d} {e : ℕ} (hf : coordDegLE f e) :
    coordDegLE (-f) e := by
  intro a ha i
  apply hf a _ i
  simpa [Finsupp.mem_support_iff] using ha

lemma coordDegLE_sum {ι : Type*} {s : Finset ι} {f : ι → LaurentPoly ℓ d} {e : ℕ}
    (hf : ∀ x ∈ s, coordDegLE (f x) e) : coordDegLE (∑ x ∈ s, f x) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordDegLE_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact coordDegLE_add (hf x (Finset.mem_insert_self x s))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

lemma laurent_mul_coeff_eq_zero_of_not_mem (f g : LaurentPoly ℓ d) (a : Fin d → ℤ)
    (h : ∀ x ∈ f.coeff.support, ∀ y ∈ g.coeff.support, x + y ≠ a) :
    (f * g).coeff a = 0 := by
  rw [laurent_eq_sum_support f, laurent_eq_sum_support g, Finset.sum_mul]
  rw [laurent_coeff_sum]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mul_sum, laurent_coeff_sum]
  apply Finset.sum_eq_zero
  intro y hy
  rw [smul_mul_smul_comm, shiftMonomial_mul]
  change (f.coeff x * g.coeff y) * (shiftMonomial (x + y)).coeff a = 0
  simp [shiftMonomial, h x hx y hy]

lemma coordDegLE_mul {f g : LaurentPoly ℓ d} {e₁ e₂ : ℕ}
    (hf : coordDegLE f e₁) (hg : coordDegLE g e₂) : coordDegLE (f * g) (e₁ + e₂) := by
  intro a ha i
  by_contra hnot
  have hzero : (f * g).coeff a = 0 :=
    laurent_mul_coeff_eq_zero_of_not_mem f g a fun x hx y hy heq => hnot (by
      rw [← heq]
      calc
        (x i + y i).natAbs ≤ (x i).natAbs + (y i).natAbs := Int.natAbs_add_le _ _
        _ ≤ e₁ + e₂ := add_le_add (hf x hx i) (hg y hy i))
  exact Finsupp.mem_support_iff.mp ha hzero

lemma coordDegLE_pow {f : LaurentPoly ℓ d} {e : ℕ} (hf : coordDegLE f e) :
    ∀ n : ℕ, coordDegLE (f ^ n) (n * e)
  | 0 => by simpa using coordDegLE_one 0
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact coordDegLE_mul (coordDegLE_pow hf n) hf

lemma polyCoordDegLE_mono {P : Polynomial (LaurentPoly ℓ d)} {e₁ e₂ : ℕ}
    (hP : polyCoordDegLE P e₁) (h : e₁ ≤ e₂) : polyCoordDegLE P e₂ :=
  fun k => coordDegLE_mono (hP k) h

lemma polyCoordDegLE_mul {P Q : Polynomial (LaurentPoly ℓ d)} {e₁ e₂ : ℕ}
    (hP : polyCoordDegLE P e₁) (hQ : polyCoordDegLE Q e₂) :
    polyCoordDegLE (P * Q) (e₁ + e₂) := by
  intro k
  rw [Polynomial.coeff_mul]
  exact coordDegLE_sum fun x _ => coordDegLE_mul (hP x.1) (hQ x.2)

lemma polyCoordDegLE_pow {P : Polynomial (LaurentPoly ℓ d)} {e : ℕ} (hP : polyCoordDegLE P e) :
    ∀ n : ℕ, polyCoordDegLE (P ^ n) (n * e)
  | 0 => by
    intro k
    by_cases hk : k = 0
    · subst hk; simpa using coordDegLE_one 0
    · simp [Polynomial.coeff_one, hk, coordDegLE_zero]
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact polyCoordDegLE_mul (polyCoordDegLE_pow hP n) hP

lemma charPencil_entry_natDegree_le
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d))
    (i j : Fin m ⊕ Fin m) :
    (charPencil M i j).natDegree ≤ 1 := by
  simp only [charPencil, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · by_cases h : i = j <;> simp [h]
  · refine le_trans Polynomial.natDegree_mul_le ?_
    simp [Polynomial.natDegree_X_le]

lemma det_natDegree_le_of_entry_le {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α (Polynomial (LaurentPoly ℓ d))) (b : α → ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ b i) :
    A.det.natDegree ≤ ∑ i : α, b i := by
  rw [Matrix.det_apply]
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun σ _ => ?_)
  refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
  calc
    (∏ i : α, A (σ i) i).natDegree
      ≤ ∑ i : α, (A (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i : α, b (σ i) := Finset.sum_le_sum fun i _ => hA (σ i) i
    _ = ∑ i : α, b i := Equiv.sum_comp σ b

lemma charPencil_det_natDegree_le
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d)) :
    (charPencil M).det.natDegree ≤ 2 * m := by
  have h := det_natDegree_le_of_entry_le (charPencil M) (fun _ => 1)
    (fun i j => charPencil_entry_natDegree_le M i j)
  simpa [Fintype.card_sum, Fintype.card_fin, two_mul] using h

lemma charPencil_adjugate_natDegree_le
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d))
    (i j : Fin m ⊕ Fin m) :
    ((charPencil M).adjugate i j).natDegree ≤ 2 * m - 1 := by
  rw [Matrix.adjugate_apply]
  let b : Fin m ⊕ Fin m → ℕ := fun r => if r = j then 0 else 1
  have h := det_natDegree_le_of_entry_le ((charPencil M).updateRow j (Pi.single i 1)) b ?_
  · calc
      ((charPencil M).updateRow j (Pi.single i 1)).det.natDegree
        ≤ ∑ r : Fin m ⊕ Fin m, b r := h
      _ = 2 * m - 1 := by
        simp [b, Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem,
          Fintype.card_sum, Fintype.card_fin, two_mul]
  · intro r c
    by_cases hr : r = j
    · subst hr
      simp only [Matrix.updateRow_self, b, ite_true]
      by_cases hc : c = i <;> simp [hc]
    · simp only [Matrix.updateRow_ne hr, b, ite_eq_right hr]
      exact charPencil_entry_natDegree_le M r c

lemma numPoly_natDegree_le
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d))
    (v : PauliVec ℓ d m) :
    (numPoly M v).natDegree ≤ 2 * m - 1 := by
  unfold numPoly
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i _ => ?_)
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i' _ => ?_)
  calc
    (Polynomial.C (antipode (v i) * Matrix.J (Fin m) (LaurentPoly ℓ d) i i') *
        (charPencil M).adjugate i' j * Polynomial.C (v j)).natDegree
      ≤ (Polynomial.C (antipode (v i) * Matrix.J (Fin m) (LaurentPoly ℓ d) i i') *
          (charPencil M).adjugate i' j).natDegree + (Polynomial.C (v j)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C (antipode (v i) * Matrix.J (Fin m) (LaurentPoly ℓ d) i i')).natDegree +
          ((charPencil M).adjugate i' j).natDegree) + 0 := by
        gcongr
        · exact Polynomial.natDegree_mul_le
        · simp
    _ = ((charPencil M).adjugate i' j).natDegree := by
        rw [Polynomial.natDegree_C]; omega
    _ ≤ 2 * m - 1 := charPencil_adjugate_natDegree_le M i' j

lemma qPoly_natDegree_lt
    (hm : 1 ≤ m)
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (LaurentPoly ℓ d))
    {p : ℕ} (hp : 1 ≤ p)
    (v : PauliVec ℓ d m) :
    (qPoly M p v).natDegree < 2 * m * p := by
  have hle : (qPoly M p v).natDegree ≤ (2 * m - 1) + (p - 1) * (2 * m) := by
    calc
      (numPoly M v * (charPencil M).det ^ (p - 1)).natDegree
        ≤ (numPoly M v).natDegree + ((charPencil M).det ^ (p - 1)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (2 * m - 1) + (p - 1) * (charPencil M).det.natDegree := by
          gcongr
          · exact numPoly_natDegree_le M v
          · exact Polynomial.natDegree_pow_le
      _ ≤ (2 * m - 1) + (p - 1) * (2 * m) := by
          gcongr
          exact charPencil_det_natDegree_le M
  have harith : (2 * m - 1) + (p - 1) * (2 * m) < 2 * m * p := by
    have hmul : (p - 1) * (2 * m) + 2 * m = 2 * m * p := by
      have : p - 1 + 1 = p := Nat.sub_add_cancel hp
      calc
        (p - 1) * (2 * m) + 2 * m = (p - 1 + 1) * (2 * m) := by ring
        _ = p * (2 * m) := by rw [this]
        _ = 2 * m * p := Nat.mul_comm _ _
    omega
  exact lt_of_le_of_lt hle harith


end Bounds
end CliffordETH
