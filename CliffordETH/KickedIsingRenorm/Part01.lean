import ChallengeDefs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

namespace CliffordETH
open scoped Matrix

/-! ## 1. Basic `Laurent1` API and Characteristic 2 Helpers -/

section Laurent1Helpers

lemma natCast_laurent1 (n : ℕ) :
    (n : Laurent1) = AddMonoidAlgebra.single 0 (n : ZMod 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ih, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add, Nat.cast_succ]

instance instCharPLaurent1 : CharP Laurent1 2 :=
  ⟨fun n => by
    rw [natCast_laurent1, AddMonoidAlgebra.single_eq_zero]
    exact CharP.cast_eq_zero_iff (ZMod 2) 2 n⟩

@[simp]
lemma laurent1_add_self (f : Laurent1) : f + f = 0 :=
  CharTwo.add_self_eq_zero f

@[simp]
lemma laurent1_neg_eq (f : Laurent1) : -f = f :=
  CharTwo.neg_eq f

@[simp]
lemma laurent1_sub_eq_add (f g : Laurent1) : f - g = f + g :=
  CharTwo.sub_eq_add f g

lemma laurent1_two_eq_zero : (2 : Laurent1) = 0 :=
  CharTwo.two_eq_zero

lemma laurent1_add_sq (f g : Laurent1) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  rw [add_pow_two, laurent1_two_eq_zero, zero_mul, zero_mul, add_zero]

lemma laurent1_ext {f g : Laurent1} (h : ∀ a : ℤ, f.coeff a = g.coeff a) : f = g := by
  apply AddMonoidAlgebra.ext
  exact Finsupp.ext h

@[simp]
lemma laurent1_single_coeff (a b : ℤ) (c : ZMod 2) :
    (AddMonoidAlgebra.single a c : Laurent1).coeff b = if a = b then c else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

@[simp]
lemma laurent1_one_coeff (b : ℤ) : (1 : Laurent1).coeff b = if (0 : ℤ) = b then 1 else 0 := by
  rw [AddMonoidAlgebra.one_def, laurent1_single_coeff]

@[simp]
lemma laurent1_zero_coeff (b : ℤ) : (0 : Laurent1).coeff b = 0 := rfl

@[simp]
lemma laurent1_add_coeff (f g : Laurent1) (b : ℤ) :
    (f + g).coeff b = f.coeff b + g.coeff b := rfl

@[simp]
lemma laurent1_sub_coeff (f g : Laurent1) (b : ℤ) :
    (f - g).coeff b = f.coeff b + g.coeff b := by
  rw [laurent1_sub_eq_add, laurent1_add_coeff]

lemma laurent1_single_mul_coeff (a b : ℤ) (c : ZMod 2) (f : Laurent1) :
    (AddMonoidAlgebra.single a c * f).coeff b = c * f.coeff (b - a) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy
    simp only [mul_add, laurent1_add_coeff, hx, hy]
  · intro x r
    rw [AddMonoidAlgebra.single_mul_single, laurent1_single_coeff, laurent1_single_coeff]
    by_cases h : a + x = b
    · have h' : x = b - a := by omega
      simp [h']
    · have h' : x ≠ b - a := by omega
      rw [ite_eq_right h, ite_eq_right h', mul_zero]

lemma laurent1_single_one_mul_coeff (a b : ℤ) (f : Laurent1) :
    (AddMonoidAlgebra.single a 1 * f).coeff b = f.coeff (b - a) := by
  rw [laurent1_single_mul_coeff, one_mul]

lemma yVar_mul_coeff (b : ℤ) (f : Laurent1) : (yVar * f).coeff b = f.coeff (b - 1) :=
  laurent1_single_one_mul_coeff 1 b f

lemma yInv_mul_coeff (b : ℤ) (f : Laurent1) : (yInv * f).coeff b = f.coeff (b + 1) := by
  rw [yInv, laurent1_single_one_mul_coeff, sub_neg_eq_add]

lemma kiTrace_mul_coeff (b : ℤ) (f : Laurent1) :
    (kiTrace * f).coeff b = f.coeff (b + 1) + f.coeff b + f.coeff (b - 1) := by
  simp only [kiTrace, add_mul, one_mul, laurent1_add_coeff, yInv_mul_coeff, yVar_mul_coeff]

lemma antipode1_single (a : ℤ) (c : ZMod 2) :
    antipode1 (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (-a) c := by
  change AddMonoidAlgebra.mapDomain negIntAddHom (AddMonoidAlgebra.single a c) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

lemma antipode1_coeff (f : Laurent1) (b : ℤ) : (antipode1 f).coeff b = f.coeff (-b) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy
    simp only [map_add, laurent1_add_coeff, hx, hy]
  · intro a c
    rw [antipode1_single, laurent1_single_coeff, laurent1_single_coeff]
    by_cases h : a = -b
    · have h' : -a = b := by omega
      simp [h]
    · have h' : -a ≠ b := by omega
      simp [h, h']

@[simp]
lemma antipode1_invol (f : Laurent1) : antipode1 (antipode1 f) = f := by
  apply laurent1_ext; intro b; simp [antipode1_coeff]

@[simp]
lemma antipode1_yVar : antipode1 yVar = yInv := by
  rw [yVar, yInv, antipode1_single]

@[simp]
lemma antipode1_yInv : antipode1 yInv = yVar := by
  rw [yVar, yInv, antipode1_single, neg_neg]

@[simp]
lemma antipode1_kiTrace : antipode1 kiTrace = kiTrace := by
  simp only [kiTrace, map_add, map_one, antipode1_yInv, antipode1_yVar]
  ring

@[simp]
lemma evenPart_coeff (f : Laurent1) (b : ℤ) : (evenPart f).coeff b = f.coeff (2 * b) := by
  simp [evenPart, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply]

lemma evenPart_add (f g : Laurent1) : evenPart (f + g) = evenPart f + evenPart g := by
  apply laurent1_ext; intro b; simp

lemma evenPart_zero : evenPart 0 = 0 := by
  apply laurent1_ext; intro b; simp

lemma evenPart_one : evenPart 1 = 1 := by
  apply laurent1_ext; intro b
  simp only [evenPart_coeff, laurent1_one_coeff]
  by_cases h : b = 0
  · subst h; simp
  · have h2 : (0 : ℤ) ≠ 2 * b := by omega
    have h1 : (0 : ℤ) ≠ b := by omega
    simp [h2, h1]

lemma evenPart_antipode1 (f : Laurent1) :
    evenPart (antipode1 f) = antipode1 (evenPart f) := by
  apply laurent1_ext; intro b
  simp only [evenPart_coeff, antipode1_coeff, mul_neg]

/-- Explicit inverse of `kiMatrix` over `𝔽₂[y^{±1}]`. -/
noncomputable def kiMatrixInv : Matrix (Fin 2) (Fin 2) Laurent1 :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => kiTrace + 1
    | 0, 1 => 1
    | 1, 0 => kiTrace
    | 1, 1 => 1

lemma kiMatrix_sq : kiMatrix * kiMatrix = kiTrace • kiMatrix + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kiMatrix, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] <;>
    ring_nf <;>
    simp [show (2 : ZMod 2) = 0 from rfl, CharTwo.two_eq_zero, ← add_assoc,
          CharTwo.add_self_eq_zero]
  ring

lemma kiMatrix_mul_inv : kiMatrix * kiMatrixInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kiMatrix, kiMatrixInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    simp [show (2 : ZMod 2) = 0 from rfl]

lemma kiInv_mul_matrix : kiMatrixInv * kiMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kiMatrix, kiMatrixInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    simp [show (2 : ZMod 2) = 0 from rfl]

lemma kiInv_eq_matrix_add_trace :
    kiMatrixInv = kiMatrix + kiTrace • (1 : Matrix (Fin 2) (Fin 2) Laurent1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kiMatrix, kiMatrixInv, smul_eq_mul]
  · ring
  · rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]

lemma kiMatrixPow_def_negSucc (n : ℕ) :
    kiMatrixPow (Int.negSucc n) = kiMatrixInv ^ (n + 1) := rfl

lemma kiMatrixPow_def_ofNat (n : ℕ) :
    kiMatrixPow (Int.ofNat n) = kiMatrix ^ n := rfl

lemma kiMatrixPow_zero : kiMatrixPow 0 = 1 := rfl

lemma kiMatrixPow_natCast (n : ℕ) : kiMatrixPow (n : ℤ) = kiMatrix ^ n := rfl

lemma kiMatrixPow_add (a b : ℤ) :
    kiMatrixPow (a + b) = kiMatrixPow a * kiMatrixPow b := by
  have hcomm : kiMatrix * kiMatrixInv = kiMatrixInv * kiMatrix := by
    rw [kiMatrix_mul_inv, kiInv_mul_matrix]
  have hpos_neg : ∀ m n : ℕ,
      kiMatrix ^ m * kiMatrixInv ^ n = kiMatrixPow ((m : ℤ) - (n : ℤ)) := by
    intro m n
    induction m generalizing n with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_sub]
      cases n with
      | zero => simp [kiMatrixPow_zero]
      | succ k =>
        rw [show -((k + 1 : ℕ) : ℤ) = Int.negSucc k by omega, kiMatrixPow_def_negSucc]
    | succ m ih =>
      cases n with
      | zero =>
        rw [pow_zero, mul_one, Nat.cast_zero, sub_zero, kiMatrixPow_natCast]
      | succ n =>
        rw [pow_succ, pow_succ']
        calc kiMatrix ^ m * kiMatrix * (kiMatrixInv * kiMatrixInv ^ n)
            = kiMatrix ^ m * (kiMatrix * kiMatrixInv) * kiMatrixInv ^ n := by
              simp only [Matrix.mul_assoc]
          _ = kiMatrix ^ m * kiMatrixInv ^ n := by
              rw [kiMatrix_mul_inv, Matrix.mul_one]
          _ = kiMatrixPow ((m : ℤ) - (n : ℤ)) := ih n
          _ = kiMatrixPow (((m + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) := by congr 1; omega
  have hneg_pos : ∀ n m : ℕ,
      kiMatrixInv ^ n * kiMatrix ^ m = kiMatrixPow ((m : ℤ) - (n : ℤ)) := by
    intro n m
    rw [show kiMatrixInv ^ n * kiMatrix ^ m = kiMatrix ^ m * kiMatrixInv ^ n by
      exact Commute.pow_pow hcomm.symm n m]
    exact hpos_neg m n
  rcases a with m | m <;> rcases b with n | n
  · change kiMatrix ^ (m + n) = kiMatrix ^ m * kiMatrix ^ n
    exact pow_add kiMatrix m n
  · simp only [kiMatrixPow_def_ofNat, kiMatrixPow_def_negSucc]
    rw [hpos_neg m (n + 1)]
    rfl
  · simp only [kiMatrixPow_def_ofNat, kiMatrixPow_def_negSucc]
    rw [hneg_pos (m + 1) n]
    exact congrArg kiMatrixPow (by
      show (n : ℤ) - ((m + 1 : ℕ) : ℤ) = Int.negSucc m + Int.ofNat n
      change (n : ℤ) - (m + 1) = (-(m + 1 : ℤ)) + n
      omega)
  · simp only [kiMatrixPow_def_negSucc, ← pow_add]
    rw [show Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) by omega,
        kiMatrixPow_def_negSucc]
    congr 1; omega

end Laurent1Helpers

/-! ## 2. Chebyshev Polynomials `kiCheb` and Matrix Powers -/

/-- Auxiliary Chebyshev sequence over `ℕ`. -/
noncomputable def kiChebNat : ℕ → Laurent1
  | 0 => 0
  | 1 => 1
  | n + 2 => kiTrace * kiChebNat (n + 1) + kiChebNat n

/-- Chebyshev polynomials `p_k ∈ 𝔽₂[y^{±1}]` indexed by `k ∈ ℤ`. -/
noncomputable def kiCheb (k : ℤ) : Laurent1 :=
  kiChebNat k.natAbs

@[simp] lemma kiCheb_zero : kiCheb 0 = 0 := rfl
@[simp] lemma kiCheb_one : kiCheb 1 = 1 := rfl
@[simp] lemma kiCheb_neg (k : ℤ) : kiCheb (-k) = kiCheb k := by
  simp [kiCheb]

lemma kiCheb_two : kiCheb 2 = kiTrace := by
  change kiChebNat 2 = kiTrace
  simp [kiChebNat]

lemma kiCheb_rec_nat (n : ℕ) :
    kiChebNat (n + 2) = kiTrace * kiChebNat (n + 1) + kiChebNat n := rfl

lemma kiCheb_rec (k : ℤ) :
    kiCheb (k + 2) = kiTrace * kiCheb (k + 1) + kiCheb k := by
  rcases k with n | n
  · change kiChebNat (n + 2) = kiTrace * kiChebNat (n + 1) + kiChebNat n
    rfl
  · cases n with
    | zero =>
      simp [kiCheb, kiChebNat]
    | succ n =>
      have h1 : (Int.negSucc (n + 1) + 2).natAbs = n := by omega
      have h2 : (Int.negSucc (n + 1) + 1).natAbs = n + 1 := by omega
      have h3 : (Int.negSucc (n + 1)).natAbs = n + 2 := by omega
      change kiChebNat (Int.negSucc (n + 1) + 2).natAbs =
        kiTrace * kiChebNat (Int.negSucc (n + 1) + 1).natAbs +
        kiChebNat (Int.negSucc (n + 1)).natAbs
      rw [h1, h2, h3, kiCheb_rec_nat]
      rw [← add_assoc, laurent1_add_self, zero_add]

lemma kiCheb_sub_two (k : ℤ) :
    kiCheb (k - 2) = kiTrace * kiCheb (k - 1) + kiCheb k := by
  have h := kiCheb_rec (k - 2)
  rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at h
  rw [h]
  ring_nf
  simp [laurent1_two_eq_zero]

lemma kiCheb_antipode (k : ℤ) : antipode1 (kiCheb k) = kiCheb k := by
  have hnat : ∀ n : ℕ, antipode1 (kiChebNat n) = kiChebNat n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp [kiChebNat]
      | 1 => simp [kiChebNat]
      | m + 2 =>
        simp only [kiChebNat, map_add, map_mul, antipode1_kiTrace]
        rw [ih (m + 1) (by omega), ih m (by omega)]
  exact hnat k.natAbs

lemma kiMatrixPow_eq_cheb (k : ℤ) :
    kiMatrixPow k = kiCheb k • kiMatrix + kiCheb (k - 1) • (1 : Matrix (Fin 2) (Fin 2) Laurent1) := by
  have hnat : ∀ n : ℕ,
      kiMatrix ^ n = kiCheb n • kiMatrix + kiCheb ((n : ℤ) - 1) • (1 : Matrix (Fin 2) (Fin 2) Laurent1) := by
    intro n
    induction n with
    | zero =>
      simp [kiCheb_zero, kiCheb_neg, kiCheb_one]
    | succ n ih =>
      rw [pow_succ', ih, mul_add, mul_smul_comm, mul_smul_comm, Matrix.mul_one, kiMatrix_sq]
      have hrec := kiCheb_rec ((n : ℤ) - 1)
      rw [show (n : ℤ) - 1 + 2 = ((n + 1 : ℕ) : ℤ) by omega,
          show (n : ℤ) - 1 + 1 = (n : ℤ) by omega] at hrec
      rw [hrec, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]
      simp only [smul_add, smul_smul, add_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
  rcases k with n | n
  · exact hnat n
  · rw [kiMatrixPow_def_negSucc]
    have hinv : ∀ m : ℕ,
        kiMatrixInv ^ (m + 1) =
        kiCheb (Int.negSucc m) • kiMatrix +
          kiCheb (Int.negSucc m - 1) • (1 : Matrix (Fin 2) (Fin 2) Laurent1) := by
      intro m
      induction m with
      | zero =>
        have h1 : kiCheb (Int.negSucc 0) = 1 := rfl
        have h2 : kiCheb (Int.negSucc 0 - 1) = kiTrace := kiCheb_two
        rw [pow_one, h1, h2, one_smul, kiInv_eq_matrix_add_trace]
      | succ m ih =>
        rw [pow_succ', ih, kiInv_eq_matrix_add_trace]
        rw [add_mul, mul_add, mul_add,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            kiMatrix_sq, Matrix.one_mul, Matrix.mul_one]
        have hstep1 : kiCheb (Int.negSucc (m + 1)) = kiCheb (Int.negSucc m - 1) := rfl
        have hstep2 : kiCheb (Int.negSucc (m + 1) - 1) =
            kiCheb (Int.negSucc m) + kiTrace * kiCheb (Int.negSucc m - 1) := by
          have h := kiCheb_sub_two (Int.negSucc m)
          rw [show Int.negSucc m - 2 = Int.negSucc (m + 1) - 1 by omega] at h
          rw [h, add_comm]
        rw [hstep1, hstep2]
        simp only [smul_add, smul_smul, add_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
        ring_nf
        rw [show kiCheb (Int.negSucc m) * kiTrace * kiMatrix i j * 2 = 0 by
          rw [laurent1_two_eq_zero, mul_zero]]
        simp
    exact hinv n

/-! ## 3. Frobenius Endomorphism and Doubling Identity (Lemma 4.3) -/

/-- Frobenius endomorphism `f(y) ↦ f(y^2)` on `Laurent1`. -/
noncomputable def frob2 : Laurent1 →+* Laurent1 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mulLeft (2 : ℤ))

lemma frob2_single (a : ℤ) (c : ZMod 2) :
    frob2 (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (2 * a) c := by
  change AddMonoidAlgebra.mapDomain (AddMonoidHom.mulLeft (2 : ℤ)) (AddMonoidAlgebra.single a c) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

lemma frob2_coeff_even (f : Laurent1) (b : ℤ) : (frob2 f).coeff (2 * b) = f.coeff b := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy
    simp only [map_add, laurent1_add_coeff, hx, hy]
  · intro a c
    rw [frob2_single, laurent1_single_coeff, laurent1_single_coeff]
    by_cases h : a = b
    · have h' : 2 * a = 2 * b := by omega
      simp [h]
    · have h' : 2 * a ≠ 2 * b := by omega
      simp [h, h']

lemma frob2_coeff_odd (f : Laurent1) (b : ℤ) : (frob2 f).coeff (2 * b + 1) = 0 := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy
    simp only [map_add, laurent1_add_coeff, hx, hy, add_zero]
  · intro a c
    rw [frob2_single, laurent1_single_coeff]
    have h' : 2 * a ≠ 2 * b + 1 := by omega
    simp [h']

lemma frob2_eq_sq (f : Laurent1) : frob2 f = f ^ 2 := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [map_add, hx, hy, laurent1_add_sq]
  · intro a c
    rw [frob2_single, sq, AddMonoidAlgebra.single_mul_single]
    congr 1
    · omega
    · have hc : c * c = c := by fin_cases c <;> rfl
      exact hc.symm

lemma frob2_kiTrace : frob2 kiTrace = kiTrace ^ 2 := frob2_eq_sq kiTrace

lemma kiCheb_add (a b : ℤ) :
    kiCheb (a + b) = kiCheb (a + 1) * kiCheb b + kiCheb a * kiCheb (b - 1) := by
  have h := kiMatrixPow_add a b
  rw [kiMatrixPow_eq_cheb (a + b), kiMatrixPow_eq_cheb a, kiMatrixPow_eq_cheb b] at h
  have h01 := congr_fun (congr_fun h 0) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    kiMatrix, Matrix.of_apply, Matrix.one_apply, smul_eq_mul,
    mul_one, Fin.isValue, zero_ne_one, ↓reduceIte] at h01
  have hrec := kiCheb_rec (a - 1)
  rw [show a - 1 + 2 = a + 1 by omega, show a - 1 + 1 = a by omega] at hrec
  rw [hrec]
  have h2 := laurent1_two_eq_zero
  linear_combination h01 + h2 * (kiCheb a * kiCheb b)

/-- Lemma 4.3 (even case): `p_{2m} = t · p_m(y^2)`. -/
lemma lem_double_even (m : ℤ) : kiCheb (2 * m) = kiTrace * frob2 (kiCheb m) := by
  have h := kiCheb_add m m
  rw [show m + m = 2 * m by omega] at h
  rw [h]
  have hrec := kiCheb_rec (m - 1)
  rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at hrec
  rw [hrec, frob2_eq_sq]
  ring_nf
  simp [laurent1_two_eq_zero]

/-- Lemma 4.3 (odd case): `p_{2m-1} = p_m(y^2) + p_{m-1}(y^2)`. -/
lemma lem_double_odd (m : ℤ) :
    kiCheb (2 * m - 1) = frob2 (kiCheb m) + frob2 (kiCheb (m - 1)) := by
  have h := kiCheb_add (m - 1) m
  rw [show m - 1 + m = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at h
  rw [h, frob2_eq_sq, frob2_eq_sq]
  ring

/-- Lemma 4.3 (combined): Chebyshev doubling over `𝔽₂`. -/
lemma lem_double (m : ℤ) :
    kiCheb (2 * m) = kiTrace * frob2 (kiCheb m) ∧
    kiCheb (2 * m - 1) = frob2 (kiCheb m) + frob2 (kiCheb (m - 1)) :=
  ⟨lem_double_even m, lem_double_odd m⟩

/-! ## 4. Sublattice Restriction (Lemma 4.4) -/

lemma evenPart_mul_frob2 (f g : Laurent1) :
    evenPart (f * frob2 g) = evenPart f * g := by
  refine AddMonoidAlgebra.induction_linear g ?_ ?_ ?_
  · simp [evenPart_zero]
  · intro x y hx hy
    rw [map_add, mul_add, evenPart_add, hx, hy, mul_add]
  · intro a c
    apply laurent1_ext; intro b
    rw [frob2_single, mul_comm f, evenPart_coeff, laurent1_single_mul_coeff,
        mul_comm (evenPart f), laurent1_single_mul_coeff, evenPart_coeff]
    congr 2; ring

lemma lem_restrict (γ β : Laurent1) (m b : ℤ) :
    (γ * kiCheb (2 * m) + β * kiCheb (2 * m - 1)).coeff (2 * b) =
    ((kiRenorm (γ, β)).1 * kiCheb m + (kiRenorm (γ, β)).2 * kiCheb (m - 1)).coeff b := by
  rw [lem_double_even, lem_double_odd]
  have h : γ * (kiTrace * frob2 (kiCheb m)) + β * (frob2 (kiCheb m) + frob2 (kiCheb (m - 1))) =
      (kiTrace * γ + β) * frob2 (kiCheb m) + β * frob2 (kiCheb (m - 1)) := by ring
  rw [h, ← evenPart_coeff, evenPart_add, evenPart_mul_frob2, evenPart_mul_frob2]
  rfl

lemma lem_restrict_iter (j : ℕ) (γ β : Laurent1) (m b : ℤ) :
    (γ * kiCheb ((2 : ℤ) ^ j * m) + β * kiCheb ((2 : ℤ) ^ j * m - 1)).coeff ((2 : ℤ) ^ j * b) =
    ((kiRenorm^[j] (γ, β)).1 * kiCheb m + (kiRenorm^[j] (γ, β)).2 * kiCheb (m - 1)).coeff b := by
  induction j generalizing m b with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hm : (2 : ℤ) ^ (j + 1) * m = (2 : ℤ) ^ j * (2 * m) := by ring
    have hb : (2 : ℤ) ^ (j + 1) * b = (2 : ℤ) ^ j * (2 * b) := by ring
    rw [hm, hb, ih (2 * m) (2 * b), lem_restrict]

lemma kiLambda_add_right (u w₁ w₂ : Fin 2 → Laurent1) :
    kiLambda u (w₁ + w₂) = kiLambda u w₁ + kiLambda u w₂ := by
  simp only [kiLambda, Pi.add_apply, mul_add]; ring

lemma kiLambda_smul_right (u w : Fin 2 → Laurent1) (c : Laurent1) :
    kiLambda u (c • w) = c * kiLambda u w := by
  simp only [kiLambda, Pi.smul_apply, smul_eq_mul]; ring

lemma kiLambda_shift (a₁ a₂ : ℤ) (u w : Fin 2 → Laurent1) :
    kiLambda (fun i => AddMonoidAlgebra.single a₁ 1 * u i)
             (fun i => AddMonoidAlgebra.single a₂ 1 * w i) =
    AddMonoidAlgebra.single (a₂ - a₁) 1 * kiLambda u w := by
  simp only [kiLambda, map_mul, antipode1_single]
  have h : (AddMonoidAlgebra.single (-a₁) (1 : ZMod 2) * AddMonoidAlgebra.single a₂ 1 : Laurent1) =
      AddMonoidAlgebra.single (a₂ - a₁) 1 := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]; congr 1; omega
  calc AddMonoidAlgebra.single (-a₁) 1 * antipode1 (u 0) * (AddMonoidAlgebra.single a₂ 1 * w 1) +
       AddMonoidAlgebra.single (-a₁) 1 * antipode1 (u 1) * (AddMonoidAlgebra.single a₂ 1 * w 0)
      = (AddMonoidAlgebra.single (-a₁) 1 * AddMonoidAlgebra.single a₂ 1) *
          (antipode1 (u 0) * w 1 + antipode1 (u 1) * w 0) := by ring
    _ = AddMonoidAlgebra.single (a₂ - a₁) 1 * kiLambda u w := by rw [h]; rfl

lemma kiLambda_kiMatrix (u w : Fin 2 → Laurent1) :
    kiLambda (kiMatrix.mulVec u) (kiMatrix.mulVec w) = kiLambda u w := by
  simp only [kiLambda, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    kiMatrix, Matrix.of_apply, Fin.isValue, one_mul, map_add, map_mul,
    antipode1_kiTrace, map_one]
  ring_nf
  simp [laurent1_two_eq_zero]

lemma kiLambda_kiMatrixPow (k : ℤ) (u w : Fin 2 → Laurent1) :
    kiLambda ((kiMatrixPow k).mulVec u) ((kiMatrixPow k).mulVec w) = kiLambda u w := by
  have hinv : ∀ a b, kiLambda (kiMatrixInv.mulVec a) (kiMatrixInv.mulVec b) = kiLambda a b := by
    intro a b
    have := kiLambda_kiMatrix (kiMatrixInv.mulVec a) (kiMatrixInv.mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, kiMatrix_mul_inv, Matrix.one_mulVec,
        Matrix.one_mulVec] at this
    exact this.symm
  rcases k with n | n
  · rw [kiMatrixPow_def_ofNat]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kiLambda_kiMatrix, ih]
  · rw [kiMatrixPow_def_negSucc]
    induction (n + 1) with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv, ih]

lemma kiLambda_symm_antipode (u w : Fin 2 → Laurent1) :
    antipode1 (kiLambda u w) = kiLambda w u := by
  simp only [kiLambda, map_add, map_mul, antipode1_invol]; ring

lemma kiShiftsCommute_iff (v : Fin 2 → Laurent1) (k₁ a₁ k₂ a₂ : ℤ) :
    kiShiftsCommute v k₁ a₁ k₂ a₂ ↔
    ((kiInit v).1 * kiCheb (k₂ - k₁) + (kiInit v).2 * kiCheb (k₂ - k₁ - 1)).coeff (a₁ - a₂) = 0 := by
  unfold kiShiftsCommute
  rw [kiLambda_shift, laurent1_single_one_mul_coeff, zero_sub, neg_sub]
  have h1 : kiLambda ((kiMatrixPow k₁).mulVec v) ((kiMatrixPow k₂).mulVec v) =
      kiLambda v ((kiMatrixPow (k₂ - k₁)).mulVec v) := by
    have := kiLambda_kiMatrixPow (-k₁) ((kiMatrixPow k₁).mulVec v) ((kiMatrixPow k₂).mulVec v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← kiMatrixPow_add, ← kiMatrixPow_add] at this
    rw [show -k₁ + k₁ = 0 by omega, show -k₁ + k₂ = k₂ - k₁ by omega, kiMatrixPow_zero,
        Matrix.one_mulVec] at this
    exact this.symm
  rw [h1, kiMatrixPow_eq_cheb]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [kiLambda_add_right, kiLambda_smul_right, kiLambda_smul_right]
  have hcomm : kiCheb (k₂ - k₁) * kiLambda v (kiMatrix.mulVec v) + kiCheb (k₂ - k₁ - 1) * kiLambda v v =
      (kiInit v).1 * kiCheb (k₂ - k₁) + (kiInit v).2 * kiCheb (k₂ - k₁ - 1) := by
    show _ = kiLambda v (kiMatrix.mulVec v) * kiCheb (k₂ - k₁) + kiLambda v v * kiCheb (k₂ - k₁ - 1)
    ring
  rw [hcomm]

lemma kiShiftsCommute_sublattice_iff (v : Fin 2 → Laurent1) (j : ℕ) (k₁ a₁ k₂ a₂ : ℤ) :
    kiShiftsCommute v ((2 : ℤ) ^ j * k₁) ((2 : ℤ) ^ j * a₁) ((2 : ℤ) ^ j * k₂) ((2 : ℤ) ^ j * a₂) ↔
    ((kiRenorm^[j] (kiInit v)).1 * kiCheb (k₂ - k₁) +
     (kiRenorm^[j] (kiInit v)).2 * kiCheb (k₂ - k₁ - 1)).coeff (a₁ - a₂) = 0 := by
  rw [kiShiftsCommute_iff]
  rw [show (2 : ℤ) ^ j * k₂ - (2 : ℤ) ^ j * k₁ = (2 : ℤ) ^ j * (k₂ - k₁) by ring,
      show (2 : ℤ) ^ j * a₁ - (2 : ℤ) ^ j * a₂ = (2 : ℤ) ^ j * (a₁ - a₂) by ring]
  rw [lem_restrict_iter j (kiInit v).1 (kiInit v).2 (k₂ - k₁) (a₁ - a₂)]

lemma kiRenorm_zero_imp_commute (v : Fin 2 → Laurent1) (j : ℕ)
    (h : kiRenorm^[j] (kiInit v) = (0, 0)) (k₁ a₁ k₂ a₂ : ℤ) :
    kiShiftsCommute v ((2 : ℤ) ^ j * k₁) ((2 : ℤ) ^ j * a₁) ((2 : ℤ) ^ j * k₂) ((2 : ℤ) ^ j * a₂) := by
  rw [kiShiftsCommute_sublattice_iff, h]
  simp

/-! ## 5. Logarithmic Termination and Fixed Points (Lemma 4.5) -/

lemma kiRenorm_fixed_zero : kiRenorm (0, 0) = (0, 0) := by
  simp [kiRenorm, evenPart_zero]

lemma kiRenorm_fixed_one : kiRenorm (1, 0) = (1, 0) := by
  simp only [kiRenorm, mul_one, add_zero, evenPart_zero]
  refine Prod.ext ?_ rfl
  apply laurent1_ext; intro b
  simp only [evenPart_coeff, kiTrace, laurent1_add_coeff, yInv, yVar,
    laurent1_single_coeff, laurent1_one_coeff]
  by_cases h : b = 0
  · subst h; simp
  · have h1 : (-1 : ℤ) ≠ 2 * b := by omega
    have h2 : (0 : ℤ) ≠ 2 * b := by omega
    have h3 : (1 : ℤ) ≠ 2 * b := by omega
    have h4 : (0 : ℤ) ≠ b := by omega
    simp [h1, h2, h3, h4]

lemma kiRenorm_fixed_yInv_yVar : kiRenorm (yInv + yVar, 0) = (yInv + yVar, 0) := by
  simp only [kiRenorm, add_zero, evenPart_zero]
  refine Prod.ext ?_ rfl
  apply laurent1_ext; intro b
  simp only [evenPart_coeff, kiTrace_mul_coeff, laurent1_add_coeff, yInv, yVar,
    laurent1_single_coeff]
  by_cases h : b = -1
  · subst h; simp
  · by_cases h' : b = 1
    · subst h'; simp
    · by_cases h0 : b = 0
      · subst h0; decide
      · have h1 : (-1 : ℤ) ≠ 2 * b + 1 := by omega
        have h2 : (1 : ℤ) ≠ 2 * b + 1 := by omega
        have h3 : (-1 : ℤ) ≠ 2 * b := by omega
        have h4 : (1 : ℤ) ≠ 2 * b := by omega
        have h5 : (-1 : ℤ) ≠ 2 * b - 1 := by omega
        have h6 : (1 : ℤ) ≠ 2 * b - 1 := by omega
        have h7 : (-1 : ℤ) ≠ b := by omega
        have h8 : (1 : ℤ) ≠ b := by omega
        simp [h1, h2, h3, h4, h5, h6, h7, h8]

lemma kiRenorm_fixed_kiTrace : kiRenorm (kiTrace, 0) = (kiTrace, 0) := by
  have h1 : evenPart (kiTrace * (yInv + yVar)) = yInv + yVar := by
    simpa [kiRenorm] using congr_arg Prod.fst kiRenorm_fixed_yInv_yVar
  have h2 : evenPart (kiTrace * 1) = 1 := by
    simpa [kiRenorm] using congr_arg Prod.fst kiRenorm_fixed_one
  refine Prod.ext ?_ (by simp [kiRenorm, evenPart_zero])
  change evenPart (kiTrace * kiTrace + 0) = kiTrace
  rw [add_zero]
  have hsplit : kiTrace * kiTrace = kiTrace * (yInv + yVar) + kiTrace * 1 := by
    unfold kiTrace; ring
  rw [hsplit, evenPart_add, h1, h2]
  unfold kiTrace; ring

lemma kiRenorm_fixed_thermal (γ : Laurent1) (h : isThermalBase γ) :
    kiRenorm (γ, 0) = (γ, 0) := by
  rcases h with rfl | rfl | rfl
  · exact kiRenorm_fixed_one
  · exact kiRenorm_fixed_yInv_yVar
  · exact kiRenorm_fixed_kiTrace

lemma kiLambda_self_coeff_zero (v : Fin 2 → Laurent1) : (kiLambda v v).coeff 0 = 0 := by
  have h_eq : (antipode1 (v 1) * v 0).coeff 0 = (antipode1 (v 0) * v 1).coeff 0 := by
    have := congr_arg (fun f : Laurent1 => f.coeff 0)
      (show antipode1 (antipode1 (v 0) * v 1) = antipode1 (v 1) * v 0 by
        simp [map_mul, antipode1_invol]; ring)
    rw [antipode1_coeff, neg_zero] at this
    exact this.symm
  simp only [kiLambda, laurent1_add_coeff, h_eq, CharTwo.add_self_eq_zero]

lemma kiInit_inv (v : Fin 2 → Laurent1) :
    antipode1 (kiInit v).2 = (kiInit v).2 ∧
    antipode1 (kiInit v).1 = (kiInit v).1 + kiTrace * (kiInit v).2 := by
  constructor
  · exact kiLambda_symm_antipode v v
  · show antipode1 (kiLambda v (kiMatrix.mulVec v)) =
      kiLambda v (kiMatrix.mulVec v) + kiTrace * kiLambda v v
    rw [kiLambda_symm_antipode]
    have h := kiLambda_kiMatrixPow (-1) (kiMatrix.mulVec v) v
    have hinv : kiMatrixPow (-1) = kiMatrixInv := by
      change kiMatrixInv ^ 1 = kiMatrixInv; exact pow_one _
    rw [hinv] at h
    have h1 : kiMatrixInv.mulVec (kiMatrix.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, kiInv_mul_matrix, Matrix.one_mulVec]
    rw [h1] at h
    rw [← h, kiInv_eq_matrix_add_trace, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, kiLambda_add_right, kiLambda_smul_right]

lemma kiRenorm_preserves_inv (p : Laurent1 × Laurent1)
    (hβ : antipode1 p.2 = p.2)
    (hγ : antipode1 p.1 = p.1 + kiTrace * p.2) :
    antipode1 (kiRenorm p).2 = (kiRenorm p).2 ∧
    antipode1 (kiRenorm p).1 = (kiRenorm p).1 + kiTrace * (kiRenorm p).2 := by
  constructor
  · simp only [kiRenorm, ← evenPart_antipode1, hβ]
  · simp only [kiRenorm, ← evenPart_antipode1, map_add, map_mul, antipode1_kiTrace, hγ, hβ]
    have h : kiTrace * (p.1 + kiTrace * p.2) + p.2 =
        (kiTrace * p.1 + p.2) + frob2 kiTrace * p.2 := by
      rw [frob2_kiTrace]; ring
    rw [h, evenPart_add, mul_comm (frob2 kiTrace) p.2, evenPart_mul_frob2]
    ring

lemma kiRenorm_iter_inv (j : ℕ) (v : Fin 2 → Laurent1) :
    antipode1 (kiRenorm^[j] (kiInit v)).2 = (kiRenorm^[j] (kiInit v)).2 ∧
    antipode1 (kiRenorm^[j] (kiInit v)).1 =
      (kiRenorm^[j] (kiInit v)).1 + kiTrace * (kiRenorm^[j] (kiInit v)).2 := by
  induction j with
  | zero => exact kiInit_inv v
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact kiRenorm_preserves_inv _ ih.1 ih.2

lemma kiRenorm_iter_snd_coeff_zero (j : ℕ) (v : Fin 2 → Laurent1) :
    (kiRenorm^[j] (kiInit v)).2.coeff 0 = 0 := by
  induction j with
  | zero => exact kiLambda_self_coeff_zero v
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp [kiRenorm, evenPart_coeff, ih]

/-- Support bound `∀ a, f.coeff a ≠ 0 → |a| ≤ e`. -/
def SuppBound (f : Laurent1) (e : ℕ) : Prop :=
  ∀ a : ℤ, f.coeff a ≠ 0 → a.natAbs ≤ e

lemma suppBound_evenPart {f : Laurent1} {e : ℕ} (h : SuppBound f e) :
    SuppBound (evenPart f) (e / 2) := by
  intro a ha
  rw [evenPart_coeff] at ha
  have h2 := h (2 * a) ha
  omega

lemma suppBound_add {f g : Laurent1} {e₁ e₂ : ℕ} (hf : SuppBound f e₁) (hg : SuppBound g e₂) :
    SuppBound (f + g) (max e₁ e₂) := by
  intro a ha
  rw [laurent1_add_coeff] at ha
  by_cases hfa : f.coeff a = 0
  · rw [hfa, zero_add] at ha
    exact le_trans (hg a ha) (le_max_right _ _)
  · exact le_trans (hf a hfa) (le_max_left _ _)

lemma suppBound_kiTrace_mul {f : Laurent1} {e : ℕ} (hf : SuppBound f e) :
    SuppBound (kiTrace * f) (e + 1) := by
  intro a ha
  rw [kiTrace_mul_coeff] at ha
  by_cases h1 : f.coeff (a + 1) ≠ 0
  · have := hf (a + 1) h1; omega
  · by_cases h2 : f.coeff a ≠ 0
    · have := hf a h2; omega
    · by_cases h3 : f.coeff (a - 1) ≠ 0
      · have := hf (a - 1) h3; omega
      · push Not at h1 h2 h3
        simp [h1, h2, h3] at ha

lemma suppBound_mul_of_mem {p q : Laurent1} {e₁ e₂ : ℕ}
    (hp : SuppBound p e₁) (hq : SuppBound q e₂) :
    SuppBound (p * q) (e₁ + e₂) := by
  intro b hb
  by_contra hlt
  push Not at hlt
  have hsum : p = ∑ x ∈ p.coeff.support, AddMonoidAlgebra.single x (p.coeff x) := by
    apply laurent1_ext; intro a
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases ha : a ∈ p.coeff.support
    · rw [Finset.sum_eq_single a]
      · simp only [laurent1_single_coeff, ↓reduceIte]
      · intro x _ hx; rw [laurent1_single_coeff, ite_eq_right (fun h => hx h)]
      · intro habs; exact absurd ha habs
    · rw [Finsupp.mem_support_iff, not_not] at ha
      rw [ha, Finset.sum_eq_zero]
      intro x hx
      rw [laurent1_single_coeff, ite_eq_right]
      intro heq; subst heq; exact (Finsupp.mem_support_iff.mp hx) ha
  have hzero : (p * q).coeff b = 0 := by
    rw [hsum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro x hx
    rw [laurent1_single_mul_coeff]
    have hx_bound : x.natAbs ≤ e₁ := hp x (Finsupp.mem_support_iff.mp hx)
    have hq_zero : q.coeff (b - x) = 0 := by
      by_contra hq_ne
      have := hq (b - x) hq_ne
      omega
    rw [hq_zero, mul_zero]
  exact hb hzero

lemma suppBound_antipode1 {f : Laurent1} {e : ℕ} (hf : SuppBound f e) :
    SuppBound (antipode1 f) e := by
  intro a ha
  rw [antipode1_coeff] at ha
  simpa using hf (-a) ha

lemma suppBound_shift_mul {f : Laurent1} {s : ℤ} {len : ℕ}
    (hf : ∀ a : ℤ, f.coeff a ≠ 0 → s ≤ a ∧ a < s + (len : ℤ)) :
    SuppBound (AddMonoidAlgebra.single (-s) 1 * f) len := by
  intro a ha
  rw [laurent1_single_one_mul_coeff, sub_neg_eq_add] at ha
  have := hf (a + s) ha
  omega

lemma suppBound_init {v : Fin 2 → Laurent1} {len : ℕ} (hlen : HasLength v len) :
    SuppBound (kiInit v).1 (2 * len + 1) ∧ SuppBound (kiInit v).2 (2 * len) := by
  rcases hlen with ⟨_, s, hs⟩
  have hv0 : ∀ a, (v 0).coeff a ≠ 0 → s ≤ a ∧ a < s + len := by
    intro a ha; apply hs a; exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr ha)
  have hv1 : ∀ a, (v 1).coeff a ≠ 0 → s ≤ a ∧ a < s + len := by
    intro a ha; apply hs a; exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr ha)
  let u : Fin 2 → Laurent1 := fun i => AddMonoidAlgebra.single (-s) 1 * v i
  have hu0 : SuppBound (u 0) len := suppBound_shift_mul hv0
  have hu1 : SuppBound (u 1) len := suppBound_shift_mul hv1
  have hβ_eq : (kiInit v).2 = kiLambda u u := by
    show kiLambda v v = kiLambda u u
    rw [kiLambda_shift]; simp
  have hγ_eq : (kiInit v).1 = kiLambda u (kiMatrix.mulVec u) := by
    show kiLambda v (kiMatrix.mulVec v) = kiLambda u (kiMatrix.mulVec u)
    have hmu : kiMatrix.mulVec u = fun i => AddMonoidAlgebra.single (-s) 1 * (kiMatrix.mulVec v) i := by
      funext i; fin_cases i <;>
        simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, kiMatrix] <;> ring
    rw [hmu, kiLambda_shift]; simp
  constructor
  · rw [hγ_eq]
    have hmu0 : SuppBound ((kiMatrix.mulVec u) 0) (len + 1) := by
      have : (kiMatrix.mulVec u) 0 = u 0 + u 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kiMatrix]
      rw [this]
      intro a ha
      have := suppBound_add hu0 hu1 a ha
      omega
    have hmu1 : SuppBound ((kiMatrix.mulVec u) 1) (len + 1) := by
      have : (kiMatrix.mulVec u) 1 = kiTrace * u 0 + kiTrace * u 1 + u 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kiMatrix]; ring
      rw [this]
      intro a ha
      have h1 := suppBound_kiTrace_mul hu0
      have h2 := suppBound_kiTrace_mul hu1
      have h3 := suppBound_add (suppBound_add h1 h2) hu1 a ha
      omega
    have h_a : SuppBound (antipode1 (u 0) * (kiMatrix.mulVec u) 1) (len + (len + 1)) :=
      suppBound_mul_of_mem (suppBound_antipode1 hu0) hmu1
    have h_b : SuppBound (antipode1 (u 1) * (kiMatrix.mulVec u) 0) (len + (len + 1)) :=
      suppBound_mul_of_mem (suppBound_antipode1 hu1) hmu0
    intro a ha
    have := suppBound_add h_a h_b a ha
    omega
  · rw [hβ_eq]
    have h_a : SuppBound (antipode1 (u 0) * u 1) (len + len) :=
      suppBound_mul_of_mem (suppBound_antipode1 hu0) hu1
    have h_b : SuppBound (antipode1 (u 1) * u 0) (len + len) :=
      suppBound_mul_of_mem (suppBound_antipode1 hu1) hu0
    intro a ha
    have := suppBound_add h_a h_b a ha
    omega

lemma suppBound_zero_eq_zero {f : Laurent1} (hf : SuppBound f 0) (h0 : f.coeff 0 = 0) :
    f = 0 := by
  apply laurent1_ext; intro a
  by_cases ha : a = 0
  · subst ha; exact h0
  · by_contra hne
    have := hf a hne
    omega

lemma suppBound_one_symm_cases {γ : Laurent1} (hγ : SuppBound γ 1)
    (hsym : antipode1 γ = γ) :
    γ = 0 ∨ isThermalBase γ := by
  have hc : γ.coeff (-1) = γ.coeff 1 := by
    have := congr_arg (fun f : Laurent1 => f.coeff (-1)) hsym
    rw [antipode1_coeff, neg_neg] at this
    exact this.symm
  have h01 : ∀ (c : ZMod 2), c = 0 ∨ c = 1 := by decide
  have build : ∀ (c0 c1 : ZMod 2), γ.coeff 0 = c0 → γ.coeff 1 = c1 →
      γ = AddMonoidAlgebra.single (-1) c1 + AddMonoidAlgebra.single 0 c0 + AddMonoidAlgebra.single 1 c1 := by
    intro c0 c1 h0 h1
    apply laurent1_ext; intro a
    rw [laurent1_add_coeff, laurent1_add_coeff, laurent1_single_coeff,
        laurent1_single_coeff, laurent1_single_coeff]
    by_cases hm1 : a = -1
    · subst hm1; simp [hc, h1]
    · by_cases hz : a = 0
      · subst hz; simp [h0]
      · by_cases hp1 : a = 1
        · subst hp1; simp [h1]
        · have hz' : γ.coeff a = 0 := by
            by_contra hne
            have := hγ a hne
            omega
          rw [hz']
          have h_n1 : (-1 : ℤ) ≠ a := by omega
          have h_0 : (0 : ℤ) ≠ a := by omega
          have h_1 : (1 : ℤ) ≠ a := by omega
          simp [h_n1, h_0, h_1]
  rcases h01 (γ.coeff 0) with h0 | h0 <;> rcases h01 (γ.coeff 1) with h1 | h1
  · left; rw [build 0 0 h0 h1]; simp
  · right; right; left; rw [build 0 1 h0 h1]; simp only [AddMonoidAlgebra.single_zero, add_zero]; rfl
  · right; left; rw [build 1 0 h0 h1]; simp only [AddMonoidAlgebra.single_zero, zero_add, add_zero]; rfl
  · right; right; right; rw [build 1 1 h0 h1]; rfl

lemma lem_term :
    ∃ C : ℕ, ∀ (v : Fin 2 → Laurent1) (len : ℕ), HasLength v len →
      ∃ j ≤ C * (Nat.log 2 len + 1),
        kiRenorm^[j] (kiInit v) = (0, 0) ∨
        ((kiRenorm^[j] (kiInit v)).2 = 0 ∧ isThermalBase (kiRenorm^[j] (kiInit v)).1) := by
  refine ⟨4, fun v len hlen => ?_⟩
  have hdiv : ∀ (k e : ℕ), e < 2 ^ k → (Nat.iterate (· / 2) k e) = 0 := by
    intro k
    induction k with
    | zero => intro e he; exact Nat.lt_one_iff.mp he
    | succ k ih =>
      intro e he
      rw [Function.iterate_succ_apply]
      apply ih
      omega
  have hdiv1 : ∀ (k e : ℕ), e ≤ 2 ^ k → (Nat.iterate (fun x => (x + 1) / 2) k e) ≤ 1 := by
    intro k
    induction k with
    | zero => intro e he; exact he
    | succ k ih =>
      intro e he
      rw [Function.iterate_succ_apply]
      apply ih
      omega
  have hinit := suppBound_init hlen
  let k1 := Nat.log 2 (2 * len) + 1
  have hk1_le : k1 ≤ Nat.log 2 len + 2 := by
    have : 2 * len < 2 ^ (Nat.log 2 len + 2) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) len
      have hp : 2 ^ (Nat.log 2 len + 2) = 2 * 2 ^ (Nat.log 2 len + 1) := by ring
      omega
    have := Nat.log_lt_of_lt_pow (by have := hlen.1; omega) this
    omega
  have hβ_bound : ∀ k : ℕ,
      SuppBound (kiRenorm^[k] (kiInit v)).2 (Nat.iterate (· / 2) k (2 * len)) := by
    intro k
    induction k with
    | zero => exact hinit.2
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact suppBound_evenPart ih
  have hβ_zero_k1 : (kiRenorm^[k1] (kiInit v)).2 = 0 := by
    apply suppBound_zero_eq_zero
    · have := hβ_bound k1
      rw [hdiv k1 (2 * len) (Nat.lt_pow_succ_log_self (by norm_num) (2 * len))] at this
      exact this
    · exact kiRenorm_iter_snd_coeff_zero k1 v
  have hγ_bound_k1 : ∀ k : ℕ, SuppBound (kiRenorm^[k] (kiInit v)).1 (2 * len + 1) := by
    intro k
    induction k with
    | zero => exact hinit.1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hβk : SuppBound (kiRenorm^[k] (kiInit v)).2 (2 * len) := by
        intro a ha
        have hb := hβ_bound k a ha
        have hmono : ∀ m x : ℕ, Nat.iterate (· / 2) m x ≤ x := by
          intro m; induction m with
          | zero => intro x; exact le_rfl
          | succ m ihm =>
            intro x; rw [Function.iterate_succ_apply']
            exact le_trans (Nat.div_le_self _ _) (ihm x)
        exact le_trans hb (hmono k (2 * len))
      have hsum := suppBound_add (suppBound_kiTrace_mul ih) hβk
      have hev := suppBound_evenPart hsum
      intro a ha
      have := hev a ha
      omega
  have hβ_zero_after : ∀ m : ℕ, (kiRenorm^[k1 + m] (kiInit v)).2 = 0 := by
    intro m
    induction m with
    | zero => exact hβ_zero_k1
    | succ m ih =>
      rw [show k1 + (m + 1) = (k1 + m) + 1 by omega, Function.iterate_succ_apply']
      simp [kiRenorm, ih, evenPart_zero]
  have hγ_shrink : ∀ m : ℕ,
      SuppBound (kiRenorm^[k1 + m] (kiInit v)).1 (Nat.iterate (fun x => (x + 1) / 2) m (2 * len + 1)) := by
    intro m
    induction m with
    | zero => exact hγ_bound_k1 k1
    | succ m ih =>
      rw [show k1 + (m + 1) = (k1 + m) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
      simp only [kiRenorm, hβ_zero_after m, add_zero]
      exact suppBound_evenPart (suppBound_kiTrace_mul ih)
  let k2 := Nat.log 2 (2 * len + 1) + 1
  have hk2_le : k2 ≤ Nat.log 2 len + 2 := by
    have : 2 * len + 1 < 2 ^ (Nat.log 2 len + 2) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) len
      have hp : 2 ^ (Nat.log 2 len + 2) = 2 * 2 ^ (Nat.log 2 len + 1) := by ring
      omega
    have := Nat.log_lt_of_lt_pow (by omega) this
    omega
  refine ⟨k1 + k2, by omega, ?_⟩
  have hγ1 : SuppBound (kiRenorm^[k1 + k2] (kiInit v)).1 1 := by
    intro a ha
    have := hγ_shrink k2 a ha
    have hle := hdiv1 k2 (2 * len + 1) (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (2 * len + 1)))
    omega
  have hβ0 : (kiRenorm^[k1 + k2] (kiInit v)).2 = 0 := hβ_zero_after k2
  have hsym : antipode1 (kiRenorm^[k1 + k2] (kiInit v)).1 = (kiRenorm^[k1 + k2] (kiInit v)).1 := by
    have h := (kiRenorm_iter_inv (k1 + k2) v).2
    rw [hβ0, mul_zero, add_zero] at h
    exact h
  rcases suppBound_one_symm_cases hγ1 hsym with hz | ht
  · left; exact Prod.ext hz hβ0
  · right; exact ⟨hβ0, ht⟩

/-! ## 6. Anticommuting Rays for the Three Base Pairs (Proposition 4.6) -/

lemma kiCheb_top_coeff (k : ℕ) (hk : 1 ≤ k) :
    (kiCheb (k : ℤ)).coeff ((k : ℤ) - 1) = 1 ∧
    ∀ j : ℤ, (k : ℤ) ≤ j → (kiCheb (k : ℤ)).coeff j = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => omega
    | 1 =>
      constructor
      · simp [kiCheb_one]
      · intro j hj
        simp only [Nat.cast_one, kiCheb_one, laurent1_one_coeff]
        rw [ite_eq_right]; omega
    | m + 2 =>
      have hrec := kiCheb_rec (m : ℤ)
      rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by omega,
          show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega] at hrec
      have ih1 := ih (m + 1) (by omega) (by omega)
      have ih0 : ∀ j : ℤ, (m : ℤ) ≤ j → (kiCheb (m : ℤ)).coeff j = 0 := by
        cases m with
        | zero => intro j _; simp
        | succ m' => exact (ih (m' + 1) (by omega) (by omega)).2
      constructor
      · rw [hrec, laurent1_add_coeff, kiTrace_mul_coeff]
        have htop : (kiCheb ((m + 1 : ℕ) : ℤ)).coeff (m : ℤ) = 1 := by
          simpa using ih1.1
        have hgt1 : (kiCheb ((m + 1 : ℕ) : ℤ)).coeff ((m : ℤ) + 1) = 0 :=
          ih1.2 ((m : ℤ) + 1) (by omega)
        have hgt2 : (kiCheb ((m + 1 : ℕ) : ℤ)).coeff ((m : ℤ) + 1 + 1) = 0 :=
          ih1.2 ((m : ℤ) + 1 + 1) (by omega)
        have h0 : (kiCheb (m : ℤ)).coeff ((m : ℤ) + 1) = 0 :=
          ih0 ((m : ℤ) + 1) (by omega)
        rw [show ((m + 2 : ℕ) : ℤ) - 1 = (m : ℤ) + 1 by omega,
            show (m : ℤ) + 1 - 1 = (m : ℤ) by omega,
            htop, hgt1, hgt2, h0]
        simp
      · intro j hj
        rw [hrec, laurent1_add_coeff, kiTrace_mul_coeff]
        rw [ih1.2 (j + 1) (by omega), ih1.2 j (by omega), ih1.2 (j - 1) (by omega),
            ih0 j (by omega)]
        simp

lemma prop_base_case1 (γ : Laurent1) (hγ : γ = yInv + yVar ∨ γ = kiTrace)
    (n : ℤ) (hn : n ≠ 0) :
    (γ * kiCheb n).coeff n = 1 := by
  have hpos : ∀ m : ℕ, 1 ≤ m → (γ * kiCheb (m : ℤ)).coeff (m : ℤ) = 1 := by
    intro m hm
    have htop := kiCheb_top_coeff m hm
    rcases hγ with rfl | rfl
    · rw [add_mul, laurent1_add_coeff, yInv_mul_coeff, yVar_mul_coeff,
          htop.2 (m + 1) (by omega), htop.1, zero_add]
    · rw [kiTrace_mul_coeff, htop.2 (m + 1) (by omega), htop.2 m le_rfl, htop.1]
      simp
  rcases Int.lt_or_gt_of_ne hn with hlt | hgt
  · have hpos_neg : 1 ≤ (-n).natAbs := by omega
    have hneg_eq : ((-n).natAbs : ℤ) = -n := by omega
    have hsym : antipode1 (γ * kiCheb n) = γ * kiCheb n := by
      rw [map_mul, kiCheb_antipode]
      rcases hγ with rfl | rfl
      · simp [add_comm]
      · simp
    have hc := congr_arg (fun f : Laurent1 => f.coeff (-n)) hsym
    rw [antipode1_coeff, neg_neg] at hc
    rw [hc, ← kiCheb_neg n, ← hneg_eq]
    exact hpos (-n).natAbs hpos_neg
  · have hpos_n : 1 ≤ n.natAbs := by omega
    have hn_eq : (n.natAbs : ℤ) = n := by omega
    rw [← hn_eq]
    exact hpos n.natAbs hpos_n

/-- Balanced base-4 integers: sums `∑ ε_i 4^i` with `ε_i ∈ {-1, 0, 1}`. -/
inductive IsBalancedBase4 : ℤ → Prop
  | zero : IsBalancedBase4 0
  | step (ε : ℤ) (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (m : ℤ) (hm : IsBalancedBase4 m) :
      IsBalancedBase4 (ε + 4 * m)

lemma isBalancedBase4_neg {n : ℤ} (h : IsBalancedBase4 n) : IsBalancedBase4 (-n) := by
  induction h with
  | zero => exact .zero
  | step ε hε m hm ih =>
    have hε' : -ε = -1 ∨ -ε = 0 ∨ -ε = 1 := by rcases hε with rfl | rfl | rfl <;> simp
    rw [show -(ε + 4 * m) = -ε + 4 * (-m) by ring]
    exact .step (-ε) hε' (-m) ih

noncomputable def kiD (k j : ℤ) : ZMod 2 := (kiCheb k).coeff j
noncomputable def kiC (n : ℤ) : ZMod 2 := kiD (2 * n) n
noncomputable def kiE (i : ℤ) : ZMod 2 := kiD (2 * i + 1) i
noncomputable def kiE' (i : ℤ) : ZMod 2 := kiD (2 * i + 1) (i + 1)
noncomputable def kiF (i : ℤ) : ZMod 2 := kiC i + kiE i
noncomputable def kiG (i : ℤ) : ZMod 2 := kiC (i + 1) + kiE' i

lemma kiD_2m_2i (M I : ℤ) : kiD (2 * M) (2 * I) = kiD M I := by
  simp only [kiD, lem_double_even, kiTrace_mul_coeff, frob2_coeff_even]
  rw [show 2 * I - 1 = 2 * (I - 1) + 1 by omega, frob2_coeff_odd, frob2_coeff_odd]
  simp

lemma kiD_2m_2i1 (M I : ℤ) : kiD (2 * M) (2 * I + 1) = kiD M I + kiD M (I + 1) := by
  simp only [kiD, lem_double_even, kiTrace_mul_coeff]
  rw [show 2 * I + 1 + 1 = 2 * (I + 1) by omega,
      show 2 * I + 1 - 1 = 2 * I by omega,
      frob2_coeff_even, frob2_coeff_even, frob2_coeff_odd]
  simp [add_comm]

lemma kiD_2m1_2i1 (M I : ℤ) : kiD (2 * M + 1) (2 * I + 1) = 0 := by
  simp only [kiD]
  rw [show 2 * M + 1 = 2 * (M + 1) - 1 by omega, lem_double_odd, laurent1_add_coeff,
      frob2_coeff_odd, frob2_coeff_odd, add_zero]

lemma kiD_2m1_2i (M I : ℤ) : kiD (2 * M + 1) (2 * I) = kiD (M + 1) I + kiD M I := by
  simp only [kiD]
  rw [show 2 * M + 1 = 2 * (M + 1) - 1 by omega, lem_double_odd, laurent1_add_coeff,
      show M + 1 - 1 = M by omega, frob2_coeff_even, frob2_coeff_even]

lemma kiC_2m (m : ℤ) : kiC (2 * m) = kiC m := by
  simp only [kiC, kiD_2m_2i]

lemma kiC_4i1 (i : ℤ) : kiC (4 * i + 1) = kiF i := by
  unfold kiC kiF kiE
  rw [show 4 * i + 1 = 2 * (2 * i) + 1 by omega, kiD_2m_2i1]
  rw [kiD_2m1_2i (2 * i) i, kiD_2m1_2i1 (2 * i) i, add_zero, add_comm]
  rfl


end CliffordETH
