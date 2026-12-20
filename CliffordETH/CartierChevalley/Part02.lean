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
import CliffordETH.CartierChevalley.Part01

namespace CliffordETH
open scoped Matrix
section Bounds
variable {ℓ d m : ℕ}

/-- **Theorems 3.2 & 3.7 + Corollary 3.8 (`exists_isotropic_suborbit`)**:
Every translation-invariant Clifford circuit on `ℤ^d` admits a nonzero local vector `v`
supported in `[0, p)^d` with `p = ℓ^J < ℓ (4e + 2e' + 9)` whose `pℤ^d × pℤ` sub-orbit is
isotropic for `symplecticPairing`. -/
theorem exists_isotropic_suborbit
    {d m ℓ e e' : ℕ}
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
      (∀ i a, a ∈ (v i).coeff.support → ∀ coord : Fin d, 0 ≤ a coord ∧ a coord < (p : ℤ)) ∧
      (∀ (j₁ j₂ : Fin d → ℤ) (k₁ k₂ : ℤ),
        symplecticPairing
          (shiftVec (fun r => (p : ℤ) * j₁ r) ((symplecticPow α.M ((p : ℤ) * k₁)).mulVec v))
          (shiftVec (fun r => (p : ℤ) * j₂ r) ((symplecticPow α.M ((p : ℤ) * k₂)).mulVec v)) = 0) := by
  have hℓ : 2 ≤ ℓ := (Fact.out : Nat.Prime ℓ).two_le
  let n : ℕ := 4 * e + 7
  let target : ℕ := 4 * e + 2 * e' + 8
  let J : ℕ := Nat.log ℓ target + 1
  let p : ℕ := ℓ ^ J
  have hp_pos : 0 < p := pow_pos (by omega) J
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have htarget_lt_p : target < p := Nat.lt_pow_succ_log_self (Fact.out : Nat.Prime ℓ).one_lt target
  have hn_le_p : n ≤ p := by omega
  have hp_bound : p < ℓ * (4 * e + 2 * e' + 9) := by
    have hpow_le : ℓ ^ Nat.log ℓ target ≤ target := Nat.pow_log_le_self ℓ (by omega)
    calc
      p = ℓ ^ Nat.log ℓ target * ℓ := pow_succ ℓ (Nat.log ℓ target)
      _ ≤ target * ℓ := Nat.mul_le_mul_right ℓ hpow_le
      _ = ℓ * target := Nat.mul_comm _ _
      _ < ℓ * (4 * e + 2 * e' + 9) := by
        apply Nat.mul_lt_mul_of_pos_left _ (by omega)
        omega
  -- Variable index type: 2m * n^d variables over ZMod ℓ
  let σ := (Fin m ⊕ Fin m) × (Fin d → Fin n)
  let intVec (a : Fin d → Fin n) : Fin d → ℤ := fun r => ((a r).val : ℤ)
  let vecOf (x : σ → ZMod ℓ) : PauliVec ℓ d m :=
    fun i => ∑ a : Fin d → Fin n, x (i, a) • shiftMonomial (intVec a)
  have hvecOf_inj : ∀ x : σ → ZMod ℓ, vecOf x = 0 → x = 0 := by
    intro x hx
    ext ⟨i, a⟩
    have hcoeff := congr_arg (fun f : LaurentPoly ℓ d => f.coeff (intVec a)) (congr_fun hx i)
    simp only [vecOf] at hcoeff
    rw [laurent_coeff_sum] at hcoeff
    have hzero_rhs : ((0 : PauliVec ℓ d m) i).coeff (intVec a) = 0 := rfl
    rw [hzero_rhs] at hcoeff
    rw [Finset.sum_eq_single a] at hcoeff
    · simpa [shiftMonomial, Finsupp.single_apply] using hcoeff
    · intro b _ hba
      have hne : intVec b ≠ intVec a := by
        intro heq
        apply hba
        funext r
        have := congr_fun heq r
        exact Fin.ext (Int.ofNat.inj this)
      simp [shiftMonomial, hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hvecOf_supp : ∀ (x : σ → ZMod ℓ) (i : Fin m ⊕ Fin m) (c : Fin d → ℤ),
      c ∈ (vecOf x i).coeff.support → ∀ r : Fin d, 0 ≤ c r ∧ c r < (n : ℤ) := by
    intro x i c hc r
    by_contra hnot
    have : (vecOf x i).coeff c = 0 := by
      simp only [vecOf]
      rw [laurent_coeff_sum]
      apply Finset.sum_eq_zero
      intro a _
      have hne : intVec a ≠ c := by
        intro heq
        apply hnot
        rw [← heq]
        exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (a r).isLt⟩
      simp [shiftMonomial, hne]
    exact Finsupp.mem_support_iff.mp hc this
  -- Equation index type: 2m * (2e + 1)^d homogeneous quadratic equations
  let ι := Fin (2 * m) × (Fin d → Fin (2 * e + 1))
  let expOf (b : Fin d → Fin (2 * e + 1)) : Fin d → ℤ := fun r => ((b r).val : ℤ) - (e : ℤ)
  let kernelMat (i j : Fin m ⊕ Fin m) : Polynomial (LaurentPoly ℓ d) :=
    (∑ i' : Fin m ⊕ Fin m,
      Polynomial.C (Matrix.J (Fin m) (LaurentPoly ℓ d) i i') * (charPencil α.M).adjugate i' j) *
      (charPencil α.M).det ^ (p - 1)
  let kernelCoeff (i j : Fin m ⊕ Fin m) (a₁ a₂ : Fin d → Fin n)
      (k : Fin (2 * m)) (b : Fin d → Fin (2 * e + 1)) : ZMod ℓ :=
    ((kernelMat i j).coeff (p * k.val)).coeff (fun r => (p : ℤ) * expOf b r + intVec a₁ r - intVec a₂ r)
  let eqPoly : ι → MvPolynomial σ (ZMod ℓ) := fun ⟨k, b⟩ =>
    ∑ i : Fin m ⊕ Fin m, ∑ j : Fin m ⊕ Fin m,
      ∑ a₁ : Fin d → Fin n, ∑ a₂ : Fin d → Fin n,
        MvPolynomial.C (kernelCoeff i j a₁ a₂ k b) * MvPolynomial.X (i, a₁) * MvPolynomial.X (j, a₂)
  have heq_deg : ∀ idx : ι, (eqPoly idx).totalDegree ≤ 2 := by
    intro ⟨k, b⟩
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun a₁ _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun a₂ _ => ?_)
    have hX1 : (MvPolynomial.X (i, a₁) : MvPolynomial σ (ZMod ℓ)).totalDegree ≤ 1 := by
      simp [MvPolynomial.totalDegree_X]
    have hX2 : (MvPolynomial.X (j, a₂) : MvPolynomial σ (ZMod ℓ)).totalDegree ≤ 1 := by
      simp [MvPolynomial.totalDegree_X]
    calc
      (MvPolynomial.C (kernelCoeff i j a₁ a₂ k b) * MvPolynomial.X (i, a₁) *
          MvPolynomial.X (j, a₂)).totalDegree
        ≤ (MvPolynomial.C (kernelCoeff i j a₁ a₂ k b) * MvPolynomial.X (i, a₁)).totalDegree +
            (MvPolynomial.X (j, a₂) : MvPolynomial σ (ZMod ℓ)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ ((MvPolynomial.C (kernelCoeff i j a₁ a₂ k b)).totalDegree +
            (MvPolynomial.X (i, a₁) : MvPolynomial σ (ZMod ℓ)).totalDegree) + 1 := by
          gcongr
          exact MvPolynomial.totalDegree_mul _ _
      _ ≤ (0 + 1) + 1 := by
          gcongr
          simp
      _ = 2 := by norm_num
  have hsum_lt : (∑ idx : ι, (eqPoly idx).totalDegree) < Fintype.card σ := by
    have hcard_ι : Fintype.card ι = 2 * m * (2 * e + 1) ^ d := by
      simp [ι, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
    have hcard_σ : Fintype.card σ = 2 * m * n ^ d := by
      simp [σ, Fintype.card_prod, Fintype.card_sum, Fintype.card_pi, Fintype.card_fin, two_mul]
    calc
      ∑ idx : ι, (eqPoly idx).totalDegree
        ≤ ∑ _idx : ι, 2 := Finset.sum_le_sum fun idx _ => heq_deg idx
      _ = Fintype.card ι * 2 := by simp
      _ = 2 * m * ((2 * e + 1) ^ d * 2) := by rw [hcard_ι]; ring
      _ < 2 * m * n ^ d := by
        apply Nat.mul_lt_mul_of_pos_left _ (by omega)
        have hbase : 2 * (2 * e + 1) < n := by omega
        calc
          (2 * e + 1) ^ d * 2 = 2 * (2 * e + 1) ^ d := Nat.mul_comm _ _
          _ ≤ 2 ^ d * (2 * e + 1) ^ d := by
            apply Nat.mul_le_mul_right
            exact Nat.le_self_pow (by omega) 2
          _ = (2 * (2 * e + 1)) ^ d := (Nat.mul_pow _ _ _).symm
          _ < n ^ d := Nat.pow_lt_pow_left hbase (by omega)
      _ = Fintype.card σ := hcard_σ.symm
  -- Apply Chevalley-Warning
  have hdvd : ℓ ∣ Fintype.card { x : σ → ZMod ℓ // ∀ idx : ι, MvPolynomial.eval x (eqPoly idx) = 0 } :=
    char_dvd_card_solutions_of_fintype_sum_lt ℓ hsum_lt
  have hzero_sol : ∀ idx : ι, MvPolynomial.eval (0 : σ → ZMod ℓ) (eqPoly idx) = 0 := by
    intro ⟨k, b⟩
    simp [eqPoly]
  have hcard_pos : 0 < Fintype.card { x : σ → ZMod ℓ // ∀ idx : ι, MvPolynomial.eval x (eqPoly idx) = 0 } :=
    Fintype.card_pos_iff.mpr ⟨⟨0, hzero_sol⟩⟩
  have hcard_ge_two : 2 ≤ Fintype.card { x : σ → ZMod ℓ // ∀ idx : ι, MvPolynomial.eval x (eqPoly idx) = 0 } :=
    le_trans hℓ (Nat.le_of_dvd hcard_pos hdvd)
  have hne_zero_sol : ∃ x : σ → ZMod ℓ, x ≠ 0 ∧ ∀ idx : ι, MvPolynomial.eval x (eqPoly idx) = 0 := by
    have : Nontrivial { x : σ → ZMod ℓ // ∀ idx : ι, MvPolynomial.eval x (eqPoly idx) = 0 } :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (⟨0, hzero_sol⟩ : { x : σ → ZMod ℓ // ∀ idx : ι, MvPolynomial.eval x (eqPoly idx) = 0 })
    exact ⟨x, fun h => hne (Subtype.ext h), hx⟩
  obtain ⟨x, hx_ne, hx_sol⟩ := hne_zero_sol
  let v : PauliVec ℓ d m := vecOf x
  have hv_ne : v ≠ 0 := fun h => hx_ne (hvecOf_inj x h)
  -- Show eval x (eqPoly (k, b)) = ((cartierOp J (qPoly α.M p v)).coeff k.val).coeff (expOf b)
  have heval_eq : ∀ (k : Fin (2 * m)) (b : Fin d → Fin (2 * e + 1)),
      ((cartierOp J (qPoly α.M p v)).coeff k.val).coeff (expOf b) =
        MvPolynomial.eval x (eqPoly (k, b)) := by
    intro k b
    rw [cartierOp_coeff J (qPoly α.M p v) k.val, cartierCoeff_apply p hp_ne]
    have hQ_expand : qPoly α.M p v =
        ∑ i : Fin m ⊕ Fin m, ∑ j : Fin m ⊕ Fin m,
          Polynomial.C (antipode (v i)) * kernelMat i j * Polynomial.C (v j) := by
      simp only [qPoly, numPoly, kernelMat, Finset.sum_mul, Finset.mul_sum, map_mul]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i' _
      ring
    rw [hQ_expand]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
    rw [laurent_coeff_sum]
    simp only [eqPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    apply Finset.sum_congr rfl; intro i _
    rw [laurent_coeff_sum]
    apply Finset.sum_congr rfl; intro j _
    have hcoef_smul : ∀ (c : ZMod ℓ) (g : LaurentPoly ℓ d) (idx : Fin d → ℤ),
        (c • g).coeff idx = c * g.coeff idx := fun _ _ _ => rfl
    have hantipode_smul : ∀ (c : ZMod ℓ) (g : LaurentPoly ℓ d),
        antipode (c • g) = c • antipode g := fun c g => by
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro idx
      simp [antipode_apply_coeff]
    simp only [v, vecOf, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, laurent_coeff_sum]
    apply Finset.sum_congr rfl; intro a₁ _
    rw [laurent_coeff_sum]
    apply Finset.sum_congr rfl; intro a₂ _
    rw [hantipode_smul, antipode_shiftMonomial, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      hcoef_smul, hcoef_smul, mul_shiftMonomial_coeff, shiftMonomial_mul_coeff]
    have harg : (fun r => (p : ℤ) * expOf b r) - intVec a₂ - (-intVec a₁) =
        (fun r => (p : ℤ) * expOf b r + intVec a₁ r - intVec a₂ r) := by
      funext r; simp [sub_neg_eq_add]; ring
    rw [harg]
    change x (i, a₁) * (x (j, a₂) * kernelCoeff i j a₁ a₂ k b) =
      kernelCoeff i j a₁ a₂ k b * x (i, a₁) * x (j, a₂)
    ring
  -- Show cartierOp J (qPoly α.M p v) = 0
  have hQ_zero : cartierOp J (qPoly α.M p v) = 0 := by
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < 2 * m
    · apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro c
      change ((cartierOp J (qPoly α.M p v)).coeff k).coeff c = 0
      by_cases hc : ∀ r : Fin d, (c r).natAbs ≤ e
      · let b : Fin d → Fin (2 * e + 1) := fun r =>
          ⟨(c r + (e : ℤ)).toNat, by
            have h1 := hc r
            omega⟩
        have hb : expOf b = c := by
          ext r
          have h1 := hc r
          simp only [expOf, b]
          omega
        rw [← hb, heval_eq ⟨k, hk⟩ b, hx_sol (⟨k, hk⟩, b)]
      · push Not at hc
        obtain ⟨r, hr⟩ := hc
        rw [cartierOp_coeff J (qPoly α.M p v) k, cartierCoeff_apply p hp_ne]
        -- Coordinate degree bound on qPoly α.M p v
        have hqdeg : polyCoordDegLE (qPoly α.M p v) ((n - 1) + e' + (p - 1) * e) := by
          intro t
          unfold qPoly
          have hnum_deg : polyCoordDegLE (numPoly α.M v) ((n - 1) + e') := by
            intro s
            unfold numPoly
            simp only [Polynomial.finsetSum_coeff]
            refine coordDegLE_sum fun i _ => coordDegLE_sum fun j _ => coordDegLE_sum fun i' _ => ?_
            rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]
            have hJdeg : coordDegLE (Matrix.J (Fin m) (LaurentPoly ℓ d) i i') 0 := by
              cases i with
              | inl i =>
                cases i' with
                | inl i' => simp [Matrix.J, Matrix.fromBlocks, coordDegLE_zero]
                | inr i' =>
                  by_cases h : i = i'
                  · subst h; simp [Matrix.J, Matrix.fromBlocks, coordDegLE_neg, coordDegLE_one]
                  · simp [Matrix.J, Matrix.fromBlocks, h, coordDegLE_zero]
              | inr i =>
                cases i' with
                | inl i' =>
                  by_cases h : i = i'
                  · subst h; simp [Matrix.J, Matrix.fromBlocks, coordDegLE_one]
                  · simp [Matrix.J, Matrix.fromBlocks, h, coordDegLE_zero]
                | inr i' => simp [Matrix.J, Matrix.fromBlocks, coordDegLE_zero]
            have hv_pair : coordDegLE (antipode (v i) * v j) (n - 1) := by
              intro u hu coord
              by_contra hnot
              have hzero : (antipode (v i) * v j).coeff u = 0 :=
                laurent_mul_coeff_eq_zero_of_not_mem (antipode (v i)) (v j) u
                  fun a₁ ha₁ a₂ ha₂ heq => hnot (by
                    have h1 : (-a₁) ∈ (v i).coeff.support := by
                      simpa [Finsupp.mem_support_iff, antipode_apply_coeff] using ha₁
                    have ha₁_b := hvecOf_supp x i (-a₁) h1 coord
                    have ha₂_b := hvecOf_supp x j a₂ ha₂ coord
                    have hval : u coord = a₂ coord - (-a₁) coord := by
                      have := congr_fun heq coord
                      simp only [Pi.add_apply, Pi.neg_apply] at this ⊢
                      omega
                    rw [hval]
                    omega)
              exact Finsupp.mem_support_iff.mp hu hzero
            have hrearr :
                antipode (v i) * Matrix.J (Fin m) (LaurentPoly ℓ d) i i' *
                  ((charPencil α.M).adjugate i' j).coeff s * v j =
                (antipode (v i) * v j) *
                  (Matrix.J (Fin m) (LaurentPoly ℓ d) i i' *
                    ((charPencil α.M).adjugate i' j).coeff s) := by ring
            rw [hrearr]
            refine coordDegLE_mul hv_pair ?_
            simpa using coordDegLE_mul hJdeg (he' i' j s)
          exact polyCoordDegLE_mul hnum_deg (polyCoordDegLE_pow he (p - 1)) t
        by_contra hne
        have hmem := Finsupp.mem_support_iff.mpr hne
        have hbound := hqdeg (p * k) (fun q => (p : ℤ) * c q) hmem r
        have habs : ((p : ℤ) * c r).natAbs = p * (c r).natAbs := by
          simp [Int.natAbs_mul]
        rw [habs] at hbound
        have hcontra : p * (e + 1) ≤ p * (c r).natAbs :=
          Nat.mul_le_mul_left p (by omega)
        have hstrict : (n - 1) + e' + (p - 1) * e < p * (e + 1) := by
          have h1 : (p - 1) * e ≤ p * e := Nat.mul_le_mul_right e (Nat.sub_le p 1)
          have h2 : (n - 1) + e' < p := by omega
          linarith
        omega
    · rw [cartierOp_coeff J (qPoly α.M p v) k]
      have hdeg := qPoly_natDegree_lt hm α.M (Nat.one_le_iff_ne_zero.mpr hp_ne) v
      have hcoeff0 : (qPoly α.M p v).coeff (p * k) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          have : 2 * m * p ≤ p * k := by
            rw [mul_comm p k]
            exact Nat.mul_le_mul_right p (Nat.le_of_not_lt hk)
          omega)
      change cartierCoeff p ((qPoly α.M p v).coeff (p * k)) = 0
      rw [hcoeff0, cartierCoeff_zero]
  -- Deduce full isotropy from Cartier criterion
  have hcart := cartier_criterion α.M J v hQ_zero
  refine ⟨v, J, hv_ne, hp_bound, ?_, ?_⟩
  · intro i a ha coord
    have h := hvecOf_supp x i a ha coord
    exact ⟨h.1, lt_of_lt_of_le h.2 (Int.ofNat_le.mpr hn_le_p)⟩
  · intro j₁ j₂ k₁ k₂
    have hshift :
        symplecticPairing
          (shiftVec (fun r => (p : ℤ) * j₁ r) ((symplecticPow α.M ((p : ℤ) * k₁)).mulVec v))
          (shiftVec (fun r => (p : ℤ) * j₂ r) ((symplecticPow α.M ((p : ℤ) * k₂)).mulVec v)) =
        symplecticPairing
          (shiftVec (fun r => (p : ℤ) * (j₁ r - j₂ r)) v)
          ((symplecticPow α.M ((p : ℤ) * (k₂ - k₁))).mulVec v) := by
      have h1 := symplecticPairing_shiftVec (fun r => -((p : ℤ) * j₂ r))
        (shiftVec (fun r => (p : ℤ) * j₁ r) ((symplecticPow α.M ((p : ℤ) * k₁)).mulVec v))
        (shiftVec (fun r => (p : ℤ) * j₂ r) ((symplecticPow α.M ((p : ℤ) * k₂)).mulVec v))
      rw [← h1, shiftVec_shiftVec, shiftVec_shiftVec]
      have hneg : (fun r => -((p : ℤ) * j₂ r)) + (fun r => (p : ℤ) * j₂ r) = 0 := by
        funext r; simp
      have hsub : (fun r => -((p : ℤ) * j₂ r)) + (fun r => (p : ℤ) * j₁ r) =
          (fun r => (p : ℤ) * (j₁ r - j₂ r)) := by
        funext r
        change -((p : ℤ) * j₂ r) + (p : ℤ) * j₁ r = (p : ℤ) * (j₁ r - j₂ r)
        ring
      rw [hneg, hsub, shiftVec_zero]
      have h2 := symplecticPairing_mulVec
        (isSymplecticLaurent_symplecticPow α.symplectic (-((p : ℤ) * k₁)))
        (shiftVec (fun r => (p : ℤ) * (j₁ r - j₂ r)) ((symplecticPow α.M ((p : ℤ) * k₁)).mulVec v))
        ((symplecticPow α.M ((p : ℤ) * k₂)).mulVec v)
      rw [← h2, shiftVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← symplecticPow_add α.symplectic, ← symplecticPow_add α.symplectic]
      have h0 : -((p : ℤ) * k₁) + (p : ℤ) * k₁ = 0 := by ring
      have hk : -((p : ℤ) * k₁) + (p : ℤ) * k₂ = (p : ℤ) * (k₂ - k₁) := by ring
      rw [h0, hk, symplecticPow_zero, Matrix.one_mulVec]
    rw [hshift]
    by_cases hsign : 0 ≤ k₂ - k₁
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hsign
      rw [hk, show (p : ℤ) * (k : ℤ) = ((p * k : ℕ) : ℤ) by push_cast; rfl, symplecticPow_natCast]
      exact hcart (fun r => j₁ r - j₂ r) k
    · have hsign' : 0 ≤ k₁ - k₂ := by omega
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hsign'
      rw [symplecticPairing_antisymm]
      have hrev :
          symplecticPairing
            ((symplecticPow α.M ((p : ℤ) * (k₂ - k₁))).mulVec v)
            (shiftVec (fun r => (p : ℤ) * (j₁ r - j₂ r)) v) =
          symplecticPairing
            (shiftVec (fun r => (p : ℤ) * (j₂ r - j₁ r)) v)
            ((symplecticPow α.M ((p : ℤ) * (k₁ - k₂))).mulVec v) := by
        have h1 := symplecticPairing_shiftVec (fun r => -((p : ℤ) * (j₁ r - j₂ r)))
          ((symplecticPow α.M ((p : ℤ) * (k₂ - k₁))).mulVec v)
          (shiftVec (fun r => (p : ℤ) * (j₁ r - j₂ r)) v)
        rw [← h1, shiftVec_shiftVec]
        have hneg : (fun r => -((p : ℤ) * (j₁ r - j₂ r))) + (fun r => (p : ℤ) * (j₁ r - j₂ r)) = 0 := by
          funext r; simp
        rw [hneg, shiftVec_zero]
        have h2 := symplecticPairing_mulVec
          (isSymplecticLaurent_symplecticPow α.symplectic ((p : ℤ) * (k₁ - k₂)))
          (shiftVec (fun r => -((p : ℤ) * (j₁ r - j₂ r))) ((symplecticPow α.M ((p : ℤ) * (k₂ - k₁))).mulVec v))
          v
        rw [← h2, shiftVec_mulVec, Matrix.mulVec_mulVec, ← symplecticPow_add α.symplectic]
        have h0 : (p : ℤ) * (k₁ - k₂) + (p : ℤ) * (k₂ - k₁) = 0 := by ring
        rw [h0, symplecticPow_zero, Matrix.one_mulVec]
        have hsub : (fun r => -((p : ℤ) * (j₁ r - j₂ r))) = (fun r => (p : ℤ) * (j₂ r - j₁ r)) := by
          funext r; ring
        rw [hsub]
      rw [hrev, hk, show (p : ℤ) * (k : ℤ) = ((p * k : ℕ) : ℤ) by push_cast; rfl,
        symplecticPow_natCast, hcart (fun r => j₂ r - j₁ r) k, neg_zero]

/-! ## 4. Bounded Anticommuting Cliques (`main_nogo` Part (3)) -/

/-- For qubits (`ℓ = 2`), an isotropic `pℤ^d × pℤ` sub-orbit bounds the size of any
pairwise anticommuting clique in the temporal orbit by `p`. -/
theorem bounded_anticommuting_cliques
    {d m ℓ : ℕ}
    (hℓ : ℓ = 2)
    (α : CliffordCircuit ℓ d m)
    (v : PauliVec ℓ d m)
    (p : ℕ)
    (hp : 0 < p)
    (hiso : ∀ (j₁ j₂ : Fin d → ℤ) (k₁ k₂ : ℤ),
      symplecticPairing
        (shiftVec (fun r => (p : ℤ) * j₁ r) ((symplecticPow α.M ((p : ℤ) * k₁)).mulVec v))
        (shiftVec (fun r => (p : ℤ) * j₂ r) ((symplecticPow α.M ((p : ℤ) * k₂)).mulVec v)) = 0)
    (S : Finset ℤ)
    (hclique : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ →
      symplecticPairing
        ((symplecticPow α.M t₁).mulVec v)
        ((symplecticPow α.M t₂).mulVec v) = 1) :
    S.card ≤ p := by
  have : NeZero p := ⟨hp.ne'⟩
  let f : ℤ → ZMod p := fun t => (t : ZMod p)
  have hinj : Set.InjOn f (S : Set ℤ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    have hanti := hclique t₁ ht₁ t₂ ht₂ hne
    have hdvd : (p : ℤ) ∣ (t₂ - t₁) := by
      have h0 : ((t₂ - t₁ : ℤ) : ZMod p) = 0 := by
        push_cast
        exact sub_eq_zero.mpr heq.symm
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (t₂ - t₁) p).mp h0
    obtain ⟨k, hk⟩ := hdvd
    have hcomm : symplecticPairing
        ((symplecticPow α.M t₁).mulVec v)
        ((symplecticPow α.M t₂).mulVec v) = 0 := by
      have h1 := symplecticPairing_mulVec
        (isSymplecticLaurent_symplecticPow α.symplectic (-t₁))
        ((symplecticPow α.M t₁).mulVec v)
        ((symplecticPow α.M t₂).mulVec v)
      rw [← h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← symplecticPow_add α.symplectic, ← symplecticPow_add α.symplectic,
        neg_add_cancel, symplecticPow_zero, Matrix.one_mulVec,
        show -t₁ + t₂ = (p : ℤ) * k by omega]
      have h0 := hiso 0 0 0 k
      simpa [symplecticPow_zero, show (fun _ : Fin d => (0 : ℤ)) = 0 from rfl] using h0
    rw [hcomm] at hanti
    subst hℓ
    exact zero_ne_one hanti
  calc
    S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
    _ = p := ZMod.card p

end Bounds


end CliffordETH
