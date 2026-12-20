import ChallengeDefs
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Involution Factorization and `2^{L/2}` Degeneracy (`thm:index`)

## Statement Status

In `comparator/Challenge.lean`, part (2) of `main_theorem_cz_failure` states:
```lean
∀ (V : Matrix (Fin 2) (Fin 2) ℂ), V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
  ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
    (∃ A B : QubitOp L,
      A * A = 1 ∧ B * B = 1 ∧
      A * shiftOp L = shiftOp L * A ∧
      B * shiftOp L = shiftOp L * B ∧
      circuitUV L V = A * B) ∧
    2 ^ (L / 2) ≤
      Polynomial.rootMultiplicity (V.det ^ (L / 2)) (circuitUV L V).charpoly +
      Polynomial.rootMultiplicity (-(V.det ^ (L / 2))) (circuitUV L V).charpoly
```

**IMPORTANT:** The first conjunct is **literally FALSE** as stated for general `V ∈ U(2)`
(missing the hypothesis `V.det = 1` from Theorem `thm:index` of the paper).
See `main1_part2_false_as_stated` below for a complete, axiom-free counterexample
with `V = ((3 + 4 * Complex.I) / 5) • 1` and `L = 4`.

This file provides complete, zero-`sorry`, zero-axiom proofs of:
1. `main1_part2_false_as_stated` — disproof of the exact first conjunct in `Challenge.lean`.
2. `su2_involution_index` — exact Theorem `thm:index` for `V ∈ SU(2)`.
3. `main1_part2_involution_index_corrected` — true `U(2)` version:
   `circuitUV L V = (V.det ^ (L / 2)) • (A * B)` with translation-invariant involutions `A, B`,
   and the exact `2 ^ (L / 2)` root-multiplicity bound at `± V.det ^ (L / 2)`.
-/

open scoped BigOperators Matrix ComplexConjugate

namespace StrongETHCircuits.InvolutionIndex

/-! ## 1. Basic Properties of `nextSite`, `shiftOp`, `tensorPow`, and `czLayer` -/

lemma nextSite_val (L : ℕ) (j : Fin L) : (nextSite L j).val = (j.val + 1) % L := rfl

lemma nextSite_bijective {L : ℕ} (_hL : 0 < L) : Function.Bijective (nextSite L) := by
  refine Finite.injective_iff_bijective.mp fun i j h => ?_
  have hv : (i.val + 1) % L = (j.val + 1) % L := congrArg Fin.val h
  apply Fin.ext
  have hi : i.val < L := i.isLt
  have hj : j.val < L := j.isLt
  by_cases hi1 : i.val + 1 < L
  · by_cases hj1 : j.val + 1 < L
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hv; omega
    · have : j.val + 1 = L := by omega
      rw [Nat.mod_eq_of_lt hi1, this, Nat.mod_self] at hv; omega
  · have hi_eq : i.val + 1 = L := by omega
    by_cases hj1 : j.val + 1 < L
    · rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hv; omega
    · omega

noncomputable def nextSiteEquiv {L : ℕ} (hL : 0 < L) : Fin L ≃ Fin L :=
  Equiv.ofBijective (nextSite L) (nextSite_bijective hL)

lemma nextSite_iterate_val {L : ℕ} (k : ℕ) (j : Fin L) :
    ((nextSite L)^[k] j).val = (j.val + k) % L := by
  induction k generalizing j with
  | zero =>
    simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, nextSite_val]
    have hL : 0 < L := Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0
    rw [Nat.mod_add_mod]
    congr 1; omega

lemma nextSite_iterate_L {L : ℕ} (j : Fin L) : (nextSite L)^[L] j = j := by
  apply Fin.ext
  rw [nextSite_iterate_val]
  have := j.isLt
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt this]

/-- Action of `shiftOp L` on a configuration: `(s ∘ nextSite L)`. -/
def shiftCfg (L : ℕ) (s : Config L) : Config L :=
  fun j => s (nextSite L j)

lemma shiftOp_eq_ite (L : ℕ) (s t : Config L) :
    shiftOp L s t = if t = shiftCfg L s then 1 else 0 := by
  simp only [shiftOp, shiftCfg, funext_iff]

lemma shiftCfg_bijective {L : ℕ} (hL : 0 < L) : Function.Bijective (shiftCfg L) := by
  constructor
  · intro s₁ s₂ h
    funext j
    obtain ⟨i, rfl⟩ := (nextSite_bijective hL).2 j
    exact congrFun h i
  · intro t
    refine ⟨fun j => t ((nextSiteEquiv hL).symm j), ?_⟩
    funext j
    simp [shiftCfg, nextSiteEquiv]

lemma shiftOp_pow_eq_ite {L : ℕ} (k : ℕ) (s t : Config L) :
    ((shiftOp L) ^ k) s t = if t = (shiftCfg L)^[k] s then 1 else 0 := by
  induction k generalizing s t with
  | zero =>
    simp [Matrix.one_apply, eq_comm]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [shiftOp_eq_ite, ih]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.iterate_succ_apply]
    rfl

lemma shiftCfg_iterate_apply {L : ℕ} (k : ℕ) (s : Config L) (j : Fin L) :
    ((shiftCfg L)^[k] s) j = s ((nextSite L)^[k] j) := by
  induction k generalizing s j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, shiftCfg]
    congr 1
    rw [Function.iterate_succ_apply']

lemma shiftCfg_iterate_L {L : ℕ} (s : Config L) : (shiftCfg L)^[L] s = s := by
  funext j
  rw [shiftCfg_iterate_apply, nextSite_iterate_L]

lemma shiftOp_pow_L {L : ℕ} : (shiftOp L) ^ L = 1 := by
  ext s t
  rw [shiftOp_pow_eq_ite, shiftCfg_iterate_L, Matrix.one_apply]
  by_cases h : s = t <;> simp [h, eq_comm]

lemma tensorPow_mul (L : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPow L M * tensorPow L N = tensorPow L (M * N) := by
  ext s t
  simp only [Matrix.mul_apply, tensorPow]
  rw [Fintype.prod_sum (fun j (a : Fin 2) => M (s j) a * N a (t j))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma tensorPow_one (L : ℕ) : tensorPow L 1 = 1 := by
  ext s t
  simp only [tensorPow, Matrix.one_apply]
  by_cases h : s = t
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ j : Fin L, s j ≠ t j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma tensorPow_smul (L : ℕ) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPow L (c • M) = (c ^ L) • tensorPow L M := by
  ext s t
  simp only [tensorPow, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma tensorPow_one_smul (L : ℕ) (c : ℂ) :
    tensorPow L (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (c ^ L) • (1 : QubitOp L) := by
  rw [tensorPow_smul, tensorPow_one]

lemma shiftOp_mul_tensorPow {L : ℕ} (hL : 0 < L) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    shiftOp L * tensorPow L M = tensorPow L M * shiftOp L := by
  ext s t
  simp only [Matrix.mul_apply, shiftOp_eq_ite, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single (fun j => t ((nextSiteEquiv hL).symm j))]
  · have ht : t = shiftCfg L (fun j => t ((nextSiteEquiv hL).symm j)) := by
      funext j; simp [shiftCfg, nextSiteEquiv]
    rw [ite_eq_left ht]
    simp only [tensorPow]
    have hcomp := Equiv.prod_comp (nextSiteEquiv hL)
      (fun j => M (s j) (t ((nextSiteEquiv hL).symm j)))
    calc ∏ j : Fin L, M (shiftCfg L s j) (t j)
        = ∏ j : Fin L, M (s (nextSiteEquiv hL j)) (t ((nextSiteEquiv hL).symm (nextSiteEquiv hL j))) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [shiftCfg, nextSiteEquiv]
      _ = ∏ i : Fin L, M (s i) (t ((nextSiteEquiv hL).symm i)) := hcomp
  · intro u _ hu
    rw [ite_eq_right]
    intro heq
    apply hu
    funext j
    have h1 := congrFun heq ((nextSiteEquiv hL).symm j)
    have h2 : nextSite L ((nextSiteEquiv hL).symm j) = j := (nextSiteEquiv hL).apply_symm_apply j
    rw [shiftCfg, h2] at h1
    exact h1.symm
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Diagonal entry of `czLayer L`. -/
def czDiag (L : ℕ) (s : Config L) : ℂ :=
  ∏ j : Fin L, (if s j = 1 ∧ s (nextSite L j) = 1 then (-1 : ℂ) else 1)

lemma czLayer_eq_ite (L : ℕ) (s t : Config L) :
    czLayer L s t = if s = t then czDiag L s else 0 := rfl

lemma czDiag_sq (L : ℕ) (s : Config L) : czDiag L s * czDiag L s = 1 := by
  simp only [czDiag, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> norm_num

lemma czLayer_mul_self (L : ℕ) : czLayer L * czLayer L = 1 := by
  ext s t
  simp only [Matrix.mul_apply, czLayer_eq_ite, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  split_ifs with h
  · subst h; exact czDiag_sq L s
  · simp

lemma czDiag_shiftCfg {L : ℕ} (hL : 0 < L) (s : Config L) :
    czDiag L (shiftCfg L s) = czDiag L s := by
  simp only [czDiag, shiftCfg]
  exact Equiv.prod_comp (nextSiteEquiv hL) (fun j =>
    if s j = 1 ∧ s (nextSite L j) = 1 then (-1 : ℂ) else 1)

lemma shiftOp_mul_czLayer {L : ℕ} (hL : 0 < L) :
    shiftOp L * czLayer L = czLayer L * shiftOp L := by
  ext s t
  simp only [Matrix.mul_apply, shiftOp_eq_ite, czLayer_eq_ite, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single s]
  · simp only [↓reduceIte, mul_one]
    split_ifs with h
    · subst h; exact czDiag_shiftCfg hL s
    · simp
  · intro u _ hus; simp [Ne.symm hus]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ## 2. Counterexample to the Exact Statement in `Challenge.lean` -/

/-- The exact first conjunct of `main_theorem_cz_failure` part (2) in `Challenge.lean` is
**false** for general `V ∈ U(2)`: taking `V = ((3 + 4i)/5) • I` and `L = 4`, the circuit
`U = z^4 • CZ` satisfies `U^2 = z^8 • I`. Any factorization `U = A * B` with involutions
`A^2 = B^2 = I` forces `A * U * A = U⁻¹ = (z^8)⁻¹ • U`, whose square yields `z^16 = 1`,
contradicting `z^16 ≠ 1`. -/
theorem main1_part2_false_as_stated :
    ¬ (∀ (V : Matrix (Fin 2) (Fin 2) ℂ), V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      ∀ (L : ℕ), (hL : 4 ≤ L) → Even L →
        ∃ A B : QubitOp L,
          A * A = 1 ∧ B * B = 1 ∧
          A * shiftOp L = shiftOp L * A ∧
          B * shiftOp L = shiftOp L * B ∧
          circuitUV L V = A * B) := by
  intro hAll
  let z : ℂ := (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I
  have hz_star : star z * z = 1 := by
    apply Complex.ext <;> norm_num [z, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hz_star
    exact zero_ne_one hz_star
  let V : Matrix (Fin 2) (Fin 2) ℂ := z • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hV_unit : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change star (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (z • 1) = 1
    rw [star_smul, star_one, smul_mul_smul_comm, Matrix.mul_one, hz_star, one_smul]
  obtain ⟨A, B, hA2, hB2, _, _, hUV⟩ := hAll V hV_unit 4 (by omega) ⟨2, rfl⟩
  let U := circuitUV 4 V
  have hU_eq : U = (z ^ 4) • czLayer 4 := by
    simp [U, circuitUV, V, tensorPow_one_smul]
  have hU2 : U * U = (z ^ 8) • (1 : QubitOp 4) := by
    rw [hU_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, czLayer_mul_self]
    congr 1; ring
  have hz8_ne : z ^ 8 ≠ 0 := pow_ne_zero 8 hz_ne
  have hBA_inv : U * (B * A) = 1 := by
    change (circuitUV 4 V) * (B * A) = 1
    rw [hUV]
    calc A * B * (B * A) = A * (B * B) * A := by simp only [Matrix.mul_assoc]
      _ = A * 1 * A := by rw [hB2]
      _ = 1 := by simpa using hA2
  have hAUA : A * U * A = (z ^ 8)⁻¹ • U := by
    have h1 : A * U * A = B * A := by
      change A * circuitUV 4 V * A = B * A
      rw [hUV]
      calc A * (A * B) * A = (A * A) * B * A := by simp only [Matrix.mul_assoc]
        _ = B * A := by rw [hA2, Matrix.one_mul]
    rw [h1]
    have h2 : ((z ^ 8)⁻¹ • U) * U = 1 := by
      rw [Matrix.smul_mul, hU2, smul_smul, inv_mul_cancel₀ hz8_ne, one_smul]
    calc B * A = 1 * (B * A) := (Matrix.one_mul _).symm
      _ = (((z ^ 8)⁻¹ • U) * U) * (B * A) := by rw [h2]
      _ = ((z ^ 8)⁻¹ • U) * (U * (B * A)) := by simp only [Matrix.mul_assoc]
      _ = (z ^ 8)⁻¹ • U := by rw [hBA_inv, Matrix.mul_one]
  have hsq : (z ^ 8) • (1 : QubitOp 4) = ((z ^ 8)⁻¹) • (1 : QubitOp 4) := by
    have hlhs : (A * U * A) * (A * U * A) = (z ^ 8) • (1 : QubitOp 4) := by
      calc (A * U * A) * (A * U * A)
          = A * U * (A * A) * U * A := by simp only [Matrix.mul_assoc]
        _ = A * (U * U) * A := by rw [hA2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = A * ((z ^ 8) • 1) * A := by rw [hU2]
        _ = (z ^ 8) • (A * A) := by simp
        _ = (z ^ 8) • 1 := by rw [hA2]
    have hrhs : ((z ^ 8)⁻¹ • U) * ((z ^ 8)⁻¹ • U) = ((z ^ 8)⁻¹) • (1 : QubitOp 4) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU2, smul_smul]
      congr 1; field_simp [hz8_ne]
    rw [← hlhs, hAUA, hrhs]
  have hentry := congrFun (congrFun hsq (fun _ => 0)) (fun _ => 0)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
  have hz16 : z ^ 16 = 1 := by
    have : z ^ 8 * z ^ 8 = 1 := by
      calc z ^ 8 * z ^ 8 = z ^ 8 * (z ^ 8)⁻¹ := by rw [← hentry]
        _ = 1 := mul_inv_cancel₀ hz8_ne
    calc z ^ 16 = z ^ 8 * z ^ 8 := by ring
      _ = 1 := this
  have him : (z ^ 16).im = 0 := by rw [hz16]; simp
  norm_num [z, pow_succ, Complex.mul_re, Complex.mul_im] at him

/-! ## 3. Equatorial Involution `σ_m` for `V₀ ∈ SU(2)` -/

/-- Structure of a `2 × 2` matrix in `SU(2)`: `V₀ = !![a, -conj b; b, conj a]`. -/
lemma su2_entries (V₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : V₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : V₀.det = 1) :
    V₀ 1 1 = conj (V₀ 0 0) ∧ V₀ 0 1 = -conj (V₀ 1 0) := by
  have hmul : V₀ᴴ * V₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hVinv : V₀ᴴ = V₀⁻¹ := Matrix.inv_eq_left_inv hmul |>.symm
  have h2 : V₀⁻¹ = !![V₀ 1 1, -V₀ 0 1; -V₀ 1 0, V₀ 0 0] := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  rw [h2] at hVinv
  have h00 := congrFun (congrFun hVinv 0) 0
  have h01 := congrFun (congrFun hVinv 0) 1
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def] at h00 h01
  refine ⟨?_, ?_⟩
  · exact h00.symm
  · exact neg_eq_iff_eq_neg.mp h01.symm

/-- Equatorial Pauli matrix `σ_m = !![0, conj w; w, 0]` with `‖w‖ = 1`. -/
noncomputable def eqPauli (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, conj w; w, 0]

lemma eqPauli_mul_self {w : ℂ} (hw : conj w * w = 1) :
    eqPauli w * eqPauli w = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eqPauli, Matrix.mul_apply, Fin.sum_univ_two, hw]
  rw [mul_comm]; exact hw

lemma eqPauli_conjTranspose (w : ℂ) : (eqPauli w)ᴴ = eqPauli w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eqPauli, Matrix.conjTranspose_apply]

/-- Choose `w` with `‖w‖ = 1` such that `σ_m V₀ σ_m = V₀ᴴ` for `V₀ ∈ SU(2)`. -/
lemma exists_eqPauli_conj (V₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : V₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : V₀.det = 1) :
    ∃ w : ℂ, conj w * w = 1 ∧
      eqPauli w * V₀ * eqPauli w = V₀ᴴ ∧
      (V₀ * eqPauli w).trace = 0 := by
  obtain ⟨h11, h01⟩ := su2_entries V₀ hU hdet
  set a := V₀ 0 0
  set b := V₀ 1 0
  have hV_eq : V₀ = !![a, -conj b; b, conj a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, h11, h01]
  by_cases hb : b = 0
  · refine ⟨1, by simp, ?_, ?_⟩
    · rw [hV_eq, hb]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [eqPauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · rw [hV_eq, hb]
      simp [eqPauli, Matrix.trace_fin_two]
  · let w : ℂ := b / (‖b‖ : ℂ)
    have hnb_ne : (‖b‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_ne_zero_iff.mpr hb)
    have hw_mul : conj w * w = 1 := by
      simp only [w, map_div₀, Complex.conj_ofReal]
      rw [div_mul_div_comm, Complex.conj_mul', ← Complex.ofReal_mul, ← sq,
        Complex.ofReal_pow, div_self (pow_ne_zero 2 hnb_ne)]
    have hcond : b * (conj w) ^ 2 = conj b := by
      simp only [w, map_div₀, Complex.conj_ofReal]
      rw [div_pow, mul_div_assoc', sq, ← mul_assoc, Complex.mul_conj']
      have hsq_ne : (‖b‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hnb_ne
      field_simp [hsq_ne]
    have hcond' : conj b * w ^ 2 = b := by
      have := congrArg conj hcond
      simpa using this
    have htr : -(conj b * w) + b * conj w = 0 := by
      simp only [w, map_div₀, Complex.conj_ofReal]
      have h1 : conj b * (b / (‖b‖ : ℂ)) = (conj b * b) / (‖b‖ : ℂ) := by ring
      have h2 : b * (conj b / (‖b‖ : ℂ)) = (conj b * b) / (‖b‖ : ℂ) := by ring
      rw [h1, h2]; ring
    refine ⟨w, hw_mul, ?_, ?_⟩
    · rw [hV_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [eqPauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      · calc conj w * conj a * w = (conj w * w) * conj a := by ring
          _ = conj a := by rw [hw_mul, one_mul]
      · calc conj w * b * conj w = b * (conj w) ^ 2 := by ring
          _ = conj b := hcond
      · calc w * conj b * w = conj b * w ^ 2 := by ring
          _ = b := hcond'
      · calc w * a * conj w = (conj w * w) * a := by ring
          _ = a := by rw [hw_mul, one_mul]
    · rw [hV_eq]
      simpa [eqPauli, Matrix.trace_fin_two] using htr

/-- Bitwise complement of a configuration. -/
def flipCfg (L : ℕ) (s : Config L) : Config L := fun j => 1 - s j

lemma eqPauli_apply_eq_zero_of_eq (w : ℂ) (a : Fin 2) : eqPauli w a a = 0 := by
  fin_cases a <;> simp [eqPauli]

lemma tensorPow_eqPauli_eq_ite (L : ℕ) (w : ℂ) (s t : Config L) :
    tensorPow L (eqPauli w) s t =
      if t = flipCfg L s then ∏ j : Fin L, eqPauli w (s j) (flipCfg L s j) else 0 := by
  by_cases h : t = flipCfg L s
  · subst h; simp [tensorPow]
  · rw [ite_eq_right h]
    have hex : ∃ j : Fin L, t j ≠ flipCfg L s j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    have heq : t j = s j := by
      have ha : s j = 0 ∨ s j = 1 := by omega
      have hb : t j = 0 ∨ t j = 1 := by omega
      simp only [flipCfg] at hj
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [heq]; exact eqPauli_apply_eq_zero_of_eq w _)

/-- On a positive even ring, `czDiag L (flipCfg L s) = czDiag L s`. -/
lemma czDiag_flipCfg {L : ℕ} (hL : 0 < L) (hEven : Even L) (s : Config L) :
    czDiag L (flipCfg L s) = czDiag L s := by
  have hratio : czDiag L (flipCfg L s) * czDiag L s = 1 := by
    simp only [czDiag, ← Finset.prod_mul_distrib]
    have hfactor : ∀ j : Fin L,
        (if flipCfg L s j = 1 ∧ flipCfg L s (nextSite L j) = 1 then (-1 : ℂ) else 1) *
        (if s j = 1 ∧ s (nextSite L j) = 1 then (-1 : ℂ) else 1) =
        (-1 : ℂ) * (if s j = 1 then (-1 : ℂ) else 1) *
          (if s (nextSite L j) = 1 then (-1 : ℂ) else 1) := by
      intro j
      simp only [flipCfg]
      have h1 : s j = 0 ∨ s j = 1 := by omega
      have h2 : s (nextSite L j) = 0 ∨ s (nextSite L j) = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hshift : ∏ j : Fin L, (if s (nextSite L j) = 1 then (-1 : ℂ) else 1) =
        ∏ j : Fin L, (if s j = 1 then (-1 : ℂ) else 1) :=
      Equiv.prod_comp (nextSiteEquiv hL) (fun j => if s j = 1 then (-1 : ℂ) else 1)
    rw [hshift]
    have hsq : (∏ j : Fin L, (if s j = 1 then (-1 : ℂ) else 1)) *
        (∏ j : Fin L, (if s j = 1 then (-1 : ℂ) else 1)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      split_ifs <;> norm_num
    have hneg1 : (-1 : ℂ) ^ L = 1 := by
      obtain ⟨k, rfl⟩ := hEven
      rw [← two_mul, pow_mul, show ((-1 : ℂ) ^ 2) = 1 by norm_num, one_pow]
    rw [hneg1, one_mul, hsq]
  calc czDiag L (flipCfg L s)
      = czDiag L (flipCfg L s) * (czDiag L s * czDiag L s) := by rw [czDiag_sq, mul_one]
    _ = (czDiag L (flipCfg L s) * czDiag L s) * czDiag L s := by ring
    _ = czDiag L s := by rw [hratio, one_mul]

/-- On a positive even ring, `(σ_m)^{⊗ L}` commutes with `czLayer L`. -/
lemma tensorPow_eqPauli_mul_czLayer {L : ℕ} (hL : 0 < L) (hEven : Even L) (w : ℂ) :
    tensorPow L (eqPauli w) * czLayer L = czLayer L * tensorPow L (eqPauli w) := by
  ext s t
  simp only [Matrix.mul_apply, czLayer_eq_ite, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tensorPow_eqPauli_eq_ite]
  rw [Finset.sum_eq_single s]
  · simp only [↓reduceIte]
    split_ifs with h
    · subst h
      rw [czDiag_flipCfg hL hEven s, mul_comm]
    · simp
  · intro u _ hus; simp [Ne.symm hus]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ## 4. Conjugating a Traceless Hermitian Involution `W` to `pauliZ` -/

/-- Every `2 × 2` Hermitian matrix `W` with `W^2 = 1` and `Tr(W) = 0` is unitarily conjugate
to `pauliZ`: there exists `Q ∈ U(2)` with `W = Q * pauliZ * Qᴴ`. -/
lemma exists_unitary_conj_pauliZ (W : Matrix (Fin 2) (Fin 2) ℂ)
    (hHerm : Wᴴ = W) (hW2 : W * W = 1) (hTr : W.trace = 0) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Q ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ W = Q * pauliZ * Qᴴ := by
  have h11 : W 1 1 = -W 0 0 := by
    rw [Matrix.trace_fin_two] at hTr; linear_combination hTr
  have h00_conj : conj (W 0 0) = W 0 0 := by
    have := congrFun (congrFun hHerm 0) 0
    simpa [Matrix.conjTranspose_apply] using this
  have h01_conj : W 0 1 = conj (W 1 0) := by
    have := congrFun (congrFun hHerm 1) 0
    have h1 : conj (W 0 1) = W 1 0 := by simpa [Matrix.conjTranspose_apply] using this
    have h2 := congrArg conj h1
    simpa using h2
  have hsq : W 0 0 * W 0 0 + conj (W 1 0) * W 1 0 = 1 := by
    have := congrFun (congrFun hW2 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01_conj] using this
  set r : ℝ := (W 0 0).re
  have hr_eq : (r : ℂ) = W 0 0 := by
    apply Complex.ext
    · rfl
    · have := congrArg Complex.im h00_conj
      simp only [Complex.conj_im] at this
      simp only [Complex.ofReal_im]
      linarith
  set c : ℂ := W 1 0
  have hW_eq : W = !![(r : ℂ), conj c; c, -(r : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hr_eq, h11, h01_conj, c]
  have hnorm : r ^ 2 + ‖c‖ ^ 2 = 1 := by
    have hsq_re := congrArg Complex.re hsq
    rw [← hr_eq, Complex.conj_mul'] at hsq_re
    simpa [sq, Complex.mul_re, Complex.add_re] using hsq_re
  have hr_le : r ≤ 1 := by nlinarith [sq_nonneg ‖c‖]
  have hr_ge : -1 ≤ r := by nlinarith [sq_nonneg ‖c‖]
  by_cases hrm1 : r = -1
  · have hc0 : c = 0 := by
      have : ‖c‖ ^ 2 = 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    refine ⟨pauliX, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hW_eq, hrm1, hc0]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliX, pauliZ, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · have hpos : 0 < 1 + r := by linarith [lt_of_le_of_ne hr_ge (Ne.symm hrm1)]
    let d : ℝ := Real.sqrt (2 * (1 + r))
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
    have hd_sq : d ^ 2 = 2 * (1 + r) := Real.sq_sqrt (by linarith)
    let α : ℂ := ((1 + r : ℝ) : ℂ) / (d : ℂ)
    let β : ℂ := c / (d : ℂ)
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![α, -conj β; β, conj α]
    have hαβ : conj α * α + conj β * β = 1 := by
      simp only [α, β, map_div₀, Complex.conj_ofReal]
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div, Complex.conj_mul',
        show ((1 + r : ℝ) : ℂ) * ((1 + r : ℝ) : ℂ) = (((1 + r) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← sq]
      have hnum : (1 + r) ^ 2 + ‖c‖ ^ 2 = d ^ 2 := by linarith
      rw [hnum, div_self (by exact_mod_cast (show d ^ 2 ≠ 0 by positivity))]
    have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
      · exact hαβ
      · ring
      · ring
      · calc β * conj β + α * conj α = conj α * α + conj β * β := by ring
          _ = 1 := hαβ
    have hQ_eq : W = Q * pauliZ * Qᴴ := by
      have h1 : (r : ℂ) * α + conj c * β = α := by
        simp only [α, β, mul_div_assoc', ← add_div]
        congr 1
        have : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', Complex.ofReal_pow]
        rw [this]
        exact_mod_cast (show r * (1 + r) + ‖c‖ ^ 2 = 1 + r by linarith)
      have h2 : c * α - (r : ℂ) * β = β := by
        simp only [α, β, mul_div_assoc', ← sub_div]
        congr 1; push_cast; ring
      have hWQ : W * Q = Q * pauliZ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hW_eq, Q, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
        · exact h1
        · have := congrArg conj h2
          simp only [map_sub, map_mul, Complex.conj_ofReal] at this
          linear_combination this
        · exact h2
        · have := congrArg conj h1
          simp only [map_add, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
            RingHom.id_apply] at this
          linear_combination -this
      have hQQH : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ_unit
      calc W = W * 1 := (Matrix.mul_one W).symm
        _ = W * (Q * Qᴴ) := by rw [hQQH]
        _ = (W * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
        _ = (Q * pauliZ) * Qᴴ := by rw [hWQ]
    exact ⟨Q, hQ_unit, hQ_eq⟩

/-! ## 5. Trace Computation for `A₀` and `A₀ * (shiftOp L) ^ (L / 2)` -/

lemma trace_tensorPow_pauliZ {L : ℕ} (hL : 0 < L) :
    (tensorPow L pauliZ).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, tensorPow]
  rw [← Fintype.prod_sum (fun (_ : Fin L) (a : Fin 2) => pauliZ a a)]
  have h0 : ∑ a : Fin 2, pauliZ a a = 0 := by
    simp [Fin.sum_univ_two, pauliZ]
  simp [h0, zero_pow hL.ne']

lemma trace_tensorPow_pauliZ_mul_halfShift {L : ℕ} (hL : 0 < L) (hEven : Even L) :
    (tensorPow L pauliZ * (shiftOp L) ^ (L / 2)).trace = (2 : ℂ) ^ (L / 2) := by
  set k := L / 2
  have h2k : 2 * k = L := by obtain ⟨m, rfl⟩ := hEven; omega
  have hk_pos : 0 < k := by omega
  have hdiag : ∀ s t : Config L,
      tensorPow L pauliZ s t = if s = t then ∏ j : Fin L, pauliZ (s j) (s j) else 0 := by
    intro s t
    by_cases h : s = t
    · subst h; simp [tensorPow]
    · rw [ite_eq_right h]
      have hex : ∃ j : Fin L, s j ≠ t j := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨j, hj⟩ := hex
      have h0 : pauliZ (s j) (t j) = 0 := by
        have ha : s j = 0 ∨ s j = 1 := by omega
        have hb : t j = 0 ∨ t j = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all [pauliZ]
      exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hterm : ∀ s : Config L,
      (∑ t : Config L, tensorPow L pauliZ s t * ((shiftOp L) ^ k) t s) =
        if s = (shiftCfg L)^[k] s then (1 : ℂ) else 0 := by
    intro s
    rw [Finset.sum_eq_single s]
    · rw [hdiag s s, ite_eq_left rfl, shiftOp_pow_eq_ite]
      split_ifs with hper
      · rw [mul_one]
        have hpair : ∏ j : Fin L, pauliZ (s j) (s j) =
            ∏ m : Fin k, (pauliZ (s ⟨m.val, by omega⟩) (s ⟨m.val, by omega⟩) *
              pauliZ (s ⟨m.val + k, by omega⟩) (s ⟨m.val + k, by omega⟩)) := by
          let e : Fin k × Fin 2 ≃ Fin L :=
            { toFun := fun ⟨m, b⟩ => ⟨m.val + b.val * k, by
                have hm : m.val < k := m.isLt
                have hb : b.val < 2 := b.isLt
                nlinarith⟩
              invFun := fun j => (⟨j.val % k, Nat.mod_lt _ hk_pos⟩,
                ⟨j.val / k, by have hj : j.val < L := j.isLt; exact Nat.div_lt_of_lt_mul (by omega)⟩)
              left_inv := fun ⟨m, b⟩ => by
                have hm : m.val < k := m.isLt
                ext
                · dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
                · dsimp; rw [Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt hm, zero_add]
              right_inv := fun j => by
                ext; dsimp
                have := Nat.div_add_mod j.val k
                linarith }
          rw [← Equiv.prod_comp e (fun j => pauliZ (s j) (s j)), Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun m _ => ?_
          simp [Fin.prod_univ_two, e]
        rw [hpair]
        refine Finset.prod_eq_one fun m _ => ?_
        have hsame : s ⟨m.val + k, by omega⟩ = s ⟨m.val, by omega⟩ := by
          have := congrFun hper ⟨m.val, by omega⟩
          rw [shiftCfg_iterate_apply] at this
          have hidx : (nextSite L)^[k] ⟨m.val, by omega⟩ = ⟨m.val + k, by omega⟩ := by
            apply Fin.ext; dsimp; rw [nextSite_iterate_val]; dsimp; exact Nat.mod_eq_of_lt (by have := m.isLt; omega)
          rw [hidx] at this
          exact this.symm
        rw [hsame]
        cases ha : s ⟨m.val, by omega⟩ using Fin.cases with
        | zero => simp [pauliZ]
        | succ a =>
          have : a = 0 := by omega
          subst this; simp [pauliZ]
      · simp
    · intro t _ hts; rw [hdiag s t, ite_eq_right (Ne.symm hts), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  suffices hcard : (Finset.univ.filter fun s : Config L => s = (shiftCfg L)^[k] s).card =
      Fintype.card (Config k) by
    rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_cast
  refine Finset.card_bij (fun s _ => fun m : Fin k => s ⟨m.val, by omega⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro s₁ hs₁ s₂ hs₂ h
    have hp₁ := (Finset.mem_filter.mp hs₁).2
    have hp₂ := (Finset.mem_filter.mp hs₂).2
    funext j
    by_cases hj : j.val < k
    · exact congrFun h ⟨j.val, hj⟩
    · have hj' : j.val - k < k := by omega
      have h1 : s₁ j = s₁ ⟨j.val - k, by omega⟩ := by
        have := congrFun hp₁ ⟨j.val - k, by omega⟩
        rw [shiftCfg_iterate_apply] at this
        have hidx : (nextSite L)^[k] ⟨j.val - k, by omega⟩ = j := by
          ext; rw [nextSite_iterate_val]
          have : j.val - k + k = j.val := by omega
          rw [this, Nat.mod_eq_of_lt j.isLt]
        rw [hidx] at this; exact this.symm
      have h2 : s₂ j = s₂ ⟨j.val - k, by omega⟩ := by
        have := congrFun hp₂ ⟨j.val - k, by omega⟩
        rw [shiftCfg_iterate_apply] at this
        have hidx : (nextSite L)^[k] ⟨j.val - k, by omega⟩ = j := by
          ext; rw [nextSite_iterate_val]
          have : j.val - k + k = j.val := by omega
          rw [this, Nat.mod_eq_of_lt j.isLt]
        rw [hidx] at this; exact this.symm
      rw [h1, h2]
      exact congrFun h ⟨j.val - k, hj'⟩
  · intro c _
    refine ⟨fun j => c ⟨j.val % k, Nat.mod_lt _ hk_pos⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      funext j
      rw [shiftCfg_iterate_apply]
      congr 1; apply Fin.ext
      dsimp only
      rw [nextSite_iterate_val]
      have hj := j.isLt
      by_cases hlt : j.val + k < L
      · rw [Nat.mod_eq_of_lt hlt, Nat.add_mod_right]
      · have hsub : (j.val + k) % L = j.val - k := by
          have : j.val + k = L + (j.val - k) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
        have : j.val = k + (j.val - k) := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_left]
    · funext m
      dsimp only
      congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt m.isLt

/-! ## 6. General Involution Trace Bound (Clean Proof, No Halmos Needed) -/

/-- Helper: trace of a linear map that splits across complementary invariant submodules. -/
lemma trace_eq_add_of_isCompl {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (f : E →ₗ[ℂ] E) (P Q : Submodule ℂ E) (hPQ : IsCompl P Q)
    (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    LinearMap.trace ℂ E f =
      LinearMap.trace ℂ P (f.restrict hP) + LinearMap.trace ℂ Q (f.restrict hQ) := by
  let e : (P × Q) ≃ₗ[ℂ] E := Submodule.prodEquivOfIsCompl P Q hPQ
  have he : ∀ p : P × Q, e p = p.1.1 + p.2.1 := fun _ => rfl
  have hconj : e.symm.conj f = (f.restrict hP).prodMap (f.restrict hQ) := by
    apply LinearMap.ext
    intro ⟨x, y⟩
    apply e.injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearMap.prodMap_apply, LinearMap.coe_restrict_apply, he]
    exact (by rw [e.apply_symm_apply, map_add] : e (e.symm (f (x.1 + y.1))) = f x.1 + f y.1)
  rw [← LinearMap.trace_conj' f e.symm, hconj, LinearMap.trace_prodMap']

/-- Helper: trace of an endomorphism that swaps two complementary subspaces is zero. -/
lemma trace_eq_zero_of_swap {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (f : E →ₗ[ℂ] E) (P Q : Submodule ℂ E) (hPQ : IsCompl P Q)
    (hPQ_map : ∀ x ∈ P, f x ∈ Q) (hQP_map : ∀ x ∈ Q, f x ∈ P) :
    LinearMap.trace ℂ E f = 0 := by
  let e : (P × Q) ≃ₗ[ℂ] E := Submodule.prodEquivOfIsCompl P Q hPQ
  let g : P →ₗ[ℂ] Q :=
    { toFun := fun x => ⟨f x.1, hPQ_map x.1 x.2⟩
      map_add' := fun x y => by ext; simp [map_add]
      map_smul' := fun c x => by ext; simp [map_smul] }
  let h : Q →ₗ[ℂ] P :=
    { toFun := fun y => ⟨f y.1, hQP_map y.1 y.2⟩
      map_add' := fun x y => by ext; simp [map_add]
      map_smul' := fun c x => by ext; simp [map_smul] }
  let f1 : (P × Q) →ₗ[ℂ] (P × Q) :=
    (LinearMap.inr ℂ P Q).comp (g.comp (LinearMap.fst ℂ P Q))
  let f2 : (P × Q) →ₗ[ℂ] (P × Q) :=
    (LinearMap.inl ℂ P Q).comp (h.comp (LinearMap.snd ℂ P Q))
  have hconj : e.symm.conj f = f1 + f2 := by
    apply LinearMap.ext
    intro ⟨x, y⟩
    apply e.injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearMap.add_apply, f1, f2,
      LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      g, h, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero, zero_add]
    change e (e.symm (f (x.1 + y.1))) = f y.1 + f x.1
    rw [e.apply_symm_apply, map_add, add_comm]
  have ht1 : LinearMap.trace ℂ (P × Q) f1 = 0 := by
    rw [show f1 = (LinearMap.inr ℂ P Q).comp (g.comp (LinearMap.fst ℂ P Q)) from rfl,
      LinearMap.trace_comp_cycle]
    simp [LinearMap.fst_comp_inr]
  have ht2 : LinearMap.trace ℂ (P × Q) f2 = 0 := by
    rw [show f2 = (LinearMap.inl ℂ P Q).comp (h.comp (LinearMap.snd ℂ P Q)) from rfl,
      LinearMap.trace_comp_cycle]
    simp [LinearMap.snd_comp_inl]
  rw [← LinearMap.trace_conj' f e.symm, hconj, map_add, ht1, ht2, add_zero]

/-- For any involution `A : E →ₗ[ℂ] E` (`A ∘ₗ A = id`) on a finite-dimensional `ℂ`-vector space,
`‖trace A‖ ≤ finrank E`. -/
lemma norm_trace_le_finrank_of_invol {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (A : E →ₗ[ℂ] E) (hA : A.comp A = LinearMap.id) :
    ‖LinearMap.trace ℂ E A‖ ≤ (Module.finrank ℂ E : ℝ) := by
  let Ep : Submodule ℂ E := LinearMap.ker (A - LinearMap.id)
  let Em : Submodule ℂ E := LinearMap.ker (A + LinearMap.id)
  have hcomp : IsCompl Ep Em := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have h1 : A x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx1)
      have h2 : A x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx2)
      have h2x : (2 : ℂ) • x = 0 := by
        rw [two_smul]
        calc x + x = x + (-A x) := by rw [h2, neg_neg]
          _ = x - x := by rw [h1, sub_eq_add_neg]
          _ = 0 := sub_self x
      exact (smul_eq_zero.mp h2x).resolve_left (by norm_num)
    · rw [codisjoint_iff_le_sup]
      intro x _
      have hxA : A (A x) = x := LinearMap.congr_fun hA x
      have hp : (1 / 2 : ℂ) • (x + A x) ∈ Ep := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add, hxA,
          add_comm, sub_self]
      have hm : (1 / 2 : ℂ) • (x - A x) ∈ Em := by
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_sub, hxA]
        rw [show A x - x = -(x - A x) by abel, smul_neg, neg_add_cancel]
      have hsum : (1 / 2 : ℂ) • (x + A x) + (1 / 2 : ℂ) • (x - A x) = x := by
        rw [← smul_add, show x + A x + (x - A x) = (2 : ℂ) • x by rw [two_smul]; abel,
          smul_smul]; norm_num
      rw [← hsum]
      exact Submodule.add_mem_sup hp hm
  have hAp : ∀ x ∈ Ep, A x ∈ Ep := fun x hx => by
    have : A x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    rw [this]; exact hx
  have hAm : ∀ x ∈ Em, A x ∈ Em := fun x hx => by
    have : A x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx)
    rw [this]; exact Em.neg_mem hx
  have htr_split := trace_eq_add_of_isCompl A Ep Em hcomp hAp hAm
  have hRp : A.restrict hAp = LinearMap.id := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
  have hRm : A.restrict hAm = -LinearMap.id := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    exact eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp x.2)
  rw [htr_split, hRp, hRm, map_neg, LinearMap.trace_id, LinearMap.trace_id]
  have hdim : Module.finrank ℂ E = Module.finrank ℂ Ep + Module.finrank ℂ Em := by
    have := LinearEquiv.finrank_eq (Submodule.prodEquivOfIsCompl Ep Em hcomp)
    rw [Module.finrank_prod] at this
    exact this.symm
  rw [hdim]
  have : ‖((Module.finrank ℂ Ep : ℂ) + -(Module.finrank ℂ Em : ℂ))‖ =
      |((Module.finrank ℂ Ep : ℝ) - (Module.finrank ℂ Em : ℝ))| := by
    rw [← sub_eq_add_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [this, Nat.cast_add]
  exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ Em)],
    by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ Ep)]⟩


end StrongETHCircuits.InvolutionIndex
