import ChallengeDefs
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.Polynomial.Basic
import StrongETHCircuits.InvolutionIndex.Part02

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.InvolutionIndex
theorem su2_involution_index (V₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : V₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : V₀.det = 1)
    (L : ℕ) (hL : 4 ≤ L) (hEven : Even L) :
    (∃ A B : QubitOp L,
      A * A = 1 ∧ B * B = 1 ∧
      A * shiftOp L = shiftOp L * A ∧
      B * shiftOp L = shiftOp L * B ∧
      circuitUV L V₀ = A * B) ∧
    2 ^ (L / 2) ≤
      Polynomial.rootMultiplicity 1 (circuitUV L V₀).charpoly +
      Polynomial.rootMultiplicity (-1) (circuitUV L V₀).charpoly := by
  have hLpos : 0 < L := by omega
  obtain ⟨w, hw, hconj, hWtr⟩ := exists_eqPauli_conj V₀ hU hdet
  let σ : Matrix (Fin 2) (Fin 2) ℂ := eqPauli w
  let W : Matrix (Fin 2) (Fin 2) ℂ := V₀ * σ
  have hσ2 : σ * σ = 1 := eqPauli_mul_self hw
  have hW2 : W * W = 1 := by
    calc W * W = V₀ * (σ * V₀ * σ) := by simp only [W, Matrix.mul_assoc]
      _ = V₀ * V₀ᴴ := by rw [hconj]
      _ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hWHerm : Wᴴ = W := by
    calc Wᴴ = σᴴ * V₀ᴴ := Matrix.conjTranspose_mul V₀ σ
      _ = σ * (σ * V₀ * σ) := by rw [eqPauli_conjTranspose, hconj]
      _ = (σ * σ) * V₀ * σ := by simp only [Matrix.mul_assoc]
      _ = W := by rw [hσ2, Matrix.one_mul]
  let A : QubitOp L := tensorPow L W
  let B : QubitOp L := tensorPow L σ * czLayer L
  have hA2 : A * A = 1 := by
    simp only [A, tensorPow_mul, hW2, tensorPow_one]
  have hB2 : B * B = 1 := by
    calc B * B = tensorPow L σ * (czLayer L * tensorPow L σ) * czLayer L := by
          simp only [B, Matrix.mul_assoc]
      _ = tensorPow L σ * (tensorPow L σ * czLayer L) * czLayer L := by
          rw [tensorPow_eqPauli_mul_czLayer hLpos hEven w]
      _ = (tensorPow L σ * tensorPow L σ) * (czLayer L * czLayer L) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [tensorPow_mul, hσ2, tensorPow_one, czLayer_mul_self, Matrix.mul_one]
  have hAS : A * shiftOp L = shiftOp L * A := (shiftOp_mul_tensorPow hLpos W).symm
  have hBS : B * shiftOp L = shiftOp L * B := by
    calc B * shiftOp L = tensorPow L σ * (czLayer L * shiftOp L) := by
          simp only [B, Matrix.mul_assoc]
      _ = tensorPow L σ * (shiftOp L * czLayer L) := by rw [← shiftOp_mul_czLayer hLpos]
      _ = (tensorPow L σ * shiftOp L) * czLayer L := by simp only [Matrix.mul_assoc]
      _ = (shiftOp L * tensorPow L σ) * czLayer L := by rw [← shiftOp_mul_tensorPow hLpos σ]
      _ = shiftOp L * B := by simp only [B, Matrix.mul_assoc]
  have hAB : circuitUV L V₀ = A * B := by
    calc circuitUV L V₀ = tensorPow L (V₀ * (σ * σ)) * czLayer L := by
          rw [hσ2, Matrix.mul_one]; rfl
      _ = tensorPow L (W * σ) * czLayer L := by simp only [W, Matrix.mul_assoc]
      _ = A * B := by rw [← tensorPow_mul]; simp only [A, B, Matrix.mul_assoc]
  refine ⟨⟨A, B, hA2, hB2, hAS, hBS, hAB⟩, ?_⟩
  -- Part 2: 2^{L/2} degeneracy bound.
  obtain ⟨Q, hQ_unit, hW_conj⟩ := exists_unitary_conj_pauliZ W hWHerm hW2 hWtr
  have hQQH : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ_unit
  have hQHQ : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ_unit
  have hA_conj : A = tensorPow L Q * tensorPow L pauliZ * tensorPow L Qᴴ := by
    simp only [A, tensorPow_mul, ← hW_conj]
  let P : QubitOp L := (shiftOp L) ^ (L / 2)
  have hP2 : P * P = 1 := by
    have h2k : L / 2 + L / 2 = L := by obtain ⟨m, rfl⟩ := hEven; omega
    calc P * P = (shiftOp L) ^ (L / 2 + L / 2) := (pow_add _ _ _).symm
      _ = (shiftOp L) ^ L := by rw [h2k]
      _ = 1 := shiftOp_pow_L
  have hA_tr : A.trace = 0 := by
    rw [hA_conj, Matrix.trace_mul_cycle, tensorPow_mul, hQHQ, tensorPow_one, Matrix.one_mul]
    exact trace_tensorPow_pauliZ hLpos
  have hAP_tr : (A * P).trace = (2 : ℂ) ^ (L / 2) := by
    have hQP : P * tensorPow L Q = tensorPow L Q * P := by
      have h1 : Commute (shiftOp L) (tensorPow L Q) := shiftOp_mul_tensorPow hLpos Q
      exact h1.pow_left (L / 2)
    rw [hA_conj]
    calc (tensorPow L Q * tensorPow L pauliZ * tensorPow L Qᴴ * P).trace
        = ((tensorPow L Q * tensorPow L pauliZ) * (tensorPow L Qᴴ * P)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((tensorPow L Qᴴ * P) * (tensorPow L Q * tensorPow L pauliZ)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (tensorPow L Qᴴ * (P * tensorPow L Q) * tensorPow L pauliZ).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((tensorPow L Qᴴ * tensorPow L Q) * P * tensorPow L pauliZ).trace := by
          rw [hQP]; simp only [Matrix.mul_assoc]
      _ = (P * tensorPow L pauliZ).trace := by
          rw [tensorPow_mul, hQHQ, tensorPow_one, Matrix.one_mul]
      _ = (tensorPow L pauliZ * P).trace := Matrix.trace_mul_comm _ _
      _ = (2 : ℂ) ^ (L / 2) := trace_tensorPow_pauliZ_mul_halfShift hLpos hEven
  -- Restrict A, B to the ±1 eigenspaces H_+ and H_- of P.
  let fA : (Config L → ℂ) →ₗ[ℂ] (Config L → ℂ) := Matrix.toLin' A
  let fB : (Config L → ℂ) →ₗ[ℂ] (Config L → ℂ) := Matrix.toLin' B
  let fP : (Config L → ℂ) →ₗ[ℂ] (Config L → ℂ) := Matrix.toLin' P
  have hfA2 : fA.comp fA = LinearMap.id := by simp [fA, ← Matrix.toLin'_mul, hA2]
  have hfB2 : fB.comp fB = LinearMap.id := by simp [fB, ← Matrix.toLin'_mul, hB2]
  have hfP2 : fP.comp fP = LinearMap.id := by simp [fP, ← Matrix.toLin'_mul, hP2]
  have hAP_comm : fA.comp fP = fP.comp fA := by
    have : Commute (shiftOp L) A := hAS.symm
    have hPA : P * A = A * P := this.pow_left (L / 2)
    simp [fA, fP, ← Matrix.toLin'_mul, hPA]
  have hBP_comm : fB.comp fP = fP.comp fB := by
    have : Commute (shiftOp L) B := hBS.symm
    have hPB : P * B = B * P := this.pow_left (L / 2)
    simp [fB, fP, ← Matrix.toLin'_mul, hPB]
  let Hp : Submodule ℂ (Config L → ℂ) := LinearMap.ker (fP - LinearMap.id)
  let Hm : Submodule ℂ (Config L → ℂ) := LinearMap.ker (fP + LinearMap.id)
  have hAp : ∀ x ∈ Hp, fA x ∈ Hp := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply] at hx ⊢
    have hfx : fP x = x := sub_eq_zero.mp hx
    have := LinearMap.congr_fun hAP_comm x
    simp only [LinearMap.comp_apply] at this
    rw [← this, hfx, sub_self]
  have hAm : ∀ x ∈ Hm, fA x ∈ Hm := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hx ⊢
    have hfx : fP x = -x := eq_neg_of_add_eq_zero_left hx
    have := LinearMap.congr_fun hAP_comm x
    simp only [LinearMap.comp_apply] at this
    rw [← this, hfx, map_neg, neg_add_cancel]
  have hBp : ∀ x ∈ Hp, fB x ∈ Hp := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply] at hx ⊢
    have hfx : fP x = x := sub_eq_zero.mp hx
    have := LinearMap.congr_fun hBP_comm x
    simp only [LinearMap.comp_apply] at this
    rw [← this, hfx, sub_self]
  have hBm : ∀ x ∈ Hm, fB x ∈ Hm := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hx ⊢
    have hfx : fP x = -x := eq_neg_of_add_eq_zero_left hx
    have := LinearMap.congr_fun hBP_comm x
    simp only [LinearMap.comp_apply] at this
    rw [← this, hfx, map_neg, neg_add_cancel]
  have hcompl_P : IsCompl Hp Hm := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have h1 : fP x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx1)
      have h2 : fP x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx2)
      have h2x : (2 : ℂ) • x = 0 := by
        rw [two_smul]
        calc x + x = x + (-fP x) := by rw [h2, neg_neg]
          _ = x - x := by rw [h1, sub_eq_add_neg]
          _ = 0 := sub_self x
      exact (smul_eq_zero.mp h2x).resolve_left (by norm_num)
    · rw [codisjoint_iff_le_sup]
      intro x _
      have hxP : fP (fP x) = x := LinearMap.congr_fun hfP2 x
      have hp : (1 / 2 : ℂ) • (x + fP x) ∈ Hp := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add, hxP,
          add_comm, sub_self]
      have hm : (1 / 2 : ℂ) • (x - fP x) ∈ Hm := by
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_sub, hxP]
        rw [show fP x - x = -(x - fP x) by abel, smul_neg, neg_add_cancel]
      have hsum : (1 / 2 : ℂ) • (x + fP x) + (1 / 2 : ℂ) • (x - fP x) = x := by
        rw [← smul_add, show x + fP x + (x - fP x) = (2 : ℂ) • x by rw [two_smul]; abel,
          smul_smul]; norm_num
      rw [← hsum]
      exact Submodule.add_mem_sup hp hm
  let Ap := fA.restrict hAp
  let Am := fA.restrict hAm
  let Bp := fB.restrict hBp
  let Bm := fB.restrict hBm
  have htr_sum : LinearMap.trace ℂ Hp Ap + LinearMap.trace ℂ Hm Am = 0 := by
    rw [← trace_eq_add_of_isCompl fA Hp Hm hcompl_P hAp hAm]
    rw [show LinearMap.trace ℂ (Config L → ℂ) fA = A.trace from Matrix.trace_toLin'_eq A, hA_tr]
  have htr_diff : LinearMap.trace ℂ Hp Ap - LinearMap.trace ℂ Hm Am = (2 : ℂ) ^ (L / 2) := by
    have hAPp : ∀ x ∈ Hp, (fA.comp fP) x ∈ Hp := fun x hx =>
      hAp _ (by rw [show fP x = x from sub_eq_zero.mp (LinearMap.mem_ker.mp hx)]; exact hx)
    have hAPm : ∀ x ∈ Hm, (fA.comp fP) x ∈ Hm := fun x hx =>
      hAm _ (by
        rw [show fP x = -x from eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx)]
        exact Hm.neg_mem hx)
    have hsplit := trace_eq_add_of_isCompl (fA.comp fP) Hp Hm hcompl_P hAPp hAPm
    have heq_p : (fA.comp fP).restrict hAPp = Ap := by
      ext x
      have hx : fP x.1 = x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
      simp [Ap, hx]
    have heq_m : (fA.comp fP).restrict hAPm = -Am := by
      ext x
      have hx : fP x.1 = -x.1 := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp x.2)
      simp [Am, hx, map_neg]
    rw [heq_p, heq_m, map_neg (LinearMap.trace ℂ Hm) Am, ← sub_eq_add_neg] at hsplit
    rw [← hsplit, show fA.comp fP = Matrix.toLin' (A * P) by simp [fA, fP, ← Matrix.toLin'_mul],
      Matrix.trace_toLin'_eq (A * P), hAP_tr]
  have htr_p : LinearMap.trace ℂ Hp Ap = (2 : ℂ) ^ (L / 2) / 2 := by
    linear_combination (htr_sum + htr_diff) / 2
  have htr_m : LinearMap.trace ℂ Hm Am = -((2 : ℂ) ^ (L / 2) / 2) := by
    linear_combination (htr_sum - htr_diff) / 2
  have hAp2 : Ap.comp Ap = LinearMap.id := by ext x; exact congrFun (LinearMap.congr_fun hfA2 x.1) _
  have hBp2 : Bp.comp Bp = LinearMap.id := by ext x; exact congrFun (LinearMap.congr_fun hfB2 x.1) _
  have hAm2 : Am.comp Am = LinearMap.id := by ext x; exact congrFun (LinearMap.congr_fun hfA2 x.1) _
  have hBm2 : Bm.comp Bm = LinearMap.id := by ext x; exact congrFun (LinearMap.congr_fun hfB2 x.1) _
  have hbound_p := norm_trace_le_genEigenspace_pm1 Ap Bp hAp2 hBp2
  have hbound_m := norm_trace_le_genEigenspace_pm1 Am Bm hAm2 hBm2
  have hnorm_p : ‖LinearMap.trace ℂ Hp Ap‖ = (2 : ℝ) ^ (L / 2) / 2 := by
    rw [htr_p, norm_div, norm_pow]; norm_num
  have hnorm_m : ‖LinearMap.trace ℂ Hm Am‖ = (2 : ℝ) ^ (L / 2) / 2 := by
    rw [htr_m, norm_neg, norm_div, norm_pow]; norm_num
  have hsum_bound : (2 : ℝ) ^ (L / 2) ≤
      (Module.finrank ℂ (Module.End.maxGenEigenspace (Ap.comp Bp) 1) +
       Module.finrank ℂ (Module.End.maxGenEigenspace (Am.comp Bm) 1) +
       (Module.finrank ℂ (Module.End.maxGenEigenspace (Ap.comp Bp) (-1)) +
        Module.finrank ℂ (Module.End.maxGenEigenspace (Am.comp Bm) (-1))) : ℝ) := by
    linarith
  -- Relate the sum of finranks on Hp, Hm to rootMultiplicity of charpoly.
  have hfin_le : ∀ μ : ℂ,
      Module.finrank ℂ (Module.End.maxGenEigenspace (Ap.comp Bp) μ) +
      Module.finrank ℂ (Module.End.maxGenEigenspace (Am.comp Bm) μ) ≤
        Polynomial.rootMultiplicity μ (circuitUV L V₀).charpoly := by
    intro μ
    let eP : (Hp × Hm) ≃ₗ[ℂ] (Config L → ℂ) := Submodule.prodEquivOfIsCompl Hp Hm hcompl_P
    let fU : Module.End ℂ (Config L → ℂ) := Matrix.toLin' (circuitUV L V₀)
    have hconj : eP.symm.conj fU = (Ap.comp Bp).prodMap (Am.comp Bm) := by
      apply LinearMap.ext
      intro ⟨x, y⟩
      apply eP.injective
      have hU_eq : fU = fA.comp fB := by simp [fU, fA, fB, hAB, ← Matrix.toLin'_mul]
      have heP : ∀ p : Hp × Hm, eP p = p.1.1 + p.2.1 := fun _ => rfl
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_symm, LinearMap.prodMap_apply, heP, hU_eq,
        LinearMap.coe_restrict_apply, Ap, Am, Bp, Bm]
      have happ : eP (eP.symm (fA (fB (x.1 + y.1)))) = fA (fB x.1) + fA (fB y.1) := by
        rw [eP.apply_symm_apply, map_add, map_add]
      exact happ
    let fp : Module.End ℂ Hp := Ap.comp Bp
    let fm : Module.End ℂ Hm := Am.comp Bm
    have hchar : (circuitUV L V₀).charpoly = fp.charpoly * fm.charpoly := by
      rw [← charpoly_toLin'_eq (circuitUV L V₀), ← LinearEquiv.charpoly_conj eP.symm fU,
        hconj, charpoly_prodMap_eq]
    rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero fp.charpoly_monic.ne_zero
      fm.charpoly_monic.ne_zero)]
    exact add_le_add (finrank_maxGenEigenspace_le_rootMultiplicity fp μ)
      (finrank_maxGenEigenspace_le_rootMultiplicity fm μ)
  have h1 := hfin_le 1
  have h2 := hfin_le (-1)
  have hreal : ((2 ^ (L / 2) : ℕ) : ℝ) ≤
      ((Polynomial.rootMultiplicity 1 (circuitUV L V₀).charpoly +
        Polynomial.rootMultiplicity (-1) (circuitUV L V₀).charpoly : ℕ) : ℝ) := by
    push_cast
    have h1r : (Module.finrank ℂ (Module.End.maxGenEigenspace (Ap.comp Bp) 1) : ℝ) +
        (Module.finrank ℂ (Module.End.maxGenEigenspace (Am.comp Bm) 1) : ℝ) ≤
        (Polynomial.rootMultiplicity 1 (circuitUV L V₀).charpoly : ℝ) := by exact_mod_cast h1
    have h2r : (Module.finrank ℂ (Module.End.maxGenEigenspace (Ap.comp Bp) (-1)) : ℝ) +
        (Module.finrank ℂ (Module.End.maxGenEigenspace (Am.comp Bm) (-1)) : ℝ) ≤
        (Polynomial.rootMultiplicity (-1) (circuitUV L V₀).charpoly : ℝ) := by exact_mod_cast h2
    linarith
  exact_mod_cast hreal

lemma rootMultiplicity_charpoly_smul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {α : ℂ} (hα : α ≠ 0) (μ : ℂ) :
    Polynomial.rootMultiplicity μ M.charpoly ≤
      Polynomial.rootMultiplicity (α * μ) (α • M).charpoly := by
  have hcomp : (M.charpoly).comp (Polynomial.C α⁻¹ * Polynomial.X) =
      Polynomial.C (α⁻¹ ^ Fintype.card n) * (α • M).charpoly := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, Matrix.eval_charpoly, Matrix.eval_charpoly]
    have hmat : Matrix.scalar n (α⁻¹ * x) - M = α⁻¹ • (Matrix.scalar n x - α • M) := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        mul_sub]
      field_simp [hα]
    rw [hmat, Matrix.det_smul]
  have hdvd : (Polynomial.X - Polynomial.C μ) ^ Polynomial.rootMultiplicity μ M.charpoly ∣
      M.charpoly := Polynomial.pow_rootMultiplicity_dvd _ _
  obtain ⟨q, hq⟩ := hdvd
  have hsub : (Polynomial.X - Polynomial.C (α * μ)) ^ Polynomial.rootMultiplicity μ M.charpoly ∣
      (α • M).charpoly := by
    refine ⟨Polynomial.C (α ^ Fintype.card n * α⁻¹ ^ Polynomial.rootMultiplicity μ M.charpoly) *
        q.comp (Polynomial.C α⁻¹ * Polynomial.X), ?_⟩
    have h1 := congrArg (fun p : Polynomial ℂ => p.comp (Polynomial.C α⁻¹ * Polynomial.X)) hq
    rw [hcomp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp] at h1
    have hlin : Polynomial.C α⁻¹ * Polynomial.X - Polynomial.C μ =
        Polynomial.C α⁻¹ * (Polynomial.X - Polynomial.C (α * μ)) := by
      rw [mul_sub, ← Polynomial.C_mul, inv_mul_cancel_left₀ hα]
    rw [hlin, mul_pow] at h1
    have h2 := congrArg (fun p : Polynomial ℂ => Polynomial.C (α ^ Fintype.card n) * p) h1
    simp only [← mul_assoc, ← Polynomial.C_mul] at h2
    have hunit : α ^ Fintype.card n * α⁻¹ ^ Fintype.card n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hα, one_pow]
    rw [hunit, Polynomial.C_1, one_mul] at h2
    rw [h2, ← Polynomial.C_pow]
    rw [show Polynomial.C (α ^ Fintype.card n * α⁻¹ ^ Polynomial.rootMultiplicity μ M.charpoly) =
        Polynomial.C (α ^ Fintype.card n) *
        Polynomial.C (α⁻¹ ^ Polynomial.rootMultiplicity μ M.charpoly) from map_mul _ _ _]
    ring
  have hne : (α • M).charpoly ≠ 0 := (Matrix.charpoly_monic (α • M)).ne_zero
  exact (Polynomial.le_rootMultiplicity_iff hne).mpr hsub

/-- **Corrected `U(2)` statement of `main_theorem_cz_failure` part (2) (Paper I Theorem `thm:index`).**
In `comparator/Challenge.lean`, conjunct (1) omitted `V.det = 1` (disproved in
`main1_part2_false_as_stated`). For general `V ∈ U(2)`, the factorization acquires the global phase
`V.det ^ (L / 2)`, and the combined root multiplicity of `± V.det ^ (L / 2)` is at least `2 ^ (L / 2)`. -/
theorem main1_part2_involution_index_corrected (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (L : ℕ) (hL : 4 ≤ L) (hEven : Even L) :
    (∃ A B : QubitOp L,
        A * A = 1 ∧ B * B = 1 ∧
        A * shiftOp L = shiftOp L * A ∧
        B * shiftOp L = shiftOp L * B ∧
        circuitUV L V = (V.det ^ (L / 2)) • (A * B)) ∧
    2 ^ (L / 2) ≤
      Polynomial.rootMultiplicity (V.det ^ (L / 2)) (circuitUV L V).charpoly +
      Polynomial.rootMultiplicity (-(V.det ^ (L / 2))) (circuitUV L V).charpoly := by
  have hdet_ne : V.det ≠ 0 := by
    intro h0
    have hmul : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hdet_norm : star V.det * V.det = 1 := by
    have hmul : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
    exact this
  -- Pick a square root z of V.det in ℂ; since |V.det| = 1, |z| = 1.
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq V.det (by norm_num : 0 < 2)
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0] at hz; simp at hz; exact hdet_ne hz.symm
  have hz_norm : star z * z = 1 := by
    have hnorm_sq : (‖z‖ : ℝ) ^ 2 = 1 := by
      have h1 : ‖z ^ 2‖ = 1 := by
        rw [hz]
        have hns : Complex.normSq V.det = 1 := by
          have := congrArg Complex.re hdet_norm
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re] at this
          exact this
        have : ‖V.det‖ ^ 2 = 1 := by rwa [← Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg V.det]
      simpa [norm_pow] using h1
    have h1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    norm_num
  -- Rescale V₀ = z⁻¹ • V ∈ SU(2).
  let V₀ : Matrix (Fin 2) (Fin 2) ℂ := z⁻¹ • V
  have hV₀_unit : V₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (z⁻¹ • V)ᴴ * (z⁻¹ • V) = 1
    have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, hVV]
    have hinv : star z⁻¹ * z⁻¹ = 1 := by
      have : star z⁻¹ * z⁻¹ = (star z * z)⁻¹ := by
        rw [star_inv₀, mul_inv_rev, mul_comm]
      rw [this, hz_norm, inv_one]
    rw [hinv, one_smul]
  have hV₀_det : V₀.det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    have : (z⁻¹) ^ 2 * V.det = 1 := by
      rw [← hz, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hz_ne)]
    exact this
  have hV_eq : V = z • V₀ := by
    simp [V₀, smul_smul, mul_inv_cancel₀ hz_ne]
  have hU_eq : circuitUV L V = (V.det ^ (L / 2)) • circuitUV L V₀ := by
    have hzL : z ^ L = V.det ^ (L / 2) := by
      have h2k : L = 2 * (L / 2) := by obtain ⟨m, rfl⟩ := hEven; omega
      conv_lhs => rw [h2k]
      rw [pow_mul, hz]
    unfold circuitUV
    conv_lhs => rw [hV_eq]
    rw [tensorPow_smul, Matrix.smul_mul, hzL]
  have hα_ne : V.det ^ (L / 2) ≠ 0 := pow_ne_zero _ hdet_ne
  obtain ⟨⟨A, B, hA2, hB2, hAS, hBS, hAB⟩, hmult⟩ :=
    su2_involution_index V₀ hV₀_unit hV₀_det L hL hEven
  refine ⟨⟨A, B, hA2, hB2, hAS, hBS, by rw [hU_eq, hAB]⟩, ?_⟩
  rw [hU_eq]
  have hm1 := rootMultiplicity_charpoly_smul (circuitUV L V₀) hα_ne 1
  have hm2 := rootMultiplicity_charpoly_smul (circuitUV L V₀) hα_ne (-1)
  simp only [mul_one, mul_neg] at hm1 hm2
  omega

end StrongETHCircuits.InvolutionIndex
