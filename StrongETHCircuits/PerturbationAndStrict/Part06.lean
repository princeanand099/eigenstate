import ChallengeDefs
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecificLimits.Normed
import StrongETHCircuits.PerturbationAndStrict.Part05

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.Perturbation
section StrictCounterexample
lemma proj1_altProdState_eq_vecMulVec {L : ℕ} (w₁ w₂ : Fin 2 → ℂ) :
    siteLayer L (fun j => if j.val % 2 = 0 then proj1 w₁ else proj1 w₂) =
      Matrix.vecMulVec (altProdState L w₁ w₂) (star (altProdState L w₁ w₂)) := by
  ext s t
  simp only [siteLayer, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
    altProdState, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hp : j.val % 2 = 0
  · simp [hp, proj1]
  · simp [hp, proj1]

lemma charpoly_rank1_unit {α : Type*} [Fintype α] [DecidableEq α]
    {ψ : α → ℂ} (hψ : ∑ s : α, ‖ψ s‖ ^ 2 = 1) (μ₀ : ℂ) :
    (μ₀ • Matrix.vecMulVec ψ (star ψ)).charpoly =
      Polynomial.X ^ (Fintype.card α - 1) * (Polynomial.X - Polynomial.C μ₀) := by
  let A : Matrix α α ℂ := μ₀ • Matrix.vecMulVec ψ (star ψ)
  have hψ_ne : ψ ≠ 0 := by
    intro h0; simp [h0] at hψ
  let K : Submodule ℂ (α → ℂ) :=
    { carrier := {v | ∑ s : α, conj (ψ s) * v s = 0}
      add_mem' := fun {u v} hu hv => by
        change ∑ s : α, conj (ψ s) * (u s + v s) = 0
        change ∑ s : α, conj (ψ s) * u s = 0 at hu
        change ∑ s : α, conj (ψ s) * v s = 0 at hv
        simp only [mul_add, Finset.sum_add_distrib, hu, hv, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {v} hv => by
        change ∑ s : α, conj (ψ s) * (c * v s) = 0
        change ∑ s : α, conj (ψ s) * v s = 0 at hv
        have : ∑ s : α, conj (ψ s) * (c * v s) = c * ∑ s : α, conj (ψ s) * v s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        rw [this, hv, mul_zero] }
  have hcompl : IsCompl (Submodule.span ℂ {ψ}) K := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro v hv1 hv2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv1
      simp only [K, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hv2
      have : ∑ s : α, conj (ψ s) * (c * ψ s) = c * ∑ s : α, ((‖ψ s‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [show conj (ψ s) * (c * ψ s) = c * (ψ s * conj (ψ s)) by ring,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [this, ← Complex.ofReal_sum, hψ] at hv2
      simp at hv2; simp [hv2]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      let c : ℂ := ∑ s : α, conj (ψ s) * v s
      have hv_decomp : v = c • ψ + (v - c • ψ) := by simp
      rw [hv_decomp]
      refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) ?_
      change ∑ s : α, conj (ψ s) * (v s - c * ψ s) = 0
      have : ∑ s : α, conj (ψ s) * (v s - c * ψ s) =
          (∑ s : α, conj (ψ s) * v s) - c * (∑ s : α, ((‖ψ s‖ ^ 2 : ℝ) : ℂ)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun s _ => ?_
        rw [show conj (ψ s) * (c * ψ s) = c * (ψ s * conj (ψ s)) by ring,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [this, ← Complex.ofReal_sum, hψ]; simp [c]
  have hfin_span : Module.finrank ℂ (Submodule.span ℂ {ψ}) = 1 :=
    finrank_span_singleton hψ_ne
  have hfin_total : Module.finrank ℂ (α → ℂ) = Fintype.card α := Module.finrank_pi ℂ
  have hfin_K : Module.finrank ℂ K = Fintype.card α - 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {ψ}) K
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsup
    omega
  let bK : Module.Basis (Fin (Fintype.card α - 1)) ℂ K :=
    Module.finBasisOfFinrankEq ℂ K hfin_K
  let f : Module.End ℂ (α → ℂ) := Matrix.toLin' A
  have hf_ψ : f ψ = μ₀ • ψ := by
    ext s
    simp only [f, Matrix.toLin'_apply, A, Matrix.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
      Pi.smul_apply]
    calc ∑ t : α, (μ₀ * (ψ s * conj (ψ t))) * ψ t
        = μ₀ * (ψ s * ∑ t : α, ((‖ψ t‖ ^ 2 : ℝ) : ℂ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
          rw [mul_assoc μ₀, mul_assoc (ψ s), mul_comm (conj (ψ t)), Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
      _ = μ₀ * ψ s := by rw [← Complex.ofReal_sum, hψ]; simp
  have hf_K : ∀ v ∈ K, f v = 0 := by
    intro v hv
    ext s
    simp only [f, Matrix.toLin'_apply, A, Matrix.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
      Pi.zero_apply]
    have hK_eq : ∑ t : α, conj (ψ t) * v t = 0 := hv
    have : ∑ t : α, (μ₀ * (ψ s * conj (ψ t))) * v t = μ₀ * (ψ s * ∑ t : α, conj (ψ t) * v t) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [this, hK_eq, mul_zero, mul_zero]
  let bSpan : Module.Basis Unit ℂ (Submodule.span ℂ {ψ}) :=
    Module.Basis.singleton Unit ℂ |> fun b =>
      (b.map (LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton ℂ (Submodule.span ℂ {ψ}) ⟨ψ, Submodule.subset_span (Set.mem_singleton ψ)⟩)
        ⟨fun a b hab => by
          have := congrArg Subtype.val hab
          simp only [LinearMap.toSpanSingleton_apply, SetLike.val_smul] at this
          exact smul_left_injective ℂ hψ_ne this,
         fun ⟨v, hv⟩ => by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
          exact ⟨c, rfl⟩⟩))
  let b : Module.Basis (Unit ⊕ Fin (Fintype.card α - 1)) ℂ (α → ℂ) :=
    (bSpan.prod bK).map (Submodule.prodEquivOfIsCompl _ _ hcompl)
  have hb_inl : b (Sum.inl ()) = ψ := by
    simp [b, bSpan, Module.Basis.map_apply, Module.Basis.prod_apply]
    exact one_smul ℂ ψ
  have hb_inr : ∀ j : Fin (Fintype.card α - 1), b (Sum.inr j) = (bK j : α → ℂ) := by
    intro j
    simp [b, Module.Basis.prod_apply]
  let d : Unit ⊕ Fin (Fintype.card α - 1) → ℂ := Sum.elim (fun _ => μ₀) (fun _ => 0)
  have hmat : LinearMap.toMatrix b b f = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    cases j with
    | inl u =>
      cases u
      rw [hb_inl, hf_ψ, map_smul, ← hb_inl, Module.Basis.repr_self]
      cases i with
      | inl u' => cases u'; simp [d]
      | inr k => simp [d]
    | inr k =>
      rw [hb_inr k, hf_K _ (bK k).2, map_zero]
      simp [d]
      cases i with
      | inl u => simp
      | inr k' => simp
  have hcp_eq : A.charpoly = (LinearMap.toMatrix b b f).charpoly := by
    rw [LinearMap.charpoly_toMatrix f b, Matrix.charpoly_toLin']
  rw [hcp_eq, hmat, Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  simp [d, Finset.prod_const, mul_comm]

lemma rootMultiplicity_eq_one_of_deriv_ne_zero {p : Polynomial ℂ} {lam : ℂ}
    (hroot : p.eval lam = 0) (hderiv : p.derivative.eval lam ≠ 0) :
    Polynomial.rootMultiplicity lam p = 1 := by
  have hp_ne : p ≠ 0 := by
    intro h0; simp [h0] at hderiv
  have hge : 1 ≤ Polynomial.rootMultiplicity lam p :=
    (Polynomial.le_rootMultiplicity_iff hp_ne).mpr (by simpa using Polynomial.dvd_iff_isRoot.mpr hroot)
  have hle : Polynomial.rootMultiplicity lam p ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hdvd : (Polynomial.X - Polynomial.C lam) ^ 2 ∣ p :=
      (Polynomial.le_rootMultiplicity_iff hp_ne).mp (by omega)
    obtain ⟨q, hq⟩ := hdvd
    have hdp : p.derivative =
        2 * (Polynomial.X - Polynomial.C lam) * q +
          (Polynomial.X - Polynomial.C lam) ^ 2 * q.derivative := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        sub_zero, mul_one, Nat.cast_ofNat, Polynomial.C_ofNat]
      ring
    have : p.derivative.eval lam = 0 := by
      rw [hdp]; simp
    exact hderiv this
  omega

lemma eigenbasis_contains_unique_simple {L : ℕ} {U : QubitOp L}
    {ψ : Config L → ℂ} {lam : ℂ}
    (hψ : isNormalized ψ) (heig : U.mulVec ψ = lam • ψ)
    (hmult : Polynomial.rootMultiplicity lam U.charpoly = 1)
    (e : Fin (2 ^ L) → Config L → ℂ) (he : isEigenbasis U e) :
    ∃ k : Fin (2 ^ L), ∃ c : ℂ, ‖c‖ = 1 ∧ e k = c • ψ := by
  obtain ⟨hONB, hUe⟩ := he
  choose μ hμ using hUe
  -- Express `U` in the orthonormal basis `e` to show `U.charpoly = ∏ i, (X - C (μ i))`.
  have hlin_ind : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : innerProd (e i) (∑ j : Fin (2 ^ L), c j • e j) = 0 := by
      rw [hc]; simp [innerProd]
    rw [innerProd_sum_right'] at h1
    have h2 : ∑ j : Fin (2 ^ L), innerProd (e i) (c j • e j) = c i := by
      rw [Finset.sum_eq_single i]
      · rw [innerProd_smul_right', hONB i i]; simp
      · intro j _ hji; rw [innerProd_smul_right', hONB i j]; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    exact h2.symm.trans h1
  let b : Module.Basis (Fin (2 ^ L)) ℂ (Config L → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hlin_ind (by
      rw [Module.finrank_pi ℂ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin])
  have hb_apply : ∀ i, b i = e i := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin_ind _) i
  have hmat : LinearMap.toMatrix b b (Matrix.toLin' U) = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb_apply j, Matrix.toLin'_apply, hμ j,
      Matrix.diagonal_apply, map_smul]
    have : b.repr (e j) i = if i = j then 1 else 0 := by
      rw [← hb_apply j, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp_all [eq_comm]
    rw [Finsupp.smul_apply, smul_eq_mul, this]
    split_ifs with hij
    · subst hij; simp
    · simp
  have hcp : U.charpoly = ∏ i : Fin (2 ^ L), (Polynomial.X - Polynomial.C (μ i)) := by
    rw [← Matrix.charpoly_toLin' U, ← LinearMap.charpoly_toMatrix _ b, hmat,
      Matrix.charpoly_diagonal]
  have hrm_prod : ∀ (s : Finset (Fin (2 ^ L))),
      Polynomial.rootMultiplicity lam (∏ i ∈ s, (Polynomial.X - Polynomial.C (μ i))) =
        ∑ i ∈ s, Polynomial.rootMultiplicity lam (Polynomial.X - Polynomial.C (μ i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hne : (Polynomial.X - Polynomial.C (μ a)) * ∏ i ∈ s, (Polynomial.X - Polynomial.C (μ i)) ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)
      rw [Polynomial.rootMultiplicity_mul hne, ih]
  have hroot_count : (Finset.univ.filter fun i : Fin (2 ^ L) => μ i = lam).card = 1 := by
    rw [hcp, hrm_prod] at hmult
    have hterm : ∀ i : Fin (2 ^ L),
        Polynomial.rootMultiplicity lam (Polynomial.X - Polynomial.C (μ i)) =
          if μ i = lam then 1 else 0 := by
      intro i
      by_cases h : μ i = lam
      · subst h; simp [Polynomial.rootMultiplicity_X_sub_C]
      · simp only [h, ↓reduceIte]
        refine Polynomial.rootMultiplicity_eq_zero fun hr => ?_
        have h0 : lam - μ i = 0 := by simpa [Polynomial.IsRoot] using hr
        exact h (sub_eq_zero.mp h0).symm
    simp_rw [hterm, Finset.sum_boole] at hmult
    exact_mod_cast hmult
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hroot_count
  have hk_mem : k ∈ Finset.univ.filter (fun i : Fin (2 ^ L) => μ i = lam) := by
    rw [hk]; exact Finset.mem_singleton_self k
  have hk_eq : μ k = lam := (Finset.mem_filter.mp hk_mem).2
  have hne_lam : ∀ i : Fin (2 ^ L), i ≠ k → μ i ≠ lam := by
    intro i hi hμi
    have : i ∈ Finset.univ.filter fun i : Fin (2 ^ L) => μ i = lam :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμi⟩
    rw [hk, Finset.mem_singleton] at this
    exact hi this
  have hexp := orthonormalBasis_expansion hONB ψ
  have hcoeff_zero : ∀ i : Fin (2 ^ L), i ≠ k → innerProd (e i) ψ = 0 := by
    intro i hi
    have hUexp : U.mulVec ψ = ∑ j : Fin (2 ^ L), (innerProd (e j) ψ * μ j) • e j := by
      conv_lhs => rw [hexp]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, hμ j, smul_smul]
    have hlhs : innerProd (e i) (U.mulVec ψ) = lam * innerProd (e i) ψ := by
      rw [heig, innerProd_smul_right']
    have hrhs : innerProd (e i) (U.mulVec ψ) = μ i * innerProd (e i) ψ := by
      rw [hUexp, innerProd_sum_right']
      rw [Finset.sum_eq_single i]
      · rw [innerProd_smul_right', hONB i i]; simp [mul_comm]
      · intro j _ hji; rw [innerProd_smul_right', hONB i j]; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsub : (μ i - lam) * innerProd (e i) ψ = 0 := by linear_combination hrhs.symm.trans hlhs
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hne_lam i hi))
  have hψ_eq : ψ = innerProd (e k) ψ • e k := by
    calc ψ = ∑ i : Fin (2 ^ L), innerProd (e i) ψ • e i := hexp
      _ = innerProd (e k) ψ • e k := by
        rw [Finset.sum_eq_single k]
        · intro i _ hi; rw [hcoeff_zero i hi, zero_smul]
        · intro h; exact absurd (Finset.mem_univ k) h
  have hα_norm : ‖innerProd (e k) ψ‖ = 1 := by
    have h1 : vecNormSq ψ = ‖innerProd (e k) ψ‖ ^ 2 * vecNormSq (e k) := by
      conv_lhs => rw [hψ_eq]
      exact vecNormSq_smul' _ _
    have hek_norm : vecNormSq (e k) = 1 := by
      have h := hONB k k
      simp only [↓reduceIte, innerProd_self_eq_vecNormSq'] at h
      exact_mod_cast h
    rw [hψ, hek_norm, mul_one] at h1
    nlinarith [norm_nonneg (innerProd (e k) ψ)]
  have hα_ne : innerProd (e k) ψ ≠ 0 := by
    intro h0; simp [h0] at hα_norm
  refine ⟨k, (innerProd (e k) ψ)⁻¹, by rw [norm_inv, hα_norm, inv_one], ?_⟩
  calc e k = ((innerProd (e k) ψ)⁻¹ * innerProd (e k) ψ) • e k := by
        rw [inv_mul_cancel₀ hα_ne, one_smul]
    _ = (innerProd (e k) ψ)⁻¹ • (innerProd (e k) ψ • e k) := by rw [smul_smul]
    _ = (innerProd (e k) ψ)⁻¹ • ψ := by rw [← hψ_eq]


end StrictCounterexample
end StrongETHCircuits.Perturbation
