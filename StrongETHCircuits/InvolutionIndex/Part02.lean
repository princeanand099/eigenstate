import ChallengeDefs
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.Polynomial.Basic
import StrongETHCircuits.InvolutionIndex.Part01

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.InvolutionIndex
/-- Key involution index lemma (replaces Halmos decomposition):
If `A, B : E →ₗ[ℂ] E` satisfy `A^2 = B^2 = id` on a finite-dimensional `ℂ`-vector space `E`,
and `U := A ∘ₗ B`, then
`‖Tr(A)‖ ≤ dim genEigenspace(U, 1) + dim genEigenspace(U, -1)`.

Proof: `A` maps `maxGenEigenspace U μ` into `maxGenEigenspace U μ⁻¹`. On the complement of
`E_1 ⊔ E_{-1}`, pairing each `μ` with `μ⁻¹` shows `Tr(A) = 0` by `trace_eq_zero_of_swap`.
On `E_1` and `E_{-1}`, `A` is an involution so `‖Tr(A|_{E_±})‖ ≤ dim E_±`. -/
lemma norm_trace_le_genEigenspace_pm1 {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (A B : E →ₗ[ℂ] E)
    (hA : A.comp A = LinearMap.id) (hB : B.comp B = LinearMap.id) :
    ‖LinearMap.trace ℂ E A‖ ≤
      (Module.finrank ℂ (Module.End.maxGenEigenspace (A.comp B) 1) +
       Module.finrank ℂ (Module.End.maxGenEigenspace (A.comp B) (-1)) : ℝ) := by
  let U : Module.End ℂ E := A.comp B
  let Uinv : Module.End ℂ E := B.comp A
  have hU_mul : U.comp Uinv = LinearMap.id := by
    ext x
    have hBx := LinearMap.congr_fun hB (A x)
    have hAx := LinearMap.congr_fun hA x
    simpa [U, Uinv] using (congrArg A hBx).trans hAx
  have hUinv_mul : Uinv.comp U = LinearMap.id := by
    ext x
    have hAx := LinearMap.congr_fun hA (B x)
    have hBx := LinearMap.congr_fun hB x
    simpa [U, Uinv] using (congrArg B hAx).trans hBx
  have hAU : ∀ x, U (A x) = A (Uinv x) := by
    intro x
    simp [U, Uinv]
  have hU_zero_ker : Module.End.maxGenEigenspace U 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Module.End.mem_maxGenEigenspace] at hx
    obtain ⟨k, hk⟩ := hx
    simp only [zero_smul, sub_zero] at hk
    induction k generalizing x with
    | zero => simpa using hk
    | succ k ih =>
      have : (U ^ k) (U x) = 0 := by simpa [pow_succ, Module.End.mul_apply] using hk
      have hUx : U x = 0 := ih (U x) this
      have := congrArg Uinv hUx
      simpa [← LinearMap.comp_apply, hUinv_mul] using this
  -- A maps maxGenEigenspace U μ into maxGenEigenspace U μ⁻¹.
  have hA_maps : ∀ μ : ℂ, ∀ x ∈ Module.End.maxGenEigenspace U μ,
      A x ∈ Module.End.maxGenEigenspace U μ⁻¹ := by
    intro μ x hx
    by_cases hμ : μ = 0
    · subst hμ; rw [hU_zero_ker] at hx; simp at hx; simp [hx]
    rw [Module.End.mem_maxGenEigenspace] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, ?_⟩
    have hstep : ∀ y, (U - μ⁻¹ • (1 : Module.End ℂ E)) (A y) =
        (-μ⁻¹) • A (Uinv ((U - μ • (1 : Module.End ℂ E)) y)) := by
      intro y
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hAU,
        map_sub, map_smul]
      have hUinvU : Uinv (U y) = y := LinearMap.congr_fun hUinv_mul y
      rw [hUinvU, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hμ, neg_one_smul,
        sub_neg_eq_add, neg_smul]
      abel
    have hcomm : Commute Uinv (U - μ • (1 : Module.End ℂ E)) := by
      rw [Commute, SemiconjBy]
      ext y
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, map_sub, map_smul,
        show Uinv (U y) = y from LinearMap.congr_fun hUinv_mul y,
        show U (Uinv y) = y from LinearMap.congr_fun hU_mul y]
    have hpow : ∀ n : ℕ, ∀ y,
        ((U - μ⁻¹ • (1 : Module.End ℂ E)) ^ n) (A y) =
          (-μ⁻¹) ^ n • A ((Uinv ^ n) (((U - μ • (1 : Module.End ℂ E)) ^ n) y)) := by
      intro n
      induction n with
      | zero => intro y; simp
      | succ n ih =>
        intro y
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hstep, smul_smul, ← pow_succ]
        congr 2
        have hc1 : ((U - μ • (1 : Module.End ℂ E)) ^ n) (Uinv ((U - μ • (1 : Module.End ℂ E)) y)) =
            Uinv (((U - μ • (1 : Module.End ℂ E)) ^ n) ((U - μ • (1 : Module.End ℂ E)) y)) := by
          have := (hcomm.pow_right n).eq
          exact (LinearMap.congr_fun this ((U - μ • (1 : Module.End ℂ E)) y)).symm
        calc Uinv ((U - μ • (1 : Module.End ℂ E)) ((Uinv ^ n) (((U - μ • (1 : Module.End ℂ E)) ^ n) y)))
            = Uinv ((Uinv ^ n) ((U - μ • (1 : Module.End ℂ E)) (((U - μ • (1 : Module.End ℂ E)) ^ n) y))) := by
              congr 1; exact (LinearMap.congr_fun (hcomm.pow_left n).eq _).symm
          _ = (Uinv ^ (n + 1)) (((U - μ • (1 : Module.End ℂ E)) ^ (n + 1)) y) := by
              rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
    rw [hpow k x, hk, map_zero, map_zero, smul_zero]
  -- Core induction: on any A-invariant submodule `M = ⨆ μ ∈ S, E_μ`
  -- with `S` finite, closed under inversion, and disjoint from `{0, 1, -1}`, `trace(A|_M) = 0`.
  have htrace_pair : ∀ (S : Finset ℂ), (∀ μ ∈ S, μ ≠ 0 ∧ μ ≠ 1 ∧ μ ≠ -1) →
      (∀ μ ∈ S, μ⁻¹ ∈ S) →
      ∀ (hM : ∀ x ∈ (⨆ μ ∈ S, Module.End.maxGenEigenspace U μ : Submodule ℂ E),
        A x ∈ (⨆ μ ∈ S, Module.End.maxGenEigenspace U μ : Submodule ℂ E)),
      LinearMap.trace ℂ (⨆ μ ∈ S, Module.End.maxGenEigenspace U μ : Submodule ℂ E) (A.restrict hM) = 0 := by
    intro S
    refine Finset.strongInductionOn S ?_
    intro S ih hne hinv hM
    by_cases hS : S.Nonempty
    · obtain ⟨μ, hμ⟩ := hS
      have ⟨hμ0, hμ1, hμm1⟩ := hne μ hμ
      have hμ_inv_ne : μ⁻¹ ≠ μ := by
        intro heq
        have hsq : μ ^ 2 = 1 := by
          calc μ ^ 2 = μ * μ := sq μ
            _ = μ⁻¹ * μ := by rw [heq]
            _ = 1 := inv_mul_cancel₀ hμ0
        have := sq_eq_one_iff.mp hsq
        rcases this with h | h
        · exact hμ1 h
        · exact hμm1 h
      let S' : Finset ℂ := (S.erase μ).erase μ⁻¹
      have hS'_ss : S' ⊂ S := by
        have h1 : S.erase μ ⊂ S := Finset.erase_ssubset hμ
        exact (Finset.erase_subset μ⁻¹ (S.erase μ)).trans_ssubset h1
      let P : Submodule ℂ E := Module.End.maxGenEigenspace U μ
      let Q : Submodule ℂ E := Module.End.maxGenEigenspace U μ⁻¹
      let R : Submodule ℂ E := ⨆ ν ∈ S', Module.End.maxGenEigenspace U ν
      let M : Submodule ℂ E := ⨆ ν ∈ S, Module.End.maxGenEigenspace U ν
      have hM_eq : M = (P ⊔ Q) ⊔ R := by
        apply le_antisymm
        · refine iSup₂_le fun ν hν => ?_
          by_cases h1 : ν = μ
          · subst h1; exact le_trans le_sup_left le_sup_left
          · by_cases h2 : ν = μ⁻¹
            · subst h2; exact le_trans le_sup_right le_sup_left
            · have hν' : ν ∈ S' := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hν⟩⟩
              exact le_trans (le_iSup₂ (f := fun ν _ => Module.End.maxGenEigenspace U ν) ν hν')
                le_sup_right
        · refine sup_le (sup_le ?_ ?_) ?_
          · exact le_iSup₂ (f := fun ν _ => Module.End.maxGenEigenspace U ν) μ hμ
          · exact le_iSup₂ (f := fun ν _ => Module.End.maxGenEigenspace U ν) μ⁻¹ (hinv μ hμ)
          · refine iSup₂_le fun ν hν => ?_
            exact le_iSup₂ (f := fun ν _ => Module.End.maxGenEigenspace U ν) ν
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hν))
      have hA_QP : ∀ x ∈ Q, A x ∈ P := fun x hx => by
        have h := hA_maps μ⁻¹ x hx; rw [inv_inv] at h; exact h
      have hAPQ : ∀ x ∈ P ⊔ Q, A x ∈ P ⊔ Q := fun x hx => by
        rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rw [map_add]
        exact add_comm (A a) (A b) ▸ Submodule.add_mem_sup (hA_QP b hb) (hA_maps μ a ha)
      have hS'_inv : ∀ ν ∈ S', ν⁻¹ ∈ S' := by
        intro ν hν
        have h1 : ν ≠ μ⁻¹ := (Finset.mem_erase.mp hν).1
        have h2 : ν ≠ μ := (Finset.mem_erase.mp (Finset.mem_erase.mp hν).2).1
        have h3 : ν ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hν).2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hinv ν h3⟩⟩
        · intro heq; apply h2; have := congrArg Inv.inv heq; simpa using this
        · intro heq; apply h1; have := congrArg Inv.inv heq; simpa using this
      have hAR : ∀ x ∈ R, A x ∈ R := by
        intro x hx
        have : R ≤ R.comap A := iSup₂_le fun ν hν y hy =>
          Submodule.mem_iSup_of_mem ν⁻¹
            (Submodule.mem_iSup_of_mem (hS'_inv ν hν) (hA_maps ν y hy))
        exact this hx
      have hind := Module.End.independent_maxGenEigenspace U
      have hdisj_PQ : Disjoint P Q := hind.pairwiseDisjoint hμ_inv_ne.symm
      have hdisj_PQR : Disjoint (P ⊔ Q) R := by
        have h1 : P ⊔ Q = ⨆ ν ∈ ({μ, μ⁻¹} : Set ℂ), Module.End.maxGenEigenspace U ν := by
          apply le_antisymm
          · exact sup_le (le_iSup₂ (f := fun ν _ => Module.End.maxGenEigenspace U ν) μ (by simp))
              (le_iSup₂ (f := fun ν _ => Module.End.maxGenEigenspace U ν) μ⁻¹ (by simp))
          · refine iSup₂_le fun ν hν => ?_
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hν
            rcases hν with rfl | rfl
            · exact le_sup_left
            · exact le_sup_right
        rw [h1]
        exact hind.disjoint_biSup_biSup (Set.disjoint_left.mpr fun ν hν1 hν2 => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hν1
          have h2a : ν ≠ μ⁻¹ := (Finset.mem_erase.mp hν2).1
          have h2b : ν ≠ μ := (Finset.mem_erase.mp (Finset.mem_erase.mp hν2).2).1
          rcases hν1 with rfl | rfl
          · exact h2b rfl
          · exact h2a rfl)
      let hAPQR : ∀ x ∈ ((P ⊔ Q) ⊔ R : Submodule ℂ E), A x ∈ ((P ⊔ Q) ⊔ R : Submodule ℂ E) :=
        fun x hx => by
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
          rw [map_add]; exact Submodule.add_mem_sup (hAPQ a ha) (hAR b hb)
      let eM : M ≃ₗ[ℂ] ((P ⊔ Q) ⊔ R : Submodule ℂ E) := LinearEquiv.ofEq M _ hM_eq
      have htr_M : LinearMap.trace ℂ M (A.restrict hM) =
          LinearMap.trace ℂ ((P ⊔ Q) ⊔ R : Submodule ℂ E) (A.restrict hAPQR) := by
        rw [← LinearMap.trace_conj' (A.restrict hM) eM]
        congr 1
      rw [htr_M]
      have hPQR_compl : IsCompl ((P ⊔ Q).comap ((P ⊔ Q) ⊔ R).subtype)
          (R.comap ((P ⊔ Q) ⊔ R).subtype) := by
        constructor
        · rw [Submodule.disjoint_def]
          intro x hx1 hx2
          exact Subtype.ext (Submodule.disjoint_def.mp hdisj_PQR x.1 hx1 hx2)
        · rw [codisjoint_iff_le_sup]
          intro x _
          rcases Submodule.mem_sup.mp x.2 with ⟨a, ha, b, hb, hab⟩
          have : (⟨a, Submodule.mem_sup_left ha⟩ : ((P ⊔ Q) ⊔ R : Submodule ℂ E)) +
              ⟨b, Submodule.mem_sup_right hb⟩ = x := Subtype.ext hab
          rw [← this]
          exact Submodule.add_mem_sup ha hb
      have htr_PQ : LinearMap.trace ℂ (P ⊔ Q : Submodule ℂ E) (A.restrict hAPQ) = 0 := by
        have hPQ_compl : IsCompl (P.comap (P ⊔ Q).subtype) (Q.comap (P ⊔ Q).subtype) := by
          constructor
          · rw [Submodule.disjoint_def]
            intro x hx1 hx2
            exact Subtype.ext (Submodule.disjoint_def.mp hdisj_PQ x.1 hx1 hx2)
          · rw [codisjoint_iff_le_sup]
            intro x _
            rcases Submodule.mem_sup.mp x.2 with ⟨a, ha, b, hb, hab⟩
            have : (⟨a, Submodule.mem_sup_left ha⟩ : (P ⊔ Q : Submodule ℂ E)) +
                ⟨b, Submodule.mem_sup_right hb⟩ = x := Subtype.ext hab
            rw [← this]
            exact Submodule.add_mem_sup ha hb
        exact trace_eq_zero_of_swap (A.restrict hAPQ) _ _ hPQ_compl
          (fun x hx => hA_maps μ x.1 hx)
          (fun x hx => hA_QP x.1 hx)
      have htr_R : LinearMap.trace ℂ R (A.restrict hAR) = 0 :=
        ih S' hS'_ss (fun ν hν => hne ν (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hν)))
          hS'_inv hAR
      have hsplit := trace_eq_add_of_isCompl (A.restrict hAPQR)
        ((P ⊔ Q).comap ((P ⊔ Q) ⊔ R).subtype)
        (R.comap ((P ⊔ Q) ⊔ R).subtype)
        hPQR_compl
        (fun x hx => hAPQ x.1 hx)
        (fun x hx => hAR x.1 hx)
      rw [hsplit]
      have he1 : LinearMap.trace ℂ ((P ⊔ Q).comap ((P ⊔ Q) ⊔ R).subtype)
          ((A.restrict hAPQR).restrict (fun x hx => hAPQ x.1 hx)) =
          LinearMap.trace ℂ (P ⊔ Q : Submodule ℂ E) (A.restrict hAPQ) := by
        let e1 : ((P ⊔ Q).comap ((P ⊔ Q) ⊔ R).subtype) ≃ₗ[ℂ] (P ⊔ Q : Submodule ℂ E) :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, Submodule.mem_sup_left x.2⟩, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← LinearMap.trace_conj' _ e1]; congr 1
      have he2 : LinearMap.trace ℂ (R.comap ((P ⊔ Q) ⊔ R).subtype)
          ((A.restrict hAPQR).restrict (fun x hx => hAR x.1 hx)) =
          LinearMap.trace ℂ R (A.restrict hAR) := by
        let e2 : (R.comap ((P ⊔ Q) ⊔ R).subtype) ≃ₗ[ℂ] R :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, Submodule.mem_sup_right x.2⟩, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← LinearMap.trace_conj' _ e2]; congr 1
      rw [he1, he2, htr_PQ, htr_R, add_zero]
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hSe
      have hbot : (⨆ μ ∈ (∅ : Finset ℂ), Module.End.maxGenEigenspace U μ : Submodule ℂ E) = ⊥ := by
        simp
      have : Subsingleton (↥(⨆ μ ∈ (∅ : Finset ℂ), Module.End.maxGenEigenspace U μ : Submodule ℂ E)) := by
        rw [hbot]; infer_instance
      have hzero : A.restrict hM = 0 := by apply LinearMap.ext; intro x; exact Subsingleton.elim _ _
      rw [hzero, map_zero]
  -- Extract finite support S of nonzero maxGenEigenspaces distinct from {0, 1, -1}.
  let E1 : Submodule ℂ E := Module.End.maxGenEigenspace U 1
  let Em1 : Submodule ℂ E := Module.End.maxGenEigenspace U (-1)
  have hdisj : Disjoint E1 Em1 :=
    (Module.End.independent_maxGenEigenspace U).pairwiseDisjoint (by norm_num : (1 : ℂ) ≠ -1)
  have hA1 : ∀ x ∈ E1, A x ∈ E1 := fun x hx => by
    have := hA_maps 1 x hx; simpa [E1] using this
  have hAm1 : ∀ x ∈ Em1, A x ∈ Em1 := fun x hx => by
    have := hA_maps (-1) x hx; simpa [Em1] using this
  -- Only finitely many μ have nonzero maxGenEigenspace (by independence & finite-dimensionality).
  have hfin_supp : {μ : ℂ | μ ≠ 0 ∧ μ ≠ 1 ∧ μ ≠ -1 ∧ Module.End.maxGenEigenspace U μ ≠ ⊥}.Finite := by
    let T := {μ : ℂ | μ ≠ 0 ∧ μ ≠ 1 ∧ μ ≠ -1 ∧ Module.End.maxGenEigenspace U μ ≠ ⊥}
    by_contra hinf
    have hT_inf : T.Infinite := hinf
    obtain ⟨F, hFT, hFcard⟩ := hT_inf.exists_subset_card_eq (Module.finrank ℂ E + 1)
    have hind := Module.End.independent_maxGenEigenspace U
    have hsum_eq : ∀ G : Finset ℂ,
        Module.finrank ℂ (⨆ μ ∈ G, Module.End.maxGenEigenspace U μ : Submodule ℂ E) =
          ∑ μ ∈ G, Module.finrank ℂ (Module.End.maxGenEigenspace U μ) := by
      intro G
      induction G using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hsup : (⨆ μ ∈ insert a s, Module.End.maxGenEigenspace U μ : Submodule ℂ E) =
            Module.End.maxGenEigenspace U a ⊔ (⨆ μ ∈ s, Module.End.maxGenEigenspace U μ) := by
          simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
        have hdisj : Disjoint (Module.End.maxGenEigenspace U a)
            (⨆ μ ∈ s, Module.End.maxGenEigenspace U μ) := by
          have := hind.disjoint_biSup_biSup (s := ({a} : Set ℂ)) (t := (s : Set ℂ))
            (Set.disjoint_left.mpr fun x hx1 hx2 => by
              simp only [Set.mem_singleton_iff] at hx1; subst hx1; exact ha hx2)
          simpa using this
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq
          (Module.End.maxGenEigenspace U a) (⨆ μ ∈ s, Module.End.maxGenEigenspace U μ)
        rw [hdisj.eq_bot, finrank_bot, add_zero] at hmod
        rw [hsup, hmod, ih, Finset.sum_insert ha]
    have hle : ∑ μ ∈ F, Module.finrank ℂ (Module.End.maxGenEigenspace U μ) ≤ Module.finrank ℂ E := by
      rw [← hsum_eq F]
      exact Submodule.finrank_le _
    have hge : F.card ≤ ∑ μ ∈ F, Module.finrank ℂ (Module.End.maxGenEigenspace U μ) := by
      calc F.card = ∑ _μ ∈ F, 1 := by simp
        _ ≤ ∑ μ ∈ F, Module.finrank ℂ (Module.End.maxGenEigenspace U μ) :=
          Finset.sum_le_sum fun μ hμ => by
            have hne : Module.End.maxGenEigenspace U μ ≠ ⊥ := (hFT hμ).2.2.2
            obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
            exact Module.finrank_pos_iff_exists_ne_zero.mpr
              ⟨⟨b, hb⟩, fun h => hb0 (congrArg Subtype.val h)⟩
    omega
  let S : Finset ℂ := hfin_supp.toFinset
  have hS_ne : ∀ μ ∈ S, μ ≠ 0 ∧ μ ≠ 1 ∧ μ ≠ -1 := fun μ hμ =>
    let ⟨h0, h1, h2, _⟩ := hfin_supp.mem_toFinset.mp hμ; ⟨h0, h1, h2⟩
  have hS_inv : ∀ μ ∈ S, μ⁻¹ ∈ S := by
    intro μ hμ
    rw [hfin_supp.mem_toFinset] at hμ ⊢
    obtain ⟨h0, h1, hm1, hne⟩ := hμ
    refine ⟨inv_ne_zero h0, fun h => h1 (inv_eq_one.mp h), fun h => hm1 (by
      have := congrArg Inv.inv h; simpa using this), ?_⟩
    intro hbot
    apply hne
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hAx : A x ∈ Module.End.maxGenEigenspace U μ⁻¹ := hA_maps μ x hx
    rw [hbot] at hAx
    have h0x : A x = 0 := hAx
    have hAA : A (A x) = x := LinearMap.congr_fun hA x
    rw [h0x, map_zero] at hAA
    exact hAA.symm
  let Erest : Submodule ℂ E := ⨆ μ ∈ S, Module.End.maxGenEigenspace U μ
  have hA_rest : ∀ x ∈ Erest, A x ∈ Erest := by
    intro x hx
    have : Erest ≤ Erest.comap A := iSup₂_le fun μ hμ y hy =>
      Submodule.mem_iSup_of_mem μ⁻¹ (Submodule.mem_iSup_of_mem (hS_inv μ hμ) (hA_maps μ y hy))
    exact this hx
  have hE_eq : (E1 ⊔ Em1) ⊔ Erest = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top U]
    refine iSup_le fun μ => ?_
    by_cases h0 : μ = 0
    · subst h0; rw [hU_zero_ker]; exact bot_le
    · by_cases h1 : μ = 1
      · subst h1; exact le_trans le_sup_left le_sup_left
      · by_cases hm1 : μ = -1
        · subst hm1; exact le_trans le_sup_right le_sup_left
        · by_cases hbot : Module.End.maxGenEigenspace U μ = ⊥
          · rw [hbot]; exact bot_le
          · have hμS : μ ∈ S := hfin_supp.mem_toFinset.mpr ⟨h0, h1, hm1, hbot⟩
            exact le_trans (le_iSup₂ (f := fun μ _ => Module.End.maxGenEigenspace U μ) μ hμS)
              le_sup_right
  have hcompl_rest : IsCompl (E1 ⊔ Em1) Erest := by
    constructor
    · have hind := Module.End.independent_maxGenEigenspace U
      have h1_eq : E1 ⊔ Em1 = ⨆ μ ∈ ({1, -1} : Set ℂ), Module.End.maxGenEigenspace U μ := by
        apply le_antisymm
        · exact sup_le (le_iSup₂ (f := fun μ _ => Module.End.maxGenEigenspace U μ) 1 (by simp))
            (le_iSup₂ (f := fun μ _ => Module.End.maxGenEigenspace U μ) (-1) (by simp))
        · refine iSup₂_le fun μ hμ => ?_
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
          rcases hμ with rfl | rfl
          · exact le_sup_left
          · exact le_sup_right
      rw [h1_eq]
      exact hind.disjoint_biSup_biSup (Set.disjoint_left.mpr fun μ hμ1 hμ2 => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ1
        have ⟨_, hne1, hnem1⟩ := hS_ne μ hμ2
        rcases hμ1 with rfl | rfl
        · exact hne1 rfl
        · exact hnem1 rfl)
    · exact codisjoint_iff.mpr hE_eq
  have hA12 : ∀ x ∈ E1 ⊔ Em1, A x ∈ E1 ⊔ Em1 := fun x hx => by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]; exact Submodule.add_mem_sup (hA1 a ha) (hAm1 b hb)
  rw [trace_eq_add_of_isCompl A (E1 ⊔ Em1) Erest hcompl_rest hA12 hA_rest]
  rw [htrace_pair S hS_ne hS_inv hA_rest, add_zero]
  have hcompl12 : IsCompl (E1.comap (E1 ⊔ Em1).subtype) (Em1.comap (E1 ⊔ Em1).subtype) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      exact Subtype.ext (Submodule.disjoint_def.mp hdisj x.1 hx1 hx2)
    · rw [codisjoint_iff_le_sup]
      intro x _
      rcases Submodule.mem_sup.mp x.2 with ⟨a, ha, b, hb, hab⟩
      have : (⟨a, Submodule.mem_sup_left ha⟩ : (E1 ⊔ Em1 : Submodule ℂ E)) +
          ⟨b, Submodule.mem_sup_right hb⟩ = x := Subtype.ext hab
      rw [← this]
      exact Submodule.add_mem_sup ha hb
  rw [trace_eq_add_of_isCompl (A.restrict hA12) _ _ hcompl12
    (fun x hx => hA1 x.1 hx) (fun x hx => hAm1 x.1 hx)]
  have he1 : LinearMap.trace ℂ (E1.comap (E1 ⊔ Em1).subtype)
      ((A.restrict hA12).restrict (fun x hx => hA1 x.1 hx)) =
      LinearMap.trace ℂ E1 (A.restrict hA1) := by
    let e1 : (E1.comap (E1 ⊔ Em1).subtype) ≃ₗ[ℂ] E1 :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Submodule.mem_sup_left x.2⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← LinearMap.trace_conj' _ e1]; congr 1
  have he2 : LinearMap.trace ℂ (Em1.comap (E1 ⊔ Em1).subtype)
      ((A.restrict hA12).restrict (fun x hx => hAm1 x.1 hx)) =
      LinearMap.trace ℂ Em1 (A.restrict hAm1) := by
    let e2 : (Em1.comap (E1 ⊔ Em1).subtype) ≃ₗ[ℂ] Em1 :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Submodule.mem_sup_right x.2⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← LinearMap.trace_conj' _ e2]; congr 1
  rw [he1, he2]
  have hA1_inv : (A.restrict hA1).comp (A.restrict hA1) = LinearMap.id := by
    ext x; exact LinearMap.congr_fun hA x.1
  have hAm1_inv : (A.restrict hAm1).comp (A.restrict hAm1) = LinearMap.id := by
    ext x; exact LinearMap.congr_fun hA x.1
  calc ‖LinearMap.trace ℂ E1 (A.restrict hA1) + LinearMap.trace ℂ Em1 (A.restrict hAm1)‖
      ≤ ‖LinearMap.trace ℂ E1 (A.restrict hA1)‖ + ‖LinearMap.trace ℂ Em1 (A.restrict hAm1)‖ :=
        norm_add_le _ _
    _ ≤ (Module.finrank ℂ E1 : ℝ) + (Module.finrank ℂ Em1 : ℝ) :=
        add_le_add (norm_trace_le_finrank_of_invol _ hA1_inv)
          (norm_trace_le_finrank_of_invol _ hAm1_inv)

/-! ## 7. Main Theorems: `su2_involution_index` and `main1_part2_involution_index_corrected` -/

/-- **Theorem `thm:index` (`SU(2)` case):** For every `V₀ ∈ SU(2)` and every even `L ≥ 4`,
`circuitUV L V₀ = A₀ * B₀` for translation-invariant involutions `A₀, B₀`, and the combined
root multiplicity of `±1` in `(circuitUV L V₀).charpoly` is at least `2 ^ (L / 2)`. -/
lemma charpoly_toLin'_eq {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    (Matrix.toLin' M).charpoly = M.charpoly := by
  have hb := LinearMap.charpoly_toMatrix (Matrix.toLin' M) (Pi.basisFun ℂ n)
  rw [← hb]
  congr 1
  ext i j
  simp [Matrix.toLin'_apply]

lemma charpoly_prodMap_eq {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℂ E₁] [FiniteDimensional ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [FiniteDimensional ℂ E₂]
    (f : E₁ →ₗ[ℂ] E₁) (g : E₂ →ₗ[ℂ] E₂) :
    (f.prodMap g).charpoly = f.charpoly * g.charpoly := by
  let b₁ := Module.finBasis ℂ E₁
  let b₂ := Module.finBasis ℂ E₂
  let b := b₁.prod b₂
  rw [← LinearMap.charpoly_toMatrix (f.prodMap g) b,
      ← LinearMap.charpoly_toMatrix f b₁,
      ← LinearMap.charpoly_toMatrix g b₂]
  have hmat : LinearMap.toMatrix b b (f.prodMap g) =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ f) 0 0 (LinearMap.toMatrix b₂ b₂ g) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
      | inr j => simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
    | inr i =>
      cases j with
      | inl j => simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
      | inr j => simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
  rw [hmat, Matrix.charpoly_fromBlocks_zero₁₂]

lemma finrank_maxGenEigenspace_le_rootMultiplicity {E : Type*}
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (f : Module.End ℂ E) (μ : ℂ) :
    Module.finrank ℂ (Module.End.maxGenEigenspace f μ) ≤
      Polynomial.rootMultiplicity μ f.charpoly := by
  let P : Submodule ℂ E := Module.End.maxGenEigenspace f μ
  let Q : Submodule ℂ E := ⨆ ν ∈ ({μ}ᶜ : Set ℂ), Module.End.maxGenEigenspace f ν
  have hP : ∀ x ∈ P, f x ∈ P := by
    intro x hx
    rw [Module.End.mem_maxGenEigenspace] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, ?_⟩
    have h1 : Commute (f - μ • 1 : Module.End ℂ E) f := by
      rw [commute_iff_eq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    have hcomm : ((f - μ • 1 : Module.End ℂ E) ^ k) (f x) =
        f (((f - μ • 1 : Module.End ℂ E) ^ k) x) :=
      LinearMap.congr_fun (h1.pow_left k) x
    rw [hcomm, hk, map_zero]
  have hQ : ∀ x ∈ Q, f x ∈ Q := by
    intro x hx
    have hle : Q ≤ Q.comap f := iSup₂_le fun ν hν y hy => by
      have hinv : f y ∈ Module.End.maxGenEigenspace f ν := by
        rw [Module.End.mem_maxGenEigenspace] at hy ⊢
        obtain ⟨k, hk⟩ := hy
        refine ⟨k, ?_⟩
        have h1 : Commute (f - ν • 1 : Module.End ℂ E) f := by
          rw [commute_iff_eq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        have hcomm : ((f - ν • 1 : Module.End ℂ E) ^ k) (f y) =
            f (((f - ν • 1 : Module.End ℂ E) ^ k) y) :=
          LinearMap.congr_fun (h1.pow_left k) y
        rw [hcomm, hk, map_zero]
      exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν hinv)
    exact hle hx
  have hPQ : IsCompl P Q := by
    constructor
    · have hind := Module.End.independent_maxGenEigenspace f
      have h1 : P = ⨆ ν ∈ ({μ} : Set ℂ), Module.End.maxGenEigenspace f ν := by simp [P]
      rw [h1]
      exact hind.disjoint_biSup_biSup (Set.disjoint_left.mpr fun ν hν1 hν2 => hν2 hν1)
    · rw [codisjoint_iff, eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
      refine iSup_le fun ν => ?_
      by_cases h : ν = μ
      · subst h; exact le_sup_left
      · exact le_trans (le_iSup₂ (f := fun ν _ => Module.End.maxGenEigenspace f ν) ν h) le_sup_right
  let e : (P × Q) ≃ₗ[ℂ] E := Submodule.prodEquivOfIsCompl P Q hPQ
  have hconj : e.symm.conj f = (f.restrict hP).prodMap (f.restrict hQ) := by
    apply LinearMap.ext; intro ⟨x, y⟩; apply e.injective
    have he : ∀ p : P × Q, e p = p.1.1 + p.2.1 := fun _ => rfl
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearMap.prodMap_apply, LinearMap.coe_restrict_apply, he]
    exact (by rw [e.apply_symm_apply, map_add] : e (e.symm (f (x.1 + y.1))) = f x.1 + f y.1)
  let fP : Module.End ℂ P := f.restrict hP
  let fQ : Module.End ℂ Q := f.restrict hQ
  have hchar : f.charpoly = fP.charpoly * fQ.charpoly := by
    rw [← LinearEquiv.charpoly_conj e.symm f, hconj, charpoly_prodMap_eq]
  rw [hchar, Polynomial.rootMultiplicity_mul
    (mul_ne_zero fP.charpoly_monic.ne_zero fQ.charpoly_monic.ne_zero)]
  suffices hP_eq : fP.charpoly = (Polynomial.X - Polynomial.C μ) ^ Module.finrank ℂ P by
    rw [hP_eq, Polynomial.rootMultiplicity_X_sub_C_pow]
    exact Nat.le_add_right _ _
  have hsplits : fP.charpoly.Splits := IsAlgClosed.splits _
  have hdeg : fP.charpoly.natDegree = Module.finrank ℂ P := LinearMap.charpoly_natDegree fP
  have hroots_eq : ∀ ν ∈ fP.charpoly.roots, ν = μ := by
    intro ν hν
    have hroot : fP.charpoly.IsRoot ν := (Polynomial.mem_roots fP.charpoly_monic.ne_zero).mp hν
    let b := Module.finBasis ℂ P
    let M := LinearMap.toMatrix b b fP
    have hdet : (Matrix.scalar (Fin (Module.finrank ℂ P)) ν - M).det = 0 := by
      have hM : M.charpoly = fP.charpoly := LinearMap.charpoly_toMatrix fP b
      have hev := Matrix.eval_charpoly M ν
      rw [hM] at hev
      rw [← hev]; exact hroot
    obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hw_eig : M.mulVec w = ν • w := by
      have : ν • w - M.mulVec w = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal] using hw_ker
      exact (sub_eq_zero.mp this).symm
    let v : P := b.equivFun.symm w
    have hv_ne : v.1 ≠ 0 := by
      intro h0
      have : v = 0 := Subtype.ext h0
      exact hw_ne (by
        rw [← b.equivFun.apply_symm_apply w]
        exact (congrArg b.equivFun this).trans (map_zero b.equivFun))
    have hfv : f v.1 = ν • v.1 := by
      have h1 : fP v = ν • v := by
        apply b.repr.injective
        ext i
        have hmat := congrFun (LinearMap.toMatrix_mulVec_repr b b fP v) i
        have hrepr : (b.repr v : Fin (Module.finrank ℂ P) → ℂ) = w := by
          ext j; change b.equivFun (b.equivFun.symm w) j = w j
          rw [b.equivFun.apply_symm_apply]
        rw [hrepr] at hmat
        rw [map_smul]
        simpa [M, hrepr] using hmat.symm.trans (congrFun hw_eig i)
      exact congrArg Subtype.val h1
    have hmem_nu : v.1 ∈ Module.End.maxGenEigenspace f ν := by
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨1, by simp [hfv]⟩
    by_contra hne
    have hdisj : Disjoint P (Module.End.maxGenEigenspace f ν) :=
      (Module.End.independent_maxGenEigenspace f).pairwiseDisjoint (Ne.symm hne)
    exact hv_ne (Submodule.disjoint_def.mp hdisj v.1 v.2 hmem_nu)
  have hrep : fP.charpoly.roots = Multiset.replicate (Module.finrank ℂ P) μ := by
    rw [Multiset.eq_replicate]
    refine ⟨?_, hroots_eq⟩
    rw [← hdeg, Polynomial.splits_iff_card_roots.mp hsplits]
  rw [hsplits.eq_prod_roots_of_monic fP.charpoly_monic, hrep, Multiset.map_replicate,
    Multiset.prod_replicate]


end StrongETHCircuits.InvolutionIndex
