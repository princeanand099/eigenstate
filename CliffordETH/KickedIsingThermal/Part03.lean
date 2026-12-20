import ChallengeDefs
import CliffordETH.CartierChevalley
import CliffordETH.KickedIsingRenorm
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import CliffordETH.KickedIsingThermal.Part02

namespace CliffordETH
open scoped Matrix
section RingAlgebra
/-- Conjugation of `kiRingWeyl` by a unitary implementing the kicked Ising automorphism:
always equals `± kiRingWeyl L (kiMatrix.mulVec v)` for `L ≥ 3`. -/
lemma kiRing_conj_U_exists_sign (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (U : RingOp L) (hU : ImplementsKickedIsingOnRing L U)
    (v : Fin 2 → Laurent1) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      Uᴴ * kiRingWeyl L v * U = σ • kiRingWeyl L (kiMatrix.mulVec v) := by
  have hU_mul : ∀ u w : Fin 2 → Laurent1,
      (∃ σ₁ : ℂ, (σ₁ = 1 ∨ σ₁ = -1) ∧ Uᴴ * kiRingWeyl L u * U = σ₁ • kiRingWeyl L (kiMatrix.mulVec u)) →
      (∃ σ₂ : ℂ, (σ₂ = 1 ∨ σ₂ = -1) ∧ Uᴴ * kiRingWeyl L w * U = σ₂ • kiRingWeyl L (kiMatrix.mulVec w)) →
      ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ Uᴴ * kiRingWeyl L (u + w) * U = σ • kiRingWeyl L (kiMatrix.mulVec (u + w)) := by
    rintro u w ⟨σ₁, _, h1⟩ ⟨σ₂, _, h2⟩
    let c1 := ringWeylCocycle L (vec1ToPauli u) (vec1ToPauli w)
    let c2 := ringWeylCocycle L (vec1ToPauli (kiMatrix.mulVec u)) (vec1ToPauli (kiMatrix.mulVec w))
    have hc1_ne : c1 ≠ 0 := ringWeylCocycle_ne_zero L _ _
    have hLHS : Uᴴ * kiRingWeyl L (u + w) * U =
        (c1⁻¹ * σ₁ * σ₂ * c2) • kiRingWeyl L (kiMatrix.mulVec (u + w)) := by
      have hmul_uw : kiRingWeyl L (u + w) = c1⁻¹ • (kiRingWeyl L u * kiRingWeyl L w) := by
        rw [kiRingWeyl_mul, smul_smul, inv_mul_cancel₀ hc1_ne, one_smul]
      rw [hmul_uw, Matrix.mul_smul, Matrix.smul_mul]
      have hconj_prod : Uᴴ * (kiRingWeyl L u * kiRingWeyl L w) * U =
          (Uᴴ * kiRingWeyl L u * U) * (Uᴴ * kiRingWeyl L w * U) := by
        calc Uᴴ * (kiRingWeyl L u * kiRingWeyl L w) * U
            = Uᴴ * kiRingWeyl L u * (U * Uᴴ) * kiRingWeyl L w * U := by
                rw [hU.1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = (Uᴴ * kiRingWeyl L u * U) * (Uᴴ * kiRingWeyl L w * U) := by
                simp only [Matrix.mul_assoc]
      rw [hconj_prod, h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, kiRingWeyl_mul,
          smul_smul, smul_smul, Matrix.mulVec_add]
    set σ := c1⁻¹ * σ₁ * σ₂ * c2
    have hsq_eq : (σ * σ) • (1 : RingOp L) = 1 := by
      have h1_sq : (Uᴴ * kiRingWeyl L (u + w) * U) * (Uᴴ * kiRingWeyl L (u + w) * U) = 1 := by
        calc (Uᴴ * kiRingWeyl L (u + w) * U) * (Uᴴ * kiRingWeyl L (u + w) * U)
            = Uᴴ * kiRingWeyl L (u + w) * (U * Uᴴ) * kiRingWeyl L (u + w) * U := by
                simp only [Matrix.mul_assoc]
          _ = Uᴴ * (kiRingWeyl L (u + w) * kiRingWeyl L (u + w)) * U := by
                rw [hU.1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = 1 := by rw [kiRingWeyl_sq, Matrix.mul_one, hU.2.1]
      rw [hLHS, Matrix.smul_mul, Matrix.mul_smul, smul_smul, kiRingWeyl_sq] at h1_sq
      exact h1_sq
    have hσ_sq : σ * σ = 1 := by
      have := congr_fun (congr_fun hsq_eq (fun _ => 0)) (fun _ => 0)
      simpa [Matrix.smul_apply, Matrix.one_apply] using this
    exact ⟨σ, mul_self_eq_one_iff.mp hσ_sq, hLHS⟩
  have hZ_eq : ∀ j : ℤ, kiRingZ L j = kiRingWeyl L (kiSiteVec 0 1 j) := by
    intro j
    apply congr_arg (kiRingWeyl L)
    funext i; fin_cases i <;> simp [kiSiteVec]
  have hY_eq : ∀ j : ℤ, kiRingY L j = kiRingWeyl L (kiSiteVec 1 1 j) := by
    intro j
    apply congr_arg (kiRingWeyl L)
    funext i; fin_cases i <;> simp [kiSiteVec]
  have hX_eq : ∀ j : ℤ, kiRingX L j = kiRingWeyl L (kiSiteVec 1 0 j) := by
    intro j
    apply congr_arg (kiRingWeyl L)
    funext i; fin_cases i <;> simp [kiSiteVec]
  have htriple : ∀ (z1 : ZMod 2) (x : ZMod 2) (j : ℤ),
      kiRingZ L (j - 1) * kiRingWeyl L (kiSiteVec x z1 j) * kiRingZ L (j + 1) =
      kiRingWeyl L (kiSiteVec 0 1 (j - 1) + kiSiteVec x z1 j + kiSiteVec 0 1 (j + 1)) := by
    intro z1 x j
    rw [hZ_eq (j - 1), hZ_eq (j + 1)]
    have hdisj1 : ringWeylCocycle L (vec1ToPauli (kiSiteVec 0 1 (j - 1)))
        (vec1ToPauli (kiSiteVec x z1 j)) = 1 :=
      ringWeylCocycle_eq_one_of_disjoint L _ _ fun a ha b hb => by
        rw [kiSupport_kiSiteVec_subset 0 1 (j - 1) a ha, kiSupport_kiSiteVec_subset x z1 j b hb]
        exact zmod_ne_of_abs_le_two L hL (j - 1) j (by omega) (by omega)
    have h1 : kiRingWeyl L (kiSiteVec 0 1 (j - 1)) * kiRingWeyl L (kiSiteVec x z1 j) =
        kiRingWeyl L (kiSiteVec 0 1 (j - 1) + kiSiteVec x z1 j) := by
      rw [kiRingWeyl_mul, hdisj1, one_smul]
    have hdisj2 : ringWeylCocycle L (vec1ToPauli (kiSiteVec 0 1 (j - 1) + kiSiteVec x z1 j))
        (vec1ToPauli (kiSiteVec 0 1 (j + 1))) = 1 :=
      ringWeylCocycle_eq_one_of_disjoint L _ _ fun a ha b hb => by
        rw [kiSupport_kiSiteVec_subset 0 1 (j + 1) b hb]
        rcases Finset.mem_union.mp (kiSupport_add_subset _ _ ha) with h | h
        · rw [kiSupport_kiSiteVec_subset 0 1 (j - 1) a h]
          exact zmod_ne_of_abs_le_two L hL (j - 1) (j + 1) (by omega) (by omega)
        · rw [kiSupport_kiSiteVec_subset x z1 j a h]
          exact zmod_ne_of_abs_le_two L hL j (j + 1) (by omega) (by omega)
    rw [h1, kiRingWeyl_mul, hdisj2, one_smul]
  have hsingle_X : ∀ j : ℤ,
      ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
        Uᴴ * kiRingWeyl L (kiSiteVec 1 0 j) * U =
          σ • kiRingWeyl L (kiMatrix.mulVec (kiSiteVec 1 0 j)) := by
    intro j
    rw [← hX_eq j, hU.2.2.1 j, hY_eq j, htriple 1 1 j]
    have hvec : kiSiteVec 0 1 (j - 1) + kiSiteVec 1 1 j + kiSiteVec 0 1 (j + 1) =
        kiMatrix.mulVec (kiSiteVec 1 0 j) := by
      funext i
      fin_cases i
      · simp [kiSiteVec, Matrix.mulVec, dotProduct, kiMatrix, Fin.sum_univ_two]
      · simp only [Pi.add_apply, kiSiteVec, Matrix.mulVec, dotProduct, kiMatrix, Fin.sum_univ_two,
          Matrix.of_apply, AddMonoidAlgebra.single_zero, mul_zero, add_zero, kiTrace, yInv, yVar,
          add_mul, one_mul, AddMonoidAlgebra.single_mul_single, mul_one]
        have hjm1 : (-1 : ℤ) + j = j - 1 := by omega
        have hjp1 : (1 : ℤ) + j = j + 1 := by omega
        rw [hjm1, hjp1]
    rw [hvec]
    exact ⟨1, Or.inl rfl, by simp⟩
  have hsingle_Z : ∀ j : ℤ,
      ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
        Uᴴ * kiRingWeyl L (kiSiteVec 0 1 j) * U =
          σ • kiRingWeyl L (kiMatrix.mulVec (kiSiteVec 0 1 j)) := by
    intro j
    rw [← hZ_eq j, hU.2.2.2 j, hX_eq j, htriple 0 1 j]
    have hvec : kiSiteVec 0 1 (j - 1) + kiSiteVec 1 0 j + kiSiteVec 0 1 (j + 1) =
        kiMatrix.mulVec (kiSiteVec 0 1 j) := by
      funext i
      fin_cases i
      · simp [kiSiteVec, Matrix.mulVec, dotProduct, kiMatrix, Fin.sum_univ_two]
      · simp only [Pi.add_apply, kiSiteVec, Matrix.mulVec, dotProduct, kiMatrix, Fin.sum_univ_two,
          Matrix.of_apply, AddMonoidAlgebra.single_zero, mul_zero, zero_add, add_zero, kiTrace,
          yInv, yVar]
        have hcancel : (AddMonoidAlgebra.single (-1) (1 : ZMod 2) + 1 +
            AddMonoidAlgebra.single 1 (1 : ZMod 2) + 1 : Laurent1) =
            AddMonoidAlgebra.single (-1) 1 + AddMonoidAlgebra.single 1 1 := by
          calc (AddMonoidAlgebra.single (-1) (1 : ZMod 2) + 1 +
                  AddMonoidAlgebra.single 1 (1 : ZMod 2) + 1 : Laurent1)
              = AddMonoidAlgebra.single (-1) 1 + AddMonoidAlgebra.single 1 1 + (1 + 1) := by abel
            _ = AddMonoidAlgebra.single (-1) 1 + AddMonoidAlgebra.single 1 1 := by
                rw [CharTwo.add_self_eq_zero, add_zero]
        rw [hcancel, add_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
            mul_one]
        have hjm1 : (-1 : ℤ) + j = j - 1 := by omega
        have hjp1 : (1 : ℤ) + j = j + 1 := by omega
        rw [hjm1, hjp1]
    rw [hvec]
    exact ⟨-1, Or.inr rfl, by simp⟩
  have hsum_coeff : ∀ (s : Finset ℤ) (h : ℤ → Laurent1) (x : ℤ),
      (∑ a ∈ s, h a).coeff x = ∑ a ∈ s, (h a).coeff x := by
    intro s h x
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih => simp [Finset.sum_insert hb, AddMonoidAlgebra.coeff_add]
  have hdecomp : ∀ f : Laurent1,
      f = ∑ j ∈ f.coeff.support, AddMonoidAlgebra.single j (1 : ZMod 2) := by
    intro f; ext j
    change f.coeff j = (∑ k ∈ f.coeff.support, AddMonoidAlgebra.single k (1 : ZMod 2)).coeff j
    rw [hsum_coeff]
    by_cases hj : j ∈ f.coeff.support
    · rw [Finset.sum_eq_single j]
      · have h1 : (AddMonoidAlgebra.single j (1 : ZMod 2)).coeff j = 1 := by
          change Finsupp.single j (1 : ZMod 2) j = 1; simp
        rw [h1]
        have hne : f.coeff j ≠ 0 := Finsupp.mem_support_iff.mp hj
        rcases zmod2_eq_0_or_1 (f.coeff j) with h0 | h1'
        · exact absurd h0 hne
        · exact h1'
      · intro k _ hk
        change Finsupp.single k (1 : ZMod 2) j = 0; simp [hk]
      · intro h; exact absurd hj h
    · rw [Finsupp.mem_support_iff, not_not] at hj
      rw [hj]
      exact (Finset.sum_eq_zero fun k hk => by
        have hne : k ≠ j := fun heq => by
          subst heq; exact absurd hk (by simp [Finsupp.mem_support_iff, hj])
        change Finsupp.single k (1 : ZMod 2) j = 0; simp [hne]).symm
  have hsum_X : ∀ S : Finset ℤ,
      ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
        Uᴴ * kiRingWeyl L (fun i => match i with
            | 0 => ∑ j ∈ S, AddMonoidAlgebra.single j (1 : ZMod 2) | 1 => 0) * U =
          σ • kiRingWeyl L (kiMatrix.mulVec (fun i => match i with
            | 0 => ∑ j ∈ S, AddMonoidAlgebra.single j (1 : ZMod 2) | 1 => 0)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨1, Or.inl rfl, ?_⟩
      have h0 : (fun i : Fin 2 => match i with | 0 => (0 : Laurent1) | 1 => 0) = 0 := by
        funext i; fin_cases i <;> rfl
      simp only [Finset.sum_empty, h0, kiRingWeyl_zero, Matrix.mul_one, hU.2.1,
        Matrix.mulVec_zero, one_smul]
    | insert j S hj ih =>
      have hadd : (fun i : Fin 2 => match i with
            | 0 => ∑ k ∈ insert j S, AddMonoidAlgebra.single k (1 : ZMod 2) | 1 => 0) =
          kiSiteVec 1 0 j + (fun i : Fin 2 => match i with
            | 0 => ∑ k ∈ S, AddMonoidAlgebra.single k (1 : ZMod 2) | 1 => 0) := by
        funext i; fin_cases i <;> simp [Finset.sum_insert hj, kiSiteVec]
      rw [hadd]
      exact hU_mul _ _ (hsingle_X j) ih
  have hsum_Z : ∀ S : Finset ℤ,
      ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
        Uᴴ * kiRingWeyl L (fun i => match i with
            | 0 => 0 | 1 => ∑ j ∈ S, AddMonoidAlgebra.single j (1 : ZMod 2)) * U =
          σ • kiRingWeyl L (kiMatrix.mulVec (fun i => match i with
            | 0 => 0 | 1 => ∑ j ∈ S, AddMonoidAlgebra.single j (1 : ZMod 2))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨1, Or.inl rfl, ?_⟩
      have h0 : (fun i : Fin 2 => match i with | 0 => (0 : Laurent1) | 1 => 0) = 0 := by
        funext i; fin_cases i <;> rfl
      simp only [Finset.sum_empty, h0, kiRingWeyl_zero, Matrix.mul_one, hU.2.1,
        Matrix.mulVec_zero, one_smul]
    | insert j S hj ih =>
      have hadd : (fun i : Fin 2 => match i with
            | 0 => 0 | 1 => ∑ k ∈ insert j S, AddMonoidAlgebra.single k (1 : ZMod 2)) =
          kiSiteVec 0 1 j + (fun i : Fin 2 => match i with
            | 0 => 0 | 1 => ∑ k ∈ S, AddMonoidAlgebra.single k (1 : ZMod 2)) := by
        funext i; fin_cases i <;> simp [Finset.sum_insert hj, kiSiteVec]
      rw [hadd]
      exact hU_mul _ _ (hsingle_Z j) ih
  have hsplit : v =
      (fun i => match i with | 0 => ∑ j ∈ (v 0).coeff.support, AddMonoidAlgebra.single j 1 | 1 => 0) +
      (fun i => match i with | 0 => 0 | 1 => ∑ j ∈ (v 1).coeff.support, AddMonoidAlgebra.single j 1) := by
    funext i; fin_cases i
    · simpa using hdecomp (v 0)
    · simpa using hdecomp (v 1)
  rw [hsplit]
  exact hU_mul _ _ (hsum_X (v 0).coeff.support) (hsum_Z (v 1).coeff.support)

/-- Iterating `U`-conjugation `k : ℕ` times preserves `kiRingWeyl` up to a sign `±1`. -/
lemma kiRing_expectVal_shift_pow (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (U : RingOp L) (hU : ImplementsKickedIsingOnRing L U)
    (ψ : RingBasis L → ℂ) (hψ : IsJointEigenvectorTorus 1 (fun _ : Fin 1 => L) U ψ)
    (v : Fin 2 → Laurent1) (k : ℕ) (a : ℤ) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      σ * expectVal ψ (kiRingWeyl L (fun i => AddMonoidAlgebra.single a 1 * (kiMatrixPow k).mulVec v i)) =
        expectVal ψ (kiRingWeyl L v) := by
  have hshift_eq : ∀ (w : Fin 2 → Laurent1) (b : ℤ),
      expectVal ψ (kiRingWeyl L (fun i => AddMonoidAlgebra.single b 1 * w i)) =
      expectVal ψ (kiRingWeyl L w) := by
    have hstep1 : ∀ w : Fin 2 → Laurent1,
        expectVal ψ (kiRingWeyl L (fun i => AddMonoidAlgebra.single 1 1 * w i)) =
        expectVal ψ (kiRingWeyl L w) := by
      intro w
      rcases hψ.2.2 0 with ⟨mu, hmu⟩
      have ha_eq : (fun j : Fin 1 => if j = 0 then ((1 : ℕ) : ℤ) else 0) = (fun _ => (1 : ℤ)) := by
        funext j; fin_cases j; rfl
      rw [ha_eq] at hmu
      have hT_unit := torusShift2_unitary L (fun _ => 1)
      have hmu_norm := expectVal_unitary_eig_norm _ ψ mu hψ.1 hT_unit.2 hmu
      have hconj := expectVal_conj_eigenvector _ (kiRingWeyl L (fun i => AddMonoidAlgebra.single 1 1 * w i))
        ψ mu hmu_norm hmu
      rw [← hconj]
      unfold kiRingWeyl
      rw [torusShift2_conj_torusWeyl]
      congr 2
      have hsm : shiftMonomial (-(fun _ : Fin 1 => (1 : ℤ))) =
          AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) (AddMonoidAlgebra.single (-1) (1 : ZMod 2)) := by
        unfold shiftMonomial
        rw [AddMonoidAlgebra.mapDomain_single]
        congr 1
      have hmul_cancel : ∀ g : Laurent1,
          AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) (AddMonoidAlgebra.single (-1) (1 : ZMod 2)) *
          AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) (AddMonoidAlgebra.single 1 (1 : ZMod 2) * g) =
          AddMonoidAlgebra.mapDomain (fun n (_ : Fin 1) => n) g := by
        intro g
        let hom : Laurent1 →+* LaurentPoly 2 1 :=
          AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
        change hom (AddMonoidAlgebra.single (-1) 1) * hom (AddMonoidAlgebra.single 1 1 * g) = hom g
        rw [← map_mul, ← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
            ← AddMonoidAlgebra.one_def, one_mul]
      funext i
      cases i with
      | inl q => fin_cases q; rw [shiftVec, hsm]; exact hmul_cancel (w 0)
      | inr q => fin_cases q; rw [shiftVec, hsm]; exact hmul_cancel (w 1)
    intro w b
    induction b using Int.induction_on with
    | zero =>
      congr 2; funext i; simp
    | succ n ih =>
      have heq : (fun i => AddMonoidAlgebra.single ((n : ℤ) + 1) (1 : ZMod 2) * w i) =
          (fun i => AddMonoidAlgebra.single 1 1 * (AddMonoidAlgebra.single (n : ℤ) 1 * w i)) := by
        funext i; rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one, add_comm]
      rw [heq, hstep1, ih]
    | pred n ih =>
      have heq : (fun i => AddMonoidAlgebra.single (-(n : ℤ)) (1 : ZMod 2) * w i) =
          (fun i => AddMonoidAlgebra.single 1 1 * (AddMonoidAlgebra.single (-(n : ℤ) - 1) 1 * w i)) := by
        funext i; rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one]; congr 2; omega
      have := hstep1 (fun i => AddMonoidAlgebra.single (-(n : ℤ) - 1) 1 * w i)
      rw [← heq, ih] at this
      exact this.symm
  rw [hshift_eq]
  rcases hψ.2.1 with ⟨lam, hlam⟩
  have hlam_norm := expectVal_unitary_eig_norm U ψ lam hψ.1 hU.2.1 hlam
  clear hshift_eq
  induction k generalizing v with
  | zero =>
    refine ⟨1, Or.inl rfl, ?_⟩
    simp [kiMatrixPow]
  | succ k ih =>
    rcases kiRing_conj_U_exists_sign L hL U hU v with ⟨σ₁, hσ₁, hconj1⟩
    rcases ih (kiMatrix.mulVec v) with ⟨σ₂, hσ₂, hconj2⟩
    have hpow : (kiMatrixPow (↑(k + 1))).mulVec v = (kiMatrixPow (↑k)).mulVec (kiMatrix.mulVec v) := by
      change (kiMatrix ^ (k + 1)).mulVec v = (kiMatrix ^ k).mulVec (kiMatrix.mulVec v)
      rw [pow_succ, Matrix.mulVec_mulVec]
    have hsmul_exp : expectVal ψ (σ₁ • kiRingWeyl L (kiMatrix.mulVec v)) =
        σ₁ * expectVal ψ (kiRingWeyl L (kiMatrix.mulVec v)) := by
      simp only [expectVal, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
    have hexp1 : σ₁ * expectVal ψ (kiRingWeyl L (kiMatrix.mulVec v)) = expectVal ψ (kiRingWeyl L v) := by
      have hc := expectVal_conj_eigenvector U (kiRingWeyl L v) ψ lam hlam_norm hlam
      rw [← hc, hconj1, hsmul_exp]
    refine ⟨σ₁ * σ₂, ?_, ?_⟩
    · rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> simp
    · rw [hpow, mul_assoc, hconj2, hexp1]

/-- Under a non-wrapping length bound, the ring pairing equals `[y⁰] kiLambda u w`. -/
lemma ringPairing_eq_kiLambda_coeff_zero (L : ℕ) [NeZero L] (u w : Fin 2 → Laurent1)
    (hnowrap : ∀ a ∈ kiSupport u, ∀ b ∈ kiSupport w, (a - b).natAbs < L) :
    ringPairing L (vec1ToPauli u) (vec1ToPauli w) = (kiLambda u w).coeff 0 := by
  have hmod_inj : ∀ a ∈ kiSupport u, ∀ b ∈ kiSupport w,
      (a : ZMod L) = (b : ZMod L) ↔ a = b := by
    intro a ha b hb
    constructor
    · intro h
      have hdvd : (L : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) L).mp (by
        push_cast; rw [h, sub_self])
      have hlt : (a - b).natAbs < L := hnowrap a ha b hb
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hne
        have h1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hne
        have h2 : (a - b).natAbs = L * q.natAbs := by
          rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
        nlinarith
      rw [hq0, mul_zero] at hq
      exact sub_eq_zero.mp hq
    · intro h; rw [h]
  unfold ringPairing
  simp only [vec1ToPauli, foldCoord_vec1]
  have hsum_term : ∀ (f g : Laurent1),
      (∀ a ∈ f.coeff.support, ∀ b ∈ g.coeff.support, (a : ZMod L) = (b : ZMod L) ↔ a = b) →
      (∑ s : RingSite L,
        (∑ a ∈ f.coeff.support, if (a : ZMod L) = s 0 then f.coeff a else 0) *
        (∑ b ∈ g.coeff.support, if (b : ZMod L) = s 0 then g.coeff b else 0)) =
      (antipode1 f * g).coeff 0 := by
    intro f g hinj
    have hrhs : (antipode1 f * g).coeff 0 =
        ∑ a ∈ f.coeff.support, f.coeff a * g.coeff a := by
      have hmul : (antipode1 f * g).coeff 0 =
          ∑ a ∈ f.coeff.support, f.coeff a * g.coeff a := by
        have hsum_coeff : ∀ (s : Finset ℤ) (h : ℤ → Laurent1) (x : ℤ),
            (∑ a ∈ s, h a).coeff x = ∑ a ∈ s, (h a).coeff x := by
          intro s h x
          induction s using Finset.induction_on with
          | empty => simp
          | @insert b s hb ih => simp [Finset.sum_insert hb, AddMonoidAlgebra.coeff_add]
        have hf : f = ∑ a ∈ f.coeff.support, AddMonoidAlgebra.single a (f.coeff a) := by
          ext x
          change f.coeff x = (∑ a ∈ f.coeff.support, AddMonoidAlgebra.single a (f.coeff a)).coeff x
          rw [hsum_coeff]
          by_cases hx : x ∈ f.coeff.support
          · rw [Finset.sum_eq_single x]
            · change f.coeff x = Finsupp.single x (f.coeff x) x; simp
            · intro y _ hy; change Finsupp.single y (f.coeff y) x = 0; simp [hy]
            · intro h; exact absurd hx h
          · rw [Finsupp.mem_support_iff, not_not] at hx
            rw [hx]
            exact (Finset.sum_eq_zero fun y hy => by
              have hne : y ≠ x := fun heq => by
                subst heq; exact absurd hy (by simp [Finsupp.mem_support_iff, hx])
              change Finsupp.single y (f.coeff y) x = 0; simp [hne]).symm
        conv_lhs => rw [hf, map_sum, Finset.sum_mul]
        rw [hsum_coeff]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hant_s : antipode1 (AddMonoidAlgebra.single a (f.coeff a)) =
            AddMonoidAlgebra.single (-a) (f.coeff a) := by
          unfold antipode1
          rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
          rfl
        rw [hant_s]
        have hsmul_single : AddMonoidAlgebra.single (-a) (f.coeff a) * g =
            f.coeff a • (AddMonoidAlgebra.single (-a) (1 : ZMod 2) * g) := by
          rw [show AddMonoidAlgebra.single (-a) (f.coeff a) =
              f.coeff a • AddMonoidAlgebra.single (-a) (1 : ZMod 2) by
            ext k; change Finsupp.single (-a) (f.coeff a) k = f.coeff a * Finsupp.single (-a) 1 k
            by_cases hk : k = -a <;> simp [hk]]
          rw [Algebra.smul_mul_assoc]
        rw [hsmul_single]
        change f.coeff a * (AddMonoidAlgebra.single (-a) (1 : ZMod 2) * g).coeff 0 =
          f.coeff a * g.coeff a
        have hcoeff0 : (AddMonoidAlgebra.single (-a) (1 : ZMod 2) * g).coeff 0 = g.coeff a := by
          have hg : g = ∑ b ∈ g.coeff.support, AddMonoidAlgebra.single b (g.coeff b) := by
            ext x
            change g.coeff x = (∑ b ∈ g.coeff.support, AddMonoidAlgebra.single b (g.coeff b)).coeff x
            rw [hsum_coeff]
            by_cases hx : x ∈ g.coeff.support
            · rw [Finset.sum_eq_single x]
              · change g.coeff x = Finsupp.single x (g.coeff x) x; simp
              · intro y _ hy; change Finsupp.single y (g.coeff y) x = 0; simp [hy]
              · intro h; exact absurd hx h
            · rw [Finsupp.mem_support_iff, not_not] at hx
              rw [hx]
              exact (Finset.sum_eq_zero fun y hy => by
                have hne : y ≠ x := fun heq => by
                  subst heq; exact absurd hy (by simp [Finsupp.mem_support_iff, hx])
                change Finsupp.single y (g.coeff y) x = 0; simp [hne]).symm
          conv_lhs => rw [hg, Finset.mul_sum]
          rw [hsum_coeff]
          by_cases ha : a ∈ g.coeff.support
          · rw [Finset.sum_eq_single a]
            · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
              change Finsupp.single (0 : ℤ) (g.coeff a) 0 = g.coeff a; simp
            · intro b _ hb
              rw [AddMonoidAlgebra.single_mul_single, one_mul]
              change Finsupp.single (-a + b) (g.coeff b) 0 = 0
              have hne : -a + b ≠ 0 := by omega
              simp [hne]
            · intro h; exact absurd ha h
          · rw [Finsupp.mem_support_iff, not_not] at ha
            rw [ha]
            refine Finset.sum_eq_zero fun b hb => ?_
            rw [AddMonoidAlgebra.single_mul_single, one_mul]
            change Finsupp.single (-a + b) (g.coeff b) 0 = 0
            have hne : -a + b ≠ 0 := fun heq => by
              have hba : b = a := by omega
              subst hba; exact absurd hb (by simp [Finsupp.mem_support_iff, ha])
            simp [hne]
        rw [hcoeff0]
      exact hmul
    rw [hrhs]
    calc ∑ s : RingSite L,
          (∑ a ∈ f.coeff.support, if (a : ZMod L) = s 0 then f.coeff a else 0) *
          (∑ b ∈ g.coeff.support, if (b : ZMod L) = s 0 then g.coeff b else 0)
        = ∑ s : RingSite L, ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
            if (a : ZMod L) = s 0 ∧ (b : ZMod L) = s 0 then f.coeff a * g.coeff b else 0 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            by_cases ha : (a : ZMod L) = s 0 <;> by_cases hb : (b : ZMod L) = s 0 <;> simp [ha, hb]
      _ = ∑ a ∈ f.coeff.support, ∑ s : RingSite L, ∑ b ∈ g.coeff.support,
            if (a : ZMod L) = s 0 ∧ (b : ZMod L) = s 0 then f.coeff a * g.coeff b else 0 :=
            Finset.sum_comm
      _ = ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support, ∑ s : RingSite L,
            if (a : ZMod L) = s 0 ∧ (b : ZMod L) = s 0 then f.coeff a * g.coeff b else 0 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
            if a = b then f.coeff a * g.coeff b else 0 := by
            refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
            rw [Finset.sum_eq_single (fun _ => (a : ZMod L))]
            · have hiff := hinj a ha b hb
              by_cases hab : a = b
              · simp [hab]
              · simp [hab, mt hiff.mp hab, eq_comm]
            · intro s _ hs
              have hne : (a : ZMod L) ≠ s 0 := fun heq => hs (by funext i; fin_cases i; exact heq.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ a ∈ f.coeff.support, f.coeff a * g.coeff a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hga : a ∈ g.coeff.support
            · rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hb; simp [Ne.symm hb]
              · intro h; exact absurd hga h
            · rw [Finsupp.mem_support_iff, not_not] at hga
              rw [hga, mul_zero]
              refine Finset.sum_eq_zero fun b hb => ?_
              have hne : a ≠ b := fun heq => by
                subst heq; exact absurd hb (by simp [Finsupp.mem_support_iff, hga])
              simp [hne]
  rw [Finset.sum_add_distrib,
      hsum_term (u 0) (w 1) (fun a ha b hb => hmod_inj a (Finset.mem_union_left _ ha) b (Finset.mem_union_right _ hb)),
      hsum_term (u 1) (w 0) (fun a ha b hb => hmod_inj a (Finset.mem_union_right _ ha) b (Finset.mem_union_left _ hb))]
  unfold kiLambda
  simp [AddMonoidAlgebra.coeff_add]

/-- Elementary Cauchy-Schwarz clique bound on a finite Hilbert space:
if `A : Fin K → Matrix α α ℂ` are pairwise anticommuting Hermitian involutions,
`ψ` is a unit vector, and `expectVal ψ (A i) = μ` for all `i`, then `‖μ‖ ^ 2 ≤ 1 / K`. -/
lemma ring_clique_bound {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ} (hK : 1 ≤ K)
    (A : Fin K → Matrix α α ℂ)
    (ψ : α → ℂ) (μ : ℂ)
    (hunit : ∑ b, ‖ψ b‖ ^ 2 = 1)
    (hherm : ∀ i, (A i)ᴴ = A i)
    (hsq : ∀ i, A i * A i = 1)
    (hanti : ∀ i j, i ≠ j → A i * A j = -(A j * A i))
    (hval : ∀ i, expectVal ψ (A i) = μ) :
    ‖μ‖ ^ 2 ≤ 1 / (K : ℝ) := by
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Q : Matrix α α ℂ := ∑ i : Fin K, A i
  have hQ_herm : Qᴴ = Q := by
    simp only [Q, Matrix.conjTranspose_sum, hherm]
  have hQ_sq : Q * Q = (K : ℂ) • (1 : Matrix α α ℂ) := by
    have hqq : Q * Q = ∑ i : Fin K, ∑ j : Fin K, A i * A j := by
      simp only [Q, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : (2 : ℂ) • ∑ i : Fin K, ∑ j : Fin K, A i * A j =
        (2 : ℂ) • ∑ i : Fin K, A i * A i := by
      have hsym : ∑ i : Fin K, ∑ j : Fin K, A i * A j =
          ∑ i : Fin K, ∑ j : Fin K, A j * A i := by
        rw [Finset.sum_comm]
      calc (2 : ℂ) • ∑ i : Fin K, ∑ j : Fin K, A i * A j
          = (∑ i : Fin K, ∑ j : Fin K, A i * A j) +
            (∑ i : Fin K, ∑ j : Fin K, A j * A i) := by rw [two_smul, hsym]
        _ = ∑ i : Fin K, ∑ j : Fin K, (A i * A j + A j * A i) := by
            simp_rw [← Finset.sum_add_distrib]
        _ = ∑ i : Fin K, (A i * A i + A i * A i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · intro j _ hj; rw [hanti i j (Ne.symm hj), neg_add_cancel]
            · intro h; exact absurd (Finset.mem_univ i) h
        _ = (2 : ℂ) • ∑ i : Fin K, A i * A i := by
            simp_rw [← two_smul ℂ, ← Finset.smul_sum]
    have heq : ∑ i : Fin K, ∑ j : Fin K, A i * A j = ∑ i : Fin K, A i * A i :=
      smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2
    rw [hqq, heq]
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul]
  let R : Matrix α α ℂ := (K : ℂ)⁻¹ • Q - μ • (1 : Matrix α α ℂ)
  have hnonneg : 0 ≤ (expectVal ψ (Rᴴ * R)).re := by
    have heq : expectVal ψ (Rᴴ * R) = ∑ c, ((‖(R.mulVec ψ) c‖ ^ 2 : ℝ) : ℂ) := by
      calc expectVal ψ (Rᴴ * R)
          = ∑ b, ∑ b', ∑ c, starRingEnd ℂ (ψ b) * (Rᴴ b c * R c b') * ψ b' := by
              unfold expectVal
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
              simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        _ = ∑ c, ∑ b, ∑ b', (starRingEnd ℂ (ψ b) * Rᴴ b c) * (R c b' * ψ b') := by
              calc ∑ b, ∑ b', ∑ c, starRingEnd ℂ (ψ b) * (Rᴴ b c * R c b') * ψ b'
                  = ∑ b, ∑ c, ∑ b', starRingEnd ℂ (ψ b) * (Rᴴ b c * R c b') * ψ b' := by
                      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
                _ = ∑ c, ∑ b, ∑ b', starRingEnd ℂ (ψ b) * (Rᴴ b c * R c b') * ψ b' :=
                      Finset.sum_comm
                _ = _ := by
                      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
                        Finset.sum_congr rfl fun b' _ => by ring
        _ = ∑ c, (∑ b, starRingEnd ℂ (ψ b) * Rᴴ b c) * (∑ b', R c b' * ψ b') := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ c, starRingEnd ℂ ((R.mulVec ψ) c) * ((R.mulVec ψ) c) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              have h1 : ∑ b', R c b' * ψ b' = (R.mulVec ψ) c := rfl
              have h2 : ∑ b, starRingEnd ℂ (ψ b) * Rᴴ b c = starRingEnd ℂ ((R.mulVec ψ) c) := by
                have := congr_arg (starRingEnd ℂ) h1
                simp only [map_sum, map_mul, Matrix.conjTranspose_apply] at this ⊢
                rw [← this]
                refine Finset.sum_congr rfl fun b _ => mul_comm _ _
              rw [h1, h2]
        _ = ∑ c, ((‖(R.mulVec ψ) c‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun c _ => by rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [heq, Complex.re_sum]
    refine Finset.sum_nonneg fun c _ => by rw [Complex.ofReal_re]; positivity
  have hexp_1 : expectVal ψ 1 = 1 := by
    calc expectVal ψ 1 = ∑ b, starRingEnd ℂ (ψ b) * ψ b := by simp [expectVal, Matrix.one_apply]
      _ = ((∑ b, ‖ψ b‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun b _ => by rw [Complex.conj_mul', Complex.ofReal_pow]
      _ = 1 := by rw [hunit]; norm_num
  have hexp_Q : expectVal ψ Q = (K : ℂ) * μ := by
    calc expectVal ψ Q = ∑ i : Fin K, expectVal ψ (A i) := by
            simp only [Q, expectVal, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
            calc ∑ b, ∑ b', ∑ i : Fin K, starRingEnd ℂ (ψ b) * A i b b' * ψ b'
                = ∑ b, ∑ i : Fin K, ∑ b', starRingEnd ℂ (ψ b) * A i b b' * ψ b' := by
                    refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
              _ = ∑ i : Fin K, ∑ b, ∑ b', starRingEnd ℂ (ψ b) * A i b b' * ψ b' :=
                    Finset.sum_comm
      _ = (K : ℂ) * μ := by simp_rw [hval, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hexp_add : ∀ X Y : Matrix α α ℂ, expectVal ψ (X + Y) = expectVal ψ X + expectVal ψ Y := by
    intro X Y; simp [expectVal, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have hexp_sub : ∀ X Y : Matrix α α ℂ, expectVal ψ (X - Y) = expectVal ψ X - expectVal ψ Y := by
    intro X Y; simp [expectVal, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hexp_smul : ∀ (c : ℂ) (X : Matrix α α ℂ), expectVal ψ (c • X) = c * expectVal ψ X := by
    intro c X; simp only [expectVal, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
  have hRR : Rᴴ * R = (K : ℂ)⁻¹ • (1 : Matrix α α ℂ) -
      ((K : ℂ)⁻¹ * μ) • Q - ((K : ℂ)⁻¹ * starRingEnd ℂ μ) • Q +
      (starRingEnd ℂ μ * μ) • (1 : Matrix α α ℂ) := by
    have hRh : Rᴴ = (K : ℂ)⁻¹ • Q - starRingEnd ℂ μ • (1 : Matrix α α ℂ) := by
      simp [R, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hQ_herm, Matrix.conjTranspose_one]
    rw [hRh]
    calc ((K : ℂ)⁻¹ • Q - starRingEnd ℂ μ • 1) * ((K : ℂ)⁻¹ • Q - μ • 1)
        = (K : ℂ)⁻¹ • Q * ((K : ℂ)⁻¹ • Q) - (K : ℂ)⁻¹ • Q * (μ • 1) -
          (starRingEnd ℂ μ • 1) * ((K : ℂ)⁻¹ • Q) + (starRingEnd ℂ μ • 1) * (μ • 1) := by
            rw [sub_mul, mul_sub, mul_sub]; abel
      _ = ((K : ℂ)⁻¹ * (K : ℂ)⁻¹) • (Q * Q) - ((K : ℂ)⁻¹ * μ) • Q -
          ((K : ℂ)⁻¹ * starRingEnd ℂ μ) • Q + (starRingEnd ℂ μ * μ) • 1 := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.one_mul]
            rw [mul_comm μ (K : ℂ)⁻¹, mul_comm μ (starRingEnd ℂ μ)]
      _ = (K : ℂ)⁻¹ • 1 - ((K : ℂ)⁻¹ * μ) • Q - ((K : ℂ)⁻¹ * starRingEnd ℂ μ) • Q +
          (starRingEnd ℂ μ * μ) • 1 := by
            rw [hQ_sq, smul_smul, show (K : ℂ)⁻¹ * (K : ℂ)⁻¹ * (K : ℂ) = (K : ℂ)⁻¹ by field_simp [hK_ne]]
  rw [hRR, hexp_add, hexp_sub, hexp_sub, hexp_smul, hexp_smul, hexp_smul, hexp_smul,
      hexp_1, hexp_Q] at hnonneg
  have hμ_star : starRingEnd ℂ μ = μ := by
    have h0 := hval ⟨0, by omega⟩
    rw [← h0]
    simp only [expectVal, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    have hhb : starRingEnd ℂ (A ⟨0, by omega⟩ b' b) = A ⟨0, by omega⟩ b b' := by
      have := congr_fun (congr_fun (hherm ⟨0, by omega⟩) b) b'
      simpa [Matrix.conjTranspose_apply] using this
    rw [hhb]; ring
  have hsimpl : (K : ℂ)⁻¹ * 1 - (K : ℂ)⁻¹ * μ * ((K : ℂ) * μ) -
      (K : ℂ)⁻¹ * starRingEnd ℂ μ * ((K : ℂ) * μ) + starRingEnd ℂ μ * μ * 1 =
      (K : ℂ)⁻¹ - starRingEnd ℂ μ * μ := by
    rw [hμ_star]
    field_simp [hK_ne]
    ring
  rw [hsimpl] at hnonneg
  have hμ_re : ((K : ℂ)⁻¹ - starRingEnd ℂ μ * μ).re = 1 / (K : ℝ) - ‖μ‖ ^ 2 := by
    have hinv : (K : ℂ)⁻¹ = ((1 / (K : ℝ) : ℝ) : ℂ) := by
      push_cast; simp [one_div]
    rw [hinv, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re]
  linarith

end RingAlgebra

/-! ## 4. Case 2 (Thermal): Infinite-Chain Vanishing and Finite-Ring Decay -/

section Case2Thermal

/-- Balanced base-4 sum over `s : Fin J → Bool`: `∑ i, (if s i then 4^i else 0)`. -/
noncomputable def balancedSum (J : ℕ) (s : Fin J → Bool) : ℤ :=
  ∑ i : Fin J, if s i then (4 : ℤ) ^ i.val else 0

lemma balancedSum_succ (J : ℕ) (s : Fin (J + 1) → Bool) :
    balancedSum (J + 1) s =
    (if s 0 then (1 : ℤ) else 0) + 4 * balancedSum J (fun i => s i.succ) := by
  unfold balancedSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : s i.succ <;> simp [h]

lemma balancedSum_diff_props (J : ℕ) (s t : Fin J → Bool) :
    (s ≠ t → balancedSum J s - balancedSum J t ≠ 0) ∧
    IsBalancedBase4 (balancedSum J s - balancedSum J t) ∧
    3 * (balancedSum J s - balancedSum J t).natAbs ≤ 4 ^ J - 1 := by
  induction J with
  | zero =>
    refine ⟨fun h => absurd (funext fun i => Fin.elim0 i) h, ?_, ?_⟩
    · simp [balancedSum]; exact IsBalancedBase4.zero
    · simp [balancedSum]
  | succ J ih =>
    let s' : Fin J → Bool := fun i => s i.succ
    let t' : Fin J → Bool := fun i => t i.succ
    have hih := ih s' t'
    have hdecomp : balancedSum (J + 1) s - balancedSum (J + 1) t =
        4 * (balancedSum J s' - balancedSum J t') +
          ((if s 0 then (1 : ℤ) else 0) - (if t 0 then (1 : ℤ) else 0)) := by
      rw [balancedSum_succ J s, balancedSum_succ J t]; ring
    set d' := balancedSum J s' - balancedSum J t'
    set r : ℤ := (if s 0 then (1 : ℤ) else 0) - (if t 0 then (1 : ℤ) else 0)
    have hr_cases : r = 0 ∨ r = 1 ∨ r = -1 := by
      dsimp [r]; cases s 0 <;> cases t 0 <;> simp
    have hr_abs : r.natAbs ≤ 1 := by
      rcases hr_cases with h | h | h <;> rw [h] <;> decide
    refine ⟨?_, ?_, ?_⟩
    · intro hne
      rw [hdecomp]
      by_cases h0 : s 0 = t 0
      · have hr0 : r = 0 := by simp [r, h0]
        have hne' : s' ≠ t' := fun heq => hne (funext fun i => by
          cases i using Fin.cases with
          | zero => exact h0
          | succ j => exact congr_fun heq j)
        rw [hr0, add_zero]
        have := hih.1 hne'
        omega
      · rcases hr_cases with hr0 | hr1 | hrm1
        · exfalso; dsimp [r] at hr0; cases hs0 : s 0 <;> cases ht0 : t 0 <;> simp_all
        · rw [hr1]; omega
        · rw [hrm1]; omega
    · rw [hdecomp, add_comm]
      have hr_bal : r = -1 ∨ r = 0 ∨ r = 1 := by
        rcases hr_cases with h | h | h <;> simp [h]
      exact IsBalancedBase4.step r hr_bal d' hih.2.1
    · rw [hdecomp]
      have htri : (4 * d' + r).natAbs ≤ 4 * d'.natAbs + r.natAbs := by omega
      have h4pow : 4 ^ (J + 1) = 4 * 4 ^ J := by ring
      have hpos : 1 ≤ 4 ^ J := Nat.one_le_pow _ _ (by norm_num)
      omega

/-- Support of `kiMatrix.mulVec u` expands by at most `1` on each side. -/
lemma kiSupport_kiMatrix_mulVec (u : Fin 2 → Laurent1) (b : ℤ)
    (hb : b ∈ kiSupport (kiMatrix.mulVec u)) :
    ∃ a ∈ kiSupport u, (b - a).natAbs ≤ 1 := by
  have h0 : (kiMatrix.mulVec u) 0 = u 0 + u 1 := by
    simp [Matrix.mulVec, dotProduct, kiMatrix, Fin.sum_univ_two]
  have h1 : (kiMatrix.mulVec u) 1 = kiTrace * u 0 + (kiTrace + 1) * u 1 := by
    simp [Matrix.mulVec, dotProduct, kiMatrix, Fin.sum_univ_two]
  have hmem_add : ∀ f g : Laurent1, b ∈ (f + g).coeff.support →
      b ∈ f.coeff.support ∨ b ∈ g.coeff.support := by
    intro f g h
    rw [Finsupp.mem_support_iff] at h
    by_contra hnot; push Not at hnot
    simp only [Finsupp.mem_support_iff, not_not] at hnot
    exact h (by simp [AddMonoidAlgebra.coeff_add, hnot.1, hnot.2])
  have hmem_kiTrace : ∀ f : Laurent1, b ∈ (kiTrace * f).coeff.support →
      ∃ a ∈ f.coeff.support, (b - a).natAbs ≤ 1 := by
    intro f h
    rw [Finsupp.mem_support_iff, kiTrace_mul_coeff] at h
    by_contra hall; push Not at hall
    have hnot : ∀ a : ℤ, (b - a).natAbs ≤ 1 → f.coeff a = 0 := by
      intro a ha
      by_contra hne
      have := hall a (Finsupp.mem_support_iff.mpr hne)
      omega
    rw [hnot (b + 1) (by omega), hnot b (by omega), hnot (b - 1) (by omega)] at h
    simp at h
  simp only [kiSupport, Finset.mem_union] at hb ⊢
  rcases hb with hb0 | hb1
  · rw [h0] at hb0
    rcases hmem_add _ _ hb0 with h | h
    · exact ⟨b, Or.inl h, by omega⟩
    · exact ⟨b, Or.inr h, by omega⟩
  · rw [h1] at hb1
    rcases hmem_add _ _ hb1 with h | h
    · rcases hmem_kiTrace (u 0) h with ⟨a, ha, hdist⟩
      exact ⟨a, Or.inl ha, hdist⟩
    · rw [add_mul, one_mul] at h
      rcases hmem_add _ _ h with ht | hu
      · rcases hmem_kiTrace (u 1) ht with ⟨a, ha, hdist⟩
        exact ⟨a, Or.inr ha, hdist⟩
      · exact ⟨b, Or.inr hu, by omega⟩

/-- Support of `(kiMatrixPow k).mulVec u` for `k : ℕ` expands by at most `k`. -/
lemma kiSupport_kiMatrixPow_mulVec (k : ℕ) (u : Fin 2 → Laurent1) (b : ℤ)
    (hb : b ∈ kiSupport ((kiMatrixPow (k : ℤ)).mulVec u)) :
    ∃ a ∈ kiSupport u, (b - a).natAbs ≤ k := by
  induction k generalizing b with
  | zero =>
    simp only [kiMatrixPow] at hb
    rw [pow_zero, Matrix.one_mulVec] at hb
    exact ⟨b, hb, by omega⟩
  | succ k ih =>
    have hstep : (kiMatrixPow ((k + 1 : ℕ) : ℤ)).mulVec u =
        kiMatrix.mulVec ((kiMatrixPow (k : ℤ)).mulVec u) := by
      change (kiMatrix ^ (k + 1)).mulVec u = kiMatrix.mulVec ((kiMatrix ^ k).mulVec u)
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hstep] at hb
    rcases kiSupport_kiMatrix_mulVec _ b hb with ⟨c, hc, hbc⟩
    rcases ih c hc with ⟨a, ha, hca⟩
    exact ⟨a, ha, by omega⟩

/-- Support of `(kiMatrixPow (-k)).mulVec u` for `k : ℕ` expands by at most `k`. -/
lemma kiSupport_kiMatrixPow_neg_mulVec (k : ℕ) (u : Fin 2 → Laurent1) (b : ℤ)
    (hb : b ∈ kiSupport ((kiMatrixPow (-(k : ℤ))).mulVec u)) :
    ∃ a ∈ kiSupport u, (b - a).natAbs ≤ k := by
  let kiInv : Matrix (Fin 2) (Fin 2) Laurent1 :=
    Matrix.of fun i j => match i, j with
      | 0, 0 => kiTrace + 1 | 0, 1 => 1 | 1, 0 => kiTrace | 1, 1 => 1
  have hkiInv : ∀ w : Fin 2 → Laurent1, ∀ x ∈ kiSupport (kiInv.mulVec w),
      ∃ y ∈ kiSupport w, (x - y).natAbs ≤ 1 := by
    intro w x hx
    have h0 : (kiInv.mulVec w) 0 = (kiTrace + 1) * w 0 + w 1 := by
      simp [Matrix.mulVec, dotProduct, kiInv, Fin.sum_univ_two]
    have h1 : (kiInv.mulVec w) 1 = kiTrace * w 0 + w 1 := by
      simp [Matrix.mulVec, dotProduct, kiInv, Fin.sum_univ_two]
    have hmem_add : ∀ f g : Laurent1, x ∈ (f + g).coeff.support →
        x ∈ f.coeff.support ∨ x ∈ g.coeff.support := by
      intro f g h
      rw [Finsupp.mem_support_iff] at h
      by_contra hnot; push Not at hnot
      simp only [Finsupp.mem_support_iff, not_not] at hnot
      exact h (by simp [AddMonoidAlgebra.coeff_add, hnot.1, hnot.2])
    have hmem_kiTrace : ∀ f : Laurent1, x ∈ (kiTrace * f).coeff.support →
        ∃ y ∈ f.coeff.support, (x - y).natAbs ≤ 1 := by
      intro f h
      rw [Finsupp.mem_support_iff, kiTrace_mul_coeff] at h
      by_contra hall; push Not at hall
      have hnot : ∀ y : ℤ, (x - y).natAbs ≤ 1 → f.coeff y = 0 := by
        intro y hy
        by_contra hne
        have := hall y (Finsupp.mem_support_iff.mpr hne)
        omega
      rw [hnot (x + 1) (by omega), hnot x (by omega), hnot (x - 1) (by omega)] at h
      simp at h
    simp only [kiSupport, Finset.mem_union] at hx ⊢
    rcases hx with hx0 | hx1
    · rw [h0] at hx0
      rcases hmem_add _ _ hx0 with h | h
      · rw [add_mul, one_mul] at h
        rcases hmem_add _ _ h with ht | hw
        · rcases hmem_kiTrace (w 0) ht with ⟨y, hy, hdist⟩
          exact ⟨y, Or.inl hy, hdist⟩
        · exact ⟨x, Or.inl hw, by omega⟩
      · exact ⟨x, Or.inr h, by omega⟩
    · rw [h1] at hx1
      rcases hmem_add _ _ hx1 with h | h
      · rcases hmem_kiTrace (w 0) h with ⟨y, hy, hdist⟩
        exact ⟨y, Or.inl hy, hdist⟩
      · exact ⟨x, Or.inr h, by omega⟩
  induction k generalizing b with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, kiMatrixPow] at hb
    rw [pow_zero, Matrix.one_mulVec] at hb
    exact ⟨b, hb, by omega⟩
  | succ k ih =>
    have hstep : (kiMatrixPow (-((k + 1 : ℕ) : ℤ))).mulVec u =
        kiInv.mulVec ((kiMatrixPow (-(k : ℤ))).mulVec u) := by
      have h1 : kiMatrixPow (-((k + 1 : ℕ) : ℤ)) = kiInv ^ (k + 1) := by
        unfold kiMatrixPow; rfl
      have h2 : kiMatrixPow (-(k : ℤ)) = kiInv ^ k := by
        cases k with
        | zero => simp [kiMatrixPow]
        | succ k' => unfold kiMatrixPow; rfl
      rw [h1, h2, pow_succ', Matrix.mulVec_mulVec]
    rw [hstep] at hb
    rcases hkiInv _ b hb with ⟨c, hc, hbc⟩
    rcases ih c hc with ⟨a, ha, hca⟩
    exact ⟨a, ha, by omega⟩

/-- Support of `(kiMatrixPow k).mulVec u` for any integer `k` expands by at most `k.natAbs`. -/
lemma kiSupport_kiMatrixPow_int_mulVec (k : ℤ) (u : Fin 2 → Laurent1) (b : ℤ)
    (hb : b ∈ kiSupport ((kiMatrixPow k).mulVec u)) :
    ∃ a ∈ kiSupport u, (b - a).natAbs ≤ k.natAbs := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    simpa using kiSupport_kiMatrixPow_mulVec k u b hb
  · have hneg : 0 ≤ -k := by omega
    have heq : k = -((-k).toNat : ℤ) := by omega
    rw [heq] at hb
    have := kiSupport_kiMatrixPow_neg_mulVec (-k).toNat u b hb
    rcases this with ⟨a, ha, hdist⟩
    exact ⟨a, ha, by omega⟩


end Case2Thermal
end CliffordETH
