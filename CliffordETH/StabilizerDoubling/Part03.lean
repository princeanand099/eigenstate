import ChallengeDefs
import CliffordETH.CartierChevalley
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import CliffordETH.StabilizerDoubling.Part02

namespace CliffordETH
open scoped Matrix ComplexOrder
section FiniteTorus
variable {ℓ d m : ℕ}
/-- For `v ≠ 0` supported in `[0, p)^d`, on any `p`-divisible torus with `2p ≤ L₀`,
the doubled operator `torusWeyl ℓ m L (doubleOp hd p v)` is not the identity. -/
lemma torusWeyl_doubleOp_ne_one [Fact (Nat.Prime ℓ)] (hd : 1 ≤ d)
    (v : PauliVec ℓ d m) (hv_ne : v ≠ 0) (p : ℕ) (hp : 0 < p)
    (hsupp : ∀ i a, a ∈ (v i).coeff.support → ∀ coord : Fin d, 0 ≤ a coord ∧ a coord < (p : ℤ))
    (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (hdiv : ∀ i, p ∣ L i) (hL0 : 2 * p ≤ L ⟨0, by omega⟩) :
    torusWeyl ℓ m L (doubleOp hd p v) ≠ 1 := by
  have hL_ge_p : ∀ i : Fin d, p ≤ L i := fun i => Nat.le_of_dvd (NeZero.pos (L i)) (hdiv i)
  have hex : ∃ i : Fin m ⊕ Fin m, ∃ a ∈ (v i).coeff.support, (v i).coeff a ≠ 0 := by
    by_contra h
    push Not at h
    apply hv_ne; funext i
    ext a
    by_cases ha : a ∈ (v i).coeff.support
    · exact h i a ha
    · exact Finsupp.notMem_support_iff.mp ha
  obtain ⟨i₀, a₀, ha₀_mem, ha₀_ne⟩ := hex
  let s₀ : TorusSite L := fun coord => (a₀ coord : ZMod (L coord))
  have hfold_v : ∀ (i : Fin m ⊕ Fin m), foldCoord L (v i) s₀ = (v i).coeff a₀ := by
    intro i
    unfold foldCoord
    by_cases hmem : a₀ ∈ (v i).coeff.support
    · rw [Finset.sum_eq_single a₀]
      · simp [s₀]
      · intro a ha hne
        refine ite_eq_right ?_
        intro hmod
        apply hne; funext coord
        have hb1 := hsupp i a ha coord
        have hb2 := hsupp i₀ a₀ ha₀_mem coord
        have hdvd : (L coord : ℤ) ∣ (a coord - a₀ coord) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod coord, sub_self]
        have hLp : (p : ℤ) ≤ (L coord : ℤ) := by exact_mod_cast hL_ge_p coord
        obtain ⟨k, hk⟩ := hdvd
        have hk0 : k = 0 := by
          by_contra hk_ne
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt <;> nlinarith
        subst hk0; simp at hk; omega
      · intro h; exact absurd hmem h
    · rw [Finsupp.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero; intro a ha
      refine ite_eq_right ?_
      intro hmod
      have heq : a = a₀ := by
        funext coord
        have hb1 := hsupp i a ha coord
        have hb2 := hsupp i₀ a₀ ha₀_mem coord
        have hdvd : (L coord : ℤ) ∣ (a coord - a₀ coord) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod coord, sub_self]
        have hLp : (p : ℤ) ≤ (L coord : ℤ) := by exact_mod_cast hL_ge_p coord
        obtain ⟨k, hk⟩ := hdvd
        have hk0 : k = 0 := by
          by_contra hk_ne
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt <;> nlinarith
        subst hk0; simp at hk; omega
      exact hmem (heq ▸ ha)
  have hfold_sh : ∀ (i : Fin m ⊕ Fin m),
      foldCoord L (shiftVec (axisVec d hd p) v i) s₀ = 0 := by
    intro i
    simp only [shiftVec, foldCoord_shift]
    unfold foldCoord
    apply Finset.sum_eq_zero; intro a ha
    refine ite_eq_right ?_
    intro hmod
    have h0 := hmod ⟨0, by omega⟩
    simp only [s₀, axisVec] at h0
    have hax : (if (⟨0, by omega⟩ : Fin d) = ⟨0, by omega⟩ then (p : ℤ) else 0) = (p : ℤ) :=
      ite_eq_left rfl
    have hdvd : (L ⟨0, by omega⟩ : ℤ) ∣ (a ⟨0, by omega⟩ - (a₀ ⟨0, by omega⟩ - (p : ℤ))) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sub, h0]
      simp
    have hb1 := hsupp i a ha ⟨0, by omega⟩
    have hb2 := hsupp i₀ a₀ ha₀_mem ⟨0, by omega⟩
    have hL0' : 2 * (p : ℤ) ≤ (L ⟨0, by omega⟩ : ℤ) := by exact_mod_cast hL0
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by
      by_contra hk_ne
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt <;> nlinarith
    subst hk0; simp at hk; omega
  apply torusWeyl_ne_one_of_fold_ne_zero L
  cases i₀ with
  | inl q =>
    refine ⟨s₀, q, Or.inl ?_⟩
    rw [doubleOp_apply, sub_eq_add_neg, Pi.add_apply, Pi.neg_apply,
      foldCoord_add, foldCoord_neg, hfold_v, hfold_sh, neg_zero, add_zero]
    exact ha₀_ne
  | inr q =>
    refine ⟨s₀, q, Or.inr ?_⟩
    rw [doubleOp_apply, sub_eq_add_neg, Pi.add_apply, Pi.neg_apply,
      foldCoord_add, foldCoord_neg, hfold_v, hfold_sh, neg_zero, add_zero]
    exact ha₀_ne

/-- A matrix commuting with all `torusWeyl` operators is a scalar multiple of the identity. -/
lemma commutes_all_torusWeyl_is_scalar [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (W : TorusOp ℓ m L)
    (hcomm : ∀ v : PauliVec ℓ d m, W * torusWeyl ℓ m L v = torusWeyl ℓ m L v * W) :
    ∃ c : ℂ, W = c • (1 : TorusOp ℓ m L) := by
  let singleX : TorusSite L × Fin m → PauliVec ℓ d m := fun sq i =>
    match i with
    | Sum.inl q => if q = sq.2 then shiftMonomial (fun coord => ((sq.1 coord).val : ℤ)) else 0
    | Sum.inr _ => 0
  let singleZ : TorusSite L × Fin m → PauliVec ℓ d m := fun sq i =>
    match i with
    | Sum.inl _ => 0
    | Sum.inr q => if q = sq.2 then shiftMonomial (fun coord => ((sq.1 coord).val : ℤ)) else 0
  have hfold_sm : ∀ (s₀ s : TorusSite L),
      foldCoord L (shiftMonomial (fun coord => ((s₀ coord).val : ℤ)) : LaurentPoly ℓ d) s =
        if s = s₀ then 1 else 0 := by
    intro s₀ s
    unfold foldCoord shiftMonomial
    have hsup : (AddMonoidAlgebra.single (fun coord => ((s₀ coord).val : ℤ)) (1 : ZMod ℓ)).coeff.support =
        {fun coord => ((s₀ coord).val : ℤ)} := by
      ext a
      simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
      constructor
      · intro h
        by_contra hne
        apply h
        change Finsupp.single (fun coord => ((s₀ coord).val : ℤ)) (1 : ZMod ℓ) a = 0
        exact Finsupp.single_eq_of_ne hne
      · intro ha; subst ha
        change Finsupp.single (fun coord => ((s₀ coord).val : ℤ)) (1 : ZMod ℓ) _ ≠ 0
        rw [Finsupp.single_eq_same]
        exact one_ne_zero
    rw [hsup, Finset.sum_singleton]
    have hiff : (∀ i, (((s₀ i).val : ℤ) : ZMod (L i)) = s i) ↔ s = s₀ := by
      constructor
      · intro h; funext i; exact (h i).symm.trans (by simp)
      · intro h i; rw [h]; simp
    by_cases hs : s = s₀
    · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
      change Finsupp.single (fun coord => ((s₀ coord).val : ℤ)) (1 : ZMod ℓ) _ = 1
      exact Finsupp.single_eq_same
    · rw [ite_eq_right (mt hiff.mp hs), ite_eq_right hs]
  have hZ_entry : ∀ (sq : TorusSite L × Fin m) (b' b : TorusBasis ℓ m L),
      torusWeyl ℓ m L (singleZ sq) b' b = if b' = b then omega ℓ ^ (b sq).val else 0 := by
    intro sq b' b
    unfold torusWeyl
    by_cases h : b' = b
    · subst h; rw [ite_eq_left rfl]
      rw [Finset.prod_eq_single sq.1]
      · rw [Finset.prod_eq_single sq.2]
        · dsimp only [singleZ]
          rw [ite_eq_left rfl, foldCoord_zero, hfold_sm, ite_eq_left rfl]
          unfold singleQuditWeyl
          rw [add_zero, ite_eq_left rfl]
          split_ifs with h2
          · subst h2
            have hval : (b' sq).val = 0 ∨ (b' sq).val = 1 := by
              have hlt := (b' sq).val_lt; omega
            rcases hval with hv | hv
            · rw [hv]; simp
            · rw [hv]; simp [omega_two, ZMod.val_one]
          · simp
        · intro q _ hq
          dsimp only [singleZ]
          rw [ite_eq_right hq, foldCoord_zero, singleQuditWeyl_zero, Matrix.one_apply_eq]
        · intro h; exact absurd (Finset.mem_univ sq.2) h
      · intro s _ hs
        apply Finset.prod_eq_one; intro q _
        dsimp only [singleZ]
        by_cases hq : q = sq.2
        · rw [ite_eq_left hq, foldCoord_zero, hfold_sm, ite_eq_right hs,
            singleQuditWeyl_zero, Matrix.one_apply_eq]
        · rw [ite_eq_right hq, foldCoord_zero, singleQuditWeyl_zero, Matrix.one_apply_eq]
      · intro h; exact absurd (Finset.mem_univ sq.1) h
    · rw [ite_eq_right h]
      obtain ⟨⟨s₁, q₁⟩, hsq⟩ : ∃ x : TorusSite L × Fin m, b' x ≠ b x := by
        by_contra hall; push Not at hall; exact h (funext hall)
      apply Finset.prod_eq_zero (Finset.mem_univ s₁)
      apply Finset.prod_eq_zero (Finset.mem_univ q₁)
      by_cases hs : s₁ = sq.1 ∧ q₁ = sq.2
      · rcases hs with ⟨rfl, rfl⟩
        dsimp only [singleZ]
        rw [ite_eq_left rfl, foldCoord_zero, hfold_sm, ite_eq_left rfl]
        unfold singleQuditWeyl
        rw [add_zero, ite_eq_right hsq]
      · have h0 : foldCoord L (singleZ sq (Sum.inr q₁)) s₁ = 0 := by
          dsimp only [singleZ]
          by_cases hq : q₁ = sq.2
          · rw [ite_eq_left hq, hfold_sm, ite_eq_right (fun h1 => hs ⟨h1, hq⟩)]
          · rw [ite_eq_right hq, foldCoord_zero]
        dsimp only [singleZ]
        rw [foldCoord_zero, show foldCoord L (if q₁ = sq.2 then shiftMonomial fun coord => ((sq.1 coord).val : ℤ) else 0) s₁ = 0 from h0,
          singleQuditWeyl_zero, Matrix.one_apply_ne hsq]
  have hX_entry : ∀ (sq : TorusSite L × Fin m) (b' b : TorusBasis ℓ m L),
      torusWeyl ℓ m L (singleX sq) b' b =
        if b' = Function.update b sq (b sq + 1) then 1 else 0 := by
    intro sq b' b
    unfold torusWeyl
    by_cases h : b' = Function.update b sq (b sq + 1)
    · rw [ite_eq_left h]
      rw [Finset.prod_eq_single sq.1]
      · rw [Finset.prod_eq_single sq.2]
        · have hb' : b' sq = b sq + 1 := by rw [h, Function.update_self]
          dsimp only [singleX]
          rw [ite_eq_left rfl, foldCoord_zero, hfold_sm, ite_eq_left rfl]
          unfold singleQuditWeyl
          rw [ite_eq_left hb']
          split_ifs <;> simp
        · intro q _ hq
          have hb' : b' (sq.1, q) = b (sq.1, q) := by
            rw [h, Function.update_of_ne (fun he => hq (congr_arg Prod.snd he))]
          dsimp only [singleX]
          rw [ite_eq_right hq, foldCoord_zero, singleQuditWeyl_zero, Matrix.one_apply, ite_eq_left hb']
        · intro h; exact absurd (Finset.mem_univ sq.2) h
      · intro s _ hs
        apply Finset.prod_eq_one; intro q _
        have hb' : b' (s, q) = b (s, q) := by
          rw [h, Function.update_of_ne (fun he => hs (congr_arg Prod.fst he))]
        dsimp only [singleX]
        by_cases hq : q = sq.2
        · rw [ite_eq_left hq, foldCoord_zero, hfold_sm, ite_eq_right hs,
            singleQuditWeyl_zero, Matrix.one_apply, ite_eq_left hb']
        · rw [ite_eq_right hq, foldCoord_zero, singleQuditWeyl_zero, Matrix.one_apply, ite_eq_left hb']
      · intro h; exact absurd (Finset.mem_univ sq.1) h
    · rw [ite_eq_right h]
      obtain ⟨⟨s₁, q₁⟩, hsq⟩ : ∃ x : TorusSite L × Fin m, b' x ≠ Function.update b sq (b sq + 1) x := by
        by_contra hall; push Not at hall; exact h (funext hall)
      apply Finset.prod_eq_zero (Finset.mem_univ s₁)
      apply Finset.prod_eq_zero (Finset.mem_univ q₁)
      by_cases hs : s₁ = sq.1 ∧ q₁ = sq.2
      · rcases hs with ⟨rfl, rfl⟩
        rw [Function.update_self] at hsq
        dsimp only [singleX]
        rw [ite_eq_left rfl, foldCoord_zero, hfold_sm, ite_eq_left rfl]
        unfold singleQuditWeyl
        rw [ite_eq_right hsq]
      · have hne_upd : (s₁, q₁) ≠ sq := fun he => hs ⟨congr_arg Prod.fst he, congr_arg Prod.snd he⟩
        rw [Function.update_of_ne hne_upd] at hsq
        have h0 : foldCoord L (singleX sq (Sum.inl q₁)) s₁ = 0 := by
          dsimp only [singleX]
          by_cases hq : q₁ = sq.2
          · rw [ite_eq_left hq, hfold_sm, ite_eq_right (fun h1 => hs ⟨h1, hq⟩)]
          · rw [ite_eq_right hq, foldCoord_zero]
        dsimp only [singleX]
        rw [foldCoord_zero, show foldCoord L (if q₁ = sq.2 then shiftMonomial fun coord => ((sq.1 coord).val : ℤ) else 0) s₁ = 0 from h0,
          singleQuditWeyl_zero, Matrix.one_apply_ne hsq]
  -- W is diagonal from commuting with singleZ
  have hdiag : ∀ b' b : TorusBasis ℓ m L, b' ≠ b → W b' b = 0 := by
    intro b' b hne
    obtain ⟨sq, hsq⟩ : ∃ sq, b' sq ≠ b sq := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have h := congr_fun (congr_fun (hcomm (singleZ sq)) b') b
    simp only [Matrix.mul_apply, hZ_entry, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq] at h
    have hne_om : omega ℓ ^ (b' sq).val ≠ omega ℓ ^ (b sq).val := by
      intro heq
      have hdiv : omega ℓ ^ (b' sq - b sq).val = 1 := by
        rw [omega_pow_zmod_sub, heq, mul_inv_cancel₀ (pow_ne_zero _ (omega_ne_zero ℓ))]
      exact hsq (sub_eq_zero.mp ((omega_pow_zmod_eq_one_iff _).mp hdiv))
    exact eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.mpr hne_om) (by linear_combination -h)
  -- Diagonal entries are all equal from commuting with singleX
  have hshift_diag : ∀ (sq₀ : TorusSite L × Fin m) (b : TorusBasis ℓ m L),
      W (Function.update b sq₀ (b sq₀ + 1)) (Function.update b sq₀ (b sq₀ + 1)) = W b b := by
    intro sq₀ b
    let b' := Function.update b sq₀ (b sq₀ + 1)
    have h := congr_fun (congr_fun (hcomm (singleX sq₀)) b') b
    simp only [Matrix.mul_apply, hX_entry, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul] at h
    have hsum_l : ∑ c : TorusBasis ℓ m L, (if c = b' then W b' c else 0) = W b' b' := by
      rw [Finset.sum_eq_single b']
      · simp
      · intro c _ hc; exact ite_eq_right hc
      · intro h; exact absurd (Finset.mem_univ b') h
    have hsum_r : ∑ c : TorusBasis ℓ m L, (if b' = Function.update c sq₀ (c sq₀ + 1) then W c b else 0) =
        W b b := by
      rw [Finset.sum_eq_single b]
      · simp [b']
      · intro c _ hc
        refine ite_eq_right ?_
        intro heq
        apply hc; funext x
        by_cases hx : x = sq₀
        · subst hx
          have hx' := congr_fun heq x
          simp only [b', Function.update_self] at hx'
          exact (add_right_cancel hx').symm
        · have hx' := congr_fun heq x
          simpa [b', Function.update_of_ne hx] using hx'.symm
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hsum_l, hsum_r] at h
    exact h
  have hshift_nat : ∀ (sq₀ : TorusSite L × Fin m) (b : TorusBasis ℓ m L) (k : ℕ),
      W (Function.update b sq₀ (b sq₀ + k)) (Function.update b sq₀ (b sq₀ + k)) = W b b := by
    intro sq₀ b k
    induction k with
    | zero => simp
    | succ k ih =>
      have hupd : Function.update b sq₀ (b sq₀ + (k + 1 : ℕ)) =
          Function.update (Function.update b sq₀ (b sq₀ + k)) sq₀
            ((Function.update b sq₀ (b sq₀ + k)) sq₀ + 1) := by
        simp only [Function.update_self, Function.update_idem, Nat.cast_add, Nat.cast_one]
        congr 1; ring
      rw [hupd, hshift_diag, ih]
  have hall_eq : ∀ b : TorusBasis ℓ m L, W b b = W 0 0 := by
    intro b
    have hstep : ∀ (S : Finset (TorusSite L × Fin m)) (c : TorusBasis ℓ m L),
        (∀ x ∉ S, c x = 0) → W c c = W 0 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro c hc
        have : c = 0 := funext fun x => hc x (Finset.notMem_empty x)
        rw [this]
      | insert sq₀ S hnot ih =>
        intro c hc
        let c' := Function.update c sq₀ 0
        have hc' : ∀ x ∉ S, c' x = 0 := by
          intro x hx
          by_cases hxq : x = sq₀
          · subst hxq; simp [c']
          · simp [c', Function.update_of_ne hxq, hc x (by simp [hx, hxq])]
        have hc_eq : c = Function.update c' sq₀ (c' sq₀ + (c sq₀).val) := by
          funext x
          by_cases hxq : x = sq₀
          · subst hxq; simp [c']
          · simp [c', Function.update_of_ne hxq]
        rw [hc_eq, hshift_nat, ih c' hc']
    exact hstep Finset.univ b (fun x hx => absurd (Finset.mem_univ x) hx)
  refine ⟨W 0 0, ?_⟩
  ext b' b
  by_cases h : b' = b
  · rw [h]; simp [hall_eq b]
  · simp [h, hdiag b' b h]

lemma torusShift_unitary (ℓ m : ℕ) [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)] (a : Fin d → ℤ) :
    torusShift ℓ m L a * (torusShift ℓ m L a)ᴴ = 1 ∧
      (torusShift ℓ m L a)ᴴ * torusShift ℓ m L a = 1 := by
  let σ : TorusBasis ℓ m L ≃ TorusBasis ℓ m L :=
    { toFun := fun b sq => b (fun i => sq.1 i - (a i : ZMod (L i)), sq.2)
      invFun := fun b sq => b (fun i => sq.1 i + (a i : ZMod (L i)), sq.2)
      left_inv := fun b => by funext ⟨s, q⟩; simp
      right_inv := fun b => by funext ⟨s, q⟩; simp }
  have hentry : ∀ b' b : TorusBasis ℓ m L,
      torusShift ℓ m L a b' b = if b' = σ b then 1 else 0 := by
    intro b' b
    unfold torusShift
    by_cases h : ∀ s q, b' (s, q) = b (fun i => s i - (a i : ZMod (L i)), q)
    · have h' : b' = σ b := funext fun ⟨s, q⟩ => h s q
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : b' ≠ σ b := fun he => h (fun s q => congr_fun he (s, q))
      rw [ite_eq_right h, ite_eq_right h']
  have hct : ∀ b' b : TorusBasis ℓ m L,
      (torusShift ℓ m L a)ᴴ b' b = if b = σ b' then 1 else 0 := by
    intro b' b
    rw [Matrix.conjTranspose_apply, hentry]
    split_ifs <;> simp
  constructor
  · ext b' b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hentry, hct]
    rw [Finset.sum_eq_single (σ.symm b')]
    · have h1 : b' = σ (σ.symm b') := (σ.apply_symm_apply b').symm
      rw [ite_eq_left h1, one_mul]
      by_cases h : b' = b
      · subst h; rw [ite_eq_left (σ.apply_symm_apply b').symm, ite_eq_left rfl]
      · rw [ite_eq_right (fun hb => h (hb.trans (σ.apply_symm_apply b')).symm), ite_eq_right h]
    · intro c _ hc
      have hne : b' ≠ σ c := fun h => hc (by rw [h, σ.symm_apply_apply])
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext b' b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hct, hentry]
    rw [Finset.sum_eq_single (σ b')]
    · rw [ite_eq_left rfl, one_mul]
      by_cases h : b' = b
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (fun hb => h (σ.injective hb)), ite_eq_right h]
    · intro c _ hc
      rw [ite_eq_right hc, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma torusShift_mul_torusWeyl [NeZero ℓ] (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (a : Fin d → ℤ) (v : PauliVec ℓ d m) :
    torusShift ℓ m L a * torusWeyl ℓ m L v * (torusShift ℓ m L a)ᴴ =
      torusWeyl ℓ m L (shiftVec a v) := by
  let σ : TorusBasis ℓ m L ≃ TorusBasis ℓ m L :=
    { toFun := fun b sq => b (fun i => sq.1 i - (a i : ZMod (L i)), sq.2)
      invFun := fun b sq => b (fun i => sq.1 i + (a i : ZMod (L i)), sq.2)
      left_inv := fun b => by funext ⟨s, q⟩; simp
      right_inv := fun b => by funext ⟨s, q⟩; simp }
  have hentry : ∀ b' b : TorusBasis ℓ m L,
      torusShift ℓ m L a b' b = if b' = σ b then 1 else 0 := by
    intro b' b
    unfold torusShift
    by_cases h : ∀ s q, b' (s, q) = b (fun i => s i - (a i : ZMod (L i)), q)
    · have h' : b' = σ b := funext fun ⟨s, q⟩ => h s q
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : b' ≠ σ b := fun he => h (fun s q => congr_fun he (s, q))
      rw [ite_eq_right h, ite_eq_right h']
  have hct : ∀ b' b : TorusBasis ℓ m L,
      (torusShift ℓ m L a)ᴴ b' b = if b = σ b' then 1 else 0 := by
    intro b' b
    rw [Matrix.conjTranspose_apply, hentry]
    split_ifs <;> simp
  ext b' b
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ.symm b)]
  · rw [hct, ite_eq_left (σ.apply_symm_apply b).symm, mul_one, Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ.symm b')]
    · rw [hentry, ite_eq_left (σ.apply_symm_apply b').symm, one_mul]
      unfold torusWeyl
      refine Finset.prod_bij (fun s _ => fun i => s i + (a i : ZMod (L i))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s₁ _ s₂ _ heq; funext i; exact add_right_cancel (congr_fun heq i)
      · intro s _
        exact ⟨fun i => s i - (a i : ZMod (L i)), Finset.mem_univ _, by funext i; ring⟩
      · intro s _
        apply Finset.prod_congr rfl; intro q _
        simp only [shiftVec, foldCoord_shift, σ]
        congr 2 <;> simp
    · intro c _ hc
      have hne : b' ≠ σ c := fun h => hc (by rw [h, σ.symm_apply_apply])
      rw [hentry, ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    have hne : b ≠ σ c := fun h => hc (by rw [h, σ.symm_apply_apply])
    rw [hct, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma torusShift_mul (ℓ m : ℕ) [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)] (a b : Fin d → ℤ) :
    torusShift ℓ m L a * torusShift ℓ m L b = torusShift ℓ m L (a + b) := by
  let σ : (Fin d → ℤ) → TorusBasis ℓ m L ≃ TorusBasis ℓ m L := fun c =>
    { toFun := fun x sq => x (fun i => sq.1 i - (c i : ZMod (L i)), sq.2)
      invFun := fun x sq => x (fun i => sq.1 i + (c i : ZMod (L i)), sq.2)
      left_inv := fun x => by funext ⟨s, q⟩; simp
      right_inv := fun x => by funext ⟨s, q⟩; simp }
  have hentry : ∀ c x' x, torusShift ℓ m L c x' x = if x' = σ c x then 1 else 0 := by
    intro c x' x
    unfold torusShift
    by_cases h : ∀ s q, x' (s, q) = x (fun i => s i - (c i : ZMod (L i)), q)
    · rw [ite_eq_left h, ite_eq_left (funext fun ⟨s, q⟩ => h s q)]
    · rw [ite_eq_right h, ite_eq_right (fun he => h (fun s q => congr_fun he (s, q)))]
  ext x' x
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ b x)]
  · rw [hentry, hentry, hentry, ite_eq_left rfl, mul_one]
    have hcomp : σ a (σ b x) = σ (a + b) x := by
      funext ⟨s, q⟩
      simp only [σ, Equiv.coe_fn_mk, Pi.add_apply, Int.cast_add]
      congr 1; exact Prod.ext (funext fun i => by ring) rfl
    rw [hcomp]
  · intro c _ hc
    rw [hentry b, ite_eq_right hc, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma torusShift_comm (ℓ m : ℕ) [Fact (Nat.Prime ℓ)] (L : Fin d → ℕ) [∀ i, NeZero (L i)] (a b : Fin d → ℤ) :
    torusShift ℓ m L a * torusShift ℓ m L b = torusShift ℓ m L b * torusShift ℓ m L a := by
  rw [torusShift_mul, torusShift_mul, add_comm]

/-- Any unitary `U` implementing a translation-invariant Clifford circuit `α` on the torus
commutes unconditionally with all torus translations `torusShift ℓ m L a`. -/
lemma implementsOnTorus_comm_torusShift [Fact (Nat.Prime ℓ)]
    (α : CliffordCircuit ℓ d m) (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (U : TorusOp ℓ m L) (hU : ImplementsOnTorus α L U) (a : Fin d → ℤ) :
    U * torusShift ℓ m L a = torusShift ℓ m L a * U := by
  rcases hU with ⟨hUU, hUhU, hconj⟩
  let T := torusShift ℓ m L a
  rcases torusShift_unitary ℓ m L a with ⟨hTT, hThT⟩
  have hTh_eq : Tᴴ = torusShift ℓ m L (-a) := by
    have hmul : torusShift ℓ m L (-a) * T = 1 := by
      rw [torusShift_mul, neg_add_cancel]
      ext b' b; unfold torusShift; simp only [Matrix.one_apply, Int.cast_zero, sub_zero, Pi.zero_apply]
      exact if_congr ⟨fun h => funext fun ⟨s, q⟩ => h s q, fun h s q => congr_fun h (s, q)⟩ rfl rfl
    calc Tᴴ = 1 * Tᴴ := (Matrix.one_mul _).symm
      _ = torusShift ℓ m L (-a) * T * Tᴴ := by rw [hmul]
      _ = torusShift ℓ m L (-a) * (T * Tᴴ) := by rw [Matrix.mul_assoc]
      _ = torusShift ℓ m L (-a) := by rw [hTT, Matrix.mul_one]
  have hTh_ct : (torusShift ℓ m L (-a))ᴴ = T := by
    rw [← hTh_eq, Matrix.conjTranspose_conjTranspose]
  let W := U * T * Uᴴ * Tᴴ
  have hW_comm : ∀ v : PauliVec ℓ d m, W * torusWeyl ℓ m L v = torusWeyl ℓ m L v * W := by
    intro v
    have hTU : (U * T)ᴴ * torusWeyl ℓ m L v * (U * T) =
        (T * U)ᴴ * torusWeyl ℓ m L v * (T * U) := by
      have hlhs : (U * T)ᴴ * torusWeyl ℓ m L v * (U * T) =
          α.phase v • torusWeyl ℓ m L (shiftVec (-a) (α.M.mulVec v)) := by
        calc (U * T)ᴴ * torusWeyl ℓ m L v * (U * T)
            = Tᴴ * (Uᴴ * torusWeyl ℓ m L v * U) * T := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Tᴴ * (α.phase v • torusWeyl ℓ m L (α.M.mulVec v)) * T := by rw [hconj v]
          _ = α.phase v • (Tᴴ * torusWeyl ℓ m L (α.M.mulVec v) * T) := by
              simp
          _ = α.phase v • torusWeyl ℓ m L (shiftVec (-a) (α.M.mulVec v)) := by
              rw [hTh_eq, ← hTh_ct, torusShift_mul_torusWeyl]
      have hrhs : (T * U)ᴴ * torusWeyl ℓ m L v * (T * U) =
          α.phase v • torusWeyl ℓ m L (shiftVec (-a) (α.M.mulVec v)) := by
        calc (T * U)ᴴ * torusWeyl ℓ m L v * (T * U)
            = Uᴴ * (Tᴴ * torusWeyl ℓ m L v * T) * U := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Uᴴ * torusWeyl ℓ m L (shiftVec (-a) v) * U := by
              rw [hTh_eq, ← hTh_ct, torusShift_mul_torusWeyl]
          _ = α.phase (shiftVec (-a) v) • torusWeyl ℓ m L (α.M.mulVec (shiftVec (-a) v)) :=
              hconj _
          _ = α.phase v • torusWeyl ℓ m L (shiftVec (-a) (α.M.mulVec v)) := by
              rw [α.phase_shift, shiftVec_mulVec]
      rw [hlhs, hrhs]
    have hW_eq : W = (U * T) * (T * U)ᴴ := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hWh_unit : (T * U) * (T * U)ᴴ = 1 := by
      calc (T * U) * (T * U)ᴴ = T * (U * Uᴴ) * Tᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = T * Tᴴ := by rw [hUU, Matrix.mul_one]
        _ = 1 := hTT
    have hUT_unit : (U * T) * (U * T)ᴴ = 1 := by
      calc (U * T) * (U * T)ᴴ = U * (T * Tᴴ) * Uᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U * Uᴴ := by rw [hTT, Matrix.mul_one]
        _ = 1 := hUU
    calc W * torusWeyl ℓ m L v
        = (U * T) * ((T * U)ᴴ * torusWeyl ℓ m L v * (T * U)) * (T * U)ᴴ := by
          rw [hW_eq]; simp only [Matrix.mul_assoc, hWh_unit, Matrix.mul_one]
      _ = (U * T) * ((U * T)ᴴ * torusWeyl ℓ m L v * (U * T)) * (T * U)ᴴ := by rw [← hTU]
      _ = torusWeyl ℓ m L v * ((U * T) * (T * U)ᴴ) := by
          simp only [← Matrix.mul_assoc, hUT_unit, Matrix.one_mul]
      _ = torusWeyl ℓ m L v * W := by rw [← hW_eq]
  obtain ⟨c, hWc⟩ := commutes_all_torusWeyl_is_scalar L W hW_comm
  have hUTU : U * T * Uᴴ = c • T := by
    calc U * T * Uᴴ = U * T * Uᴴ * (Tᴴ * T) := by rw [hThT, Matrix.mul_one]
      _ = W * T := by simp only [W, Matrix.mul_assoc]
      _ = c • T := by rw [hWc, Matrix.smul_mul, Matrix.one_mul]
  have htr_pos : Matrix.trace T ≠ 0 := by
    have htr_eq : Matrix.trace T =
        ((Finset.univ.filter fun b : TorusBasis ℓ m L =>
          b = fun sq => b (fun i => sq.1 i - (a i : ZMod (L i)), sq.2)).card : ℂ) := by
      unfold Matrix.trace Matrix.diag
      simp only [T, torusShift]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hiff : (∀ (s : TorusSite L) (q : Fin m), b (s, q) = b (fun i => s i - ↑(a i), q)) ↔
          (b = fun sq => b (fun i => sq.1 i - ↑(a i), sq.2)) :=
        ⟨fun h => funext fun ⟨s, q⟩ => h s q, fun h s q => congr_fun h (s, q)⟩
      by_cases hb : b = fun sq => b (fun i => sq.1 i - ↑(a i), sq.2)
      · rw [ite_eq_left (hiff.mpr hb), ite_eq_left hb, Nat.cast_one]
      · rw [ite_eq_right (mt hiff.mp hb), ite_eq_right hb]
    rw [htr_eq]
    apply Nat.cast_ne_zero.mpr
    apply Nat.ne_of_gt
    rw [Finset.card_pos]
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
  have htr_comm : Matrix.trace (U * T * Uᴴ) = Matrix.trace T := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
  have hc1 : c = 1 := by
    have h := congr_arg Matrix.trace hUTU
    rw [htr_comm, Matrix.trace_smul, smul_eq_mul] at h
    exact mul_right_cancel₀ htr_pos (by linear_combination -h)
  rw [hc1, one_smul] at hUTU
  calc U * T = U * T * (Uᴴ * U) := by rw [hUhU, Matrix.mul_one]
    _ = (U * T * Uᴴ) * U := (Matrix.mul_assoc _ _ _).symm
    _ = T * U := by rw [hUTU]

/-- `implementsOnTorus` is preserved under taking powers `U^r` and `circuitPow α r`. -/
lemma implementsOnTorus_pow [Fact (Nat.Prime ℓ)]
    (α : CliffordCircuit ℓ d m) (L : Fin d → ℕ) [∀ i, NeZero (L i)]
    (U : TorusOp ℓ m L) (hU : ImplementsOnTorus α L U) :
    ∀ r : ℕ, ImplementsOnTorus (circuitPow α r) L (U ^ r)
  | 0 => ⟨by simp, by simp, fun v => by simp [circuitPow]⟩
  | r + 1 => by
    have ihr := implementsOnTorus_pow α L U hU r
    rcases hU with ⟨hUU, hUhU, hconj⟩
    rcases ihr with ⟨hUrU, hUrhU, hconjr⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul, hUrU]
    · rw [pow_succ', Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul, hUrhU]
    · intro v
      rw [pow_succ, Matrix.conjTranspose_mul]
      have hassoc : Uᴴ * (U ^ r)ᴴ * torusWeyl ℓ m L v * (U ^ r * U) =
          Uᴴ * ((U ^ r)ᴴ * torusWeyl ℓ m L v * U ^ r) * U := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hconjr v, Matrix.mul_smul, Matrix.smul_mul, hconj, smul_smul]
      simp only [circuitPow]
      rw [← Matrix.mulVec_mulVec]

/-- On any finite-dimensional subspace `V` of `EuclideanSpace ℂ ι` left invariant by a finite
commuting family of unitary matrices `ops`, there is a simultaneous orthonormal eigenbasis of `V`. -/
lemma exists_common_onb_of_commuting_unitaries
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (Matrix ι ι ℂ))
    (hunit : ∀ A ∈ ops, A * Aᴴ = 1 ∧ Aᴴ * A = 1)
    (hcomm : ∀ A ∈ ops, ∀ B ∈ ops, A * B = B * A) :
    ∀ (k : ℕ) (V : Submodule ℂ (EuclideanSpace ℂ ι)),
      Module.finrank ℂ V = k →
      (∀ A ∈ ops, ∀ x ∈ V, WithLp.toLp 2 (A.mulVec x.ofLp) ∈ V) →
      ∃ b : Fin k → EuclideanSpace ℂ ι,
        Orthonormal ℂ b ∧
        (∀ j, b j ∈ V) ∧
        (∀ A ∈ ops, ∀ j, ∃ lam : ℂ, A.mulVec (b j).ofLp = lam • (b j).ofLp) := by
  let toLin : Matrix ι ι ℂ → (EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) := fun A =>
    { toFun := fun x => WithLp.toLp 2 (A.mulVec x.ofLp)
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
  have hinner_eq : ∀ x y : EuclideanSpace ℂ ι,
      inner ℂ x y = star x.ofLp ⬝ᵥ y.ofLp := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hunit_inner : ∀ (A : Matrix ι ι ℂ), A * Aᴴ = 1 → Aᴴ * A = 1 →
      ∀ x y : EuclideanSpace ℂ ι, inner ℂ (toLin A x) (toLin A y) = inner ℂ x y := by
    intro A _ hAhA x y
    rw [hinner_eq, hinner_eq]
    calc star (A.mulVec x.ofLp) ⬝ᵥ A.mulVec y.ofLp
        = (star x.ofLp ᵥ* Aᴴ) ⬝ᵥ A.mulVec y.ofLp := by rw [Matrix.star_mulVec]
      _ = star x.ofLp ⬝ᵥ (Aᴴ.mulVec (A.mulVec y.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star x.ofLp ⬝ᵥ y.ofLp := by rw [Matrix.mulVec_mulVec, hAhA, Matrix.one_mulVec]
  have hex_eig : ∀ (ls : List (Matrix ι ι ℂ)),
      (∀ A ∈ ls, ∀ B ∈ ls, A * B = B * A) →
      ∀ (W : Submodule ℂ (EuclideanSpace ℂ ι)),
        0 < Module.finrank ℂ W →
        (∀ A ∈ ls, ∀ x ∈ W, toLin A x ∈ W) →
        ∃ v ∈ W, v ≠ 0 ∧ ∀ A ∈ ls, ∃ lam : ℂ, A.mulVec v.ofLp = lam • v.ofLp := by
    intro ls
    induction ls with
    | nil =>
      intro _ W hpos _
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : W)
      exact ⟨v, hv, fun h0 => hne (Subtype.ext h0), fun _ h => absurd h (List.not_mem_nil)⟩
    | cons A rest ih =>
      intro hc W hpos hinv
      let fA : Module.End ℂ W :=
        { toFun := fun x => ⟨toLin A x.1, hinv A (List.mem_cons_self ..) x.1 x.2⟩
          map_add' := fun x y => Subtype.ext (map_add (toLin A) x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul (toLin A) c x.1) }
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue fA
      let W' : Submodule ℂ (EuclideanSpace ℂ ι) :=
        { carrier := {x ∈ W | toLin A x = lam • x}
          add_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ =>
            ⟨W.add_mem hx1 hy1, by rw [map_add, hx2, hy2, smul_add]⟩
          zero_mem' := ⟨W.zero_mem, by simp⟩
          smul_mem' := fun c x ⟨hx1, hx2⟩ =>
            ⟨W.smul_mem c hx1, by rw [map_smul, hx2, smul_comm]⟩ }
      have hW'_pos : 0 < Module.finrank ℂ W' := by
        obtain ⟨⟨v, hv⟩, hve⟩ := hlam.exists_hasEigenvector
        have hv_mem : v ∈ W' := ⟨hv, congr_arg Subtype.val hve.apply_eq_smul⟩
        have hv_ne : v ≠ 0 := fun h0 => hve.2 (Subtype.ext h0)
        exact Module.finrank_pos_iff.mpr ⟨⟨v, hv_mem⟩, ⟨0, W'.zero_mem⟩,
          fun heq => hv_ne (congr_arg Subtype.val heq)⟩
      have hW'_inv : ∀ B ∈ rest, ∀ x ∈ W', toLin B x ∈ W' := by
        intro B hB x ⟨hxW, hxA⟩
        refine ⟨hinv B (List.mem_cons_of_mem A hB) x hxW, ?_⟩
        have hAB : A * B = B * A := hc A (List.mem_cons_self ..) B (List.mem_cons_of_mem A hB)
        have hxA' : A.mulVec x.ofLp = lam • x.ofLp := congr_arg WithLp.ofLp hxA
        apply WithLp.ofLp_injective
        change A.mulVec (B.mulVec x.ofLp) = lam • B.mulVec x.ofLp
        rw [Matrix.mulVec_mulVec, hAB, ← Matrix.mulVec_mulVec, hxA', Matrix.mulVec_smul]
      have hrest_comm : ∀ B ∈ rest, ∀ C ∈ rest, B * C = C * B := fun B hB C hC =>
        hc B (List.mem_cons_of_mem A hB) C (List.mem_cons_of_mem A hC)
      obtain ⟨v, ⟨hvW, hvA⟩, hv_ne, hv_eig⟩ := ih hrest_comm W' hW'_pos hW'_inv
      refine ⟨v, hvW, hv_ne, ?_⟩
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hB'
      · exact ⟨lam, congr_arg WithLp.ofLp hvA⟩
      · exact hv_eig B hB'
  intro k
  induction k with
  | zero =>
    intro V _ _
    exact ⟨Fin.elim0, by rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i,
      fun j => Fin.elim0 j, fun _ _ j => Fin.elim0 j⟩
  | succ k ih =>
    intro V hdim hinv
    have hpos : 0 < Module.finrank ℂ V := by omega
    obtain ⟨v, hvV, hv_ne, hveig⟩ := hex_eig ops hcomm V hpos hinv
    let u : EuclideanSpace ℂ ι := (‖v‖ : ℂ)⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have huV : u ∈ V := V.smul_mem _ hvV
    have hu_eig : ∀ A ∈ ops, ∃ lam : ℂ, A.mulVec u.ofLp = lam • u.ofLp := by
      intro A hA
      obtain ⟨lam, hl⟩ := hveig A hA
      refine ⟨lam, ?_⟩
      change A.mulVec ((‖v‖ : ℂ)⁻¹ • v.ofLp) = lam • ((‖v‖ : ℂ)⁻¹ • v.ofLp)
      rw [Matrix.mulVec_smul, hl, smul_comm]
    let V' : Submodule ℂ (EuclideanSpace ℂ ι) := V ⊓ (Submodule.span ℂ {u})ᗮ
    have hV'_inv : ∀ A ∈ ops, ∀ x ∈ V', toLin A x ∈ V' := by
      intro A hA x ⟨hxV, hxO⟩
      refine ⟨hinv A hA x hxV, ?_⟩
      change toLin A x ∈ (Submodule.span ℂ {u})ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      obtain ⟨lam, hl⟩ := hu_eig A hA
      have hAu : toLin A u = lam • u := by
        apply WithLp.ofLp_injective; exact hl
      have hlam_norm : ‖lam‖ = 1 := by
        have h1 := hunit_inner A (hunit A hA).1 (hunit A hA).2 u u
        rw [hAu, inner_smul_left, inner_smul_right] at h1
        have huu : inner ℂ u u = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
        rw [huu, mul_one] at h1
        have hsq : ‖lam‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq]
          simpa [Complex.mul_conj, Complex.normSq_apply] using congr_arg Complex.re h1
        nlinarith [norm_nonneg lam]
      have h1 := hunit_inner A (hunit A hA).1 (hunit A hA).2 u x
      rw [hAu, inner_smul_left] at h1
      have hux : inner ℂ u x = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hxO
      rw [hux] at h1
      have hlam_ne : starRingEnd ℂ lam ≠ 0 :=
        (map_ne_zero _).mpr (norm_ne_zero_iff.mp (by rw [hlam_norm]; norm_num))
      exact (mul_eq_zero.mp h1).resolve_left hlam_ne
    have hV'_dim : Module.finrank ℂ V' = k := by
      have hspan_le : Submodule.span ℂ {u} ≤ V :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huV)
      have hsup : Submodule.span ℂ {u} ⊔ V' = V := by
        dsimp only [V']
        rw [sup_comm, inf_comm V, sup_comm, ← sup_inf_assoc_of_le (ℂ ∙ u)ᗮ hspan_le,
          Submodule.sup_orthogonal_of_hasOrthogonalProjection, top_inf_eq]
      have hinf : Submodule.span ℂ {u} ⊓ V' = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x ⟨hx1, _, hx2⟩
        have hxx : inner ℂ x x = 0 := hx2 x hx1
        exact inner_self_eq_zero.mp hxx
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {u}) V'
      rw [hsup, hinf, finrank_bot, add_zero, hdim,
        finrank_span_singleton (fun h0 => by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm)] at hsum
      omega
    obtain ⟨b', hb'_on, hb'_mem, hb'_eig⟩ := ih V' hV'_dim hV'_inv
    refine ⟨Fin.cons u b', ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [inner_self_eq_norm_sq_to_K, hu_norm]
        · simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hb'_mem j').2
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
          exact inner_eq_zero_symm.mpr
            (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hb'_mem i').2)
        · simp only [Fin.cons_succ, Fin.cons_inj]
          exact orthonormal_iff_ite.mp hb'_on i' j'
    · intro i
      refine Fin.cases huV (fun i' => (hb'_mem i').1) i
    · intro A hA i
      refine Fin.cases (hu_eig A hA) (fun i' => hb'_eig A hA i') i


end FiniteTorus
end CliffordETH
