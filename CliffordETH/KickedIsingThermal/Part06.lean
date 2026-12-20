import ChallengeDefs
import CliffordETH.CartierChevalley
import CliffordETH.KickedIsingRenorm
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import CliffordETH.KickedIsingThermal.Part05

namespace CliffordETH
open scoped Matrix
section Case1NonThermal
set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
/-- Case 1 (Non-thermal): given minimal `j` with `kiRenorm^[j] (kiInit v) = (0, 0)`,
construct an `α`- and `1`-translation-invariant `WeylState 2 1 1` with
`‖ω.val (vec1ToPauli v)‖ = (4 : ℝ) ^ (-(j : ℤ))`. -/
lemma case1_nonthermal_state
    (α : CliffordCircuit 2 1 1) (hα : IsKickedIsingCircuit α)
    (v : Fin 2 → Laurent1) (hv : v ≠ 0) (j : ℕ)
    (hcomm : ∀ k₁ a₁ k₂ a₂ : ℤ,
      kiShiftsCommute v ((2 ^ j : ℤ) * k₁) ((2 ^ j : ℤ) * a₁)
                        ((2 ^ j : ℤ) * k₂) ((2 ^ j : ℤ) * a₂)) :
    ∃ ω : WeylState 2 1 1,
      IsCircuitInvariant α ω ∧
      IsSublatticeTransInvariant 1 ω ∧
      ‖ω.val (vec1ToPauli v)‖ = (4 : ℝ) ^ (-(j : ℤ)) := by
  let p : ℤ := (2 : ℤ) ^ j
  let P : ℕ := 2 ^ j
  have hP_pos : 1 ≤ P := Nat.one_le_pow j 2 (by norm_num)
  have hp_eq : (P : ℤ) = p := by simp [P, p]
  -- Embedding φ : Laurent1 × Laurent1 →+ PauliVec 2 1 1 for the 2^j ℤ²-orbit subgroup H
  let φ : Laurent1 × Laurent1 →+ PauliVec 2 1 1 :=
    { toFun := fun ⟨f, g⟩ =>
        vec1ToPauli ((frob2^[j] f) • v + (frob2^[j] g) • ((kiMatrixPow p).mulVec v))
      map_zero' := by
        have h0 : frob2^[j] (0 : Laurent1) = 0 := by rw [frob2_iter_eq_pow]; simp
        simp only [h0, zero_smul, add_zero]
        funext i; cases i with
        | inl q => fin_cases q; simp [vec1ToPauli]
        | inr q => fin_cases q; simp [vec1ToPauli]
      map_add' := fun ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ => by
        have hadd : ∀ x y : Laurent1, frob2^[j] (x + y) = frob2^[j] x + frob2^[j] y := by
          intro x y; rw [← frob2Iter_apply, ← frob2Iter_apply, ← frob2Iter_apply, map_add]
        let hom : Laurent1 →+* LaurentPoly 2 1 :=
          AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
        have hvec_add : ∀ x y : Fin 2 → Laurent1, vec1ToPauli (x + y) = vec1ToPauli x + vec1ToPauli y := by
          intro x y; funext i; cases i with
          | inl q => fin_cases q; exact hom.map_add (x 0) (y 0)
          | inr q => fin_cases q; exact hom.map_add (x 1) (y 1)
        have hlin : (frob2^[j] (f₁ + f₂)) • v + (frob2^[j] (g₁ + g₂)) • ((kiMatrixPow p).mulVec v) =
            ((frob2^[j] f₁) • v + (frob2^[j] g₁) • ((kiMatrixPow p).mulVec v)) +
            ((frob2^[j] f₂) • v + (frob2^[j] g₂) • ((kiMatrixPow p).mulVec v)) := by
          rw [hadd, hadd, add_smul, add_smul]; abel
        exact (congr_arg vec1ToPauli hlin).trans (hvec_add _ _) }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨f, g⟩ hfg
    have hv0 : (frob2^[j] f) • v + (frob2^[j] g) • ((kiMatrixPow p).mulVec v) = 0 := by
      funext idx
      fin_cases idx
      · have h0 := congr_fun hfg (Sum.inl 0)
        simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, vec1ToPauli, Pi.zero_apply] at h0
        ext n
        let emb : ℤ ↪ (Fin 1 → ℤ) := ⟨fun k _ => k, fun a b h => congr_fun h 0⟩
        have := congr_arg (fun q : LaurentPoly 2 1 => q.coeff (fun _ => n)) h0
        change (Finsupp.mapDomain (⇑emb) _) (emb n) = 0 at this
        simpa [Finsupp.mapDomain_apply_of_injective emb.injective] using this
      · have h1 := congr_fun hfg (Sum.inr 0)
        simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, vec1ToPauli, Pi.zero_apply] at h1
        ext n
        let emb : ℤ ↪ (Fin 1 → ℤ) := ⟨fun k _ => k, fun a b h => congr_fun h 0⟩
        have := congr_arg (fun q : LaurentPoly 2 1 => q.coeff (fun _ => n)) h1
        change (Finsupp.mapDomain (⇑emb) _) (emb n) = 0 at this
        simpa [Finsupp.mapDomain_apply_of_injective emb.injective] using this
    exact Prod.ext (kiOrbit_lin_indep hv j hv0).1 (kiOrbit_lin_indep hv j hv0).2
  let H : AddSubgroup (PauliVec 2 1 1) := φ.range
  -- H is isotropic
  have hH_iso : ∀ u ∈ H, ∀ w ∈ H, symplecticPairing u w = 0 := by
    intro u ⟨⟨f₁, g₁⟩, hu⟩ w ⟨⟨f₂, g₂⟩, hw⟩
    rw [← hu, ← hw]
    change symplecticPairing (vec1ToPauli _) (vec1ToPauli _) = 0
    rw [symplecticPairing_vec1ToPauli_eq_kiLambda]
    have hterm : ∀ (k₁ k₂ : ℤ) (a₁ a₂ : ℤ),
        (kiLambda (kiShiftVec1 (p * a₁) ((kiMatrixPow (p * k₁)).mulVec v))
          (kiShiftVec1 (p * a₂) ((kiMatrixPow (p * k₂)).mulVec v))).coeff 0 = 0 :=
      fun k₁ k₂ a₁ a₂ => hcomm k₁ a₁ k₂ a₂
    have hlin : ∀ (h₁ h₂ : Laurent1) (k₁ k₂ : ℤ),
        (kiLambda ((frob2^[j] h₁) • ((kiMatrixPow (p * k₁)).mulVec v))
          ((frob2^[j] h₂) • ((kiMatrixPow (p * k₂)).mulVec v))).coeff 0 = 0 := by
      intro h₁ h₂ k₁ k₂
      have hf_sum : ∀ h : Laurent1,
          h = ∑ a ∈ h.coeff.support, AddMonoidAlgebra.single a (h.coeff a) := by
        intro h
        refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
        change h.coeff k = (∑ a ∈ h.coeff.support, AddMonoidAlgebra.single a (h.coeff a)).coeff k
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        by_cases hk : k ∈ h.coeff.support
        · rw [Finset.sum_eq_single k]
          · rw [laurent1_single_coeff, ite_eq_left rfl]
          · intro n _ hnk; rw [laurent1_single_coeff, ite_eq_right hnk]
          · intro hn; exact absurd hk hn
        · rw [Finset.sum_eq_zero fun n hn => by
            rw [laurent1_single_coeff, ite_eq_right (show n ≠ k from fun heq => hk (heq ▸ hn))]]
          exact not_not.mp (mt Finsupp.mem_support_iff.mpr hk)
      have hsingle_pow2 : ∀ (n : ℕ) (a : ℤ),
          (AddMonoidAlgebra.single a (1 : ZMod 2)) ^ (2 ^ n) =
            AddMonoidAlgebra.single ((2 : ℤ) ^ n * a) 1 := by
        intro n a
        induction n with
        | zero => simp
        | succ n ih =>
          have : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
          rw [this, pow_mul, ih, sq, AddMonoidAlgebra.single_mul_single]
          congr 1 ; ring
      have hf_s : ∀ (a : ℤ) (c : ZMod 2),
          frob2^[j] (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (p * a) c := by
        intro a c
        rcases zmod2_eq_0_or_1 c with rfl | rfl
        · rw [AddMonoidAlgebra.single_zero, AddMonoidAlgebra.single_zero, frob2_iter_eq_pow,
              zero_pow (by positivity)]
        · rw [frob2_iter_eq_pow]; exact hsingle_pow2 j a
      rw [hf_sum h₁, hf_sum h₂]
      have hmap_sum : ∀ (s : Finset ℤ) (g : ℤ → Laurent1),
          frob2^[j] (∑ a ∈ s, g a) = ∑ a ∈ s, frob2^[j] (g a) := by
        intro s g; rw [← frob2Iter_apply, map_sum]; simp_rw [frob2Iter_apply]
      rw [hmap_sum, hmap_sum, Finset.sum_smul, Finset.sum_smul]
      rw [kiLambda_sum_left, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun a₁ _ => ?_
      rw [kiLambda_sum_right, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun a₂ _ => ?_
      rw [hf_s, hf_s]
      rcases zmod2_eq_0_or_1 (h₁.coeff a₁) with h0 | h1
      · simp [h0, kiLambda]
      · rcases zmod2_eq_0_or_1 (h₂.coeff a₂) with h0' | h1'
        · simp [h0', kiLambda]
        · rw [h1, h1']
          exact hterm k₁ k₂ a₁ a₂
    rw [kiLambda_add_left, kiLambda_add_right, kiLambda_add_right]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h00 := hlin f₁ f₂ 0 0
    have h01 := hlin f₁ g₂ 0 1
    have h10 := hlin g₁ f₂ 1 0
    have h11 := hlin g₁ g₂ 1 1
    simp only [mul_zero, mul_one, show kiMatrixPow 0 = 1 from by simp [kiMatrixPow],
      Matrix.one_mulVec] at h00 h01 h10 h11
    rw [h00, h01, h10, h11]; simp
  -- Generators in the free 𝔽₂-basis of H: e₀(a) = φ(y^a, 0), e₁(a) = φ(0, y^a)
  have hsingle_pow2_global : ∀ (n : ℕ) (a : ℤ),
      (AddMonoidAlgebra.single a (1 : ZMod 2)) ^ (2 ^ n) =
        AddMonoidAlgebra.single ((2 : ℤ) ^ n * a) 1 := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih =>
      have : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
      rw [this, pow_mul, ih, sq, AddMonoidAlgebra.single_mul_single]
      congr 1 ; ring
  let e0 : ℤ → PauliVec 2 1 1 := fun a => φ (AddMonoidAlgebra.single a 1, 0)
  let e1 : ℤ → PauliVec 2 1 1 := fun a => φ (0, AddMonoidAlgebra.single a 1)
  have he0_eq : ∀ a : ℤ, e0 a = shiftVec (fun _ => p * a) (vec1ToPauli v) := by
    intro a
    have hf_s : frob2^[j] (AddMonoidAlgebra.single a (1 : ZMod 2)) =
        AddMonoidAlgebra.single (p * a) 1 := by
      rw [frob2_iter_eq_pow]; exact hsingle_pow2_global j a
    have h0 : frob2^[j] (0 : Laurent1) = 0 := by
      rw [frob2_iter_eq_pow, zero_pow (by positivity)]
    simp only [e0, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hf_s, h0, zero_smul, add_zero]
    rw [← vec1ToPauli_kiShiftVec1]; rfl
  have he1_eq : ∀ a : ℤ, e1 a = shiftVec (fun _ => p * a) (vec1ToPauli ((kiMatrixPow p).mulVec v)) := by
    intro a
    have hf_s : frob2^[j] (AddMonoidAlgebra.single a (1 : ZMod 2)) =
        AddMonoidAlgebra.single (p * a) 1 := by
      rw [frob2_iter_eq_pow]; exact hsingle_pow2_global j a
    have h0 : frob2^[j] (0 : Laurent1) = 0 := by
      rw [frob2_iter_eq_pow, zero_pow (by positivity)]
    simp only [e1, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hf_s, h0, zero_smul, zero_add]
    rw [← vec1ToPauli_kiShiftVec1]; rfl
  -- Cocycle correction function on the abelian subgroup H using the canonical basis order:
  -- Order all basis elements (k, a) ∈ Fin 2 × ℤ lexicographically, and compute the exact
  -- ordered Weyl product phase, times `s` on each generator so the 5-term relation holds
  -- identically with `α^p` and `T^p`!
  let basisList : Laurent1 × Laurent1 → Finset (Fin 2 × ℤ) := fun ⟨f, g⟩ =>
    (f.coeff.support.image (fun a => ((0 : Fin 2), a))) ∪
    (g.coeff.support.image (fun a => ((1 : Fin 2), a)))
  let basisVec : Fin 2 × ℤ → PauliVec 2 1 1 := fun ⟨k, a⟩ => if k = 0 then e0 a else e1 a
  let genSign : Fin 2 × ℤ → ℂ := fun ⟨k, a⟩ =>
    if k = 0 then 1 else kiPhasePow α (Int.ofNat P) (e0 a)
  -- Since `H` is isotropic and every element of `H` has a unique representation `φ (f, g)`,
  -- the cocycle satisfies `weylCocycle (basisVec i) (basisVec l) = weylCocycle (basisVec l) (basisVec i)`.
  have hcoc_comm : ∀ u ∈ H, ∀ w ∈ H, weylCocycle u w = weylCocycle w u := by
    intro u hu w hw
    exact weylCocycle2_comm_of_pairing_zero u w (hH_iso u hu w hw)
  -- Choose the uniform 5-term sign `s ∈ {1, -1}`
  have h5_vec :
      φ (0, 0) = 0 := map_zero φ
  have hfrob_tr : frob2^[j] kiTrace =
      AddMonoidAlgebra.single (-p) 1 + 1 + AddMonoidAlgebra.single p 1 := by
    rw [frob2_iter_eq_pow]
    have hadd_pow2 : ∀ (n : ℕ) (x y z : Laurent1),
        (x + y + z) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) + z ^ (2 ^ n) := by
      intro n x y z
      have h2 : (2 : Laurent1) = 0 := by ext m; simp [CharTwo.two_eq_zero]
      induction n with
      | zero => simp
      | succ n ih =>
        have : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
        rw [this, pow_mul, pow_mul, pow_mul, pow_mul, ih, sq, sq, sq, sq]
        linear_combination (x ^ 2 ^ n * y ^ 2 ^ n + x ^ 2 ^ n * z ^ 2 ^ n + y ^ 2 ^ n * z ^ 2 ^ n) * h2
    have : kiTrace ^ (2 ^ j) =
        (AddMonoidAlgebra.single (-1 : ℤ) (1 : ZMod 2)) ^ (2 ^ j) +
        (1 : Laurent1) ^ (2 ^ j) +
        (AddMonoidAlgebra.single (1 : ℤ) (1 : ZMod 2)) ^ (2 ^ j) := by
      unfold kiTrace yInv yVar
      exact hadd_pow2 j _ _ _
    rw [this, one_pow, hsingle_pow2_global j (-1), hsingle_pow2_global j 1]
    simp [p]
  have he_5term :
      (symplecticPow α.M p).mulVec (e1 0) = e1 (-1) + e1 0 + e1 1 + e0 0 := by
    have hcp := kiMatrixPow_two_pow_charpoly j
    have hM_mul : (kiMatrixPow p).mulVec ((kiMatrixPow p).mulVec v) =
        (frob2^[j] kiTrace) • ((kiMatrixPow p).mulVec v) + v := by
      have h2eq : ∀ X : Fin 2 → Laurent1, X + X = 0 := by
        intro X; funext i; ext n; simp [CharTwo.add_self_eq_zero]
      have hmv := congr_arg (fun M => M.mulVec v) hcp
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec] at hmv
      rw [Matrix.mulVec_mulVec] at *
      have hadd := congr_arg (· + (frob2^[j] kiTrace • (kiMatrixPow p).mulVec v + v)) hmv
      simp only [zero_add] at hadd
      rw [add_assoc ((kiMatrixPow p * kiMatrixPow p).mulVec v), add_assoc, h2eq, add_zero] at hadd
      exact hadd
    have hsh0 : (shiftVec (fun _ => (0 : ℤ)) : PauliVec 2 1 1 → PauliVec 2 1 1) = id := by
      funext u i; dsimp only [shiftVec, shiftMonomial, id_eq]
      rw [show (fun _ : Fin 1 => (0 : ℤ)) = 0 from rfl, ← AddMonoidAlgebra.one_def, one_mul]
    rw [he1_eq 0, he1_eq (-1), he1_eq 1, he0_eq 0]
    simp only [mul_zero, mul_neg, mul_one, hsh0, id_eq]
    rw [ki_symplecticPow_vec1ToPauli α hα p ((kiMatrixPow p).mulVec v), hM_mul, hfrob_tr]
    funext i; cases i with
    | inl q =>
      fin_cases q
      simp only [vec1ToPauli, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, one_mul,
        shiftVec]
      let hom : Laurent1 →+* LaurentPoly 2 1 :=
        AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
      have hsm : ∀ s : ℤ, shiftMonomial (fun _ : Fin 1 => s) = hom (AddMonoidAlgebra.single s 1) := by
        intro s; unfold shiftMonomial; rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
      rw [hsm (-p), hsm p]
      change hom _ = hom _ * hom _ + hom _ + hom _ * hom _ + hom _
      simp only [← map_mul, ← map_add]
    | inr q =>
      fin_cases q
      simp only [vec1ToPauli, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, one_mul,
        shiftVec]
      let hom : Laurent1 →+* LaurentPoly 2 1 :=
        AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
      have hsm : ∀ s : ℤ, shiftMonomial (fun _ : Fin 1 => s) = hom (AddMonoidAlgebra.single s 1) := by
        intro s; unfold shiftMonomial; rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
      rw [hsm (-p), hsm p]
      change hom _ = hom _ * hom _ + hom _ + hom _ * hom _ + hom _
      simp only [← map_mul, ← map_add]
  -- Define the canonical ordered product cocycle factor `cProd : Finset (Fin 2 × ℤ) → ℂ`
  -- and the constant generator character `s ∈ {1, -1}` via the 5-term relation.
  -- Exact recursive ordered Weyl product phase on any list of basis indices.
  -- Because `H` is isotropic, `ordPhaseL` is invariant under arbitrary permutations,
  -- satisfies `ordPhaseL (i :: i :: L) = ordPhaseL L`, and satisfies the exact cocycle
  -- identity `ordPhaseL (L₁ ++ L₂) = weylCocycle (sum L₁) (sum L₂) * ordPhaseL L₁ * ordPhaseL L₂`.
  let ordPhaseL : List (Fin 2 × ℤ) → ℂ := ordPhaseList basisVec
  have hbasis_mem : ∀ i : Fin 2 × ℤ, basisVec i ∈ H := fun ⟨k, a⟩ => by
    fin_cases k
    · exact ⟨(AddMonoidAlgebra.single a 1, 0), rfl⟩
    · exact ⟨(0, AddMonoidAlgebra.single a 1), rfl⟩
  have hlist_mem : ∀ L : List (Fin 2 × ℤ), (L.map basisVec).sum ∈ H := by
    intro L; induction L with
    | nil => exact H.zero_mem
    | cons i rest ih => simp only [List.map_cons, List.sum_cons]; exact H.add_mem (hbasis_mem i) ih
  have hord_pm : ∀ L : List (Fin 2 × ℤ), ordPhaseL L = 1 ∨ ordPhaseL L = -1 := by
    intro L; induction L with
    | nil => exact Or.inl rfl
    | cons i rest ih =>
      simp only [ordPhaseL, ordPhaseList] at ih ⊢
      have h1 := weylCocycle2_pm_one_of_comm (basisVec i) (rest.map basisVec).sum
        (hH_iso _ (hbasis_mem i) _ (hlist_mem rest))
      rcases h1 with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
  have hord_swap : ∀ (a b : Fin 2 × ℤ) (rest : List (Fin 2 × ℤ)),
      ordPhaseL (a :: b :: rest) = ordPhaseL (b :: a :: rest) := by
    intro a b rest
    simp only [ordPhaseL, ordPhaseList, List.map_cons, List.sum_cons]
    have h1 := weylCocycle2_assoc (basisVec a) (basisVec b) (rest.map basisVec).sum
    have h2 := weylCocycle2_assoc (basisVec b) (basisVec a) (rest.map basisVec).sum
    have hcomm := hcoc_comm _ (hbasis_mem a) _ (hbasis_mem b)
    have hadd_comm : basisVec a + basisVec b = basisVec b + basisVec a := add_comm _ _
    calc weylCocycle (basisVec a) (basisVec b + (rest.map basisVec).sum) *
          (weylCocycle (basisVec b) (rest.map basisVec).sum * ordPhaseL rest)
        = (weylCocycle (basisVec b) (rest.map basisVec).sum *
            weylCocycle (basisVec a) (basisVec b + (rest.map basisVec).sum)) * ordPhaseL rest := by ring
      _ = (weylCocycle (basisVec a) (basisVec b) *
            weylCocycle (basisVec a + basisVec b) (rest.map basisVec).sum) * ordPhaseL rest := by
            rw [← h1]
      _ = (weylCocycle (basisVec b) (basisVec a) *
            weylCocycle (basisVec b + basisVec a) (rest.map basisVec).sum) * ordPhaseL rest := by
            rw [hcomm, hadd_comm]
      _ = (weylCocycle (basisVec a) (rest.map basisVec).sum *
            weylCocycle (basisVec b) (basisVec a + (rest.map basisVec).sum)) * ordPhaseL rest := by
            rw [h2]
      _ = weylCocycle (basisVec b) (basisVec a + (rest.map basisVec).sum) *
          (weylCocycle (basisVec a) (rest.map basisVec).sum * ordPhaseL rest) := by ring
  have hord_perm : ∀ {L₁ L₂ : List (Fin 2 × ℤ)}, L₁.Perm L₂ → ordPhaseL L₁ = ordPhaseL L₂ := by
    intro L₁ L₂ hp
    induction hp with
    | nil => rfl
    | cons a _ ih =>
      simp only [ordPhaseL, ordPhaseList, ih]
      congr 2
      exact (List.Perm.map basisVec ‹_›).sum_eq
    | swap a b rest => exact hord_swap b a rest
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hord_append : ∀ L₁ L₂ : List (Fin 2 × ℤ),
      ordPhaseL (L₁ ++ L₂) =
        weylCocycle (L₁.map basisVec).sum (L₂.map basisVec).sum * ordPhaseL L₁ * ordPhaseL L₂ := by
    intro L₁ L₂; induction L₁ with
    | nil => simp [ordPhaseL, ordPhaseList, weylCocycle2_zero_left]
    | cons a rest ih =>
      simp only [ordPhaseL] at ih ⊢
      simp only [List.cons_append, ordPhaseList, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      rw [ih]
      have hassoc := weylCocycle2_assoc (basisVec a) (rest.map basisVec).sum (L₂.map basisVec).sum
      calc weylCocycle (basisVec a) ((rest.map basisVec).sum + (L₂.map basisVec).sum) *
            (weylCocycle (rest.map basisVec).sum (L₂.map basisVec).sum * ordPhaseL rest * ordPhaseL L₂)
          = (weylCocycle (rest.map basisVec).sum (L₂.map basisVec).sum *
              weylCocycle (basisVec a) ((rest.map basisVec).sum + (L₂.map basisVec).sum)) *
            ordPhaseL rest * ordPhaseL L₂ := by ring
        _ = (weylCocycle (basisVec a) (rest.map basisVec).sum *
              weylCocycle (basisVec a + (rest.map basisVec).sum) (L₂.map basisVec).sum) *
            ordPhaseL rest * ordPhaseL L₂ := by rw [← hassoc]
        _ = weylCocycle (basisVec a + (rest.map basisVec).sum) (L₂.map basisVec).sum *
            (weylCocycle (basisVec a) (rest.map basisVec).sum * ordPhaseL rest) * ordPhaseL L₂ := by ring
  have hord_dup : ∀ (L : List (Fin 2 × ℤ)), ordPhaseL (L ++ L) = 1 := by
    intro L; induction L with
    | nil => rfl
    | cons a rest ih =>
      have hp : (a :: rest ++ a :: rest).Perm (a :: a :: (rest ++ rest)) := by
        exact List.Perm.cons a (List.perm_middle (l₁ := rest) (a := a) (l₂ := rest))
      rw [hord_perm hp]
      have hpair : ∀ R : List (Fin 2 × ℤ), ordPhaseL (a :: a :: R) = ordPhaseL R := by
        intro R
        simp only [ordPhaseL, ordPhaseList, List.map_cons, List.sum_cons]
        have hassoc := weylCocycle2_assoc (basisVec a) (basisVec a) (R.map basisVec).sum
        calc weylCocycle (basisVec a) (basisVec a + (R.map basisVec).sum) *
              (weylCocycle (basisVec a) (R.map basisVec).sum * ordPhaseL R)
            = (weylCocycle (basisVec a) (R.map basisVec).sum *
                weylCocycle (basisVec a) (basisVec a + (R.map basisVec).sum)) * ordPhaseL R := by ring
          _ = (weylCocycle (basisVec a) (basisVec a) *
                weylCocycle (basisVec a + basisVec a) (R.map basisVec).sum) * ordPhaseL R := by
                rw [← hassoc]
          _ = ordPhaseL R := by
                rw [weylCocycle2_self, weylCocycle2_add_self, weylCocycle2_zero_left, one_mul, one_mul]
      rw [hpair, ih]
  -- Lift `ordPhaseL` to `Finset (Fin 2 × ℤ)` using `Finset.toList`
  let cProd : Finset (Fin 2 × ℤ) → ℂ := fun S => ordPhaseL S.toList
  have hcProd_empty : cProd ∅ = 1 := by simp [cProd, ordPhaseL, ordPhaseList]
  have hcProd_singleton : ∀ i : Fin 2 × ℤ, cProd {i} = 1 := by
    intro i; simp [cProd, ordPhaseL, ordPhaseList, weylCocycle2_zero_right]
  have hcProd_pm : ∀ S : Finset (Fin 2 × ℤ), cProd S = 1 ∨ cProd S = -1 := fun S => hord_pm S.toList
  have hcProd_mul : ∀ S T : Finset (Fin 2 × ℤ),
      cProd S * cProd T = weylCocycle (∑ i ∈ S, basisVec i) (∑ l ∈ T, basisVec l) *
        cProd (symmDiff S T) := by
    intro S T
    have hsum_L : ∀ A : Finset (Fin 2 × ℤ), (A.toList.map basisVec).sum = ∑ i ∈ A, basisVec i := by
      intro A; exact Finset.sum_map_toList A basisVec
    have hperm_S : S.toList.Perm ((S ∩ T).toList ++ (S \ T).toList) := by
      have hnd : ((S ∩ T).toList ++ (S \ T).toList).Nodup := by
        rw [List.nodup_append]
        refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
        intro x hx1 y hx2 hxy; subst hxy
        rw [Finset.mem_toList] at hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      refine List.perm_ext_iff_of_nodup (Finset.nodup_toList S) hnd |>.mpr ?_
      intro x; rw [List.mem_append, Finset.mem_toList, Finset.mem_toList, Finset.mem_toList,
        Finset.mem_inter, Finset.mem_sdiff]
      by_cases h : x ∈ T <;> simp [h]
    have hperm_T : T.toList.Perm ((S ∩ T).toList ++ (T \ S).toList) := by
      have hnd : ((S ∩ T).toList ++ (T \ S).toList).Nodup := by
        rw [List.nodup_append]
        refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
        intro x hx1 y hx2 hxy; subst hxy
        rw [Finset.mem_toList] at hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
      refine List.perm_ext_iff_of_nodup (Finset.nodup_toList T) hnd |>.mpr ?_
      intro x; rw [List.mem_append, Finset.mem_toList, Finset.mem_toList, Finset.mem_toList,
        Finset.mem_inter, Finset.mem_sdiff]
      by_cases h : x ∈ S <;> simp [h]
    have hperm_sym : (symmDiff S T).toList.Perm ((S \ T).toList ++ (T \ S).toList) := by
      have hnd : ((S \ T).toList ++ (T \ S).toList).Nodup := by
        rw [List.nodup_append]
        refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
        intro x hx1 y hx2 hxy; subst hxy
        rw [Finset.mem_toList] at hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
      refine List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd |>.mpr ?_
      intro x; rw [List.mem_append, Finset.mem_toList, Finset.mem_toList, Finset.mem_toList,
        Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_sdiff]
    have hperm_all : (S.toList ++ T.toList).Perm
        (((S ∩ T).toList ++ (S ∩ T).toList) ++ ((S \ T).toList ++ (T \ S).toList)) := by
      have h1 := hperm_S.append hperm_T
      refine h1.trans ?_
      have ha : (((S ∩ T).toList ++ (S \ T).toList) ++ ((S ∩ T).toList ++ (T \ S).toList)).Perm
          ((S ∩ T).toList ++ ((S \ T).toList ++ (S ∩ T).toList) ++ (T \ S).toList) := by
        simp only [List.append_assoc]; exact List.Perm.refl _
      have hb : ((S ∩ T).toList ++ ((S \ T).toList ++ (S ∩ T).toList) ++ (T \ S).toList).Perm
          ((S ∩ T).toList ++ ((S ∩ T).toList ++ (S \ T).toList) ++ (T \ S).toList) :=
        ((List.perm_append_comm).append_left _).append_right _
      have hc : ((S ∩ T).toList ++ ((S ∩ T).toList ++ (S \ T).toList) ++ (T \ S).toList).Perm
          (((S ∩ T).toList ++ (S ∩ T).toList) ++ ((S \ T).toList ++ (T \ S).toList)) := by
        simp only [List.append_assoc]; exact List.Perm.refl _
      exact (ha.trans hb).trans hc
    have happ := hord_append S.toList T.toList
    rw [hsum_L, hsum_L] at happ
    have hred : ordPhaseL (S.toList ++ T.toList) = cProd (symmDiff S T) := by
      rw [hord_perm hperm_all, hord_append, hord_dup, mul_one,
          show (((S ∩ T).toList ++ (S ∩ T).toList).map basisVec).sum = 0 by
            rw [List.map_append, List.sum_append, weylCocycle2_add_self],
          weylCocycle2_zero_left, one_mul, ← hord_perm hperm_sym]
    have hsq : weylCocycle (∑ i ∈ S, basisVec i) (∑ l ∈ T, basisVec l) *
        weylCocycle (∑ i ∈ S, basisVec i) (∑ l ∈ T, basisVec l) = 1 := by
      have hpm := weylCocycle2_pm_one_of_comm (∑ i ∈ S, basisVec i) (∑ l ∈ T, basisVec l)
        (hH_iso _ (H.sum_mem fun i _ => hbasis_mem i) _ (H.sum_mem fun l _ => hbasis_mem l))
      rcases hpm with h | h <;> simp [h]
    have hmul_eq : weylCocycle (∑ i ∈ S, basisVec i) (∑ l ∈ T, basisVec l) * (cProd S * cProd T) =
        cProd (symmDiff S T) := by
      rw [← mul_assoc]; exact happ.symm.trans hred
    calc cProd S * cProd T
        = (weylCocycle (∑ i ∈ S, basisVec i) (∑ l ∈ T, basisVec l) *
            weylCocycle (∑ i ∈ S, basisVec i) (∑ l ∈ T, basisVec l)) * (cProd S * cProd T) := by
            rw [hsq, one_mul]
      _ = weylCocycle (∑ i ∈ S, basisVec i) (∑ l ∈ T, basisVec l) *
            (weylCocycle (∑ i ∈ S, basisVec i) (∑ l ∈ T, basisVec l) * (cProd S * cProd T)) := by ring
      _ = weylCocycle (∑ i ∈ S, basisVec i) (∑ l ∈ T, basisVec l) * cProd (symmDiff S T) := by
            rw [hmul_eq]
  have hcProd_shift : ∀ (m : ℤ) (S : Finset (Fin 2 × ℤ)),
      cProd (S.image (fun ⟨k, a⟩ => (k, a + m))) = cProd S := by
    intro m S
    let fsh : Fin 2 × ℤ → Fin 2 × ℤ := fun ⟨k, a⟩ => (k, a + m)
    have hfsh_inj : Function.Injective fsh := fun ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ h => by
      simp only [fsh, Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    have hbi_sh : ∀ ka : Fin 2 × ℤ, basisVec (fsh ka) = shiftVec (fun _ => p * m) (basisVec ka) := by
      rintro ⟨k, a⟩
      fin_cases k
      · change e0 (a + m) = shiftVec (fun _ => p * m) (e0 a)
        rw [he0_eq, he0_eq, shiftVec_add]
        congr 1; funext _; dsimp only [Pi.add_apply]; ring
      · change e1 (a + m) = shiftVec (fun _ => p * m) (e1 a)
        rw [he1_eq, he1_eq, shiftVec_add]
        congr 1; funext _; dsimp only [Pi.add_apply]; ring
    have hsum_sh : ∀ rest : List (Fin 2 × ℤ),
        ((rest.map fsh).map basisVec).sum = shiftVec (fun _ => p * m) (rest.map basisVec).sum := by
      intro rest; induction rest with
      | nil => funext i; simp [shiftVec]
      | cons ka' r' ihr =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            ihr, hbi_sh ka']
        funext i; simp [shiftVec, mul_add]
    have hord_sh : ∀ L : List (Fin 2 × ℤ), ordPhaseL (L.map fsh) = ordPhaseL L := by
      intro L; induction L with
      | nil => rfl
      | cons ka rest ih =>
        rw [List.map_cons]
        change weylCocycle (basisVec (fsh ka)) ((rest.map fsh).map basisVec).sum * ordPhaseL (rest.map fsh) =
          weylCocycle (basisVec ka) (rest.map basisVec).sum * ordPhaseL rest
        rw [ih, hbi_sh ka, hsum_sh rest, weylCocycle2_shift]
    have hperm_im : (S.image fsh).toList.Perm (S.toList.map fsh) := by
      refine List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        ((Finset.nodup_toList S).map hfsh_inj) |>.mpr ?_
      intro x; simp [Finset.mem_toList, Finset.mem_image]
    exact (hord_perm hperm_im).trans (hord_sh S.toList)
  -- Now prove `hχ_exists` cleanly!
  have hχ_exists : ∃ (χ : PauliVec 2 1 1 → ℂ),
      χ 0 = 1 ∧
      (∀ u ∈ H, ∀ w ∈ H, χ u * χ w = weylCocycle u w * χ (u + w)) ∧
      (∀ u ∈ H, starRingEnd ℂ (χ u) = χ u) ∧
      (∀ u ∈ H, kiPhasePow α (Int.ofNat P) u * χ ((symplecticPow α.M p).mulVec u) = χ u) ∧
      (∀ u ∈ H, χ (shiftVec (fun _ => p) u) = χ u) ∧
      (χ (vec1ToPauli v) = 1 ∨ χ (vec1ToPauli v) = -1) ∧
      (∀ u ∈ H, (symplecticPow α.M p).mulVec u ∈ H) ∧
      (∀ m : ℤ, ∀ u ∈ H, shiftVec (fun _ => p * m) u ∈ H) := by
    classical
    let χ_of : (Fin 2 × ℤ → ℂ) → PauliVec 2 1 1 → ℂ := fun g u =>
      if h : ∃ x : Laurent1 × Laurent1, φ x = u then
        let S := basisList h.choose
        cProd S * ∏ i ∈ S, g i
      else 0
    have hχ_of_phi : ∀ (g : Fin 2 × ℤ → ℂ) (x : Laurent1 × Laurent1),
        χ_of g (φ x) = cProd (basisList x) * ∏ i ∈ basisList x, g i := by
      intro g x
      have hex : ∃ z : Laurent1 × Laurent1, φ z = φ x := ⟨x, rfl⟩
      have hch : hex.choose = x := hφ_inj hex.choose_spec
      dsimp only [χ_of]
      rw [dite_eq_left hex, hch]
    have hlist_eq : ∀ x : Laurent1 × Laurent1, φ x = ∑ i ∈ basisList x, basisVec i := by
      intro ⟨f, g'⟩
      have hsupp_disj : Disjoint (f.coeff.support.image (fun a => ((0 : Fin 2), a)))
          (g'.coeff.support.image (fun a => ((1 : Fin 2), a))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
        cases h
      dsimp only [basisList]
      rw [Finset.sum_union hsupp_disj,
          Finset.sum_image (fun a _ b _ h => by injection h),
          Finset.sum_image (fun a _ b _ h => by injection h)]
      have hsum_z2 : ∀ h : Laurent1, h = ∑ a ∈ h.coeff.support, AddMonoidAlgebra.single a 1 := by
        intro h
        refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
        change h.coeff k = (∑ a ∈ h.coeff.support, AddMonoidAlgebra.single a 1).coeff k
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        by_cases hk : k ∈ h.coeff.support
        · rw [Finset.sum_eq_single k]
          · rcases zmod2_eq_0_or_1 (h.coeff k) with h0 | h1
            · exact absurd h0 (Finsupp.mem_support_iff.mp hk)
            · rw [laurent1_single_coeff, ite_eq_left rfl, h1]
          · intro n _ hnk; rw [laurent1_single_coeff, ite_eq_right hnk]
          · intro hn; exact absurd hk hn
        · rw [Finset.sum_eq_zero fun n hn => by
            rw [laurent1_single_coeff, ite_eq_right (show n ≠ k from fun heq => hk (heq ▸ hn))]]
          exact not_not.mp (mt Finsupp.mem_support_iff.mpr hk)
      conv_lhs => rw [hsum_z2 f, hsum_z2 g']
      have hpair : (∑ a ∈ f.coeff.support, AddMonoidAlgebra.single a (1 : ZMod 2),
          ∑ b ∈ g'.coeff.support, AddMonoidAlgebra.single b (1 : ZMod 2)) =
          (∑ a ∈ f.coeff.support, (AddMonoidAlgebra.single a (1 : ZMod 2), (0 : Laurent1))) +
          (∑ b ∈ g'.coeff.support, ((0 : Laurent1), AddMonoidAlgebra.single b (1 : ZMod 2))) := by
        ext <;> simp [Prod.fst_sum, Prod.snd_sum]
      rw [hpair, map_add, map_sum, map_sum]; rfl
    have hlist_add : ∀ x y : Laurent1 × Laurent1, basisList (x + y) = symmDiff (basisList x) (basisList y) := by
      intro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩
      ext ⟨k, a⟩
      fin_cases k
      · simp only [basisList, Finset.mem_union, Finset.mem_image, Prod.mk.injEq,
          Fin.zero_eta, true_and, Fin.one_eq_zero_iff, Finset.mem_symmDiff,
          Finsupp.mem_support_iff, Prod.mk_add_mk, AddMonoidAlgebra.coeff_add, ne_eq]
        rcases zmod2_eq_0_or_1 (f₁.coeff a) with h1 | h1 <;>
        rcases zmod2_eq_0_or_1 (f₂.coeff a) with h2 | h2 <;> simp [h1, h2, CharTwo.add_self_eq_zero]
      · simp only [basisList, Finset.mem_union, Finset.mem_image, Prod.mk.injEq,
          Finset.mem_symmDiff, Finsupp.mem_support_iff, Prod.mk_add_mk,
          AddMonoidAlgebra.coeff_add, ne_eq]
        rcases zmod2_eq_0_or_1 (g₁.coeff a) with h1 | h1 <;>
        rcases zmod2_eq_0_or_1 (g₂.coeff a) with h2 | h2 <;> simp [h1, h2, CharTwo.add_self_eq_zero]
    have hχ_props : ∀ g : Fin 2 × ℤ → ℂ, (∀ i, g i = 1 ∨ g i = -1) →
        χ_of g 0 = 1 ∧
        (∀ u ∈ H, ∀ w ∈ H, χ_of g u * χ_of g w = weylCocycle u w * χ_of g (u + w)) ∧
        (∀ u ∈ H, starRingEnd ℂ (χ_of g u) = χ_of g u) := by
      intro g hg
      have hg_pm : ∀ S : Finset (Fin 2 × ℤ), (∏ i ∈ S, g i) = 1 ∨ (∏ i ∈ S, g i) = -1 := fun S =>
        Finset.prod_induction _ (fun z => z = 1 ∨ z = -1)
          (fun a b ha hb => by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num)
          (Or.inl rfl) (fun i _ => hg i)
      refine ⟨?_, ?_, ?_⟩
      · rw [← map_zero φ, hχ_of_phi g 0]
        simp [basisList, hcProd_empty]
      · intro u ⟨x, hx⟩ w ⟨y, hy⟩
        have hxu : ∃ z, φ z = u := ⟨x, hx⟩
        have hyw : ∃ z, φ z = w := ⟨y, hy⟩
        have hxy : ∃ z, φ z = u + w := ⟨x + y, by rw [map_add, hx, hy]⟩
        have hchx : hxu.choose = x := hφ_inj (hxu.choose_spec.trans hx.symm)
        have hchy : hyw.choose = y := hφ_inj (hyw.choose_spec.trans hy.symm)
        have hchxy : hxy.choose = x + y := hφ_inj (hxy.choose_spec.trans (by rw [map_add, hx, hy]))
        simp only [χ_of, hxu, hyw, hxy, ↓reduceDIte, hchx, hchy, hchxy, hlist_add]
        have hg_mul : (∏ i ∈ basisList x, g i) * (∏ i ∈ basisList y, g i) =
            ∏ i ∈ symmDiff (basisList x) (basisList y), g i := by
          have hg_sq : ∀ i, g i * g i = 1 := fun i => by rcases hg i with h | h <;> simp [h]
          have h1 := Finset.prod_inter_mul_prod_sdiff (basisList x) (basisList y) g
          have h2 := Finset.prod_inter_mul_prod_sdiff (basisList y) (basisList x) g
          have hsym : ∏ i ∈ symmDiff (basisList x) (basisList y), g i =
              (∏ i ∈ basisList x \ basisList y, g i) * (∏ i ∈ basisList y \ basisList x, g i) :=
            Finset.prod_union disjoint_sdiff_sdiff
          rw [hsym, ← h1, ← h2]
          have hinter : (basisList y ∩ basisList x) = (basisList x ∩ basisList y) := Finset.inter_comm _ _
          rw [hinter]
          have hsq_inter : (∏ i ∈ basisList x ∩ basisList y, g i) *
              (∏ i ∈ basisList x ∩ basisList y, g i) = 1 := by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => hg_sq i
          calc (∏ i ∈ basisList x ∩ basisList y, g i) * (∏ i ∈ basisList x \ basisList y, g i) *
                ((∏ i ∈ basisList x ∩ basisList y, g i) * (∏ i ∈ basisList y \ basisList x, g i))
              = ((∏ i ∈ basisList x ∩ basisList y, g i) * (∏ i ∈ basisList x ∩ basisList y, g i)) *
                ((∏ i ∈ basisList x \ basisList y, g i) * (∏ i ∈ basisList y \ basisList x, g i)) := by ring
            _ = (∏ i ∈ basisList x \ basisList y, g i) * (∏ i ∈ basisList y \ basisList x, g i) := by
                rw [hsq_inter, one_mul]
        rw [← hx, ← hy, hlist_eq x, hlist_eq y]
        calc cProd (basisList x) * (∏ i ∈ basisList x, g i) *
              (cProd (basisList y) * (∏ i ∈ basisList y, g i))
            = (cProd (basisList x) * cProd (basisList y)) *
              ((∏ i ∈ basisList x, g i) * (∏ i ∈ basisList y, g i)) := by ring
          _ = weylCocycle (∑ i ∈ basisList x, basisVec i) (∑ l ∈ basisList y, basisVec l) *
              (cProd (symmDiff (basisList x) (basisList y)) *
                ∏ i ∈ symmDiff (basisList x) (basisList y), g i) := by
                rw [hcProd_mul, hg_mul]; ring
      · intro u ⟨x, hx⟩
        rw [← hx, hχ_of_phi g x]
        rcases hcProd_pm (basisList x) with hc | hc <;>
        rcases hg_pm (basisList x) with hg' | hg' <;> simp [hc, hg']
    let χ1 := χ_of genSign
    have hTs : ∀ a : ℤ, (AddMonoidAlgebra.single a (1 : ZMod 2)).coeff.support = {a} := fun a => by
      ext n; simp only [Finsupp.mem_support_iff, laurent1_single_coeff, Finset.mem_singleton]
      by_cases h : a = n <;> simp [h, eq_comm]
    have hχ1_gen : ∀ i : Fin 2 × ℤ, χ1 (basisVec i) = genSign i := by
      intro ⟨k, a⟩
      fin_cases k
      · change χ_of genSign (φ (AddMonoidAlgebra.single a 1, 0)) = genSign (0, a)
        rw [hχ_of_phi]; dsimp only [basisList]; rw [hTs a]
        simp [hcProd_singleton]
      · change χ_of genSign (φ (0, AddMonoidAlgebra.single a 1)) = genSign (1, a)
        rw [hχ_of_phi]; dsimp only [basisList]; rw [hTs a]
        simp [hcProd_singleton]
    let s : ℂ := kiPhasePow α (Int.ofNat P) (e0 0) *
      kiPhasePow α (Int.ofNat P) (e1 0) * χ1 ((symplecticPow α.M p).mulVec (e1 0))
    have hs_pm : s = 1 ∨ s = -1 := by
      have h0 := kiPhasePow_pm_one α (Int.ofNat P) (e0 0)
      have h1 := kiPhasePow_pm_one α (Int.ofNat P) (e1 0)
      have hmem5 : (symplecticPow α.M p).mulVec (e1 0) ∈ H := by
        rw [he_5term]
        exact H.add_mem (H.add_mem (H.add_mem ⟨(0, AddMonoidAlgebra.single (-1) 1), rfl⟩
          ⟨(0, AddMonoidAlgebra.single 0 1), rfl⟩) ⟨(0, AddMonoidAlgebra.single 1 1), rfl⟩)
          ⟨(AddMonoidAlgebra.single 0 1, 0), rfl⟩
      have h2 : χ1 ((symplecticPow α.M p).mulVec (e1 0)) = 1 ∨
          χ1 ((symplecticPow α.M p).mulVec (e1 0)) = -1 := by
        rcases hmem5 with ⟨z, hz⟩
        have hex : ∃ w, φ w = (symplecticPow α.M p).mulVec (e1 0) := ⟨z, hz⟩
        simp only [χ1, χ_of, hex, ↓reduceDIte]
        have hg_pm' : ∀ S, (∏ i ∈ S, genSign i) = 1 ∨ (∏ i ∈ S, genSign i) = -1 := fun S =>
          Finset.prod_induction _ (fun z => z = 1 ∨ z = -1)
            (fun a b ha hb => by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num)
            (Or.inl rfl) fun ⟨k, a⟩ _ => by
              fin_cases k
              · exact Or.inl rfl
              · exact kiPhasePow_pm_one α (Int.ofNat P) (e0 a)
        rcases hcProd_pm (basisList hex.choose) with hc | hc <;>
        rcases hg_pm' (basisList hex.choose) with hg' | hg' <;> simp [hc, hg']
      have hs_eq : s = kiPhasePow α (Int.ofNat P) (e0 0) * kiPhasePow α (Int.ofNat P) (e1 0) *
          χ1 ((symplecticPow α.M p).mulVec (e1 0)) := rfl
      rw [hs_eq]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rw [h0, h1, h2] <;> norm_num
    let g_final : Fin 2 × ℤ → ℂ := fun i => s * genSign i
    have hg_final_pm : ∀ i, g_final i = 1 ∨ g_final i = -1 := fun ⟨k, a⟩ => by
      dsimp only [g_final]
      fin_cases k
      · rcases hs_pm with hs | hs <;> simp [hs, genSign]
      · have hg0 := kiPhasePow_pm_one α (Int.ofNat P) (e0 a)
        dsimp only [genSign]; rw [ite_eq_right (by decide)]
        rcases hs_pm with hs | hs <;> rcases hg0 with hg' | hg' <;> rw [hs, hg'] <;> norm_num
    let χ := χ_of g_final
    have hχ := hχ_props g_final hg_final_pm
    have hχ_gen : ∀ i, χ (basisVec i) = s * genSign i := by
      intro ⟨k, a⟩
      fin_cases k
      · change χ_of g_final (φ (AddMonoidAlgebra.single a 1, 0)) = s * genSign (0, a)
        rw [hχ_of_phi]; dsimp only [basisList]; rw [hTs a]
        simp [g_final, hcProd_singleton]
      · change χ_of g_final (φ (0, AddMonoidAlgebra.single a 1)) = s * genSign (1, a)
        rw [hχ_of_phi]; dsimp only [basisList]; rw [hTs a]
        simp [g_final, hcProd_singleton]
    have hχ_on_H : ∀ u ∈ H,
        χ u = s ^ (if h : ∃ z, φ z = u then (basisList h.choose).card else 0) * χ1 u := by
      intro u ⟨z, hz⟩
      have hex : ∃ w, φ w = u := ⟨z, hz⟩
      simp only [χ, χ1, χ_of, hex, ↓reduceDIte, g_final, Finset.prod_mul_distrib, Finset.prod_const]
      ring
    have hshift_mul_H : ∀ (m : ℤ) (w : PauliVec 2 1 1), w ∈ H → shiftVec (fun _ => p * m) w ∈ H := by
      intro m w ⟨⟨f, g⟩, hw⟩
      rw [← hw]
      refine ⟨(AddMonoidAlgebra.single m 1 * f, AddMonoidAlgebra.single m 1 * g), ?_⟩
      have hf_m : frob2^[j] (AddMonoidAlgebra.single m (1 : ZMod 2)) = AddMonoidAlgebra.single (p * m) 1 := by
        rw [frob2_iter_eq_pow]; exact hsingle_pow2_global j m
      have hmul_f : ∀ x : Laurent1, frob2^[j] (AddMonoidAlgebra.single m 1 * x) =
          AddMonoidAlgebra.single (p * m) 1 * frob2^[j] x := by
        intro x; rw [← frob2Iter_apply, map_mul, frob2Iter_apply, frob2Iter_apply, hf_m]
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hmul_f]
      funext i; cases i with
      | inl q =>
        fin_cases q; simp only [vec1ToPauli, shiftVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        let hom : Laurent1 →+* LaurentPoly 2 1 :=
          AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
        have hsm : shiftMonomial (fun _ : Fin 1 => p * m) = hom (AddMonoidAlgebra.single (p * m) 1) := by
          unfold shiftMonomial; rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
        rw [hsm]; change hom _ = hom _ * hom _; rw [← map_mul]; congr 1; ring
      | inr q =>
        fin_cases q; simp only [vec1ToPauli, shiftVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        let hom : Laurent1 →+* LaurentPoly 2 1 :=
          AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
        have hsm : shiftMonomial (fun _ : Fin 1 => p * m) = hom (AddMonoidAlgebra.single (p * m) 1) := by
          unfold shiftMonomial; rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
        rw [hsm]; change hom _ = hom _ * hom _; rw [← map_mul]; congr 1; ring
    have hχ_shift_mul : ∀ (m : ℤ) (u : PauliVec 2 1 1), u ∈ H →
        χ (shiftVec (fun _ => p * m) u) = χ u := by
      intro m u ⟨⟨f, g⟩, hu⟩
      let fsh : Fin 2 × ℤ → Fin 2 × ℤ := fun ⟨k, a⟩ => (k, a + m)
      have hfsh_inj : Function.Injective fsh := fun ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ h => by
        simp only [fsh, Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
      have hsh_phi : shiftVec (fun _ => p * m) (φ (f, g)) =
          φ (AddMonoidAlgebra.single m 1 * f, AddMonoidAlgebra.single m 1 * g) := by
        have hf_m : frob2^[j] (AddMonoidAlgebra.single m (1 : ZMod 2)) = AddMonoidAlgebra.single (p * m) 1 := by
          rw [frob2_iter_eq_pow]; exact hsingle_pow2_global j m
        have hmul_f : ∀ x : Laurent1, frob2^[j] (AddMonoidAlgebra.single m 1 * x) =
            AddMonoidAlgebra.single (p * m) 1 * frob2^[j] x := by
          intro x; rw [← frob2Iter_apply, map_mul, frob2Iter_apply, frob2Iter_apply, hf_m]
        simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hmul_f]
        funext i; cases i with
        | inl q =>
          fin_cases q; simp only [vec1ToPauli, shiftVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          let hom : Laurent1 →+* LaurentPoly 2 1 :=
            AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
          have hsm : shiftMonomial (fun _ : Fin 1 => p * m) = hom (AddMonoidAlgebra.single (p * m) 1) := by
            unfold shiftMonomial; rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
          rw [hsm]; change hom _ * hom _ = hom _; rw [← map_mul]; congr 1; ring
        | inr q =>
          fin_cases q; simp only [vec1ToPauli, shiftVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          let hom : Laurent1 →+* LaurentPoly 2 1 :=
            AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
          have hsm : shiftMonomial (fun _ : Fin 1 => p * m) = hom (AddMonoidAlgebra.single (p * m) 1) := by
            unfold shiftMonomial; rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
          rw [hsm]; change hom _ * hom _ = hom _; rw [← map_mul]; congr 1; ring
      have hlist_sh : basisList (AddMonoidAlgebra.single m 1 * f, AddMonoidAlgebra.single m 1 * g) =
          (basisList (f, g)).image fsh := by
        have hsupp_mul : ∀ x : Laurent1,
            (AddMonoidAlgebra.single m 1 * x).coeff.support = x.coeff.support.image (· + m) := by
          intro x; ext n
          simp only [Finsupp.mem_support_iff, laurent1_single_one_mul_coeff, Finset.mem_image]
          constructor
          · intro hn; exact ⟨n - m, hn, by omega⟩
          · rintro ⟨a, ha, rfl⟩; simpa [add_sub_cancel_right] using ha
        dsimp only [basisList]
        rw [hsupp_mul f, hsupp_mul g, Finset.image_union,
            Finset.image_image, Finset.image_image, Finset.image_image, Finset.image_image]
        rfl
      rw [← hu, hsh_phi]
      change χ_of g_final (φ _) = χ_of g_final (φ _)
      rw [hχ_of_phi g_final, hχ_of_phi g_final, hlist_sh]
      have hcs : cProd ((basisList (f, g)).image fsh) = cProd (basisList (f, g)) := hcProd_shift m _
      rw [hcs]
      congr 1
      rw [Finset.prod_image (fun a _ b _ h => hfsh_inj h)]
      refine Finset.prod_congr rfl fun ⟨k, a⟩ _ => ?_
      fin_cases k
      · simp [fsh, g_final, genSign]
      · simp only [fsh, g_final, genSign, he0_eq]
        rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        congr 1
        have hfun : (fun _ : Fin 1 => p * (a + m)) = (fun _ => p * m) + (fun _ => p * a) := by
          funext _; dsimp only [Pi.add_apply]; ring
        rw [hfun, ← shiftVec_add, kiPhasePow_shift]
    have hχ_shift : ∀ u ∈ H, χ (shiftVec (fun _ => p) u) = χ u := by
      intro u hu; simpa [mul_one] using hχ_shift_mul 1 u hu
    have hMp_e0 : ∀ a : ℤ, (symplecticPow α.M p).mulVec (e0 a) = e1 a := by
      intro a
      rw [he0_eq a, he1_eq a]
      have hsh : (symplecticPow α.M p).mulVec (shiftVec (fun _ => p * a) (vec1ToPauli v)) =
          shiftVec (fun _ => p * a) ((symplecticPow α.M p).mulVec (vec1ToPauli v)) := by
        funext i; simp only [Matrix.mulVec, dotProduct, shiftVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsh, ki_symplecticPow_vec1ToPauli α hα p v]
    have hMp_e1 : ∀ a : ℤ, (symplecticPow α.M p).mulVec (e1 a) =
        e1 (a - 1) + e1 a + e1 (a + 1) + e0 a := by
      intro a
      have hsh_eq : ∀ d : ℤ, shiftVec (fun _ => p * a) (e1 d) = e1 (a + d) := fun d => by
        rw [he1_eq d, he1_eq (a + d), shiftVec_add]; congr 1; funext _; dsimp only [Pi.add_apply]; ring
      have hsh_eq0 : shiftVec (fun _ => p * a) (e0 0) = e0 a := by
        rw [he0_eq 0, he0_eq a, shiftVec_add]; congr 1; funext _; dsimp only [Pi.add_apply]; ring
      have h1 : e1 a = shiftVec (fun _ => p * a) (e1 0) := by rw [hsh_eq 0, add_zero]
      rw [h1]
      have hsh : (symplecticPow α.M p).mulVec (shiftVec (fun _ => p * a) (e1 0)) =
          shiftVec (fun _ => p * a) ((symplecticPow α.M p).mulVec (e1 0)) := by
        funext i; simp only [Matrix.mulVec, dotProduct, shiftVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsh, he_5term]
      have hadd_sh : ∀ x y : PauliVec 2 1 1,
          shiftVec (fun _ => p * a) (x + y) = shiftVec (fun _ => p * a) x + shiftVec (fun _ => p * a) y := by
        intro x y; funext i; simp [shiftVec, mul_add]
      rw [hadd_sh, hadd_sh, hadd_sh, hsh_eq (-1), hsh_eq 0, hsh_eq 1, hsh_eq0]
      simp [sub_eq_add_neg]
    have hMp_H : ∀ u ∈ H, (symplecticPow α.M p).mulVec u ∈ H := by
      intro u ⟨x, hx⟩
      rw [← hx, hlist_eq x]
      have : (symplecticPow α.M p).mulVec (∑ i ∈ basisList x, basisVec i) =
          ∑ i ∈ basisList x, (symplecticPow α.M p).mulVec (basisVec i) := by
        induction basisList x using Finset.induction_on with
        | empty => simp
        | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Matrix.mulVec_add, ih]
      rw [this]
      refine H.sum_mem fun ⟨k, a⟩ _ => ?_
      fin_cases k
      · change (symplecticPow α.M p).mulVec (e0 a) ∈ H
        rw [hMp_e0 a]; exact ⟨(0, AddMonoidAlgebra.single a 1), rfl⟩
      · change (symplecticPow α.M p).mulVec (e1 a) ∈ H
        rw [hMp_e1 a]
        exact H.add_mem (H.add_mem (H.add_mem
          ⟨(0, AddMonoidAlgebra.single (a - 1) 1), rfl⟩
          ⟨(0, AddMonoidAlgebra.single a 1), rfl⟩)
          ⟨(0, AddMonoidAlgebra.single (a + 1) 1), rfl⟩)
          ⟨(AddMonoidAlgebra.single a 1, 0), rfl⟩
    have hχ_Mp_gen : ∀ i : Fin 2 × ℤ,
        kiPhasePow α (Int.ofNat P) (basisVec i) * χ ((symplecticPow α.M p).mulVec (basisVec i)) =
        χ (basisVec i) := by
      intro ⟨k, a⟩
      fin_cases k
      · change kiPhasePow α (Int.ofNat P) (e0 a) * χ ((symplecticPow α.M p).mulVec (e0 a)) = χ (e0 a)
        rw [hMp_e0 a]
        change kiPhasePow α (Int.ofNat P) (e0 a) * χ (basisVec (1, a)) = χ (basisVec (0, a))
        rw [hχ_gen (1, a), hχ_gen (0, a)]
        dsimp only [genSign]; rw [ite_eq_right (by decide), ite_eq_left rfl]
        rcases kiPhasePow_pm_one α (Int.ofNat P) (e0 a) with h | h <;> rw [h] <;> ring
      · change kiPhasePow α (Int.ofNat P) (e1 a) * χ ((symplecticPow α.M p).mulVec (e1 a)) = χ (e1 a)
        have hsh_gen : e1 a = shiftVec (fun _ => p * a) (e1 0) := by
          rw [he1_eq a, he1_eq 0, shiftVec_add]; congr 1; funext _; dsimp only [Pi.add_apply]; ring
        have hsh_Mp : (symplecticPow α.M p).mulVec (e1 a) =
            shiftVec (fun _ => p * a) ((symplecticPow α.M p).mulVec (e1 0)) := by
          rw [hsh_gen]; funext i; simp only [Matrix.mulVec, dotProduct, shiftVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        have hmem5 : (symplecticPow α.M p).mulVec (e1 0) ∈ H := by
          rw [he_5term]
          exact H.add_mem (H.add_mem (H.add_mem
            ⟨(0, AddMonoidAlgebra.single (-1) 1), rfl⟩
            ⟨(0, AddMonoidAlgebra.single 0 1), rfl⟩)
            ⟨(0, AddMonoidAlgebra.single 1 1), rfl⟩)
            ⟨(AddMonoidAlgebra.single 0 1, 0), rfl⟩
        rw [hsh_Mp, hχ_shift_mul a _ hmem5, hsh_gen, kiPhasePow_shift,
            hχ_shift_mul a _ ⟨(0, AddMonoidAlgebra.single 0 1), rfl⟩]
        have hcard4 : (if h : ∃ z, φ z = (symplecticPow α.M p).mulVec (e1 0)
            then (basisList h.choose).card else 0) = 4 := by
          have hex : ∃ z, φ z = (symplecticPow α.M p).mulVec (e1 0) :=
            ⟨(AddMonoidAlgebra.single 0 1,
              AddMonoidAlgebra.single (-1) 1 + AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1), by
              rw [he_5term]
              simp only [e1, e0, ← map_add, Prod.mk_add_mk, add_zero, zero_add]⟩
          have hch_eq : hex.choose = (AddMonoidAlgebra.single 0 1,
              AddMonoidAlgebra.single (-1) 1 + AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1) :=
            hφ_inj (by
              rw [hex.choose_spec, he_5term]
              simp only [e1, e0, ← map_add, Prod.mk_add_mk, add_zero, zero_add])
          simp only [hex, ↓reduceDIte, hch_eq, basisList]
          have h0s : (AddMonoidAlgebra.single (0 : ℤ) (1 : ZMod 2)).coeff.support = {0} := by
            ext n; simp
          have h1s : (AddMonoidAlgebra.single (-1 : ℤ) (1 : ZMod 2) +
              AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1).coeff.support = {-1, 0, 1} := by
            ext n
            simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              laurent1_single_coeff, Finset.mem_insert, Finset.mem_singleton]
            by_cases h1 : n = -1
            · subst h1; simp
            · by_cases h2 : n = 0
              · subst h2; simp
              · by_cases h3 : n = 1
                · subst h3; simp
                · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
          rw [h0s, h1s]
          have hd : Disjoint (Finset.image (fun a => ((0 : Fin 2), a)) ({0} : Finset ℤ))
              (Finset.image (fun a => ((1 : Fin 2), a)) ({-1, 0, 1} : Finset ℤ)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; cases h
          rw [Finset.card_union_of_disjoint hd,
              Finset.card_image_of_injective _ (fun _ _ h => by injection h),
              Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
          norm_num
        rw [hχ_on_H _ hmem5, hcard4]
        change kiPhasePow α (Int.ofNat P) (e1 0) * (s ^ 4 * χ1 ((symplecticPow α.M p).mulVec (e1 0))) =
          χ (basisVec (1, 0))
        rw [hχ_gen (1, 0)]
        have hs4 : s ^ 4 = 1 := by rcases hs_pm with hs | hs <;> rw [hs] <;> norm_num
        rw [hs4, one_mul]
        simp only [genSign, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte]
        dsimp only [s]
        rcases kiPhasePow_pm_one α (Int.ofNat P) (e0 0) with h0 | h0 <;> rw [h0] <;> ring
    have hχ_Mp : ∀ u ∈ H, kiPhasePow α (Int.ofNat P) u * χ ((symplecticPow α.M p).mulVec u) = χ u := by
      intro u ⟨x, hx⟩
      rw [← hx, hlist_eq x]
      induction basisList x using Finset.induction_on with
      | empty =>
        have hph0 : ∀ n : ℕ, kiPhasePowNat α n 0 = 1 := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            change α.phase 0 * kiPhasePowNat α n (α.M.mulVec 0) = 1
            rw [α.phase_zero, Matrix.mulVec_zero, ih, one_mul]
        rw [Finset.sum_empty, Matrix.mulVec_zero]
        change kiPhasePowNat α P 0 * χ 0 = χ 0
        rw [hph0 P, one_mul]
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Matrix.mulVec_add]
        have hiH : basisVec i ∈ H := hbasis_mem i
        have hS : ∑ l ∈ S, basisVec l ∈ H := H.sum_mem fun l _ => hbasis_mem l
        have hhom := kiPhasePow_nat_hom α P (basisVec i) (∑ l ∈ S, basisVec l)
        rw [hp_eq] at hhom
        have hmul1 := hχ.2.1 _ hiH _ hS
        have hmul2 := hχ.2.1 _ (hMp_H _ hiH) _ (hMp_H _ hS)
        have hcz : weylCocycle (basisVec i) (∑ l ∈ S, basisVec l) ≠ 0 := by
          rcases weylCocycle2_pm_one_of_comm _ _ (hH_iso _ hiH _ hS) with h | h <;> simp [h]
        apply mul_left_cancel₀ hcz
        calc weylCocycle (basisVec i) (∑ l ∈ S, basisVec l) *
              (kiPhasePow α (Int.ofNat P) (basisVec i + ∑ l ∈ S, basisVec l) *
                χ ((symplecticPow α.M p).mulVec (basisVec i) + (symplecticPow α.M p).mulVec (∑ l ∈ S, basisVec l)))
            = (weylCocycle (basisVec i) (∑ l ∈ S, basisVec l) *
                kiPhasePow α (Int.ofNat P) (basisVec i + ∑ l ∈ S, basisVec l)) *
                χ ((symplecticPow α.M p).mulVec (basisVec i) + (symplecticPow α.M p).mulVec (∑ l ∈ S, basisVec l)) := by ring
          _ = (kiPhasePow α (Int.ofNat P) (basisVec i) * kiPhasePow α (Int.ofNat P) (∑ l ∈ S, basisVec l)) *
                (weylCocycle ((symplecticPow α.M p).mulVec (basisVec i)) ((symplecticPow α.M p).mulVec (∑ l ∈ S, basisVec l)) *
                  χ ((symplecticPow α.M p).mulVec (basisVec i) + (symplecticPow α.M p).mulVec (∑ l ∈ S, basisVec l))) := by
                rw [← hhom]; ring
          _ = (kiPhasePow α (Int.ofNat P) (basisVec i) * χ ((symplecticPow α.M p).mulVec (basisVec i))) *
                (kiPhasePow α (Int.ofNat P) (∑ l ∈ S, basisVec l) *
                  χ ((symplecticPow α.M p).mulVec (∑ l ∈ S, basisVec l))) := by rw [← hmul2]; ring
          _ = χ (basisVec i) * χ (∑ l ∈ S, basisVec l) := by rw [hχ_Mp_gen i, ih]
          _ = weylCocycle (basisVec i) (∑ l ∈ S, basisVec l) * χ (basisVec i + ∑ l ∈ S, basisVec l) := hmul1
    have hχ_v : χ (vec1ToPauli v) = 1 ∨ χ (vec1ToPauli v) = -1 := by
      have hv_eq : vec1ToPauli v = basisVec (0, 0) := by
        change vec1ToPauli v = e0 0; rw [he0_eq 0, mul_zero]
        funext i; dsimp only [shiftVec, shiftMonomial]
        rw [show (fun _ : Fin 1 => (0 : ℤ)) = 0 from rfl, ← AddMonoidAlgebra.one_def, one_mul]
      rw [hv_eq, hχ_gen (0, 0)]; simp [genSign, hs_pm]
    exact ⟨χ, hχ.1, hχ.2.1, hχ.2.2, hχ_Mp, hχ_shift, hχ_v, hMp_H, hshift_mul_H⟩
  rcases hχ_exists with ⟨χ, hχ0, hχmul, hχstar, hχ_Mp, hχ_shift, hχ_v, hMp_H, hshift_mul_H⟩
  let ω₀ : WeylState 2 1 1 := weylStateOfIsotropic H χ hχ0 hχmul hχstar hH_iso
  -- H is invariant under M^{-p} via the charpoly M^p + (T^p + 1 + T^{-p}) + M^{-p} = 0
  have hMp_inv_H : ∀ w ∈ H, (symplecticPow α.M (-p)).mulVec w ∈ H := by
    intro w ⟨⟨f, g⟩, hw⟩
    let z : Fin 2 → Laurent1 := frob2^[j] f • v + frob2^[j] g • (kiMatrixPow p).mulVec v
    have hw_eq : w = vec1ToPauli z := hw.symm
    have hcp := kiMatrixPow_two_pow_charpoly j
    have hmul_inv : kiMatrixPow (-p) * kiMatrixPow p = 1 := by
      rw [← kiMatrixPow_add, neg_add_cancel]; simp [kiMatrixPow]
    have hinv_eq : kiMatrixPow (-p) = kiMatrixPow p + frob2^[j] kiTrace • (1 : Matrix (Fin 2) (Fin 2) Laurent1) := by
      have h2eq : ∀ X : Matrix (Fin 2) (Fin 2) Laurent1, X + X = 0 := by
        intro X; ext i l n; simp [CharTwo.add_self_eq_zero]
      have hmul_cp := congr_arg (kiMatrixPow (-p) * ·) hcp
      rw [mul_zero, mul_add, mul_add, ← mul_assoc, hmul_inv, one_mul,
          Matrix.mul_smul, hmul_inv, mul_one] at hmul_cp
      calc kiMatrixPow (-p)
          = (kiMatrixPow (-p) + (kiMatrixPow p + frob2^[j] kiTrace • 1)) +
            (kiMatrixPow p + frob2^[j] kiTrace • 1) := by
              rw [add_assoc, h2eq, add_zero]
        _ = kiMatrixPow p + frob2^[j] kiTrace • 1 := by
              rw [show kiMatrixPow (-p) + (kiMatrixPow p + frob2^[j] kiTrace • 1) =
                    kiMatrixPow p + frob2^[j] kiTrace • 1 + kiMatrixPow (-p) by abel,
                  hmul_cp, zero_add]
    have hvec_eq : (symplecticPow α.M (-p)).mulVec w =
        (symplecticPow α.M p).mulVec w +
        shiftVec (fun _ => p * (-1)) w + w + shiftVec (fun _ => p * 1) w := by
      rw [hw_eq, ki_symplecticPow_vec1ToPauli α hα (-p) z,
          ki_symplecticPow_vec1ToPauli α hα p z, hinv_eq,
          Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hfrob_tr]
      funext i; cases i with
      | inl q =>
        fin_cases q
        simp only [vec1ToPauli, shiftVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_smul, one_smul, mul_neg, mul_one]
        let hom : Laurent1 →+* LaurentPoly 2 1 :=
          AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
        have hsm_neg : shiftMonomial (fun _ : Fin 1 => -p) = hom (AddMonoidAlgebra.single (-p) 1) := by
          unfold shiftMonomial; rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
        have hsm_pos : shiftMonomial (fun _ : Fin 1 => p) = hom (AddMonoidAlgebra.single p 1) := by
          unfold shiftMonomial; rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
        rw [hsm_neg, hsm_pos]
        change hom _ = hom _ + hom _ * hom _ + hom _ + hom _ * hom _
        simp only [map_add, map_mul]; ring
      | inr q =>
        fin_cases q
        simp only [vec1ToPauli, shiftVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_smul, one_smul, mul_neg, mul_one]
        let hom : Laurent1 →+* LaurentPoly 2 1 :=
          AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun n (_ : Fin 1) => n) (fun _ _ => rfl))
        have hsm_neg : shiftMonomial (fun _ : Fin 1 => -p) = hom (AddMonoidAlgebra.single (-p) 1) := by
          unfold shiftMonomial; rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
        have hsm_pos : shiftMonomial (fun _ : Fin 1 => p) = hom (AddMonoidAlgebra.single p 1) := by
          unfold shiftMonomial; rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
        rw [hsm_neg, hsm_pos]
        change hom _ = hom _ + hom _ * hom _ + hom _ + hom _ * hom _
        simp only [map_add, map_mul]; ring
    rw [hvec_eq]
    exact H.add_mem (H.add_mem (H.add_mem (hMp_H w ⟨⟨f, g⟩, hw⟩)
      (hshift_mul_H (-1) w ⟨⟨f, g⟩, hw⟩)) ⟨⟨f, g⟩, hw⟩)
      (hshift_mul_H 1 w ⟨⟨f, g⟩, hw⟩)
  -- ω₀ is α^p-invariant and T^p-invariant
  have hω₀_Mp : ∀ u : PauliVec 2 1 1,
      kiPhasePow α (Int.ofNat P) u * ω₀.val ((symplecticPow α.M p).mulVec u) = ω₀.val u := by
    intro u
    by_cases hu : u ∈ H
    · have hmu : (symplecticPow α.M p).mulVec u ∈ H := hMp_H u hu
      simp only [ω₀, weylStateOfIsotropic, hu, hmu, ↓reduceIte]
      exact hχ_Mp u hu
    · have hmu : (symplecticPow α.M p).mulVec u ∉ H := by
        intro hmem
        apply hu
        have hinv := hMp_inv_H _ hmem
        rw [Matrix.mulVec_mulVec, ← symplecticPow_add α.symplectic (-p) p,
            neg_add_cancel, symplecticPow_zero, Matrix.one_mulVec] at hinv
        exact hinv
      simp [ω₀, weylStateOfIsotropic, hu, hmu]
  have hω₀_Tp : ∀ u : PauliVec 2 1 1, ω₀.val (shiftVec (fun _ => p) u) = ω₀.val u := by
    intro u
    by_cases hu : u ∈ H
    · have hsu : shiftVec (fun _ => p) u ∈ H := by
        simpa [mul_one] using hshift_mul_H 1 u hu
      simp [ω₀, weylStateOfIsotropic, hu, hsu, hχ_shift u hu]
    · have hsu : shiftVec (fun _ => p) u ∉ H := by
        intro hmem
        apply hu
        have hinv := hshift_mul_H (-1) _ hmem
        rw [shiftVec_add, show (fun _ : Fin 1 => p * (-1)) + (fun _ => p) = 0 by funext _; simp,
            show shiftVec 0 u = u by funext i; simp [shiftVec]] at hinv
        exact hinv
      simp [ω₀, weylStateOfIsotropic, hu, hsu]
  -- Average over (r, s) ∈ Fin P × Fin P
  let idx := Fin (P * P)
  have hP2_pos : 1 ≤ P * P := by nlinarith
  let eIdx : idx ≃ Fin P × Fin P := finProdFinEquiv.symm
  let ω : WeylState 2 1 1 := avgWeylStates hP2_pos (fun t =>
    let (r, s) := eIdx t
    ki_pullbackState α r.val s.val ω₀)
  refine ⟨ω, ?_, ?_, ?_⟩
  · -- IsCircuitInvariant α ω
    intro u
    simp only [ω, avgWeylStates, ki_pullbackState]
    rw [show (↑(P * P) : ℂ)⁻¹ * ∑ t : idx, _ =
        (↑(P * P) : ℂ)⁻¹ * ∑ rs : Fin P × Fin P,
          kiPhasePow α (Int.ofNat rs.1.val) (α.M.mulVec u) *
            ω₀.val (shiftVec (fun _ => (rs.2.val : ℤ))
              ((symplecticPow α.M (rs.1.val : ℤ)).mulVec (α.M.mulVec u))) from by
      congr 1; exact Fintype.sum_equiv eIdx _ _ (fun _ => rfl)]
    rw [show (↑(P * P) : ℂ)⁻¹ * ∑ t : idx, _ =
        (↑(P * P) : ℂ)⁻¹ * ∑ rs : Fin P × Fin P,
          kiPhasePow α (Int.ofNat rs.1.val) u *
            ω₀.val (shiftVec (fun _ => (rs.2.val : ℤ))
              ((symplecticPow α.M (rs.1.val : ℤ)).mulVec u)) from by
      congr 1; exact Fintype.sum_equiv eIdx _ _ (fun _ => rfl)]
    rw [← mul_assoc, mul_comm (α.phase u), mul_assoc, Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hshift : ∀ r : ℕ,
        α.phase u * kiPhasePow α (Int.ofNat r) (α.M.mulVec u) =
        kiPhasePow α (Int.ofNat (r + 1)) u := fun r => rfl
    have hpow : ∀ r : ℕ,
        (symplecticPow α.M (r : ℤ)).mulVec (α.M.mulVec u) =
        (symplecticPow α.M ((r + 1 : ℕ) : ℤ)).mulVec u := fun r => by
      rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by omega,
          symplecticPow_add α.symplectic (r : ℤ) 1, Matrix.mulVec_mulVec]
      congr 1; simp [symplecticPow]
    have htel : ∑ r : Fin P,
        α.phase u * (kiPhasePow α (Int.ofNat r.val) (α.M.mulVec u) *
          ω₀.val (shiftVec (fun _ => (s.val : ℤ)) ((symplecticPow α.M (r.val : ℤ)).mulVec (α.M.mulVec u)))) =
        ∑ r : Fin P,
          kiPhasePow α (Int.ofNat (r.val + 1)) u *
          ω₀.val (shiftVec (fun _ => (s.val : ℤ)) ((symplecticPow α.M ((r.val + 1 : ℕ) : ℤ)).mulVec u)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, hshift, hpow]
    rw [htel]
    have hwrap :
        kiPhasePow α (Int.ofNat P) u *
          ω₀.val (shiftVec (fun _ => (s.val : ℤ)) ((symplecticPow α.M (P : ℤ)).mulVec u)) =
        ω₀.val (shiftVec (fun _ => (s.val : ℤ)) u) := by
      have hsh_comm : shiftVec (fun _ => (s.val : ℤ)) ((symplecticPow α.M (P : ℤ)).mulVec u) =
          (symplecticPow α.M p).mulVec (shiftVec (fun _ => (s.val : ℤ)) u) := by
        rw [hp_eq]; funext i; simp only [Matrix.mulVec, dotProduct, shiftVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsh_comm, ← kiPhasePow_shift α (Int.ofNat P) (fun _ => (s.val : ℤ)) u]
      exact hω₀_Mp _
    have hfin_shift : ∀ f : ℕ → ℂ, f P = f 0 → ∑ r : Fin P, f (r.val + 1) = ∑ r : Fin P, f r.val := by
      intro f hf
      rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1)), Fin.sum_univ_eq_sum_range f]
      have h1 := Finset.sum_range_succ' f P
      have h2 := Finset.sum_range_succ f P
      rw [hf] at h2
      linear_combination h2 - h1
    exact hfin_shift (fun k => kiPhasePow α (Int.ofNat k) u *
      ω₀.val (shiftVec (fun _ => (s.val : ℤ)) ((symplecticPow α.M (k : ℤ)).mulVec u)))
      (by simpa [kiPhasePow, kiPhasePowNat, symplecticPow] using hwrap)
  · -- IsSublatticeTransInvariant 1 ω
    have hsh0_all : ∀ w : PauliVec 2 1 1, shiftVec 0 w = w := fun w => by
      funext i; simp [shiftVec, shiftMonomial, ← AddMonoidAlgebra.one_def]
    have hstep1 : ∀ u : PauliVec 2 1 1, ω.val (shiftVec (fun _ => 1) u) = ω.val u := by
      intro u
      simp only [ω, avgWeylStates, ki_pullbackState]
      rw [show (↑(P * P) : ℂ)⁻¹ * ∑ t : idx, _ =
          (↑(P * P) : ℂ)⁻¹ * ∑ rs : Fin P × Fin P,
            kiPhasePow α (Int.ofNat rs.1.val) (shiftVec (fun _ => 1) u) *
              ω₀.val (shiftVec (fun _ => (rs.2.val : ℤ))
                ((symplecticPow α.M (rs.1.val : ℤ)).mulVec (shiftVec (fun _ => 1) u))) from by
        congr 1; exact Fintype.sum_equiv eIdx _ _ (fun _ => rfl)]
      rw [show (↑(P * P) : ℂ)⁻¹ * ∑ t : idx, _ =
          (↑(P * P) : ℂ)⁻¹ * ∑ rs : Fin P × Fin P,
            kiPhasePow α (Int.ofNat rs.1.val) u *
              ω₀.val (shiftVec (fun _ => (rs.2.val : ℤ))
                ((symplecticPow α.M (rs.1.val : ℤ)).mulVec u)) from by
        congr 1; exact Fintype.sum_equiv eIdx _ _ (fun _ => rfl)]
      congr 1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hfin_shift : ∀ f : ℕ → ℂ, f P = f 0 → ∑ s : Fin P, f (s.val + 1) = ∑ s : Fin P, f s.val := by
        intro f hf
        rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1)), Fin.sum_univ_eq_sum_range f]
        have h1 := Finset.sum_range_succ' f P
        have h2 := Finset.sum_range_succ f P
        rw [hf] at h2
        linear_combination h2 - h1
      have hrew : ∀ s : Fin P,
          kiPhasePow α (Int.ofNat r.val) (shiftVec (fun _ => 1) u) *
            ω₀.val (shiftVec (fun _ => (s.val : ℤ)) ((symplecticPow α.M (r.val : ℤ)).mulVec (shiftVec (fun _ => 1) u))) =
          kiPhasePow α (Int.ofNat r.val) u *
            ω₀.val (shiftVec (fun _ => ((s.val + 1 : ℕ) : ℤ)) ((symplecticPow α.M (r.val : ℤ)).mulVec u)) := by
        intro s
        rw [kiPhasePow_shift]
        congr 2
        have hm : (symplecticPow α.M (r.val : ℤ)).mulVec (shiftVec (fun _ => 1) u) =
            shiftVec (fun _ => 1) ((symplecticPow α.M (r.val : ℤ)).mulVec u) := by
          funext i; simp only [Matrix.mulVec, dotProduct, shiftVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hm, shiftVec_add]
        congr 1
      simp_rw [hrew]
      have hwrap_s :
          kiPhasePow α (Int.ofNat r.val) u *
            ω₀.val (shiftVec (fun _ => (P : ℤ)) ((symplecticPow α.M (r.val : ℤ)).mulVec u)) =
          kiPhasePow α (Int.ofNat r.val) u *
            ω₀.val (shiftVec (fun _ => ((0 : ℕ) : ℤ)) ((symplecticPow α.M (r.val : ℤ)).mulVec u)) := by
        congr 1
        have hsh0 : shiftVec (fun _ : Fin 1 => ((0 : ℕ) : ℤ))
            ((symplecticPow α.M (r.val : ℤ)).mulVec u) =
            (symplecticPow α.M (r.val : ℤ)).mulVec u := by
          exact hsh0_all _
        rw [hp_eq, hsh0]
        exact hω₀_Tp _
      exact hfin_shift (fun k => kiPhasePow α (Int.ofNat r.val) u *
        ω₀.val (shiftVec (fun _ => (k : ℤ)) ((symplecticPow α.M (r.val : ℤ)).mulVec u))) hwrap_s
    intro a u
    have ha_eq : (fun i : Fin 1 => ((1 : ℕ) : ℤ) * a i) = fun _ => a 0 := by
      funext i; fin_cases i; simp
    rw [ha_eq]
    have hfwd : ∀ n : ℕ, ∀ w, ω.val (shiftVec (fun _ => (n : ℤ)) w) = ω.val w := by
      intro n; induction n with
      | zero => intro w; exact congrArg ω.val (hsh0_all w)
      | succ n ih =>
        intro w
        have hadd : (fun _ : Fin 1 => ((n + 1 : ℕ) : ℤ)) = (fun _ => 1) + (fun _ => (n : ℤ)) := by
          funext _; dsimp only [Pi.add_apply]; push_cast; ring
        rw [hadd, ← shiftVec_add, hstep1, ih]
    generalize a 0 = m
    by_cases hm : 0 ≤ m
    · lift m to ℕ using hm
      exact hfwd m u
    · have hpos : 0 ≤ -m := by omega
      lift -m to ℕ using hpos with k hk
      have hcancel := hfwd k (shiftVec (fun _ => m) u)
      have hz : (fun _ : Fin 1 => (k : ℤ)) + (fun _ => m) = 0 := by
        funext _; change (k : ℤ) + m = 0; linarith
      rw [shiftVec_add, hz, hsh0_all] at hcancel
      exact hcancel.symm
  · -- ‖ω.val (vec1ToPauli v)‖ = (4 : ℝ) ^ (-(j : ℤ))
    have honly0 : ∀ (r s : Fin P),
        shiftVec (fun _ => (s.val : ℤ)) ((symplecticPow α.M (r.val : ℤ)).mulVec (vec1ToPauli v)) ∈ H →
        r.val = 0 ∧ s.val = 0 := by
      intro r s hmem
      obtain ⟨⟨f, g⟩, hmem⟩ := hmem
      -- Map the equality into KiField via `lem_field`!
      have hv_eq : shiftVec (fun _ => (s.val : ℤ)) (vec1ToPauli ((kiMatrixPow (r.val : ℤ)).mulVec v)) =
          vec1ToPauli ((frob2^[j] f) • v + (frob2^[j] g) • ((kiMatrixPow p).mulVec v)) := by
        rw [← ki_symplecticPow_vec1ToPauli α hα (r.val : ℤ) v]
        exact hmem.symm
      rw [← vec1ToPauli_kiShiftVec1] at hv_eq
      have hfin2 : kiShiftVec1 (s.val : ℤ) ((kiMatrixPow (r.val : ℤ)).mulVec v) =
          (frob2^[j] f) • v + (frob2^[j] g) • ((kiMatrixPow p).mulVec v) := by
        funext idx; fin_cases idx
        · have h0 := congr_fun hv_eq (Sum.inl 0)
          ext n
          let emb : ℤ ↪ (Fin 1 → ℤ) := ⟨fun k _ => k, fun a b h => congr_fun h 0⟩
          have := congr_arg (fun q : LaurentPoly 2 1 => q.coeff (fun _ => n)) h0
          change (Finsupp.mapDomain (⇑emb) _) (emb n) =
            (Finsupp.mapDomain (⇑emb) _) (emb n) at this
          simpa [Finsupp.mapDomain_apply_of_injective emb.injective] using this
        · have h1 := congr_fun hv_eq (Sum.inr 0)
          ext n
          let emb : ℤ ↪ (Fin 1 → ℤ) := ⟨fun k _ => k, fun a b h => congr_fun h 0⟩
          have := congr_arg (fun q : LaurentPoly 2 1 => q.coeff (fun _ => n)) h1
          change (Finsupp.mapDomain (⇑emb) _) (emb n) =
            (Finsupp.mapDomain (⇑emb) _) (emb n) at this
          simpa [Finsupp.mapDomain_apply_of_injective emb.injective] using this
      -- Express both sides as linear combinations of `v` and `kiMatrix.mulVec v`
      have hlin : (AddMonoidAlgebra.single (s.val : ℤ) 1 * kiCheb ((r.val : ℤ) - 1) +
            frob2^[j] f + frob2^[j] g * kiCheb (p - 1)) • v +
          (AddMonoidAlgebra.single (s.val : ℤ) 1 * kiCheb (r.val : ℤ) +
            frob2^[j] g * kiCheb p) • kiMatrix.mulVec v = 0 := by
        rw [kiMatrixPow_eq_cheb, kiMatrixPow_eq_cheb] at hfin2
        funext idx
        have hi := congr_fun hfin2 idx
        simp only [kiShiftVec1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        have h2 : (2 : Laurent1) = 0 := by ext n; simp [CharTwo.two_eq_zero]
        linear_combination hi + (frob2^[j] f * v idx +
          frob2^[j] g * (kiCheb p * (kiMatrix.mulVec v) idx + kiCheb (p - 1) * v idx)) * h2
      have ⟨hc0, hc1⟩ := kiMatrix_lin_indep hv hlin
      -- In `KiField`, `laurent1ToKi (kiCheb m) * lamK + laurent1ToKi (kiCheb (m - 1)) = lamK ^ m`!
      have h2K : (2 : KiField) = 0 := by
        have := (AdjoinRoot.of kiMinPoly).map_add (1 : F2Y) 1
        rw [CharTwo.add_self_eq_zero, map_zero, map_one, one_add_one_eq_two] at this
        exact this.symm
      have htrK : laurent1ToKi kiTrace = AdjoinRoot.of kiMinPoly tF := by
        simp only [laurent1ToKi, RingHom.comp_apply, laurent1ToF2Y_kiTrace]
      have hcheb_lamK : ∀ m : ℤ,
          laurent1ToKi (kiCheb m) * lamK + laurent1ToKi (kiCheb (m - 1)) = lamK ^ m := by
        intro m
        have hlam_sq : lamK ^ 2 = AdjoinRoot.of kiMinPoly tF * lamK + 1 := by
          have hrt : Polynomial.eval₂ (AdjoinRoot.of kiMinPoly) lamK kiMinPoly = 0 :=
            AdjoinRoot.eval₂_root kiMinPoly
          change Polynomial.eval₂ (AdjoinRoot.of kiMinPoly) lamK
            (Polynomial.X ^ 2 + Polynomial.C tF * Polynomial.X + 1) = 0 at hrt
          simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
            Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at hrt
          linear_combination hrt - (AdjoinRoot.of kiMinPoly tF * lamK + 1) * h2K
        have hnat : ∀ n : ℕ,
            laurent1ToKi (kiCheb (n : ℤ)) * lamK + laurent1ToKi (kiCheb ((n : ℤ) - 1)) = lamK ^ n := by
          intro n
          induction n with
          | zero => simp [kiCheb_zero]
          | succ n ih =>
            rw [pow_succ', ← ih]
            have hrec := kiCheb_rec ((n : ℤ) - 1)
            rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) - 1 + 2 by omega,
                show (n : ℤ) - 1 + 2 - 1 = (n : ℤ) by omega, hrec,
                show (n : ℤ) - 1 + 1 = (n : ℤ) by omega]
            simp only [map_add, map_mul, htrK]
            linear_combination -laurent1ToKi (kiCheb (n : ℤ)) * hlam_sq
        by_cases hm : 0 ≤ m
        · lift m to ℕ using hm; simpa using hnat m
        · have hpos : 0 ≤ -m := by omega
          lift -m to ℕ using hpos with n hn
          have hlam_inv : lamK⁻¹ = lamK + AdjoinRoot.of kiMinPoly tF := by
            have hne : lamK ≠ 0 := by
              intro hz
              rw [hz] at hlam_sq; norm_num at hlam_sq
            apply mul_left_cancel₀ hne
            rw [mul_inv_cancel₀ hne, mul_add, ← sq, hlam_sq]
            linear_combination -AdjoinRoot.of kiMinPoly tF * lamK * h2K
          rw [show m = -(n : ℤ) by omega, zpow_neg, zpow_natCast]
          have : lamK ^ n * (laurent1ToKi (kiCheb (-(n : ℤ))) * lamK +
              laurent1ToKi (kiCheb (-(n : ℤ) - 1))) = 1 := by
            rw [kiCheb_neg, show -(n : ℤ) - 1 = -((n : ℤ) + 1) by omega, kiCheb_neg]
            have hinv_c : ∀ k : ℕ, laurent1ToKi (kiCheb (k : ℤ)) * lamK +
                laurent1ToKi (kiCheb ((k : ℤ) + 1)) = lamK⁻¹ ^ k := by
              intro k
              induction k with
              | zero => simp [kiCheb_zero, kiCheb_one]
              | succ k ih =>
                rw [pow_succ', ← ih]
                have hrec := kiCheb_rec (k : ℤ)
                rw [show ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 by omega, hrec,
                    show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
                simp only [map_add, map_mul, htrK]
                rw [hlam_inv]
                have hne : lamK ≠ 0 := fun hz => by rw [hz] at hlam_sq; norm_num at hlam_sq
                have hcancel : (lamK + AdjoinRoot.of kiMinPoly tF) * lamK = 1 := by
                  rw [← hlam_inv]; exact inv_mul_cancel₀ hne
                linear_combination -laurent1ToKi (kiCheb (k : ℤ)) * hcancel
            calc lamK ^ n * (laurent1ToKi (kiCheb (n : ℤ)) * lamK +
                  laurent1ToKi (kiCheb ((n : ℤ) + 1)))
                = lamK ^ n * lamK⁻¹ ^ n := by rw [hinv_c n]
              _ = (lamK * lamK⁻¹) ^ n := (mul_pow _ _ _).symm
              _ = 1 := by
                  have hne : lamK ≠ 0 := fun hz => by rw [hz] at hlam_sq; norm_num at hlam_sq
                  simp [mul_inv_cancel₀ hne]
          have hne : lamK ^ n ≠ 0 := pow_ne_zero n (fun hz => by rw [hz] at hlam_sq; norm_num at hlam_sq)
          exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using this)
      have hKi : yK ^ (s.val : ℤ) * lamK ^ (r.val : ℤ) =
          (laurent1ToKi f + laurent1ToKi g * lamK) ^ (2 ^ j) := by
        have h0K := congr_arg laurent1ToKi hc0
        have h1K := congr_arg laurent1ToKi hc1
        simp only [map_add, map_mul, map_zero, map_one, laurent1ToKi_single] at h0K h1K
        have hfK : laurent1ToKi (frob2^[j] f) = (laurent1ToKi f) ^ (2 ^ j) := by
          rw [frob2_iter_eq_pow, map_pow]
        have hgK : laurent1ToKi (frob2^[j] g) = (laurent1ToKi g) ^ (2 ^ j) := by
          rw [frob2_iter_eq_pow, map_pow]
        have hpow2_add : ∀ (n : ℕ) (a b : KiField), (a + b) ^ (2 ^ n) = a ^ (2 ^ n) + b ^ (2 ^ n) := by
          intro n a b; induction n with
          | zero => simp
          | succ n ih =>
            rw [show 2 ^ (n + 1) = 2 ^ n * 2 by ring, pow_mul, ih, sq, pow_mul, pow_mul, sq, sq]
            linear_combination a ^ (2 ^ n) * b ^ (2 ^ n) * h2K
        have hadd_pow : (laurent1ToKi f + laurent1ToKi g * lamK) ^ (2 ^ j) =
            (laurent1ToKi f) ^ (2 ^ j) + (laurent1ToKi g) ^ (2 ^ j) * lamK ^ (2 ^ j) := by
          rw [hpow2_add, mul_pow]
        rw [hadd_pow, ← hfK, ← hgK, ← hcheb_lamK (r.val : ℤ)]
        have hcheb_p : laurent1ToKi (kiCheb p) * lamK + laurent1ToKi (kiCheb (p - 1)) = lamK ^ (2 ^ j) := by
          have := hcheb_lamK p
          rw [show p = ((2 ^ j : ℕ) : ℤ) by simp [p], zpow_natCast] at this
          simpa [p] using this
        rw [← hcheb_p]
        linear_combination h1K * lamK + h0K -
          (laurent1ToKi (frob2^[j] f) + laurent1ToKi (frob2^[j] g) * laurent1ToKi (kiCheb (p - 1)) +
            laurent1ToKi (frob2^[j] g) * laurent1ToKi (kiCheb p) * lamK) * h2K
      have ⟨hdvd_s, hdvd_r⟩ := lem_field (s.val : ℤ) (r.val : ℤ) j (laurent1ToKi f + laurent1ToKi g * lamK) hKi
      have hr0 : r.val = 0 := by
        have hlt : r.val < P := r.isLt
        rcases hdvd_r with ⟨k, hk⟩
        have hk0 : k = 0 := by
          have : (r.val : ℤ) < (2 ^ j : ℤ) := by exact_mod_cast hlt
          have hpos : (0 : ℤ) ≤ (r.val : ℤ) := by positivity
          have h2pos : (0 : ℤ) < (2 ^ j : ℤ) := by positivity
          nlinarith
        rw [hk0, mul_zero] at hk
        omega
      have hs0 : s.val = 0 := by
        have hlt : s.val < P := s.isLt
        rcases hdvd_s with ⟨k, hk⟩
        have hk0 : k = 0 := by
          have : (s.val : ℤ) < (2 ^ j : ℤ) := by exact_mod_cast hlt
          have hpos : (0 : ℤ) ≤ (s.val : ℤ) := by positivity
          have h2pos : (0 : ℤ) < (2 ^ j : ℤ) := by positivity
          nlinarith
        rw [hk0, mul_zero] at hk
        omega
      exact ⟨hr0, hs0⟩
    simp only [ω, avgWeylStates, ki_pullbackState]
    rw [show ∑ t : idx, _ =
        ∑ rs : Fin P × Fin P,
          kiPhasePow α (Int.ofNat rs.1.val) (vec1ToPauli v) *
            ω₀.val (shiftVec (fun _ => (rs.2.val : ℤ))
              ((symplecticPow α.M (rs.1.val : ℤ)).mulVec (vec1ToPauli v))) from
      Fintype.sum_equiv eIdx _ _ (fun _ => rfl)]
    rw [Finset.sum_eq_single (⟨0, hP_pos⟩, ⟨0, hP_pos⟩)]
    · have h0_val : ω₀.val (shiftVec (fun _ => (0 : ℤ)) ((symplecticPow α.M (0 : ℤ)).mulVec (vec1ToPauli v))) =
          χ (vec1ToPauli v) := by
        have hsh0v : shiftVec (fun _ : Fin 1 => (0 : ℤ)) (vec1ToPauli v) = vec1ToPauli v := by
          funext i
          simp only [shiftVec, shiftMonomial]
          rw [show (fun _ : Fin 1 => (0 : ℤ)) = 0 from rfl, ← AddMonoidAlgebra.one_def, one_mul]
        have hvH : vec1ToPauli v ∈ H := ⟨(1, 0), by
          simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          have h1 : frob2^[j] (1 : Laurent1) = 1 := by rw [frob2_iter_eq_pow]; simp
          have h0 : frob2^[j] (0 : Laurent1) = 0 := by
            rw [frob2_iter_eq_pow]; simp
          rw [h1, h0, one_smul, zero_smul, add_zero]⟩
        simp only [ω₀, weylStateOfIsotropic, symplecticPow, pow_zero,
          Matrix.one_mulVec, hsh0v]
        exact ite_eq_left hvH
      simp only [kiPhasePow, Nat.cast_zero, h0_val, norm_mul, norm_inv]
      have hχn : ‖χ (vec1ToPauli v)‖ = 1 := by rcases hχ_v with h | h <;> simp [h]
      rw [hχn, mul_one]
      have hph0n : ‖kiPhasePowNat α 0 (vec1ToPauli v)‖ = 1 := by simp [kiPhasePowNat]
      have hP2_eq : ‖((P * P : ℕ) : ℂ)‖ = (4 : ℝ) ^ j := by
        rw [show ((P * P : ℕ) : ℂ) = ((4 ^ j : ℕ) : ℂ) by
          push_cast [P]; rw [← mul_pow]; norm_num]
        simp
      rw [hP2_eq, hph0n, mul_one, zpow_neg, zpow_natCast]
    · intro ⟨r, s⟩ _ hne
      have hnot : shiftVec (fun _ => (s.val : ℤ)) ((symplecticPow α.M (r.val : ℤ)).mulVec (vec1ToPauli v)) ∉ H := by
        intro hmem
        have ⟨hr0, hs0⟩ := honly0 r s hmem
        apply hne
        exact Prod.ext (Fin.ext hr0) (Fin.ext hs0)
      simp [ω₀, weylStateOfIsotropic, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h

end Case1NonThermal


end CliffordETH
