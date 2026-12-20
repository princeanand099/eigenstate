import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import StrongETHCircuits.GapAndHolder.Part06

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
local instance : IsDomain (ZMod 2) := NoZeroDivisors.to_isDomain _
lemma pauliStringMul_shiftPauli_site (k : ℤ) (a : PauliStringInf) (j : ℤ) (c : Fin 4) :
    pauliStringMul (shiftPauli k a) (pauliSite (j + k) c) =
    ((pauliStringMul a (pauliSite j c)).1, shiftPauli k (pauliStringMul a (pauliSite j c)).2) := by
  have hmul_eq : localMul (Finsupp.single (shiftPauli k a) 1) (Finsupp.single (pauliSite (j + k) c) 1) =
      shiftOpInf k (localMul (Finsupp.single a 1) (Finsupp.single (pauliSite j c) 1)) := by
    rw [shiftOpInf_localMul, shiftOpInf_single, shiftOpInf_single, shiftPauli_pauliSite]
  rw [localMul_single, localMul_single, shiftOpInf_single] at hmul_eq
  simp only [one_mul] at hmul_eq
  set p1 := (pauliStringMul (shiftPauli k a) (pauliSite (j + k) c)).1
  set q1 := (pauliStringMul (shiftPauli k a) (pauliSite (j + k) c)).2
  set p2 := (pauliStringMul a (pauliSite j c)).1
  set q2 := (pauliStringMul a (pauliSite j c)).2
  have hp2_ne : p2 ≠ 0 := by
    have hnorm : ‖p2‖ = 1 := by
      change ‖∏ i ∈ a.support ∪ (pauliSite j c).support, pauliMulPhase (a i) ((pauliSite j c) i)‖ = 1
      rw [norm_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      generalize a i = x; generalize (pauliSite j c) i = y
      fin_cases x <;> fin_cases y <;> simp [pauliMulPhase]
    intro hz; rw [hz, norm_zero] at hnorm; norm_num at hnorm
  have hval := congrArg (fun A : LocalOpInf => A (shiftPauli k q2)) hmul_eq
  simp only [Finsupp.single_eq_same, Finsupp.single_apply] at hval
  by_cases hq : q1 = shiftPauli k q2
  · rw [ite_eq_left hq] at hval; exact Prod.ext hval hq
  · rw [ite_eq_right hq] at hval; exact absurd hval.symm hp2_ne

lemma shiftOpInf_conjDPauli (k : ℤ) (p : PauliStringInf) :
    shiftOpInf k (conjDPauli p) = conjDPauli (shiftPauli k p) := by
  have hsupp : (shiftPauli k p).support = p.support.image (· + k) := by
    ext j; simp only [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hj; exact ⟨j - k, by rwa [shiftPauli_apply] at hj, by ring⟩
    · rintro ⟨a, ha, rfl⟩; rwa [shiftPauli_apply, add_sub_cancel_right]
  have hbonds : (shiftPauli k p).support ∪ (shiftPauli k p).support.image (· - 1) =
      (p.support ∪ p.support.image (· - 1)).image (· + k) := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, hsupp]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, ⟨a, ha, rfl⟩, rfl⟩)
      · exact ⟨a, Or.inl ha, rfl⟩
      · exact ⟨a - 1, Or.inr ⟨a, ha, rfl⟩, by ring⟩
    · rintro ⟨a, ha | ⟨b, hb, rfl⟩, rfl⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨b + k, ⟨b, hb, rfl⟩, by ring⟩
  have hsort : ((shiftPauli k p).support ∪ (shiftPauli k p).support.image (· - 1)).sort (· ≤ ·) =
      ((p.support ∪ p.support.image (· - 1)).sort (· ≤ ·)).map (· + k) := by
    rw [hbonds]; exact sort_image_add_k _ _
  have hfold : ∀ (l : List ℤ) (ph : ℂ) (q : PauliStringInf),
      (l.map (· + k)).foldl
        (fun (acc : ℂ × PauliStringInf) j =>
          if isInPlane (shiftPauli k p j) != isInPlane (shiftPauli k p (j + 1)) then
            let (p1, q1) := pauliStringMul acc.2 (pauliSite j 3)
            let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
            (acc.1 * Complex.I * p1 * p2, q2)
          else acc)
        (ph, shiftPauli k q) =
      let res := l.foldl
        (fun (acc : ℂ × PauliStringInf) j =>
          if isInPlane (p j) != isInPlane (p (j + 1)) then
            let (p1, q1) := pauliStringMul acc.2 (pauliSite j 3)
            let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
            (acc.1 * Complex.I * p1 * p2, q2)
          else acc)
        (ph, q)
      (res.1, shiftPauli k res.2) := by
    intro l; induction l with
    | nil => intro ph q; rfl
    | cons j rest ih =>
      intro ph q
      simp only [List.map_cons, List.foldl_cons]
      have hcond1 : shiftPauli k p (j + k) = p j := by rw [shiftPauli_apply, add_sub_cancel_right]
      have hcond2 : shiftPauli k p (j + k + 1) = p (j + 1) := by
        rw [shiftPauli_apply, show j + k + 1 - k = j + 1 by ring]
      rw [hcond1, hcond2]
      split_ifs with h
      · rw [pauliStringMul_shiftPauli_site k q j 3,
            show j + k + 1 = (j + 1) + k by ring,
            pauliStringMul_shiftPauli_site k _ (j + 1) 3]
        exact ih _ _
      · exact ih _ _
  unfold conjDPauli
  dsimp only
  rw [hsort, hfold]
  dsimp only
  rw [shiftOpInf_single]

/-- `tauUhInf h` commutes with `shiftOpInf k` for all `k : ℤ`. -/
lemma tauUhInf_shiftOpInf (h : ℝ) (k : ℤ) (A : LocalOpInf) :
    tauUhInf h (shiftOpInf k A) = shiftOpInf k (tauUhInf h A) := by
  have h0 : shiftPauli k 0 = 0 := by ext i; simp [shiftPauli_apply]
  have hneg : ∀ X : LocalOpInf, shiftOpInf k (-X) = -shiftOpInf k X := fun X => by
    rw [show -X = (-1 : ℂ) • X by simp, shiftOpInf_smul]; simp
  have hF : ∀ j a, shiftOpInf k (conjFhSite h j a) = conjFhSite h (j + k) a := by
    intro j a
    fin_cases a <;>
      simp [conjFhSite, shiftOpInf_single, shiftPauli_pauliSite,
            shiftOpInf_add, hneg, h0]
  have hK : ∀ j a, shiftOpInf k (conjKbSite (Real.pi / 4) j a) =
      conjKbSite (Real.pi / 4) (j + k) a := by
    intro j a
    fin_cases a <;>
      simp [conjKbSite_pi_4, shiftOpInf_single, shiftPauli_pauliSite, hneg, h0]
  unfold tauUhInf
  simp only [heisenbergUbhInf_eq_comp]
  rw [← shiftOpInf_applyLinInf k _ _ (shiftOpInf_applySiteChannel k _ hK),
      ← shiftOpInf_applyLinInf k _ _ (shiftOpInf_conjDPauli k),
      ← shiftOpInf_applyLinInf k _ _ (shiftOpInf_applySiteChannel k _ hF)]

/-- Global `X`-conjugation automorphism `α_X = ∏_j X_j`: fixes `X`, negates `Y` and `Z`. -/
noncomputable def xConjPhase (p : PauliStringInf) : ℂ :=
  (-1 : ℂ) ^ (toSymp p).2.support.card

lemma f2_add_support_card_mod2 (u v : ℤ →₀ ZMod 2) :
    (u + v).support.card % 2 = (u.support.card + v.support.card) % 2 := by
  have hcard : (u + v).support.card + 2 * (u.support ∩ v.support).card =
      u.support.card + v.support.card := by
    have hsymdiff : (u + v).support = symmDiff u.support v.support := by
      ext j
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_symmDiff]
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hu : u j = 0 ∨ u j = 1 := hz2 (u j)
      have hv : v j = 0 ∨ v j = 1 := hz2 (v j)
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv, zmod2_add_self]
    rw [hsymdiff]
    have hdisj : Disjoint (u.support \ v.support) (v.support \ u.support) :=
      Finset.disjoint_left.mpr fun _ hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have h1 : (symmDiff u.support v.support).card =
        (u.support \ v.support).card + (v.support \ u.support).card := by
      rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint hdisj]
    have h2 := Finset.card_sdiff_add_card_inter u.support v.support
    have h3 := Finset.card_sdiff_add_card_inter v.support u.support
    rw [Finset.inter_comm] at h3
    omega
  omega

lemma xConjPhase_mul (p q : PauliStringInf) :
    xConjPhase (pauliStringMul p q).2 = xConjPhase p * xConjPhase q := by
  unfold xConjPhase
  have hz : (toSymp (pauliStringMul p q).2).2 = (toSymp p).2 + (toSymp q).2 := by
    rw [toSymp_mul]
  rw [hz]
  have hpow : ∀ n m : ℕ, n % 2 = m % 2 → (-1 : ℂ) ^ n = (-1 : ℂ) ^ m := by
    intro n m h
    rw [show n = n % 2 + 2 * (n / 2) by omega, show m = m % 2 + 2 * (m / 2) by omega,
        pow_add, pow_add, pow_mul, pow_mul, h]
    norm_num
  rw [← pow_add]
  exact hpow _ _ (f2_add_support_card_mod2 _ _)

noncomputable def globalConjX (A : LocalOpInf) : LocalOpInf :=
  applyLinInf (fun p => Finsupp.single p (xConjPhase p)) A

lemma globalConjX_single (p : PauliStringInf) (c : ℂ) :
    globalConjX (Finsupp.single p c) = Finsupp.single p (c * xConjPhase p) := by
  unfold globalConjX
  rw [applyLinInf_single, Finsupp.smul_single, smul_eq_mul]

lemma globalConjX_add (A B : LocalOpInf) :
    globalConjX (A + B) = globalConjX A + globalConjX B := applyLinInf_add _ A B

lemma globalConjX_smul (c : ℂ) (A : LocalOpInf) :
    globalConjX (c • A) = c • globalConjX A := applyLinInf_smul _ c A

lemma globalConjX_zero : globalConjX 0 = 0 := applyLinInf_zero_local _

lemma globalConjX_one : globalConjX (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  rw [globalConjX_single]
  have h0 : (toSymp 0).2 = 0 := by ext j; change pauliZBit 0 = 0; rfl
  simp [xConjPhase, h0]

lemma globalConjX_localMul (A B : LocalOpInf) :
    globalConjX (localMul A B) = localMul (globalConjX A) (globalConjX B) := by
  refine Finsupp.induction_linear A (by simp [globalConjX_zero, localMul_zero_left])
    (fun f g hf hg => by rw [localMul_add_left, globalConjX_add, globalConjX_add,
        localMul_add_left, hf, hg])
    (fun p c => by
      refine Finsupp.induction_linear B (by simp [globalConjX_zero, localMul_zero_right])
        (fun f g hf hg => by rw [localMul_add_right, globalConjX_add, globalConjX_add,
            localMul_add_right, hf, hg])
        (fun q d => by
          rw [localMul_single, globalConjX_single, globalConjX_single, globalConjX_single,
              localMul_single, xConjPhase_mul]
          congr 1; ring))

lemma globalConjX_localStar (A : LocalOpInf) :
    globalConjX (localStar A) = localStar (globalConjX A) := by
  refine Finsupp.induction_linear A (by simp [globalConjX_zero, localStar_zero])
    (fun f g hf hg => by rw [localStar_add, globalConjX_add, globalConjX_add,
        localStar_add, hf, hg])
    (fun p c => by
      rw [globalConjX_single]
      unfold localStar
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          globalConjX_single, map_mul]
      have hreal : starRingEnd ℂ (xConjPhase p) = xConjPhase p := by
        unfold xConjPhase; simp
      rw [hreal])

lemma shiftF2_support_card (k : ℤ) (v : ℤ →₀ ZMod 2) :
    (shiftF2 k v).support.card = v.support.card := by
  have hsupp : (shiftF2 k v).support = v.support.image (· + k) := by
    ext j; simp only [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hj; exact ⟨j - k, by rwa [shiftF2_apply] at hj, by ring⟩
    · rintro ⟨a, ha, rfl⟩; rwa [shiftF2_apply, add_sub_cancel_right]
  rw [hsupp, Finset.card_image_of_injective _ (fun _ _ h => by omega)]

lemma globalConjX_shiftOpInf (k : ℤ) (A : LocalOpInf) :
    globalConjX (shiftOpInf k A) = shiftOpInf k (globalConjX A) := by
  refine Finsupp.induction_linear A (by simp [globalConjX_zero, shiftOpInf_zero])
    (fun f g hf hg => by rw [shiftOpInf_add, globalConjX_add, globalConjX_add,
        shiftOpInf_add, hf, hg])
    (fun p c => by
      rw [shiftOpInf_single, globalConjX_single, globalConjX_single, shiftOpInf_single]
      congr 2; unfold xConjPhase
      rw [toSymp_shiftPauli]; congr 1
      exact shiftF2_support_card k (toSymp p).2)

lemma globalConjX_applySiteChannel (f g : ℤ → Fin 4 → LocalOpInf)
    (hfg : ∀ j a, globalConjX (f j a) = g j a) (p : PauliStringInf) :
    globalConjX (applySiteChannel f p) = applySiteChannel g p := by
  unfold applySiteChannel
  have hfold : ∀ (l : List ℤ) (acc : LocalOpInf),
      globalConjX (l.foldl (fun a j => localMul a (f j (p j))) acc) =
      l.foldl (fun a j => localMul a (g j (p j))) (globalConjX acc) := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons j rest ih =>
      intro acc; simp only [List.foldl_cons]
      rw [ih, globalConjX_localMul, hfg]
  rw [hfold, globalConjX_one]

lemma globalConjX_tauUhInf_odd (s : ℝ) (A : LocalOpInf) :
    globalConjX (tauUhInf (3 * Real.pi / 4 + s) A) =
    tauUhInf (Real.pi / 4 - s) (globalConjX A) := by
  have hcos : Real.cos (2 * (3 * Real.pi / 4 + s)) = Real.cos (2 * (Real.pi / 4 - s)) := by
    rw [show 2 * (3 * Real.pi / 4 + s) = (Real.pi / 2 + 2 * s) + Real.pi by ring,
        show 2 * (Real.pi / 4 - s) = Real.pi / 2 - 2 * s by ring,
        Real.cos_add_pi, Real.cos_add, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hsin : Real.sin (2 * (3 * Real.pi / 4 + s)) = -Real.sin (2 * (Real.pi / 4 - s)) := by
    rw [show 2 * (3 * Real.pi / 4 + s) = (Real.pi / 2 + 2 * s) + Real.pi by ring,
        show 2 * (Real.pi / 4 - s) = Real.pi / 2 - 2 * s by ring,
        Real.sin_add_pi, Real.sin_add, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hx0 : xConjPhase (0 : PauliStringInf) = 1 := by
    have h0 : (toSymp 0).2 = 0 := by ext j; change pauliZBit 0 = 0; rfl
    simp [xConjPhase, h0]
  have hF : ∀ j a, globalConjX (conjFhSite (3 * Real.pi / 4 + s) j a) =
      xConjPhase (pauliSite j a) • conjFhSite (Real.pi / 4 - s) j a := by
    intro j a
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, conjFhSite, pauliSite_zero, hx0, one_smul]
      exact globalConjX_one
    · simp [conjFhSite, globalConjX_single, globalConjX_add, xConjPhase, toSymp_pauliSite,
            pauliXBit, pauliZBit, hcos, hsin]
    · simp [conjFhSite, globalConjX_single, globalConjX_add, xConjPhase, toSymp_pauliSite,
            pauliXBit, pauliZBit, hcos, hsin]
      rw [← Finsupp.single_neg, globalConjX_single, Finsupp.single_neg]
      simp [xConjPhase, toSymp_pauliSite, pauliZBit]
    · simp [conjFhSite, globalConjX_single, xConjPhase, toSymp_pauliSite,
            pauliXBit, pauliZBit]
  have hK : ∀ j a, globalConjX (conjKbSite (Real.pi / 4) j a) =
      xConjPhase (pauliSite j a) • conjKbSite (Real.pi / 4) j a := by
    intro j a
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, conjKbSite_pi_4, pauliSite_zero, hx0, one_smul]
      exact globalConjX_one
    · simp [conjKbSite_pi_4, globalConjX_single, xConjPhase, toSymp_pauliSite, pauliXBit, pauliZBit]
    · simp [conjKbSite_pi_4, xConjPhase, toSymp_pauliSite, pauliXBit, pauliZBit]
      rw [← Finsupp.single_neg, globalConjX_single]
      simp [xConjPhase, toSymp_pauliSite, pauliZBit]
    · simp [conjKbSite_pi_4, globalConjX_single, xConjPhase, toSymp_pauliSite, pauliXBit, pauliZBit]
  have hphase_site : ∀ (f : ℤ → Fin 4 → LocalOpInf) (p : PauliStringInf),
      applySiteChannel (fun j a => xConjPhase (pauliSite j a) • f j a) p =
      xConjPhase p • applySiteChannel f p := by
    intro f p
    unfold applySiteChannel
    have hfold : ∀ (l : List ℤ) (acc : LocalOpInf),
        l.foldl (fun a j => localMul a (xConjPhase (pauliSite j (p j)) • f j (p j))) acc =
        (l.map (fun j => xConjPhase (pauliSite j (p j)))).prod •
          l.foldl (fun a j => localMul a (f j (p j))) acc := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons j rest ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        rw [localMul_smul_right, ih]
        have hlin : ∀ (m : List ℤ) (c : ℂ) (x : LocalOpInf),
            m.foldl (fun a i => localMul a (f i (p i))) (c • x) =
            c • m.foldl (fun a i => localMul a (f i (p i))) x := by
          intro m; induction m with
          | nil => intro c x; rfl
          | cons i r ihr => intro c x; simp only [List.foldl_cons, localMul_smul_left, ihr]
        rw [hlin, smul_smul, mul_comm]
    rw [hfold]
    congr 1
    have hprod_eq : ((p.support.sort (· ≤ ·)).map (fun j => xConjPhase (pauliSite j (p j)))).prod =
        ∏ j ∈ p.support, xConjPhase (pauliSite j (p j)) := by
      rw [← List.prod_toFinset _ (Finset.sort_nodup _ _)]
      congr 1; ext j; simp
    rw [hprod_eq]
    unfold xConjPhase
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have hmem : ∀ j ∈ p.support, (toSymp (pauliSite j (p j))).2.support.card =
        if (toSymp p).2 j ≠ 0 then 1 else 0 := by
      intro j _
      rw [toSymp_pauliSite]
      dsimp only
      have hz : (toSymp p).2 j = pauliZBit (p j) := rfl
      rw [hz]
      by_cases h0 : pauliZBit (p j) = 0
      · simp [h0]
      · simp [h0]
    rw [Finset.sum_congr rfl hmem, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext j; simp only [Finset.mem_filter, Finsupp.mem_support_iff]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩
      intro hp0; exact h (by change pauliZBit (p j) = 0; rw [hp0]; rfl)
  refine Finsupp.induction_linear A (by simp [globalConjX_zero, tauUhInf_zero])
    (fun X Y hX hY => by rw [tauUhInf_add, globalConjX_add, globalConjX_add, tauUhInf_add, hX, hY])
    (fun p c => by
      rw [show Finsupp.single p c = c • Finsupp.single p 1 by simp [Finsupp.smul_single],
          tauUhInf_smul, globalConjX_smul, globalConjX_smul, tauUhInf_smul]
      refine congrArg (c • ·) ?_
      rw [globalConjX_single, one_mul, tauUhInf_single_comp,
          show Finsupp.single p (xConjPhase p) = xConjPhase p • Finsupp.single p 1 by
            simp [Finsupp.smul_single],
          tauUhInf_smul, tauUhInf_single_comp]
      have hcomp_lin : ∀ (f : PauliStringInf → LocalOpInf) (X : LocalOpInf),
          (∀ q, globalConjX (f q) = xConjPhase q • f q) →
          globalConjX (applyLinInf f X) = applyLinInf f (globalConjX X) := fun f X hf => by
        refine Finsupp.induction_linear X (by simp [globalConjX_zero, applyLinInf_zero_local])
          (fun U V hU hV => by rw [applyLinInf_add, globalConjX_add, globalConjX_add, applyLinInf_add, hU, hV])
          (fun q d => by
            have hs1 : Finsupp.single q d = d • Finsupp.single q (1 : ℂ) := by
              simp [Finsupp.smul_single]
            have hs2 : Finsupp.single q (d * xConjPhase q) =
                (d * xConjPhase q) • Finsupp.single q (1 : ℂ) := by
              simp [Finsupp.smul_single]
            rw [globalConjX_single, hs1, hs2, applyLinInf_smul, applyLinInf_smul,
                applyLinInf_single, one_smul,
                globalConjX_smul, hf, smul_smul])
      have hF_lin : ∀ q, globalConjX (applySiteChannel (conjFhSite (3 * Real.pi / 4 + s)) q) =
          xConjPhase q • applySiteChannel (conjFhSite (Real.pi / 4 - s)) q := fun q => by
        rw [globalConjX_applySiteChannel _ _ hF, hphase_site]
      have hK_lin : ∀ q, globalConjX (applySiteChannel (conjKbSite (Real.pi / 4)) q) =
          xConjPhase q • applySiteChannel (conjKbSite (Real.pi / 4)) q := fun q => by
        rw [globalConjX_applySiteChannel _ _ hK, hphase_site]
      have hD_lin : ∀ q, globalConjX (conjDPauli q) = xConjPhase q • conjDPauli q := by
        intro q
        obtain ⟨r, ph, _, hEq, hsymp⟩ := conjDPauli_toSymp q
        rw [hEq, globalConjX_single, Finsupp.smul_single, smul_eq_mul, mul_comm]
        congr 1; congr 1
        unfold xConjPhase
        have hz : (toSymp r).2 = (toSymp q).2 +
            (shiftF2 (-1) (toSymp q).1 + shiftF2 1 (toSymp q).1) := by
          rw [hsymp]
        rw [hz]
        have hmod : ((toSymp q).2 + (shiftF2 (-1) (toSymp q).1 + shiftF2 1 (toSymp q).1)).support.card % 2 =
            (toSymp q).2.support.card % 2 := by
          rw [f2_add_support_card_mod2, Nat.add_mod ((toSymp q).2.support.card),
              f2_add_support_card_mod2, shiftF2_support_card, shiftF2_support_card]
          omega
        have hpow : ∀ n m : ℕ, n % 2 = m % 2 → (-1 : ℂ) ^ n = (-1 : ℂ) ^ m := by
          intro n m h
          rw [show n = n % 2 + 2 * (n / 2) by omega, show m = m % 2 + 2 * (m / 2) by omega,
              pow_add, pow_add, pow_mul, pow_mul, h]
          norm_num
        exact hpow _ _ hmod
      have hlayer : ∀ (f g : PauliStringInf → LocalOpInf) (X : LocalOpInf),
          (∀ q, globalConjX (f q) = xConjPhase q • g q) →
          globalConjX (applyLinInf f X) = applyLinInf g (globalConjX X) := fun f g X hfg => by
        refine Finsupp.induction_linear X (by simp [globalConjX_zero, applyLinInf_zero_local])
          (fun U V hU hV => by rw [applyLinInf_add, globalConjX_add, globalConjX_add, applyLinInf_add, hU, hV])
          (fun q d => by
            have hs1 : Finsupp.single q d = d • Finsupp.single q (1 : ℂ) := by
              simp [Finsupp.smul_single]
            have hs2 : Finsupp.single q (d * xConjPhase q) =
                (d * xConjPhase q) • Finsupp.single q (1 : ℂ) := by
              simp [Finsupp.smul_single]
            rw [globalConjX_single, hs1, hs2, applyLinInf_smul, applyLinInf_smul,
                applyLinInf_single, applyLinInf_single, one_smul, one_smul,
                globalConjX_smul, hfg, smul_smul])
      rw [hlayer _ _ _ hF_lin, hcomp_lin _ _ hD_lin, hK_lin p,
          applyLinInf_smul, applyLinInf_smul])

/-- Main Theorem 3 part (3b): Hölder continuity of magnetization bounds at `h = π/4 + k π/2`. -/
theorem thm_holder_bounds :
    ∀ (h : ℝ) (ω : InfChainState), isTau2Shift2Invariant h ω →
      ‖ω.toFun pauliX0‖ ≤ 2 * (distToClifford h) ^ ((1 : ℝ) / 5) ∧
      ‖ω.toFun pauliZ0‖ ≤ (3 / 2 : ℝ) * (distToClifford h) ^ ((1 : ℝ) / 9) ∧
      ‖ω.toFun pauliY0‖ ≤ (3 / 2 : ℝ) * (distToClifford h) ^ ((1 : ℝ) / 9) := by
  intro h ω hinv
  have hdist_eq : ∃ (k : ℤ) (s : ℝ),
      h = Real.pi / 4 + (k : ℝ) * (Real.pi / 2) + s ∧
      |s| ≤ Real.pi / 4 ∧
      |s| = distToClifford h := by
    set u : ℝ := (h - Real.pi / 4) / (Real.pi / 2)
    let k : ℤ := round u
    set s : ℝ := h - (Real.pi / 4 + (k : ℝ) * (Real.pi / 2))
    have hpi_pos : (0 : ℝ) < Real.pi / 2 := by linarith [Real.pi_pos]
    have hs_le : |s| ≤ Real.pi / 4 := by
      have hr : |u - (k : ℝ)| ≤ 1 / 2 := abs_sub_round u
      have hs_eq : s = (u - (k : ℝ)) * (Real.pi / 2) := by
        dsimp [s, u]; field_simp [hpi_pos.ne']; ring
      rw [hs_eq, abs_mul, abs_of_pos hpi_pos]
      nlinarith
    have hdist : |s| = distToClifford h := by
      unfold distToClifford
      apply le_antisymm
      · apply le_csInf (by exact ⟨|s|, k, rfl⟩)
        rintro d ⟨m, rfl⟩
        have hm : (1 / 2 : ℝ) ≤ |u - (m : ℝ)| ∨ m = k := by
          by_cases hmk : m = k
          · exact Or.inr hmk
          · left
            have hdiff : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
              have : (1 : ℤ) ≤ |k - m| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hmk))
              exact_mod_cast this
            have hr : |u - (k : ℝ)| ≤ 1 / 2 := abs_sub_round u
            have htri : |(k : ℝ) - (m : ℝ)| ≤ |u - (k : ℝ)| + |u - (m : ℝ)| := by
              calc |(k : ℝ) - (m : ℝ)|
                  = |(u - (m : ℝ)) - (u - (k : ℝ))| := by congr 1; ring
                _ ≤ |u - (m : ℝ)| + |u - (k : ℝ)| := abs_sub _ _
                _ = |u - (k : ℝ)| + |u - (m : ℝ)| := add_comm _ _
            linarith
        rcases hm with hm | rfl
        · have heq : h - (Real.pi / 4 + (m : ℝ) * (Real.pi / 2)) = (u - (m : ℝ)) * (Real.pi / 2) := by
            dsimp [u]; field_simp [hpi_pos.ne']; ring
          rw [heq, abs_mul, abs_of_pos hpi_pos]
          nlinarith
        · exact le_rfl
      · exact csInf_le ⟨0, by rintro d ⟨_, rfl⟩; exact abs_nonneg _⟩ ⟨k, rfl⟩
    exact ⟨k, s, by dsimp [s]; ring, hs_le, hdist⟩
  obtain ⟨k, s, hh_eq, hs_le, hs_dist⟩ := hdist_eq
  have hY_from_Z : ∀ (h' : ℝ) (ω' : InfChainState), isTau2Shift2Invariant h' ω' →
      (∀ ω'' : InfChainState, isTau2Shift2Invariant h' ω'' →
        ‖ω''.toFun pauliZ0‖ ≤ (3 / 2 : ℝ) * (distToClifford h') ^ ((1 : ℝ) / 9)) →
      ‖ω'.toFun pauliY0‖ ≤ (3 / 2 : ℝ) * (distToClifford h') ^ ((1 : ℝ) / 9) := by
    intro h' ω' hinv' hZ_all
    let ω'' := statePullbackTau h' ω'
    have hinv'' : isTau2Shift2Invariant h' ω'' := by
      refine ⟨fun A => ?_, fun A => ?_⟩
      · dsimp [ω'', statePullbackTau]
        exact hinv'.1 (tauUhInf h' A)
      · dsimp [ω'', statePullbackTau]
        have hsh : shiftInf (shiftInf A) = shiftOpInf 2 A := by
          change shiftOpInf 1 (shiftOpInf 1 A) = shiftOpInf 2 A
          rw [shiftOpInf_comp]; norm_num
        rw [hsh, tauUhInf_shiftOpInf]
        have hsh2 : shiftOpInf 2 (tauUhInf h' A) = shiftInf (shiftInf (tauUhInf h' A)) := by
          change shiftOpInf 2 (tauUhInf h' A) = shiftOpInf 1 (shiftOpInf 1 (tauUhInf h' A))
          rw [shiftOpInf_comp]; norm_num
        rw [hsh2]
        exact hinv'.2 (tauUhInf h' A)
    have hY_eq : ‖ω'.toFun pauliY0‖ = ‖ω''.toFun pauliZ0‖ := by
      dsimp [ω'', statePullbackTau]
      rw [← hinv'.1 pauliY0, tauUhInf_pauliY0,
          show tauUhInf h' (-pauliZ0) = -tauUhInf h' pauliZ0 by
            rw [show -pauliZ0 = (-1 : ℂ) • pauliZ0 by simp, tauUhInf_smul]; simp,
          map_neg, norm_neg]
    rw [hY_eq]
    exact hZ_all ω'' hinv''
  have htau_add_int_pi : ∀ (m : ℤ) (h' : ℝ) (A : LocalOpInf),
      tauUhInf (h' + (m : ℝ) * Real.pi) A = tauUhInf h' A := by
    intro m h' A
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have heq : h' + (((n : ℤ) + 1 : ℤ) : ℝ) * Real.pi = (h' + ((n : ℤ) : ℝ) * Real.pi) + Real.pi := by
        push_cast; ring
      rw [heq, tauUhInf_add_pi, ih]
    | pred n ih =>
      have heq : h' + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi = h' + ((-(n : ℤ) : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      have hstep := tauUhInf_add_pi (h' + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi) A
      rw [heq] at hstep
      rw [← hstep, ih]
  have hmain_pi4_plus : ∀ (s' : ℝ) (ω' : InfChainState),
      |s'| ≤ Real.pi / 4 →
      isTau2Shift2Invariant (Real.pi / 4 + s') ω' →
      ‖ω'.toFun pauliX0‖ ≤ 2 * |s'| ^ ((1 : ℝ) / 5) ∧
      ‖ω'.toFun pauliZ0‖ ≤ (3 / 2 : ℝ) * |s'| ^ ((1 : ℝ) / 9) :=
    fun s' ω' hs' hinv' => ⟨holder_X0_bound s' hs' ω' hinv', holder_Z0_bound s' ω' hinv'⟩
  have hX_Z_all : ∀ (ω' : InfChainState), isTau2Shift2Invariant h ω' →
      ‖ω'.toFun pauliX0‖ ≤ 2 * |s| ^ ((1 : ℝ) / 5) ∧
      ‖ω'.toFun pauliZ0‖ ≤ (3 / 2 : ℝ) * |s| ^ ((1 : ℝ) / 9) := by
    intro ω' hinv'
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have htau_eq : tauUhInf h = tauUhInf (Real.pi / 4 + s) := by
        funext A
        rw [hh_eq, show Real.pi / 4 + ((m + m : ℤ) : ℝ) * (Real.pi / 2) + s =
            (Real.pi / 4 + s) + (m : ℝ) * Real.pi by push_cast; ring, htau_add_int_pi]
      have hinv_red : isTau2Shift2Invariant (Real.pi / 4 + s) ω' := by
        refine ⟨fun A => ?_, hinv'.2⟩
        rw [← htau_eq]; exact hinv'.1 A
      exact hmain_pi4_plus s ω' hs_le hinv_red
    · have htau_eq : tauUhInf h = tauUhInf (3 * Real.pi / 4 + s) := by
        funext A
        rw [hh_eq, show Real.pi / 4 + ((2 * m + 1 : ℤ) : ℝ) * (Real.pi / 2) + s =
            (3 * Real.pi / 4 + s) + (m : ℝ) * Real.pi by push_cast; ring, htau_add_int_pi]
      let ωX : InfChainState := {
        toFun := {
          toFun := fun A => ω'.toFun (globalConjX A)
          map_add' := fun A B => by rw [globalConjX_add, map_add]
          map_smul' := fun c A => by rw [globalConjX_smul, map_smul]; rfl
        }
        map_one := by change ω'.toFun (globalConjX (Finsupp.single 0 1)) = 1; rw [globalConjX_one, ω'.map_one]
        pos := fun A => by
          change 0 ≤ (ω'.toFun (globalConjX (localMul (localStar A) A))).re ∧
            (ω'.toFun (globalConjX (localMul (localStar A) A))).im = 0
          rw [globalConjX_localMul, globalConjX_localStar]
          exact ω'.pos (globalConjX A)
      }
      have hinvX : isTau2Shift2Invariant (Real.pi / 4 + (-s)) ωX := by
        refine ⟨fun A => ?_, fun A => ?_⟩
        · dsimp [ωX]
          rw [show Real.pi / 4 + -s = Real.pi / 4 - s by ring]
          have hinv_gx : ∀ B : LocalOpInf, globalConjX (globalConjX B) = B := fun B =>
            Finsupp.induction_linear B (by simp [globalConjX_zero])
              (fun X Y hX hY => by rw [globalConjX_add, globalConjX_add, hX, hY])
              (fun p c => by
                rw [globalConjX_single, globalConjX_single, mul_assoc]
                have hsq : xConjPhase p * xConjPhase p = 1 := by
                  unfold xConjPhase
                  rw [← pow_add,
                      show (toSymp p).2.support.card + (toSymp p).2.support.card =
                        2 * (toSymp p).2.support.card by ring,
                      pow_mul]
                  norm_num
                rw [hsq, mul_one])
          have hstep1 : globalConjX (tauUhInf (Real.pi / 4 - s) A) =
              tauUhInf (3 * Real.pi / 4 + s) (globalConjX A) := by
            have h1 := globalConjX_tauUhInf_odd s (globalConjX A)
            rw [hinv_gx A] at h1
            have h2 := congrArg globalConjX h1
            rw [hinv_gx (tauUhInf (3 * Real.pi / 4 + s) (globalConjX A))] at h2
            exact h2.symm
          have hstep2 : globalConjX (tauUhInf (Real.pi / 4 - s) (tauUhInf (Real.pi / 4 - s) A)) =
              tauUhInf (3 * Real.pi / 4 + s) (tauUhInf (3 * Real.pi / 4 + s) (globalConjX A)) := by
            have h1 := globalConjX_tauUhInf_odd s (tauUhInf (3 * Real.pi / 4 + s) (globalConjX A))
            rw [← hstep1, hinv_gx (tauUhInf (Real.pi / 4 - s) A)] at h1
            have h2 := congrArg globalConjX h1
            rw [hstep1, hinv_gx (tauUhInf (3 * Real.pi / 4 + s) (tauUhInf (3 * Real.pi / 4 + s) (globalConjX A)))] at h2
            exact h2.symm
          rw [hstep2, ← htau_eq]
          exact hinv'.1 (globalConjX A)
        · dsimp [ωX]
          change ω'.toFun (globalConjX (shiftOpInf 1 (shiftOpInf 1 A))) = ω'.toFun (globalConjX A)
          rw [globalConjX_shiftOpInf, globalConjX_shiftOpInf]
          exact hinv'.2 (globalConjX A)
      have ⟨hX', hZ'⟩ := hmain_pi4_plus (-s) ωX (by rwa [abs_neg]) hinvX
      rw [abs_neg] at hX' hZ'
      have hX_eq : ωX.toFun pauliX0 = ω'.toFun pauliX0 := by
        dsimp [ωX, pauliX0]; rw [globalConjX_single]; simp [xConjPhase, toSymp_pauliSite, pauliZBit]
      have hZ_eq : ωX.toFun pauliZ0 = -ω'.toFun pauliZ0 := by
        dsimp [ωX, pauliZ0]; rw [globalConjX_single]; simp [xConjPhase, toSymp_pauliSite, pauliZBit]
      rw [hX_eq] at hX'; rw [hZ_eq, norm_neg] at hZ'
      exact ⟨hX', hZ'⟩
  have ⟨hX, hZ⟩ := hX_Z_all ω hinv
  have hY : ‖ω.toFun pauliY0‖ ≤ (3 / 2 : ℝ) * |s| ^ ((1 : ℝ) / 9) :=
    hY_from_Z h ω hinv (fun ω'' hinv'' => by rw [← hs_dist]; exact (hX_Z_all ω'' hinv'').2) |>
      fun hy => by rwa [← hs_dist] at hy
  rw [hs_dist] at hX hZ hY
  exact ⟨hX, hZ, hY⟩

end StrongETHCircuits
