import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part03

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section AlphaOp
lemma conjK_comp (b₁ b₂ : ℝ) (A : LocalOpInf) :
    conjK b₁ (conjK b₂ A) = conjK (b₁ + b₂) A := by
  have h := siteChannelOp_comp (conjKbSite b₁) (conjKbSite b₂)
    (isSingleSite_conjKbSite b₁) (conjKbSite_localMul b₁) A
  refine h.trans ?_
  have hsite : ∀ j a, siteChannelOp (conjKbSite b₁) (conjKbSite b₂ j a) =
      conjKbSite (b₁ + b₂) j a := by
    intro j a
    have hcos : Real.cos (2 * (b₁ + b₂)) =
        Real.cos (2 * b₁) * Real.cos (2 * b₂) - Real.sin (2 * b₁) * Real.sin (2 * b₂) := by
      rw [mul_add, Real.cos_add]
    have hsin : Real.sin (2 * (b₁ + b₂)) =
        Real.sin (2 * b₁) * Real.cos (2 * b₂) + Real.cos (2 * b₁) * Real.sin (2 * b₂) := by
      rw [mul_add, Real.sin_add]
    have hsingle_pauli : ∀ x c, siteChannelOp (conjKbSite b₁) (Finsupp.single (pauliSite j x) c) =
        c • conjKbSite b₁ j x := fun x c => by
      rw [siteChannelOp_single]
      congr 1
      have hpa := siteChannelOp_pauliOp (conjKbSite b₁) (isSingleSite_conjKbSite b₁) j x
      rw [pauliOp, siteChannelOp_single, one_smul] at hpa; exact hpa
    fin_cases a
    · exact siteChannelOp_one _
    · change conjK b₁ (pauliOp j 1) = _; rw [conjK_pauliOp]; rfl
    · simp only [conjKbSite, siteChannelOp_add, hsingle_pauli]
      ext p; simp only [Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, hcos, hsin, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_add]
      split_ifs <;> ring
    · simp only [conjKbSite, siteChannelOp_add, hsingle_pauli]
      ext p; simp only [Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, hcos, hsin, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_add]
      split_ifs <;> ring
  congr 1; funext j a; exact hsite j a

lemma siteChannelOp_pauliOp_eq_id (A : LocalOpInf) :
    siteChannelOp pauliOp A = A := by
  induction A using Finsupp.induction_linear with
  | zero => exact siteChannelOp_zero _
  | add x y hx hy => rw [siteChannelOp_add, hx, hy]
  | single p c =>
    rw [siteChannelOp_single]
    suffices applySiteChannel pauliOp p = Finsupp.single p 1 by
      rw [this, Finsupp.smul_single]; simp
    unfold applySiteChannel
    have hmul_p : ∀ (l : List ℤ) (q : PauliStringInf),
        (∀ j ∈ l, q j = 0) → l.Nodup →
        l.foldl (fun a j => localMul a (pauliOp j (p j))) (Finsupp.single q 1) =
          Finsupp.single (l.foldl (fun (r : PauliStringInf) j =>
            if p j = 0 then r else r.update j (p j)) q) 1 := by
      intro l
      induction l with
      | nil => intro q _ _; rfl
      | cons j l ih =>
        intro q hq hnd
        have hjnot : j ∉ l := (List.nodup_cons.mp hnd).1
        have hlnd : l.Nodup := (List.nodup_cons.mp hnd).2
        simp only [List.foldl_cons]
        have hstep : localMul (Finsupp.single q 1) (pauliOp j (p j)) =
            Finsupp.single (if p j = 0 then q else q.update j (p j)) 1 := by
          rw [pauliOp, localMul_single_single, one_mul, pauliStringMul_pauliSite_right]
          have hqj : q j = 0 := hq j (by simp)
          simp only [hqj, pauliMulPhase, one_mul]
          congr 1
          split_ifs with hpj
          · ext k; rw [pauliStringMul_snd_apply]; simp [pauliSite, hpj, pauliMulIdx_zero_right]
          · ext k; rw [pauliStringMul_snd_apply, Finsupp.update_apply]
            by_cases hkj : k = j
            · subst hkj; simp [pauliSite, hpj, hqj, pauliMulIdx_zero_left]
            · simp [hkj, pauliSite, hpj, pauliMulIdx_zero_right]
        rw [hstep]
        apply ih _ _ hlnd
        intro k hk
        have hkj : k ≠ j := fun h => hjnot (h ▸ hk)
        split_ifs
        · exact hq k (by simp [hk])
        · rw [Finsupp.update_apply, ite_eq_right hkj]; exact hq k (by simp [hk])
    have hfold_val : ∀ (l : List ℤ) (q : PauliStringInf), l.Nodup →
        l.foldl (fun (r : PauliStringInf) j => if p j = 0 then r else r.update j (p j)) q =
          l.foldr (fun j (r : PauliStringInf) => if p j = 0 then r else r.update j (p j)) q := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons j l ih =>
        intro q hnd
        have hjnot : j ∉ l := (List.nodup_cons.mp hnd).1
        have hlnd : l.Nodup := (List.nodup_cons.mp hnd).2
        simp only [List.foldl_cons, List.foldr_cons]
        rw [ih _ hlnd]
        have hcomm : ∀ (xs : List ℤ) (r : PauliStringInf), j ∉ xs →
            (if p j = 0 then xs.foldr (fun i (s : PauliStringInf) => if p i = 0 then s else s.update i (p i)) r
             else (xs.foldr (fun i (s : PauliStringInf) => if p i = 0 then s else s.update i (p i)) r).update j (p j)) =
            xs.foldr (fun i (s : PauliStringInf) => if p i = 0 then s else s.update i (p i))
              (if p j = 0 then r else r.update j (p j)) := by
          intro xs; induction xs with
          | nil => intro _ _; rfl
          | cons i xs ihx =>
            intro r hnot
            have hij : i ≠ j := fun h => hnot (by simp [h])
            have hnot' : j ∉ xs := fun h => hnot (by simp [h])
            simp only [List.foldr_cons]
            by_cases hpj : p j = 0
            · simp [hpj]
            · by_cases hpi : p i = 0
              · simpa [hpj, hpi] using ihx r hnot'
              · simp only [hpj, hpi, ite_false]
                have hstep := ihx r hnot'
                simp only [hpj, ite_false] at hstep
                rw [← hstep]
                ext k
                by_cases hki : k = i
                · subst hki; simp [Finsupp.update_apply, hij]
                · by_cases hkj : k = j
                  · subst hkj
                    simp only [Finsupp.update_apply, ite_true, ite_eq_right hij.symm]
                  · have := congrArg (fun (f : PauliStringInf) => f k) (ihx r hnot')
                    simp only [hpj, ite_false, Finsupp.update_apply, ite_eq_right hki,
                      ite_eq_right hkj] at this ⊢
        exact (hcomm l q hjnot).symm
    rw [hmul_p _ 0 (fun _ _ => rfl) (p.support.sort_nodup _),
        hfold_val _ _ (p.support.sort_nodup _)]
    congr 1; ext k
    have hget : ∀ (l : List ℤ),
        (l.foldr (fun j (r : PauliStringInf) => if p j = 0 then r else r.update j (p j)) (0 : PauliStringInf)) k =
          if k ∈ l then p k else 0 := by
      intro l; induction l with
      | nil => simp
      | cons j l ih =>
        simp only [List.foldr_cons]
        by_cases hkj : k = j
        · subst hkj
          by_cases hpk : p k = 0
          · simp [hpk, ih]
          · simp [hpk, Finsupp.update_apply]
        · have hmem : (k ∈ j :: l) ↔ k ∈ l := by simp [List.mem_cons, hkj]
          by_cases hpj : p j = 0
          · simp [hpj, ih, hmem]
          · simp [hpj, Finsupp.update_apply, ite_eq_right hkj, ih, hmem]
    rw [hget]
    by_cases hk : k ∈ p.support
    · rw [ite_eq_left (by simpa [Finset.mem_sort] using hk)]
    · rw [ite_eq_right (by simpa [Finset.mem_sort] using hk), Finsupp.notMem_support_iff.mp hk]

lemma conjK_zero_angle (A : LocalOpInf) : conjK 0 A = A := by
  have hsite : ∀ j a, conjKbSite 0 j a = pauliOp j a := by
    intro j a; fin_cases a <;> simp [conjKbSite, pauliOp, pauliSite_zero]
  change siteChannelOp (conjKbSite 0) A = A
  rw [show conjKbSite 0 = pauliOp by funext j a; exact hsite j a]
  exact siteChannelOp_pauliOp_eq_id A

lemma conjK_neg_cancel (b : ℝ) (A : LocalOpInf) : conjK (-b) (conjK b A) = A := by
  rw [conjK_comp, neg_add_cancel, conjK_zero_angle]
lemma conjK_cancel_neg (b : ℝ) (A : LocalOpInf) : conjK b (conjK (-b) A) = A := by
  rw [conjK_comp, add_neg_cancel, conjK_zero_angle]

lemma conjF_comp (h₁ h₂ : ℝ) (A : LocalOpInf) :
    conjF h₁ (conjF h₂ A) = conjF (h₁ + h₂) A := by
  have h := siteChannelOp_comp (conjFhSite h₁) (conjFhSite h₂)
    (isSingleSite_conjFhSite h₁) (conjFhSite_localMul h₁) A
  refine h.trans ?_
  have hsite : ∀ j a, siteChannelOp (conjFhSite h₁) (conjFhSite h₂ j a) =
      conjFhSite (h₁ + h₂) j a := by
    intro j a
    have hcos : Real.cos (2 * (h₁ + h₂)) =
        Real.cos (2 * h₁) * Real.cos (2 * h₂) - Real.sin (2 * h₁) * Real.sin (2 * h₂) := by
      rw [mul_add, Real.cos_add]
    have hsin : Real.sin (2 * (h₁ + h₂)) =
        Real.sin (2 * h₁) * Real.cos (2 * h₂) + Real.cos (2 * h₁) * Real.sin (2 * h₂) := by
      rw [mul_add, Real.sin_add]
    have hsingle_pauli : ∀ x c, siteChannelOp (conjFhSite h₁) (Finsupp.single (pauliSite j x) c) =
        c • conjFhSite h₁ j x := fun x c => by
      rw [siteChannelOp_single]
      congr 1
      have hpa := siteChannelOp_pauliOp (conjFhSite h₁) (isSingleSite_conjFhSite h₁) j x
      rw [pauliOp, siteChannelOp_single, one_smul] at hpa; exact hpa
    fin_cases a
    · exact siteChannelOp_one _
    · simp only [conjFhSite, siteChannelOp_add, hsingle_pauli]
      ext p; simp only [Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, hcos, hsin, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_add]
      split_ifs <;> ring
    · simp only [conjFhSite, siteChannelOp_add, hsingle_pauli]
      ext p; simp only [Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, hcos, hsin, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_add]
      split_ifs <;> ring
    · change conjF h₁ (pauliOp j 3) = _; rw [conjF_pauliOp]; rfl
  congr 1; funext j a; exact hsite j a

lemma conjF_zero_angle (A : LocalOpInf) : conjF 0 A = A := by
  have hsite : ∀ j a, conjFhSite 0 j a = pauliOp j a := by
    intro j a; fin_cases a <;> simp [conjFhSite, pauliOp, pauliSite_zero]
  change siteChannelOp (conjFhSite 0) A = A
  rw [show conjFhSite 0 = pauliOp by funext j a; exact hsite j a]
  exact siteChannelOp_pauliOp_eq_id A

lemma conjF_neg_cancel (h : ℝ) (A : LocalOpInf) : conjF (-h) (conjF h A) = A := by
  rw [conjF_comp, neg_add_cancel, conjF_zero_angle]
lemma conjF_cancel_neg (h : ℝ) (A : LocalOpInf) : conjF h (conjF (-h) A) = A := by
  rw [conjF_comp, add_neg_cancel, conjF_zero_angle]

lemma conjM_zero (b h : ℝ) : conjM b h 0 = 0 := by simp [conjM, conjK_zero, conjF_zero]
lemma conjM_add (b h : ℝ) (A B : LocalOpInf) : conjM b h (A + B) = conjM b h A + conjM b h B := by
  simp [conjM, conjK_add, conjF_add]
lemma conjM_sub (b h : ℝ) (A B : LocalOpInf) : conjM b h (A - B) = conjM b h A - conjM b h B := by
  simp [conjM, conjK_sub, conjF_sub]
lemma conjM_smul (b h : ℝ) (c : ℂ) (A : LocalOpInf) : conjM b h (c • A) = c • conjM b h A := by
  simp [conjM, conjK_smul, conjF_smul]
lemma conjM_one (b h : ℝ) : conjM b h oneOp = oneOp := by simp [conjM, conjK_one, conjF_one]
lemma conjM_localMul (b h : ℝ) (A B : LocalOpInf) :
    conjM b h (localMul A B) = localMul (conjM b h A) (conjM b h B) := by
  simp [conjM, conjK_localMul, conjF_localMul]
lemma conjM_localStar (b h : ℝ) (A : LocalOpInf) :
    conjM b h (localStar A) = localStar (conjM b h A) := by
  simp [conjM, conjK_localStar, conjF_localStar]

lemma conjMInv_zero (b h : ℝ) : conjMInv b h 0 = 0 := by simp [conjMInv, conjK_zero, conjF_zero]
lemma conjMInv_add (b h : ℝ) (A B : LocalOpInf) :
    conjMInv b h (A + B) = conjMInv b h A + conjMInv b h B := by
  simp [conjMInv, conjK_add, conjF_add]
lemma conjMInv_sub (b h : ℝ) (A B : LocalOpInf) :
    conjMInv b h (A - B) = conjMInv b h A - conjMInv b h B := by
  simp [conjMInv, conjK_sub, conjF_sub]
lemma conjMInv_smul (b h : ℝ) (c : ℂ) (A : LocalOpInf) :
    conjMInv b h (c • A) = c • conjMInv b h A := by
  simp [conjMInv, conjK_smul, conjF_smul]
lemma conjMInv_one (b h : ℝ) : conjMInv b h oneOp = oneOp := by simp [conjMInv, conjK_one, conjF_one]
lemma conjMInv_localMul (b h : ℝ) (A B : LocalOpInf) :
    conjMInv b h (localMul A B) = localMul (conjMInv b h A) (conjMInv b h B) := by
  simp [conjMInv, conjK_localMul, conjF_localMul]
lemma conjMInv_localStar (b h : ℝ) (A : LocalOpInf) :
    conjMInv b h (localStar A) = localStar (conjMInv b h A) := by
  simp [conjMInv, conjK_localStar, conjF_localStar]

lemma conjMInv_conjM (b h : ℝ) (A : LocalOpInf) : conjMInv b h (conjM b h A) = A := by
  simp [conjM, conjMInv, conjF_neg_cancel, conjK_neg_cancel]
lemma conjM_conjMInv (b h : ℝ) (A : LocalOpInf) : conjM b h (conjMInv b h A) = A := by
  simp [conjM, conjMInv, conjK_cancel_neg, conjF_cancel_neg]

lemma alphaOp_zero (b h : ℝ) : alphaOp b h 0 = 0 := by simp [alphaOp, conjM_zero, conjD_zero]
lemma alphaOp_add (b h : ℝ) (A B : LocalOpInf) :
    alphaOp b h (A + B) = alphaOp b h A + alphaOp b h B := by
  simp [alphaOp, conjM_add, conjD_add]
lemma alphaOp_sub (b h : ℝ) (A B : LocalOpInf) :
    alphaOp b h (A - B) = alphaOp b h A - alphaOp b h B := by
  simp [alphaOp, conjM_sub, conjD_sub]
lemma alphaOp_smul (b h : ℝ) (c : ℂ) (A : LocalOpInf) :
    alphaOp b h (c • A) = c • alphaOp b h A := by
  simp [alphaOp, conjM_smul, conjD_smul]
lemma alphaOp_one (b h : ℝ) : alphaOp b h oneOp = oneOp := by simp [alphaOp, conjM_one, conjD_one]
lemma alphaOp_localMul (b h : ℝ) (A B : LocalOpInf) :
    alphaOp b h (localMul A B) = localMul (alphaOp b h A) (alphaOp b h B) := by
  simp [alphaOp, conjM_localMul, conjD_localMul]
lemma alphaOp_localStar (b h : ℝ) (A : LocalOpInf) :
    alphaOp b h (localStar A) = localStar (alphaOp b h A) := by
  simp [alphaOp, conjM_localStar, conjD_localStar]

lemma alphaInv_alphaOp (b h : ℝ) (A : LocalOpInf) : alphaInv b h (alphaOp b h A) = A := by
  simp [alphaOp, alphaInv, conjD_invol, conjMInv_conjM]
lemma alphaOp_alphaInv (b h : ℝ) (A : LocalOpInf) : alphaOp b h (alphaInv b h A) = A := by
  simp [alphaOp, alphaInv, conjM_conjMInv, conjD_invol]

/-- The single-site tilted operators `u = c Z - s Y` and `e = sin(2h) X + cos(2h) Y`. -/
noncomputable def uOp (b : ℝ) (j : ℤ) : LocalOpInf :=
  (Real.cos (2 * b) : ℂ) • pauliOp j 3 - (Real.sin (2 * b) : ℂ) • pauliOp j 2

noncomputable def eOp (h : ℝ) (j : ℤ) : LocalOpInf :=
  (Real.sin (2 * h) : ℂ) • pauliOp j 1 + (Real.cos (2 * h) : ℂ) • pauliOp j 2

lemma conjF_single_pauli (h : ℝ) (j : ℤ) (x : Fin 4) (c : ℂ) :
    conjF h (Finsupp.single (pauliSite j x) c) = c • conjFhSite h j x := by
  rw [conjF, siteChannelOp_single]
  congr 1
  have hpa := siteChannelOp_pauliOp (conjFhSite h) (isSingleSite_conjFhSite h) j x
  rw [pauliOp, siteChannelOp_single, one_smul] at hpa; exact hpa

lemma conjM_pauliOp_Z (b h : ℝ) (j : ℤ) :
    conjM b h (pauliOp j 3) =
      (Real.cos (2 * b) : ℂ) • pauliOp j 3 + (Real.sin (2 * b) : ℂ) • eOp h j := by
  rw [conjM, conjK_pauliOp]
  simp only [conjKbSite, conjF_add, conjF_single_pauli]
  ext p
  simp only [conjFhSite, eOp, pauliOp, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> ring

lemma conjM_uOp (b h : ℝ) (j : ℤ) :
    conjM b h (uOp b j) = pauliOp j 3 := by
  have hc2s2 : (Real.cos (2 * b) : ℂ) ^ 2 + (Real.sin (2 * b) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (2 * b)
  rw [uOp, conjM_sub, conjM_smul, conjM_smul, conjM_pauliOp_Z]
  have hY : conjM b h (pauliOp j 2) =
      (Real.cos (2 * b) : ℂ) • eOp h j - (Real.sin (2 * b) : ℂ) • pauliOp j 3 := by
    rw [conjM, conjK_pauliOp]
    simp only [conjKbSite, conjF_add, conjF_single_pauli]
    ext p
    simp only [conjFhSite, eOp, pauliOp, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hY]
  ext p
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  calc (Real.cos (2 * b) : ℂ) * ((Real.cos (2 * b) : ℂ) * pauliOp j 3 p +
          (Real.sin (2 * b) : ℂ) * eOp h j p) -
        (Real.sin (2 * b) : ℂ) * ((Real.cos (2 * b) : ℂ) * eOp h j p -
          (Real.sin (2 * b) : ℂ) * pauliOp j 3 p)
      = ((Real.cos (2 * b) : ℂ) ^ 2 + (Real.sin (2 * b) : ℂ) ^ 2) * pauliOp j 3 p := by ring
    _ = pauliOp j 3 p := by rw [hc2s2, one_mul]

lemma conjM_pauliOp_X (b h : ℝ) (j : ℤ) :
    conjM b h (pauliOp j 1) =
      (Real.cos (2 * h) : ℂ) • pauliOp j 1 - (Real.sin (2 * h) : ℂ) • pauliOp j 2 := by
  rw [conjM, conjK_pauliOp]
  change conjF h (pauliOp j 1) = _
  rw [conjF_pauliOp]
  ext p
  simp only [conjFhSite, pauliOp, Finsupp.add_apply, Finsupp.sub_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-! ### Section 8c: Inner product, shift, support, and spatial reflection helpers -/

lemma IsSingleSite.support_subset {f : ℤ → Fin 4 → LocalOpInf} (hf : IsSingleSite f)
    (j : ℤ) (a : Fin 4) {q : PauliStringInf} (hq : q ∈ (f j a).support) :
    q.support ⊆ {j} := by
  intro k hk
  rw [Finset.mem_singleton]
  by_contra hkj
  exact (Finsupp.mem_support_iff.mp hk) (hf.2 j a q hq k hkj)

/-- Support-equality property for a traceless single-site channel: every output string
has the exact same support as the input string. -/
lemma applySiteChannel_eq_support (f : ℤ → Fin 4 → LocalOpInf) (hf : IsSingleSite f)
    (htr : ∀ j a, a ≠ 0 → f j a 0 = 0) (p : PauliStringInf)
    {q : PauliStringInf} (hq : q ∈ (applySiteChannel f p).support) :
    q.support = p.support := by
  have hfold : ∀ (l : List ℤ), l.Nodup → (∀ j ∈ l, p j ≠ 0) →
      ∀ q ∈ (l.foldl (fun acc j => localMul acc (f j (p j))) oneOp).support,
        q.support = l.toFinset := by
    intro l hnodup hne
    induction l with
    | nil =>
      intro q hq
      have : q = 0 := by simpa [oneOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hq
      subst this; simp
    | cons j tl ih =>
      rw [List.nodup_cons] at hnodup
      rw [List.foldl_cons]
      have hpull : ∀ (l' : List ℤ) (B acc : LocalOpInf),
          (∀ k ∈ l', k ≠ j) →
          (∀ r ∈ acc.support, r.support ⊆ {j}) →
          l'.foldl (fun a k => localMul a (f k (p k))) (localMul B acc) =
            localMul (l'.foldl (fun a k => localMul a (f k (p k))) B) acc := by
        intro l'
        induction l' with
        | nil => intro B acc _ _; simp
        | cons k l'' ihl =>
          intro B acc hne' hsub'
          have hkj : k ≠ j := hne' k (by simp)
          have hcomm : localMul acc (f k (p k)) = localMul (f k (p k)) acc :=
            localMul_comm_of_disjoint_support _ _ (fun r hr s hs => by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              have h1 : x = j := Finset.mem_singleton.mp (hsub' r hr hx1)
              have h2 : x = k := Finset.mem_singleton.mp (hf.support_subset k (p k) hs hx2)
              exact hkj (h2.symm.trans h1))
          rw [List.foldl_cons, List.foldl_cons, localMul_assoc, hcomm, ← localMul_assoc]
          exact ihl _ acc (fun m hm => hne' m (by simp [hm])) hsub'
      have hfold_comm :
          tl.foldl (fun acc k => localMul acc (f k (p k))) (localMul oneOp (f j (p j))) =
            localMul (tl.foldl (fun acc k => localMul acc (f k (p k))) oneOp) (f j (p j)) :=
        hpull tl oneOp (f j (p j)) (fun k hk h => hnodup.1 (h ▸ hk))
          (fun _ hr => hf.support_subset j (p j) hr)
      rw [hfold_comm]
      intro q hq
      obtain ⟨r, hr, s, hs, rfl⟩ := localMul_mem_support hq
      have hr_supp := ih hnodup.2 (fun k hk => hne k (by simp [hk])) r hr
      have hs_ne : s ≠ 0 := by
        intro hs0; subst hs0
        exact (Finsupp.mem_support_iff.mp hs) (htr j (p j) (hne j (by simp)))
      have hs_sub : s.support ⊆ {j} := hf.support_subset j (p j) hs
      have hs_eq : s.support = {j} := by
        apply Finset.Subset.antisymm hs_sub
        intro x hx
        simp only [Finset.mem_singleton] at hx
        by_contra hnot
        apply hs_ne; ext y
        by_cases hy : y = j
        · subst hy; exact by simpa using Finsupp.notMem_support_iff.mp (hx ▸ hnot)
        · exact by simpa using Finsupp.notMem_support_iff.mp (fun h => hy (Finset.mem_singleton.mp (hs_sub h)))
      ext x
      simp only [Finsupp.mem_support_iff, pauliStringMul_snd_apply, List.toFinset_cons,
        Finset.mem_insert, List.mem_toFinset]
      by_cases hxj : x = j
      · subst hxj
        have hr0 : r x = 0 := by
          by_contra h
          have : x ∈ r.support := Finsupp.mem_support_iff.mpr h
          rw [hr_supp, List.mem_toFinset] at this
          exact hnodup.1 this
        have hs0 : s x ≠ 0 := Finsupp.mem_support_iff.mp (by rw [hs_eq]; simp)
        simp [hr0, pauliMulIdx_zero_left, hs0]
      · have hs0 : s x = 0 := Finsupp.notMem_support_iff.mp (by rw [hs_eq]; simp [hxj])
        simp only [hs0, pauliMulIdx_zero_right, hxj, false_or]
        rw [← Finsupp.mem_support_iff, hr_supp, List.mem_toFinset]
  have heq := hfold (p.support.sort (· ≤ ·)) (p.support.sort_nodup _)
    (fun j hj => Finsupp.mem_support_iff.mp ((Finset.mem_sort _).mp hj)) q hq
  have hset : (p.support.sort (· ≤ ·)).toFinset = p.support := by
    ext x; simp
  rw [hset] at heq
  exact heq

lemma siteChannelOp_zero_coeff (f : ℤ → Fin 4 → LocalOpInf) (hf : IsSingleSite f)
    (htr : ∀ j a, a ≠ 0 → f j a 0 = 0) (A : LocalOpInf) :
    siteChannelOp f A 0 = A 0 := by
  have hsingle : ∀ (p : PauliStringInf), p ≠ 0 → applySiteChannel f p 0 = 0 := by
    intro p hp
    by_contra h0
    have hmem : (0 : PauliStringInf) ∈ (applySiteChannel f p).support :=
      Finsupp.mem_support_iff.mpr h0
    have heq := applySiteChannel_eq_support f hf htr p hmem
    apply hp; ext j
    by_contra hj
    have hj' : j ∈ p.support := Finsupp.mem_support_iff.mpr (by simpa using hj)
    have : j ∈ (0 : PauliStringInf).support := heq ▸ hj'
    simp at this
  induction A using Finsupp.induction_linear with
  | zero => simp [siteChannelOp_zero]
  | add x y hx hy => simp [siteChannelOp_add, hx, hy]
  | single p c =>
    rw [siteChannelOp_single]
    by_cases hp : p = 0
    · subst hp; simp [applySiteChannel]
    · simp [hsingle p hp, hp]

lemma conjKbSite_zero_of_ne (b : ℝ) (j : ℤ) (a : Fin 4) (ha : a ≠ 0) :
    conjKbSite b j a 0 = 0 := by
  fin_cases a
  · exact absurd rfl ha
  · simp [conjKbSite, pauliSite_ne_zero (by decide : (1 : Fin 4) ≠ 0)]
  · simp [conjKbSite, pauliSite_ne_zero (by decide : (2 : Fin 4) ≠ 0),
          pauliSite_ne_zero (by decide : (3 : Fin 4) ≠ 0)]
  · simp [conjKbSite, pauliSite_ne_zero (by decide : (2 : Fin 4) ≠ 0),
          pauliSite_ne_zero (by decide : (3 : Fin 4) ≠ 0)]

lemma conjFhSite_zero_of_ne (h : ℝ) (j : ℤ) (a : Fin 4) (ha : a ≠ 0) :
    conjFhSite h j a 0 = 0 := by
  fin_cases a
  · exact absurd rfl ha
  · simp [conjFhSite, pauliSite_ne_zero (by decide : (1 : Fin 4) ≠ 0),
          pauliSite_ne_zero (by decide : (2 : Fin 4) ≠ 0)]
  · simp [conjFhSite, pauliSite_ne_zero (by decide : (1 : Fin 4) ≠ 0),
          pauliSite_ne_zero (by decide : (2 : Fin 4) ≠ 0)]
  · simp [conjFhSite, pauliSite_ne_zero (by decide : (3 : Fin 4) ≠ 0)]

lemma hsInner_conjK (b : ℝ) (A B : LocalOpInf) :
    hsInner (conjK b A) (conjK b B) = hsInner A B := by
  simp only [hsInner, ← conjK_localStar, ← conjK_localMul]
  exact siteChannelOp_zero_coeff (conjKbSite b) (isSingleSite_conjKbSite b) (conjKbSite_zero_of_ne b) _

lemma hsInner_conjF (h : ℝ) (A B : LocalOpInf) :
    hsInner (conjF h A) (conjF h B) = hsInner A B := by
  simp only [hsInner, ← conjF_localStar, ← conjF_localMul]
  exact siteChannelOp_zero_coeff (conjFhSite h) (isSingleSite_conjFhSite h) (conjFhSite_zero_of_ne h) _

lemma hsInner_conjM (b h : ℝ) (A B : LocalOpInf) :
    hsInner (conjM b h A) (conjM b h B) = hsInner A B := by
  simp only [conjM, hsInner_conjF, hsInner_conjK]

lemma hsInner_alphaOp (b h : ℝ) (A B : LocalOpInf) :
    hsInner (alphaOp b h A) (alphaOp b h B) = hsInner A B := by
  simp only [alphaOp, hsInner_conjD, hsInner_conjM]

lemma hsNormSq_conjK (b : ℝ) (A : LocalOpInf) : hsNormSq (conjK b A) = hsNormSq A := by
  have h := hsInner_conjK b A A
  rw [hsInner_self, hsInner_self] at h
  exact_mod_cast h

lemma hsNormSq_conjF (h : ℝ) (A : LocalOpInf) : hsNormSq (conjF h A) = hsNormSq A := by
  have h' := hsInner_conjF h A A
  rw [hsInner_self, hsInner_self] at h'
  exact_mod_cast h'

lemma hsNormSq_conjM (b h : ℝ) (A : LocalOpInf) : hsNormSq (conjM b h A) = hsNormSq A := by
  simp only [conjM, hsNormSq_conjF, hsNormSq_conjK]

lemma hsNormSq_alphaOp (b h : ℝ) (A : LocalOpInf) : hsNormSq (alphaOp b h A) = hsNormSq A := by
  simp only [alphaOp, hsNormSq_conjD, hsNormSq_conjM]

lemma conjM_zero_coeff (b h : ℝ) (A : LocalOpInf) : conjM b h A 0 = A 0 := by
  unfold conjM conjF conjK
  rw [siteChannelOp_zero_coeff _ (isSingleSite_conjFhSite h) (conjFhSite_zero_of_ne h),
      siteChannelOp_zero_coeff _ (isSingleSite_conjKbSite b) (conjKbSite_zero_of_ne b)]

lemma conjD_zero_coeff (A : LocalOpInf) : conjD A 0 = A 0 := by
  rw [conjD_apply]
  simp [conjDPauliPair_zero]

lemma alphaOp_zero_coeff (b h : ℝ) (A : LocalOpInf) : alphaOp b h A 0 = A 0 := by
  rw [alphaOp, conjD_zero_coeff, conjM_zero_coeff]

lemma siteChannelOp_eq_zero_at (f : ℤ → Fin 4 → LocalOpInf) (hf : IsSingleSite f)
    {A : LocalOpInf} {j : ℤ} (hA : ∀ p ∈ A.support, p j = 0) :
    ∀ q ∈ (siteChannelOp f A).support, q j = 0 := by
  induction A using Finsupp.induction with
  | zero => simp [siteChannelOp_zero]
  | single_add p c g hpg hc ih =>
    have hp : p ∈ (Finsupp.single p c + g).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.notMem_support_iff.mp hpg, add_zero]; exact hc
    have hg : ∀ r ∈ g.support, r j = 0 := fun r hr => by
      have hrp : r ≠ p := fun h => hpg (h ▸ hr)
      apply hA r
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hrp, zero_add]
      exact Finsupp.mem_support_iff.mp hr
    intro q hq
    rw [siteChannelOp_add, siteChannelOp_single] at hq
    rcases Finset.mem_union.mp (Finsupp.support_add hq) with h1 | h2
    · have hq' : q ∈ (applySiteChannel f p).support :=
        Finsupp.mem_support_iff.mpr (fun h0 => (Finsupp.mem_support_iff.mp h1) (by simp [h0]))
      by_contra hqj
      exact (Finsupp.mem_support_iff.mp (applySiteChannel_support_subset f hf p p.support Finset.Subset.rfl q hq'
        (Finsupp.mem_support_iff.mpr hqj))) (hA p hp)
    · exact ih hg q h2

lemma conjM_eq_zero_at (b h : ℝ) {A : LocalOpInf} {j : ℤ}
    (hA : ∀ p ∈ A.support, p j = 0) :
    ∀ q ∈ (conjM b h A).support, q j = 0 :=
  siteChannelOp_eq_zero_at _ (isSingleSite_conjFhSite h)
    (siteChannelOp_eq_zero_at _ (isSingleSite_conjKbSite b) hA)

lemma conjMInv_eq_zero_at (b h : ℝ) {A : LocalOpInf} {j : ℤ}
    (hA : ∀ p ∈ A.support, p j = 0) :
    ∀ q ∈ (conjMInv b h A).support, q j = 0 :=
  siteChannelOp_eq_zero_at _ (isSingleSite_conjKbSite (-b))
    (siteChannelOp_eq_zero_at _ (isSingleSite_conjFhSite (-h)) hA)

lemma conjM_support_subset (b h : ℝ) {A : LocalOpInf} {S : Finset ℤ}
    (hA : ∀ p ∈ A.support, p.support ⊆ S) :
    ∀ q ∈ (conjM b h A).support, q.support ⊆ S := by
  intro q hq j hj
  by_contra hjS
  exact (Finsupp.mem_support_iff.mp hj)
    (conjM_eq_zero_at b h (fun p hp => Finsupp.notMem_support_iff.mp (fun h' => hjS (hA p hp h'))) q hq)

lemma conjMInv_support_subset (b h : ℝ) {A : LocalOpInf} {S : Finset ℤ}
    (hA : ∀ p ∈ A.support, p.support ⊆ S) :
    ∀ q ∈ (conjMInv b h A).support, q.support ⊆ S := by
  intro q hq j hj
  by_contra hjS
  exact (Finsupp.mem_support_iff.mp hj)
    (conjMInv_eq_zero_at b h (fun p hp => Finsupp.notMem_support_iff.mp (fun h' => hjS (hA p hp h'))) q hq)

lemma conjM_mem_support_at_iff (b h : ℝ) (A : LocalOpInf) (j : ℤ) :
    (∀ q ∈ (conjM b h A).support, q j = 0) ↔ (∀ p ∈ A.support, p j = 0) :=
  ⟨fun hq => by rw [← conjMInv_conjM b h A]; exact conjMInv_eq_zero_at b h hq,
   conjM_eq_zero_at b h⟩

lemma eOp_localStar (h : ℝ) (j : ℤ) : localStar (eOp h j) = eOp h j := by
  simp only [eOp, localStar_add, localStar_smul, localStar_pauliOp, Complex.conj_ofReal]

lemma eOp_sq (h : ℝ) (j : ℤ) : localMul (eOp h j) (eOp h j) = oneOp := by
  have hc2s2 : (Real.sin (2 * h) : ℂ) ^ 2 + (Real.cos (2 * h) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (2 * h)
  have h12 : localMul (pauliOp j 1) (pauliOp j 2) = Complex.I • pauliOp j 3 := by
    simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
          pauliMulPhase, pauliMulIdx]
  have h21 : localMul (pauliOp j 2) (pauliOp j 1) = (-Complex.I) • pauliOp j 3 := by
    simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
          pauliMulPhase, pauliMulIdx]
  simp only [eOp, localMul_add_left, localMul_add_right, localMul_smul_left, localMul_smul_right,
    pauliOp_sq, h12, h21]
  ext p
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  calc (Real.sin (2 * h) : ℂ) * ((Real.sin (2 * h) : ℂ) * oneOp p +
          (Real.cos (2 * h) : ℂ) * ((-Complex.I) * pauliOp j 3 p)) +
        (Real.cos (2 * h) : ℂ) * ((Real.sin (2 * h) : ℂ) * (Complex.I * pauliOp j 3 p) +
          (Real.cos (2 * h) : ℂ) * oneOp p)
      = ((Real.sin (2 * h) : ℂ) ^ 2 + (Real.cos (2 * h) : ℂ) ^ 2) * oneOp p := by ring
    _ = oneOp p := by rw [hc2s2, one_mul]

lemma uOp_localStar (b : ℝ) (j : ℤ) : localStar (uOp b j) = uOp b j := by
  simp only [uOp, localStar_sub, localStar_smul, localStar_pauliOp, Complex.conj_ofReal]

lemma uOp_sq (b : ℝ) (j : ℤ) : localMul (uOp b j) (uOp b j) = oneOp := by
  have hc2s2 : (Real.cos (2 * b) : ℂ) ^ 2 + (Real.sin (2 * b) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (2 * b)
  have h32 : localMul (pauliOp j 3) (pauliOp j 2) = (-Complex.I) • pauliOp j 1 := by
    simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
          pauliMulPhase, pauliMulIdx]
  have h23 : localMul (pauliOp j 2) (pauliOp j 3) = Complex.I • pauliOp j 1 := by
    simp [pauliOp, localMul_single_single, pauliStringMul_pauliSite_same_site,
          pauliMulPhase, pauliMulIdx]
  simp only [uOp, localMul_sub_left, localMul_sub_right, localMul_smul_left, localMul_smul_right,
    pauliOp_sq, h32, h23]
  ext p
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  calc (Real.cos (2 * b) : ℂ) * ((Real.cos (2 * b) : ℂ) * oneOp p -
          (Real.sin (2 * b) : ℂ) * (Complex.I * pauliOp j 1 p)) -
        (Real.sin (2 * b) : ℂ) * ((Real.cos (2 * b) : ℂ) * ((-Complex.I) * pauliOp j 1 p) -
          (Real.sin (2 * b) : ℂ) * oneOp p)
      = ((Real.cos (2 * b) : ℂ) ^ 2 + (Real.sin (2 * b) : ℂ) ^ 2) * oneOp p := by ring
    _ = oneOp p := by rw [hc2s2, one_mul]

/-- Restriction (orthogonal projection) of a local operator to Pauli strings satisfying `P`. -/
noncomputable def filterOp (P : PauliStringInf → Prop) [DecidablePred P] (A : LocalOpInf) :
    LocalOpInf :=
  (A.support.filter P).sum fun p => Finsupp.single p (A p)

lemma filterOp_apply (P : PauliStringInf → Prop) [DecidablePred P] (A : LocalOpInf)
    (p : PauliStringInf) :
    filterOp P A p = if P p then A p else 0 := by
  unfold filterOp
  rw [Finsupp.finsetSum_apply]
  by_cases hp : P p
  · simp only [hp, ite_true]
    by_cases hmem : p ∈ A.support
    · rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr; simp [hr]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hp⟩) hnot
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hmem).symm
      · intro r hr
        have hrp : r ≠ p := fun h => hmem (h ▸ (Finset.mem_filter.mp hr).1)
        simp [hrp]
  · simp only [hp, ite_false]
    rw [Finset.sum_eq_zero]
    intro r hr
    have hrp : r ≠ p := fun h => hp (h ▸ (Finset.mem_filter.mp hr).2)
    simp [hrp]

lemma filterOp_add (P : PauliStringInf → Prop) [DecidablePred P] (A B : LocalOpInf) :
    filterOp P (A + B) = filterOp P A + filterOp P B := by
  ext p; simp [filterOp_apply]; split_ifs <;> simp

lemma filterOp_smul (P : PauliStringInf → Prop) [DecidablePred P] (c : ℂ) (A : LocalOpInf) :
    filterOp P (c • A) = c • filterOp P A := by
  ext p; simp [filterOp_apply]

lemma filterOp_eq_self_of_forall (P : PauliStringInf → Prop) [DecidablePred P] (A : LocalOpInf)
    (h : ∀ p ∈ A.support, P p) :
    filterOp P A = A := by
  ext p; rw [filterOp_apply]
  split_ifs with hp
  · rfl
  · by_contra hne
    exact hp (h p (Finsupp.mem_support_iff.mpr (Ne.symm hne)))

lemma filterOp_eq_zero_of_forall (P : PauliStringInf → Prop) [DecidablePred P] (A : LocalOpInf)
    (h : ∀ p ∈ A.support, ¬ P p) :
    filterOp P A = 0 := by
  ext p; rw [filterOp_apply]; simp only [Finsupp.zero_apply]
  split_ifs with hp
  · by_contra hne
    exact h p (Finsupp.mem_support_iff.mpr hne) hp
  · rfl

lemma hsNormSq_filterOp (P : PauliStringInf → Prop) [DecidablePred P] (A : LocalOpInf) :
    hsNormSq (filterOp P A) = ∑ p ∈ A.support.filter P, ‖A p‖ ^ 2 := by
  unfold hsNormSq
  have hsupp : (filterOp P A).support = A.support.filter P := by
    ext p
    simp only [Finsupp.mem_support_iff, filterOp_apply, Finset.mem_filter]
    split_ifs with hP
    · simp [hP]
    · simp [hP]
  rw [hsupp]
  apply Finset.sum_congr rfl; intro p hp
  rw [filterOp_apply, ite_eq_left (Finset.mem_filter.mp hp).2]

lemma hsNormSq_filterOp_le (P : PauliStringInf → Prop) [DecidablePred P] (A : LocalOpInf) :
    hsNormSq (filterOp P A) ≤ hsNormSq A := by
  rw [hsNormSq_filterOp, hsNormSq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)

lemma filterOp_eq_self_of_hsNormSq_eq (P : PauliStringInf → Prop) [DecidablePred P]
    (A : LocalOpInf) (h : hsNormSq (filterOp P A) = hsNormSq A) :
    filterOp P A = A := by
  have hsub_eq : A - filterOp P A = filterOp (fun p => ¬ P p) A := by
    ext p; simp only [Finsupp.sub_apply, filterOp_apply]; split_ifs <;> simp
  have hdiff : hsNormSq (A - filterOp P A) = 0 := by
    have hsplit : hsNormSq A = hsNormSq (filterOp P A) + hsNormSq (A - filterOp P A) := by
      rw [hsub_eq, hsNormSq_filterOp, hsNormSq_filterOp, hsNormSq]
      exact (Finset.sum_filter_add_sum_filter_not A.support P (fun p => ‖A p‖ ^ 2)).symm
    linarith
  exact (sub_eq_zero.mp ((hsNormSq_eq_zero_iff _).mp hdiff)).symm

lemma shiftOpInf_applySiteChannel (k : ℤ) (f : ℤ → Fin 4 → LocalOpInf)
    (hshift : ∀ j a, shiftOpInf k (f j a) = f (j + k) a) (p : PauliStringInf) :
    shiftOpInf k (applySiteChannel f p) = applySiteChannel f (shiftPauli k p) := by
  have hf_eq : ∀ (l : List ℤ),
      shiftOpInf k (l.foldl (fun acc j => localMul acc (f j (p j))) oneOp) =
        (l.map (· + k)).foldl (fun acc j => localMul acc (f j (shiftPauli k p j))) oneOp := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      simp [shiftOpInf_single, oneOp, shiftPauli_zero_op]
    | append_singleton tl j ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
        List.map_singleton]
      rw [shiftOpInf_localMul, ih, hshift]
      have hpjk : shiftPauli k p (j + k) = p j := by
        rw [shiftPauli_apply]; simp
      rw [hpjk]
  have hperm : ((p.support.sort (· ≤ ·)).map (· + k)).Perm ((shiftPauli k p).support.sort (· ≤ ·)) := by
    rw [List.perm_iff_count]
    intro x
    have hnd1 : ((p.support.sort (· ≤ ·)).map (· + k)).Nodup :=
      (p.support.sort_nodup _).map (fun _ _ h => by omega)
    have hnd2 : ((shiftPauli k p).support.sort (· ≤ ·)).Nodup :=
      (shiftPauli k p).support.sort_nodup _
    by_cases hx : x ∈ (shiftPauli k p).support.sort (· ≤ ·)
    · have hx1 : x ∈ (p.support.sort (· ≤ ·)).map (· + k) := by
        rw [List.mem_map]
        rw [Finset.mem_sort, shiftPauli_support, Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, (Finset.mem_sort _).mpr hy, rfl⟩
      rw [List.count_eq_one_of_mem hnd1 hx1, List.count_eq_one_of_mem hnd2 hx]
    · have hx1 : x ∉ (p.support.sort (· ≤ ·)).map (· + k) := by
        intro hmem; apply hx
        rw [List.mem_map] at hmem
        obtain ⟨y, hy, rfl⟩ := hmem
        rw [Finset.mem_sort, shiftPauli_support, Finset.mem_image]
        exact ⟨y, (Finset.mem_sort _).mp hy, rfl⟩
      rw [List.count_eq_zero.mpr hx1, List.count_eq_zero.mpr hx]
  have hsort : (p.support.sort (· ≤ ·)).map (· + k) = (shiftPauli k p).support.sort (· ≤ ·) :=
    hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
      ((p.support.pairwise_sort (· ≤ ·)).map (· + k) (fun _ _ h => by omega))
      ((shiftPauli k p).support.pairwise_sort (· ≤ ·))
  unfold applySiteChannel
  change shiftOpInf k ((p.support.sort (· ≤ ·)).foldl (fun acc j => localMul acc (f j (p j))) oneOp) =
    ((shiftPauli k p).support.sort (· ≤ ·)).foldl (fun acc j => localMul acc (f j (shiftPauli k p j))) oneOp
  rw [hf_eq, hsort]

lemma shiftOpInf_neg (k : ℤ) (A : LocalOpInf) :
    shiftOpInf k (-A) = -shiftOpInf k A := by
  have := shiftOpInf_smul k (-1) A
  simpa using this

lemma shiftOpInf_conjK (k : ℤ) (b : ℝ) (A : LocalOpInf) :
    shiftOpInf k (conjK b A) = conjK b (shiftOpInf k A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [shiftOpInf_zero, conjK_zero]
  | add x y hx hy => simp [shiftOpInf_add, conjK_add, hx, hy]
  | single p c =>
    rw [conjK, siteChannelOp_single, shiftOpInf_smul, shiftOpInf_single, siteChannelOp_single]
    congr 1
    apply shiftOpInf_applySiteChannel
    intro j a
    fin_cases a <;>
      simp [conjKbSite, shiftOpInf_add, shiftOpInf_neg, shiftOpInf_single, shiftPauli_zero_op, shiftPauli_pauliSite]

lemma shiftOpInf_conjF (k : ℤ) (h : ℝ) (A : LocalOpInf) :
    shiftOpInf k (conjF h A) = conjF h (shiftOpInf k A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [shiftOpInf_zero, conjF_zero]
  | add x y hx hy => simp [shiftOpInf_add, conjF_add, hx, hy]
  | single p c =>
    rw [conjF, siteChannelOp_single, shiftOpInf_smul, shiftOpInf_single, siteChannelOp_single]
    congr 1
    apply shiftOpInf_applySiteChannel
    intro j a
    fin_cases a <;>
      simp [conjFhSite, shiftOpInf_add, shiftOpInf_neg, shiftOpInf_single, shiftPauli_zero_op, shiftPauli_pauliSite]

lemma shiftOpInf_conjM (k : ℤ) (b h : ℝ) (A : LocalOpInf) :
    shiftOpInf k (conjM b h A) = conjM b h (shiftOpInf k A) := by
  simp only [conjM, shiftOpInf_conjF, shiftOpInf_conjK]

lemma shiftOpInf_alphaOp (k : ℤ) (b h : ℝ) (A : LocalOpInf) :
    shiftOpInf k (alphaOp b h A) = alphaOp b h (shiftOpInf k A) := by
  simp only [alphaOp, ← conjD_shiftOpInf, shiftOpInf_conjM]

/-! ### Section 9: Lemma `lem_glider` (No gliders) -/


end AlphaOp
end StrongETHCircuits.NoLocalCons
