import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part07

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
/-! ### Section 11: Infinite-Chain Theorem (`thm_nointeg_inf`) -/

section ThmNoIntegInf

open scoped Classical in
/-- Canonical representative of a nonzero Pauli string shifted so its leftmost site is `0`. -/
noncomputable def normPauli (p : PauliStringInf) : PauliStringInf :=
  if h : p.support.Nonempty then shiftPauli (-(p.support.min' h)) p else 0

lemma normPauli_zero : normPauli 0 = 0 := by
  simp [normPauli]

lemma normPauli_eq_zero_iff (p : PauliStringInf) : normPauli p = 0 ↔ p = 0 := by
  unfold normPauli
  split_ifs with h
  · rw [shiftPauli_eq_zero_iff]
  · simp [Finsupp.support_nonempty_iff] at h; exact ⟨fun _ => h, fun _ => rfl⟩

lemma normPauli_shiftPauli (k : ℤ) (p : PauliStringInf) :
    normPauli (shiftPauli k p) = normPauli p := by
  unfold normPauli
  by_cases hp : p.support.Nonempty
  · have hsp : (shiftPauli k p).support.Nonempty := by
      obtain ⟨j, hj⟩ := hp
      exact ⟨j + k, by rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ hj⟩
    rw [dite_eq_left hsp, dite_eq_left hp]
    have hmin : (shiftPauli k p).support.min' hsp = p.support.min' hp + k := by
      apply le_antisymm
      · apply Finset.min'_le
        rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ (Finset.min'_mem p.support hp)
      · apply Finset.le_min'
        intro j hj
        rw [shiftPauli_support] at hj
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
        have := Finset.min'_le p.support m hm
        omega
    rw [hmin, shiftPauli_add]
    congr 1; omega
  · have h0 : p = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hp)
    subst h0; simp [shiftPauli_zero_op]

lemma normPauli_min' {p : PauliStringInf} (hp : p.support.Nonempty) :
    ∃ h : (normPauli p).support.Nonempty, (normPauli p).support.min' h = 0 := by
  have hne : (normPauli p).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; exact Finsupp.support_nonempty_iff.mp hp ((normPauli_eq_zero_iff p).mp h0)
  refine ⟨hne, ?_⟩
  have heq : normPauli p = shiftPauli (-(p.support.min' hp)) p := by simp [normPauli, hp]
  apply le_antisymm
  · apply Finset.min'_le
    rw [heq, shiftPauli_support]
    exact Finset.mem_image.mpr ⟨p.support.min' hp, Finset.min'_mem p.support hp, by omega⟩
  · apply Finset.le_min'
    intro j hj
    rw [heq, shiftPauli_support] at hj
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    have := Finset.min'_le p.support m hm
    omega

lemma normPauli_idem (p : PauliStringInf) : normPauli (normPauli p) = normPauli p := by
  by_cases hp : p.support.Nonempty
  · obtain ⟨hm, hm0⟩ := normPauli_min' hp
    rw [normPauli.eq_def, dite_eq_left hm, hm0, neg_zero, shiftPauli_zero]
  · have h0 : p = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hp)
    subst h0; simp [normPauli_zero]

lemma normPauli_pauliRange (p : PauliStringInf) :
    pauliRange (normPauli p) = pauliRange p := by
  unfold normPauli
  split_ifs with hp
  · exact shiftPauli_pauliRange _ p
  · have h0 : p = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hp)
    subst h0; rfl

lemma exists_shift_eq_iff_normPauli_eq {r p : PauliStringInf} (hr : r ≠ 0) (hp : p ≠ 0) :
    (∃ k : ℤ, shiftPauli k r = p) ↔ normPauli r = normPauli p := by
  constructor
  · rintro ⟨k, rfl⟩; exact (normPauli_shiftPauli k r).symm
  · intro heq
    have hrn : r.support.Nonempty := Finsupp.support_nonempty_iff.mpr hr
    have hpn : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp
    simp only [normPauli, hrn, hpn, dite_eq_left] at heq
    refine ⟨p.support.min' hpn - r.support.min' hrn, ?_⟩
    have := congrArg (shiftPauli (p.support.min' hpn)) heq
    simpa only [shiftPauli_add, add_neg_cancel, shiftPauli_zero, sub_eq_add_neg, add_comm] using this

lemma transInvCoeff_apply_eq_sum (q : LocalOpInf) (p : PauliStringInf) (hp : p ≠ 0) :
    transInvCoeff q p = ∑ r ∈ q.support.filter (fun r => normPauli r = normPauli p), q r := by
  unfold transInvCoeff
  rw [Finsupp.sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hrz : r = 0
  · subst hrz
    have h1 : ¬ ∃ k : ℤ, shiftPauli k 0 = p := by
      rintro ⟨k, hk⟩; rw [shiftPauli_zero_op] at hk; exact hp hk.symm
    have h2 : normPauli 0 ≠ normPauli p := by
      rw [normPauli_zero]; intro h; exact hp ((normPauli_eq_zero_iff p).mp h.symm)
    simp [h1, h2]
  · have hiff := exists_shift_eq_iff_normPauli_eq hrz hp
    simp [hiff]

lemma transInvCoeff_zero_eq (q : LocalOpInf) : transInvCoeff q 0 = q 0 := by
  unfold transInvCoeff
  rw [Finsupp.sum]
  by_cases h0 : (0 : PauliStringInf) ∈ q.support
  · rw [Finset.sum_eq_single (0 : PauliStringInf)]
    · simp [shiftPauli_zero_op]
    · intro r _ hr
      have : ¬ ∃ k : ℤ, shiftPauli k r = 0 := by
        rintro ⟨k, hk⟩; exact hr ((shiftPauli_eq_zero_iff k r).mp hk)
      simp [this]
    · intro habs; exact absurd h0 habs
  · rw [Finsupp.notMem_support_iff.mp h0]
    apply Finset.sum_eq_zero
    intro r hr
    have hr0 : r ≠ 0 := fun h => h0 (h ▸ hr)
    have : ¬ ∃ k : ℤ, shiftPauli k r = 0 := by
      rintro ⟨k, hk⟩; exact hr0 ((shiftPauli_eq_zero_iff k r).mp hk)
    simp [this]

lemma transInvCoeff_shiftPauli (q : LocalOpInf) (k : ℤ) (p : PauliStringInf) :
    transInvCoeff q (shiftPauli k p) = transInvCoeff q p := by
  by_cases hp : p = 0
  · subst hp; simp [shiftPauli_zero_op]
  · have hsp : shiftPauli k p ≠ 0 := fun h => hp ((shiftPauli_eq_zero_iff k p).mp h)
    rw [transInvCoeff_apply_eq_sum q _ hsp, transInvCoeff_apply_eq_sum q _ hp, normPauli_shiftPauli]

lemma transInvCoeff_shiftOpInf (q : LocalOpInf) (k : ℤ) (p : PauliStringInf) :
    transInvCoeff (shiftOpInf k q) p = transInvCoeff q p := by
  induction q using Finsupp.induction_linear with
  | zero => simp [transInvCoeff, shiftOpInf_zero]
  | add A B ihA ihB =>
    unfold transInvCoeff at ihA ihB ⊢
    rw [shiftOpInf_add, Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; split_ifs <;> simp),
        Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; split_ifs <;> simp), ihA, ihB]
  | single r c =>
    unfold transInvCoeff
    rw [shiftOpInf_single, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have hiff : (∃ m : ℤ, shiftPauli m (shiftPauli k r) = p) ↔ (∃ m : ℤ, shiftPauli m r = p) := by
      constructor
      · rintro ⟨m, hm⟩; rw [shiftPauli_add] at hm; exact ⟨m + k, hm⟩
      · rintro ⟨m, hm⟩; exact ⟨m - k, by rw [shiftPauli_add]; convert hm using 2; omega⟩
    by_cases h : ∃ m : ℤ, shiftPauli m r = p
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hm => h (hiff.mp hm)), ite_eq_right h]

lemma transInvCoeff_add (A B : LocalOpInf) (p : PauliStringInf) :
    transInvCoeff (A + B) p = transInvCoeff A p + transInvCoeff B p := by
  unfold transInvCoeff
  exact Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; split_ifs <;> simp)

lemma transInvCoeff_smul (c : ℂ) (A : LocalOpInf) (p : PauliStringInf) :
    transInvCoeff (c • A) p = c * transInvCoeff A p := by
  unfold transInvCoeff
  rw [Finsupp.sum_smul_index' (by intro _; simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _; split_ifs <;> simp

/-- Canonical representative of the translation-invariant sum `∑_j S^j(q)` where every nonzero
term has `min' = 0`. -/
noncomputable def canonRep (q : LocalOpInf) : LocalOpInf :=
  q.sum fun p c => if p = 0 then 0 else Finsupp.single (normPauli p) c

lemma canonRep_apply (q : LocalOpInf) (p : PauliStringInf) :
    canonRep q p =
      if p = 0 then 0
      else if normPauli p = p then transInvCoeff q p
      else 0 := by
  unfold canonRep
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  split_ifs with hp hn
  · apply Finset.sum_eq_zero; intro r _
    split_ifs with hr
    · simp
    · rw [Finsupp.single_apply, ite_eq_right]
      intro h; rw [hp] at h; exact hr ((normPauli_eq_zero_iff r).mp h)
  · rw [transInvCoeff_apply_eq_sum q p hp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r = 0
    · subst hr
      have h0ne : normPauli 0 ≠ normPauli p := by
        rw [normPauli_zero]; intro h; exact hp ((normPauli_eq_zero_iff p).mp h.symm)
      simp [h0ne]
    · simp only [hr, ↓reduceIte, Finsupp.single_apply, hn]
  · apply Finset.sum_eq_zero; intro r _
    split_ifs with hr
    · simp
    · rw [Finsupp.single_apply, ite_eq_right]
      intro h; apply hn
      rw [← h, normPauli_idem]

lemma canonRep_zero_coeff (q : LocalOpInf) : canonRep q 0 = 0 := by
  simp [canonRep_apply]

lemma canonRep_mem_support_min' {q : LocalOpInf} {p : PauliStringInf}
    (hp : p ∈ (canonRep q).support) :
    ∃ h : p.support.Nonempty, p.support.min' h = 0 := by
  have hne := Finsupp.mem_support_iff.mp hp
  rw [canonRep_apply] at hne
  split_ifs at hne with h0 hn
  · exact absurd rfl hne
  · have hpn : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr h0
    obtain ⟨hm, hm0⟩ := normPauli_min' hpn
    have heq_min : p.support.min' hpn = (normPauli p).support.min' hm := by
      congr 1; exact congrArg Finsupp.support hn.symm
    exact ⟨hpn, by rw [heq_min, hm0]⟩
  · exact absurd rfl hne

lemma canonRep_range_le {q : LocalOpInf} {W : ℕ}
    (hW : ∀ p ∈ q.support, pauliRange p ≤ W) :
    ∀ p ∈ (canonRep q).support, pauliRange p ≤ W := by
  intro p hp
  have hne := Finsupp.mem_support_iff.mp hp
  rw [canonRep_apply] at hne
  split_ifs at hne with h0 hn
  · exact absurd rfl hne
  · rw [transInvCoeff_apply_eq_sum q p h0] at hne
    have hsum_ne : (q.support.filter (fun r => normPauli r = normPauli p)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hne
      exact hne rfl
    obtain ⟨r, hr⟩ := hsum_ne
    have ⟨hrq, hrn⟩ := Finset.mem_filter.mp hr
    have := hW r hrq
    rw [← normPauli_pauliRange r, hrn, normPauli_pauliRange] at this
    exact this
  · exact absurd rfl hne

lemma transInvCoeff_canonRep (q : LocalOpInf) (hq0 : q 0 = 0) (p : PauliStringInf) :
    transInvCoeff (canonRep q) p = transInvCoeff q p := by
  by_cases hp : p = 0
  · subst hp; rw [transInvCoeff_zero_eq, transInvCoeff_zero_eq, canonRep_zero_coeff, hq0]
  · rw [transInvCoeff_apply_eq_sum (canonRep q) p hp]
    have hnp_ne : normPauli p ≠ 0 := fun h => hp ((normPauli_eq_zero_iff p).mp h)
    have hsub : (canonRep q).support.filter (fun r => normPauli r = normPauli p) ⊆ {normPauli p} := by
      intro r hr
      have ⟨hrm, hrn⟩ := Finset.mem_filter.mp hr
      have hne := Finsupp.mem_support_iff.mp hrm
      rw [canonRep_apply] at hne
      split_ifs at hne with h0 hri
      · exact absurd rfl hne
      · simp only [Finset.mem_singleton]
        rw [← hri, hrn]
      · exact absurd rfl hne
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_singleton, canonRep_apply]
      simp only [hnp_ne, ↓reduceIte, normPauli_idem]
      rw [transInvCoeff_apply_eq_sum q (normPauli p) hnp_ne, normPauli_idem,
          transInvCoeff_apply_eq_sum q p hp]
    · intro r hr hrnot
      rw [Finset.mem_singleton] at hr
      subst hr
      by_contra hne0
      exact hrnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne0, normPauli_idem p⟩)

lemma transInvCoeff_alphaOp_canonRep (b h : ℝ) (q : LocalOpInf) (hq0 : q 0 = 0)
    (p : PauliStringInf) :
    transInvCoeff (alphaOp b h (canonRep q)) p = transInvCoeff (alphaOp b h q) p := by
  have hlin : ∀ (Y : LocalOpInf),
      transInvCoeff (alphaOp b h Y) p =
        ∑ r ∈ Y.support, Y r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p := by
    intro Y
    induction Y using Finsupp.induction_linear with
    | zero => simp [alphaOp_zero, transInvCoeff]
    | add A B ihA ihB =>
      rw [alphaOp_add, transInvCoeff_add, ihA, ihB]
      have hsum_A : ∑ r ∈ A.support, A r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p =
          ∑ r ∈ A.support ∪ B.support, A r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p :=
        Finset.sum_subset Finset.subset_union_left (fun r _ hr => by simp [Finsupp.notMem_support_iff.mp hr])
      have hsum_B : ∑ r ∈ B.support, B r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p =
          ∑ r ∈ A.support ∪ B.support, B r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p :=
        Finset.sum_subset Finset.subset_union_right (fun r _ hr => by simp [Finsupp.notMem_support_iff.mp hr])
      have hsum_AB : ∑ r ∈ (A + B).support, (A + B) r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p =
          ∑ r ∈ A.support ∪ B.support, (A + B) r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p :=
        Finset.sum_subset Finsupp.support_add (fun r _ hr => by simp [Finsupp.notMem_support_iff.mp hr])
      rw [hsum_A, hsum_B, hsum_AB, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _; simp [Finsupp.add_apply, add_mul]
    | single r c =>
      by_cases hc : c = 0
      · subst hc; simp [alphaOp_zero, transInvCoeff]
      · rw [Finsupp.support_single r hc, Finset.sum_singleton, Finsupp.single_eq_same,
            show Finsupp.single r c = c • Finsupp.single r 1 by simp,
            alphaOp_smul, transInvCoeff_smul]
  rw [hlin (canonRep q), hlin q]
  have hshift_single : ∀ (r : PauliStringInf), r ≠ 0 →
      transInvCoeff (alphaOp b h (Finsupp.single (normPauli r) 1)) p =
      transInvCoeff (alphaOp b h (Finsupp.single r 1)) p := fun r hr => by
    have hrn : r.support.Nonempty := Finsupp.support_nonempty_iff.mpr hr
    have heq : Finsupp.single (normPauli r) (1 : ℂ) =
        shiftOpInf (-(r.support.min' hrn)) (Finsupp.single r 1) := by
      simp [normPauli, hrn, shiftOpInf_single]
    rw [heq, ← shiftOpInf_alphaOp, transInvCoeff_shiftOpInf]
  calc ∑ r ∈ (canonRep q).support, (canonRep q) r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p
      = ∑ r ∈ (q.support.image normPauli),
          transInvCoeff q r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p := by
        apply Finset.sum_bij_ne_zero (fun r _ _ => r)
        · intro r hr _
          have hrm := Finsupp.mem_support_iff.mp hr
          rw [canonRep_apply] at hrm
          split_ifs at hrm with h0 hri
          · exact absurd rfl hrm
          · rw [transInvCoeff_apply_eq_sum q r h0] at hrm
            have hne_f : (q.support.filter (fun s => normPauli s = normPauli r)).Nonempty := by
              by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hrm; exact hrm rfl
            obtain ⟨s, hs⟩ := hne_f
            have ⟨hsX, hsn⟩ := Finset.mem_filter.mp hs
            exact Finset.mem_image.mpr ⟨s, hsX, by rw [hsn, hri]⟩
          · exact absurd rfl hrm
        · intro _ _ _ _ _ _ h; exact h
        · intro r hr hne
          obtain ⟨s, hsX, rfl⟩ := Finset.mem_image.mp hr
          have hs0 : s ≠ 0 := fun h0 => Finsupp.mem_support_iff.mp (h0 ▸ hsX) hq0
          have hns0 : normPauli s ≠ 0 := fun h => hs0 ((normPauli_eq_zero_iff s).mp h)
          have hval : canonRep q (normPauli s) = transInvCoeff q (normPauli s) := by
            simp [canonRep_apply, hns0, normPauli_idem]
          refine ⟨normPauli s, Finsupp.mem_support_iff.mpr (by rw [hval]; intro h; simp [h] at hne),
            by rwa [hval], rfl⟩
        · intro r hr _
          have hrm := Finsupp.mem_support_iff.mp hr
          rw [canonRep_apply] at hrm
          split_ifs at hrm with h0 hri
          · exact absurd rfl hrm
          · rw [canonRep_apply]; simp [h0, hri]
          · exact absurd rfl hrm
    _ = ∑ r ∈ q.support, q r * transInvCoeff (alphaOp b h (Finsupp.single r 1)) p := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := normPauli) (t := q.support.image normPauli)
              (fun r hr => Finset.mem_image_of_mem normPauli hr)]
        apply Finset.sum_congr rfl
        intro u hu
        obtain ⟨s, hsX, rfl⟩ := Finset.mem_image.mp hu
        have hs0 : s ≠ 0 := fun h0 => Finsupp.mem_support_iff.mp (h0 ▸ hsX) hq0
        have hns0 : normPauli s ≠ 0 := fun h => hs0 ((normPauli_eq_zero_iff s).mp h)
        rw [transInvCoeff_apply_eq_sum q (normPauli s) hns0, normPauli_idem, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r hr
        have ⟨hrX, hrn⟩ := Finset.mem_filter.mp hr
        have hr0 : r ≠ 0 := fun h0 => Finsupp.mem_support_iff.mp (h0 ▸ hrX) hq0
        rw [← hrn, hshift_single r hr0]

lemma single_eq_pauliOp_mul_erase (q : PauliStringInf) (c : ℂ) (a : ℤ) :
    Finsupp.single q c = localMul (pauliOp a (q a)) (Finsupp.single (q.erase a) c) := by
  simp only [pauliOp, localMul_single_single]
  have hmul : pauliStringMul (pauliSite a (q a)) (q.erase a) = (1, q) := by
    apply Prod.ext
    · rw [pauliStringMul_pauliSite_left]
      simp [Finsupp.erase_same, pauliMulPhase]
    · ext k; simp only [pauliStringMul_snd_apply]
      by_cases hka : k = a
      · subst hka; simp [pauliSite_apply_same, Finsupp.erase_same, pauliMulIdx_zero_right]
      · simp [pauliSite_apply_ne hka, Finsupp.erase_ne hka, pauliMulIdx_zero_left]
  rw [hmul]; simp

lemma conjM_site_mem_support_eq_support (b h : ℝ) (j : ℤ) {a : Fin 4} {r : PauliStringInf}
    (hr : r ∈ (conjM b h (pauliOp j a)).support) :
    r.support = (pauliSite j a).support := by
  rcases ne_or_eq a 0 with ha | rfl
  · have hsup : (pauliSite j a).support = {j} := by
      ext k; simp [pauliSite, ha]
    rw [hsup]
    have hsub : ∀ k, r k ≠ 0 → k = j := fun k hk => by
      have := conjM_supportInInterval b h (pauliOp_supportInInterval j a) r hr k hk
      omega
    have hr_ne : r ≠ 0 := fun h0 => by
      have h0coeff : conjM b h (pauliOp j a) 0 = 0 := by
        rw [conjM_zero_coeff]; simp [pauliOp, Finsupp.single_apply]
        intro heq
        have := congrArg (fun f => f j) heq
        simp [pauliSite_apply_same, ha] at this
      exact Finsupp.mem_support_iff.mp hr (by rw [h0, h0coeff])
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hr_ne
    have hkj : k = j := hsub k (Finsupp.mem_support_iff.mp hk)
    subst hkj
    ext m; constructor
    · intro hm; simp [hsub m (Finsupp.mem_support_iff.mp hm)]
    · intro hm; simp only [Finset.mem_singleton] at hm; rwa [hm]
  · have : conjM b h (pauliOp j 0) = oneOp := by
      rw [show pauliOp j 0 = oneOp by simp [pauliOp, pauliSite, oneOp], conjM_one]
    rw [this] at hr
    have hr0 : r = 0 := by simpa [oneOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hr
    subst hr0; simp [pauliSite]

lemma conjM_single_not_mem_zero (b h : ℝ) (c : ℂ) (j : ℤ) (S : Finset ℤ) :
    ∀ (q : PauliStringInf), j ∉ S → q.support ⊆ S →
      ∀ t ∈ (conjM b h (Finsupp.single q c)).support, t j = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro q _ hq t ht
    have hq0 : q = 0 := by
      ext k; by_contra hk
      exact Finset.notMem_empty k (hq (Finsupp.mem_support_iff.mpr (by intro h0; exact hk (by simp [h0]))))
    subst hq0
    have : conjM b h (Finsupp.single 0 c) = c • oneOp := by
      rw [show Finsupp.single (0 : PauliStringInf) c = c • oneOp by simp [oneOp], conjM_smul, conjM_one]
    rw [this] at ht
    have ht0 : t = 0 := (by simpa [oneOp, Finsupp.mem_support_iff, Finsupp.single_apply] using ht : 0 = t ∧ c ≠ 0).1.symm
    subst ht0; rfl
  | @insert a S' ha ih =>
    intro q hjS hq t ht
    have hja : j ≠ a := fun heq => hjS (heq ▸ Finset.mem_insert_self a S')
    have hjS' : j ∉ S' := fun hmem => hjS (Finset.mem_insert_of_mem hmem)
    have hq'_sub : (q.erase a).support ⊆ S' := by
      intro k hk
      rw [Finsupp.support_erase] at hk
      exact (Finset.mem_insert.mp (hq (Finset.mem_erase.mp hk).2)).resolve_left (Finset.mem_erase.mp hk).1
    rw [single_eq_pauliOp_mul_erase q c a, conjM_localMul] at ht
    obtain ⟨u, hu, v, hv, heq_t⟩ := localMul_mem_support ht
    have hu_j : u j = 0 := by
      by_contra h0
      have := conjM_supportInInterval b h (pauliOp_supportInInterval a (q a)) u hu j h0
      omega
    have hv_j : v j = 0 := ih (q.erase a) hjS' hq'_sub v hv
    have := congrArg (fun f => f j) heq_t
    rw [this, pauliStringMul_snd_apply, hu_j, hv_j]; rfl

lemma conjM_single_mem_support_eq_support (b h : ℝ) (p : PauliStringInf) (c : ℂ) {r : PauliStringInf}
    (hr : r ∈ (conjM b h (Finsupp.single p c)).support) :
    r.support = p.support := by
  apply Finset.Subset.antisymm
  · intro j hj
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hj (conjM_single_not_mem_zero b h c j p.support p hnot (Finset.Subset.refl _) r hr)
  · intro j hjp
    by_contra hjr
    have hrj : r j = 0 := Finsupp.notMem_support_iff.mp hjr
    have hpj : p j ≠ 0 := Finsupp.mem_support_iff.mp hjp
    rw [single_eq_pauliOp_mul_erase p c j, conjM_localMul] at hr
    obtain ⟨u, hu, v, hv, heq_r⟩ := localMul_mem_support hr
    have hv_j : v j = 0 :=
      conjM_single_not_mem_zero b h c j (p.support.erase j) (p.erase j) (Finset.notMem_erase j _)
        (fun k hk => by rw [Finsupp.support_erase] at hk; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp hk).2⟩)
        v hv
    have hu_sup := conjM_site_mem_support_eq_support b h j hu
    have hu_j : u j ≠ 0 := Finsupp.mem_support_iff.mp (by rw [hu_sup]; exact Finsupp.mem_support_iff.mpr (by simp [pauliSite_apply_same, hpj]))
    have := congrArg (fun f => f j) heq_r
    rw [this, pauliStringMul_snd_apply, hv_j, pauliMulIdx_zero_right] at hrj
    exact hu_j hrj


/-- Spatial reflection of a Pauli string about `k`: sends site `j` to `k - j`. -/
noncomputable def reflectPauli (k : ℤ) (p : PauliStringInf) : PauliStringInf :=
  Finsupp.equivMapDomain (Equiv.subLeft k) p

lemma reflectPauli_apply (k : ℤ) (p : PauliStringInf) (j : ℤ) :
    reflectPauli k p j = p (k - j) := by
  unfold reflectPauli
  rw [Finsupp.equivMapDomain_apply]
  simp [Equiv.subLeft]; congr 1; omega

lemma reflectPauli_invol (k : ℤ) (p : PauliStringInf) :
    reflectPauli k (reflectPauli k p) = p := by
  ext j; simp [reflectPauli_apply]

lemma reflectPauli_zero (k : ℤ) : reflectPauli k 0 = 0 := by
  ext j; simp [reflectPauli_apply]

lemma reflectPauli_pauliSite (k j : ℤ) (a : Fin 4) :
    reflectPauli k (pauliSite j a) = pauliSite (k - j) a := by
  ext m; rw [reflectPauli_apply]
  by_cases hm : m = k - j
  · subst hm; simp [pauliSite_apply_same]
  · simp [pauliSite_apply_ne hm, pauliSite_apply_ne (by omega : k - m ≠ j)]

lemma reflectPauli_shiftPauli (k s : ℤ) (p : PauliStringInf) :
    reflectPauli k (shiftPauli s p) = shiftPauli (-s) (reflectPauli k p) := by
  ext j; simp only [reflectPauli_apply, shiftPauli_apply]
  rw [show k - (j - -s) = k - j - s by omega]

lemma reflectPauli_pauliStringMul (k : ℤ) (p q : PauliStringInf) :
    pauliStringMul (reflectPauli k p) (reflectPauli k q) =
      ((pauliStringMul p q).1, reflectPauli k (pauliStringMul p q).2) := by
  apply Prod.ext
  · unfold pauliStringMul; dsimp only
    let S := p.support ∪ q.support
    have hsub1 : (reflectPauli k p).support ∪ (reflectPauli k q).support = S.image (fun j => k - j) := by
      ext j; simp only [Finset.mem_union, Finsupp.mem_support_iff, reflectPauli_apply, Finset.mem_image, S]
      constructor
      · intro h; exact ⟨k - j, h, by omega⟩
      · rintro ⟨m, hm, rfl⟩; simpa using hm
    rw [hsub1]
    exact Finset.prod_image (fun a _ b _ h => by omega) |>.trans
      (Finset.prod_congr rfl fun j _ => by simp [reflectPauli_apply])
  · ext j; simp [pauliStringMul_snd_apply, reflectPauli_apply]

lemma reflectPauli_support (k : ℤ) (p : PauliStringInf) :
    (reflectPauli k p).support = p.support.image (fun j => k - j) := by
  ext j; simp only [Finsupp.mem_support_iff, reflectPauli_apply, Finset.mem_image]
  constructor
  · intro h; exact ⟨k - j, h, by omega⟩
  · rintro ⟨m, hm, rfl⟩; simpa using hm

lemma reflectPauli_pauliRange (k : ℤ) (p : PauliStringInf) :
    pauliRange (reflectPauli k p) = pauliRange p := by
  unfold pauliRange
  by_cases hp : p.support.Nonempty
  · have hrp : (reflectPauli k p).support.Nonempty := by
      rw [reflectPauli_support]; exact hp.image _
    rw [dite_eq_left hrp, dite_eq_left hp]
    have hmax : (reflectPauli k p).support.max' hrp = k - p.support.min' hp := by
      apply le_antisymm
      · apply Finset.max'_le; intro j hj; rw [reflectPauli_support] at hj
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
        have := Finset.min'_le p.support m hm; omega
      · apply Finset.le_max'; rw [reflectPauli_support]
        exact Finset.mem_image_of_mem _ (Finset.min'_mem p.support hp)
    have hmin : (reflectPauli k p).support.min' hrp = k - p.support.max' hp := by
      apply le_antisymm
      · apply Finset.min'_le; rw [reflectPauli_support]
        exact Finset.mem_image_of_mem _ (Finset.max'_mem p.support hp)
      · apply Finset.le_min'; intro j hj; rw [reflectPauli_support] at hj
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
        have := Finset.le_max' p.support m hm; omega
    rw [hmax, hmin]; congr 1; omega
  · have h0 : p = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hp)
    subst h0; simp [reflectPauli_zero]

/-- Spatial reflection of a local operator about `k`. -/
noncomputable def reflectOp (k : ℤ) (A : LocalOpInf) : LocalOpInf :=
  A.sum fun p c => Finsupp.single (reflectPauli k p) c

lemma reflectOp_single (k : ℤ) (p : PauliStringInf) (c : ℂ) :
    reflectOp k (Finsupp.single p c) = Finsupp.single (reflectPauli k p) c := by
  unfold reflectOp; exact Finsupp.sum_single_index (by simp)

lemma reflectOp_zero (k : ℤ) : reflectOp k 0 = 0 := by simp [reflectOp]

lemma reflectOp_add (k : ℤ) (A B : LocalOpInf) :
    reflectOp k (A + B) = reflectOp k A + reflectOp k B := by
  unfold reflectOp
  exact Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; simp)

lemma reflectOp_smul (k : ℤ) (c : ℂ) (A : LocalOpInf) :
    reflectOp k (c • A) = c • reflectOp k A := by
  unfold reflectOp
  rw [Finsupp.sum_smul_index' (by intro _; simp), Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro p _; simp

lemma reflectOp_neg (k : ℤ) (A : LocalOpInf) :
    reflectOp k (-A) = -reflectOp k A := by
  rw [show -A = (-1 : ℂ) • A by simp, reflectOp_smul, neg_one_smul]

lemma reflectOp_sub (k : ℤ) (A B : LocalOpInf) :
    reflectOp k (A - B) = reflectOp k A - reflectOp k B := by
  rw [sub_eq_add_neg, reflectOp_add, reflectOp_neg, sub_eq_add_neg]

lemma reflectOp_apply (k : ℤ) (A : LocalOpInf) (p : PauliStringInf) :
    reflectOp k A p = A (reflectPauli k p) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [reflectOp_zero]
  | add X Y ihX ihY => simp [reflectOp_add, ihX, ihY]
  | single r c =>
    rw [reflectOp_single, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : reflectPauli k r = p ↔ r = reflectPauli k p :=
      ⟨fun h => by rw [← h, reflectPauli_invol], fun h => by rw [h, reflectPauli_invol]⟩
    simp [hiff]

lemma reflectOp_invol (k : ℤ) (A : LocalOpInf) : reflectOp k (reflectOp k A) = A := by
  ext p; simp [reflectOp_apply, reflectPauli_invol]

lemma reflectOp_pauliOp (k j : ℤ) (a : Fin 4) :
    reflectOp k (pauliOp j a) = pauliOp (k - j) a := by
  simp [pauliOp, reflectOp_single, reflectPauli_pauliSite]

lemma reflectOp_localMul (k : ℤ) (A B : LocalOpInf) :
    reflectOp k (localMul A B) = localMul (reflectOp k A) (reflectOp k B) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [localMul_zero_left, reflectOp_zero]
  | add X Y ihX ihY => simp [localMul_add_left, reflectOp_add, ihX, ihY]
  | single p c =>
    induction B using Finsupp.induction_linear with
    | zero => simp [localMul_zero_right, reflectOp_zero]
    | add X Y ihX ihY => simp [localMul_add_right, reflectOp_add, ihX, ihY]
    | single q d =>
      simp only [localMul_single_single, reflectOp_single, reflectPauli_pauliStringMul]

lemma reflectOp_uOp (k j : ℤ) (b : ℝ) : reflectOp k (uOp b j) = uOp b (k - j) := by
  simp [uOp, reflectOp_sub, reflectOp_smul, reflectOp_pauliOp]

lemma reflectOp_eOp (k j : ℤ) (h : ℝ) : reflectOp k (eOp h j) = eOp h (k - j) := by
  simp [eOp, reflectOp_add, reflectOp_smul, reflectOp_pauliOp]

lemma reflectOp_shiftOpInf (k s : ℤ) (A : LocalOpInf) :
    reflectOp k (shiftOpInf s A) = shiftOpInf (-s) (reflectOp k A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [shiftOpInf_zero, reflectOp_zero]
  | add X Y ihX ihY => simp [shiftOpInf_add, reflectOp_add, ihX, ihY]
  | single p c => simp [shiftOpInf_single, reflectOp_single, reflectPauli_shiftPauli]

lemma conjDBond_reflectPauli (k j : ℤ) (p : PauliStringInf) :
    conjDBond (k - j - 1) (reflectPauli k p) =
      ((conjDBond j p).1, reflectPauli k (conjDBond j p).2) := by
  have h0 : k - (k - j - 1) = j + 1 := by omega
  have h1 : k - (k - j - 1 + 1) = j := by omega
  apply Prod.ext
  · rw [conjDBond_fst_eq, conjDBond_fst_eq]
    simp only [reflectPauli_apply, h0, h1]
    generalize p j = a; generalize p (j + 1) = b
    fin_cases a <;> fin_cases b <;> simp [isInPlane, pauliMulPhase]
  · ext m
    apply congrArg Fin.val
    change (conjDBond (k - j - 1) (reflectPauli k p)).2 m = reflectPauli k (conjDBond j p).2 m
    rw [conjDBond_snd_apply, reflectPauli_apply (p := (conjDBond j p).2), conjDBond_snd_apply]
    simp only [reflectPauli_apply, h0, h1]
    have hxor : (isInPlane (p (j + 1)) != isInPlane (p j)) =
        (isInPlane (p j) != isInPlane (p (j + 1))) := by
      cases isInPlane (p j) <;> cases isInPlane (p (j + 1)) <;> rfl
    rw [hxor]
    have hiff : (m = k - j - 1 ∨ m = k - j) ↔ (k - m = j ∨ k - m = j + 1) := by omega
    simp only [hiff, show (k - j - 1 + 1 = k - j) by omega]

lemma conjDPauliPair_reflectPauli (k : ℤ) (p : PauliStringInf) :
    conjDPauliPair (reflectPauli k p) =
      ((conjDPauliPair p).1, reflectPauli k (conjDPauliPair p).2) := by
  let S : Finset ℤ := p.support ∪ p.support.image (fun m => m - 1)
  have hsub_p : p.support ∪ p.support.image (fun x => x - 1) ⊆ S := Finset.Subset.refl _
  have hsub_rp : (reflectPauli k p).support ∪ (reflectPauli k p).support.image (fun x => x - 1) ⊆
      S.image (fun m => k - m - 1) := by
    intro j hj
    rcases Finset.mem_union.mp hj with h1 | h2
    · rw [reflectPauli_support] at h1
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h1
      exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm), by omega⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
      rw [reflectPauli_support] at hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨m, Finset.mem_union_left _ hm, by omega⟩
  rw [conjDPauliPair_eq_applyBonds_of_subset (S := S) hsub_p,
      conjDPauliPair_eq_applyBonds_of_subset (S := S.image (fun m => k - m - 1)) hsub_rp]
  have hgen : ∀ (L : List ℤ) (q : PauliStringInf),
      applyBonds (L.map (fun m => k - m - 1)) (reflectPauli k q) =
        ((applyBonds L q).1, reflectPauli k (applyBonds L q).2) := by
    intro L
    induction L with
    | nil => intro q; simp [applyBonds]
    | cons j L' ih =>
      intro q
      simp only [List.map_cons, applyBonds, List.foldl_cons]
      have h1 := conjDBond_reflectPauli k j q
      have hfold : ∀ (M : List ℤ) (ph : ℂ) (r : PauliStringInf),
          M.foldl (fun acc x => (acc.1 * (conjDBond x acc.2).1, (conjDBond x acc.2).2)) (ph, r) =
            (ph * (applyBonds M r).1, (applyBonds M r).2) := by
        intro M; induction M with
        | nil => intro ph r; simp [applyBonds]
        | cons x M' ihM =>
          intro ph r
          simp only [List.foldl_cons, one_mul, applyBonds]
          rw [ihM, ihM]; apply Prod.ext <;> simp [mul_assoc]
      rw [h1, hfold, hfold, ih]
  have hsort : List.Perm ((S.image (fun m => k - m - 1)).sort (· ≤ ·)) ((S.sort (· ≤ ·)).map (fun m => k - m - 1)) := by
    apply List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((Finset.sort_nodup _ _).map (fun a b h => by omega)) |>.mpr
    intro x
    simp only [Finset.mem_sort, Finset.mem_image, List.mem_map]
  have hperm := applyBonds_perm hsort (reflectPauli k p)
  rw [hperm, hgen]

lemma reflectOp_conjD (k : ℤ) (A : LocalOpInf) :
    reflectOp k (conjD A) = conjD (reflectOp k A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [conjD_zero, reflectOp_zero]
  | add X Y ihX ihY => simp [conjD_add, reflectOp_add, ihX, ihY]
  | single p c =>
    simp [conjD_single, conjDPauli_eq_single_pair, reflectOp_single, conjDPauliPair_reflectPauli]

lemma reflectOp_conjK (k : ℤ) (b : ℝ) (A : LocalOpInf) :
    reflectOp k (conjK b A) = conjK b (reflectOp k A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [conjK_zero, reflectOp_zero]
  | add X Y ihX ihY => simp [conjK_add, reflectOp_add, ihX, ihY]
  | single p c =>
    have hsingle : ∀ (S : Finset ℤ) (q : PauliStringInf), q.support ⊆ S →
        reflectOp k (conjK b (Finsupp.single q c)) = conjK b (reflectOp k (Finsupp.single q c)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro q hq
        have hq0 : q = 0 := by ext m; by_contra hm; exact Finset.notMem_empty m (hq (Finsupp.mem_support_iff.mpr (by intro h0; exact hm (by simp [h0]))))
        subst hq0
        rw [show Finsupp.single (0 : PauliStringInf) c = c • oneOp by simp [oneOp],
            conjK_smul, conjK_one, reflectOp_smul,
            show reflectOp k oneOp = oneOp by simp [oneOp, reflectOp_single, reflectPauli_zero],
            conjK_smul, conjK_one]
      | @insert a S' ha ih =>
        intro q hq
        have hq'_sub : (q.erase a).support ⊆ S' := fun m hm => by
          rw [Finsupp.support_erase] at hm
          exact (Finset.mem_insert.mp (hq (Finset.mem_erase.mp hm).2)).resolve_left (Finset.mem_erase.mp hm).1
        rw [single_eq_pauliOp_mul_erase q c a, conjK_localMul, reflectOp_localMul,
            reflectOp_localMul, conjK_localMul, ih (q.erase a) hq'_sub]
        congr 1
        rw [conjK_pauliOp, reflectOp_pauliOp, conjK_pauliOp]
        generalize q a = x
        fin_cases x <;> simp [conjKbSite, reflectOp_single, reflectOp_add, reflectOp_neg,
          reflectPauli_zero, reflectPauli_pauliSite]
    exact hsingle p.support p (Finset.Subset.refl _)

lemma reflectOp_conjF (k : ℤ) (h : ℝ) (A : LocalOpInf) :
    reflectOp k (conjF h A) = conjF h (reflectOp k A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [conjF_zero, reflectOp_zero]
  | add X Y ihX ihY => simp [conjF_add, reflectOp_add, ihX, ihY]
  | single p c =>
    have hsingle : ∀ (S : Finset ℤ) (q : PauliStringInf), q.support ⊆ S →
        reflectOp k (conjF h (Finsupp.single q c)) = conjF h (reflectOp k (Finsupp.single q c)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro q hq
        have hq0 : q = 0 := by ext m; by_contra hm; exact Finset.notMem_empty m (hq (Finsupp.mem_support_iff.mpr (by intro h0; exact hm (by simp [h0]))))
        subst hq0
        rw [show Finsupp.single (0 : PauliStringInf) c = c • oneOp by simp [oneOp],
            conjF_smul, conjF_one, reflectOp_smul,
            show reflectOp k oneOp = oneOp by simp [oneOp, reflectOp_single, reflectPauli_zero],
            conjF_smul, conjF_one]
      | @insert a S' ha ih =>
        intro q hq
        have hq'_sub : (q.erase a).support ⊆ S' := fun m hm => by
          rw [Finsupp.support_erase] at hm
          exact (Finset.mem_insert.mp (hq (Finset.mem_erase.mp hm).2)).resolve_left (Finset.mem_erase.mp hm).1
        rw [single_eq_pauliOp_mul_erase q c a, conjF_localMul, reflectOp_localMul,
            reflectOp_localMul, conjF_localMul, ih (q.erase a) hq'_sub]
        congr 1
        rw [conjF_pauliOp, reflectOp_pauliOp, conjF_pauliOp]
        generalize q a = x
        fin_cases x <;> simp [conjFhSite, reflectOp_single, reflectOp_add, reflectOp_neg,
          reflectPauli_zero, reflectPauli_pauliSite]
    exact hsingle p.support p (Finset.Subset.refl _)

lemma reflectOp_conjM (k : ℤ) (b h : ℝ) (A : LocalOpInf) :
    reflectOp k (conjM b h A) = conjM b h (reflectOp k A) := by
  simp [conjM, reflectOp_conjF, reflectOp_conjK]

lemma reflectOp_alphaOp (k : ℤ) (b h : ℝ) (A : LocalOpInf) :
    reflectOp k (alphaOp b h A) = alphaOp b h (reflectOp k A) := by
  simp [alphaOp, reflectOp_conjD, reflectOp_conjM]

lemma transInvCoeff_reflectOp (k : ℤ) (A : LocalOpInf) (p : PauliStringInf) :
    transInvCoeff (reflectOp k A) p = transInvCoeff A (reflectPauli k p) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [reflectOp_zero, transInvCoeff]
  | add X Y ihX ihY => simp [reflectOp_add, transInvCoeff_add, ihX, ihY]
  | single r c =>
    unfold transInvCoeff
    rw [reflectOp_single, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have hiff : (∃ m : ℤ, shiftPauli m (reflectPauli k r) = p) ↔
        (∃ m : ℤ, shiftPauli m r = reflectPauli k p) := by
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨-m, ?_⟩
        have := congrArg (reflectPauli k) hm
        rw [reflectPauli_shiftPauli, reflectPauli_invol] at this
        exact this
      · rintro ⟨m, hm⟩
        refine ⟨-m, ?_⟩
        have := congrArg (reflectPauli k) hm
        rw [reflectPauli_shiftPauli, reflectPauli_invol] at this
        exact this
    by_cases h : ∃ m : ℤ, shiftPauli m r = reflectPauli k p
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hm => h (hiff.mp hm)), ite_eq_right h]

lemma hsNormSq_add_le_two (A B : LocalOpInf) :
    hsNormSq (A + B) ≤ 2 * (hsNormSq A + hsNormSq B) := by
  have h1 : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := fun x y => by
    have htri := norm_add_le x y
    have hnn := norm_nonneg (x + y)
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  let S := A.support ∪ B.support
  rw [hsNormSq_eq_sum_of_subset (A + B) Finsupp.support_add,
      hsNormSq_eq_sum_of_subset A Finset.subset_union_left,
      hsNormSq_eq_sum_of_subset B Finset.subset_union_right,
      ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum; intro p _; exact h1 (A p) (B p)

lemma hsNormSq_finset_sum_le {ι : Type*} (S : Finset ι) (f : ι → LocalOpInf) :
    hsNormSq (S.sum f) ≤ (S.card : ℝ) * ∑ i ∈ S, hsNormSq (f i) := by
  classical
  let T : Finset PauliStringInf := S.biUnion (fun i => (f i).support)
  have hsub : (S.sum f).support ⊆ T := by
    intro p hp
    have hne := Finsupp.mem_support_iff.mp hp
    rw [Finsupp.finsetSum_apply] at hne
    by_contra hnot
    apply hne; apply Finset.sum_eq_zero; intro i hi
    exact Finsupp.notMem_support_iff.mp (fun h => hnot (Finset.mem_biUnion.mpr ⟨i, hi, h⟩))
  rw [hsNormSq_eq_sum_of_subset (S.sum f) hsub]
  calc ∑ p ∈ T, ‖(S.sum f) p‖ ^ 2
      ≤ ∑ p ∈ T, (S.card : ℝ) * ∑ i ∈ S, ‖f i p‖ ^ 2 := by
        apply Finset.sum_le_sum; intro p _
        rw [Finsupp.finsetSum_apply]
        calc ‖∑ i ∈ S, f i p‖ ^ 2
            ≤ (∑ i ∈ S, ‖f i p‖) ^ 2 := by
              have h1 := norm_sum_le S (fun i => f i p)
              have h2 := norm_nonneg (∑ i ∈ S, f i p)
              nlinarith
          _ ≤ (S.card : ℝ) * ∑ i ∈ S, ‖f i p‖ ^ 2 := by
              have hcs : ∀ (a : ι → ℝ), (∑ i ∈ S, a i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, a i ^ 2 := fun a => by
                have hnn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (a i - a j) ^ 2 :=
                  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
                have hexp : ∑ i ∈ S, ∑ j ∈ S, (a i - a j) ^ 2 =
                    2 * ((S.card : ℝ) * ∑ i ∈ S, a i ^ 2 - (∑ i ∈ S, a i) ^ 2) := by
                  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
                  ring
                linarith
              exact hcs (fun i => ‖f i p‖)
    _ = (S.card : ℝ) * ∑ i ∈ S, ∑ p ∈ T, ‖f i p‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (S.card : ℝ) * ∑ i ∈ S, hsNormSq (f i) := by
        congr 1; apply Finset.sum_congr rfl; intro i hi
        exact (hsNormSq_eq_sum_of_subset (f i) (Finset.subset_biUnion_of_mem (fun j => (f j).support) hi)).symm


end ThmNoIntegInf
end StrongETHCircuits.NoLocalCons
