import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part02

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section ConjDOp
lemma conjD_mem_support_iff (A : LocalOpInf) (q : PauliStringInf) :
    q ∈ (conjD A).support ↔ (conjDPauliPair q).2 ∈ A.support := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, conjD_apply]
  have hne : (conjDPauliPair q).1 ≠ 0 := by
    intro h0; have := norm_conjDPauliPair_fst q; simp [h0] at this
  simp [hne]

lemma hsInner_conjD (A B : LocalOpInf) :
    hsInner (conjD A) (conjD B) = hsInner A B := by
  rw [hsInner_eq_sum, hsInner_eq_sum]
  refine Finset.sum_bij (fun q _ => (conjDPauliPair q).2) ?_ ?_ ?_ ?_
  · intro q hq; exact (conjD_mem_support_iff A q).mp hq
  · intro q₁ _ q₂ _ heq
    have h1 := (conjDPauliPair_invol' q₁).2
    have h2 := (conjDPauliPair_invol' q₂).2
    rw [← h1, heq, h2]
  · intro p hp
    have hinv := (conjDPauliPair_invol' p).2
    refine ⟨(conjDPauliPair p).2, ?_, hinv⟩
    rw [conjD_mem_support_iff, hinv]
    exact hp
  · intro q _
    rw [conjD_apply A q, conjD_apply B q, map_mul]
    have hreal : (starRingEnd ℂ) (conjDPauliPair q).1 = (conjDPauliPair q).1 :=
      star_conjDPauliPair_fst q
    rw [hreal]
    have hsq := conjDPauliPair_fst_sq q
    calc (conjDPauliPair q).1 * (starRingEnd ℂ) (A (conjDPauliPair q).2) *
            ((conjDPauliPair q).1 * B (conjDPauliPair q).2)
        = ((conjDPauliPair q).1 * (conjDPauliPair q).1) *
            ((starRingEnd ℂ) (A (conjDPauliPair q).2) * B (conjDPauliPair q).2) := by ring
      _ = (starRingEnd ℂ) (A (conjDPauliPair q).2) * B (conjDPauliPair q).2 := by rw [hsq, one_mul]

lemma hsNormSq_conjD (A : LocalOpInf) : hsNormSq (conjD A) = hsNormSq A := by
  have h := hsInner_conjD A A
  rw [hsInner_self, hsInner_self] at h
  exact_mod_cast h

/-- If `p` is supported on `[l, r]`, then `(conjDPauliPair p).2` is supported on `[l - 1, r + 1]`. -/
lemma conjDPauliPair_support_subset (p : PauliStringInf) (l r : ℤ)
    (hl : ∀ j, j < l → p j = 0) (hr : ∀ j, r < j → p j = 0) :
    (∀ j, j < l - 1 → (conjDPauliPair p).2 j = 0) ∧
    (∀ j, r + 1 < j → (conjDPauliPair p).2 j = 0) := by
  constructor
  · intro j hj
    rw [conjDPauliPair_snd_apply]
    have h1 : p (j - 1) = 0 := hl (j - 1) (by omega)
    have h2 : p j = 0 := hl j (by omega)
    have h3 : p (j + 1) = 0 := hl (j + 1) (by omega)
    simp [h1, h2, h3, isInPlane, pauliMulIdx_zero_right]
  · intro j hj
    rw [conjDPauliPair_snd_apply]
    have h1 : p (j - 1) = 0 := hr (j - 1) (by omega)
    have h2 : p j = 0 := hr j (by omega)
    have h3 : p (j + 1) = 0 := hr (j + 1) (by omega)
    simp [h1, h2, h3, isInPlane, pauliMulIdx_zero_right]

/-- `conjDPauliPair` increases `pauliRange` by at most `2`. -/
lemma conjDPauliPair_pauliRange_le (p : PauliStringInf) :
    pauliRange (conjDPauliPair p).2 ≤ pauliRange p + 2 := by
  by_cases hne : p.support.Nonempty
  · set l := p.support.min' hne
    set r := p.support.max' hne
    have hl : ∀ j, j < l → p j = 0 := fun j hj =>
      Finsupp.notMem_support_iff.mp fun hx => absurd (Finset.min'_le _ _ hx) (by omega)
    have hr : ∀ j, r < j → p j = 0 := fun j hj =>
      Finsupp.notMem_support_iff.mp fun hx => absurd (Finset.le_max' _ _ hx) (by omega)
    have hsub := conjDPauliPair_support_subset p l r hl hr
    by_cases hq : (conjDPauliPair p).2.support.Nonempty
    · have hlq : l - 1 ≤ (conjDPauliPair p).2.support.min' hq := by
        by_contra hlt
        exact (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hq)) (hsub.1 _ (by omega))
      have hrq : (conjDPauliPair p).2.support.max' hq ≤ r + 1 := by
        by_contra hlt
        exact (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hq)) (hsub.2 _ (by omega))
      have hp_range : pauliRange p = (r - l + 1).toNat := by
        unfold pauliRange; rw [dite_eq_left hne]
      have hq_range : pauliRange (conjDPauliPair p).2 =
          ((conjDPauliPair p).2.support.max' hq - (conjDPauliPair p).2.support.min' hq + 1).toNat := by
        unfold pauliRange; rw [dite_eq_left hq]
      rw [hp_range, hq_range]; omega
    · have hq0 : pauliRange (conjDPauliPair p).2 = 0 := by
        unfold pauliRange; rw [dite_eq_right hq]
      omega
  · have hp0 : p = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [hp0, conjDPauliPair_zero]
    have h0 : pauliRange (0 : PauliStringInf) = 0 := by unfold pauliRange; simp
    change pauliRange (0 : PauliStringInf) ≤ _
    rw [h0]; omega

/-- If `p` is supported on `[l, ∞)`, then `(conjDPauliPair p).2 (l - 1)` is `Z` if `isInPlane (p l)` else `I`. -/
lemma conjDPauliPair_edge_left (p : PauliStringInf) (l : ℤ) (hl : ∀ j, j < l → p j = 0) :
    (conjDPauliPair p).2 (l - 1) = if isInPlane (p l) then 3 else 0 := by
  rw [conjDPauliPair_snd_apply]
  have h1 : p (l - 1 - 1) = 0 := hl _ (by omega)
  have h2 : p (l - 1) = 0 := hl _ (by omega)
  have h3 : l - 1 + 1 = l := by omega
  rw [h1, h2, h3]
  cases isInPlane (p l) <;> simp [isInPlane, pauliMulIdx_zero_left]

lemma conjDPauliPair_edge_right (p : PauliStringInf) (r : ℤ) (hr : ∀ j, r < j → p j = 0) :
    (conjDPauliPair p).2 (r + 1) = if isInPlane (p r) then 3 else 0 := by
  rw [conjDPauliPair_snd_apply]
  have h1 : p (r + 1 + 1) = 0 := hr _ (by omega)
  have h2 : p (r + 1) = 0 := hr _ (by omega)
  have h3 : r + 1 - 1 = r := by omega
  rw [h1, h2, h3]
  cases isInPlane (p r) <;> simp [isInPlane, pauliMulIdx_zero_left]

end ConjDOp

/-! ## Section 8: Single-site channels, `conjM`, `alphaOp`, and `heisenbergUbhInf_eq_alphaOp` -/

section AlphaOp

/-- Linear extension of `applySiteChannel f` to `LocalOpInf`. -/
noncomputable def siteChannelOp (f : ℤ → Fin 4 → LocalOpInf) (A : LocalOpInf) : LocalOpInf :=
  A.sum fun p c => c • applySiteChannel f p

lemma siteChannelOp_zero (f : ℤ → Fin 4 → LocalOpInf) : siteChannelOp f 0 = 0 := by
  simp [siteChannelOp]

lemma siteChannelOp_add (f : ℤ → Fin 4 → LocalOpInf) (A B : LocalOpInf) :
    siteChannelOp f (A + B) = siteChannelOp f A + siteChannelOp f B := by
  unfold siteChannelOp
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

lemma siteChannelOp_single (f : ℤ → Fin 4 → LocalOpInf) (p : PauliStringInf) (c : ℂ) :
    siteChannelOp f (Finsupp.single p c) = c • applySiteChannel f p := by
  unfold siteChannelOp
  exact Finsupp.sum_single_index (zero_smul _ _)

lemma siteChannelOp_smul (f : ℤ → Fin 4 → LocalOpInf) (c : ℂ) (A : LocalOpInf) :
    siteChannelOp f (c • A) = c • siteChannelOp f A := by
  induction A using Finsupp.induction_linear with
  | zero => simp [siteChannelOp_zero]
  | add x y hx hy => simp [siteChannelOp_add, smul_add, hx, hy]
  | single p a =>
    rw [Finsupp.smul_single, smul_eq_mul, siteChannelOp_single, siteChannelOp_single, smul_smul]

lemma siteChannelOp_sub (f : ℤ → Fin 4 → LocalOpInf) (A B : LocalOpInf) :
    siteChannelOp f (A - B) = siteChannelOp f A - siteChannelOp f B := by
  rw [sub_eq_add_neg, siteChannelOp_add, show -B = (-1 : ℂ) • B by simp,
      siteChannelOp_smul, neg_one_smul, sub_eq_add_neg]

lemma siteChannelOp_one (f : ℤ → Fin 4 → LocalOpInf) :
    siteChannelOp f oneOp = oneOp := by
  rw [oneOp, siteChannelOp_single, one_smul]; simp [applySiteChannel]

/-- A sitewise channel `f` supported on site `j` (every `q ∈ (f j a).support` is supported on `{j}`). -/
def IsSingleSite (f : ℤ → Fin 4 → LocalOpInf) : Prop :=
  (∀ j, f j 0 = oneOp) ∧
  (∀ j a q, q ∈ (f j a).support → ∀ k, k ≠ j → q k = 0)

lemma localMul_comm_of_disjoint_support (A B : LocalOpInf)
    (hdisj : ∀ p ∈ A.support, ∀ q ∈ B.support, Disjoint p.support q.support) :
    localMul A B = localMul B A := by
  have haux : ∀ (p q : PauliStringInf), Disjoint p.support q.support →
      pauliStringMul p q = pauliStringMul q p := by
    intro p q hd
    refine Prod.ext ?_ ?_
    · unfold pauliStringMul; dsimp only
      rw [Finset.union_comm]
      apply Finset.prod_congr rfl; intro j _
      by_cases hp : p j = 0
      · simp [hp, pauliMulPhase]
      · have hq : q j = 0 := Finsupp.notMem_support_iff.mp
          (Finset.disjoint_left.mp hd (Finsupp.mem_support_iff.mpr hp))
        simp [hq, pauliMulPhase]
    · ext j; rw [pauliStringMul_snd_apply, pauliStringMul_snd_apply]
      by_cases hp : p j = 0
      · simp [hp, pauliMulIdx_zero_left, pauliMulIdx_zero_right]
      · have hq : q j = 0 := Finsupp.notMem_support_iff.mp
          (Finset.disjoint_left.mp hd (Finsupp.mem_support_iff.mpr hp))
        simp [hq, pauliMulIdx_zero_left, pauliMulIdx_zero_right]
  rw [localMul, localMul, Finsupp.sum_comm]
  apply Finsupp.sum_congr; intro q hq
  apply Finsupp.sum_congr; intro p hp
  rw [haux p q (hdisj p hp q hq), mul_comm]

lemma applySiteChannel_foldl_perm (f : ℤ → Fin 4 → LocalOpInf) (hf : IsSingleSite f)
    {l₁ l₂ : List ℤ} (hperm : l₁.Perm l₂) (g : ℤ → Fin 4) (acc : LocalOpInf) :
    l₁.foldl (fun a j => localMul a (f j (g j))) acc =
    l₂.foldl (fun a j => localMul a (f j (g j))) acc := by
  induction hperm generalizing acc with
  | nil => rfl
  | cons x _ ih => simp only [List.foldl_cons]; exact ih _
  | swap x y l =>
    simp only [List.foldl_cons, localMul_assoc]
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hcomm : localMul (f x (g x)) (f y (g y)) = localMul (f y (g y)) (f x (g x)) := by
        apply localMul_comm_of_disjoint_support
        intro p hp q hq
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have hkx : k = x := by
          by_contra hne; exact (Finsupp.mem_support_iff.mp hk1) (hf.2 x (g x) p hp k hne)
        have hky : k = y := by
          by_contra hne; exact (Finsupp.mem_support_iff.mp hk2) (hf.2 y (g y) q hq k hne)
        exact hxy (hkx.symm.trans hky)
      rw [hcomm]
  | trans _ _ ih1 ih2 => exact (ih1 acc).trans (ih2 acc)

lemma applySiteChannel_eq_foldl_of_subset (f : ℤ → Fin 4 → LocalOpInf) (hf : IsSingleSite f)
    (p : PauliStringInf) (S : Finset ℤ) (hS : p.support ⊆ S) :
    applySiteChannel f p =
      (S.sort (· ≤ ·)).foldl (fun acc j => localMul acc (f j (p j))) oneOp := by
  unfold applySiteChannel
  have hdiff : ∀ (l : List ℤ) (acc : LocalOpInf),
      (∀ j ∈ l, p j = 0) →
      l.foldl (fun a j => localMul a (f j (p j))) acc = acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons j l ih =>
      intro acc h0
      simp only [List.foldl_cons, h0 j (by simp), hf.1 j, localMul_one_right]
      exact ih acc (fun k hk => h0 k (by simp [hk]))
  have hperm : (S.sort (· ≤ ·)).Perm (p.support.sort (· ≤ ·) ++ (S \ p.support).sort (· ≤ ·)) := by
    apply (List.perm_ext_iff_of_nodup (S.sort_nodup (· ≤ ·)) ?_).mpr
    · intro x
      simp only [List.mem_append, Finset.mem_sort, Finset.mem_sdiff]
      constructor
      · intro hx; by_cases hp : x ∈ p.support <;> [exact Or.inl hp; exact Or.inr ⟨hx, hp⟩]
      · rintro (hp | ⟨hx, _⟩) <;> [exact hS hp; exact hx]
    · rw [List.nodup_append]
      refine ⟨p.support.sort_nodup _, (S \ p.support).sort_nodup _, ?_⟩
      intro x hx1 y hy2 hxy
      subst hxy
      simp only [Finset.mem_sort, Finset.mem_sdiff] at hx1 hy2
      exact hy2.2 hx1
  rw [applySiteChannel_foldl_perm f hf hperm p oneOp, List.foldl_append]
  rw [hdiff ((S \ p.support).sort (· ≤ ·)) _ (fun j hj => by
    simp only [Finset.mem_sort, Finset.mem_sdiff] at hj
    exact Finsupp.notMem_support_iff.mp hj.2)]
  rfl

lemma siteChannelOp_pauliOp (f : ℤ → Fin 4 → LocalOpInf) (hf : IsSingleSite f)
    (j : ℤ) (a : Fin 4) :
    siteChannelOp f (pauliOp j a) = f j a := by
  rw [pauliOp, siteChannelOp_single, one_smul,
      applySiteChannel_eq_foldl_of_subset f hf (pauliSite j a) {j} (by
        intro x hx; simp only [Finset.mem_singleton]
        by_contra hne
        have : pauliSite j a x = 0 := by unfold pauliSite; split_ifs <;> simp [hne]
        exact (Finsupp.mem_support_iff.mp hx) this)]
  simp only [Finset.sort_singleton, List.foldl_cons, List.foldl_nil, localMul_one_left]
  congr 1
  by_cases ha : a = 0
  · simp [pauliSite, ha]
  · simp [pauliSite, ha]

lemma localMul_mem_support {A B : LocalOpInf} {r : PauliStringInf}
    (hr : r ∈ (localMul A B).support) :
    ∃ p ∈ A.support, ∃ q ∈ B.support, r = (pauliStringMul p q).2 := by
  by_contra hno
  push Not at hno
  have hzero : localMul A B r = 0 := by
    rw [localMul, Finsupp.sum_apply]
    apply Finset.sum_eq_zero; intro p hp
    dsimp only
    rw [Finsupp.sum_apply]
    apply Finset.sum_eq_zero; intro q hq
    simp only [Finsupp.single_apply]
    have hne : (pauliStringMul p q).2 ≠ r := fun heq => hno p hp q hq heq.symm
    exact ite_eq_right hne
  exact (Finsupp.mem_support_iff.mp hr) hzero

lemma applySiteChannel_support_subset (f : ℤ → Fin 4 → LocalOpInf) (hf : IsSingleSite f)
    (p : PauliStringInf) (S : Finset ℤ) (hS : p.support ⊆ S) :
    ∀ q ∈ (applySiteChannel f p).support, q.support ⊆ S := by
  rw [applySiteChannel_eq_foldl_of_subset f hf p S hS]
  have haux : ∀ (l : List ℤ) (acc : LocalOpInf),
      (∀ q ∈ acc.support, q.support ⊆ S) →
      (∀ j ∈ l, j ∈ S) →
      ∀ q ∈ (l.foldl (fun a j => localMul a (f j (p j))) acc).support, q.support ⊆ S := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons j l ih =>
      intro acc hacc hl
      simp only [List.foldl_cons]
      apply ih _ ?_ (fun k hk => hl k (by simp [hk]))
      intro r hr
      rcases localMul_mem_support hr with ⟨q1, hq1, q2, hq2, hreq⟩
      rw [hreq]
      intro k hk
      have hk0 : (pauliStringMul q1 q2).2 k ≠ 0 := Finsupp.mem_support_iff.mp hk
      rw [pauliStringMul_snd_apply] at hk0
      by_cases h1 : q1 k ≠ 0
      · exact hacc q1 hq1 (Finsupp.mem_support_iff.mpr h1)
      · push Not at h1
        have h2 : q2 k ≠ 0 := by simpa [h1, pauliMulIdx_zero_left] using hk0
        have hkj : k = j := by
          by_contra hne; exact h2 (hf.2 j (p j) q2 hq2 k hne)
        rw [hkj]; exact hl j (by simp)
  exact haux (S.sort (· ≤ ·)) oneOp
    (fun q hq => by
      have : q = 0 := by simpa [oneOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hq
      simp [this])
    (fun j hj => by simpa [Finset.mem_sort] using hj)

/-- Multiplicativity of `siteChannelOp f` when `f j` is a single-site algebra homomorphism. -/
lemma siteChannelOp_localMul (f : ℤ → Fin 4 → LocalOpInf) (hf : IsSingleSite f)
    (hmul : ∀ j a b, localMul (f j a) (f j b) = pauliMulPhase a b • f j (pauliMulIdx a b))
    (A B : LocalOpInf) :
    siteChannelOp f (localMul A B) = localMul (siteChannelOp f A) (siteChannelOp f B) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [siteChannelOp_zero, localMul_zero_left]
  | add x y hx hy => simp [siteChannelOp_add, localMul_add_left, hx, hy]
  | single p ca =>
    induction B using Finsupp.induction_linear with
    | zero => simp [siteChannelOp_zero, localMul_zero_right]
    | add x y hx hy => simp [siteChannelOp_add, localMul_add_right, hx, hy]
    | single q cb =>
      rw [siteChannelOp_single, siteChannelOp_single, localMul_single_single,
          siteChannelOp_single, localMul_smul_left, localMul_smul_right, smul_smul]
      set S := p.support ∪ q.support
      have hpS : p.support ⊆ S := Finset.subset_union_left
      have hqS : q.support ⊆ S := Finset.subset_union_right
      have hpqS : (pauliStringMul p q).2.support ⊆ S := by
        intro j hj
        have h0 := Finsupp.mem_support_iff.mp hj
        rw [pauliStringMul_snd_apply] at h0
        by_cases h1 : p j ≠ 0
        · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h1)
        · push Not at h1
          have h2 : q j ≠ 0 := by simpa [h1, pauliMulIdx_zero_left] using h0
          exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h2)
      rw [applySiteChannel_eq_foldl_of_subset f hf p S hpS,
          applySiteChannel_eq_foldl_of_subset f hf q S hqS,
          applySiteChannel_eq_foldl_of_subset f hf (pauliStringMul p q).2 S hpqS]
      have hpull : ∀ (g : ℤ → Fin 4) (xs : List ℤ) (u v : LocalOpInf),
          xs.foldl (fun a r => localMul a (f r (g r))) (localMul u v) =
            localMul u (xs.foldl (fun a r => localMul a (f r (g r))) v) := by
        intro g xs; induction xs with
        | nil => intro u v; rfl
        | cons r xs ihx =>
          intro u v; simp only [List.foldl_cons, localMul_assoc, ihx]
      have hpull_one : ∀ (g : ℤ → Fin 4) (xs : List ℤ) (u : LocalOpInf),
          xs.foldl (fun a r => localMul a (f r (g r))) u =
            localMul u (xs.foldl (fun a r => localMul a (f r (g r))) oneOp) := by
        intro g xs u
        rw [← hpull g xs u oneOp, localMul_one_right]
      have hfold : ∀ (l : List ℤ), l.Nodup →
          localMul (l.foldl (fun a j => localMul a (f j (p j))) oneOp)
                   (l.foldl (fun a j => localMul a (f j (q j))) oneOp) =
          (l.map fun j => pauliMulPhase (p j) (q j)).prod •
            l.foldl (fun a j => localMul a (f j (pauliMulIdx (p j) (q j)))) oneOp := by
        intro l
        induction l with
        | nil => intro _; simp [localMul_one_left]
        | cons j l ih =>
          intro hnd
          have hjnot : j ∉ l := (List.nodup_cons.mp hnd).1
          have hlnd : l.Nodup := (List.nodup_cons.mp hnd).2
          simp only [List.foldl_cons, localMul_one_left, List.map_cons, List.prod_cons]
          rw [hpull_one p l (f j (p j)), hpull_one q l (f j (q j)),
              hpull_one (fun k => pauliMulIdx (p k) (q k)) l (f j (pauliMulIdx (p j) (q j)))]
          rw [localMul_assoc]
          have hc : ∀ (xs : List ℤ), j ∉ xs →
              localMul (xs.foldl (fun a r => localMul a (f r (p r))) oneOp) (f j (q j)) =
                localMul (f j (q j)) (xs.foldl (fun a r => localMul a (f r (p r))) oneOp) := by
            intro xs
            induction xs with
            | nil => intro _; simp [localMul_one_left, localMul_one_right]
            | cons k ls ihls =>
              intro hjls
              have hkj : k ≠ j := fun h => hjls (by simp [h])
              simp only [List.foldl_cons, localMul_one_left]
              rw [hpull_one p ls (f k (p k)), localMul_assoc,
                  ihls (fun h => hjls (by simp [h]))]
              rw [← localMul_assoc, ← localMul_assoc]
              have hckj : localMul (f k (p k)) (f j (q j)) = localMul (f j (q j)) (f k (p k)) := by
                apply localMul_comm_of_disjoint_support
                intro u hu v hv
                rw [Finset.disjoint_left]; intro x hx1 hx2
                have hxk : x = k := by
                  by_contra h1; exact (Finsupp.mem_support_iff.mp hx1) (hf.2 k (p k) u hu x h1)
                have hxj : x = j := by
                  by_contra h1; exact (Finsupp.mem_support_iff.mp hx2) (hf.2 j (q j) v hv x h1)
                exact hkj (hxk.symm.trans hxj)
              rw [hckj]
          rw [← localMul_assoc (l.foldl _ _), hc l hjnot, localMul_assoc (f j (q j)),
              ← localMul_assoc (f j (p j)), hmul j (p j) (q j),
              localMul_smul_left, ih hlnd, localMul_smul_right, smul_smul]
      have hres := hfold (S.sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
      have hcong : (S.sort (· ≤ ·)).foldl (fun a j => localMul a (f j ((pauliStringMul p q).2 j))) oneOp =
          (S.sort (· ≤ ·)).foldl (fun a j => localMul a (f j (pauliMulIdx (p j) (q j)))) oneOp := by
        congr 1; ext a j; rw [pauliStringMul_snd_apply]
      rw [hcong, hres, smul_smul]
      have hprod : ((S.sort (· ≤ ·)).map fun j => pauliMulPhase (p j) (q j)).prod =
          (pauliStringMul p q).1 := by
        have hperm : (S.sort (· ≤ ·)).Perm S.toList := by
          apply (List.perm_ext_iff_of_nodup (S.sort_nodup (· ≤ ·)) S.nodup_toList).mpr
          intro x; simp [Finset.mem_sort]
        rw [(hperm.map _).prod_eq, Finset.prod_map_toList]
        rfl
      rw [hprod]

lemma siteChannelOp_localStar (f : ℤ → Fin 4 → LocalOpInf) (hf : IsSingleSite f)
    (hstar : ∀ j a, localStar (f j a) = f j a) (A : LocalOpInf) :
    siteChannelOp f (localStar A) = localStar (siteChannelOp f A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [siteChannelOp_zero, localStar_zero]
  | add x y hx hy => simp [siteChannelOp_add, localStar_add, hx, hy]
  | single p c =>
    rw [localStar_single, siteChannelOp_single, siteChannelOp_single, localStar_smul]
    congr 1
    unfold applySiteChannel
    have haux_nd : ∀ (l : List ℤ), l.Nodup → ∀ (acc : LocalOpInf),
        localStar acc = acc →
        (∀ q ∈ acc.support, ∀ j ∈ l, q j = 0) →
        localStar (l.foldl (fun a j => localMul a (f j (p j))) acc) =
          l.foldl (fun a j => localMul a (f j (p j))) acc := by
      intro l
      induction l with
      | nil => intro _ acc hacc _; exact hacc
      | cons j l ih =>
        intro hnd acc hacc hdisj
        have hjnot : j ∉ l := (List.nodup_cons.mp hnd).1
        have hlnd : l.Nodup := (List.nodup_cons.mp hnd).2
        simp only [List.foldl_cons]
        have hcomm : localMul acc (f j (p j)) = localMul (f j (p j)) acc := by
          apply localMul_comm_of_disjoint_support
          intro q1 hq1 q2 hq2
          rw [Finset.disjoint_left]; intro k hk1 hk2
          have hkj : k = j := by
            by_contra hne; exact (Finsupp.mem_support_iff.mp hk2) (hf.2 j (p j) q2 hq2 k hne)
          rw [hkj] at hk1
          exact (Finsupp.mem_support_iff.mp hk1) (hdisj q1 hq1 j (by simp))
        apply ih hlnd
        · rw [localStar_localMul, hstar, hacc, ← hcomm]
        · intro q hq k hk
          have hkj : k ≠ j := fun h => hjnot (h ▸ hk)
          rcases localMul_mem_support hq with ⟨q1, hq1, q2, hq2, hreq⟩
          rw [hreq, pauliStringMul_snd_apply]
          have h1 : q1 k = 0 := hdisj q1 hq1 k (by simp [hk])
          have h2 : q2 k = 0 := hf.2 j (p j) q2 hq2 k hkj
          simp [h1, h2, pauliMulIdx_zero_left]
    exact (haux_nd (p.support.sort (· ≤ ·)) (p.support.sort_nodup _) oneOp localStar_one
      (fun q hq _ _ => by
        have : q = 0 := by simpa [oneOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hq
        simp [this])).symm

lemma siteChannelOp_comp (f g : ℤ → Fin 4 → LocalOpInf) (hf : IsSingleSite f)
    (hmulf : ∀ j a b, localMul (f j a) (f j b) = pauliMulPhase a b • f j (pauliMulIdx a b))
    (A : LocalOpInf) :
    siteChannelOp f (siteChannelOp g A) =
      siteChannelOp (fun j a => siteChannelOp f (g j a)) A := by
  induction A using Finsupp.induction_linear with
  | zero => simp [siteChannelOp_zero]
  | add x y hx hy => simp [siteChannelOp_add, hx, hy]
  | single p c =>
    rw [siteChannelOp_single, siteChannelOp_smul, siteChannelOp_single]
    congr 1
    unfold applySiteChannel
    have haux : ∀ (l : List ℤ) (acc : LocalOpInf),
        siteChannelOp f (l.foldl (fun a j => localMul a (g j (p j))) acc) =
          l.foldl (fun a j => localMul a (siteChannelOp f (g j (p j)))) (siteChannelOp f acc) := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons j l ih =>
        intro acc; simp only [List.foldl_cons, ih, siteChannelOp_localMul f hf hmulf]
    rw [haux]
    have h1 : siteChannelOp f (Finsupp.single 0 1) = Finsupp.single 0 1 := siteChannelOp_one f
    rw [h1]

/-- Single-site verification for `conjKbSite b`. -/
lemma isSingleSite_conjKbSite (b : ℝ) : IsSingleSite (conjKbSite b) := by
  constructor
  · intro j; rfl
  · intro j a q hq k hkj
    have hne_site : ∀ (x : Fin 4), x ≠ 0 → pauliSite j x k = 0 := fun x _ => by
      unfold pauliSite; split_ifs <;> simp [hkj]
    fin_cases a <;>
      simp [conjKbSite, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hq
    · subst hq; simp
    · subst hq; exact hne_site 1 (by decide)
    · by_cases h1 : pauliSite j 2 = q
      · rw [← h1]; exact hne_site 2 (by decide)
      · by_cases h2 : pauliSite j 3 = q
        · rw [← h2]; exact hne_site 3 (by decide)
        · exact absurd (by simp [h1, h2]) hq
    · by_cases h1 : pauliSite j 2 = q
      · rw [← h1]; exact hne_site 2 (by decide)
      · by_cases h2 : pauliSite j 3 = q
        · rw [← h2]; exact hne_site 3 (by decide)
        · exact absurd (by simp [h1, h2]) hq

/-- Single-site verification for `conjFhSite h`. -/
lemma isSingleSite_conjFhSite (h : ℝ) : IsSingleSite (conjFhSite h) := by
  constructor
  · intro j; rfl
  · intro j a q hq k hkj
    have hne_site : ∀ (x : Fin 4), x ≠ 0 → pauliSite j x k = 0 := fun x _ => by
      unfold pauliSite; split_ifs <;> simp [hkj]
    fin_cases a <;>
      simp [conjFhSite, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hq
    · subst hq; simp
    · by_cases h1 : pauliSite j 1 = q
      · rw [← h1]; exact hne_site 1 (by decide)
      · by_cases h2 : pauliSite j 2 = q
        · rw [← h2]; exact hne_site 2 (by decide)
        · exact absurd (by simp [h1, h2]) hq
    · by_cases h1 : pauliSite j 1 = q
      · rw [← h1]; exact hne_site 1 (by decide)
      · by_cases h2 : pauliSite j 2 = q
        · rw [← h2]; exact hne_site 2 (by decide)
        · exact absurd (by simp [h1, h2]) hq
    · subst hq; exact hne_site 3 (by decide)

lemma pauliStringMul_pauliSite_same_site (j : ℤ) (a b : Fin 4) :
    pauliStringMul (pauliSite j a) (pauliSite j b) =
      (pauliMulPhase a b, pauliSite j (pauliMulIdx a b)) := by
  refine Prod.ext ?_ ?_
  · rw [pauliStringMul_pauliSite_right]
    by_cases ha : a = 0
    · simp [pauliSite, ha, pauliMulPhase]
    · simp [pauliSite, ha]
  · ext k
    rw [pauliStringMul_snd_apply]
    by_cases hkj : k = j
    · subst hkj
      fin_cases a <;> fin_cases b <;> simp [pauliSite, pauliMulIdx]
    · unfold pauliSite; split_ifs <;> simp [hkj, pauliMulIdx_zero_left]

lemma conjKbSite_localMul (b : ℝ) (j : ℤ) (a₁ a₂ : Fin 4) :
    localMul (conjKbSite b j a₁) (conjKbSite b j a₂) =
      pauliMulPhase a₁ a₂ • conjKbSite b j (pauliMulIdx a₁ a₂) := by
  have hc2s2 : Complex.cos ((b : ℂ) * 2) ^ 2 + Complex.sin ((b : ℂ) * 2) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq ((b : ℂ) * 2)
  fin_cases a₁ <;> fin_cases a₂ <;>
    simp [conjKbSite, pauliMulPhase, pauliMulIdx, localMul_add_left, localMul_add_right,
          localMul_neg_left, localMul_neg_right,
          localMul_single_single, pauliStringMul_pauliSite_same_site, pauliSite_zero,
          pauliStringMul_zero_left, pauliStringMul_zero_right, smul_add] <;>
    ext p <;>
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_apply] <;>
    split_ifs <;>
    first
    | rfl
    | (ring_nf; try simp only [Complex.cos_sq_add_sin_sq, Complex.sin_sq_add_cos_sq])
  all_goals
    try ring_nf
    first
    | linear_combination hc2s2 * Complex.I
    | linear_combination -hc2s2 * Complex.I

lemma conjFhSite_localMul (h : ℝ) (j : ℤ) (a₁ a₂ : Fin 4) :
    localMul (conjFhSite h j a₁) (conjFhSite h j a₂) =
      pauliMulPhase a₁ a₂ • conjFhSite h j (pauliMulIdx a₁ a₂) := by
  have hc2s2 : Complex.cos ((h : ℂ) * 2) ^ 2 + Complex.sin ((h : ℂ) * 2) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq ((h : ℂ) * 2)
  fin_cases a₁ <;> fin_cases a₂ <;>
    simp [conjFhSite, pauliMulPhase, pauliMulIdx, localMul_add_left, localMul_add_right,
          localMul_neg_left, localMul_neg_right,
          localMul_single_single, pauliStringMul_pauliSite_same_site, pauliSite_zero,
          pauliStringMul_zero_left, pauliStringMul_zero_right, smul_add] <;>
    ext p <;>
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_apply] <;>
    split_ifs <;>
    first
    | rfl
    | (ring_nf; try simp only [Complex.cos_sq_add_sin_sq, Complex.sin_sq_add_cos_sq])
  all_goals
    try ring_nf
    first
    | linear_combination hc2s2 * Complex.I
    | linear_combination -hc2s2 * Complex.I

lemma conjKbSite_localStar (b : ℝ) (j : ℤ) (a : Fin 4) :
    localStar (conjKbSite b j a) = conjKbSite b j a := by
  have hcc : starRingEnd ℂ (Real.cos (2 * b) : ℂ) = (Real.cos (2 * b) : ℂ) :=
    Complex.conj_ofReal _
  have hcs : starRingEnd ℂ (Real.sin (2 * b) : ℂ) = (Real.sin (2 * b) : ℂ) :=
    Complex.conj_ofReal _
  fin_cases a <;>
    simp only [conjKbSite, localStar_add, localStar_single, map_neg, hcc, hcs, map_one]

lemma conjFhSite_localStar (h : ℝ) (j : ℤ) (a : Fin 4) :
    localStar (conjFhSite h j a) = conjFhSite h j a := by
  have hcc : starRingEnd ℂ (Real.cos (2 * h) : ℂ) = (Real.cos (2 * h) : ℂ) :=
    Complex.conj_ofReal _
  have hcs : starRingEnd ℂ (Real.sin (2 * h) : ℂ) = (Real.sin (2 * h) : ℂ) :=
    Complex.conj_ofReal _
  fin_cases a <;>
    simp only [conjFhSite, localStar_add, localStar_single, map_neg, hcc, hcs, map_one]

noncomputable def conjK (b : ℝ) : LocalOpInf → LocalOpInf := siteChannelOp (conjKbSite b)
noncomputable def conjF (h : ℝ) : LocalOpInf → LocalOpInf := siteChannelOp (conjFhSite h)
noncomputable def conjM (b h : ℝ) (A : LocalOpInf) : LocalOpInf := conjF h (conjK b A)
noncomputable def conjMInv (b h : ℝ) (A : LocalOpInf) : LocalOpInf := conjK (-b) (conjF (-h) A)
noncomputable def alphaOp (b h : ℝ) (A : LocalOpInf) : LocalOpInf := conjD (conjM b h A)
noncomputable def alphaInv (b h : ℝ) (A : LocalOpInf) : LocalOpInf := conjMInv b h (conjD A)

/-- `conjF h` commutes with `conjD` because `F` is diagonal in Z and preserves `isInPlane`. -/
lemma conjF_conjD (h : ℝ) (A : LocalOpInf) :
    conjF h (conjD A) = conjD (conjF h A) := by
  have hfh_plane : ∀ (j : ℤ) (a : Fin 4) (q : PauliStringInf),
      q ∈ (conjFhSite h j a).support → isInPlane (q j) = isInPlane a := by
    intro j a q hq
    fin_cases a <;>
      simp [conjFhSite, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply] at hq
    · subst hq; simp [isInPlane]
    · by_cases h1 : pauliSite j 1 = q
      · rw [← h1]; simp [pauliSite, isInPlane]
      · by_cases h2 : pauliSite j 2 = q
        · rw [← h2]; simp [pauliSite, isInPlane]
        · exact absurd (by simp [h1, h2]) hq
    · by_cases h1 : pauliSite j 1 = q
      · rw [← h1]; simp [pauliSite, isInPlane]
      · by_cases h2 : pauliSite j 2 = q
        · rw [← h2]; simp [pauliSite, isInPlane]
        · exact absurd (by simp [h1, h2]) hq
    · subst hq; simp [pauliSite, isInPlane]
  have hfh_support_plane : ∀ (p q : PauliStringInf),
      q ∈ (applySiteChannel (conjFhSite h) p).support → ∀ k, isInPlane (q k) = isInPlane (p k) := by
    intro p q hq k
    rw [applySiteChannel_eq_foldl_of_subset (conjFhSite h) (isSingleSite_conjFhSite h) p
          (insert k p.support) (Finset.subset_insert k _)] at hq
    have haux : ∀ (l : List ℤ), l.Nodup → ∀ (acc : LocalOpInf),
        (∀ r ∈ acc.support, ∀ x, isInPlane (r x) = if x ∈ l then false else isInPlane (p x)) →
        ∀ r ∈ (l.foldl (fun a j => localMul a (conjFhSite h j (p j))) acc).support,
          ∀ x, isInPlane (r x) = isInPlane (p x) := by
      intro l
      induction l with
      | nil => intro _ acc hacc r hr x; simpa using hacc r hr x
      | cons j l ih =>
        intro hnd acc hacc r hr x
        have hjnot : j ∉ l := (List.nodup_cons.mp hnd).1
        have hlnd : l.Nodup := (List.nodup_cons.mp hnd).2
        simp only [List.foldl_cons] at hr
        apply ih hlnd _ ?_ r hr x
        intro u hu y
        rcases localMul_mem_support hu with ⟨q1, hq1, q2, hq2, hueq⟩
        rw [hueq, pauliStringMul_snd_apply]
        by_cases hyj : y = j
        · subst hyj
          have h1 : isInPlane (q1 y) = false := by simpa using hacc q1 hq1 y
          have h2 : isInPlane (q2 y) = isInPlane (p y) := hfh_plane y (p y) q2 hq2
          rw [ite_eq_right hjnot]
          have : q1 y = 0 ∨ q1 y = 3 := by
            generalize q1 y = a at h1; fin_cases a <;> simp_all [isInPlane]
          rcases this with hz | hz
          · simp [hz, pauliMulIdx_zero_left, h2]
          · simp [hz]; generalize q2 y = b at h2; fin_cases b <;> simp_all [isInPlane, pauliMulIdx]
        · have h2 : q2 y = 0 := (isSingleSite_conjFhSite h).2 j (p j) q2 hq2 y hyj
          simp only [h2, pauliMulIdx_zero_right]
          have h1 := hacc q1 hq1 y
          simpa [hyj] using h1
    exact haux ((insert k p.support).sort (· ≤ ·)) ((insert k p.support).sort_nodup _) oneOp
      (fun r hr x => by
        have hr0 : r = 0 := by simpa [oneOp, Finsupp.mem_support_iff, Finsupp.single_apply] using hr
        rw [hr0]
        split_ifs with hx
        · simp [isInPlane]
        · have : p x = 0 := Finsupp.notMem_support_iff.mp fun h =>
            hx (by simpa [Finset.mem_sort] using Finset.mem_insert_of_mem h)
          simp [this, isInPlane])
      q hq k
  have hsingle : ∀ (p : PauliStringInf),
      conjF h (conjDPauli p) = conjD (applySiteChannel (conjFhSite h) p) := by
    intro p
    set B := p.support ∪ p.support.image (· - 1)
    let bondOp : ℤ → LocalOpInf := fun j =>
      if isInPlane (p j) != isInPlane (p (j + 1)) then
        Complex.I • localMul (pauliOp j 3) (pauliOp (j + 1) 3)
      else oneOp
    have hconjF_bond : ∀ j, conjF h (bondOp j) = bondOp j := by
      intro j; unfold bondOp; split_ifs
      · rw [conjF, siteChannelOp_smul,
            siteChannelOp_localMul _ (isSingleSite_conjFhSite h) (conjFhSite_localMul h),
            siteChannelOp_pauliOp _ (isSingleSite_conjFhSite h),
            siteChannelOp_pauliOp _ (isSingleSite_conjFhSite h)]
        rfl
      · exact siteChannelOp_one _
    have hbond_step : ∀ (l : List ℤ) (q : PauliStringInf),
        (∀ k, isInPlane (q k) = isInPlane (p k)) →
        Finsupp.single (applyBonds l q).2 (applyBonds l q).1 =
          l.foldl (fun acc j => localMul acc (bondOp j)) (Finsupp.single q 1) := by
      intro l
      induction l with
      | nil => intro q _; simp [applyBonds]
      | cons j l ih =>
        intro q hqp
        rw [applyBonds_cons]
        have hstep : Finsupp.single (conjDBond j q).2 (conjDBond j q).1 =
            localMul (Finsupp.single q 1) (bondOp j) := by
          unfold conjDBond bondOp
          rw [hqp j, hqp (j + 1)]
          split_ifs with hact
          · rw [localMul_smul_right, pauliOp, pauliOp, ← localMul_assoc,
                localMul_single_single, localMul_single_single, Finsupp.smul_single]
            simp only [smul_eq_mul, one_mul]
            congr 1; ring
          · exact (localMul_one_right (Finsupp.single q 1)).symm
        have hqp' : ∀ k, isInPlane ((conjDBond j q).2 k) = isInPlane (p k) := fun k => by
          rw [conjDBond_isInPlane, hqp]
        have hfold_smul : ∀ (xs : List ℤ) (c : ℂ) (A : LocalOpInf),
            xs.foldl (fun acc r => localMul acc (bondOp r)) (c • A) =
              c • xs.foldl (fun acc r => localMul acc (bondOp r)) A := by
          intro xs; induction xs with
          | nil => intro c A; rfl
          | cons r xs ihx =>
            intro c A; simp only [List.foldl_cons, localMul_smul_left, ihx]
        simp only [List.foldl_cons]
        rw [← hstep,
            show Finsupp.single (conjDBond j q).2 (conjDBond j q).1 =
              (conjDBond j q).1 • Finsupp.single (conjDBond j q).2 1 by
              rw [Finsupp.smul_single]; simp,
            hfold_smul, ← ih _ hqp', Finsupp.smul_single]
        simp
    have hconjD_eq_fold : ∀ (q : PauliStringInf),
        q.support ⊆ p.support →
        (∀ k, isInPlane (q k) = isInPlane (p k)) →
        conjDPauli q =
          (B.sort (· ≤ ·)).foldl (fun acc j => localMul acc (bondOp j)) (Finsupp.single q 1) := by
      intro q hqsub hqp
      rw [conjDPauli_eq_single_pair, conjDPauliPair_eq_applyBonds_of_subset (S := B) (by
        intro j hj
        by_cases h1 : j ∈ q.support
        · exact Finset.mem_union_left _ (hqsub h1)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨j + 1, hqsub (by
              rcases Finset.mem_union.mp hj with h | h
              · exact absurd h h1
              · rcases Finset.mem_image.mp h with ⟨x, hx, hxj⟩
                have : x = j + 1 := by omega
                rwa [this] at hx), by ring⟩))]
      exact hbond_step (B.sort (· ≤ ·)) q hqp
    have hlin : ∀ (l : List ℤ) (A : LocalOpInf),
        conjF h (l.foldl (fun acc j => localMul acc (bondOp j)) A) =
          l.foldl (fun acc j => localMul acc (bondOp j)) (conjF h A) := by
      intro l
      induction l with
      | nil => intro A; rfl
      | cons j l ih =>
        intro A
        simp only [List.foldl_cons]
        rw [ih, conjF, siteChannelOp_localMul _ (isSingleSite_conjFhSite h) (conjFhSite_localMul h)]
        rw [show siteChannelOp (conjFhSite h) (bondOp j) = bondOp j from hconjF_bond j]
    rw [conjDPauli_eq_single_pair p]
    rw [show Finsupp.single (conjDPauliPair p).2 (conjDPauliPair p).1 =
          (B.sort (· ≤ ·)).foldl (fun acc j => localMul acc (bondOp j)) (Finsupp.single p 1) from by
        rw [← conjDPauli_eq_single_pair p]; exact hconjD_eq_fold p Finset.Subset.rfl (fun _ => rfl)]
    rw [hlin]
    have hF_single : conjF h (Finsupp.single p 1) = applySiteChannel (conjFhSite h) p := by
      rw [conjF, siteChannelOp_single, one_smul]
    rw [hF_single]
    have hexpand : ∀ (A : LocalOpInf),
        (∀ q ∈ A.support, q.support ⊆ p.support ∧ ∀ k, isInPlane (q k) = isInPlane (p k)) →
        conjD A = (B.sort (· ≤ ·)).foldl (fun acc j => localMul acc (bondOp j)) A := by
      intro A hA
      have hfold_add : ∀ (l : List ℤ) (X Y : LocalOpInf),
          l.foldl (fun acc j => localMul acc (bondOp j)) (X + Y) =
            l.foldl (fun acc j => localMul acc (bondOp j)) X +
            l.foldl (fun acc j => localMul acc (bondOp j)) Y := by
        intro l; induction l with
        | nil => intro X Y; rfl
        | cons j l ih => intro X Y; simp only [List.foldl_cons, localMul_add_left, ih]
      have hfold_zero : ∀ (l : List ℤ),
          l.foldl (fun acc j => localMul acc (bondOp j)) 0 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons j l ih => simp only [List.foldl_cons, localMul_zero_left, ih]
      have hfold_smul : ∀ (l : List ℤ) (c : ℂ) (X : LocalOpInf),
          l.foldl (fun acc j => localMul acc (bondOp j)) (c • X) =
            c • l.foldl (fun acc j => localMul acc (bondOp j)) X := by
        intro l; induction l with
        | nil => intro c X; rfl
        | cons j l ih => intro c X; simp only [List.foldl_cons, localMul_smul_left, ih]
      have hsum_eq : A = A.support.sum fun q => A q • Finsupp.single q 1 := by
        ext r; simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases hr : r ∈ A.support
        · rw [Finset.sum_eq_single r]
          · simp
          · intro q _ hqr; simp [hqr]
          · intro h; exact absurd hr h
        · rw [Finset.sum_eq_zero]
          · exact Finsupp.notMem_support_iff.mp hr
          · intro q hq; have : q ≠ r := fun h => hr (h ▸ hq); simp [this]
      rw [hsum_eq]
      have hD_sum : ∀ (s : Finset PauliStringInf),
          (∀ q ∈ s, q.support ⊆ p.support ∧ ∀ k, isInPlane (q k) = isInPlane (p k)) →
          conjD (s.sum fun q => A q • Finsupp.single q 1) =
            (B.sort (· ≤ ·)).foldl (fun acc j => localMul acc (bondOp j))
              (s.sum fun q => A q • Finsupp.single q 1) := by
        intro s
        induction s using Finset.induction with
        | empty => intro _; simp [conjD_zero, hfold_zero]
        | insert q s hq ih =>
          intro hs
          rw [Finset.sum_insert hq, conjD_add, hfold_add, conjD_smul, conjD_single, one_smul,
              hfold_smul,
              hconjD_eq_fold q (hs q (Finset.mem_insert_self q s)).1
                (hs q (Finset.mem_insert_self q s)).2,
              ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))]
      exact hD_sum A.support hA
    exact (hexpand _ (fun q hq =>
      ⟨applySiteChannel_support_subset (conjFhSite h) (isSingleSite_conjFhSite h) p p.support Finset.Subset.rfl q hq,
       hfh_support_plane p q hq⟩)).symm
  induction A using Finsupp.induction_linear with
  | zero => simp [conjF, siteChannelOp_zero, conjD_zero]
  | add x y hx hy => rw [conjD_add, conjF, siteChannelOp_add, siteChannelOp_add, conjD_add]; exact congrArg₂ (· + ·) hx hy
  | single p c =>
    rw [conjD_single, conjF, siteChannelOp_smul, siteChannelOp_single, conjD_smul]
    congr 1
    exact hsingle p

lemma heisenbergUbhInf_eq_alphaOp (b h : ℝ) (A : LocalOpInf) :
    heisenbergUbhInf b h A = alphaOp b h A := by
  change conjF h (conjD (conjK b A)) = conjD (conjF h (conjK b A))
  exact conjF_conjD h (conjK b A)

/-! ### Section 8b: Algebraic properties of `conjK`, `conjF`, `conjM`, `alphaOp` -/

lemma conjK_zero (b : ℝ) : conjK b 0 = 0 := siteChannelOp_zero _
lemma conjK_add (b : ℝ) (A B : LocalOpInf) : conjK b (A + B) = conjK b A + conjK b B :=
  siteChannelOp_add _ A B
lemma conjK_smul (b : ℝ) (c : ℂ) (A : LocalOpInf) : conjK b (c • A) = c • conjK b A :=
  siteChannelOp_smul _ c A
lemma conjK_sub (b : ℝ) (A B : LocalOpInf) : conjK b (A - B) = conjK b A - conjK b B := by
  rw [sub_eq_add_neg, conjK_add, ← neg_one_smul ℂ B, conjK_smul, neg_one_smul, ← sub_eq_add_neg]
lemma conjK_one (b : ℝ) : conjK b oneOp = oneOp := siteChannelOp_one _
lemma conjK_pauliOp (b : ℝ) (j : ℤ) (a : Fin 4) : conjK b (pauliOp j a) = conjKbSite b j a :=
  siteChannelOp_pauliOp _ (isSingleSite_conjKbSite b) j a
lemma conjK_localMul (b : ℝ) (A B : LocalOpInf) :
    conjK b (localMul A B) = localMul (conjK b A) (conjK b B) :=
  siteChannelOp_localMul _ (isSingleSite_conjKbSite b) (conjKbSite_localMul b) A B
lemma conjK_localStar (b : ℝ) (A : LocalOpInf) :
    conjK b (localStar A) = localStar (conjK b A) :=
  siteChannelOp_localStar _ (isSingleSite_conjKbSite b) (conjKbSite_localStar b) A

lemma conjF_zero (h : ℝ) : conjF h 0 = 0 := siteChannelOp_zero _
lemma conjF_add (h : ℝ) (A B : LocalOpInf) : conjF h (A + B) = conjF h A + conjF h B :=
  siteChannelOp_add _ A B
lemma conjF_smul (h : ℝ) (c : ℂ) (A : LocalOpInf) : conjF h (c • A) = c • conjF h A :=
  siteChannelOp_smul _ c A
lemma conjF_sub (h : ℝ) (A B : LocalOpInf) : conjF h (A - B) = conjF h A - conjF h B := by
  rw [sub_eq_add_neg, conjF_add, ← neg_one_smul ℂ B, conjF_smul, neg_one_smul, ← sub_eq_add_neg]
lemma conjF_one (h : ℝ) : conjF h oneOp = oneOp := siteChannelOp_one _
lemma conjF_pauliOp (h : ℝ) (j : ℤ) (a : Fin 4) : conjF h (pauliOp j a) = conjFhSite h j a :=
  siteChannelOp_pauliOp _ (isSingleSite_conjFhSite h) j a
lemma conjF_localMul (h : ℝ) (A B : LocalOpInf) :
    conjF h (localMul A B) = localMul (conjF h A) (conjF h B) :=
  siteChannelOp_localMul _ (isSingleSite_conjFhSite h) (conjFhSite_localMul h) A B
lemma conjF_localStar (h : ℝ) (A : LocalOpInf) :
    conjF h (localStar A) = localStar (conjF h A) :=
  siteChannelOp_localStar _ (isSingleSite_conjFhSite h) (conjFhSite_localStar h) A


end AlphaOp
end StrongETHCircuits.NoLocalCons
