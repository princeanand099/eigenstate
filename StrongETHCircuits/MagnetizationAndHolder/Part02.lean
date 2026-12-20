import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder.Part01

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits
lemma tauUhInf_Z (h : ℝ) (j : ℤ) :
    tauUhInf h (Finsupp.single (pauliSite j 3) 1) =
      Finsupp.single (pauliSite (j - 1) 3 + pauliSite j 1 + pauliSite (j + 1) 3) (-(Real.sin (2 * h) : ℂ)) +
      Finsupp.single (pauliSite (j - 1) 3 + pauliSite j 2 + pauliSite (j + 1) 3) (-(Real.cos (2 * h) : ℂ)) := by
  rw [tauUhInf_single_comp, applySiteChannel_singleton _ j (by decide), conjKbSite_pi_4]
  dsimp only
  rw [applyLinInf_single, one_smul, conjDPauli_inPlane j (Or.inr rfl), applyLinInf_single,
      applySiteChannel_triple _ (by omega : j - 1 < j) (by omega : j < j + 1)
        (by decide) (by decide) (by decide)]
  simp only [conjFhSite, localMul_add_left, localMul_add_right, localMul_single]
  have hd1 := pauliStringMul_pair_disj (by omega : j - 1 ≠ j) (a := 3) (b := 1) (by decide) (by decide)
  have hd2 := pauliStringMul_pair_disj (by omega : j - 1 ≠ j) (a := 3) (b := 2) (by decide) (by decide)
  have hd3 : (pauliStringMul (pauliSite (j - 1) 3 + pauliSite j 1) (pauliSite (j + 1) 3)).1 = 1 ∧
      (pauliStringMul (pauliSite (j - 1) 3 + pauliSite j 1) (pauliSite (j + 1) 3)).2 =
        pauliSite (j - 1) 3 + pauliSite j 1 + pauliSite (j + 1) 3 :=
    pauliStringMul_comm_disjoint _ _ (by
      rw [pauliSite_support_eq _ (by decide), Finset.disjoint_right]
      intro k hk1 hk2; rw [Finset.mem_singleton] at hk1; subst hk1
      rw [Finsupp.mem_support_iff, Finsupp.add_apply,
          pauliSite_apply_ne (by omega : j + 1 ≠ j - 1), pauliSite_apply_ne (by omega : j + 1 ≠ j)] at hk2
      simp at hk2)
  have hd4 : (pauliStringMul (pauliSite (j - 1) 3 + pauliSite j 2) (pauliSite (j + 1) 3)).1 = 1 ∧
      (pauliStringMul (pauliSite (j - 1) 3 + pauliSite j 2) (pauliSite (j + 1) 3)).2 =
        pauliSite (j - 1) 3 + pauliSite j 2 + pauliSite (j + 1) 3 :=
    pauliStringMul_comm_disjoint _ _ (by
      rw [pauliSite_support_eq _ (by decide), Finset.disjoint_right]
      intro k hk1 hk2; rw [Finset.mem_singleton] at hk1; subst hk1
      rw [Finsupp.mem_support_iff, Finsupp.add_apply,
          pauliSite_apply_ne (by omega : j + 1 ≠ j - 1), pauliSite_apply_ne (by omega : j + 1 ≠ j)] at hk2
      simp at hk2)
  rw [hd1.1, hd1.2, hd2.1, hd2.2]
  simp only [hd3.1, hd3.2, hd4.1, hd4.2, smul_add, Finsupp.smul_single]
  simp

lemma tauUhInf_ZY (h : ℝ) (j : ℤ) :
    tauUhInf h (Finsupp.single (pauliSite j 3 + pauliSite (j + 1) 2) 1) =
      Finsupp.single (pauliSite (j - 1) 3 + pauliSite j 1) (Real.sin (2 * h) : ℂ) +
      Finsupp.single (pauliSite (j - 1) 3 + pauliSite j 2) (Real.cos (2 * h) : ℂ) := by
  rw [tauUhInf_single_comp, applySiteChannel_pair _ (by omega : j < j + 1) (by decide) (by decide),
      conjKbSite_pi_4, conjKbSite_pi_4]
  dsimp only
  rw [localMul_single]
  have hd := pauliStringMul_pair_disj (by omega : j ≠ j + 1) (a := 2) (b := 3) (by decide) (by decide)
  rw [hd.1, hd.2, mul_one, mul_neg, one_mul, applyLinInf_single,
      conjDPauli_inPlane_Z j (Or.inr rfl), applyLinInf_smul, applyLinInf_single,
      applySiteChannel_pair _ (by omega : j - 1 < j) (by decide) (by decide)]
  simp only [conjFhSite, localMul_add_right, localMul_single]
  have hd1 := pauliStringMul_pair_disj (by omega : j - 1 ≠ j) (a := 3) (b := 1) (by decide) (by decide)
  have hd2 := pauliStringMul_pair_disj (by omega : j - 1 ≠ j) (a := 3) (b := 2) (by decide) (by decide)
  rw [hd1.1, hd1.2, hd2.1, hd2.2]
  simp [smul_add]

lemma tauUhInf_XY (h : ℝ) (j : ℤ) :
    tauUhInf h (Finsupp.single (pauliSite j 1 + pauliSite (j + 1) 2) 1) =
      Finsupp.single (pauliSite (j - 1) 3 + pauliSite j 1) (Real.cos (2 * h) : ℂ) +
      Finsupp.single (pauliSite (j - 1) 3 + pauliSite j 2) (-(Real.sin (2 * h) : ℂ)) := by
  rw [tauUhInf_single_comp, applySiteChannel_pair _ (by omega : j < j + 1) (by decide) (by decide),
      conjKbSite_pi_4, conjKbSite_pi_4]
  dsimp only
  rw [localMul_single]
  have hd := pauliStringMul_pair_disj (by omega : j ≠ j + 1) (a := 1) (b := 3) (by decide) (by decide)
  rw [hd.1, hd.2, mul_one, mul_neg, one_mul, applyLinInf_single,
      conjDPauli_inPlane_Z j (Or.inl rfl), applyLinInf_smul, applyLinInf_single,
      applySiteChannel_pair _ (by omega : j - 1 < j) (by decide) (by decide)]
  simp only [conjFhSite, localMul_add_right, localMul_single]
  have hd1 := pauliStringMul_pair_disj (by omega : j - 1 ≠ j) (a := 3) (b := 1) (by decide) (by decide)
  have hd2 := pauliStringMul_pair_disj (by omega : j - 1 ≠ j) (a := 3) (b := 2) (by decide) (by decide)
  rw [hd1.1, hd1.2, hd2.1, hd2.2]
  simp [smul_add]

/-! ## 2. Rank-One Invariant-State Bound (`thm:rank1`) and Equality at `h ∈ πℤ` -/

lemma lambdaBound_le_half (h : ℝ) : lambdaBound h ≤ 1 / 2 := by
  unfold lambdaBound
  have hs : 0 ≤ |Real.sin h| := abs_nonneg _
  have hfrac : (1 + |Real.sin h|) / (1 + 3 * |Real.sin h|) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hsq : Real.sqrt ((1 + |Real.sin h|) / (1 + 3 * |Real.sin h|)) ≤ 1 := by
    calc Real.sqrt ((1 + |Real.sin h|) / (1 + 3 * |Real.sin h|))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hfrac
      _ = 1 := Real.sqrt_one
  linarith

lemma lambdaBound_eq_half_of_sin_zero {h : ℝ} (hs : Real.sin h = 0) :
    lambdaBound h = 1 / 2 := by
  simp [lambdaBound, hs]

/-! ### Auxiliary lemmas for `ω(X_0) = ω(Z_0 Z_1) = ω(Y_0 Y_1) = 0` via edge invariant -/

def InPauliSpanInf (P : PauliStringInf → Prop) (A : LocalOpInf) : Prop :=
  ∀ p ∈ A.support, P p

lemma InPauliSpanInf.zero (P : PauliStringInf → Prop) : InPauliSpanInf P 0 := by
  intro p hp; simp at hp

lemma InPauliSpanInf.single {P : PauliStringInf → Prop} {p : PauliStringInf} (c : ℂ) (hp : P p) :
    InPauliSpanInf P (Finsupp.single p c) := by
  intro q hq
  rw [Finsupp.mem_support_iff] at hq
  by_cases h : p = q
  · subst h; exact hp
  · exfalso; apply hq; exact Finsupp.single_eq_of_ne (Ne.symm h)

lemma InPauliSpanInf.add {P : PauliStringInf → Prop} {A B : LocalOpInf}
    (hA : InPauliSpanInf P A) (hB : InPauliSpanInf P B) :
    InPauliSpanInf P (A + B) := by
  intro p hp
  have hsub := Finsupp.support_add hp
  rcases Finset.mem_union.mp hsub with h | h
  · exact hA p h
  · exact hB p h

lemma InPauliSpanInf.smul {P : PauliStringInf → Prop} (c : ℂ) {A : LocalOpInf}
    (hA : InPauliSpanInf P A) : InPauliSpanInf P (c • A) := by
  intro p hp; exact hA p (Finsupp.support_smul hp)

lemma InPauliSpanInf.mono {P Q : PauliStringInf → Prop} {A : LocalOpInf}
    (hPQ : ∀ p, P p → Q p) (hA : InPauliSpanInf P A) : InPauliSpanInf Q A :=
  fun p hp => hPQ p (hA p hp)

lemma InPauliSpanInf.localMul {P Q R : PauliStringInf → Prop} {A B : LocalOpInf}
    (hA : InPauliSpanInf P A) (hB : InPauliSpanInf Q B)
    (hPQ : ∀ p q, P p → Q q → R (pauliStringMul p q).2) :
    InPauliSpanInf R (localMul A B) := by
  intro r hr
  rw [Finsupp.mem_support_iff] at hr
  unfold StrongETHCircuits.localMul at hr
  rw [Finsupp.sum_apply] at hr
  by_contra hnr
  apply hr
  apply Finset.sum_eq_zero
  intro p hp
  dsimp only
  rw [Finsupp.sum_apply]
  apply Finset.sum_eq_zero
  intro q hq
  dsimp only
  have hrne : r ≠ (pauliStringMul p q).2 := fun heq => hnr (heq ▸ hPQ p q (hA p hp) (hB q hq))
  exact Finsupp.single_eq_of_ne hrne

/-! ### Exact sitewise specification of `conjDPauli` -/

lemma foldl_zz_single (p : PauliStringInf) (L : List ℤ) (ph : ℂ) (q : PauliStringInf)
    (hph : ‖ph‖ = 1) :
    ∃ (ph' : ℂ) (z : PauliStringInf),
      ‖ph'‖ = 1 ∧
      (∀ m : ℤ, z m = if (L.countP fun j =>
          (isInPlane (p j) != isInPlane (p (j + 1))) && (j == m || j + 1 == m)) % 2 = 1
        then 3 else 0) ∧
      L.foldl
        (fun acc j =>
          if isInPlane (p j) != isInPlane (p (j + 1)) then
            localMul acc (Finsupp.single (pauliSite j 3 + pauliSite (j + 1) 3) Complex.I)
          else acc)
        (Finsupp.single q ph) =
      Finsupp.single (pauliStringMul q z).2 ph' := by
  induction L generalizing ph q with
  | nil =>
    refine ⟨ph, 0, hph, fun m => by simp, ?_⟩
    simp [pauliStringMul_zero_right]
  | cons j t ih =>
    simp only [List.foldl_cons]
    by_cases hcond : (isInPlane (p j) != isInPlane (p (j + 1))) = true
    · rw [ite_eq_left hcond, localMul_single]
      set q1 := (pauliStringMul q (pauliSite j 3 + pauliSite (j + 1) 3)).2
      set ph1 := ph * Complex.I * (pauliStringMul q (pauliSite j 3 + pauliSite (j + 1) 3)).1
      have hph1 : ‖ph1‖ = 1 := by
        simp only [ph1, norm_mul, hph, Complex.norm_I, one_mul]
        rw [pauliStringMul_fst_eq_prod _ _ Finset.Subset.rfl, norm_prod]
        exact Finset.prod_eq_one fun k _ => pauliMulPhase_unit _ _
      obtain ⟨ph', z, hph', hz, heq⟩ := ih ph1 q1 hph1
      refine ⟨ph', (pauliStringMul (pauliSite j 3 + pauliSite (j + 1) 3) z).2, hph', ?_, ?_⟩
      · intro m
        rw [pauliStringMul_snd_apply, hz m, List.countP_cons, hcond]
        simp only [Bool.true_and]
        by_cases hm : (j == m || j + 1 == m) = true
        · have hm' : m = j ∨ m = j + 1 := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hm
            rcases hm with h | h <;> [exact Or.inl h.symm; exact Or.inr (by omega)]
          have hzval : (pauliSite j 3 + pauliSite (j + 1) 3) m = 3 := by
            rcases hm' with rfl | rfl
            · simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : m ≠ m + 1)]
            · simp [Finsupp.add_apply, pauliSite_apply_ne (by omega : j + 1 ≠ j), pauliSite_apply_self]
          rw [hzval, hm, ite_eq_left rfl]
          set c := t.countP fun x => (isInPlane (p x) != isInPlane (p (x + 1))) && (x == m || x + 1 == m)
          by_cases hc : c % 2 = 1
          · rw [ite_eq_left hc, ite_eq_right (by omega : ¬(c + 1) % 2 = 1)]; rfl
          · rw [ite_eq_right hc, ite_eq_left (by omega : (c + 1) % 2 = 1)]; rfl
        · have hm' : m ≠ j ∧ m ≠ j + 1 := by
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hm
            exact ⟨fun h => hm.1 h.symm, fun h => hm.2 (by omega)⟩
          have hzval : (pauliSite j 3 + pauliSite (j + 1) 3) m = 0 := by
            simp [Finsupp.add_apply, pauliSite_apply_ne hm'.1, pauliSite_apply_ne hm'.2]
          rw [hzval, pauliMulIdx_zero_left]
          simp [hm]
      · rw [heq]
        have hstr := (pauliStringMul_assoc q (pauliSite j 3 + pauliSite (j + 1) 3) z).2
        rw [show q1 = (pauliStringMul q (pauliSite j 3 + pauliSite (j + 1) 3)).2 from rfl, hstr]
    · rw [ite_eq_right hcond]
      obtain ⟨ph', z, hph', hz, heq⟩ := ih ph q hph
      refine ⟨ph', z, hph', ?_, heq⟩
      intro m
      rw [hz m, List.countP_cons]
      have hfalse : (isInPlane (p j) != isInPlane (p (j + 1))) = false :=
        Bool.eq_false_iff.mpr hcond
      simp [hfalse]

lemma conjDPauli_spec (p : PauliStringInf) :
    ∃ (ph : ℂ) (q : PauliStringInf),
      ‖ph‖ = 1 ∧
      (∀ m : ℤ, q m =
        pauliMulIdx (p m) (if isInPlane (p (m - 1)) != isInPlane (p (m + 1)) then 3 else 0)) ∧
      conjDPauli p = Finsupp.single q ph := by
  rw [conjDPauli_eq_localMul]
  set B : Finset ℤ := p.support ∪ p.support.image (· - 1)
  set L : List ℤ := B.sort (· ≤ ·)
  obtain ⟨ph, z, hph, hz, heq⟩ := foldl_zz_single p L 1 p (by simp)
  refine ⟨ph, (pauliStringMul p z).2, hph, ?_, heq⟩
  intro m
  rw [pauliStringMul_snd_apply, hz m]
  congr 1
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_mem : ∀ x : ℤ, x ∈ L ↔ x ∈ B := fun x => Finset.mem_sort (· ≤ ·)
  have hmem_m1 : (isInPlane (p (m - 1)) != isInPlane (p m)) = true → m - 1 ∈ B := by
    intro h
    by_cases hp1 : p (m - 1) ≠ 0
    · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hp1)
    · push Not at hp1
      have hp2 : p m ≠ 0 := by
        intro h0; simp [hp1, h0, isInPlane] at h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finsupp.mem_support_iff.mpr hp2, rfl⟩)
  have hmem_m : (isInPlane (p m) != isInPlane (p (m + 1))) = true → m ∈ B := by
    intro h
    by_cases hp1 : p m ≠ 0
    · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hp1)
    · push Not at hp1
      have hp2 : p (m + 1) ≠ 0 := by
        intro h0; simp [hp1, h0, isInPlane] at h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m + 1, Finsupp.mem_support_iff.mpr hp2, by omega⟩)
  have hcount : L.countP (fun j => (isInPlane (p j) != isInPlane (p (j + 1))) && (j == m || j + 1 == m)) =
      (if (isInPlane (p (m - 1)) != isInPlane (p m)) = true then 1 else 0) +
      (if (isInPlane (p m) != isInPlane (p (m + 1))) = true then 1 else 0) := by
    rw [List.countP_eq_length_filter]
    have hcard : (L.filter (fun j => (isInPlane (p j) != isInPlane (p (j + 1))) && (j == m || j + 1 == m))).length =
        (B.filter (fun j => (isInPlane (p j) != isInPlane (p (j + 1))) && (j == m || j + 1 == m))).card := by
      rw [← List.toFinset_card_of_nodup (hL_nodup.filter _)]
      congr 1; ext x; simp [hL_mem]
    rw [hcard]
    have hset : B.filter (fun j => (isInPlane (p j) != isInPlane (p (j + 1))) && (j == m || j + 1 == m)) =
        (if (isInPlane (p (m - 1)) != isInPlane (p m)) = true then {m - 1} else ∅) ∪
        (if (isInPlane (p m) != isInPlane (p (m + 1))) = true then {m} else ∅) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨_, htr, rfl | hx⟩
        · exact Or.inr (by rw [ite_eq_left htr]; exact Finset.mem_singleton_self _)
        · have hx' : x = m - 1 := by omega
          subst hx'
          rw [show m - 1 + 1 = m by omega] at htr
          exact Or.inl (by rw [ite_eq_left htr]; exact Finset.mem_singleton_self _)
      · rintro (h | h)
        · split_ifs at h with htr
          · rw [Finset.mem_singleton] at h; subst h
            exact ⟨hmem_m1 htr, by rwa [show m - 1 + 1 = m by omega], Or.inr (by omega)⟩
          · simp at h
        · split_ifs at h with htr
          · rw [Finset.mem_singleton] at h; subst h
            exact ⟨hmem_m htr, htr, Or.inl rfl⟩
          · simp at h
    rw [hset, Finset.card_union_of_disjoint]
    · congr 1 <;> (split_ifs <;> simp)
    · split_ifs <;> simp
  rw [hcount]
  cases h1 : isInPlane (p (m - 1)) <;> cases h2 : isInPlane (p m) <;> cases h3 : isInPlane (p (m + 1)) <;>
    simp

lemma conjDPauli_support_bounds (p q : PauliStringInf) (_ph : ℂ) (a b : ℤ)
    (hspec : ∀ m : ℤ, q m = pauliMulIdx (p m) (if isInPlane (p (m - 1)) != isInPlane (p (m + 1)) then 3 else 0))
    (hp : ∀ m : ℤ, m < a ∨ b < m → p m = 0) :
    ∀ m : ℤ, m < a - 1 ∨ b + 1 < m → q m = 0 := by
  intro m hm
  rw [hspec m]
  have hm0 : p m = 0 := hp m (by omega)
  have hm1 : p (m - 1) = 0 := hp (m - 1) (by omega)
  have hm2 : p (m + 1) = 0 := hp (m + 1) (by omega)
  simp [hm0, hm1, hm2, isInPlane, pauliMulIdx]

lemma conjDPauli_right_edge (p q : PauliStringInf) (b : ℤ)
    (hspec : ∀ m : ℤ, q m = pauliMulIdx (p m) (if isInPlane (p (m - 1)) != isInPlane (p (m + 1)) then 3 else 0))
    (hp_out : ∀ m : ℤ, b < m → p m = 0)
    (hp_edge : isInPlane (p b) = true) :
    q (b + 1) = 3 := by
  rw [hspec (b + 1)]
  have h1 : p (b + 1) = 0 := hp_out (b + 1) (by omega)
  have h2 : p (b + 1 + 1) = 0 := hp_out (b + 1 + 1) (by omega)
  rw [show b + 1 - 1 = b by omega, h1, h2, hp_edge]
  simp [isInPlane, pauliMulIdx]

lemma applySiteChannel_in_span (f : ℤ → Fin 4 → LocalOpInf) (p : PauliStringInf)
    (a b : ℤ) (_P : PauliStringInf → Prop)
    (hf : ∀ j a', a' ≠ 0 → ∀ q ∈ (f j a').support,
      (∀ m, m ≠ j → q m = 0) ∧ (q j = 0 → False))
    (hp_out : ∀ m, m < a ∨ b < m → p m = 0) :
    InPauliSpanInf (fun q => ∀ m, m < a ∨ b < m → q m = 0) (applySiteChannel f p) := by
  unfold applySiteChannel
  have hgen : ∀ (L : List ℤ) (init : LocalOpInf),
      InPauliSpanInf (fun q => ∀ m, m < a ∨ b < m → q m = 0) init →
      (∀ j ∈ L, j ∈ p.support) →
      InPauliSpanInf (fun q => ∀ m, m < a ∨ b < m → q m = 0)
        (L.foldl (fun acc j => localMul acc (f j (p j))) init) := by
    intro L
    induction L with
    | nil => intro init hinit _; exact hinit
    | cons j t ih =>
      intro init hinit hmem
      simp only [List.foldl_cons]
      apply ih
      · exact InPauliSpanInf.localMul
          (P := fun q => ∀ m, m < a ∨ b < m → q m = 0)
          (Q := fun q => ∀ m, m < a ∨ b < m → q m = 0)
          (R := fun q => ∀ m, m < a ∨ b < m → q m = 0)
          hinit
          (fun q hq m hm =>
            have hj_supp : j ∈ p.support := hmem j (List.mem_cons_self ..)
            have hjp : p j ≠ 0 := Finsupp.mem_support_iff.mp hj_supp
            have hmj : m ≠ j := fun heq => by subst heq; exact hjp (hp_out m hm)
            (hf j (p j) hjp q hq).1 m hmj)
          (fun p1 p2 hp1 hp2 m hm => by
            rw [pauliStringMul_snd_apply, hp1 m hm, hp2 m hm, pauliMulIdx_zero_left])
      · intro x hx; exact hmem x (List.mem_cons_of_mem _ hx)
  apply hgen
  · exact InPauliSpanInf.single 1 (fun m _ => rfl)
  · intro x hx; exact (Finset.mem_sort (· ≤ ·)).mp hx

/-! ### `thm_rank1_equality`: Explicit period-2 stabilizer average at `h = kπ` -/

noncomputable def stabSingleVal (isEven : Bool) : Fin 4 → ℂ
  | 0 => 1
  | 3 => if isEven then 1 else 0
  | 2 => if isEven then 0 else -1
  | 1 => 0

noncomputable def stabSingleVec (isEven : Bool) : Fin 2 → ℂ :=
  if isEven then ![1, 0] else ![(1 / Real.sqrt 2 : ℂ), -Complex.I / (Real.sqrt 2 : ℂ)]

lemma expectVal1_stabSingleVec (isEven : Bool) (a : Fin 4) :
    expectVal1 (stabSingleVec isEven) (pauliMat a) = stabSingleVal isEven a := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  cases isEven <;> fin_cases a <;>
    simp [stabSingleVec, stabSingleVal, expectVal1, pauliMat, pauliI, pauliX, pauliY, pauliZ,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.conj_ofReal] <;>
    (try field_simp [hne]; try ring_nf; try simp [Complex.I_sq]; try rw [show (Real.sqrt 2 : ℂ) ^ 2 = 2 by rw [sq, hsq]]; try norm_num)

lemma vecNormSq1_stabSingleVec (isEven : Bool) :
    ∑ s : Fin 2, conj (stabSingleVec isEven s) * stabSingleVec isEven s = 1 := by
  have h := expectVal1_stabSingleVec isEven 0
  simpa [expectVal1, stabSingleVal, pauliMat, pauliI, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h

noncomputable def stabPauliVal (shift : ℤ) (p : PauliStringInf) : ℂ :=
  ∏ j ∈ p.support, stabSingleVal ((j + shift) % 2 == 0) (p j)

lemma stabPauliVal_eq_prod_subset (shift : ℤ) (p : PauliStringInf) {S : Finset ℤ}
    (hS : p.support ⊆ S) :
    stabPauliVal shift p = ∏ j ∈ S, stabSingleVal ((j + shift) % 2 == 0) (p j) := by
  unfold stabPauliVal
  apply Finset.prod_subset hS
  intro j _ hj
  rw [Finsupp.notMem_support_iff.mp hj]
  rfl

noncomputable def stabLinear (shift : ℤ) : LocalOpInf →ₗ[ℂ] ℂ where
  toFun A := A.sum fun p c => c * stabPauliVal shift p
  map_add' A B := Finsupp.sum_add_index' (by intro p; simp) (by intro p c₁ c₂; ring)
  map_smul' c A := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (by intro p; simp), Finsupp.mul_sum]
    congr 1; funext p ca; ring

lemma stabLinear_single (shift : ℤ) (p : PauliStringInf) (c : ℂ) :
    stabLinear shift (Finsupp.single p c) = c * stabPauliVal shift p := by
  change (Finsupp.single p c).sum (fun q d => d * stabPauliVal shift q) = _
  rw [Finsupp.sum_single_index (by simp)]

lemma stabLinear_one (shift : ℤ) : stabLinear shift (Finsupp.single 0 1) = 1 := by
  rw [stabLinear_single]; simp [stabPauliVal]

lemma stabLinear_pos (shift : ℤ) (A : LocalOpInf) :
    0 ≤ (stabLinear shift (localMul (localStar A) A)).re ∧
    (stabLinear shift (localMul (localStar A) A)).im = 0 := by
  let S : Finset ℤ := A.support.biUnion fun p => p.support
  let ConfigS := S → Fin 2
  let ψ : ConfigS → ℂ := fun s => ∏ j : S, stabSingleVec ((j.val + shift) % 2 == 0) (s j)
  let matOf (p : PauliStringInf) : Matrix ConfigS ConfigS ℂ :=
    fun s t => ∏ j : S, pauliMat (p j.val) (s j) (t j)
  let opOf (B : LocalOpInf) : Matrix ConfigS ConfigS ℂ :=
    ∑ p ∈ B.support, B p • matOf p
  have hopOf_add : ∀ B₁ B₂ : LocalOpInf, opOf (B₁ + B₂) = opOf B₁ + opOf B₂ := fun B₁ B₂ => by
    change (B₁ + B₂).sum (fun p c => c • matOf p) =
      B₁.sum (fun p c => c • matOf p) + B₂.sum (fun p c => c • matOf p)
    exact Finsupp.sum_add_index' (by intro p; simp) (by intro p c₁ c₂; rw [add_smul])
  have hopOf_single : ∀ p c, opOf (Finsupp.single p c) = c • matOf p := fun p c => by
    change (Finsupp.single p c).sum (fun q d => d • matOf q) = _
    rw [Finsupp.sum_single_index (by simp)]
  have hopOf_zero : opOf 0 = 0 := by simp [opOf]
  have hopOf_sum : ∀ (s : Finset PauliStringInf) (f : PauliStringInf → LocalOpInf),
      opOf (∑ x ∈ s, f x) = ∑ x ∈ s, opOf (f x) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [hopOf_zero]
    | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, hopOf_add, ih]
  have hmat_mul : ∀ p q : PauliStringInf, p.support ⊆ S → q.support ⊆ S →
      matOf p * matOf q = (pauliStringMul p q).1 • matOf (pauliStringMul p q).2 := by
    intro p q hp hq
    apply Matrix.ext; intro s t
    have hprod_sum : ∏ j : S, (∑ x : Fin 2, pauliMat (p j.val) (s j) x * pauliMat (q j.val) x (t j)) =
        ∑ u : ConfigS, ∏ j : S, (pauliMat (p j.val) (s j) (u j) * pauliMat (q j.val) (u j) (t j)) :=
      Fintype.prod_sum (fun (j : S) (x : Fin 2) => pauliMat (p j.val) (s j) x * pauliMat (q j.val) x (t j))
    calc (matOf p * matOf q) s t
        = ∑ u : ConfigS, (∏ j : S, pauliMat (p j.val) (s j) (u j)) *
            (∏ j : S, pauliMat (q j.val) (u j) (t j)) := rfl
      _ = ∑ u : ConfigS, ∏ j : S, (pauliMat (p j.val) (s j) (u j) * pauliMat (q j.val) (u j) (t j)) :=
          Finset.sum_congr rfl fun u _ => (Finset.prod_mul_distrib).symm
      _ = ∏ j : S, (∑ x : Fin 2, pauliMat (p j.val) (s j) x * pauliMat (q j.val) x (t j)) :=
          hprod_sum.symm
      _ = ∏ j : S, (pauliMulPhase (p j.val) (q j.val) *
            pauliMat (pauliMulIdx (p j.val) (q j.val)) (s j) (t j)) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          have h := congrFun (congrFun (pauliMat_mul (p j.val) (q j.val)) (s j)) (t j)
          simpa [Matrix.mul_apply] using h
      _ = (∏ j : S, pauliMulPhase (p j.val) (q j.val)) *
            (∏ j : S, pauliMat (pauliMulIdx (p j.val) (q j.val)) (s j) (t j)) :=
          Finset.prod_mul_distrib
      _ = (pauliStringMul p q).1 * ∏ j : S, pauliMat ((pauliStringMul p q).2 j.val) (s j) (t j) := by
          congr 1
          · rw [pauliStringMul_fst_eq_prod p q (Finset.union_subset hp hq)]
            exact Finset.prod_coe_sort S (fun j => pauliMulPhase (p j) (q j))
          · refine Finset.prod_congr rfl fun j _ => ?_; rw [pauliStringMul_snd_apply]
  have hmat_star : ∀ p : PauliStringInf, (matOf p)ᴴ = matOf p := by
    intro p; apply Matrix.ext; intro s t
    change star (∏ j : S, pauliMat (p j.val) (t j) (s j)) = ∏ j : S, pauliMat (p j.val) (s j) (t j)
    rw [star_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact congrFun (congrFun (pauliMat_hermitian (p j.val)).eq (s j)) (t j)
  have hexp_mat : ∀ p : PauliStringInf, p.support ⊆ S →
      ∑ s : ConfigS, conj (ψ s) * ((matOf p).mulVec ψ s) = stabPauliVal shift p := by
    intro p hp
    let g (j : S) (a b : Fin 2) : ℂ :=
      conj (stabSingleVec ((j.val + shift) % 2 == 0) a) *
        (pauliMat (p j.val) a b * stabSingleVec ((j.val + shift) % 2 == 0) b)
    have hinner : ∀ s : ConfigS, ∑ t : ConfigS, ∏ j : S, g j (s j) (t j) =
        ∏ j : S, ∑ b : Fin 2, g j (s j) b :=
      fun s => (Fintype.prod_sum (fun j b => g j (s j) b)).symm
    have houter : ∑ s : ConfigS, ∏ j : S, ∑ b : Fin 2, g j (s j) b =
        ∏ j : S, ∑ a : Fin 2, ∑ b : Fin 2, g j a b :=
      (Fintype.prod_sum (fun j a => ∑ b : Fin 2, g j a b)).symm
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    calc ∑ s : ConfigS, ∑ t : ConfigS, conj (ψ s) * (matOf p s t * ψ t)
        = ∑ s : ConfigS, ∑ t : ConfigS, ∏ j : S, g j (s j) (t j) := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
          change (conj (∏ j : S, stabSingleVec ((j.val + shift) % 2 == 0) (s j))) *
              ((∏ j : S, pauliMat (p j.val) (s j) (t j)) *
                ∏ j : S, stabSingleVec ((j.val + shift) % 2 == 0) (t j)) = _
          rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ = ∑ s : ConfigS, ∏ j : S, ∑ b : Fin 2, g j (s j) b :=
          Finset.sum_congr rfl fun s _ => hinner s
      _ = ∏ j : S, ∑ a : Fin 2, ∑ b : Fin 2, g j a b := houter
      _ = ∏ j : S, stabSingleVal ((j.val + shift) % 2 == 0) (p j.val) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← expectVal1_stabSingleVec]
          simp [g, expectVal1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      _ = stabPauliVal shift p := by
          rw [stabPauliVal_eq_prod_subset shift p hp]
          exact Finset.prod_coe_sort S (fun j => stabSingleVal ((j + shift) % 2 == 0) (p j))
  have hsub_A : ∀ p ∈ A.support, p.support ⊆ S := fun p hp j hj =>
    Finset.mem_biUnion.mpr ⟨p, hp, hj⟩
  have hsub_star : ∀ p ∈ (localStar A).support, p.support ⊆ S := by
    intro p hp; apply hsub_A p
    rw [Finsupp.mem_support_iff] at hp ⊢
    intro h0; apply hp; unfold localStar; rw [Finsupp.sum_apply]
    apply Finset.sum_eq_zero; intro q hq
    exact Finsupp.single_eq_of_ne (fun heq => by subst heq; exact (Finsupp.mem_support_iff.mp hq) h0)
  have hop_mul : opOf (localMul (localStar A) A) = (opOf A)ᴴ * opOf A := by
    have hmul_lin : ∀ X Y : LocalOpInf, (∀ p ∈ X.support, p.support ⊆ S) → (∀ q ∈ Y.support, q.support ⊆ S) →
        opOf (localMul X Y) = opOf X * opOf Y := by
      intro X Y hX hY
      have hlhs : localMul X Y = ∑ p ∈ X.support, ∑ q ∈ Y.support,
          Finsupp.single (pauliStringMul p q).2 (X p * Y q * (pauliStringMul p q).1) := rfl
      rw [hlhs, hopOf_sum]
      change ∑ p ∈ X.support, opOf (∑ q ∈ Y.support,
          Finsupp.single (pauliStringMul p q).2 (X p * Y q * (pauliStringMul p q).1)) =
        (∑ p ∈ X.support, X p • matOf p) * (∑ q ∈ Y.support, Y q • matOf q)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hopOf_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hopOf_single, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hmat_mul p q (hX p hp) (hY q hq), smul_smul]
    have hstar_lin : ∀ X : LocalOpInf, opOf (localStar X) = (opOf X)ᴴ := by
      intro X
      induction X using Finsupp.induction_linear with
      | zero => rw [localStar_zero, hopOf_zero, Matrix.conjTranspose_zero]
      | add x₁ x₂ hx₁ hx₂ => rw [localStar_add, hopOf_add, hopOf_add, Matrix.conjTranspose_add, hx₁, hx₂]
      | single p c =>
        rw [localStar_single, hopOf_single, hopOf_single, Matrix.conjTranspose_smul, hmat_star p]
        rfl
    rw [hmul_lin (localStar A) A hsub_star hsub_A, hstar_lin]
  have hlin : ∀ B : LocalOpInf, (∀ p ∈ B.support, p.support ⊆ S) →
      stabLinear shift B = ∑ s : ConfigS, conj (ψ s) * ((opOf B).mulVec ψ s) := by
    intro B hB
    change ∑ p ∈ B.support, B p * stabPauliVal shift p =
      ∑ s : ConfigS, conj (ψ s) * ((∑ p ∈ B.support, B p • matOf p).mulVec ψ s)
    calc ∑ p ∈ B.support, B p * stabPauliVal shift p
        = ∑ p ∈ B.support, B p * ∑ s : ConfigS, conj (ψ s) * ((matOf p).mulVec ψ s) :=
          Finset.sum_congr rfl fun p hp => by rw [hexp_mat p (hB p hp)]
      _ = ∑ p ∈ B.support, ∑ s : ConfigS, conj (ψ s) * (B p * ((matOf p).mulVec ψ s)) :=
          Finset.sum_congr rfl fun p _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s : ConfigS, ∑ p ∈ B.support, conj (ψ s) * (B p * ((matOf p).mulVec ψ s)) :=
          Finset.sum_comm
      _ = ∑ s : ConfigS, conj (ψ s) * ((∑ p ∈ B.support, B p • matOf p).mulVec ψ s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p _ => by ring
  have hsub_mul : ∀ r ∈ (localMul (localStar A) A).support, r.support ⊆ S :=
    InPauliSpanInf.localMul (P := fun p => p.support ⊆ S) (Q := fun q => q.support ⊆ S)
      (R := fun r => r.support ⊆ S) hsub_star hsub_A
      (fun p q hp hq => le_trans (pauliStringMul_support_subset p q) (Finset.union_subset hp hq))
  have hval : stabLinear shift (localMul (localStar A) A) =
      ∑ s : ConfigS, conj ((opOf A).mulVec ψ s) * ((opOf A).mulVec ψ s) := by
    rw [hlin _ hsub_mul, hop_mul]
    generalize opOf A = M
    have hq : ∀ (v : ConfigS → ℂ),
        ∑ t : ConfigS, conj (v t) * ((Mᴴ * M).mulVec v t) =
        ∑ u : ConfigS, conj (M.mulVec v u) * (M.mulVec v u) := by
      intro v
      change ∑ t : ConfigS, conj (v t) * (∑ s : ConfigS, (∑ u : ConfigS, conj (M u t) * M u s) * v s) =
        ∑ u : ConfigS, conj (∑ t : ConfigS, M u t * v t) * (∑ s : ConfigS, M u s * v s)
      simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      calc ∑ t : ConfigS, ∑ s : ConfigS, ∑ u : ConfigS, conj (v t) * (conj (M u t) * M u s * v s)
          = ∑ t : ConfigS, ∑ u : ConfigS, ∑ s : ConfigS, conj (v t) * (conj (M u t) * M u s * v s) :=
            Finset.sum_congr rfl fun t _ => Finset.sum_comm
        _ = ∑ u : ConfigS, ∑ t : ConfigS, ∑ s : ConfigS, conj (v t) * (conj (M u t) * M u s * v s) :=
            Finset.sum_comm
        _ = ∑ u : ConfigS, ∑ t : ConfigS, ∑ s : ConfigS, conj (M u t) * conj (v t) * (M u s * v s) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ =>
              Finset.sum_congr rfl fun s _ => by ring
    exact hq ψ
  rw [hval]
  have hcast : ∑ s : ConfigS, conj ((opOf A).mulVec ψ s) * ((opOf A).mulVec ψ s) =
      ((∑ s : ConfigS, ‖(opOf A).mulVec ψ s‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hcast]
  exact ⟨by rw [Complex.ofReal_re]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _,
         by rw [Complex.ofReal_im]⟩

noncomputable def stabState (shift : ℤ) : InfChainState where
  toFun := stabLinear shift
  map_one := stabLinear_one shift
  pos := stabLinear_pos shift

lemma stabPauliVal_shift (shift k : ℤ) (p : PauliStringInf) :
    stabPauliVal shift (shiftPauli k p) = stabPauliVal (shift + k) p := by
  have hsupp : (shiftPauli k p).support = p.support.image (· + k) := by
    ext j; simp only [Finsupp.mem_support_iff, Finset.mem_image, shiftPauli_apply]
    constructor
    · intro hj; exact ⟨j - k, hj, by omega⟩
    · rintro ⟨m, hm, rfl⟩; simpa using hm
  unfold stabPauliVal
  rw [hsupp, Finset.prod_image (fun _ _ _ _ h => by omega)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [shiftPauli_apply, add_sub_cancel_right]
  congr 2; omega

lemma stabPauliVal_mod2 (shift : ℤ) (p : PauliStringInf) :
    stabPauliVal (shift + 2) p = stabPauliVal shift p := by
  unfold stabPauliVal
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2; omega

lemma shiftInf_zero : shiftInf 0 = 0 := by
  unfold shiftInf; simp

lemma shiftInf_add (A B : LocalOpInf) : shiftInf (A + B) = shiftInf A + shiftInf B := by
  unfold shiftInf
  exact Finsupp.sum_add_index' (by intro p; simp) (by intro p c₁ c₂; exact Finsupp.single_add _ _ _)

lemma stabState_shift (shift : ℤ) (A : LocalOpInf) :
    (stabState shift).toFun (shiftInf A) = (stabState (shift + 1)).toFun A := by
  induction A using Finsupp.induction_linear with
  | zero => rw [shiftInf_zero, map_zero, map_zero]
  | add a₁ a₂ h₁ h₂ => rw [shiftInf_add, map_add, map_add, h₁, h₂]
  | single p c =>
    change stabLinear shift (shiftInf (Finsupp.single p c)) = stabLinear (shift + 1) (Finsupp.single p c)
    rw [show shiftInf (Finsupp.single p c) = Finsupp.single (shiftPauli 1 p) c by
      unfold shiftInf; rw [Finsupp.sum_single_index (by simp)]]
    rw [stabLinear_single, stabLinear_single, stabPauliVal_shift]

lemma conjFhSite_k_pi (k : ℤ) (j : ℤ) (a : Fin 4) :
    conjFhSite ((k : ℝ) * Real.pi) j a = Finsupp.single (pauliSite j a) 1 := by
  have hcos : Real.cos (2 * ((k : ℝ) * Real.pi)) = 1 := by
    rw [show 2 * ((k : ℝ) * Real.pi) = (k : ℝ) * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi]
  have hsin : Real.sin (2 * ((k : ℝ) * Real.pi)) = 0 := by
    rw [show 2 * ((k : ℝ) * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
  fin_cases a <;> simp [conjFhSite, hcos, hsin, pauliSite_zero]

lemma applySiteChannel_conjFhSite_k_pi (k : ℤ) (p : PauliStringInf) :
    applySiteChannel (conjFhSite ((k : ℝ) * Real.pi)) p = Finsupp.single p 1 := by
  unfold applySiteChannel
  have hgen : ∀ (L : List ℤ) (q : PauliStringInf),
      L.Nodup → (∀ j ∈ L, j ∈ p.support) → (∀ j ∈ L, q j = 0) →
      L.foldl (fun acc j => localMul acc (conjFhSite ((k : ℝ) * Real.pi) j (p j)))
        (Finsupp.single q 1) =
      Finsupp.single (q + L.foldl (fun acc j => acc + pauliSite j (p j)) 0) 1 := by
    intro L
    induction L with
    | nil => intro q _ _ _; simp
    | cons j t ih =>
      intro q hnd hmem hdisj
      simp only [List.foldl_cons, conjFhSite_k_pi, localMul_single]
      have hjt : j ∉ t := (List.nodup_cons.mp hnd).1
      have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
      have hjp : p j ≠ 0 := Finsupp.mem_support_iff.mp (hmem j (List.mem_cons_self ..))
      have hd := pauliStringMul_comm_disjoint q (pauliSite j (p j)) (by
        rw [pauliSite_support_eq j hjp, Finset.disjoint_right]
        intro x hx1 hx2; rw [Finset.mem_singleton] at hx1; subst hx1
        exact (Finsupp.mem_support_iff.mp hx2) (hdisj x (List.mem_cons_self ..)))
      rw [hd.1, hd.2, mul_one, mul_one]
      have hih := ih (q + pauliSite j (p j)) hnd'
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        (fun x hx => by
          have hxj : x ≠ j := fun h => by subst h; exact hjt hx
          rw [Finsupp.add_apply, hdisj x (List.mem_cons_of_mem _ hx),
              pauliSite_apply_ne hxj, add_zero])
      simp only [conjFhSite_k_pi] at hih
      rw [hih]
      congr 1
      have hfold_add : ∀ (M : List ℤ) (a b : PauliStringInf),
          M.foldl (fun acc x => acc + pauliSite x (p x)) (a + b) =
          a + M.foldl (fun acc x => acc + pauliSite x (p x)) b := by
        intro M; induction M with
        | nil => intro a b; simp
        | cons x s ihs =>
          intro a b; simp only [List.foldl_cons, add_assoc]; exact ihs a (b + pauliSite x (p x))
      have := hfold_add t (pauliSite j (p j)) 0
      rw [add_zero] at this
      rw [zero_add, this, add_assoc]
  rw [hgen (p.support.sort (· ≤ ·)) 0 (Finset.sort_nodup _ _)
    (fun j hj => (Finset.mem_sort (· ≤ ·)).mp hj)
    (fun j _ => rfl)]
  congr 1
  rw [zero_add]
  ext m
  have hval : ∀ (L : List ℤ) (init : PauliStringInf),
      L.Nodup →
      (L.foldl (fun acc j => acc + pauliSite j (p j)) init) m =
      init m + (if m ∈ L then p m else 0) := by
    intro L; induction L with
    | nil => intro init _; simp
    | cons j t ih =>
      intro init hnd
      have hjt : j ∉ t := (List.nodup_cons.mp hnd).1
      have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.foldl_cons]
      rw [ih (init + pauliSite j (p j)) hnd', Finsupp.add_apply]
      by_cases hmj : m = j
      · subst hmj; simp [hjt, pauliSite_apply_self]
      · simp [hmj, pauliSite_apply_ne hmj]
  rw [hval (p.support.sort (· ≤ ·)) 0 (Finset.sort_nodup _ _), Finsupp.zero_apply, zero_add]
  by_cases hm : m ∈ p.support
  · rw [ite_eq_left ((Finset.mem_sort (· ≤ ·)).mpr hm)]
  · rw [ite_eq_right (fun h' => hm ((Finset.mem_sort (· ≤ ·)).mp h'))]
    rw [Finsupp.notMem_support_iff.mp hm]

lemma applySiteChannel_conjKbSite_pi_4 (p : PauliStringInf) :
    ∃ (q : PauliStringInf) (ph : ℂ),
      (∀ m : ℤ, q m = match p m with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2) ∧
      ‖ph‖ = 1 ∧
      applySiteChannel (conjKbSite (Real.pi / 4)) p = Finsupp.single q ph := by
  unfold applySiteChannel
  have hgen : ∀ (L : List ℤ) (accQ : PauliStringInf) (accPh : ℂ),
      L.Nodup → (∀ j ∈ L, j ∈ p.support) → (∀ j ∈ L, accQ j = 0) → ‖accPh‖ = 1 →
      ∃ (q : PauliStringInf) (ph : ℂ),
        (∀ m : ℤ, q m = if m ∈ L then (match p m with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2) else accQ m) ∧
        ‖ph‖ = 1 ∧
        L.foldl (fun acc j => localMul acc (conjKbSite (Real.pi / 4) j (p j)))
          (Finsupp.single accQ accPh) = Finsupp.single q ph := by
    intro L
    induction L with
    | nil =>
      intro accQ accPh _ _ _ hph
      exact ⟨accQ, accPh, by intro m; simp, hph, rfl⟩
    | cons j t ih =>
      intro accQ accPh hnd hmem hdisj hph
      have hjt : j ∉ t := (List.nodup_cons.mp hnd).1
      have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
      have hjp : p j ≠ 0 := Finsupp.mem_support_iff.mp (hmem j (List.mem_cons_self ..))
      let f : Fin 4 → Fin 4 := fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
      let sg : Fin 4 → ℂ := fun | 2 => -1 | _ => 1
      have hkb : conjKbSite (Real.pi / 4) j (p j) = Finsupp.single (pauliSite j (f (p j))) (sg (p j)) := by
        rw [conjKbSite_pi_4]
        match h : p j with
        | 0 => exact absurd h hjp
        | 1 => rfl
        | 2 => simp [f, sg]
        | 3 => rfl
      have hfp : f (p j) ≠ 0 := by match h : p j with | 0 => exact absurd h hjp | 1 => decide | 2 => decide | 3 => decide
      have hsg_norm : ‖sg (p j)‖ = 1 := by match h : p j with | 0 => exact absurd h hjp | 1 => simp [sg] | 2 => simp [sg] | 3 => simp [sg]
      simp only [List.foldl_cons, hkb, localMul_single]
      have hd := pauliStringMul_comm_disjoint accQ (pauliSite j (f (p j))) (by
        rw [pauliSite_support_eq j hfp, Finset.disjoint_right]
        intro x hx1 hx2; rw [Finset.mem_singleton] at hx1; subst hx1
        exact (Finsupp.mem_support_iff.mp hx2) (hdisj x (List.mem_cons_self ..)))
      rw [hd.1, hd.2, mul_one]
      obtain ⟨q, ph, hq, hph', heq⟩ := ih (accQ + pauliSite j (f (p j))) (accPh * sg (p j)) hnd'
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        (fun x hx => by
          have hxj : x ≠ j := fun h => by subst h; exact hjt hx
          rw [Finsupp.add_apply, hdisj x (List.mem_cons_of_mem _ hx),
              pauliSite_apply_ne hxj, add_zero])
        (by rw [norm_mul, hph, hsg_norm, mul_one])
      refine ⟨q, ph, ?_, hph', heq⟩
      intro m
      rw [hq m]
      by_cases hmt : m ∈ t
      · simp [hmt]
      · by_cases hmj : m = j
        · subst hmj; simp [hmt, pauliSite_apply_self, f, hdisj m (List.mem_cons_self ..)]
        · simp [hmt, hmj, pauliSite_apply_ne hmj]
  obtain ⟨q, ph, hq, hph, heq⟩ := hgen (p.support.sort (· ≤ ·)) 0 1 (Finset.sort_nodup _ _)
    (fun j hj => (Finset.mem_sort (· ≤ ·)).mp hj)
    (fun _ _ => rfl) (by simp)
  refine ⟨q, ph, ?_, hph, heq⟩
  intro m; rw [hq m]
  by_cases hm : m ∈ p.support
  · rw [ite_eq_left ((Finset.mem_sort (· ≤ ·)).mpr hm)]
  · rw [ite_eq_right (fun h' => hm ((Finset.mem_sort (· ≤ ·)).mp h'))]
    simp [Finsupp.notMem_support_iff.mp hm]

lemma isInPlane_pauliMulIdx (a b : Fin 4) :
    isInPlane (pauliMulIdx a b) = (isInPlane a != isInPlane b) := by
  fin_cases a <;> fin_cases b <;> decide

lemma pauliSite3_pair_vals (j m : ℤ) :
    (pauliSite j 3 + pauliSite (j + 1) 3) m = 0 ∨ (pauliSite j 3 + pauliSite (j + 1) 3) m = 3 := by
  by_cases h1 : m = j
  · right; subst h1
    rw [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : m ≠ m + 1), add_zero]
  · by_cases h2 : m = j + 1
    · right; subst h2
      rw [Finsupp.add_apply, pauliSite_apply_ne (by omega : j + 1 ≠ j), pauliSite_apply_self, zero_add]
    · left
      rw [Finsupp.add_apply, pauliSite_apply_ne h1, pauliSite_apply_ne h2, add_zero]

lemma pauliStringMul_fst_of_IZ {a b : PauliStringInf}
    (ha : ∀ m, a m = 0 ∨ a m = 3) (hb : ∀ m, b m = 0 ∨ b m = 3) :
    (pauliStringMul a b).1 = 1 := by
  unfold pauliStringMul; dsimp only; apply Finset.prod_eq_one; intro m _
  rcases ha m with h1 | h1 <;> rcases hb m with h2 | h2 <;> rw [h1, h2]
  · exact pauliMulPhase_zero_left 0
  · exact pauliMulPhase_zero_left 3
  · exact pauliMulPhase_zero_right 3
  · exact pauliMulPhase_self 3

lemma pauliStringMul_ZZ_comm (j k : ℤ) :
    localMul (Finsupp.single (pauliSite j 3 + pauliSite (j + 1) 3) Complex.I)
             (Finsupp.single (pauliSite k 3 + pauliSite (k + 1) 3) Complex.I) =
    localMul (Finsupp.single (pauliSite k 3 + pauliSite (k + 1) 3) Complex.I)
             (Finsupp.single (pauliSite j 3 + pauliSite (j + 1) 3) Complex.I) := by
  rw [localMul_single, localMul_single]
  rw [pauliStringMul_fst_of_IZ (pauliSite3_pair_vals j) (pauliSite3_pair_vals k),
      pauliStringMul_fst_of_IZ (pauliSite3_pair_vals k) (pauliSite3_pair_vals j)]
  congr 1
  ext m; rw [pauliStringMul_snd_apply, pauliStringMul_snd_apply, pauliMulIdx_comm]

lemma conjDPauli_eq_foldl_set (p : PauliStringInf) (S : Finset ℤ)
    (hS : ∀ j : ℤ, (isInPlane (p j) != isInPlane (p (j + 1))) = true → j ∈ S) :
    conjDPauli p =
      (S.sort (· ≤ ·)).foldl
        (fun acc j =>
          if isInPlane (p j) != isInPlane (p (j + 1)) then
            localMul acc (Finsupp.single (pauliSite j 3 + pauliSite (j + 1) 3) Complex.I)
          else acc)
        (Finsupp.single p 1) := by
  let e (j : ℤ) : LocalOpInf := Finsupp.single (pauliSite j 3 + pauliSite (j + 1) 3) Complex.I
  have hcomm : ∀ (acc : LocalOpInf) (j k : ℤ),
      localMul (localMul acc (e j)) (e k) = localMul (localMul acc (e k)) (e j) := by
    intro acc j k; rw [localMul_assoc, localMul_assoc, pauliStringMul_ZZ_comm j k]
  have hfold_filter : ∀ (L : List ℤ) (acc : LocalOpInf),
      L.foldl (fun a j => if isInPlane (p j) != isInPlane (p (j + 1)) then localMul a (e j) else a) acc =
      (L.filter (fun j => isInPlane (p j) != isInPlane (p (j + 1)))).foldl (fun a j => localMul a (e j)) acc := by
    intro L; induction L with
    | nil => intro acc; simp
    | cons j t ih =>
      intro acc; simp only [List.foldl_cons, List.filter_cons]
      by_cases h : (isInPlane (p j) != isInPlane (p (j + 1))) = true
      · rw [ite_eq_left h, ite_eq_left h, List.foldl_cons, ih]
      · rw [ite_eq_right h, ite_eq_right h, ih]
  rw [conjDPauli_eq_localMul]
  change ((p.support ∪ p.support.image (· - 1)).sort (· ≤ ·)).foldl
      (fun a j => if isInPlane (p j) != isInPlane (p (j + 1)) then localMul a (e j) else a)
      (Finsupp.single p 1) =
    (S.sort (· ≤ ·)).foldl
      (fun a j => if isInPlane (p j) != isInPlane (p (j + 1)) then localMul a (e j) else a)
      (Finsupp.single p 1)
  rw [hfold_filter, hfold_filter]
  have hperm : List.Perm
      (((p.support ∪ p.support.image (· - 1)).sort (· ≤ ·)).filter
        (fun j => isInPlane (p j) != isInPlane (p (j + 1))))
      ((S.sort (· ≤ ·)).filter (fun j => isInPlane (p j) != isInPlane (p (j + 1)))) := by
    refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _) ((Finset.sort_nodup _ _).filter _)).mpr ?_
    intro j
    simp only [List.mem_filter, Finset.mem_sort]
    constructor
    · rintro ⟨_, htr⟩; exact ⟨hS j htr, htr⟩
    · rintro ⟨_, htr⟩
      refine ⟨?_, htr⟩
      by_cases hpj : p j ≠ 0
      · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hpj)
      · push Not at hpj
        have hpj1 : p (j + 1) ≠ 0 := by intro h0; simp [hpj, h0, isInPlane] at htr
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + 1, Finsupp.mem_support_iff.mpr hpj1, by omega⟩)
  have : RightCommutative (fun (a : LocalOpInf) (j : ℤ) => localMul a (e j)) :=
    ⟨fun a j k => hcomm a j k⟩
  exact hperm.foldl_eq (Finsupp.single p 1)


end StrongETHCircuits
