import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder.Part02

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits
lemma conjDPauli_localMul_single (p q : PauliStringInf) :
    localMul (conjDPauli p) (conjDPauli q) =
      (pauliStringMul p q).1 • conjDPauli (pauliStringMul p q).2 := by
  let S : Finset ℤ := (p.support ∪ p.support.image (· - 1)) ∪ (q.support ∪ q.support.image (· - 1))
  have hmem_tr : ∀ (r : PauliStringInf) (j : ℤ),
      (isInPlane (r j) != isInPlane (r (j + 1))) = true → j ∈ r.support ∪ r.support.image (· - 1) := by
    intro r j htr
    by_cases hrj : r j ≠ 0
    · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hrj)
    · push Not at hrj
      have hrj1 : r (j + 1) ≠ 0 := by intro h0; simp [hrj, h0, isInPlane] at htr
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + 1, Finsupp.mem_support_iff.mpr hrj1, by omega⟩)
  have hSp : ∀ j, (isInPlane (p j) != isInPlane (p (j + 1))) = true → j ∈ S :=
    fun j h => Finset.mem_union_left _ (hmem_tr p j h)
  have hSq : ∀ j, (isInPlane (q j) != isInPlane (q (j + 1))) = true → j ∈ S :=
    fun j h => Finset.mem_union_right _ (hmem_tr q j h)
  have hSpq : ∀ j, (isInPlane ((pauliStringMul p q).2 j) != isInPlane ((pauliStringMul p q).2 (j + 1))) = true → j ∈ S := by
    intro j h
    rw [pauliStringMul_snd_apply, pauliStringMul_snd_apply, isInPlane_pauliMulIdx, isInPlane_pauliMulIdx] at h
    cases hp1 : isInPlane (p j) <;> cases hp2 : isInPlane (p (j + 1)) <;>
    cases hq1 : isInPlane (q j) <;> cases hq2 : isInPlane (q (j + 1)) <;> simp_all
  rw [conjDPauli_eq_foldl_set p S hSp, conjDPauli_eq_foldl_set q S hSq,
      conjDPauli_eq_foldl_set (pauliStringMul p q).2 S hSpq]
  let e (j : ℤ) : LocalOpInf := Finsupp.single (pauliSite j 3 + pauliSite (j + 1) 3) Complex.I
  have he_sq : ∀ j, localMul (e j) (e j) = Finsupp.single 0 (-1) := by
    intro j; simp only [e, localMul_single]
    rw [pauliStringMul_fst_of_IZ (pauliSite3_pair_vals j) (pauliSite3_pair_vals j)]
    have hsnd : (pauliStringMul (pauliSite j 3 + pauliSite (j + 1) 3) (pauliSite j 3 + pauliSite (j + 1) 3)).2 = 0 := by
      ext m; rw [pauliStringMul_snd_apply, pauliMulIdx_self]; rfl
    rw [hsnd]; simp [Complex.I_mul_I]
  have he_comm_e : ∀ j k, localMul (e j) (e k) = localMul (e k) (e j) := pauliStringMul_ZZ_comm
  have he_comm_q : ∀ j, localMul (e j) (Finsupp.single q 1) =
      (if isInPlane (q j) != isInPlane (q (j + 1)) then (-1 : ℂ) else 1) •
      localMul (Finsupp.single q 1) (e j) := by
    intro j; simp only [e, localMul_single, Finsupp.smul_single]
    have hsw := pauliStringMul_swap q (pauliSite j 3 + pauliSite (j + 1) 3)
    rw [hsw.1, hsw.2]
    have hsign : (∏ m ∈ (q.support ∪ (pauliSite j 3 + pauliSite (j + 1) 3).support),
        (if q m ≠ 0 ∧ (pauliSite j 3 + pauliSite (j + 1) 3) m ≠ 0 ∧
            q m ≠ (pauliSite j 3 + pauliSite (j + 1) 3) m then (-1 : ℂ) else 1)) =
        if isInPlane (q j) != isInPlane (q (j + 1)) then (-1 : ℂ) else 1 := by
      have hsupp : (pauliSite j 3 + pauliSite (j + 1) 3).support = {j, j + 1} := by
        ext m; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hm; by_contra h; push Not at h
          rw [pauliSite_apply_ne h.1 3, pauliSite_apply_ne h.2 3, add_zero] at hm; exact hm rfl
        · rintro (rfl | rfl)
          · rw [pauliSite_apply_self, pauliSite_apply_ne (by omega : m ≠ m + 1), add_zero]; decide
          · rw [pauliSite_apply_ne (by omega : j + 1 ≠ j), pauliSite_apply_self, zero_add]; decide
      rw [show (∏ m ∈ (q.support ∪ (pauliSite j 3 + pauliSite (j + 1) 3).support),
            (if q m ≠ 0 ∧ (pauliSite j 3 + pauliSite (j + 1) 3) m ≠ 0 ∧
                q m ≠ (pauliSite j 3 + pauliSite (j + 1) 3) m then (-1 : ℂ) else 1)) =
          ∏ m ∈ ({j, j + 1} : Finset ℤ),
            (if q m ≠ 0 ∧ (pauliSite j 3 + pauliSite (j + 1) 3) m ≠ 0 ∧
                q m ≠ (pauliSite j 3 + pauliSite (j + 1) 3) m then (-1 : ℂ) else 1) by
        apply (Finset.prod_subset (by rw [hsupp]; exact Finset.subset_union_right) ?_).symm
        intro m _ hm
        have h0 : (pauliSite j 3 + pauliSite (j + 1) 3) m = 0 := by
          rw [← hsupp] at hm; exact Finsupp.notMem_support_iff.mp hm
        simp [h0]]
      rw [Finset.prod_pair (by omega : j ≠ j + 1)]
      simp only [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : j ≠ j + 1),
        pauliSite_apply_ne (by omega : j + 1 ≠ j), add_zero, zero_add]
      match q j, q (j + 1) with
      | 0, 0 | 0, 3 | 3, 0 | 3, 3 | 1, 1 | 1, 2 | 2, 1 | 2, 2 => simp [isInPlane]
      | 0, 1 | 0, 2 | 3, 1 | 3, 2 | 1, 0 | 1, 3 | 2, 0 | 2, 3 => simp [isInPlane]
    congr 1; rw [hsign]
    split_ifs <;> ring
  have hgen : ∀ (L : List ℤ) (accP accQ accPQ : LocalOpInf),
      (∀ j ∈ L, localMul (e j) accQ =
        (if isInPlane (q j) != isInPlane (q (j + 1)) then (-1 : ℂ) else 1) • localMul accQ (e j)) →
      (∀ j ∈ L, ∀ k ∈ L, localMul (e j) (e k) = localMul (e k) (e j)) →
      localMul accP accQ = (pauliStringMul p q).1 • accPQ →
      localMul
        (L.foldl (fun a j => if isInPlane (p j) != isInPlane (p (j + 1)) then localMul a (e j) else a) accP)
        (L.foldl (fun a j => if isInPlane (q j) != isInPlane (q (j + 1)) then localMul a (e j) else a) accQ) =
      (pauliStringMul p q).1 •
        L.foldl (fun a j => if isInPlane ((pauliStringMul p q).2 j) != isInPlane ((pauliStringMul p q).2 (j + 1))
          then localMul a (e j) else a) accPQ := by
    intro L
    induction L with
    | nil => intro accP accQ accPQ _ _ h; exact h
    | cons j t ih =>
      intro accP accQ accPQ hcQ hce hbase
      simp only [List.foldl_cons]
      have hfq : (isInPlane ((pauliStringMul p q).2 j) != isInPlane ((pauliStringMul p q).2 (j + 1))) =
          ((isInPlane (p j) != isInPlane (p (j + 1))) != (isInPlane (q j) != isInPlane (q (j + 1)))) := by
        rw [pauliStringMul_snd_apply, pauliStringMul_snd_apply, isInPlane_pauliMulIdx, isInPlane_pauliMulIdx]
        cases isInPlane (p j) <;> cases isInPlane (p (j + 1)) <;>
        cases isInPlane (q j) <;> cases isInPlane (q (j + 1)) <;> rfl
      rw [hfq]
      apply ih
      · intro k hk
        by_cases hqj : (isInPlane (q j) != isInPlane (q (j + 1))) = true
        · rw [ite_eq_left hqj]
          have hjk := hce j (List.mem_cons_self ..) k (List.mem_cons_of_mem _ hk)
          rw [localMul_assoc, hjk, ← localMul_assoc, hcQ k (List.mem_cons_of_mem _ hk),
              localMul_smul_left, localMul_assoc]
        · rw [ite_eq_right hqj]
          exact hcQ k (List.mem_cons_of_mem _ hk)
      · intro k1 hk1 k2 hk2
        exact hce k1 (List.mem_cons_of_mem _ hk1) k2 (List.mem_cons_of_mem _ hk2)
      · cases hpj : (isInPlane (p j) != isInPlane (p (j + 1))) <;>
        cases hqj : (isInPlane (q j) != isInPlane (q (j + 1))) <;>
        simp only [Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true,
          ↓reduceIte, Bool.false_eq_true]
        · exact hbase
        · rw [← localMul_assoc, hbase, localMul_smul_left]
        · rw [localMul_assoc, hcQ j (List.mem_cons_self ..)]
          simp only [hqj, Bool.false_eq_true, ↓reduceIte, one_smul]
          rw [← localMul_assoc, hbase, localMul_smul_left]
        · rw [localMul_assoc, ← localMul_assoc (e j) accQ (e j), hcQ j (List.mem_cons_self ..)]
          simp only [hqj, ↓reduceIte, localMul_smul_left, localMul_assoc, he_sq j]
          have hr : localMul accQ (Finsupp.single 0 (-1)) = -accQ := by
            rw [show Finsupp.single (0 : PauliStringInf) (-1 : ℂ) = (-1 : ℂ) • Finsupp.single 0 1 by simp,
                localMul_smul_right, localMul_one_right, neg_one_smul]
          rw [hr, neg_one_smul, neg_neg, hbase]
  exact hgen (S.sort (· ≤ ·)) (Finsupp.single p 1) (Finsupp.single q 1) (Finsupp.single (pauliStringMul p q).2 1)
    (fun j _ => he_comm_q j)
    (fun j _ k _ => he_comm_e j k)
    (by rw [localMul_single]; simp)

lemma conjKbSite_pi_4_eq (j : ℤ) (a : Fin 4) :
    conjKbSite (Real.pi / 4) j a =
      match a with
      | 0 => Finsupp.single 0 1
      | 1 => Finsupp.single (pauliSite j 1) 1
      | 2 => Finsupp.single (pauliSite j 3) (-1)
      | 3 => Finsupp.single (pauliSite j 2) 1 := by
  have hcos : Complex.cos (2 * ((Real.pi : ℂ) / 4)) = 0 := by
    rw [show 2 * ((Real.pi : ℂ) / 4) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, Real.cos_pi_div_two]
    simp
  have hsin : Complex.sin (2 * ((Real.pi : ℂ) / 4)) = 1 := by
    rw [show 2 * ((Real.pi : ℂ) / 4) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Real.sin_pi_div_two]
    simp
  fin_cases a <;> simp [conjKbSite, pauliSite, hcos, hsin]

lemma pauliStringMul_single_site (j : ℤ) (a b : Fin 4) :
    pauliStringMul (pauliSite j a) (pauliSite j b) = (pauliMulPhase a b, pauliSite j (pauliMulIdx a b)) := by
  have h1 : (pauliStringMul (pauliSite j a) (pauliSite j b)).1 = pauliMulPhase a b := by
    unfold pauliStringMul; dsimp only
    by_cases ha : a = 0
    · subst ha; simp [pauliSite, pauliMulPhase_zero_left]
    · by_cases hb : b = 0
      · subst hb; simp [pauliSite, pauliMulPhase_zero_right]
      · rw [pauliSite_support_eq j ha, pauliSite_support_eq j hb, Finset.union_self,
            Finset.prod_singleton, pauliSite_apply_self, pauliSite_apply_self]
  have h2 : (pauliStringMul (pauliSite j a) (pauliSite j b)).2 = pauliSite j (pauliMulIdx a b) := by
    ext m; rw [pauliStringMul_snd_apply]
    by_cases hm : m = j
    · subst hm; rw [pauliSite_apply_self, pauliSite_apply_self, pauliSite_apply_self]
    · rw [pauliSite_apply_ne hm, pauliSite_apply_ne hm, pauliSite_apply_ne hm]; rfl
  exact Prod.ext h1 h2

lemma applyLinInf_localMul_of_pauliHom (f : LocalOpInf → LocalOpInf)
    (hadd_l : ∀ A B, f (A + B) = f A + f B) (hsmul_l : ∀ (c : ℂ) A, f (c • A) = c • f A)
    (_h0 : f (Finsupp.single 0 1) = Finsupp.single 0 1)
    (hmul : ∀ p q : PauliStringInf,
      localMul (f (Finsupp.single p 1)) (f (Finsupp.single q 1)) =
      (pauliStringMul p q).1 • f (Finsupp.single (pauliStringMul p q).2 1))
    (A B : LocalOpInf) :
    f (localMul A B) = localMul (f A) (f B) := by
  induction A using Finsupp.induction_linear with
  | zero =>
    have hz : f 0 = 0 := by simpa using hsmul_l 0 0
    simp [hz, localMul_zero_left]
  | add a1 a2 h1 h2 =>
    rw [localMul_add_left, hadd_l, hadd_l, localMul_add_left, h1, h2]
  | single p c =>
    induction B using Finsupp.induction_linear with
    | zero =>
      have hz : f 0 = 0 := by simpa using hsmul_l 0 0
      simp [hz, localMul_zero_right]
    | add b1 b2 h1 h2 =>
      rw [localMul_add_right, hadd_l, hadd_l, localMul_add_right, h1, h2]
    | single q d =>
      rw [localMul_single,
          show Finsupp.single p c = c • Finsupp.single p 1 by simp,
          show Finsupp.single q d = d • Finsupp.single q 1 by simp,
          show Finsupp.single (pauliStringMul p q).2 (c * d * (pauliStringMul p q).1) =
            (c * d * (pauliStringMul p q).1) • Finsupp.single (pauliStringMul p q).2 1 by simp,
          hsmul_l, hsmul_l, hsmul_l, localMul_smul_left, localMul_smul_right,
          hmul p q, smul_smul, smul_smul]

lemma applySiteChannel_mul_of_siteHom (f : ℤ → Fin 4 → LocalOpInf)
    (hf0 : ∀ j, f j 0 = Finsupp.single 0 1)
    (hfs : ∀ j, ∃ (a : Fin 4 → Fin 4) (ph : Fin 4 → ℂ),
      (∀ x, f j x = Finsupp.single (pauliSite j (a x)) (ph x)) ∧
      a 0 = 0 ∧ ph 0 = 1 ∧
      (∀ x y, ph x * ph y * pauliMulPhase (a x) (a y) = pauliMulPhase x y * ph (pauliMulIdx x y)) ∧
      (∀ x y, pauliMulIdx (a x) (a y) = a (pauliMulIdx x y)))
    (p q : PauliStringInf) :
    localMul (applySiteChannel f p) (applySiteChannel f q) =
      (pauliStringMul p q).1 • applySiteChannel f (pauliStringMul p q).2 := by
  let S : Finset ℤ := p.support ∪ q.support
  have hsingle_site : ∀ (r : PauliStringInf) (T : Finset ℤ), r.support ⊆ T →
      applySiteChannel f r =
      (T.sort (· ≤ ·)).foldl (fun acc j => localMul acc (f j (r j))) (Finsupp.single 0 1) := by
    intro r T hsub
    have hcomm : ∀ (acc : LocalOpInf) (j k : ℤ),
        localMul (localMul acc (f j (r j))) (f k (r k)) =
        localMul (localMul acc (f k (r k))) (f j (r j)) := by
      intro acc j k
      by_cases hjk : j = k
      · subst hjk; rfl
      · obtain ⟨aj, phj, hfj, _, _, _, _⟩ := hfs j
        obtain ⟨ak, phk, hfk, _, _, _, _⟩ := hfs k
        rw [localMul_assoc, localMul_assoc]; congr 1
        rw [hfj, hfk, localMul_single, localMul_single]
        have hd := pauliStringMul_comm_disjoint (pauliSite j (aj (r j))) (pauliSite k (ak (r k))) (by
          apply Finset.disjoint_left.mpr; intro x hx1 hx2
          by_cases h1 : aj (r j) = 0
          · simp [pauliSite, h1] at hx1
          · by_cases h2 : ak (r k) = 0
            · simp [pauliSite, h2] at hx2
            · rw [pauliSite_support_eq j h1, Finset.mem_singleton] at hx1
              rw [pauliSite_support_eq k h2, Finset.mem_singleton] at hx2
              exact hjk (hx1.symm.trans hx2))
        have hd' := pauliStringMul_comm_disjoint (pauliSite k (ak (r k))) (pauliSite j (aj (r j))) (by
          apply Finset.disjoint_left.mpr; intro x hx1 hx2
          by_cases h1 : ak (r k) = 0
          · simp [pauliSite, h1] at hx1
          · by_cases h2 : aj (r j) = 0
            · simp [pauliSite, h2] at hx2
            · rw [pauliSite_support_eq k h1, Finset.mem_singleton] at hx1
              rw [pauliSite_support_eq j h2, Finset.mem_singleton] at hx2
              exact hjk (hx2.symm.trans hx1))
        rw [hd.1, hd.2, hd'.1, hd'.2, mul_one, mul_one, add_comm, mul_comm (phj (r j)) (phk (r k))]
    have hfold_filter : ∀ (L : List ℤ) (acc : LocalOpInf),
        L.foldl (fun a j => localMul a (f j (r j))) acc =
        (L.filter (fun j => r j != 0)).foldl (fun a j => localMul a (f j (r j))) acc := by
      intro L; induction L with
      | nil => intro acc; simp
      | cons j t ih =>
        intro acc; simp only [List.foldl_cons, List.filter_cons]
        by_cases hj : (r j != 0) = true
        · rw [ite_eq_left hj, List.foldl_cons, ih]
        · have hj0 : r j = 0 := by simpa using hj
          rw [ite_eq_right hj, hj0, hf0 j, localMul_one_right, ih]
    unfold applySiteChannel
    rw [hfold_filter (r.support.sort (· ≤ ·)) (Finsupp.single 0 1),
        hfold_filter (T.sort (· ≤ ·)) (Finsupp.single 0 1)]
    have hperm : List.Perm
        ((r.support.sort (· ≤ ·)).filter (fun j => r j != 0))
        ((T.sort (· ≤ ·)).filter (fun j => r j != 0)) := by
      refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _) ((Finset.sort_nodup _ _).filter _)).mpr ?_
      intro j; simp only [List.mem_filter, Finset.mem_sort, bne_iff_ne, ne_eq, Finsupp.mem_support_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨hsub (Finsupp.mem_support_iff.mpr h1), h2⟩, fun ⟨_, h2⟩ => ⟨h2, h2⟩⟩
    have : RightCommutative (fun (a : LocalOpInf) (j : ℤ) => localMul a (f j (r j))) :=
      ⟨fun a j k => hcomm a j k⟩
    exact hperm.foldl_eq (Finsupp.single 0 1)
  rw [hsingle_site p S Finset.subset_union_left,
      hsingle_site q S Finset.subset_union_right,
      hsingle_site (pauliStringMul p q).2 S (by
        intro x hx; rw [Finsupp.mem_support_iff, pauliStringMul_snd_apply] at hx
        by_contra hnot; simp only [S, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        rw [hnot.1, hnot.2] at hx; exact hx rfl)]
  have hprod_eq : (pauliStringMul p q).1 =
      (S.sort (· ≤ ·)).foldl (fun acc j => acc * pauliMulPhase (p j) (q j)) 1 := by
    unfold pauliStringMul; dsimp only
    have hfl : ∀ (L : List ℤ) (init : ℂ),
        L.foldl (fun acc j => acc * pauliMulPhase (p j) (q j)) init =
        init * (L.map (fun j => pauliMulPhase (p j) (q j))).prod := by
      intro L; induction L with
      | nil => intro init; simp
      | cons j t ih => intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]
    rw [hfl, one_mul]
    rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  rw [hprod_eq]
  have hstep_comm : ∀ j k : ℤ, j ≠ k →
      localMul (f j (p j)) (f k (q k)) = localMul (f k (q k)) (f j (p j)) := by
    intro j k hjk
    obtain ⟨aj, phj, hfj, _, _, _, _⟩ := hfs j
    obtain ⟨ak, phk, hfk, _, _, _, _⟩ := hfs k
    rw [hfj, hfk, localMul_single, localMul_single]
    have hd := pauliStringMul_comm_disjoint (pauliSite j (aj (p j))) (pauliSite k (ak (q k))) (by
      apply Finset.disjoint_left.mpr; intro x hx1 hx2
      by_cases h1 : aj (p j) = 0
      · simp [pauliSite, h1] at hx1
      · by_cases h2 : ak (q k) = 0
        · simp [pauliSite, h2] at hx2
        · rw [pauliSite_support_eq j h1, Finset.mem_singleton] at hx1
          rw [pauliSite_support_eq k h2, Finset.mem_singleton] at hx2
          exact hjk (hx1.symm.trans hx2))
    have hd' := pauliStringMul_comm_disjoint (pauliSite k (ak (q k))) (pauliSite j (aj (p j))) (by
      apply Finset.disjoint_left.mpr; intro x hx1 hx2
      by_cases h1 : ak (q k) = 0
      · simp [pauliSite, h1] at hx1
      · by_cases h2 : aj (p j) = 0
        · simp [pauliSite, h2] at hx2
        · rw [pauliSite_support_eq k h1, Finset.mem_singleton] at hx1
          rw [pauliSite_support_eq j h2, Finset.mem_singleton] at hx2
          exact hjk (hx2.symm.trans hx1))
    rw [hd.1, hd.2, hd'.1, hd'.2, mul_one, mul_one, add_comm, mul_comm (phj (p j))]
  have hgen : ∀ (L : List ℤ) (accP accQ accPQ : LocalOpInf) (ph : ℂ),
      L.Nodup →
      (∀ j ∈ L, ∀ k ∈ L, j ≠ k → localMul (f j (p j)) (f k (q k)) = localMul (f k (q k)) (f j (p j))) →
      (∀ j ∈ L, localMul (f j (p j)) accQ = localMul accQ (f j (p j))) →
      localMul accP accQ = ph • accPQ →
      localMul (L.foldl (fun a j => localMul a (f j (p j))) accP)
               (L.foldl (fun a j => localMul a (f j (q j))) accQ) =
      (L.foldl (fun a j => a * pauliMulPhase (p j) (q j)) ph) •
        L.foldl (fun a j => localMul a (f j ((pauliStringMul p q).2 j))) accPQ := by
    intro L; induction L with
    | nil => intro accP accQ accPQ ph _ _ _ h; exact h
    | cons j t ih =>
      intro accP accQ accPQ ph hnd hc hcQ hbase
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      have hcomm_self : localMul (f j (p j)) (f j (q j)) =
          pauliMulPhase (p j) (q j) • f j ((pauliStringMul p q).2 j) := by
        obtain ⟨aj, phj, hfj, _, _, hph, hidx⟩ := hfs j
        rw [hfj, hfj, hfj, pauliStringMul_snd_apply, localMul_single, pauliStringMul_single_site,
            Finsupp.smul_single, hidx, hph]
        rfl
      apply ih
      · exact hnd.2
      · intro a ha b hb hab; exact hc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab
      · intro k hk
        have hkj := hc k (List.mem_cons_of_mem _ hk) j (List.mem_cons_self ..)
          (fun h => by subst h; exact hnd.1 hk)
        rw [localMul_assoc, ← localMul_assoc (f k (p k)) accQ (f j (q j)),
            hcQ k (List.mem_cons_of_mem _ hk), localMul_assoc, hkj, ← localMul_assoc]
      · rw [localMul_assoc, ← localMul_assoc (f j (p j)) accQ (f j (q j)),
            hcQ j (List.mem_cons_self ..), localMul_assoc, hcomm_self, localMul_smul_right,
            localMul_smul_right, ← localMul_assoc, hbase, localMul_smul_left, smul_smul, mul_comm]
  exact hgen (S.sort (· ≤ ·)) (Finsupp.single 0 1) (Finsupp.single 0 1) (Finsupp.single 0 1) 1
    (Finset.sort_nodup _ _)
    (fun j _ k _ hjk => hstep_comm j k hjk)
    (fun j _ => by rw [localMul_one_right, localMul_one_left])
    (by rw [localMul_one_right, one_smul])

lemma applySiteChannel_conjKbSite_pi_4_mul (p q : PauliStringInf) :
    localMul (applySiteChannel (conjKbSite (Real.pi / 4)) p)
             (applySiteChannel (conjKbSite (Real.pi / 4)) q) =
    (pauliStringMul p q).1 •
      applySiteChannel (conjKbSite (Real.pi / 4)) (pauliStringMul p q).2 := by
  apply applySiteChannel_mul_of_siteHom (conjKbSite (Real.pi / 4))
  · intro j; simp [conjKbSite]
  · intro j
    refine ⟨fun x => match x with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2,
            fun x => match x with | 0 => 1 | 1 => 1 | 2 => -1 | 3 => 1,
            ?_, rfl, rfl, ?_, ?_⟩
    · intro x; rw [conjKbSite_pi_4_eq]; fin_cases x <;> simp [pauliSite]
    · intro x y; fin_cases x <;> fin_cases y <;> simp [pauliMulPhase, pauliMulIdx]
    · intro x y; fin_cases x <;> fin_cases y <;> decide

lemma applySiteChannel_conjFhSite_k_pi_mul (k : ℤ) (p q : PauliStringInf) :
    localMul (applySiteChannel (conjFhSite ((k : ℝ) * Real.pi)) p)
             (applySiteChannel (conjFhSite ((k : ℝ) * Real.pi)) q) =
    (pauliStringMul p q).1 •
      applySiteChannel (conjFhSite ((k : ℝ) * Real.pi)) (pauliStringMul p q).2 := by
  apply applySiteChannel_mul_of_siteHom (conjFhSite ((k : ℝ) * Real.pi))
  · intro j; simp [conjFhSite_k_pi, pauliSite]
  · intro j
    refine ⟨id, fun x => 1, ?_, rfl, rfl, ?_, ?_⟩
    · intro x; simp [conjFhSite_k_pi]
    · intro x y; simp
    · intro x y; rfl

lemma tauUhInf_k_pi_localMul_single (k : ℤ) (p q : PauliStringInf) :
    localMul (tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single p 1))
             (tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single q 1)) =
    (pauliStringMul p q).1 •
      tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single (pauliStringMul p q).2 1) := by
  have hd_mul : ∀ A B : LocalOpInf,
      applyLinInf conjDPauli (localMul A B) =
      localMul (applyLinInf conjDPauli A) (applyLinInf conjDPauli B) :=
    applyLinInf_localMul_of_pauliHom (applyLinInf conjDPauli)
      (applyLinInf_add conjDPauli) (applyLinInf_smul conjDPauli)
      (by rw [applyLinInf_single, one_smul, conjDPauli_zero])
      (fun a b => by
        rw [applyLinInf_single, applyLinInf_single, applyLinInf_single, one_smul, one_smul, one_smul,
            conjDPauli_localMul_single])
  have hfh_mul : ∀ A B : LocalOpInf,
      applyLinInf (applySiteChannel (conjFhSite ((k : ℝ) * Real.pi))) (localMul A B) =
      localMul (applyLinInf (applySiteChannel (conjFhSite ((k : ℝ) * Real.pi))) A)
               (applyLinInf (applySiteChannel (conjFhSite ((k : ℝ) * Real.pi))) B) :=
    applyLinInf_localMul_of_pauliHom (applyLinInf (applySiteChannel (conjFhSite ((k : ℝ) * Real.pi))))
      (applyLinInf_add _) (applyLinInf_smul _)
      (by rw [applyLinInf_single, one_smul, applySiteChannel_conjFhSite_k_pi])
      (fun a b => by
        rw [applyLinInf_single, applyLinInf_single, applyLinInf_single, one_smul, one_smul, one_smul,
            applySiteChannel_conjFhSite_k_pi_mul])
  rw [tauUhInf_single_comp, tauUhInf_single_comp, tauUhInf_single_comp]
  rw [← hfh_mul, ← hd_mul, applySiteChannel_conjKbSite_pi_4_mul, applyLinInf_smul, applyLinInf_smul]


end StrongETHCircuits
