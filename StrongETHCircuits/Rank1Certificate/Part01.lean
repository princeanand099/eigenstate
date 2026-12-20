import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder

open scoped BigOperators Matrix ComplexConjugate

namespace StrongETHCircuits

/-! ## 1. `tauUhInf` `*-`Homomorphism and Infinite-Chain Ray Null Operators -/

lemma localMul_sum_left' {ι : Type*} (s : Finset ι) (f : ι → LocalOpInf) (B : LocalOpInf) :
    localMul (∑ i ∈ s, f i) B = ∑ i ∈ s, localMul (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localMul_zero_left]
  | insert a t ha ih => rw [Finset.sum_insert ha, localMul_add_left, ih, Finset.sum_insert ha]

lemma localMul_sum_right' {ι : Type*} (A : LocalOpInf) (s : Finset ι) (f : ι → LocalOpInf) :
    localMul A (∑ i ∈ s, f i) = ∑ i ∈ s, localMul A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localMul_zero_right]
  | insert a t ha ih => rw [Finset.sum_insert ha, localMul_add_right, ih, Finset.sum_insert ha]

lemma localStar_sum' {ι : Type*} (s : Finset ι) (f : ι → LocalOpInf) :
    localStar (∑ i ∈ s, f i) = ∑ i ∈ s, localStar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localStar_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, localStar_add, ih, Finset.sum_insert ha]

lemma applyLinInf_localMul_of_single (f : LocalOpInf → LocalOpInf)
    (hadd : ∀ A B, f (A + B) = f A + f B) (hsmul : ∀ (c : ℂ) A, f (c • A) = c • f A)
    (hmul : ∀ p q : PauliStringInf,
      localMul (f (Finsupp.single p 1)) (f (Finsupp.single q 1)) =
      (pauliStringMul p q).1 • f (Finsupp.single (pauliStringMul p q).2 1))
    (A B : LocalOpInf) :
    f (localMul A B) = localMul (f A) (f B) := by
  induction A using Finsupp.induction_linear with
  | zero =>
    have hz : f 0 = 0 := by simpa using hsmul 0 0
    simp [hz, localMul_zero_left]
  | add a1 a2 h1 h2 =>
    rw [localMul_add_left, hadd, hadd, localMul_add_left, h1, h2]
  | single p c =>
    induction B using Finsupp.induction_linear with
    | zero =>
      have hz : f 0 = 0 := by simpa using hsmul 0 0
      simp [hz, localMul_zero_right]
    | add b1 b2 h1 h2 =>
      rw [localMul_add_right, hadd, hadd, localMul_add_right, h1, h2]
    | single q d =>
      rw [localMul_single,
          show Finsupp.single p c = c • Finsupp.single p 1 by simp,
          show Finsupp.single q d = d • Finsupp.single q 1 by simp,
          show Finsupp.single (pauliStringMul p q).2 (c * d * (pauliStringMul p q).1) =
            (c * d * (pauliStringMul p q).1) • Finsupp.single (pauliStringMul p q).2 1 by simp,
          hsmul, hsmul, hsmul, localMul_smul_left, localMul_smul_right,
          hmul p q, smul_smul, smul_smul]

lemma applyLinInf_localStar_of_single (f : LocalOpInf → LocalOpInf)
    (hadd : ∀ A B, f (A + B) = f A + f B) (hsmul : ∀ (c : ℂ) A, f (c • A) = c • f A)
    (hstar : ∀ p : PauliStringInf, localStar (f (Finsupp.single p 1)) = f (Finsupp.single p 1))
    (A : LocalOpInf) :
    localStar (f A) = f (localStar A) := by
  induction A using Finsupp.induction_linear with
  | zero =>
    have hz : f 0 = 0 := by simpa using hsmul 0 0
    simp [hz, localStar_zero]
  | add a1 a2 h1 h2 =>
    rw [hadd, localStar_add, localStar_add, hadd, h1, h2]
  | single p c =>
    rw [localStar_single,
        show Finsupp.single p c = c • Finsupp.single p 1 by simp,
        show Finsupp.single p (conj c) = conj c • Finsupp.single p 1 by simp,
        hsmul, localStar_smul, hstar, hsmul]

lemma pauliStringMul_single_site_rc (j : ℤ) (a b : Fin 4) :
    pauliStringMul (pauliSite j a) (pauliSite j b) =
      (pauliMulPhase a b, pauliSite j (pauliMulIdx a b)) := by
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

lemma localMul_site_single (j : ℤ) (a b : Fin 4) :
    localMul (Finsupp.single (pauliSite j a) 1) (Finsupp.single (pauliSite j b) 1) =
      pauliMulPhase a b • Finsupp.single (pauliSite j (pauliMulIdx a b)) 1 := by
  rw [localMul_single, pauliStringMul_single_site_rc, Finsupp.smul_single]; simp

lemma conjFhSite_mul (h : ℝ) (j : ℤ) (a b : Fin 4) :
    localMul (conjFhSite h j a) (conjFhSite h j b) =
      pauliMulPhase a b • conjFhSite h j (pauliMulIdx a b) := by
  have hcs : Complex.cos (2 * (h : ℂ)) ^ 2 + Complex.sin (2 * (h : ℂ)) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq _
  have hsc : Complex.sin (2 * (h : ℂ)) ^ 2 + Complex.cos (2 * (h : ℂ)) ^ 2 = 1 :=
    Complex.sin_sq_add_cos_sq _
  fin_cases a <;> fin_cases b <;>
    simp only [conjFhSite, pauliMulPhase, pauliMulIdx,
      localMul_add_left, localMul_add_right, localMul_single,
      pauliStringMul_zero_left, pauliStringMul_zero_right,
      pauliStringMul_single_site_rc, pauliSite_zero,
      one_mul, mul_one]
  all_goals
    ext p; simp [Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul]
    try split_ifs <;>
      (first | ring1
             | linear_combination hcs
             | linear_combination hsc
             | linear_combination Complex.I * hcs
             | linear_combination -Complex.I * hcs)

lemma conjFhSite_hermitian (h : ℝ) (j : ℤ) (a : Fin 4) :
    localStar (conjFhSite h j a) = conjFhSite h j a := by
  have hc : conj (Complex.cos (2 * (h : ℂ))) = Complex.cos (2 * (h : ℂ)) := by
    rw [show (2 : ℂ) * (h : ℂ) = ((2 * h : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
        Complex.conj_ofReal]
  have hs : conj (Complex.sin (2 * (h : ℂ))) = Complex.sin (2 * (h : ℂ)) := by
    rw [show (2 : ℂ) * (h : ℂ) = ((2 * h : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
        Complex.conj_ofReal]
  fin_cases a <;>
    simp [conjFhSite, localStar_add, localStar_neg, localStar_single, hc, hs]

lemma applySiteChannel_comm_step (f : ℤ → Fin 4 → LocalOpInf)
    (hfsupp : ∀ j a, ∀ q ∈ (f j a).support, ∀ m, m ≠ j → q m = 0)
    {j k : ℤ} (hjk : j ≠ k) (a b : Fin 4) :
    localMul (f j a) (f k b) = localMul (f k b) (f j a) := by
  have hlhs : localMul (f j a) (f k b) =
      ∑ r ∈ (f j a).support, ∑ s ∈ (f k b).support,
        Finsupp.single (pauliStringMul r s).2 ((f j a r) * (f k b s) * (pauliStringMul r s).1) := rfl
  have hrhs : localMul (f k b) (f j a) =
      ∑ s ∈ (f k b).support, ∑ r ∈ (f j a).support,
        Finsupp.single (pauliStringMul s r).2 ((f k b s) * (f j a r) * (pauliStringMul s r).1) := rfl
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun r hr => ?_
  have hd : Disjoint r.support s.support := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    have hmj : m = j := by by_contra h; exact (Finsupp.mem_support_iff.mp hm1) (hfsupp j a r hr m h)
    have hmk : m = k := by by_contra h; exact (Finsupp.mem_support_iff.mp hm2) (hfsupp k b s hs m h)
    exact hjk (hmj.symm.trans hmk)
  have hc1 := pauliStringMul_comm_disjoint r s hd
  have hc2 := pauliStringMul_comm_disjoint s r hd.symm
  rw [hc1.1, hc2.1, hc1.2, hc2.2, add_comm, mul_comm (f j a r)]

lemma applySiteChannel_mul_of_alg (f : ℤ → Fin 4 → LocalOpInf)
    (hf0 : ∀ j, f j 0 = Finsupp.single 0 1)
    (hfsupp : ∀ j a, ∀ q ∈ (f j a).support, ∀ m, m ≠ j → q m = 0)
    (hfmul : ∀ j a b, localMul (f j a) (f j b) = pauliMulPhase a b • f j (pauliMulIdx a b))
    (p q : PauliStringInf) :
    localMul (applySiteChannel f p) (applySiteChannel f q) =
      (pauliStringMul p q).1 • applySiteChannel f (pauliStringMul p q).2 := by
  have hstep_comm : ∀ j k : ℤ, j ≠ k → ∀ a b : Fin 4,
      localMul (f j a) (f k b) = localMul (f k b) (f j a) :=
    fun _ _ hjk a b => applySiteChannel_comm_step f hfsupp hjk a b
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
      · rw [localMul_assoc, localMul_assoc, hstep_comm j k hjk]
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
      hsingle_site (pauliStringMul p q).2 S (pauliStringMul_support_subset p q)]
  have hprod_eq : (pauliStringMul p q).1 =
      (S.sort (· ≤ ·)).foldl (fun acc j => acc * pauliMulPhase (p j) (q j)) 1 := by
    unfold pauliStringMul; dsimp only
    have hfl : ∀ (L : List ℤ) (init : ℂ),
        L.foldl (fun acc j => acc * pauliMulPhase (p j) (q j)) init =
        init * (L.map (fun j => pauliMulPhase (p j) (q j))).prod := by
      intro L; induction L with
      | nil => intro init; simp
      | cons j t ih => intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]
    rw [hfl, one_mul, Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  rw [hprod_eq]
  have hgen : ∀ (L : List ℤ) (accP accQ accPQ : LocalOpInf) (ph : ℂ),
      L.Nodup →
      (∀ j ∈ L, localMul (f j (p j)) accQ = localMul accQ (f j (p j))) →
      localMul accP accQ = ph • accPQ →
      localMul (L.foldl (fun a j => localMul a (f j (p j))) accP)
               (L.foldl (fun a j => localMul a (f j (q j))) accQ) =
      (L.foldl (fun a j => a * pauliMulPhase (p j) (q j)) ph) •
        L.foldl (fun a j => localMul a (f j ((pauliStringMul p q).2 j))) accPQ := by
    intro L; induction L with
    | nil => intro accP accQ accPQ ph _ _ h; exact h
    | cons j t ih =>
      intro accP accQ accPQ ph hnd hcQ hbase
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      have hcomm_self : localMul (f j (p j)) (f j (q j)) =
          pauliMulPhase (p j) (q j) • f j ((pauliStringMul p q).2 j) := by
        rw [pauliStringMul_snd_apply]; exact hfmul j (p j) (q j)
      apply ih
      · exact hnd.2
      · intro k hk
        have hkj : localMul (f k (p k)) (f j (q j)) = localMul (f j (q j)) (f k (p k)) :=
          hstep_comm k j (fun h => by subst h; exact hnd.1 hk) (p k) (q j)
        rw [localMul_assoc, ← localMul_assoc (f k (p k)) accQ (f j (q j)),
            hcQ k (List.mem_cons_of_mem _ hk), localMul_assoc, hkj, ← localMul_assoc]
      · rw [localMul_assoc, ← localMul_assoc (f j (p j)) accQ (f j (q j)),
            hcQ j (List.mem_cons_self ..), localMul_assoc, hcomm_self, localMul_smul_right,
            localMul_smul_right, ← localMul_assoc, hbase, localMul_smul_left, smul_smul, mul_comm]
  exact hgen (S.sort (· ≤ ·)) (Finsupp.single 0 1) (Finsupp.single 0 1) (Finsupp.single 0 1) 1
    (Finset.sort_nodup _ _)
    (fun j _ => by rw [localMul_one_right, localMul_one_left])
    (by rw [localMul_one_right, one_smul])

lemma applySiteChannel_star_of_alg (f : ℤ → Fin 4 → LocalOpInf)
    (hfsupp : ∀ j a, ∀ q ∈ (f j a).support, ∀ m, m ≠ j → q m = 0)
    (hfH : ∀ j a, localStar (f j a) = f j a)
    (p : PauliStringInf) :
    localStar (applySiteChannel f p) = applySiteChannel f p := by
  unfold applySiteChannel
  have hgen : ∀ (L : List ℤ) (acc : LocalOpInf),
      L.Nodup →
      localStar acc = acc →
      (∀ j ∈ L, localMul (f j (p j)) acc = localMul acc (f j (p j))) →
      localStar (L.foldl (fun a j => localMul a (f j (p j))) acc) =
      L.foldl (fun a j => localMul a (f j (p j))) acc := by
    intro L; induction L with
    | nil => intro acc _ h _; exact h
    | cons j t ih =>
      intro acc hnd hacc hc
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      apply ih
      · exact hnd.2
      · rw [localStar_localMul, hfH, hacc, hc j (List.mem_cons_self ..)]
      · intro k hk
        have hkj := applySiteChannel_comm_step f hfsupp (fun h : k = j => hnd.1 (h ▸ hk)) (p k) (p j)
        rw [localMul_assoc, ← localMul_assoc (f k (p k)) acc (f j (p j)),
            hc k (List.mem_cons_of_mem _ hk), localMul_assoc, hkj, ← localMul_assoc]
  exact hgen (p.support.sort (· ≤ ·)) (Finsupp.single 0 1) (Finset.sort_nodup _ _)
    localStar_one (fun j _ => by rw [localMul_one_right, localMul_one_left])

lemma conjKbSite_pi_4_supp (j : ℤ) (a : Fin 4) (q : PauliStringInf)
    (hq : q ∈ (conjKbSite (Real.pi / 4) j a).support) (m : ℤ) (hm : m ≠ j) : q m = 0 := by
  rw [conjKbSite_pi_4] at hq
  fin_cases a <;> simp only at hq
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hq)]; rfl
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hq)]; exact pauliSite_apply_ne hm 1
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hq)]; exact pauliSite_apply_ne hm 3
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hq)]; exact pauliSite_apply_ne hm 2

lemma conjFhSite_supp (h : ℝ) (j : ℤ) (a : Fin 4) (q : PauliStringInf)
    (hq : q ∈ (conjFhSite h j a).support) (m : ℤ) (hm : m ≠ j) : q m = 0 := by
  fin_cases a <;> simp only [conjFhSite] at hq
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hq)]; rfl
  · rcases Finset.mem_union.mp (Finsupp.support_add hq) with h1 | h2
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]; exact pauliSite_apply_ne hm 1
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; exact pauliSite_apply_ne hm 2
  · rcases Finset.mem_union.mp (Finsupp.support_add hq) with h1 | h2
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]; exact pauliSite_apply_ne hm 1
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; exact pauliSite_apply_ne hm 2
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hq)]; exact pauliSite_apply_ne hm 3

lemma conjKbSite_pi_4_mul (j : ℤ) (a b : Fin 4) :
    localMul (conjKbSite (Real.pi / 4) j a) (conjKbSite (Real.pi / 4) j b) =
      pauliMulPhase a b • conjKbSite (Real.pi / 4) j (pauliMulIdx a b) := by
  fin_cases a <;> fin_cases b <;>
    simp [conjKbSite_pi_4, localMul_single, localMul_neg_left, localMul_neg_right,
      pauliStringMul_zero_left, pauliStringMul_zero_right,
      pauliStringMul_single_site_rc, pauliMulPhase, pauliMulIdx, pauliSite_zero,
      Finsupp.smul_single]

lemma conjKbSite_pi_4_hermitian (j : ℤ) (a : Fin 4) :
    localStar (conjKbSite (Real.pi / 4) j a) = conjKbSite (Real.pi / 4) j a := by
  fin_cases a <;> simp [conjKbSite_pi_4, localStar_neg, localStar_single]

lemma conjDPauli_star (p : PauliStringInf) :
    localStar (conjDPauli p) = conjDPauli p := by
  obtain ⟨ph, q, _, _, hq⟩ := conjDPauli_spec p
  have hsq : localMul (conjDPauli p) (conjDPauli p) = Finsupp.single 0 1 := by
    rw [conjDPauli_localMul_single, pauliStringMul_self, one_smul, conjDPauli_zero]
  rw [hq, localMul_single, pauliStringMul_self] at hsq
  have hph2 : ph * ph = 1 := by
    have := congrArg (fun x : LocalOpInf => x 0) hsq
    simpa using this
  have hreal : conj ph = ph := by
    rcases mul_self_eq_one_iff.mp hph2 with rfl | rfl <;> simp
  rw [hq, localStar_single, hreal]

lemma tauUhInf_localMul (h : ℝ) (A B : LocalOpInf) :
    tauUhInf h (localMul A B) = localMul (tauUhInf h A) (tauUhInf h B) := by
  have h1 : ∀ X Y : LocalOpInf,
      applyLinInf (applySiteChannel (conjKbSite (Real.pi / 4))) (localMul X Y) =
      localMul (applyLinInf (applySiteChannel (conjKbSite (Real.pi / 4))) X)
               (applyLinInf (applySiteChannel (conjKbSite (Real.pi / 4))) Y) :=
    applyLinInf_localMul_of_single _ (applyLinInf_add _) (applyLinInf_smul _) fun p q => by
      simp only [applyLinInf_single, one_smul]
      exact applySiteChannel_mul_of_alg _ (fun j => by simp [conjKbSite_pi_4])
        conjKbSite_pi_4_supp conjKbSite_pi_4_mul p q
  have h2 : ∀ X Y : LocalOpInf,
      applyLinInf conjDPauli (localMul X Y) =
      localMul (applyLinInf conjDPauli X) (applyLinInf conjDPauli Y) :=
    applyLinInf_localMul_of_single _ (applyLinInf_add _) (applyLinInf_smul _) fun p q => by
      simp only [applyLinInf_single, one_smul]
      exact conjDPauli_localMul_single p q
  have h3 : ∀ X Y : LocalOpInf,
      applyLinInf (applySiteChannel (conjFhSite h)) (localMul X Y) =
      localMul (applyLinInf (applySiteChannel (conjFhSite h)) X)
               (applyLinInf (applySiteChannel (conjFhSite h)) Y) :=
    applyLinInf_localMul_of_single _ (applyLinInf_add _) (applyLinInf_smul _) fun p q => by
      simp only [applyLinInf_single, one_smul]
      exact applySiteChannel_mul_of_alg _ (fun j => by simp [conjFhSite])
        (conjFhSite_supp h) (conjFhSite_mul h) p q
  change applyLinInf (applySiteChannel (conjFhSite h))
      (applyLinInf conjDPauli
        (applyLinInf (applySiteChannel (conjKbSite (Real.pi / 4))) (localMul A B))) = _
  rw [h1, h2, h3]; rfl

lemma tauUhInf_localStar (h : ℝ) (A : LocalOpInf) :
    localStar (tauUhInf h A) = tauUhInf h (localStar A) := by
  have h1 : ∀ X : LocalOpInf,
      localStar (applyLinInf (applySiteChannel (conjKbSite (Real.pi / 4))) X) =
      applyLinInf (applySiteChannel (conjKbSite (Real.pi / 4))) (localStar X) :=
    applyLinInf_localStar_of_single _ (applyLinInf_add _) (applyLinInf_smul _) fun p => by
      simp only [applyLinInf_single, one_smul]
      exact applySiteChannel_star_of_alg _ conjKbSite_pi_4_supp conjKbSite_pi_4_hermitian p
  have h2 : ∀ X : LocalOpInf,
      localStar (applyLinInf conjDPauli X) = applyLinInf conjDPauli (localStar X) :=
    applyLinInf_localStar_of_single _ (applyLinInf_add _) (applyLinInf_smul _) fun p => by
      simp only [applyLinInf_single, one_smul]
      exact conjDPauli_star p
  have h3 : ∀ X : LocalOpInf,
      localStar (applyLinInf (applySiteChannel (conjFhSite h)) X) =
      applyLinInf (applySiteChannel (conjFhSite h)) (localStar X) :=
    applyLinInf_localStar_of_single _ (applyLinInf_add _) (applyLinInf_smul _) fun p => by
      simp only [applyLinInf_single, one_smul]
      exact applySiteChannel_star_of_alg _ (conjFhSite_supp h) (conjFhSite_hermitian h) p
  change localStar (applyLinInf (applySiteChannel (conjFhSite h))
      (applyLinInf conjDPauli
        (applyLinInf (applySiteChannel (conjKbSite (Real.pi / 4))) A))) = _
  rw [h3, h2, h1]; rfl

noncomputable def rhoUhInf (h : ℝ) (A : LocalOpInf) : LocalOpInf :=
  shiftOpInf (-1) (tauUhInf h A)

lemma rhoUhInf_add (h : ℝ) (A B : LocalOpInf) :
    rhoUhInf h (A + B) = rhoUhInf h A + rhoUhInf h B := by
  simp [rhoUhInf, tauUhInf_add, shiftOpInf_add]

lemma rhoUhInf_smul (h : ℝ) (c : ℂ) (A : LocalOpInf) :
    rhoUhInf h (c • A) = c • rhoUhInf h A := by
  simp [rhoUhInf, tauUhInf_smul, shiftOpInf_smul]

lemma rhoUhInf_localMul (h : ℝ) (A B : LocalOpInf) :
    rhoUhInf h (localMul A B) = localMul (rhoUhInf h A) (rhoUhInf h B) := by
  simp [rhoUhInf, tauUhInf_localMul, shiftOpInf_localMul]

lemma rhoUhInf_localStar (h : ℝ) (A : LocalOpInf) :
    localStar (rhoUhInf h A) = rhoUhInf h (localStar A) := by
  unfold rhoUhInf
  rw [← shiftOpInf_localStar, tauUhInf_localStar]

lemma rhoUhInf_iter_localMul (h : ℝ) (k : ℕ) (A B : LocalOpInf) :
    (rhoUhInf h)^[k] (localMul A B) = localMul ((rhoUhInf h)^[k] A) ((rhoUhInf h)^[k] B) := by
  induction k generalizing A B with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, rhoUhInf_localMul, ih]

lemma rhoUhInf_iter_add (h : ℝ) (k : ℕ) (A B : LocalOpInf) :
    (rhoUhInf h)^[k] (A + B) = (rhoUhInf h)^[k] A + (rhoUhInf h)^[k] B := by
  induction k generalizing A B with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, rhoUhInf_add, ih]

lemma rhoUhInf_iter_zero (h : ℝ) (k : ℕ) : (rhoUhInf h)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, rhoUhInf, tauUhInf_zero, shiftOpInf_zero, ih]

lemma rhoUhInf_iter_one (h : ℝ) (k : ℕ) :
    (rhoUhInf h)^[k] (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, rhoUhInf, tauUhInf_one, shiftOpInf_one, ih]

lemma rhoUhInf_iter_hermitian (h : ℝ) (k : ℕ) {A : LocalOpInf} (hA : localStar A = A) :
    localStar ((rhoUhInf h)^[k] A) = (rhoUhInf h)^[k] A := by
  induction k generalizing A with
  | zero => exact hA
  | succ k ih => simp only [Function.iterate_succ_apply]; exact ih (by rw [rhoUhInf_localStar, hA])

lemma rhoUhInf_iter_sq (h : ℝ) (k : ℕ) {A : LocalOpInf}
    (hA : localMul A A = Finsupp.single 0 1) :
    localMul ((rhoUhInf h)^[k] A) ((rhoUhInf h)^[k] A) = Finsupp.single 0 1 := by
  rw [← rhoUhInf_iter_localMul, hA, rhoUhInf_iter_one]

lemma rhoUhInf_iter_inv (h : ℝ) (ω : InfChainState) (hinv : isTauShiftInvariant h ω)
    (k : ℕ) (A : LocalOpInf) :
    ω.toFun ((rhoUhInf h)^[k] A) = ω.toFun A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih, rhoUhInf, shiftOpInf_inv ω hinv.2 (-1), hinv.1]

def EdgeInv (b : ℤ) (q : PauliStringInf) : Prop :=
  (∀ m : ℤ, b < m → q m = 0) ∧ q b = 3 ∧ isInPlane (q (b - 1)) = true

lemma applySiteChannel_conjFh_preserves_vals (h : ℝ) (q : PauliStringInf)
    (b : ℤ) (hout : ∀ m : ℤ, b + 1 < m → q m = 0)
    (hb1 : q (b + 1) = 3) (hb : isInPlane (q b) = true) :
    InPauliSpanInf (fun r => (∀ m : ℤ, b + 1 < m → r m = 0) ∧ r (b + 1) = 3 ∧ isInPlane (r b) = true)
      (applySiteChannel (conjFhSite h) q) := by
  unfold applySiteChannel
  have hgen : ∀ (L : List ℤ) (init : LocalOpInf),
      L.Nodup →
      (∀ j ∈ L, j ∈ q.support) →
      InPauliSpanInf (fun r => (∀ m, b + 1 < m → r m = 0) ∧
        r (b + 1) = (if b + 1 ∈ L then 0 else 3) ∧
        isInPlane (r b) = (if b ∈ L then false else true)) init →
      InPauliSpanInf (fun r => (∀ m, b + 1 < m → r m = 0) ∧ r (b + 1) = 3 ∧ isInPlane (r b) = true)
        (L.foldl (fun acc j => localMul acc (conjFhSite h j (q j))) init) := by
    intro L; induction L with
    | nil =>
      intro init _ _ hinit
      simpa using hinit
    | cons j t ih =>
      intro init hnd hmem hinit
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      have hjt : j ∉ t := hnd.1
      have hjp : q j ≠ 0 := Finsupp.mem_support_iff.mp (hmem j (List.mem_cons_self ..))
      have hfh_span : InPauliSpanInf (fun s => (∀ m, m ≠ j → s m = 0) ∧
          (j = b + 1 → s (b + 1) = 3) ∧ (j = b → isInPlane (s b) = true))
          (conjFhSite h j (q j)) := by
        intro s hs
        refine ⟨fun m hm => conjFhSite_supp h j (q j) s hs m hm, ?_, ?_⟩
        · intro hjb
          have hqb1 : q j = 3 := hjb ▸ hb1
          rw [hqb1] at hs; simp only [conjFhSite] at hs
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs), hjb, pauliSite_apply_self]
        · intro hjb
          have hqb_ip : isInPlane (q j) = true := hjb ▸ hb
          have hqj : q j = 1 ∨ q j = 2 := by
            match hv : q j with
            | 0 => simp [hv, isInPlane] at hqb_ip
            | 1 => left; rfl | 2 => right; rfl
            | 3 => simp [hv, isInPlane] at hqb_ip
          rcases hqj with hv | hv <;> rw [hv] at hs <;> simp only [conjFhSite] at hs <;>
            (rcases Finset.mem_union.mp (Finsupp.support_add hs) with h1 | h2
             · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1), hjb, pauliSite_apply_self]; rfl
             · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2), hjb, pauliSite_apply_self]; rfl)
      apply ih
      · exact hnd.2
      · intro x hx; exact hmem x (List.mem_cons_of_mem _ hx)
      · exact InPauliSpanInf.localMul hinit hfh_span fun r s hr hs => by
          refine ⟨?_, ?_, ?_⟩
          · intro m hm
            have hmj : m ≠ j := by
              intro heq; subst heq; exact hjp (hout m hm)
            rw [pauliStringMul_snd_apply, hr.1 m hm, hs.1 m hmj, pauliMulIdx_zero_left]
          · rw [pauliStringMul_snd_apply]
            by_cases hjb : j = b + 1
            · have hnot : b + 1 ∉ t := hjb ▸ hjt
              have hrm : r (b + 1) = 0 := by simpa [hjb] using hr.2.1
              rw [hrm, hs.2.1 hjb, pauliMulIdx_zero_left]; simp [hnot]
            · rw [hs.1 (b + 1) (Ne.symm hjb), pauliMulIdx_zero_right]
              simpa [Ne.symm hjb] using hr.2.1
          · rw [pauliStringMul_snd_apply]
            by_cases hjb : j = b
            · have hnot : b ∉ t := hjb ▸ hjt
              have hrf : isInPlane (r b) = false := by simpa [hjb] using hr.2.2
              rw [isInPlane_pauliMulIdx, hrf, hs.2.2 hjb]; simp [hnot]
            · rw [hs.1 b (Ne.symm hjb), pauliMulIdx_zero_right]
              simpa [Ne.symm hjb] using hr.2.2
  have hb1_mem : b + 1 ∈ q.support.sort (· ≤ ·) := by
    rw [Finset.mem_sort, Finsupp.mem_support_iff, hb1]; decide
  have hb_mem : b ∈ q.support.sort (· ≤ ·) := by
    rw [Finset.mem_sort, Finsupp.mem_support_iff]
    intro h0; simp [h0, isInPlane] at hb
  exact hgen (q.support.sort (· ≤ ·)) (Finsupp.single 0 1) (Finset.sort_nodup _ _)
    (fun j hj => (Finset.mem_sort (· ≤ ·)).mp hj)
    (InPauliSpanInf.single 1 ⟨fun _ _ => rfl, by simp [hb1_mem], by simp [hb_mem, isInPlane]⟩)

lemma rhoUhInf_single_edge (h : ℝ) (p : PauliStringInf) (b : ℤ)
    (hout : ∀ m : ℤ, b < m → p m = 0)
    (hpb : p b = 1 ∨ p b = 3) :
    InPauliSpanInf (EdgeInv b) (rhoUhInf h (Finsupp.single p 1)) := by
  unfold rhoUhInf
  rw [tauUhInf_single_comp]
  obtain ⟨q1, ph1, hq1, _, hkb⟩ := applySiteChannel_conjKbSite_pi_4 p
  rw [hkb, show Finsupp.single q1 ph1 = ph1 • Finsupp.single q1 1 by simp,
      applyLinInf_smul, applyLinInf_single, one_smul]
  obtain ⟨ph2, q2, _, hq2, hd⟩ := conjDPauli_spec q1
  rw [hd, show Finsupp.single q2 ph2 = ph2 • Finsupp.single q2 1 by simp,
      applyLinInf_smul, applyLinInf_smul, applyLinInf_single, one_smul,
      smul_smul, shiftOpInf_smul]
  have hq1_out : ∀ m : ℤ, b < m → q1 m = 0 := fun m hm => by
    rw [hq1 m, hout m hm]
  have hq1_b_ip : isInPlane (q1 b) = true := by
    rw [hq1 b]; rcases hpb with hv | hv <;> rw [hv] <;> rfl
  have hq2_out : ∀ m : ℤ, b + 1 < m → q2 m = 0 := fun m hm => by
    rw [hq2 m, hq1_out m (by omega), hq1_out (m - 1) (by omega), hq1_out (m + 1) (by omega)]
    rfl
  have hq2_b1 : q2 (b + 1) = 3 := by
    rw [hq2 (b + 1), hq1_out (b + 1) (by omega), hq1_out (b + 1 + 1) (by omega),
        show b + 1 - 1 = b by omega, hq1_b_ip]
    rfl
  have hq2_b : isInPlane (q2 b) = true := by
    rw [hq2 b, isInPlane_pauliMulIdx, hq1_b_ip]
    have hq1_b1 : q1 (b + 1) = 0 := hq1_out (b + 1) (by omega)
    rw [hq1_b1]
    cases isInPlane (q1 (b - 1)) <;> decide
  have hfh := applySiteChannel_conjFh_preserves_vals h q2 b hq2_out hq2_b1 hq2_b
  apply InPauliSpanInf.smul
  intro r hr
  unfold shiftOpInf at hr
  have : ∃ s ∈ (applySiteChannel (conjFhSite h) q2).support, r = shiftPauli (-1) s := by
    rw [Finsupp.mem_support_iff, Finsupp.sum_apply] at hr
    by_contra hnone; push Not at hnone; apply hr
    apply Finset.sum_eq_zero; intro s hs
    exact Finsupp.single_eq_of_ne (hnone s hs)
  obtain ⟨s, hs, rfl⟩ := this
  obtain ⟨hso, hsb1, hsb⟩ := hfh s hs
  refine ⟨fun m hm => ?_, ?_, ?_⟩
  · rw [shiftPauli_apply, show m - -1 = m + 1 by omega]; exact hso (m + 1) (by omega)
  · rw [shiftPauli_apply, show b - -1 = b + 1 by omega]; exact hsb1
  · rw [shiftPauli_apply, show b - 1 - -1 = b by omega]; exact hsb

lemma rhoUhInf_preserves_edgeInv (h : ℝ) (b : ℤ) (A : LocalOpInf)
    (hA : InPauliSpanInf (EdgeInv b) A) :
    InPauliSpanInf (EdgeInv b) (rhoUhInf h A) := by
  have : A = ∑ p ∈ A.support, A p • Finsupp.single p 1 := by
    ext q; rw [Finsupp.finsetSum_apply]
    by_cases hq : q ∈ A.support
    · rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hpq; simp [Finsupp.single_eq_of_ne (Ne.symm hpq)]
      · intro h'; exact absurd hq h'
    · rw [Finsupp.notMem_support_iff.mp hq, Finset.sum_eq_zero]
      intro p hp; simp [Finsupp.single_eq_of_ne (show q ≠ p from fun heq => hq (heq ▸ hp))]
  rw [this]
  have hsum : ∀ (s : Finset PauliStringInf),
      (∀ p ∈ s, EdgeInv b p) →
      InPauliSpanInf (EdgeInv b) (rhoUhInf h (∑ p ∈ s, A p • Finsupp.single p 1)) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp [rhoUhInf, tauUhInf_zero, shiftOpInf_zero, InPauliSpanInf.zero]
    | insert p t hpt ih =>
      intro hs
      rw [Finset.sum_insert hpt, rhoUhInf_add, rhoUhInf_smul]
      have hp := hs p (Finset.mem_insert_self _ _)
      exact (InPauliSpanInf.smul _ (rhoUhInf_single_edge h p b hp.1 (Or.inr hp.2.1))).add
        (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)))
  exact hsum A.support hA

lemma pauli_anticomm_of_span_right {p : PauliStringInf} {A : LocalOpInf} {P : PauliStringInf → Prop}
    (hA : InPauliSpanInf P A)
    (hodd : ∀ q, P q → Odd ((p.support ∪ q.support).filter
      (fun j => p j ≠ 0 ∧ q j ≠ 0 ∧ p j ≠ q j)).card) :
    localMul (Finsupp.single p 1) A + localMul A (Finsupp.single p 1) = 0 := by
  have : A = ∑ q ∈ A.support, A q • Finsupp.single q 1 := by
    ext r; rw [Finsupp.finsetSum_apply]
    by_cases hr : r ∈ A.support
    · rw [Finset.sum_eq_single r]
      · simp
      · intro q _ hqr; simp [Finsupp.single_eq_of_ne (Ne.symm hqr)]
      · intro h'; exact absurd hr h'
    · rw [Finsupp.notMem_support_iff.mp hr, Finset.sum_eq_zero]
      intro q hq; simp [Finsupp.single_eq_of_ne (show r ≠ q from fun heq => hr (heq ▸ hq))]
  rw [this, localMul_sum_right', localMul_sum_left', ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro q hq
  rw [localMul_smul_right, localMul_smul_left, ← smul_add, pauli_single_anticomm p q (hodd q (hA q hq)),
      smul_zero]

lemma omega_zero_of_ray_clique (h : ℝ) (ω : InfChainState) (hinv : isTauShiftInvariant h ω)
    (p : PauliStringInf)
    (hanti : ∀ k : ℕ, 0 < k →
      localMul (Finsupp.single p 1) ((rhoUhInf h)^[k] (Finsupp.single p 1)) +
      localMul ((rhoUhInf h)^[k] (Finsupp.single p 1)) (Finsupp.single p 1) = 0) :
    ω.toFun (Finsupp.single p 1) = 0 := by
  have hle : ∀ m : ℕ, 0 < m → ‖ω.toFun (Finsupp.single p 1)‖ ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro m hm
    exact lem_clique_inf hm ω (fun i : Fin m => (rhoUhInf h)^[i.val] (Finsupp.single p 1))
      (fun i => rhoUhInf_iter_hermitian h i.val (pauli_single_hermitian p))
      (fun i => rhoUhInf_iter_sq h i.val (pauli_single_sq p))
      (fun i j hij => by
        wlog hlt : i.val < j.val generalizing i j
        · rw [add_comm]; exact this j i hij.symm
            (lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hij (Fin.ext heq.symm)))
        · have hj : j.val = i.val + (j.val - i.val) := by omega
          rw [hj, Function.iterate_add_apply, ← rhoUhInf_iter_localMul, ← rhoUhInf_iter_localMul,
              ← rhoUhInf_iter_add, hanti (j.val - i.val) (by omega), rhoUhInf_iter_zero])
      (fun i => rhoUhInf_iter_inv h ω hinv i.val (Finsupp.single p 1))
  have hzero : ‖ω.toFun (Finsupp.single p 1)‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖ω.toFun (Finsupp.single p 1)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ‖ω.toFun (Finsupp.single p 1)‖ ^ 2)
    have hm_pos : 0 < m := by
      have h1 : (0 : ℝ) < m := lt_trans (by positivity) hm
      exact_mod_cast h1
    have hbd := hle m hm_pos
    have hsq : ‖ω.toFun (Finsupp.single p 1)‖ ^ 2 ≤ 1 / (m : ℝ) := by
      have hr : (m : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (m : ℝ) := by
        rw [Real.rpow_neg (Nat.cast_nonneg m), ← one_div, ← Real.sqrt_eq_rpow]
      rw [hr] at hbd
      have := pow_le_pow_left₀ (norm_nonneg _) hbd 2
      rwa [one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m), ← one_div] at this
    have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have h1 := (le_div_iff₀ hm_r).mp hsq
    have h2 := (div_lt_iff₀ (sq_pos_of_pos hpos)).mp hm
    linarith
  exact norm_eq_zero.mp hzero

lemma omega_X0_eq_zero (h : ℝ) (ω : InfChainState) (hinv : isTauShiftInvariant h ω) :
    ω.toFun pauliX0 = 0 := by
  apply omega_zero_of_ray_clique h ω hinv (pauliSite 0 1)
  intro k hk
  have hspan : InPauliSpanInf (EdgeInv 0) ((rhoUhInf h)^[k] (Finsupp.single (pauliSite 0 1) 1)) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    induction n with
    | zero =>
      simpa using rhoUhInf_single_edge h (pauliSite 0 1) 0
        (fun m hm => pauliSite_apply_ne (by omega) 1)
        (Or.inl (pauliSite_apply_self 0 1))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact rhoUhInf_preserves_edgeInv h 0 _ (ih (Nat.succ_pos n))
  apply pauli_anticomm_of_span_right hspan
  intro q hq
  have hset : ((pauliSite 0 1).support ∪ q.support).filter
      (fun j => pauliSite 0 1 j ≠ 0 ∧ q j ≠ 0 ∧ pauliSite 0 1 j ≠ q j) = {0} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hj1, _, _⟩
      by_contra hj0; exact hj1 (pauliSite_apply_ne hj0 1)
    · rintro rfl
      refine ⟨Or.inl (by rw [pauliSite_support_eq 0 (by decide)]; simp),
        by rw [pauliSite_apply_self]; decide,
        by rw [hq.2.1]; decide,
        by rw [pauliSite_apply_self, hq.2.1]; decide⟩
  rw [hset, Finset.card_singleton]
  exact odd_one

lemma omega_Z0Z1_eq_zero (h : ℝ) (ω : InfChainState) (hinv : isTauShiftInvariant h ω) :
    ω.toFun (Finsupp.single (pauliSite 0 3 + pauliSite 1 3) 1) = 0 := by
  let p := pauliSite 0 3 + pauliSite 1 3
  apply omega_zero_of_ray_clique h ω hinv p
  intro k hk
  have hspan : InPauliSpanInf (EdgeInv 1) ((rhoUhInf h)^[k] (Finsupp.single p 1)) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    induction n with
    | zero =>
      simpa using rhoUhInf_single_edge h p 1
        (fun m hm => by simp [p, Finsupp.add_apply, pauliSite_apply_ne (by omega : m ≠ 0),
          pauliSite_apply_ne (by omega : m ≠ 1)])
        (Or.inr (by simp [p, Finsupp.add_apply, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0),
          pauliSite_apply_self]))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact rhoUhInf_preserves_edgeInv h 1 _ (ih (Nat.succ_pos n))
  apply pauli_anticomm_of_span_right hspan
  intro q hq
  have hp0 : p 0 = 3 := by simp [p, Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1)]
  have hp1 : p 1 = 3 := by simp [p, Finsupp.add_apply, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0), pauliSite_apply_self]
  have hq0_ip : isInPlane (q 0) = true := hq.2.2
  have hq0_ne0 : q 0 ≠ 0 := by intro h0; simp [h0, isInPlane] at hq0_ip
  have hq0_ne3 : q 0 ≠ 3 := by intro h3; simp [h3, isInPlane] at hq0_ip
  have hset : (p.support ∪ q.support).filter
      (fun j => p j ≠ 0 ∧ q j ≠ 0 ∧ p j ≠ q j) = {0} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hjp, _, hne⟩
      by_cases hj0 : j = 0
      · exact hj0
      · by_cases hj1 : j = 1
        · subst hj1; exfalso; exact hne (hp1.trans hq.2.1.symm)
        · exfalso; apply hjp; simp [p, Finsupp.add_apply, pauliSite_apply_ne hj0, pauliSite_apply_ne hj1]
    · rintro rfl
      refine ⟨Or.inl (Finsupp.mem_support_iff.mpr (by rw [hp0]; decide)),
        by rw [hp0]; decide, hq0_ne0, by rw [hp0]; exact hq0_ne3.symm⟩
  rw [hset, Finset.card_singleton]
  exact odd_one

lemma omega_shift_pair (ω : InfChainState) (hsh : ∀ A, ω.toFun (shiftInf A) = ω.toFun A)
    (a b : Fin 4) (k : ℤ) :
    ω.toFun (Finsupp.single (pauliSite k a + pauliSite (k + 1) b) 1) =
    ω.toFun (Finsupp.single (pauliSite 0 a + pauliSite 1 b) 1) := by
  have h := shiftOpInf_inv ω hsh k (Finsupp.single (pauliSite 0 a + pauliSite 1 b) 1)
  rw [shiftOpInf_single] at h
  have hsp : shiftPauli k (pauliSite 0 a + pauliSite 1 b) = pauliSite k a + pauliSite (k + 1) b := by
    ext m; rw [shiftPauli_apply, Finsupp.add_apply, Finsupp.add_apply]
    by_cases h1 : m = k
    · subst h1; simp [pauliSite_apply_self, pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1),
        pauliSite_apply_ne (by omega : m ≠ m + 1)]
    · by_cases h2 : m = k + 1
      · subst h2; simp [pauliSite_apply_self, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0),
          pauliSite_apply_ne (by omega : k + 1 ≠ k)]
      · simp [pauliSite_apply_ne h1, pauliSite_apply_ne h2,
          pauliSite_apply_ne (by omega : m - k ≠ 0), pauliSite_apply_ne (by omega : m - k ≠ 1)]
  rwa [hsp] at h

lemma omega_shift_site (ω : InfChainState) (hsh : ∀ A, ω.toFun (shiftInf A) = ω.toFun A)
    (a : Fin 4) (k : ℤ) :
    ω.toFun (Finsupp.single (pauliSite k a) 1) =
    ω.toFun (Finsupp.single (pauliSite 0 a) 1) := by
  have h := shiftOpInf_inv ω hsh k (Finsupp.single (pauliSite 0 a) 1)
  rw [shiftOpInf_single, shiftPauli_pauliSite, zero_add] at h
  exact h

lemma omega_Y0Y1_eq_zero (h : ℝ) (ω : InfChainState) (hinv : isTauShiftInvariant h ω) :
    ω.toFun (Finsupp.single (pauliSite 0 2 + pauliSite 1 2) 1) = 0 := by
  have hmul : Finsupp.single (pauliSite 0 2 + pauliSite 1 2) (1 : ℂ) =
      localMul (Finsupp.single (pauliSite 0 2) 1) (Finsupp.single (pauliSite 1 2) 1) := by
    rw [localMul_single]
    have hd := pauliStringMul_pair_disj (by omega : (0 : ℤ) ≠ 1) (a := 2) (b := 2) (by decide) (by decide)
    rw [hd.1, hd.2]; simp
  have htau : tauUhInf h (Finsupp.single (pauliSite 0 2 + pauliSite 1 2) 1) =
      Finsupp.single (pauliSite 0 3 + pauliSite 1 3) 1 := by
    rw [hmul, tauUhInf_localMul, tauUhInf_Y, tauUhInf_Y, localMul_single]
    have hd := pauliStringMul_pair_disj (by omega : (0 : ℤ) ≠ 1) (a := 3) (b := 3) (by decide) (by decide)
    rw [hd.1, hd.2]; simp
  rw [← hinv.1, htau]
  exact omega_Z0Z1_eq_zero h ω hinv

/-! ## 2. Exact Linear Null Relations from `tauUhInf` -/

lemma omega_Y0_eq_neg_Z0 (h : ℝ) (ω : InfChainState) (hinv : isTauShiftInvariant h ω) :
    ω.toFun pauliY0 = -ω.toFun pauliZ0 := by
  have h1 := hinv.1 pauliY0
  rw [show pauliY0 = Finsupp.single (pauliSite 0 2) 1 from rfl, tauUhInf_Y] at h1
  rw [show Finsupp.single (pauliSite 0 3) (-1 : ℂ) = (-1 : ℂ) • pauliZ0 by simp [pauliZ0],
      map_smul, smul_eq_mul, neg_one_mul] at h1
  exact h1.symm

lemma pauliStringMul_Z0_Z0aZ2 (a : Fin 4) :
    pauliStringMul (pauliSite 0 3) (pauliSite 0 3 + pauliSite 1 a + pauliSite 2 3) =
      (1, pauliSite 1 a + pauliSite 2 3) := by
  apply Prod.ext
  · unfold pauliStringMul; dsimp only; apply Finset.prod_eq_one; intro m _
    by_cases h0 : m = 0
    · subst h0; simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1),
        pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 2), pauliMulPhase_self]
    · rw [pauliSite_apply_ne h0, pauliMulPhase_zero_left]
  · ext m; rw [pauliStringMul_snd_apply]
    by_cases h0 : m = 0
    · subst h0; simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 1),
        pauliSite_apply_ne (by omega : (0 : ℤ) ≠ 2), pauliMulIdx_self]
    · by_cases h1 : m = 1
      · subst h1; simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 0),
          pauliSite_apply_ne (by omega : (1 : ℤ) ≠ 2), pauliMulIdx_zero_left]
      · by_cases h2 : m = 2
        · subst h2; simp [Finsupp.add_apply, pauliSite_apply_self, pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 0),
            pauliSite_apply_ne (by omega : (2 : ℤ) ≠ 1), pauliMulIdx_zero_left]
        · simp [Finsupp.add_apply, pauliSite_apply_ne h0, pauliSite_apply_ne h1, pauliSite_apply_ne h2,
            pauliMulIdx_zero_left]


end StrongETHCircuits
