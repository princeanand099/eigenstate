import ChallengeDefs
import StrongETHCircuits.NoLocalConservation
import StrongETHCircuits.NoLocalConservationRing.Part01

open scoped BigOperators Matrix
namespace StrongETHCircuits.NoLocalCons
namespace FiniteRingEmbed
lemma conj_kickGate_embedPauliRing (L : ℕ) (hL : 0 < L) (b : ℝ) {a c : ℤ} (hlen : c - a < (L : ℤ))
    (p : PauliStringInf) (hp : SupportInInterval (Finsupp.single p 1) a c) :
    (tensorPow L (kickGate b))ᴴ * embedPauliRing L p * tensorPow L (kickGate b) =
      embedLocalRing L (applySiteChannel (conjKbSite b) p) := by
  have hp_mem : ∀ k ∈ p.support, a ≤ k ∧ k ≤ c := fun k hk => hp p (by simp) k (Finsupp.mem_support_iff.mp hk)
  have hfold : ∀ (l : List ℤ) (acc : LocalOpInf),
      l.Nodup → (∀ k ∈ l, k ∈ p.support) →
      SupportInInterval acc a c →
      (∀ k ∈ l, ∀ r ∈ acc.support, r k = 0) →
      embedLocalRing L (l.foldl (fun x j => localMul x (conjKbSite b j (p j))) acc) =
        embedLocalRing L acc *
          l.foldl (fun x j => x * embedOneSite L ((kickGate b)ᴴ * pauliMat (p j) * kickGate b) (embedSite L hL j)) 1 := by
    intro l
    induction l with
    | nil => intro acc _ _ _ _; simp
    | cons j l ih =>
      intro acc hnd hsub hacc hzero
      rw [List.nodup_cons] at hnd
      have hj_ac : a ≤ j ∧ j ≤ c := hp_mem j (hsub j (List.mem_cons_self ..))
      have hkb_supp : SupportInInterval (conjKbSite b j (p j)) a c := fun r hr k hk => by
        rw [supp_conjKbSite b j (p j) r hr k hk]; exact hj_ac
      have hmul_eq : embedLocalRing L (localMul acc (conjKbSite b j (p j))) =
          embedLocalRing L acc * embedOneSite L ((kickGate b)ᴴ * pauliMat (p j) * kickGate b) (embedSite L hL j) := by
        rw [embedLocalRing_mul_of_interval L hL hlen acc _ hacc hkb_supp, embedLocalRing_conjKbSite L hL b j (p j)]
      rw [List.foldl_cons, List.foldl_cons]
      rw [ih (localMul acc (conjKbSite b j (p j))) hnd.2 (fun k hk => hsub k (List.mem_cons_of_mem j hk))
            (localMul_supportInInterval hacc hkb_supp)]
      · rw [hmul_eq, one_mul]
        have hcomm : ∀ (l' : List ℤ) (M : QubitOp L),
            l'.foldl (fun x k => x * embedOneSite L ((kickGate b)ᴴ * pauliMat (p k) * kickGate b) (embedSite L hL k)) M =
            M * l'.foldl (fun x k => x * embedOneSite L ((kickGate b)ᴴ * pauliMat (p k) * kickGate b) (embedSite L hL k)) 1 := by
          intro l'
          induction l' with
          | nil => intro M; simp
          | cons m l' ihl =>
            intro M; simp only [List.foldl_cons, one_mul]
            rw [ihl (M * _), ihl (embedOneSite _ _ _), mul_assoc]
        rw [hcomm l (embedOneSite L ((kickGate b)ᴴ * pauliMat (p j) * kickGate b) (embedSite L hL j)), mul_assoc]
      · intro k hk r hr
        have hkj : k ≠ j := fun h => hnd.1 (h ▸ hk)
        have h1 : ∀ s ∈ acc.support, s k = 0 := fun s hs => hzero k (List.mem_cons_of_mem j hk) s hs
        have h2 : ∀ s ∈ (conjKbSite b j (p j)).support, s k = 0 := fun s hs => by
          by_contra hne; exact hkj (supp_conjKbSite b j (p j) s hs k hne)
        by_contra hne
        obtain ⟨s, hs, t, ht, hreq⟩ : ∃ s ∈ acc.support, ∃ t ∈ (conjKbSite b j (p j)).support,
            (pauliStringMul s t).2 = r := by
          have := Finsupp.mem_support_iff.mp hr
          simp only [localMul, Finsupp.sum_apply] at this
          by_contra hno; push Not at hno; apply this
          apply Finset.sum_eq_zero; intro s hs
          apply Finset.sum_eq_zero; intro t ht
          have hne' : (pauliStringMul s t).2 ≠ r := hno s hs t ht
          simp [hne']
        have := pauliStringMul_snd_apply s t k
        rw [hreq, h1 s hs, h2 t ht, pauliMulIdx_zero_left] at this
        exact hne this
  have hres := hfold (p.support.sort (· ≤ ·)) (Finsupp.single 0 1) (Finset.sort_nodup _ _)
    (fun k hk => (Finset.mem_sort _).mp hk)
    (fun r hr k hk => by simp at hr; subst hr; simp at hk)
    (fun k _ r hr => by simp at hr; subst hr; rfl)
  simp only [applySiteChannel, embedLocalRing_single, embedPauliRing_zero L hL, one_smul, one_mul] at hres ⊢
  rw [hres]
  have hpinj : ∀ j ∈ p.support, ∀ k ∈ p.support, embedSite L hL j = embedSite L hL k → j = k :=
    fun j hj k hk heq => embedSite_inj_on_interval L hL (hp_mem j hj).1 (hp_mem j hj).2 (hp_mem k hk).1 (hp_mem k hk).2 hlen heq
  rw [embedPauliRing_eq_siteLayer L hL p hpinj, tensorPow_eq_siteLayer, siteLayer_conjTranspose,
      siteLayer_mul, siteLayer_mul]
  have hprod_eq : ∀ (l : List ℤ), l.Nodup → (∀ k ∈ l, k ∈ p.support) →
      l.foldl (fun x k => x * embedOneSite L ((kickGate b)ᴴ * pauliMat (p k) * kickGate b) (embedSite L hL k)) 1 =
        siteLayer L (fun j => (kickGate b)ᴴ * pauliMat (if h : ∃ k ∈ l, embedSite L hL k = j then p (Classical.choose h) else 0) * kickGate b) := by
    have hk_unit : (kickGate b)ᴴ * kickGate b = 1 := by
      have := kickGate_conj b 0; simpa [pauliMat_zero] using this
    intro l
    induction l with
    | nil => intro _ _; simp [pauliMat_zero, hk_unit, siteLayer_one]
    | cons j l ih =>
      intro hnd hsub; rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, one_mul]
      have hcomm : ∀ (l' : List ℤ) (M : QubitOp L),
          l'.foldl (fun x k => x * embedOneSite L ((kickGate b)ᴴ * pauliMat (p k) * kickGate b) (embedSite L hL k)) M =
          M * l'.foldl (fun x k => x * embedOneSite L ((kickGate b)ᴴ * pauliMat (p k) * kickGate b) (embedSite L hL k)) 1 := by
        intro l'; induction l' with
        | nil => intro M; simp
        | cons m l' ihl => intro M; simp only [List.foldl_cons, one_mul]; rw [ihl (M * _), ihl (embedOneSite _ _ _), mul_assoc]
      rw [hcomm, ih hnd.2 (fun k hk => hsub k (List.mem_cons_of_mem j hk)), embedOneSite_eq_siteLayer, siteLayer_mul]
      congr 1; funext k
      by_cases hkj : k = embedSite L hL j
      · subst hkj
        have hnot : ¬ ∃ m ∈ l, embedSite L hL m = embedSite L hL j := by
          rintro ⟨m, hm, heq⟩
          exact hnd.1 ((hpinj m (hsub m (List.mem_cons_of_mem j hm)) j (hsub j (List.mem_cons_self ..)) heq) ▸ hm)
        have hex : ∃ m ∈ j :: l, embedSite L hL m = embedSite L hL j := ⟨j, List.mem_cons_self .., rfl⟩
        simp only [ite_true, dite_eq_right hnot, dite_eq_left hex, pauliMat_zero, mul_one, hk_unit]
        exact congrArg (fun x => (kickGate b)ᴴ * pauliMat (p x) * kickGate b)
          (hpinj j (hsub j (List.mem_cons_self ..)) _ (hsub _ (Classical.choose_spec hex).1) (Classical.choose_spec hex).2.symm)
      · simp only [ite_eq_right hkj, one_mul]
        by_cases hex : ∃ m ∈ l, embedSite L hL m = k
        · have hex' : ∃ m ∈ j :: l, embedSite L hL m = k :=
            ⟨Classical.choose hex, List.mem_cons_of_mem j (Classical.choose_spec hex).1, (Classical.choose_spec hex).2⟩
          simp only [dite_eq_left hex, dite_eq_left hex']
          exact congrArg (fun x => (kickGate b)ᴴ * pauliMat (p x) * kickGate b)
            (hpinj _ (hsub _ (List.mem_cons_of_mem j (Classical.choose_spec hex).1)) _ (hsub _ (Classical.choose_spec hex').1)
              ((Classical.choose_spec hex).2.trans (Classical.choose_spec hex').2.symm))
        · have hnot' : ¬ ∃ m ∈ j :: l, embedSite L hL m = k := by
            rintro ⟨m, hm, hmk⟩
            rcases List.mem_cons.mp hm with rfl | hml
            · exact hkj hmk.symm
            · exact hex ⟨m, hml, hmk⟩
          simp only [dite_eq_right hex, dite_eq_right hnot']
  rw [hprod_eq (p.support.sort (· ≤ ·)) (Finset.sort_nodup _ _) (fun k hk => (Finset.mem_sort _).mp hk)]
  congr 1; funext j
  simp only [ringPauli]
  by_cases hex : ∃ k ∈ p.support, embedSite L hL k = j
  · have hex' : ∃ k ∈ p.support.sort (· ≤ ·), embedSite L hL k = j :=
      ⟨Classical.choose hex, (Finset.mem_sort _).mpr (Classical.choose_spec hex).1, (Classical.choose_spec hex).2⟩
    simp only [dite_eq_left hex, dite_eq_left hex']
    exact congrArg (fun x => (kickGate b)ᴴ * pauliMat (p x) * kickGate b)
      (hpinj _ ((Finset.mem_sort _).mp (Classical.choose_spec hex').1) _ (Classical.choose_spec hex).1
        ((Classical.choose_spec hex').2.trans (Classical.choose_spec hex).2.symm)).symm
  · have hnot' : ¬ ∃ k ∈ p.support.sort (· ≤ ·), embedSite L hL k = j :=
      fun ⟨k, hk, hkj⟩ => hex ⟨k, (Finset.mem_sort _).mp hk, hkj⟩
    simp only [dite_eq_right hex, dite_eq_right hnot']

lemma conj_fieldGate_embedPauliRing (L : ℕ) (hL : 0 < L) (h : ℝ) {a c : ℤ} (hlen : c - a < (L : ℤ))
    (p : PauliStringInf) (hp : SupportInInterval (Finsupp.single p 1) a c) :
    (tensorPow L (fieldGate h))ᴴ * embedPauliRing L p * tensorPow L (fieldGate h) =
      embedLocalRing L (applySiteChannel (conjFhSite h) p) := by
  have hp_mem : ∀ k ∈ p.support, a ≤ k ∧ k ≤ c := fun k hk => hp p (by simp) k (Finsupp.mem_support_iff.mp hk)
  have hfold : ∀ (l : List ℤ) (acc : LocalOpInf),
      l.Nodup → (∀ k ∈ l, k ∈ p.support) →
      SupportInInterval acc a c →
      (∀ k ∈ l, ∀ r ∈ acc.support, r k = 0) →
      embedLocalRing L (l.foldl (fun x j => localMul x (conjFhSite h j (p j))) acc) =
        embedLocalRing L acc *
          l.foldl (fun x j => x * embedOneSite L ((fieldGate h)ᴴ * pauliMat (p j) * fieldGate h) (embedSite L hL j)) 1 := by
    intro l
    induction l with
    | nil => intro acc _ _ _ _; simp
    | cons j l ih =>
      intro acc hnd hsub hacc hzero
      rw [List.nodup_cons] at hnd
      have hj_ac : a ≤ j ∧ j ≤ c := hp_mem j (hsub j (List.mem_cons_self ..))
      have hfh_supp : SupportInInterval (conjFhSite h j (p j)) a c := fun r hr k hk => by
        rw [supp_conjFhSite h j (p j) r hr k hk]; exact hj_ac
      have hmul_eq : embedLocalRing L (localMul acc (conjFhSite h j (p j))) =
          embedLocalRing L acc * embedOneSite L ((fieldGate h)ᴴ * pauliMat (p j) * fieldGate h) (embedSite L hL j) := by
        rw [embedLocalRing_mul_of_interval L hL hlen acc _ hacc hfh_supp, embedLocalRing_conjFhSite L hL h j (p j)]
      rw [List.foldl_cons, List.foldl_cons]
      rw [ih (localMul acc (conjFhSite h j (p j))) hnd.2 (fun k hk => hsub k (List.mem_cons_of_mem j hk))
            (localMul_supportInInterval hacc hfh_supp)]
      · rw [hmul_eq, one_mul]
        have hcomm : ∀ (l' : List ℤ) (M : QubitOp L),
            l'.foldl (fun x k => x * embedOneSite L ((fieldGate h)ᴴ * pauliMat (p k) * fieldGate h) (embedSite L hL k)) M =
            M * l'.foldl (fun x k => x * embedOneSite L ((fieldGate h)ᴴ * pauliMat (p k) * fieldGate h) (embedSite L hL k)) 1 := by
          intro l'; induction l' with
          | nil => intro M; simp
          | cons m l' ihl => intro M; simp only [List.foldl_cons, one_mul]; rw [ihl (M * _), ihl (embedOneSite _ _ _), mul_assoc]
        rw [hcomm l (embedOneSite L ((fieldGate h)ᴴ * pauliMat (p j) * fieldGate h) (embedSite L hL j)), mul_assoc]
      · intro k hk r hr
        have hkj : k ≠ j := fun h => hnd.1 (h ▸ hk)
        have h1 : ∀ s ∈ acc.support, s k = 0 := fun s hs => hzero k (List.mem_cons_of_mem j hk) s hs
        have h2 : ∀ s ∈ (conjFhSite h j (p j)).support, s k = 0 := fun s hs => by
          by_contra hne; exact hkj (supp_conjFhSite h j (p j) s hs k hne)
        by_contra hne
        obtain ⟨s, hs, t, ht, hreq⟩ : ∃ s ∈ acc.support, ∃ t ∈ (conjFhSite h j (p j)).support,
            (pauliStringMul s t).2 = r := by
          have := Finsupp.mem_support_iff.mp hr
          simp only [localMul, Finsupp.sum_apply] at this
          by_contra hno; push Not at hno; apply this
          apply Finset.sum_eq_zero; intro s hs
          apply Finset.sum_eq_zero; intro t ht
          simp [hno s hs t ht]
        have := pauliStringMul_snd_apply s t k
        rw [hreq, h1 s hs, h2 t ht, pauliMulIdx_zero_left] at this
        exact hne this
  have hres := hfold (p.support.sort (· ≤ ·)) (Finsupp.single 0 1) (Finset.sort_nodup _ _)
    (fun k hk => (Finset.mem_sort _).mp hk)
    (fun r hr k hk => by simp at hr; subst hr; simp at hk)
    (fun k _ r hr => by simp at hr; subst hr; rfl)
  simp only [applySiteChannel, embedLocalRing_single, embedPauliRing_zero L hL, one_smul, one_mul] at hres ⊢
  rw [hres]
  have hpinj : ∀ j ∈ p.support, ∀ k ∈ p.support, embedSite L hL j = embedSite L hL k → j = k :=
    fun j hj k hk heq => embedSite_inj_on_interval L hL (hp_mem j hj).1 (hp_mem j hj).2 (hp_mem k hk).1 (hp_mem k hk).2 hlen heq
  rw [embedPauliRing_eq_siteLayer L hL p hpinj, tensorPow_eq_siteLayer, siteLayer_conjTranspose,
      siteLayer_mul, siteLayer_mul]
  have hprod_eq : ∀ (l : List ℤ), l.Nodup → (∀ k ∈ l, k ∈ p.support) →
      l.foldl (fun x k => x * embedOneSite L ((fieldGate h)ᴴ * pauliMat (p k) * fieldGate h) (embedSite L hL k)) 1 =
        siteLayer L (fun j => (fieldGate h)ᴴ * pauliMat (if h' : ∃ k ∈ l, embedSite L hL k = j then p (Classical.choose h') else 0) * fieldGate h) := by
    have hf_unit : (fieldGate h)ᴴ * fieldGate h = 1 := by
      have := fieldGate_conj h 0; simpa [pauliMat_zero] using this
    intro l
    induction l with
    | nil => intro _ _; simp [pauliMat_zero, hf_unit, siteLayer_one]
    | cons j l ih =>
      intro hnd hsub; rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, one_mul]
      have hcomm : ∀ (l' : List ℤ) (M : QubitOp L),
          l'.foldl (fun x k => x * embedOneSite L ((fieldGate h)ᴴ * pauliMat (p k) * fieldGate h) (embedSite L hL k)) M =
          M * l'.foldl (fun x k => x * embedOneSite L ((fieldGate h)ᴴ * pauliMat (p k) * fieldGate h) (embedSite L hL k)) 1 := by
        intro l'; induction l' with
        | nil => intro M; simp
        | cons m l' ihl => intro M; simp only [List.foldl_cons, one_mul]; rw [ihl (M * _), ihl (embedOneSite _ _ _), mul_assoc]
      rw [hcomm, ih hnd.2 (fun k hk => hsub k (List.mem_cons_of_mem j hk)), embedOneSite_eq_siteLayer, siteLayer_mul]
      congr 1; funext k
      by_cases hkj : k = embedSite L hL j
      · subst hkj
        have hnot : ¬ ∃ m ∈ l, embedSite L hL m = embedSite L hL j := by
          rintro ⟨m, hm, heq⟩
          exact hnd.1 ((hpinj m (hsub m (List.mem_cons_of_mem j hm)) j (hsub j (List.mem_cons_self ..)) heq) ▸ hm)
        have hex : ∃ m ∈ j :: l, embedSite L hL m = embedSite L hL j := ⟨j, List.mem_cons_self .., rfl⟩
        simp only [ite_true, dite_eq_right hnot, dite_eq_left hex, pauliMat_zero, mul_one, hf_unit]
        exact congrArg (fun x => (fieldGate h)ᴴ * pauliMat (p x) * fieldGate h)
          (hpinj j (hsub j (List.mem_cons_self ..)) _ (hsub _ (Classical.choose_spec hex).1) (Classical.choose_spec hex).2.symm)
      · simp only [ite_eq_right hkj, one_mul]
        by_cases hex : ∃ m ∈ l, embedSite L hL m = k
        · have hex' : ∃ m ∈ j :: l, embedSite L hL m = k :=
            ⟨Classical.choose hex, List.mem_cons_of_mem j (Classical.choose_spec hex).1, (Classical.choose_spec hex).2⟩
          simp only [dite_eq_left hex, dite_eq_left hex']
          exact congrArg (fun x => (fieldGate h)ᴴ * pauliMat (p x) * fieldGate h)
            (hpinj _ (hsub _ (List.mem_cons_of_mem j (Classical.choose_spec hex).1)) _ (hsub _ (Classical.choose_spec hex').1)
              ((Classical.choose_spec hex).2.trans (Classical.choose_spec hex').2.symm))
        · have hnot' : ¬ ∃ m ∈ j :: l, embedSite L hL m = k := by
            rintro ⟨m, hm, hmk⟩
            rcases List.mem_cons.mp hm with rfl | hml
            · exact hkj hmk.symm
            · exact hex ⟨m, hml, hmk⟩
          simp only [dite_eq_right hex, dite_eq_right hnot']
  rw [hprod_eq (p.support.sort (· ≤ ·)) (Finset.sort_nodup _ _) (fun k hk => (Finset.mem_sort _).mp hk)]
  congr 1; funext j
  simp only [ringPauli]
  by_cases hex : ∃ k ∈ p.support, embedSite L hL k = j
  · have hex' : ∃ k ∈ p.support.sort (· ≤ ·), embedSite L hL k = j :=
      ⟨Classical.choose hex, (Finset.mem_sort _).mpr (Classical.choose_spec hex).1, (Classical.choose_spec hex).2⟩
    simp only [dite_eq_left hex, dite_eq_left hex']
    exact congrArg (fun x => (fieldGate h)ᴴ * pauliMat (p x) * fieldGate h)
      (hpinj _ ((Finset.mem_sort _).mp (Classical.choose_spec hex').1) _ (Classical.choose_spec hex).1
        ((Classical.choose_spec hex').2.trans (Classical.choose_spec hex).2.symm)).symm
  · have hnot' : ¬ ∃ k ∈ p.support.sort (· ≤ ·), embedSite L hL k = j :=
      fun ⟨k, hk, hkj⟩ => hex ⟨k, (Finset.mem_sort _).mp hk, hkj⟩
    simp only [dite_eq_right hex, dite_eq_right hnot']

lemma conj_isingDLayer_embedPauliRing (L : ℕ) (hL : 0 < L) {a c : ℤ} (hlen : c + 1 - (a - 1) < (L : ℤ))
    (p : PauliStringInf) (hp : SupportInInterval (Finsupp.single p 1) a c) :
    (isingDLayer L)ᴴ * embedPauliRing L p * isingDLayer L =
      embedLocalRing L (conjDPauli p) := by
  have hp_mem : ∀ k ∈ p.support, a ≤ k ∧ k ≤ c := fun k hk => hp p (by simp) k (Finsupp.mem_support_iff.mp hk)
  have hlen_ac : c - a < (L : ℤ) := by omega
  have hpinj : ∀ j ∈ p.support, ∀ k ∈ p.support, embedSite L hL j = embedSite L hL k → j = k :=
    fun j hj k hk heq => embedSite_inj_on_interval L hL (hp_mem j hj).1 (hp_mem j hj).2 (hp_mem k hk).1 (hp_mem k hk).2 hlen_ac heq
  let bonds := p.support ∪ p.support.image (· - 1)
  have hbond_mem : ∀ j ∈ bonds, a - 1 ≤ j ∧ j ≤ c := by
    intro j hj; rcases Finset.mem_union.mp hj with h1 | h2
    · have := hp_mem j h1; omega
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h2; have := hp_mem k hk; omega
  have hbond_inj : ∀ j ∈ bonds, ∀ k ∈ bonds, embedSite L hL j = embedSite L hL k → j = k :=
    fun j hj k hk heq => embedSite_inj_on_interval L hL (hbond_mem j hj).1 (hbond_mem j hj).2 (hbond_mem k hk).1 (hbond_mem k hk).2 (by omega) heq
  have hstep : ∀ (l : List ℤ) (acc : ℂ × PauliStringInf),
      l.Nodup →
      SupportInInterval (Finsupp.single acc.2 1) (a - 1) (c + 1) →
      (∀ j ∈ l, a - 1 ≤ j ∧ j ≤ c) →
      embedLocalRing L (Finsupp.single (l.foldl (fun (x : ℂ × PauliStringInf) j =>
        if isInPlane (p j) != isInPlane (p (j + 1)) then
          let (p1, q1) := pauliStringMul x.2 (pauliSite j 3)
          let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
          (x.1 * Complex.I * p1 * p2, q2)
        else x) acc).2 (l.foldl (fun (x : ℂ × PauliStringInf) j =>
        if isInPlane (p j) != isInPlane (p (j + 1)) then
          let (p1, q1) := pauliStringMul x.2 (pauliSite j 3)
          let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
          (x.1 * Complex.I * p1 * p2, q2)
        else x) acc).1) =
        embedLocalRing L (Finsupp.single acc.2 acc.1) *
          (l.foldl (fun M j =>
            if isInPlane (p j) != isInPlane (p (j + 1)) then
              M * (Complex.I • (embedOneSite L pauliZ (embedSite L hL j) * embedOneSite L pauliZ (embedSite L hL (j + 1))))
            else M) 1) := by
    intro l
    induction l with
    | nil => intro acc _ _ _; simp
    | cons j l ih =>
      intro acc hnd hacc hlb
      rw [List.nodup_cons] at hnd
      have hj_b := hlb j (List.mem_cons_self ..)
      have hcomm : ∀ (l' : List ℤ) (M : QubitOp L),
          l'.foldl (fun N k =>
            if isInPlane (p k) != isInPlane (p (k + 1)) then
              N * (Complex.I • (embedOneSite L pauliZ (embedSite L hL k) * embedOneSite L pauliZ (embedSite L hL (k + 1))))
            else N) M =
          M * l'.foldl (fun N k =>
            if isInPlane (p k) != isInPlane (p (k + 1)) then
              N * (Complex.I • (embedOneSite L pauliZ (embedSite L hL k) * embedOneSite L pauliZ (embedSite L hL (k + 1))))
            else N) 1 := by
        intro l'; induction l' with
        | nil => intro M; simp
        | cons m l' ihl =>
          intro M; simp only [List.foldl_cons]
          by_cases hm : (isInPlane (p m) != isInPlane (p (m + 1))) = true
          · simp only [hm, ite_true, one_mul]; rw [ihl (M * _), ihl (Complex.I • _), mul_assoc]
          · simp only [hm] ; exact ihl M
      simp only [List.foldl_cons]
      by_cases hcond : (isInPlane (p j) != isInPlane (p (j + 1))) = true
      · simp only [hcond, ite_true, one_mul]
        have hz1 : embedPauliRing L (pauliSite j 3) = embedOneSite L pauliZ (embedSite L hL j) := by
          rw [embedPauliRing_eq_siteLayer L hL (pauliSite j 3) (fun x hx y hy _ => by simp [pauliSite] at hx hy; omega),
              embedOneSite_eq_siteLayer]
          congr 1; funext k; by_cases hk : k = embedSite L hL j
          · subst hk; rw [ringPauli_embedSite L hL _ (fun x hx y hy _ => by simp [pauliSite] at hx hy; omega) j (by simp [pauliSite])]
            simp [pauliSite, pauliMat]
          · rw [ringPauli_eq_zero_of_not_mem L hL _ k (fun x hx => by simp [pauliSite] at hx; subst hx; exact Ne.symm hk)]
            simp [hk, pauliMat_zero]
        have hz2 : embedPauliRing L (pauliSite (j + 1) 3) = embedOneSite L pauliZ (embedSite L hL (j + 1)) := by
          rw [embedPauliRing_eq_siteLayer L hL (pauliSite (j + 1) 3) (fun x hx y hy _ => by simp [pauliSite] at hx hy; omega),
              embedOneSite_eq_siteLayer]
          congr 1; funext k; by_cases hk : k = embedSite L hL (j + 1)
          · subst hk; rw [ringPauli_embedSite L hL _ (fun x hx y hy _ => by simp [pauliSite] at hx hy; omega) (j + 1) (by simp [pauliSite])]
            simp [pauliSite, pauliMat]
          · rw [ringPauli_eq_zero_of_not_mem L hL _ k (fun x hx => by simp [pauliSite] at hx; subst hx; exact Ne.symm hk)]
            simp [hk, pauliMat_zero]
        have hq1_supp : SupportInInterval (Finsupp.single (pauliStringMul acc.2 (pauliSite j 3)).2 1) (a - 1) (c + 1) := by
          intro r hr k hk; simp at hr; subst hr
          have := pauliStringMul_snd_apply acc.2 (pauliSite j 3) k
          by_cases hkz : k = j
          · subst hkz; omega
          · rw [pauliSite_apply_ne hkz, pauliMulIdx_zero_right] at this
            exact hacc acc.2 (by simp) k (this ▸ hk)
        have hq2_supp : SupportInInterval (Finsupp.single (pauliStringMul (pauliStringMul acc.2 (pauliSite j 3)).2 (pauliSite (j + 1) 3)).2 1) (a - 1) (c + 1) := by
          intro r hr k hk; simp at hr; subst hr
          have := pauliStringMul_snd_apply (pauliStringMul acc.2 (pauliSite j 3)).2 (pauliSite (j + 1) 3) k
          by_cases hkz : k = j + 1
          · subst hkz; omega
          · rw [pauliSite_apply_ne hkz, pauliMulIdx_zero_right] at this
            exact hq1_supp _ (by simp) k (this ▸ hk)
        have hih := ih
          (acc.1 * Complex.I * (pauliStringMul acc.2 (pauliSite j 3)).1 *
              (pauliStringMul (pauliStringMul acc.2 (pauliSite j 3)).2 (pauliSite (j + 1) 3)).1,
            (pauliStringMul (pauliStringMul acc.2 (pauliSite j 3)).2 (pauliSite (j + 1) 3)).2)
          hnd.2 hq2_supp (fun k hk => hlb k (List.mem_cons_of_mem j hk))
        dsimp only at hih
        rw [hih, hcomm l (Complex.I • (embedOneSite L pauliZ (embedSite L hL j) * embedOneSite L pauliZ (embedSite L hL (j + 1))))]
        rw [← mul_assoc]
        congr 1
        simp only [embedLocalRing_single]
        rw [← hz1, ← hz2]
        have hinj1 : ∀ x ∈ acc.2.support ∪ (pauliSite j 3).support, ∀ y ∈ acc.2.support ∪ (pauliSite j 3).support,
            embedSite L hL x = embedSite L hL y → x = y := fun x hx y hy heq => by
          have hxb : a - 1 ≤ x ∧ x ≤ c + 1 := by
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact hacc acc.2 (by simp) x (Finsupp.mem_support_iff.mp h1)
            · simp [pauliSite] at h2; subst h2; omega
          have hyb : a - 1 ≤ y ∧ y ≤ c + 1 := by
            rcases Finset.mem_union.mp hy with h1 | h2
            · exact hacc acc.2 (by simp) y (Finsupp.mem_support_iff.mp h1)
            · simp [pauliSite] at h2; subst h2; omega
          exact embedSite_inj_on_interval L hL hxb.1 hxb.2 hyb.1 hyb.2 hlen heq
        have hinj2 : ∀ x ∈ (pauliStringMul acc.2 (pauliSite j 3)).2.support ∪ (pauliSite (j + 1) 3).support,
            ∀ y ∈ (pauliStringMul acc.2 (pauliSite j 3)).2.support ∪ (pauliSite (j + 1) 3).support,
            embedSite L hL x = embedSite L hL y → x = y := fun x hx y hy heq => by
          have hxb : a - 1 ≤ x ∧ x ≤ c + 1 := by
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact hq1_supp _ (by simp) x (Finsupp.mem_support_iff.mp h1)
            · simp [pauliSite] at h2; subst h2; omega
          have hyb : a - 1 ≤ y ∧ y ≤ c + 1 := by
            rcases Finset.mem_union.mp hy with h1 | h2
            · exact hq1_supp _ (by simp) y (Finsupp.mem_support_iff.mp h1)
            · simp [pauliSite] at h2; subst h2; omega
          exact embedSite_inj_on_interval L hL hxb.1 hxb.2 hyb.1 hyb.2 hlen heq
        rw [show acc.1 • embedPauliRing L acc.2 * (Complex.I • (embedPauliRing L (pauliSite j 3) * embedPauliRing L (pauliSite (j + 1) 3))) =
            (acc.1 * Complex.I) • ((embedPauliRing L acc.2 * embedPauliRing L (pauliSite j 3)) * embedPauliRing L (pauliSite (j + 1) 3)) by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, mul_comm Complex.I acc.1]]
        rw [embedPauliRing_mul L hL _ _ hinj1, smul_mul_assoc, embedPauliRing_mul L hL _ _ hinj2, smul_smul, smul_smul]
      · simp only [hcond]
        exact ih acc hnd.2 hacc (fun k hk => hlb k (List.mem_cons_of_mem j hk))
  have h1 := hstep (bonds.sort (· ≤ ·)) (1, p) (Finset.sort_nodup _ _)
    (fun r hr k hk => by simp at hr; subst hr; have := hp_mem k (Finsupp.mem_support_iff.mpr hk); omega)
    (fun j hj => hbond_mem j ((Finset.mem_sort _).mp hj))
  have hcd_eq : embedLocalRing L (conjDPauli p) =
      embedPauliRing L p * (bonds.sort (· ≤ ·)).foldl (fun M j =>
        if isInPlane (p j) != isInPlane (p (j + 1)) then
          M * (Complex.I • (embedOneSite L pauliZ (embedSite L hL j) * embedOneSite L pauliZ (embedSite L hL (j + 1))))
        else M) 1 := by
    rw [show embedLocalRing L (Finsupp.single p (1 : ℂ)) = embedPauliRing L p by
      simp only [embedLocalRing_single, one_smul]] at h1
    exact h1
  rw [hcd_eq]
  -- Now compare matrix entries (s, t) directly!
  have hdiag_z : ∀ (j : ℤ) (s t : Config L),
      (embedOneSite L pauliZ (embedSite L hL j)) s t =
        if s = t then (zSign (s (embedSite L hL j)) : ℂ) else 0 := by
    intro j s t
    simp only [embedOneSite]
    by_cases hst : s = t
    · subst hst; simp only [ite_true, pauliZ, zSign]
      generalize hsj : s (embedSite L hL j) = x
      fin_cases x <;> simp
    · rw [ite_eq_right hst]
      by_cases h : ∀ k : Fin L, k ≠ embedSite L hL j → s k = t k
      · rw [ite_eq_left h]
        have hne : s (embedSite L hL j) ≠ t (embedSite L hL j) := fun he =>
          hst (funext fun k => by by_cases hk : k = embedSite L hL j <;> [exact hk ▸ he; exact h k hk])
        generalize hsj : s (embedSite L hL j) = x at hne ⊢
        generalize htj : t (embedSite L hL j) = y at hne ⊢
        fin_cases x <;> fin_cases y <;> first | contradiction | simp [pauliZ]
      · rw [ite_eq_right h]
  have hdiag_zz : ∀ (l : List ℤ) (s t : Config L),
      (l.foldl (fun M j =>
        if isInPlane (p j) != isInPlane (p (j + 1)) then
          M * (Complex.I • (embedOneSite L pauliZ (embedSite L hL j) * embedOneSite L pauliZ (embedSite L hL (j + 1))))
        else M) 1) s t =
      if s = t then
        (l.map fun j =>
          if isInPlane (p j) != isInPlane (p (j + 1)) then
            Complex.I * (zSign (s (embedSite L hL j)) : ℂ) * (zSign (s (embedSite L hL (j + 1))) : ℂ)
          else 1).prod
      else 0 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro s t; simp [Matrix.one_apply]
    | append_singleton l j ih =>
      intro s t
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
      by_cases hcond : (isInPlane (p j) != isInPlane (p (j + 1))) = true
      · simp only [hcond, ite_true, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, ih, hdiag_z]
        rw [Finset.sum_eq_single t]
        · by_cases hst : s = t
          · subst hst; simp [mul_assoc]
          · simp [hst]
        · intro u _ hut; simp [hut]
        · intro habs; exact absurd (Finset.mem_univ t) habs
      · simp only [hcond, Bool.false_eq_true, ite_false, mul_one]
        exact ih s t
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isingDLayer, hdiag_zz,
             apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
             Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_right_comm, mul_comm _ (embedPauliRing L p s t)]
  by_cases hnz : embedPauliRing L p s t = 0
  · simp [hnz]
  · congr 1
    have hfactor : star (∏ j : Fin L, Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (s j) * zSign (s (nextSite L j))))) *
        (∏ j : Fin L, Complex.exp (-Complex.I * (Real.pi / 4) * (zSign (t j) * zSign (t (nextSite L j))))) =
        ∏ j : Fin L, Complex.exp (Complex.I * (Real.pi / 4) *
          ((zSign (s j) * zSign (s (nextSite L j)) : ℝ) - (zSign (t j) * zSign (t (nextSite L j)) : ℝ))) := by
      rw [Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat]
      push_cast; ring
    rw [hfactor]
    -- When embedPauliRing L p s t ≠ 0, each bond factor equals the Z_j Z_{j+1} factor
    rw [embedPauliRing_eq_siteLayer L hL p hpinj] at hnz
    have hsite_nz : ∀ j : Fin L, pauliMat (ringPauli L hL p j) (s j) (t j) ≠ 0 := by
      intro j hj; apply hnz; exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    have hz_sign_t : ∀ j : Fin L, zSign (t j) = if isInPlane (ringPauli L hL p j) then -zSign (s j) else zSign (s j) := by
      intro j
      have hnzj := pauliMat_ne_zero_iff (ringPauli L hL p j) (s j) (t j) (hsite_nz j)
      by_cases hip : isInPlane (ringPauli L hL p j) = true
      · simp only [hip, ite_true] at hnzj ⊢
        generalize s j = x at hnzj ⊢
        generalize t j = y at hnzj ⊢
        fin_cases x <;> fin_cases y <;> first | contradiction | simp [zSign]
      · simp only [hip] at hnzj ⊢
        simp only [Bool.false_eq_true, ite_false]
        rw [hnzj]
    have hexp_pm : ∀ (a b : ℝ), (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
        Complex.exp (Complex.I * (Real.pi / 4) * ((a * b : ℝ) - (a * (-b) : ℝ))) =
          Complex.I * (a : ℂ) * (b : ℂ) := by
      have hexp_pos : Complex.exp (Complex.I * (Real.pi / 4) * 2) = Complex.I := by
        rw [show Complex.I * (↑Real.pi / 4) * 2 = (↑Real.pi / 2) * Complex.I by ring,
            Complex.exp_pi_div_two_mul_I]
      have hexp_neg : Complex.exp (Complex.I * (Real.pi / 4) * (-2)) = -Complex.I := by
        rw [show Complex.I * (↑Real.pi / 4) * (-2) = -((↑Real.pi / 2) * Complex.I) by ring,
            Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
        simp
      intro a b ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · convert hexp_pos using 1 <;> norm_num
      · convert hexp_neg using 1 <;> norm_num
      · convert hexp_neg using 1 <;> norm_num
      · convert hexp_pos using 1 <;> norm_num
    have hbond_val : ∀ j : Fin L,
        Complex.exp (Complex.I * (Real.pi / 4) *
          ((zSign (s j) * zSign (s (nextSite L j)) : ℝ) - (zSign (t j) * zSign (t (nextSite L j)) : ℝ))) =
        if isInPlane (ringPauli L hL p j) != isInPlane (ringPauli L hL p (nextSite L j)) then
          Complex.I * (zSign (s j) : ℂ) * (zSign (s (nextSite L j)) : ℂ)
        else 1 := by
      intro j
      rw [hz_sign_t j, hz_sign_t (nextSite L j)]
      have hzs : zSign (s j) = 1 ∨ zSign (s j) = -1 := by
        generalize s j = x; fin_cases x <;> simp [zSign]
      have hzt : zSign (s (nextSite L j)) = 1 ∨ zSign (s (nextSite L j)) = -1 := by
        generalize s (nextSite L j) = y; fin_cases y <;> simp [zSign]
      cases h1 : isInPlane (ringPauli L hL p j) <;> cases h2 : isInPlane (ringPauli L hL p (nextSite L j)) <;>
        simp only [bne_self_eq_false, bne_iff_ne, ne_eq, Bool.false_eq_true, Bool.true_eq_false,
                   not_false_eq_true, ite_false, ite_true, neg_mul_neg, sub_self, mul_zero,
                   Complex.exp_zero]
      · simpa using hexp_pm (zSign (s j)) (zSign (s (nextSite L j))) hzs hzt
      · simpa [neg_mul, mul_neg] using hexp_pm (zSign (s j)) (zSign (s (nextSite L j))) hzs hzt
    simp_rw [hbond_val]
    rw [← Finset.prod_subset (Finset.subset_univ (bonds.image (embedSite L hL)))]
    · rw [Finset.prod_image (fun j hj k hk heq => hbond_inj j hj k hk heq)]
      have hsign_even : ∏ j ∈ bonds, (if (isInPlane (p j) != isInPlane (p (j + 1))) = true then (-1 : ℂ) else 1) = 1 := by
        by_cases hne : p.support.Nonempty
        · have hsub : bonds ⊆ Finset.Icc (a - 1) c := fun j hj => Finset.mem_Icc.mpr (hbond_mem j hj)
          rw [Finset.prod_subset hsub]
          · have htel : ∀ (n : ℕ), ∏ j ∈ Finset.Icc (a - 1) (a - 1 + n),
                (if (isInPlane (p j) != isInPlane (p (j + 1))) = true then (-1 : ℂ) else 1) =
                (if isInPlane (p (a - 1)) = true then (-1 : ℂ) else 1) *
                (if isInPlane (p (a - 1 + n + 1)) = true then (-1 : ℂ) else 1) := by
              intro n; induction n with
              | zero =>
                simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.prod_singleton]
                cases isInPlane (p (a - 1)) <;> cases isInPlane (p (a - 1 + 1)) <;> norm_num
              | succ n ih =>
                rw [show a - 1 + (n + 1 : ℕ) = (a - 1 + n) + 1 by push_cast; ring]
                rw [show Finset.Icc (a - 1) (a - 1 + n + 1) = insert (a - 1 + n + 1) (Finset.Icc (a - 1) (a - 1 + n)) by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
                rw [Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), ih, mul_comm, mul_assoc]
                congr 1
                cases isInPlane (p (a - 1 + n + 1)) <;> cases isInPlane (p (a - 1 + n + 1 + 1)) <;> norm_num
            have hle_ac : a - 1 ≤ c := by obtain ⟨k, hk⟩ := hne; have := hp_mem k hk; omega
            have hcn : c = a - 1 + (c - (a - 1)).toNat := by omega
            rw [hcn, htel (c - (a - 1)).toNat]
            have hL0 : p (a - 1) = 0 := Finsupp.notMem_support_iff.mp (fun hm => by have := hp_mem _ hm; omega)
            have hR0 : p (a - 1 + (c - (a - 1)).toNat + 1) = 0 :=
              Finsupp.notMem_support_iff.mp (fun hm => by have := hp_mem _ hm; omega)
            rw [hL0, hR0]
            simp [isInPlane]
          · intro j _ hnot
            have hj0 : p j = 0 := Finsupp.notMem_support_iff.mp (fun hm => hnot (Finset.mem_union_left _ hm))
            have hj1 : p (j + 1) = 0 := Finsupp.notMem_support_iff.mp (fun hm =>
              hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + 1, hm, by ring⟩)))
            simp [hj0, hj1, isInPlane]
        · have hemp : p.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          simp [bonds, hemp]
      have hlist_prod : (List.map (fun j =>
          if (isInPlane (p j) != isInPlane (p (j + 1))) = true then
            Complex.I * ↑(zSign (t (embedSite L hL j))) * ↑(zSign (t (embedSite L hL (j + 1))))
          else 1) (bonds.sort fun x1 x2 => x1 ≤ x2)).prod =
          ∏ j ∈ bonds, if (isInPlane (p j) != isInPlane (p (j + 1))) = true then
            Complex.I * ↑(zSign (s (embedSite L hL j))) * ↑(zSign (s (embedSite L hL (j + 1))))
          else 1 := by
        have hfin : (List.map (fun j =>
            if (isInPlane (p j) != isInPlane (p (j + 1))) = true then
              Complex.I * ↑(zSign (t (embedSite L hL j))) * ↑(zSign (t (embedSite L hL (j + 1))))
            else 1) (bonds.sort fun x1 x2 => x1 ≤ x2)).prod =
            ∏ j ∈ bonds, if (isInPlane (p j) != isInPlane (p (j + 1))) = true then
              Complex.I * ↑(zSign (t (embedSite L hL j))) * ↑(zSign (t (embedSite L hL (j + 1))))
            else 1 := by
          simp only [Finset.prod_eq_multiset_prod, ← Multiset.map_coe, ← Multiset.prod_coe, Finset.sort_eq]
        rw [hfin]
        have hneg_each : ∀ j ∈ bonds,
            (if (isInPlane (p j) != isInPlane (p (j + 1))) = true then
              Complex.I * ↑(zSign (t (embedSite L hL j))) * ↑(zSign (t (embedSite L hL (j + 1))))
            else 1) =
            (if (isInPlane (p j) != isInPlane (p (j + 1))) = true then (-1 : ℂ) else 1) *
            (if (isInPlane (p j) != isInPlane (p (j + 1))) = true then
              Complex.I * ↑(zSign (s (embedSite L hL j))) * ↑(zSign (s (embedSite L hL (j + 1))))
            else 1) := by
          intro j hj
          by_cases hc : (isInPlane (p j) != isInPlane (p (j + 1))) = true
          · simp only [hc, ite_true]
            have hzt1 := hz_sign_t (embedSite L hL j)
            have hzt2 := hz_sign_t (nextSite L (embedSite L hL j))
            rw [nextSite_embedSite L hL j] at hzt2
            have hjp : ringPauli L hL p (embedSite L hL j) = p j := by
              by_cases hjm : j ∈ p.support
              · exact ringPauli_embedSite L hL p hpinj j hjm
              · rw [Finsupp.notMem_support_iff.mp hjm]
                exact ringPauli_eq_zero_of_not_mem L hL p _ (fun m hm heq =>
                  hjm ((hbond_inj m (Finset.mem_union_left _ hm) j hj heq) ▸ hm))
            have hjp1 : ringPauli L hL p (embedSite L hL (j + 1)) = p (j + 1) := by
              by_cases hjm : j + 1 ∈ p.support
              · exact ringPauli_embedSite L hL p hpinj (j + 1) hjm
              · rw [Finsupp.notMem_support_iff.mp hjm]
                exact ringPauli_eq_zero_of_not_mem L hL p _ (fun m hm heq => by
                  have hmb := hp_mem m hm
                  have hjb := hbond_mem j hj
                  have := embedSite_inj_on_interval L hL (a := a) (b := c + 1) (by omega) (by omega) (by omega) (by omega) (by omega) heq
                  exact hjm (this ▸ hm))
            rw [hzt1, hzt2, hjp, hjp1]
            cases h1 : isInPlane (p j) <;> cases h2 : isInPlane (p (j + 1))
            · simp [h1, h2] at hc
            · simp only [Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_neg]; ring
            · simp only [Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_neg]; ring
            · simp [h1, h2] at hc
          · simp only [hc, Bool.false_eq_true, ite_false, one_mul]
        rw [Finset.prod_congr rfl hneg_each, Finset.prod_mul_distrib, hsign_even, one_mul]
      rw [hlist_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjp : ringPauli L hL p (embedSite L hL j) = p j := by
        by_cases hjm : j ∈ p.support
        · exact ringPauli_embedSite L hL p hpinj j hjm
        · rw [Finsupp.notMem_support_iff.mp hjm]
          exact ringPauli_eq_zero_of_not_mem L hL p _ (fun m hm heq =>
            hjm ((hbond_inj m (Finset.mem_union_left _ hm) j hj heq) ▸ hm))
      have hjp1 : ringPauli L hL p (nextSite L (embedSite L hL j)) = p (j + 1) := by
        rw [nextSite_embedSite L hL j]
        by_cases hjm : j + 1 ∈ p.support
        · exact ringPauli_embedSite L hL p hpinj (j + 1) hjm
        · rw [Finsupp.notMem_support_iff.mp hjm]
          exact ringPauli_eq_zero_of_not_mem L hL p _ (fun m hm heq => by
            have hmb := hp_mem m hm
            have hjb := hbond_mem j hj
            have := embedSite_inj_on_interval L hL (a := a) (b := c + 1) (by omega) (by omega) (by omega) (by omega) (by omega) heq
            exact hjm (this ▸ hm))
      rw [hjp, hjp1, nextSite_embedSite L hL j]
    · intro k _ hnot
      have hk0 : ringPauli L hL p k = 0 :=
        ringPauli_eq_zero_of_not_mem L hL p k (fun m hm heq =>
          hnot (Finset.mem_image.mpr ⟨m, Finset.mem_union_left _ hm, heq⟩))
      have hk1 : ringPauli L hL p (nextSite L k) = 0 :=
        ringPauli_eq_zero_of_not_mem L hL p (nextSite L k) (fun m hm heq =>
          hnot (Finset.mem_image.mpr ⟨m - 1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm), by
            rw [← prevSite_embedSite L hL m, heq, prevSite_nextSite]⟩))
      simp [hk0, hk1, isInPlane]


end FiniteRingEmbed
end StrongETHCircuits.NoLocalCons
