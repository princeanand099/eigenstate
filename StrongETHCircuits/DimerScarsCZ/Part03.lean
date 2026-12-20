import ChallengeDefs
import StrongETHCircuits.DimerScarsCZ.Part02

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.DimerScars
/-- When `dimerExpectRight u v A = 0` or `dimerExpectLeft u v B = 0`, the bond average of `A ⊗ B`
in `dimerEvenStar L u v` equals `(1/2) * dimerExpect2 u v (A ⊗ B)`. -/
lemma expectVal_bondAvg_dimerEvenStar {L : ℕ} (hL : 4 ≤ L) (hEven : Even L)
    (u v : Fin 2 → ℂ) (hu : vecNormSq1 u = 1) (hv : vecNormSq1 v = 1)
    (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hodd_zero : dimerExpectRight u v A = 0 ∨ dimerExpectLeft u v B = 0) :
    expectVal (dimerEvenStar L u v) (bondAvg L (twoSiteKron A B)) =
      (1 / 2 : ℂ) * dimerExpect2 u v (twoSiteKron A B) := by
  have hK : 0 < L / 2 := by omega
  have hpair_norm : ∑ p : Fin 2 × Fin 2, ‖dimerVecStar u v p.1 p.2‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]; exact dimerVecStar_normSq u v hu hv
  have hsum_conj_norm : ∑ p : Fin 2 × Fin 2,
      conj (dimerVecStar u v p.1 p.2) * dimerVecStar u v p.1 p.2 = 1 := by
    have : ∀ p : Fin 2 × Fin 2, conj (dimerVecStar u v p.1 p.2) * dimerVecStar u v p.1 p.2 =
        (‖dimerVecStar u v p.1 p.2‖ ^ 2 : ℂ) := fun p => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [this]; exact_mod_cast hpair_norm
  -- Intra-dimer bond expectation: (2m, 2m+1)
  have heven_term : ∀ m : Fin (L / 2),
      expectVal (dimerEvenStar L u v)
        (embedTwoSite L (twoSiteKron A B) ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩
          (nextSite L ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩)) =
      dimerExpect2 u v (twoSiteKron A B) := by
    intro m
    let j : Fin L := ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩
    let k : Fin L := ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩
    have hjk : nextSite L j = k := by
      ext; dsimp [j, k, nextSite]; exact Nat.mod_eq_of_lt (by obtain ⟨k, hk⟩ := hEven; omega)
    rw [hjk]
    simp only [expectVal, innerProd, Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hdim_eq : ∀ s : Config L, dimerEvenStar L u v s =
        ∏ r : Fin (L / 2), dimerVecStar u v ((configPairEquiv hEven s r).1)
          ((configPairEquiv hEven s r).2) := fun s => by
      simp only [dimerEvenStar]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hr : 2 * r.val + 1 < L := by obtain ⟨k', hk'⟩ := hEven; omega
      simp [hr, configPairEquiv]
    calc ∑ s : Config L, ∑ t : Config L,
            conj (dimerEvenStar L u v s) *
              (embedTwoSite L (twoSiteKron A B) j k s t * dimerEvenStar L u v t)
        = ∑ p : Fin (L / 2) → Fin 2 × Fin 2, ∑ q : Fin (L / 2) → Fin 2 × Fin 2,
            conj (∏ r, dimerVecStar u v (p r).1 (p r).2) *
              ((if ∀ r : Fin (L / 2), r ≠ m → p r = q r then
                  twoSiteKron A B (p m) (q m) else 0) *
                ∏ r, dimerVecStar u v (q r).1 (q r).2) := by
            rw [← (configPairEquiv hEven).symm.sum_comp]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← (configPairEquiv hEven).symm.sum_comp]
            refine Finset.sum_congr rfl fun q _ => ?_
            simp only [hdim_eq, Equiv.apply_symm_apply]
            have hiff : (∀ i : Fin L, i ≠ j → i ≠ k →
                  (configPairEquiv hEven).symm p i = (configPairEquiv hEven).symm q i) ↔
                (∀ r : Fin (L / 2), r ≠ m → p r = q r) := by
              constructor
              · intro h r hr
                apply Prod.ext
                · have h1 := h ⟨2 * r.val, by obtain ⟨k', hk'⟩ := hEven; omega⟩
                    (fun he => hr (by apply Fin.ext; have := congr_arg Fin.val he; dsimp [j] at this; omega))
                    (fun he => by have := congr_arg Fin.val he; dsimp [k] at this; omega)
                  simpa [configPairEquiv, show (2 * r.val) % 2 = 0 by omega,
                    show (2 * r.val) / 2 = r.val by omega] using h1
                · have h2 := h ⟨2 * r.val + 1, by obtain ⟨k', hk'⟩ := hEven; omega⟩
                    (fun he => by have := congr_arg Fin.val he; dsimp [j] at this; omega)
                    (fun he => hr (by apply Fin.ext; have := congr_arg Fin.val he; dsimp [k] at this; omega))
                  simpa [configPairEquiv, show (2 * r.val + 1) / 2 = r.val by omega] using h2
              · intro h i hi1 hi2
                let r : Fin (L / 2) := ⟨i.val / 2, by obtain ⟨k', hk'⟩ := hEven; omega⟩
                have hr : r ≠ m := by
                  intro he
                  have hval : i.val / 2 = m.val := congr_arg Fin.val he
                  by_cases hev : i.val % 2 = 0
                  · exact hi1 (by apply Fin.ext; dsimp [j]; omega)
                  · exact hi2 (by apply Fin.ext; dsimp [k]; omega)
                have hpq := h r hr
                by_cases hev : i.val % 2 = 0 <;> simp [configPairEquiv, hev, r, hpq]
            have hpm : (configPairEquiv hEven).symm p j = (p m).1 ∧
                (configPairEquiv hEven).symm p k = (p m).2 := by
              constructor <;> simp [configPairEquiv, j, k,
                show (2 * m.val) / 2 = m.val by omega,
                show (2 * m.val + 1) / 2 = m.val by omega]
            have hqm : (configPairEquiv hEven).symm q j = (q m).1 ∧
                (configPairEquiv hEven).symm q k = (q m).2 := by
              constructor <;> simp [configPairEquiv, j, k,
                show (2 * m.val) / 2 = m.val by omega,
                show (2 * m.val + 1) / 2 = m.val by omega]
            simp only [embedTwoSite, hpm.1, hpm.2, hqm.1, hqm.2]
            have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (x : ℂ),
                (P ↔ Q) → (if P then x else 0) = (if Q then x else 0) := by
              intro P Q _ _ x hpq; split_ifs <;> tauto
            congr 2; exact hite _ _ _ hiff
      _ = ∑ p : Fin (L / 2) → Fin 2 × Fin 2, ∑ qm : Fin 2 × Fin 2,
            conj (dimerVecStar u v (p m).1 (p m).2) *
              twoSiteKron A B (p m) qm *
              dimerVecStar u v qm.1 qm.2 *
              ∏ r ∈ Finset.univ.erase m,
                conj (dimerVecStar u v (p r).1 (p r).2) *
                dimerVecStar u v (p r).1 (p r).2 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun qm => Function.update p m qm)))]
            · rw [Finset.sum_image (fun x _ y _ hxy => by
                have := congr_fun hxy m; simpa using this)]
              refine Finset.sum_congr rfl fun qm _ => ?_
              have hall : ∀ r : Fin (L / 2), r ≠ m → p r = Function.update p m qm r :=
                fun r hr => by simp [hr]
              have hite_pos : ∀ {P : Prop} [Decidable P] {a b : ℂ}, P → (if P then a else b) = a :=
                fun h => by split_ifs; rfl
              rw [hite_pos hall, map_prod]
              rw [← Finset.mul_prod_erase Finset.univ (fun r => conj (dimerVecStar u v (p r).1 (p r).2))
                    (Finset.mem_univ m)]
              rw [← Finset.mul_prod_erase Finset.univ (fun r => dimerVecStar u v (Function.update p m qm r).1
                    (Function.update p m qm r).2) (Finset.mem_univ m)]
              simp only [Function.update_self]
              have herase : ∏ r ∈ Finset.univ.erase m,
                    dimerVecStar u v (Function.update p m qm r).1 (Function.update p m qm r).2 =
                  ∏ r ∈ Finset.univ.erase m, dimerVecStar u v (p r).1 (p r).2 :=
                Finset.prod_congr rfl fun r hr => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
              rw [herase, Finset.prod_mul_distrib]
              ring
            · intro q _ hq
              have hne : ¬ ∀ r : Fin (L / 2), r ≠ m → p r = q r := by
                intro hall
                apply hq
                refine Finset.mem_image.mpr ⟨q m, Finset.mem_univ _, ?_⟩
                funext r
                by_cases hr : r = m
                · subst hr; simp
                · simp [hr, hall r hr]
              simp [hne]
      _ = dimerExpect2 u v (twoSiteKron A B) := by
            let heq_fn : (Fin (L / 2) → Fin 2 × Fin 2) ≃
                (Fin 2 × Fin 2) × ({r : Fin (L / 2) // r ≠ m} → Fin 2 × Fin 2) :=
              { toFun := fun p => (p m, fun r => p r.1)
                invFun := fun x r => if h : r = m then x.1 else x.2 ⟨r, h⟩
                left_inv := fun p => funext fun r => by by_cases h : r = m <;> simp [h]
                right_inv := fun x => by
                  apply Prod.ext
                  · simp
                  · funext ⟨r, hr⟩; simp [hr] }
            rw [← heq_fn.symm.sum_comp, Fintype.sum_prod_type]
            simp only [dimerExpect2]
            refine Finset.sum_congr rfl fun pm _ => ?_
            have hpm_at : ∀ rest, heq_fn.symm (pm, rest) m = pm := fun rest => by simp [heq_fn]
            simp_rw [hpm_at]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun qm _ => ?_
            rw [← Finset.mul_sum]
            have hrest : ∑ rest : {r : Fin (L / 2) // r ≠ m} → Fin 2 × Fin 2,
                ∏ r ∈ Finset.univ.erase m,
                  (conj (dimerVecStar u v (heq_fn.symm (pm, rest) r).1 (heq_fn.symm (pm, rest) r).2) *
                   dimerVecStar u v (heq_fn.symm (pm, rest) r).1 (heq_fn.symm (pm, rest) r).2) = 1 := by
              have hpe : ∀ rest : {r : Fin (L / 2) // r ≠ m} → Fin 2 × Fin 2,
                  ∏ r ∈ Finset.univ.erase m,
                    (conj (dimerVecStar u v (heq_fn.symm (pm, rest) r).1 (heq_fn.symm (pm, rest) r).2) *
                     dimerVecStar u v (heq_fn.symm (pm, rest) r).1 (heq_fn.symm (pm, rest) r).2) =
                  ∏ r : {r : Fin (L / 2) // r ≠ m},
                    (conj (dimerVecStar u v (rest r).1 (rest r).2) *
                     dimerVecStar u v (rest r).1 (rest r).2) := by
                intro rest
                refine Finset.prod_bij (fun r hr => ⟨r, Finset.ne_of_mem_erase hr⟩) ?_ ?_ ?_ ?_
                · intro r _; exact Finset.mem_univ _
                · intro r₁ _ r₂ _ h; exact congr_arg Subtype.val h
                · intro ⟨r, hr⟩ _; exact ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩, rfl⟩
                · intro r hr; simp [heq_fn, Finset.ne_of_mem_erase hr]
              simp_rw [hpe]
              rw [← Fintype.prod_sum (fun (_ : {r : Fin (L / 2) // r ≠ m}) (q : Fin 2 × Fin 2) =>
                conj (dimerVecStar u v q.1 q.2) * dimerVecStar u v q.1 q.2)]
              simp [hsum_conj_norm]
            rw [hrest, mul_one]
  -- Inter-dimer bond expectation: (2m+1, 2m+2 mod L)
  have hodd_term : ∀ m : Fin (L / 2),
      expectVal (dimerEvenStar L u v)
        (embedTwoSite L (twoSiteKron A B) ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩
          (nextSite L ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩)) = 0 := by
    intro m
    let j : Fin L := ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩
    let k : Fin L := nextSite L j
    let m' : Fin (L / 2) := if h : m.val + 1 < L / 2 then ⟨m.val + 1, h⟩ else ⟨0, hK⟩
    have hm_ne : m ≠ m' := by
      intro he; have hv := congr_arg Fin.val he; dsimp [m'] at hv
      by_cases h : m.val + 1 < L / 2 <;> simp only [h, dite_true, dite_false] at hv <;> omega
    have hk_pos : k = ⟨2 * m'.val, by obtain ⟨k', hk'⟩ := hEven; omega⟩ := by
      apply Fin.ext; dsimp [k, j, m', nextSite]
      obtain ⟨k', hk'⟩ := hEven
      by_cases h : m.val + 1 < L / 2
      · simp only [h, dite_true]; exact Nat.mod_eq_of_lt (by omega)
      · simp only [h, dite_false]
        have : 2 * m.val + 1 + 1 = L := by omega
        rw [this, Nat.mod_self]
    -- Factor expectation across dimer m (right site) and dimer m' (left site)
    have hfac : expectVal (dimerEvenStar L u v) (embedTwoSite L (twoSiteKron A B) j k) =
        dimerExpectRight u v A * dimerExpectLeft u v B := by
      have hdim_eq : ∀ s : Config L, dimerEvenStar L u v s =
          ∏ r : Fin (L / 2), dimerVecStar u v ((configPairEquiv hEven s r).1)
            ((configPairEquiv hEven s r).2) := fun s => by
        simp only [dimerEvenStar]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hr : 2 * r.val + 1 < L := by obtain ⟨k', hk'⟩ := hEven; omega
        simp [hr, configPairEquiv]
      have hright_eq : dimerExpectRight u v A =
          ∑ pm : Fin 2 × Fin 2, ∑ qm : Fin 2 × Fin 2,
            conj (dimerVecStar u v pm.1 pm.2) *
              (if pm.1 = qm.1 then A pm.2 qm.2 else 0) *
              dimerVecStar u v qm.1 qm.2 := by
        simp only [dimerExpectRight, dimerExpect2, twoSiteKron, pauliI]
        refine Finset.sum_congr rfl fun ⟨p1, p2⟩ _ => Finset.sum_congr rfl fun ⟨q1, q2⟩ _ => ?_
        fin_cases p1 <;> fin_cases q1 <;> simp
      have hleft_eq : dimerExpectLeft u v B =
          ∑ pm' : Fin 2 × Fin 2, ∑ qm' : Fin 2 × Fin 2,
            conj (dimerVecStar u v pm'.1 pm'.2) *
              (if pm'.2 = qm'.2 then B pm'.1 qm'.1 else 0) *
              dimerVecStar u v qm'.1 qm'.2 := by
        simp only [dimerExpectLeft, dimerExpect2, twoSiteKron, pauliI]
        refine Finset.sum_congr rfl fun ⟨p1, p2⟩ _ => Finset.sum_congr rfl fun ⟨q1, q2⟩ _ => ?_
        fin_cases p2 <;> fin_cases q2 <;> simp
      simp only [expectVal, innerProd, Matrix.mulVec, dotProduct, Finset.mul_sum]
      calc ∑ s : Config L, ∑ t : Config L,
              conj (dimerEvenStar L u v s) *
                (embedTwoSite L (twoSiteKron A B) j k s t * dimerEvenStar L u v t)
          = ∑ p : Fin (L / 2) → Fin 2 × Fin 2, ∑ q : Fin (L / 2) → Fin 2 × Fin 2,
              conj (∏ r, dimerVecStar u v (p r).1 (p r).2) *
                ((if ∀ r : Fin (L / 2), r ≠ m → r ≠ m' → p r = q r then
                    (if (p m).1 = (q m).1 then A (p m).2 (q m).2 else 0) *
                    (if (p m').2 = (q m').2 then B (p m').1 (q m').1 else 0)
                  else 0) *
                  ∏ r, dimerVecStar u v (q r).1 (q r).2) := by
              rw [← (configPairEquiv hEven).symm.sum_comp]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [← (configPairEquiv hEven).symm.sum_comp]
              refine Finset.sum_congr rfl fun q _ => ?_
              simp only [hdim_eq, Equiv.apply_symm_apply, embedTwoSite, twoSiteKron]
              have hpm_j : (configPairEquiv hEven).symm p j = (p m).2 := by
                simp [configPairEquiv, j, show (2 * m.val + 1) / 2 = m.val by omega]
              have hqm_j : (configPairEquiv hEven).symm q j = (q m).2 := by
                simp [configPairEquiv, j, show (2 * m.val + 1) / 2 = m.val by omega]
              have hpm_k : (configPairEquiv hEven).symm p k = (p m').1 := by
                rw [hk_pos]; simp [configPairEquiv, show (2 * m'.val) / 2 = m'.val by omega]
              have hqm_k : (configPairEquiv hEven).symm q k = (q m').1 := by
                rw [hk_pos]; simp [configPairEquiv, show (2 * m'.val) / 2 = m'.val by omega]
              have hiff : (∀ i : Fin L, i ≠ j → i ≠ k →
                    (configPairEquiv hEven).symm p i = (configPairEquiv hEven).symm q i) ↔
                  ((∀ r : Fin (L / 2), r ≠ m → r ≠ m' → p r = q r) ∧
                    (p m).1 = (q m).1 ∧ (p m').2 = (q m').2) := by
                constructor
                · intro h
                  refine ⟨fun r hrm hrm' => ?_, ?_, ?_⟩
                  · apply Prod.ext
                    · have h1 := h ⟨2 * r.val, by obtain ⟨k', hk'⟩ := hEven; omega⟩
                        (fun he => by have := congr_arg Fin.val he; dsimp [j] at this; omega)
                        (fun he => hrm' (by rw [hk_pos] at he; apply Fin.ext; have := congr_arg Fin.val he; dsimp at this; omega))
                      simpa [configPairEquiv, show (2 * r.val) % 2 = 0 by omega,
                        show (2 * r.val) / 2 = r.val by omega] using h1
                    · have h2 := h ⟨2 * r.val + 1, by obtain ⟨k', hk'⟩ := hEven; omega⟩
                        (fun he => hrm (by apply Fin.ext; have := congr_arg Fin.val he; dsimp [j] at this; omega))
                        (fun he => by rw [hk_pos] at he; have := congr_arg Fin.val he; dsimp at this; omega)
                      simpa [configPairEquiv, show (2 * r.val + 1) / 2 = r.val by omega] using h2
                  · have h1 := h ⟨2 * m.val, by obtain ⟨k', hk'⟩ := hEven; omega⟩
                      (fun he => by have := congr_arg Fin.val he; dsimp [j] at this; omega)
                      (fun he => hm_ne (by rw [hk_pos] at he; apply Fin.ext; have := congr_arg Fin.val he; dsimp at this; omega))
                    simpa [configPairEquiv, show (2 * m.val) % 2 = 0 by omega,
                      show (2 * m.val) / 2 = m.val by omega] using h1
                  · have h2 := h ⟨2 * m'.val + 1, by obtain ⟨k', hk'⟩ := hEven; omega⟩
                      (fun he => hm_ne.symm (by apply Fin.ext; have := congr_arg Fin.val he; dsimp [j] at this; omega))
                      (fun he => by rw [hk_pos] at he; have := congr_arg Fin.val he; dsimp at this; omega)
                    simpa [configPairEquiv, show (2 * m'.val + 1) / 2 = m'.val by omega] using h2
                · rintro ⟨hrest, hm1, hm'2⟩ i hi1 hi2
                  let r : Fin (L / 2) := ⟨i.val / 2, by obtain ⟨k', hk'⟩ := hEven; omega⟩
                  by_cases hrm : r = m
                  · have hev : i.val % 2 = 0 := by
                      by_contra ho; apply hi1; apply Fin.ext
                      have : i.val / 2 = m.val := congr_arg Fin.val hrm
                      dsimp [j]; omega
                    simp [configPairEquiv, hev, r, hrm, hm1]
                  · by_cases hrm' : r = m'
                    · have ho : i.val % 2 ≠ 0 := by
                        intro hev; apply hi2; rw [hk_pos]; apply Fin.ext
                        have : i.val / 2 = m'.val := congr_arg Fin.val hrm'
                        dsimp; omega
                      simp [configPairEquiv, ho, r, hrm', hm'2]
                    · have hpq := hrest r hrm hrm'
                      by_cases hev : i.val % 2 = 0 <;> simp [configPairEquiv, hev, r, hpq]
              simp only [hpm_j, hqm_j, hpm_k, hqm_k]
              congr 2
              by_cases hr : ∀ r : Fin (L / 2), r ≠ m → r ≠ m' → p r = q r <;>
                by_cases h1 : (p m).1 = (q m).1 <;>
                by_cases h2 : (p m').2 = (q m').2 <;>
                simp [hiff, hr, h1, h2]
        _ = ∑ p : Fin (L / 2) → Fin 2 × Fin 2,
              ∑ qm : Fin 2 × Fin 2, ∑ qm' : Fin 2 × Fin 2,
                (conj (dimerVecStar u v (p m).1 (p m).2) *
                  (if (p m).1 = qm.1 then A (p m).2 qm.2 else 0) *
                  dimerVecStar u v qm.1 qm.2) *
                (conj (dimerVecStar u v (p m').1 (p m').2) *
                  (if (p m').2 = qm'.2 then B (p m').1 qm'.1 else 0) *
                  dimerVecStar u v qm'.1 qm'.2) *
                ∏ r ∈ (Finset.univ.erase m).erase m',
                  conj (dimerVecStar u v (p r).1 (p r).2) *
                  dimerVecStar u v (p r).1 (p r).2 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              let upd : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → (Fin (L / 2) → Fin 2 × Fin 2) :=
                fun x => Function.update (Function.update p m x.1) m' x.2
              have hupd_inj : Function.Injective upd := by
                intro x y hxy
                apply Prod.ext
                · have := congr_fun hxy m; simpa [upd, hm_ne] using this
                · have := congr_fun hxy m'; simpa [upd] using this
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image upd))]
              · rw [Finset.sum_image (fun x _ y _ hxy => hupd_inj hxy), Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun qm _ => Finset.sum_congr rfl fun qm' _ => ?_
                have hall : ∀ r : Fin (L / 2), r ≠ m → r ≠ m' → p r = upd (qm, qm') r :=
                  fun r hrm hrm' => by simp [upd, hrm, hrm']
                have hm_upd : upd (qm, qm') m = qm := by simp [upd, hm_ne]
                have hm'_upd : upd (qm, qm') m' = qm' := by simp [upd]
                have hm'_mem : m' ∈ Finset.univ.erase m :=
                  Finset.mem_erase.mpr ⟨hm_ne.symm, Finset.mem_univ _⟩
                have hite_eq : (if ∀ r : Fin (L / 2), r ≠ m → r ≠ m' → p r = upd (qm, qm') r then
                      (if (p m).1 = (upd (qm, qm') m).1 then A (p m).2 (upd (qm, qm') m).2 else 0) *
                      (if (p m').2 = (upd (qm, qm') m').2 then B (p m').1 (upd (qm, qm') m').1 else 0)
                    else 0) =
                    (if (p m).1 = qm.1 then A (p m).2 qm.2 else 0) *
                    (if (p m').2 = qm'.2 then B (p m').1 qm'.1 else 0) := by
                  have hite_pos : ∀ {P : Prop} [Decidable P] {a b : ℂ}, P → (if P then a else b) = a :=
                    fun h => by split_ifs; rfl
                  simp only [hm_upd, hm'_upd]
                  exact hite_pos hall
                rw [hite_eq, map_prod]
                rw [← Finset.mul_prod_erase Finset.univ
                      (fun r => conj (dimerVecStar u v (p r).1 (p r).2)) (Finset.mem_univ m)]
                rw [← Finset.mul_prod_erase (Finset.univ.erase m)
                      (fun r => conj (dimerVecStar u v (p r).1 (p r).2)) hm'_mem]
                rw [← Finset.mul_prod_erase Finset.univ
                      (fun r => dimerVecStar u v (upd (qm, qm') r).1 (upd (qm, qm') r).2)
                      (Finset.mem_univ m)]
                rw [← Finset.mul_prod_erase (Finset.univ.erase m)
                      (fun r => dimerVecStar u v (upd (qm, qm') r).1 (upd (qm, qm') r).2)
                      hm'_mem]
                rw [hm_upd, hm'_upd]
                have herase : ∏ r ∈ (Finset.univ.erase m).erase m',
                      dimerVecStar u v (upd (qm, qm') r).1 (upd (qm, qm') r).2 =
                    ∏ r ∈ (Finset.univ.erase m).erase m', dimerVecStar u v (p r).1 (p r).2 :=
                  Finset.prod_congr rfl fun r hr => by
                    have hrm' := Finset.ne_of_mem_erase hr
                    have hrm := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
                    simp [upd, hrm, hrm']
                rw [herase, Finset.prod_mul_distrib]
                ring
              · intro q _ hq
                have hne : ¬ ∀ r : Fin (L / 2), r ≠ m → r ≠ m' → p r = q r := by
                  intro hall
                  apply hq
                  refine Finset.mem_image.mpr ⟨(q m, q m'), Finset.mem_univ _, ?_⟩
                  funext r
                  by_cases hrm' : r = m'
                  · subst hrm'; simp [upd]
                  · by_cases hrm : r = m
                    · subst hrm; simp [upd, hm_ne]
                    · simp [upd, hrm, hrm', hall r hrm hrm']
                simp [hne]
        _ = dimerExpectRight u v A * dimerExpectLeft u v B := by
              let R := {r : Fin (L / 2) // r ≠ m ∧ r ≠ m'}
              let heq_fn2 : (Fin (L / 2) → Fin 2 × Fin 2) ≃
                  (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (R → Fin 2 × Fin 2) :=
                { toFun := fun p => (p m, p m', fun r => p r.1)
                  invFun := fun x r =>
                    if h1 : r = m then x.1
                    else if h2 : r = m' then x.2.1
                    else x.2.2 ⟨r, ⟨h1, h2⟩⟩
                  left_inv := fun p => funext fun r => by
                    by_cases h1 : r = m
                    · subst h1; simp
                    · by_cases h2 : r = m'
                      · subst h2; simp [h1]
                      · simp [h1, h2]
                  right_inv := fun x => by
                    apply Prod.ext
                    · simp
                    · apply Prod.ext
                      · simp [hm_ne.symm]
                      · funext ⟨r, h1, h2⟩; simp [h1, h2] }
              rw [← heq_fn2.symm.sum_comp]
              rw [hright_eq, hleft_eq]
              have hsum_rest : ∀ (pm pm' : Fin 2 × Fin 2),
                  ∑ rest : R → Fin 2 × Fin 2,
                    ∏ r ∈ (Finset.univ.erase m).erase m',
                      (conj (dimerVecStar u v (heq_fn2.symm (pm, pm', rest) r).1
                            (heq_fn2.symm (pm, pm', rest) r).2) *
                       dimerVecStar u v (heq_fn2.symm (pm, pm', rest) r).1
                            (heq_fn2.symm (pm, pm', rest) r).2) = 1 := by
                intro pm pm'
                have hpe : ∀ rest : R → Fin 2 × Fin 2,
                    ∏ r ∈ (Finset.univ.erase m).erase m',
                      (conj (dimerVecStar u v (heq_fn2.symm (pm, pm', rest) r).1
                            (heq_fn2.symm (pm, pm', rest) r).2) *
                       dimerVecStar u v (heq_fn2.symm (pm, pm', rest) r).1
                            (heq_fn2.symm (pm, pm', rest) r).2) =
                    ∏ r : R,
                      (conj (dimerVecStar u v (rest r).1 (rest r).2) *
                       dimerVecStar u v (rest r).1 (rest r).2) := by
                  intro rest
                  refine Finset.prod_bij (fun r hr =>
                    ⟨r, ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr),
                         Finset.ne_of_mem_erase hr⟩⟩) ?_ ?_ ?_ ?_
                  · intro r _; exact Finset.mem_univ _
                  · intro r₁ _ r₂ _ h; exact congr_arg Subtype.val h
                  · intro ⟨r, h1, h2⟩ _
                    exact ⟨r, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩, rfl⟩
                  · intro r hr
                    have h2 := Finset.ne_of_mem_erase hr
                    have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
                    simp [heq_fn2, h1, h2]
                simp_rw [hpe]
                rw [← Fintype.prod_sum (fun (_ : R) (q : Fin 2 × Fin 2) =>
                  conj (dimerVecStar u v q.1 q.2) * dimerVecStar u v q.1 q.2)]
                simp [hsum_conj_norm]
              have hstep : ∀ (pm pm' : Fin 2 × Fin 2),
                  ∑ rest : R → Fin 2 × Fin 2, ∑ qm : Fin 2 × Fin 2, ∑ qm' : Fin 2 × Fin 2,
                    (conj (dimerVecStar u v (heq_fn2.symm (pm, pm', rest) m).1
                          (heq_fn2.symm (pm, pm', rest) m).2) *
                      (if (heq_fn2.symm (pm, pm', rest) m).1 = qm.1 then
                        A (heq_fn2.symm (pm, pm', rest) m).2 qm.2 else 0) *
                      dimerVecStar u v qm.1 qm.2) *
                    (conj (dimerVecStar u v (heq_fn2.symm (pm, pm', rest) m').1
                          (heq_fn2.symm (pm, pm', rest) m').2) *
                      (if (heq_fn2.symm (pm, pm', rest) m').2 = qm'.2 then
                        B (heq_fn2.symm (pm, pm', rest) m').1 qm'.1 else 0) *
                      dimerVecStar u v qm'.1 qm'.2) *
                    ∏ r ∈ (Finset.univ.erase m).erase m',
                      (conj (dimerVecStar u v (heq_fn2.symm (pm, pm', rest) r).1
                            (heq_fn2.symm (pm, pm', rest) r).2) *
                       dimerVecStar u v (heq_fn2.symm (pm, pm', rest) r).1
                            (heq_fn2.symm (pm, pm', rest) r).2) =
                  (∑ qm : Fin 2 × Fin 2,
                    conj (dimerVecStar u v pm.1 pm.2) *
                      (if pm.1 = qm.1 then A pm.2 qm.2 else 0) *
                      dimerVecStar u v qm.1 qm.2) *
                  (∑ qm' : Fin 2 × Fin 2,
                    conj (dimerVecStar u v pm'.1 pm'.2) *
                      (if pm'.2 = qm'.2 then B pm'.1 qm'.1 else 0) *
                      dimerVecStar u v qm'.1 qm'.2) := by
                intro pm pm'
                have h_at_m : ∀ rest, heq_fn2.symm (pm, pm', rest) m = pm := fun _ => by simp [heq_fn2]
                have h_at_m' : ∀ rest, heq_fn2.symm (pm, pm', rest) m' = pm' := fun _ => by simp [heq_fn2, hm_ne.symm]
                simp_rw [h_at_m, h_at_m', ← Finset.sum_mul, ← Finset.mul_sum]
                rw [← Finset.sum_mul, hsum_rest pm pm', mul_one]
              have hstep_all : ∑ x : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (R → Fin 2 × Fin 2),
                  ∑ qm : Fin 2 × Fin 2, ∑ qm' : Fin 2 × Fin 2,
                    (conj (dimerVecStar u v (heq_fn2.symm x m).1 (heq_fn2.symm x m).2) *
                      (if (heq_fn2.symm x m).1 = qm.1 then A (heq_fn2.symm x m).2 qm.2 else 0) *
                      dimerVecStar u v qm.1 qm.2) *
                    (conj (dimerVecStar u v (heq_fn2.symm x m').1 (heq_fn2.symm x m').2) *
                      (if (heq_fn2.symm x m').2 = qm'.2 then B (heq_fn2.symm x m').1 qm'.1 else 0) *
                      dimerVecStar u v qm'.1 qm'.2) *
                    ∏ r ∈ (Finset.univ.erase m).erase m',
                      (conj (dimerVecStar u v (heq_fn2.symm x r).1 (heq_fn2.symm x r).2) *
                       dimerVecStar u v (heq_fn2.symm x r).1 (heq_fn2.symm x r).2) =
                  ∑ pm : Fin 2 × Fin 2, ∑ pm' : Fin 2 × Fin 2,
                    (∑ qm : Fin 2 × Fin 2,
                      conj (dimerVecStar u v pm.1 pm.2) *
                        (if pm.1 = qm.1 then A pm.2 qm.2 else 0) *
                        dimerVecStar u v qm.1 qm.2) *
                    (∑ qm' : Fin 2 × Fin 2,
                      conj (dimerVecStar u v pm'.1 pm'.2) *
                        (if pm'.2 = qm'.2 then B pm'.1 qm'.1 else 0) *
                        dimerVecStar u v qm'.1 qm'.2) := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun pm _ => ?_
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun pm' _ => hstep pm pm'
              rw [hstep_all]
              simp_rw [← Finset.mul_sum]
              rw [Finset.sum_mul]
    rw [hfac]
    rcases hodd_zero with hA | hB
    · rw [hA, zero_mul]
    · rw [hB, mul_zero]
  -- Sum over all L bonds using even/odd splitting
  simp only [bondAvg, expectVal, innerProd, Matrix.smul_mulVec, Matrix.sum_mulVec]
  let e : Fin (L / 2) ⊕ Fin (L / 2) ≃ Fin L :=
    { toFun := fun x => match x with
        | Sum.inl m => ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩
        | Sum.inr m => ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩
      invFun := fun j =>
        if j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩
        else Sum.inr ⟨j.val / 2, by obtain ⟨k, hk⟩ := hEven; omega⟩
      left_inv := fun x => by
        cases x with
        | inl m => dsimp; simp [show (2 * m.val) % 2 = 0 by omega, show (2 * m.val) / 2 = m.val by omega]
        | inr m => dsimp; simp [show (2 * m.val + 1) / 2 = m.val by omega]
      right_inv := fun j => by
        by_cases he : j.val % 2 = 0 <;> simp [he] <;> apply Fin.ext <;> dsimp <;> omega }
  have hsum_split : ∑ j : Fin L, expectVal (dimerEvenStar L u v)
        (embedTwoSite L (twoSiteKron A B) j (nextSite L j)) =
      (∑ m : Fin (L / 2), expectVal (dimerEvenStar L u v)
        (embedTwoSite L (twoSiteKron A B) ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩
          (nextSite L ⟨2 * m.val, by obtain ⟨k, hk⟩ := hEven; omega⟩))) +
      (∑ m : Fin (L / 2), expectVal (dimerEvenStar L u v)
        (embedTwoSite L (twoSiteKron A B) ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩
          (nextSite L ⟨2 * m.val + 1, by obtain ⟨k, hk⟩ := hEven; omega⟩))) := by
    let g : Fin L → ℂ := fun j =>
      expectVal (dimerEvenStar L u v) (embedTwoSite L (twoSiteKron A B) j (nextSite L j))
    have h1 := (Fintype.sum_equiv e (fun x => g (e x)) g (fun _ => rfl)).symm
    rw [Fintype.sum_sum_type] at h1
    exact h1
  have hpull : (∑ s : Config L, conj (dimerEvenStar L u v s) *
        (((1 / (L : ℝ) : ℝ) : ℂ) * ∑ j : Fin L,
          (embedTwoSite L (twoSiteKron A B) j (nextSite L j)).mulVec (dimerEvenStar L u v) s)) =
      ((1 / (L : ℝ) : ℝ) : ℂ) *
        ∑ j : Fin L, expectVal (dimerEvenStar L u v)
          (embedTwoSite L (twoSiteKron A B) j (nextSite L j)) := by
    simp only [expectVal, innerProd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [hpull, hsum_split]
  simp_rw [heven_term, hodd_term, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hL_ne : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have h2K : (2 : ℂ) * (L / 2 : ℕ) = (L : ℂ) := by
    obtain ⟨k, hk⟩ := hEven
    exact_mod_cast (show 2 * (L / 2) = L by omega)
  rw [show (((1 / (L : ℝ) : ℝ) : ℂ)) = 1 / (L : ℂ) by push_cast; rfl]
  field_simp [hL_ne]
  rw [← h2K]; ring

/-! ## 6. Self-Dual Kicked Ising Scar (`thm:scar`, `lem:expect`, `cor:scar`) -/

lemma expectVal_bondAvg_dimerOddStar {L : ℕ} (hL : 4 ≤ L) (hEven : Even L)
    (u v : Fin 2 → ℂ) (hu : vecNormSq1 u = 1) (hv : vecNormSq1 v = 1)
    (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hodd_zero : dimerExpectRight u v A = 0 ∨ dimerExpectLeft u v B = 0) :
    expectVal (dimerOddStar L u v) (bondAvg L (twoSiteKron A B)) =
      (1 / 2 : ℂ) * dimerExpect2 u v (twoSiteKron A B) := by
  have hcomm := shiftOp_comm_bondAvg L (twoSiteKron A B)
  have hS := shiftOp_unitary L
  have hshift : expectVal (dimerOddStar L u v) (bondAvg L (twoSiteKron A B)) =
      expectVal (dimerEvenStar L u v) (bondAvg L (twoSiteKron A B)) := by
    simp only [dimerOddStar, expectVal]
    rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec]
    exact innerProd_unitary (shiftOp L) hS _ _
  rw [hshift]
  exact expectVal_bondAvg_dimerEvenStar hL hEven u v hu hv A B hodd_zero

noncomputable def ketMinus : Fin 2 → ℂ :=
  ![(1 / Real.sqrt 2 : ℝ), -(1 / Real.sqrt 2 : ℝ)]

lemma ketMinus_normSq : vecNormSq1 ketMinus = 1 := by
  simp only [vecNormSq1, Fin.sum_univ_two, ketMinus, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

lemma fieldGate_apply_00 (h : ℝ) :
    fieldGate h 0 0 = Complex.cos (h : ℂ) - Complex.I * Complex.sin (h : ℂ) := by
  simp [fieldGate, pauliI, pauliZ]

lemma fieldGate_apply_01 (h : ℝ) : fieldGate h 0 1 = 0 := by
  simp [fieldGate, pauliI, pauliZ]

lemma fieldGate_apply_10 (h : ℝ) : fieldGate h 1 0 = 0 := by
  simp [fieldGate, pauliI, pauliZ]

lemma fieldGate_apply_11 (h : ℝ) :
    fieldGate h 1 1 = Complex.cos (h : ℂ) + Complex.I * Complex.sin (h : ℂ) := by
  simp [fieldGate, pauliI, pauliZ]

lemma fieldGate_mulVec_normSq (h : ℝ) (u : Fin 2 → ℂ) :
    vecNormSq1 ((fieldGate h).mulVec u) = vecNormSq1 u := by
  have h0 : ‖Complex.cos (h : ℂ) - Complex.I * Complex.sin (h : ℂ)‖ = 1 := by
    rw [show Complex.cos (h : ℂ) - Complex.I * Complex.sin (h : ℂ) =
        Complex.exp ((-h : ℝ) * Complex.I) by
      rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring]
    exact Complex.norm_exp_ofReal_mul_I (-h)
  have h1 : ‖Complex.cos (h : ℂ) + Complex.I * Complex.sin (h : ℂ)‖ = 1 := by
    rw [show Complex.cos (h : ℂ) + Complex.I * Complex.sin (h : ℂ) =
        Complex.exp ((h : ℝ) * Complex.I) by
      rw [Complex.exp_mul_I]; ring]
    exact Complex.norm_exp_ofReal_mul_I h
  simp only [vecNormSq1, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    fieldGate_apply_00, fieldGate_apply_01, fieldGate_apply_10, fieldGate_apply_11,
    zero_mul, add_zero, zero_add, norm_mul, h0, h1, one_mul]

lemma exp_neg_I_pi_div_4 :
    Complex.exp (-Complex.I * (Real.pi / 4)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  rw [show -Complex.I * ((Real.pi : ℂ) / 4) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

lemma exp_I_pi_div_4 :
    Complex.exp (Complex.I * (Real.pi / 4)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

lemma isingPhase_00 : isingPhase 0 0 =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  rw [isingPhase_eq_of_eq 0 0 rfl, exp_neg_I_pi_div_4]

lemma isingPhase_11 : isingPhase 1 1 =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  rw [isingPhase_eq_of_eq 1 1 rfl, exp_neg_I_pi_div_4]

lemma isingPhase_01 : isingPhase 0 1 =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  rw [isingPhase_eq_of_ne 0 1 (by decide), exp_I_pi_div_4]

lemma isingPhase_10 : isingPhase 1 0 =
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  rw [isingPhase_eq_of_ne 1 0 (by decide), exp_I_pi_div_4]

lemma isingPhase_comm (a b : Fin 2) : isingPhase a b = isingPhase b a := by
  unfold isingPhase
  congr 1
  ring

lemma kickGate_apply_00 (b : ℝ) : kickGate b 0 0 = Complex.cos (b : ℂ) := by
  simp [kickGate, pauliI, pauliX]

lemma kickGate_apply_01 (b : ℝ) : kickGate b 0 1 = -Complex.I * Complex.sin (b : ℂ) := by
  simp [kickGate, pauliI, pauliX]

lemma kickGate_apply_10 (b : ℝ) : kickGate b 1 0 = -Complex.I * Complex.sin (b : ℂ) := by
  simp [kickGate, pauliI, pauliX]

lemma kickGate_apply_11 (b : ℝ) : kickGate b 1 1 = Complex.cos (b : ℂ) := by
  simp [kickGate, pauliI, pauliX]

/-- Fundamental two-site self-dual kicked Ising identity:
`D₂ (K_{π/4} ⊗ K_{π/4}) D₂ (|−⟩ ⊗ w) = -i ((X w) ⊗ |−⟩)` for any single-qubit vector `w`. -/
lemma sdki_two_site_left (w : Fin 2 → ℂ) (x y : Fin 2) :
    isingPhase x y *
      (∑ r : Fin 2, ∑ t : Fin 2,
        kickGate (Real.pi / 4) x r * kickGate (Real.pi / 4) y t *
          isingPhase r t * ketMinus r * w t) =
    (-Complex.I) * (pauliX.mulVec w) x * ketMinus y := by
  have hsq : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  have hI4 : Complex.I ^ 4 = 1 := by norm_num [pow_succ, Complex.I_sq]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by rw [sq]; exact hsq
  have hs2 : ((Real.sqrt 2 * (1 / 2) : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    have : (Real.sqrt 2 * (1 / 2) : ℝ) ^ 2 = 1 / 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [← Complex.ofReal_pow, this]; push_cast; rfl
  have hpi4 : (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two,
      kickGate_apply_00, kickGate_apply_01, kickGate_apply_10, kickGate_apply_11,
      isingPhase_00, isingPhase_01, isingPhase_10, isingPhase_11,
      ketMinus, Matrix.mulVec, dotProduct, pauliX,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one] <;>
    simp only [hpi4, hcos, hsin] <;>
    field_simp [hsq_ne] <;> ring_nf <;> simp only [Complex.I_sq, Complex.I_pow_three, hI4, hsq2, hs2] <;> ring

/-- Symmetric version: `D₂ (K_{π/4} ⊗ K_{π/4}) D₂ (w ⊗ |−⟩) = -i (|−⟩ ⊗ (X w))`. -/
lemma sdki_two_site_right (w : Fin 2 → ℂ) (x y : Fin 2) :
    isingPhase x y *
      (∑ r : Fin 2, ∑ t : Fin 2,
        kickGate (Real.pi / 4) x r * kickGate (Real.pi / 4) y t *
          isingPhase r t * w r * ketMinus t) =
    (-Complex.I) * ketMinus x * (pauliX.mulVec w) y := by
  have hsym := sdki_two_site_left w y x
  have hswap : ∑ r : Fin 2, ∑ t : Fin 2,
      kickGate (Real.pi / 4) x r * kickGate (Real.pi / 4) y t *
        isingPhase r t * w r * ketMinus t =
    ∑ r : Fin 2, ∑ t : Fin 2,
      kickGate (Real.pi / 4) y r * kickGate (Real.pi / 4) x t *
        isingPhase r t * ketMinus r * w t := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
    rw [isingPhase_comm t r]; ring
  rw [isingPhase_comm x y, hswap, hsym]; ring

lemma pauliX_mulVec_fieldGate_ketMinus (h : ℝ) :
    pauliX.mulVec ((fieldGate h).mulVec ketMinus) = -((fieldGate (-h)).mulVec ketMinus) := by
  funext i
  fin_cases i <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliX,
      fieldGate_apply_00, fieldGate_apply_01, fieldGate_apply_10, fieldGate_apply_11,
      ketMinus, Complex.cos_neg, Complex.sin_neg]; try ring)


end StrongETHCircuits.DimerScars
