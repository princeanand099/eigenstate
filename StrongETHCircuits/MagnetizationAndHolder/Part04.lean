import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder.Part03

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits
lemma stabState_avg_eq_half (k : ℤ) :
    ∃ ω : InfChainState,
      isTauShiftInvariant ((k : ℝ) * Real.pi) ω ∧ ‖ω.toFun pauliZ0‖ = 1 / 2 := by
  let ω : InfChainState :=
    { toFun := (1 / 2 : ℂ) • (stabLinear 0 + stabLinear 1)
      map_one := by
        simp [stabLinear_one]; norm_num
      pos := fun A => by
        have h0 := stabLinear_pos 0 A
        have h1 := stabLinear_pos 1 A
        simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
        constructor
        · have : ((1 / 2 : ℂ) * (stabLinear 0 (localMul (localStar A) A) +
              stabLinear 1 (localMul (localStar A) A))).re =
              (1 / 2 : ℝ) * ((stabLinear 0 (localMul (localStar A) A)).re +
              (stabLinear 1 (localMul (localStar A) A)).re) := by
            simp [Complex.mul_re]
          rw [this]; linarith [h0.1, h1.1]
        · have : ((1 / 2 : ℂ) * (stabLinear 0 (localMul (localStar A) A) +
              stabLinear 1 (localMul (localStar A) A))).im =
              (1 / 2 : ℝ) * ((stabLinear 0 (localMul (localStar A) A)).im +
              (stabLinear 1 (localMul (localStar A) A)).im) := by
            simp [Complex.mul_im]
          rw [this, h0.2, h1.2]; ring }
  refine ⟨ω, ⟨?_, ?_⟩, ?_⟩
  · -- tau invariance at h = k * π: swap stabLinear 0 and stabLinear 1
    intro A
    suffices hswap : ∀ B : LocalOpInf,
        stabLinear 0 (tauUhInf ((k : ℝ) * Real.pi) B) = stabLinear 1 B ∧
        stabLinear 1 (tauUhInf ((k : ℝ) * Real.pi) B) = stabLinear 0 B by
      simp only [ω, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      rw [(hswap A).1, (hswap A).2, add_comm]
    intro B
    induction B using Finsupp.induction_linear with
    | zero => simp [tauUhInf_zero]
    | add b₁ b₂ h₁ h₂ =>
      rw [tauUhInf_add, map_add, map_add, map_add, map_add, h₁.1, h₁.2, h₂.1, h₂.2]
      exact ⟨rfl, rfl⟩
    | single p c =>
      have htau_p : ∀ s : ℤ,
          stabLinear s (tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single p 1)) =
          stabPauliVal (s + 1) p := by
        intro s
        by_cases hp_stab : ∀ j : ℤ,
            ((j + (s + 1)) % 2 == 0) = true → (p j = 0 ∨ p j = 3)
        · by_cases hp_stab2 : ∀ j : ℤ,
              ((j + (s + 1)) % 2 == 0) = false → (p j = 0 ∨ p j = 2)
          · -- p is in the stabilizer group of stabState (s+1)
            have hstab_mul : ∀ p₁ p₂ : PauliStringInf,
                (∀ j : ℤ, ((j + s) % 2 == 0) = true → (p₁ j = 0 ∨ p₁ j = 3)) →
                (∀ j : ℤ, ((j + s) % 2 == 0) = false → (p₁ j = 0 ∨ p₁ j = 2)) →
                (∀ j : ℤ, ((j + s) % 2 == 0) = true → (p₂ j = 0 ∨ p₂ j = 3)) →
                (∀ j : ℤ, ((j + s) % 2 == 0) = false → (p₂ j = 0 ∨ p₂ j = 2)) →
                stabLinear s (localMul (Finsupp.single p₁ 1) (Finsupp.single p₂ 1)) =
                stabPauliVal s p₁ * stabPauliVal s p₂ := by
              intro p₁ p₂ h1e h1o h2e h2o
              have hfst : (pauliStringMul p₁ p₂).1 = 1 := by
                unfold pauliStringMul; dsimp only; apply Finset.prod_eq_one; intro j _
                cases hpar : ((j + s) % 2 == 0)
                · rcases h1o j hpar with a | a <;> rcases h2o j hpar with b | b <;>
                    rw [a, b] <;> simp [pauliMulPhase]
                · rcases h1e j hpar with a | a <;> rcases h2e j hpar with b | b <;>
                    rw [a, b] <;> simp [pauliMulPhase]
              rw [localMul_single, hfst, mul_one, mul_one, stabLinear_single, one_mul]
              rw [stabPauliVal_eq_prod_subset s (pauliStringMul p₁ p₂).2 (S := p₁.support ∪ p₂.support) (by
                    intro x hx; rw [Finsupp.mem_support_iff, pauliStringMul_snd_apply] at hx
                    by_contra hnot; simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
                    rw [hnot.1, hnot.2] at hx; exact hx rfl),
                  stabPauliVal_eq_prod_subset s p₁ (S := p₁.support ∪ p₂.support) Finset.subset_union_left,
                  stabPauliVal_eq_prod_subset s p₂ (S := p₁.support ∪ p₂.support) Finset.subset_union_right,
                  ← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl; intro j _
              rw [pauliStringMul_snd_apply]
              cases hpar : ((j + s) % 2 == 0)
              · rcases h1o j hpar with a | a <;> rcases h2o j hpar with b | b <;>
                  rw [a, b] <;> simp [stabSingleVal, pauliMulIdx]
              · rcases h1e j hpar with a | a <;> rcases h2e j hpar with b | b <;>
                  rw [a, b] <;> simp [stabSingleVal, pauliMulIdx]
            have htau_site : ∀ (j : ℤ) (a : Fin 4),
                (((j + (s + 1)) % 2 == 0) = true → (a = 0 ∨ a = 3)) →
                (((j + (s + 1)) % 2 == 0) = false → (a = 0 ∨ a = 2)) →
                stabLinear s (tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single (pauliSite j a) 1)) =
                  stabSingleVal ((j + (s + 1)) % 2 == 0) a ∧
                (∃ (ph : ℂ) (r : PauliStringInf),
                  tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single (pauliSite j a) 1) = Finsupp.single r ph ∧
                  (∀ m : ℤ, ((m + s) % 2 == 0) = true → (r m = 0 ∨ r m = 3)) ∧
                  (∀ m : ℤ, ((m + s) % 2 == 0) = false → (r m = 0 ∨ r m = 2))) := by
              intro j a hae hao
              by_cases ha0 : a = 0
              · subst ha0
                simp only [pauliSite, ↓reduceIte, stabSingleVal]
                have h1 : tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single 0 1) = Finsupp.single 0 1 :=
                  tauUhInf_one _
                exact ⟨by rw [h1, stabLinear_single, one_mul, stabPauliVal]; simp,
                       ⟨1, 0, h1, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl⟩⟩
              · cases hpar : ((j + (s + 1)) % 2 == 0)
                · have ha2 : a = 2 := by rcases hao hpar with h | h <;> [exact absurd h ha0; exact h]
                  subst ha2
                  have hjs_e : ((j + s) % 2 == 0) = true := by cases h : ((j + s) % 2 == 0) <;> simp_all; omega
                  have ht : tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single (pauliSite j 2) 1) =
                      Finsupp.single (pauliSite j 3) (-1) := tauUhInf_Y ((k : ℝ) * Real.pi) j
                  refine ⟨?_, ⟨-1, pauliSite j 3, ht, ?_, ?_⟩⟩
                  · rw [ht, stabLinear_single, stabPauliVal,
                        pauliSite_support_eq j (by decide : (3 : Fin 4) ≠ 0),
                        Finset.prod_singleton, pauliSite_apply_self, hjs_e]
                    simp [stabSingleVal]
                  · intro m _; by_cases hmj : m = j
                    · subst hmj; right; exact pauliSite_apply_self m 3
                    · left; exact pauliSite_apply_ne hmj 3
                  · intro m hmo; by_cases hmj : m = j
                    · subst hmj; simp [hjs_e] at hmo
                    · left; exact pauliSite_apply_ne hmj 3
                · have ha3 : a = 3 := by rcases hae hpar with h | h <;> [exact absurd h ha0; exact h]
                  subst ha3
                  have hjs_o : ((j + s) % 2 == 0) = false := by cases h : ((j + s) % 2 == 0) <;> simp_all; omega
                  have hjs_e1 : ((j - 1 + s) % 2 == 0) = true := by cases h : ((j - 1 + s) % 2 == 0) <;> simp_all; omega
                  have hjs_e2 : ((j + 1 + s) % 2 == 0) = true := by cases h : ((j + 1 + s) % 2 == 0) <;> simp_all; omega
                  have ht : tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single (pauliSite j 3) 1) =
                      Finsupp.single (pauliSite (j - 1) 3 + pauliSite j 2 + pauliSite (j + 1) 3) (-1) := by
                    have h := tauUhInf_Z ((k : ℝ) * Real.pi) j
                    have hc1 : (-1 : ℝ) ^ (2 * k) = 1 := by
                      rw [zpow_mul]; norm_num
                    rw [show 2 * ((k : ℝ) * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
                        Real.sin_int_mul_pi (2 * k), Real.cos_int_mul_pi (2 * k), hc1] at h
                    simpa [pauliSite] using h
                  let r3 := pauliSite (j - 1) 3 + pauliSite j 2 + pauliSite (j + 1) 3
                  have hr3_supp : r3.support = {j - 1, j, j + 1} := by
                    ext m; simp only [r3, Finsupp.mem_support_iff, Finsupp.add_apply,
                      Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · intro hm; by_contra h; push Not at h
                      rw [pauliSite_apply_ne h.1 3, pauliSite_apply_ne h.2.1 2,
                          pauliSite_apply_ne h.2.2 3] at hm; simp at hm
                    · rintro (h | h | h)
                      · rw [h, pauliSite_apply_self, pauliSite_apply_ne (by omega : j - 1 ≠ j),
                            pauliSite_apply_ne (by omega : j - 1 ≠ j + 1)]; decide
                      · rw [h, pauliSite_apply_ne (by omega : j ≠ j - 1), pauliSite_apply_self,
                            pauliSite_apply_ne (by omega : j ≠ j + 1)]; decide
                      · rw [h, pauliSite_apply_ne (by omega : j + 1 ≠ j - 1),
                            pauliSite_apply_ne (by omega : j + 1 ≠ j), pauliSite_apply_self]; decide
                  refine ⟨?_, ⟨-1, r3, ht, ?_, ?_⟩⟩
                  · rw [ht, stabLinear_single, stabPauliVal, hr3_supp]
                    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp),
                        Finset.prod_singleton]
                    simp only [Finsupp.add_apply, pauliSite_apply_self,
                      pauliSite_apply_ne (by omega : j - 1 ≠ j),
                      pauliSite_apply_ne (by omega : j - 1 ≠ j + 1),
                      pauliSite_apply_ne (by omega : j ≠ j - 1),
                      pauliSite_apply_ne (by omega : j ≠ j + 1),
                      pauliSite_apply_ne (by omega : j + 1 ≠ j - 1),
                      pauliSite_apply_ne (by omega : j + 1 ≠ j),
                      add_zero, zero_add, hjs_e1, hjs_o, hjs_e2]
                    simp [stabSingleVal]
                  · intro m hme
                    by_cases h1 : m = j - 1
                    · subst h1; right
                      simp only [r3, Finsupp.add_apply, pauliSite_apply_self,
                        pauliSite_apply_ne (by omega : j - 1 ≠ j),
                        pauliSite_apply_ne (by omega : j - 1 ≠ j + 1)]
                      decide
                    · by_cases h2 : m = j + 1
                      · subst h2; right
                        simp only [r3, Finsupp.add_apply, pauliSite_apply_ne (by omega : j + 1 ≠ j - 1),
                          pauliSite_apply_ne (by omega : j + 1 ≠ j), pauliSite_apply_self, zero_add]
                      · by_cases h3 : m = j
                        · subst h3; simp [hjs_o] at hme
                        · left; simp only [r3, Finsupp.add_apply, pauliSite_apply_ne h1,
                            pauliSite_apply_ne h3, pauliSite_apply_ne h2, add_zero]
                  · intro m hmo
                    by_cases h3 : m = j
                    · subst h3; right
                      simp only [r3, Finsupp.add_apply, pauliSite_apply_ne (by omega : m ≠ m - 1),
                        pauliSite_apply_self, pauliSite_apply_ne (by omega : m ≠ m + 1)]
                      decide
                    · by_cases h1 : m = j - 1
                      · subst h1; simp [hjs_e1] at hmo
                      · by_cases h2 : m = j + 1
                        · subst h2; simp [hjs_e2] at hmo
                        · left; simp only [r3, Finsupp.add_apply, pauliSite_apply_ne h1,
                            pauliSite_apply_ne h3, pauliSite_apply_ne h2, add_zero]
            have hgen : ∀ (L : List ℤ) (acc : PauliStringInf),
                L.Nodup →
                (∀ j ∈ L, acc j = 0) →
                (∀ m : ℤ, ((m + (s + 1)) % 2 == 0) = true → (acc m = 0 ∨ acc m = 3)) →
                (∀ m : ℤ, ((m + (s + 1)) % 2 == 0) = false → (acc m = 0 ∨ acc m = 2)) →
                (∃ (ph : ℂ) (r : PauliStringInf),
                  tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single acc 1) = Finsupp.single r ph ∧
                  (∀ m : ℤ, ((m + s) % 2 == 0) = true → (r m = 0 ∨ r m = 3)) ∧
                  (∀ m : ℤ, ((m + s) % 2 == 0) = false → (r m = 0 ∨ r m = 2))) →
                stabLinear s (tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single acc 1)) =
                  stabPauliVal (s + 1) acc →
                stabLinear s (tauUhInf ((k : ℝ) * Real.pi)
                  (Finsupp.single (L.foldl (fun a j => a + pauliSite j (p j)) acc) 1)) =
                stabPauliVal (s + 1) (L.foldl (fun a j => a + pauliSite j (p j)) acc) := by
              intro L; induction L with
              | nil => intro acc _ _ _ _ _ h; exact h
              | cons j t ih =>
                intro acc hnd hdisj hae hao ⟨ph, r, htr, hre, hro⟩ hval
                rw [List.nodup_cons] at hnd
                simp only [List.foldl_cons]
                have hts := htau_site j (p j) (fun h => hp_stab j h) (fun h => hp_stab2 j h)
                obtain ⟨phj, rj, htj, hrje, hrjo⟩ := hts.2
                have hd : pauliStringMul acc (pauliSite j (p j)) = (1, acc + pauliSite j (p j)) := by
                  have hdis : Disjoint acc.support (pauliSite j (p j)).support := by
                    by_cases hpj : p j = 0
                    · simp [pauliSite, hpj]
                    · rw [pauliSite_support_eq j hpj, Finset.disjoint_right]
                      intro x hx1 hx2; rw [Finset.mem_singleton] at hx1; subst hx1
                      exact (Finsupp.mem_support_iff.mp hx2) (hdisj x (List.mem_cons_self ..))
                  have hc := pauliStringMul_comm_disjoint acc (pauliSite j (p j)) hdis
                  exact Prod.ext hc.1 hc.2
                have htau_next : tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single (acc + pauliSite j (p j)) 1) =
                    localMul (tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single acc 1))
                             (tauUhInf ((k : ℝ) * Real.pi) (Finsupp.single (pauliSite j (p j)) 1)) := by
                  rw [tauUhInf_k_pi_localMul_single, hd, one_smul]
                have hfst_r : (pauliStringMul r rj).1 = 1 := by
                  unfold pauliStringMul; dsimp only; apply Finset.prod_eq_one; intro m _
                  cases hpar : ((m + s) % 2 == 0)
                  · rcases hro m hpar with a | a <;> rcases hrjo m hpar with b | b <;>
                      rw [a, b] <;> simp [pauliMulPhase]
                  · rcases hre m hpar with a | a <;> rcases hrje m hpar with b | b <;>
                      rw [a, b] <;> simp [pauliMulPhase]
                apply ih
                · exact hnd.2
                · intro x hx
                  rw [Finsupp.add_apply, hdisj x (List.mem_cons_of_mem _ hx),
                      pauliSite_apply_ne (fun h => by subst h; exact hnd.1 hx), add_zero]
                · intro m hme; by_cases hmj : m = j
                  · subst hmj; rw [Finsupp.add_apply, hdisj m (List.mem_cons_self ..), zero_add,
                      pauliSite_apply_self]; exact hp_stab m hme
                  · rw [Finsupp.add_apply, pauliSite_apply_ne hmj, add_zero]; exact hae m hme
                · intro m hmo; by_cases hmj : m = j
                  · subst hmj; rw [Finsupp.add_apply, hdisj m (List.mem_cons_self ..), zero_add,
                      pauliSite_apply_self]; exact hp_stab2 m hmo
                  · rw [Finsupp.add_apply, pauliSite_apply_ne hmj, add_zero]; exact hao m hmo
                · refine ⟨ph * phj, (pauliStringMul r rj).2, ?_, ?_, ?_⟩
                  · rw [htau_next, htr, htj, localMul_single, hfst_r, mul_one]
                  · intro m hme; rw [pauliStringMul_snd_apply]
                    rcases hre m hme with a | a <;> rcases hrje m hme with b | b <;>
                      rw [a, b] <;> decide
                  · intro m hmo; rw [pauliStringMul_snd_apply]
                    rcases hro m hmo with a | a <;> rcases hrjo m hmo with b | b <;>
                      rw [a, b] <;> decide
                · rw [htau_next, htr, htj,
                      show Finsupp.single r ph = ph • Finsupp.single r 1 by simp,
                      show Finsupp.single rj phj = phj • Finsupp.single rj 1 by simp,
                      localMul_smul_left, localMul_smul_right, map_smul, map_smul,
                      smul_eq_mul, smul_eq_mul, hstab_mul r rj hre hro hrje hrjo]
                  have h1 : ph * stabPauliVal s r = stabPauliVal (s + 1) acc := by
                    rw [← hval, htr, stabLinear_single]
                  have h2 : phj * stabPauliVal s rj = stabSingleVal ((j + (s + 1)) % 2 == 0) (p j) := by
                    rw [← hts.1, htj, stabLinear_single]
                  rw [show ph * (phj * (stabPauliVal s r * stabPauliVal s rj)) =
                        (ph * stabPauliVal s r) * (phj * stabPauliVal s rj) by ring, h1, h2]
                  rw [stabPauliVal_eq_prod_subset (s + 1) (acc + pauliSite j (p j))
                        (S := acc.support ∪ (pauliSite j (p j)).support) (by
                        intro x hx; rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hx
                        by_contra hnot; simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
                        rw [hnot.1, hnot.2, add_zero] at hx; exact hx rfl)]
                  by_cases hpj : p j = 0
                  · simp only [pauliSite, hpj, ↓reduceIte, Finsupp.support_zero, Finset.union_empty,
                      stabSingleVal, mul_one, add_zero]
                    exact rfl
                  · rw [pauliSite_support_eq j hpj]
                    have hjnot : j ∉ acc.support := fun h => (Finsupp.mem_support_iff.mp h) (hdisj j (List.mem_cons_self ..))
                    rw [show acc.support ∪ {j} = insert j acc.support by ext x; simp,
                        Finset.prod_insert hjnot, mul_comm (stabPauliVal (s + 1) acc)]
                    congr 1
                    · rw [Finsupp.add_apply, hdisj j (List.mem_cons_self ..), zero_add, pauliSite_apply_self]
                    · rw [stabPauliVal_eq_prod_subset (s + 1) acc (S := insert j acc.support) (Finset.subset_insert _ _),
                          Finset.prod_insert hjnot]
                      have hjj : stabSingleVal ((j + (s + 1)) % 2 == 0) (acc j) = 1 := by
                        rw [hdisj j (List.mem_cons_self ..)]; simp [stabSingleVal]
                      rw [hjj, one_mul]
                      apply Finset.prod_congr rfl; intro x hx
                      have hxj : x ≠ j := fun h => hjnot (h ▸ hx)
                      rw [Finsupp.add_apply, pauliSite_apply_ne hxj, add_zero]
            have heq_p : (p.support.sort (· ≤ ·)).foldl (fun a j => a + pauliSite j (p j)) 0 = p := by
              ext m
              have hval : ∀ (L : List ℤ) (init : PauliStringInf), L.Nodup →
                  (L.foldl (fun a j => a + pauliSite j (p j)) init) m =
                  init m + (if m ∈ L then p m else 0) := by
                intro L; induction L with
                | nil => intro init _; simp
                | cons j t ih =>
                  intro init hnd; rw [List.nodup_cons] at hnd
                  rw [List.foldl_cons, ih _ hnd.2, Finsupp.add_apply]
                  by_cases hm : m = j
                  · subst hm; simp [pauliSite_apply_self, hnd.1]
                  · simp [pauliSite_apply_ne hm, hm]
              rw [hval _ _ (Finset.sort_nodup _ _), Finsupp.zero_apply, zero_add]
              by_cases hm : m ∈ p.support
              · rw [ite_eq_left ((Finset.mem_sort (· ≤ ·)).mpr hm)]
              · rw [ite_eq_right (fun h => hm ((Finset.mem_sort (· ≤ ·)).mp h)),
                    (Finsupp.notMem_support_iff.mp hm).symm]
            have hfinal := hgen (p.support.sort (· ≤ ·)) 0 (Finset.sort_nodup _ _)
              (fun _ _ => rfl) (fun _ _ => Or.inl rfl) (fun _ _ => Or.inl rfl)
              ⟨1, 0, tauUhInf_one _, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl⟩
              (by rw [tauUhInf_one, stabLinear_single, one_mul]; simp [stabPauliVal])
            rwa [heq_p] at hfinal
          · push Not at hp_stab2
            obtain ⟨j, hj_par, hj_ne0, hj_ne2⟩ := hp_stab2
            rw [tauUhInf_single_comp]
            obtain ⟨q, ph1, hq, hph1, hkb⟩ := applySiteChannel_conjKbSite_pi_4 p
            rw [hkb, show Finsupp.single q ph1 = ph1 • Finsupp.single q 1 by simp,
                applyLinInf_smul, applyLinInf_single, one_smul]
            obtain ⟨ph2, r, hph2, hr, hd⟩ := conjDPauli_spec q
            rw [hd, show Finsupp.single r ph2 = ph2 • Finsupp.single r 1 by simp]
            simp only [applyLinInf_single, applySiteChannel_conjFhSite_k_pi,
                smul_smul, Finsupp.smul_single, stabLinear_single]
            have hp_rhs : stabPauliVal (s + 1) p = 0 := by
              unfold stabPauliVal
              apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj_ne0)
              rw [hj_par]
              match hpj : p j with
              | 0 => exact absurd hpj hj_ne0 | 1 => rfl | 2 => exact absurd hpj hj_ne2 | 3 => rfl
            rw [hp_rhs]
            have hjs_even : ((j + s) % 2 == 0) = true := by
              cases h : ((j + s) % 2 == 0) <;> simp_all; omega
            have hq_val : q j = 1 ∨ q j = 2 := by
              rw [hq j]
              match hpj : p j with
              | 0 => exact absurd hpj hj_ne0 | 1 => left; rfl | 2 => exact absurd hpj hj_ne2 | 3 => right; rfl
            have hr_val : r j = 1 ∨ r j = 2 := by
              rw [hr j]; rcases hq_val with hqj | hqj <;> rw [hqj] <;>
                (cases (isInPlane (q (j - 1)) != isInPlane (q (j + 1))) <;> decide)
            have hr_lhs : stabPauliVal s r = 0 := by
              unfold stabPauliVal
              apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by rcases hr_val with h | h <;> rw [h] <;> decide))
              rw [hjs_even]; rcases hr_val with h | h <;> rw [h] <;> rfl
            rw [hr_lhs, mul_zero]
        · push Not at hp_stab
          obtain ⟨j, hj_par, hj_ne0, hj_ne3⟩ := hp_stab
          rw [tauUhInf_single_comp]
          obtain ⟨q, ph1, hq, hph1, hkb⟩ := applySiteChannel_conjKbSite_pi_4 p
          rw [hkb, show Finsupp.single q ph1 = ph1 • Finsupp.single q 1 by simp,
              applyLinInf_smul, applyLinInf_single, one_smul]
          obtain ⟨ph2, r, hph2, hr, hd⟩ := conjDPauli_spec q
          rw [hd, show Finsupp.single r ph2 = ph2 • Finsupp.single r 1 by simp]
          simp only [applyLinInf_single, applySiteChannel_conjFhSite_k_pi,
              smul_smul, Finsupp.smul_single, stabLinear_single]
          have hp_rhs : stabPauliVal (s + 1) p = 0 := by
            unfold stabPauliVal
            apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj_ne0)
            rw [hj_par]
            match hpj : p j with
            | 0 => exact absurd hpj hj_ne0 | 1 => rfl | 2 => rfl | 3 => exact absurd hpj hj_ne3
          rw [hp_rhs]
          have hjs_odd : ((j + s) % 2 == 0) = false := by
            cases h : ((j + s) % 2 == 0) <;> simp_all; omega
          have hq_val : q j = 1 ∨ q j = 3 := by
            rw [hq j]
            match hpj : p j with
            | 0 => exact absurd hpj hj_ne0 | 1 => left; rfl | 2 => right; rfl | 3 => exact absurd hpj hj_ne3
          have kill_even : ∀ m : ℤ, ((m + s) % 2 == 0) = true → isInPlane (q m) = true →
              stabPauliVal s r = 0 := by
            intro m hm_even hm_ip
            have hqm : q m = 1 ∨ q m = 2 := by
              match h : q m with
              | 0 => simp [h, isInPlane] at hm_ip | 1 => left; rfl | 2 => right; rfl
              | 3 => simp [h, isInPlane] at hm_ip
            have hrm : r m = 1 ∨ r m = 2 := by
              rw [hr m]; rcases hqm with h | h <;> rw [h] <;>
                (cases (isInPlane (q (m - 1)) != isInPlane (q (m + 1))) <;> decide)
            unfold stabPauliVal
            apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by rcases hrm with h | h <;> rw [h] <;> decide))
            rw [hm_even]; rcases hrm with h | h <;> rw [h] <;> rfl
          have hprev_even : ((j - 1 + s) % 2 == 0) = true := by
            simp only [beq_eq_false_iff_ne, ne_eq] at hjs_odd
            simp only [beq_iff_eq]; omega
          have hnext_even : ((j + 1 + s) % 2 == 0) = true := by
            simp only [beq_eq_false_iff_ne, ne_eq] at hjs_odd
            simp only [beq_iff_eq]; omega
          rcases hq_val with hqj | hqj
          · by_cases hpar : (isInPlane (q (j - 1)) != isInPlane (q (j + 1))) = false
            · have hrj : r j = 1 := by rw [hr j, hqj, hpar]; rfl
              rw [show stabPauliVal s r = 0 by
                unfold stabPauliVal
                apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by rw [hrj]; decide))
                rw [hjs_odd, hrj]; rfl, mul_zero]
            · have hor : isInPlane (q (j - 1)) = true ∨ isInPlane (q (j + 1)) = true := by
                cases h1 : isInPlane (q (j - 1)) <;> cases h2 : isInPlane (q (j + 1))
                · exfalso; exact hpar (by rw [h1, h2]; rfl)
                · exact Or.inr rfl
                · exact Or.inl rfl
                · exact Or.inl rfl
              rcases hor with h | h
              · rw [kill_even (j - 1) hprev_even h, mul_zero]
              · rw [kill_even (j + 1) hnext_even h, mul_zero]
          · by_cases hpar : (isInPlane (q (j - 1)) != isInPlane (q (j + 1))) = false
            · have hrj : r j = 3 := by rw [hr j, hqj, hpar]; rfl
              rw [show stabPauliVal s r = 0 by
                unfold stabPauliVal
                apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by rw [hrj]; decide))
                rw [hjs_odd, hrj]; rfl, mul_zero]
            · have hor : isInPlane (q (j - 1)) = true ∨ isInPlane (q (j + 1)) = true := by
                cases h1 : isInPlane (q (j - 1)) <;> cases h2 : isInPlane (q (j + 1))
                · exfalso; exact hpar (by rw [h1, h2]; rfl)
                · exact Or.inr rfl
                · exact Or.inl rfl
                · exact Or.inl rfl
              rcases hor with h | h
              · rw [kill_even (j - 1) hprev_even h, mul_zero]
              · rw [kill_even (j + 1) hnext_even h, mul_zero]
      constructor
      · rw [show Finsupp.single p c = c • Finsupp.single p 1 by simp, tauUhInf_smul,
          map_smul, map_smul, smul_eq_mul, smul_eq_mul, htau_p 0, stabLinear_single, one_mul, zero_add]
      · rw [show Finsupp.single p c = c • Finsupp.single p 1 by simp, tauUhInf_smul,
          map_smul, map_smul, smul_eq_mul, smul_eq_mul, htau_p 1, stabLinear_single, one_mul,
          show (1 : ℤ) + 1 = 0 + 2 by omega, stabPauliVal_mod2]
  · -- shift invariance
    intro A
    simp only [ω, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    have h0 : stabLinear 0 (shiftInf A) = stabLinear 1 A := stabState_shift 0 A
    have h1 : stabLinear 1 (shiftInf A) = stabLinear 0 A := by
      have hs : stabLinear 1 (shiftInf A) = stabLinear (1 + 1) A := stabState_shift 1 A
      rw [hs]
      have hmod : ∀ B : LocalOpInf, stabLinear (1 + 1) B = stabLinear 0 B := by
        intro B
        induction B using Finsupp.induction_linear with
        | zero => simp
        | add b₁ b₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
        | single p c => rw [stabLinear_single, stabLinear_single, show (1 : ℤ) + 1 = 0 + 2 by omega, stabPauliVal_mod2]
      exact hmod A
    rw [h0, h1, add_comm]
  · -- ‖ω(Z_0)‖ = 1/2
    simp only [ω, pauliZ0, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      stabLinear_single, one_mul, stabPauliVal, pauliSite_support_eq (0 : ℤ) (a := 3) (by decide),
      Finset.prod_singleton, pauliSite_apply_self, stabSingleVal]
    norm_num

theorem thm_rank1_equality :
    ∀ k : ℤ, ∃ ω : InfChainState,
      isTauShiftInvariant ((k : ℝ) * Real.pi) ω ∧ ‖ω.toFun pauliZ0‖ = 1 / 2 :=
  stabState_avg_eq_half

end StrongETHCircuits
