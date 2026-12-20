import ChallengeDefs
import StrongETHCircuits.NoLocalConservation
import StrongETHCircuits.NoLocalConservationRing.Part02

open scoped BigOperators Matrix
namespace StrongETHCircuits.NoLocalCons
namespace FiniteRingEmbed
lemma circuitUbh_conj_embedPauliRing (L : ℕ) (hL : 0 < L) (b h : ℝ) {W : ℕ}
    (hLW : 2 * W + 3 ≤ L) (p : PauliStringInf) (hp : pauliRange p ≤ W) :
    (circuitUbh L b h)ᴴ * embedPauliRing L p * circuitUbh L b h =
      embedLocalRing L (heisenbergUbhInf b h (Finsupp.single p 1)) := by
  by_cases hpn : p.support.Nonempty
  · let a : ℤ := p.support.min' hpn
    let c : ℤ := p.support.max' hpn
    have hca : c - a ≤ (W : ℤ) - 1 := by
      simp only [pauliRange, dite_eq_left hpn] at hp; omega
    have hlen : c + 1 - (a - 1) < (L : ℤ) := by omega
    have hlen_ac : c - a < (L : ℤ) := by omega
    have hps : SupportInInterval (Finsupp.single p 1) a c := by
      intro r hr k hk; simp at hr; subst hr
      exact ⟨Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hk),
             Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hk)⟩
    have hA1 : SupportInInterval (applySiteChannel (conjKbSite b) p) a c := by
      have hfold : ∀ (l : List ℤ) (acc : LocalOpInf),
          (∀ k ∈ l, a ≤ k ∧ k ≤ c) → SupportInInterval acc a c →
          SupportInInterval (l.foldl (fun x j => localMul x (conjKbSite b j (p j))) acc) a c := by
        intro l; induction l with
        | nil => intro acc _ hacc; exact hacc
        | cons j l ih =>
          intro acc hlb hacc; rw [List.foldl_cons]
          have hj := hlb j (List.mem_cons_self ..)
          refine ih _ (fun k hk => hlb k (List.mem_cons_of_mem j hk)) (localMul_supportInInterval hacc ?_)
          intro r hr k hk
          rw [supp_conjKbSite b j (p j) r hr k hk]; exact hj
      exact hfold (p.support.sort (· ≤ ·)) (Finsupp.single 0 1)
        (fun k hk => hps p (by simp) k (Finsupp.mem_support_iff.mp ((Finset.mem_sort _).mp hk)))
        (fun r hr k hk => by simp at hr; subst hr; simp at hk)
    have hU : (circuitUbh L b h)ᴴ * embedPauliRing L p * circuitUbh L b h =
        (tensorPow L (fieldGate h))ᴴ * ((isingDLayer L)ᴴ *
          ((tensorPow L (kickGate b))ᴴ * embedPauliRing L p * tensorPow L (kickGate b)) *
          isingDLayer L) * tensorPow L (fieldGate h) := by
      simp only [circuitUbh, Matrix.conjTranspose_mul, mul_assoc]
    rw [hU, conj_kickGate_embedPauliRing L hL b hlen_ac p hps]
    simp only [heisenbergUbhInf]
    let A1 := applySiteChannel (conjKbSite b) p
    have hD_lin : ∀ (X : LocalOpInf), SupportInInterval X a c →
        (isingDLayer L)ᴴ * embedLocalRing L X * isingDLayer L =
          embedLocalRing L (X.sum fun r cr => cr • conjDPauli r) := by
      intro X hX
      rw [show (X.sum fun r cr => cr • conjDPauli r) = ∑ r ∈ X.support, X r • conjDPauli r from rfl,
          embedLocalRing_sum]
      conv_lhs => rw [embedLocalRing, Finsupp.sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [embedLocalRing_smul, mul_smul_comm, smul_mul_assoc,
          conj_isingDLayer_embedPauliRing L hL hlen r (fun q hq k hk => by simp at hq; subst q; exact hX r hr k hk)]
    rw [hD_lin A1 hA1]
    let A2 := A1.sum fun r cr => cr • conjDPauli r
    have hA2_supp : SupportInInterval A2 (a - 1) (c + 1) := by
      intro r hr k hk
      have hne := Finsupp.mem_support_iff.mp hr
      simp only [A2, Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul] at hne
      have hex : ∃ q ∈ A1.support, conjDPauli q r ≠ 0 := by
        by_contra hno; push Not at hno; apply hne
        apply Finset.sum_eq_zero; intro q hq; simp [hno q hq]
      obtain ⟨q, hq, hqr⟩ := hex
      have hq_ac : ∀ m ∈ q.support, a ≤ m ∧ m ≤ c := fun m hm => hA1 q hq m (Finsupp.mem_support_iff.mp hm)
      have hfold : ∀ (l : List ℤ) (acc : ℂ × PauliStringInf),
          (∀ j ∈ l, a - 1 ≤ j ∧ j ≤ c) →
          SupportInInterval (Finsupp.single acc.2 1) (a - 1) (c + 1) →
          SupportInInterval (Finsupp.single (l.foldl (fun (x : ℂ × PauliStringInf) j =>
            if isInPlane (q j) != isInPlane (q (j + 1)) then
              let (_, q1) := pauliStringMul x.2 (pauliSite j 3)
              let (_, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
              (x.1, q2)
            else x) acc).2 1) (a - 1) (c + 1) := by
        intro l; induction l with
        | nil => intro acc _ hacc; exact hacc
        | cons j l ih =>
          intro acc hlb hacc; rw [List.foldl_cons]
          have hj := hlb j (List.mem_cons_self ..)
          by_cases hc' : (isInPlane (q j) != isInPlane (q (j + 1))) = true
          · simp only [hc', ite_true]
            refine ih _ (fun m hm => hlb m (List.mem_cons_of_mem j hm)) (fun s hs m hm => ?_)
            simp at hs; subst hs
            have h1 := pauliStringMul_snd_apply (pauliStringMul acc.2 (pauliSite j 3)).2 (pauliSite (j + 1) 3) m
            by_cases hm1 : m = j + 1
            · subst hm1; omega
            · rw [pauliSite_apply_ne hm1, pauliMulIdx_zero_right] at h1
              have h2 := pauliStringMul_snd_apply acc.2 (pauliSite j 3) m
              by_cases hm0 : m = j
              · subst hm0; omega
              · rw [pauliSite_apply_ne hm0, pauliMulIdx_zero_right] at h2
                exact hacc acc.2 (by simp) m (h2 ▸ h1 ▸ hm)
          · simp only [hc']
            exact ih acc (fun m hm => hlb m (List.mem_cons_of_mem j hm)) hacc
      have hcd_s : SupportInInterval (conjDPauli q) (a - 1) (c + 1) := by
        intro s hs m hm
        have hs1 := hfold ((q.support ∪ q.support.image (· - 1)).sort (· ≤ ·)) (1, q)
          (fun j hj => by
            rcases Finset.mem_union.mp ((Finset.mem_sort _).mp hj) with h1 | h2
            · have := hq_ac j h1; omega
            · obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp h2; have := hq_ac m' hm'; omega)
          (fun t ht m' hm' => by simp at ht; subst ht; have := hq_ac m' (Finsupp.mem_support_iff.mpr hm'); omega)
        have hstep_snd : ∀ (l : List ℤ) (acc1 acc2 : ℂ × PauliStringInf), acc1.2 = acc2.2 →
            (l.foldl (fun (x : ℂ × PauliStringInf) j =>
              if isInPlane (q j) != isInPlane (q (j + 1)) then
                let (p1, q1) := pauliStringMul x.2 (pauliSite j 3)
                let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
                (x.1 * Complex.I * p1 * p2, q2)
              else x) acc1).2 =
            (l.foldl (fun (x : ℂ × PauliStringInf) j =>
              if isInPlane (q j) != isInPlane (q (j + 1)) then
                let (_, q1) := pauliStringMul x.2 (pauliSite j 3)
                let (_, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
                (x.1, q2)
              else x) acc2).2 := by
          intro l; induction l with
          | nil => intro acc1 acc2 h; exact h
          | cons j l ih =>
            intro acc1 acc2 h; rw [List.foldl_cons, List.foldl_cons]
            by_cases hc' : (isInPlane (q j) != isInPlane (q (j + 1))) = true
            · simp only [hc', ite_true]; exact ih _ _ (by rw [h])
            · simp only [hc']; exact ih acc1 acc2 h
        have hsr : s = (((q.support ∪ q.support.image (· - 1)).sort (· ≤ ·)).foldl (fun (x : ℂ × PauliStringInf) j =>
            if isInPlane (q j) != isInPlane (q (j + 1)) then
              let (_, q1) := pauliStringMul x.2 (pauliSite j 3)
              let (_, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
              (x.1, q2)
            else x) (1, q)).2 := by
          have hs' : s = (((q.support ∪ q.support.image (· - 1)).sort (· ≤ ·)).foldl (fun (x : ℂ × PauliStringInf) j =>
              if isInPlane (q j) != isInPlane (q (j + 1)) then
                let (p1, q1) := pauliStringMul x.2 (pauliSite j 3)
                let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
                (x.1 * Complex.I * p1 * p2, q2)
              else x) (1, q)).2 := by
            have := Finsupp.mem_support_iff.mp hs
            by_contra hne
            apply this
            simp only [conjDPauli]
            exact Finsupp.single_eq_of_ne hne
          exact hs'.trans (hstep_snd _ _ _ rfl)
        exact hs1 s (by simp [hsr]) m hm
      exact hcd_s r (Finsupp.mem_support_iff.mpr hqr) k hk
    have hF_lin : ∀ (X : LocalOpInf), SupportInInterval X (a - 1) (c + 1) →
        (tensorPow L (fieldGate h))ᴴ * embedLocalRing L X * tensorPow L (fieldGate h) =
          embedLocalRing L (X.sum fun r cr => cr • applySiteChannel (conjFhSite h) r) := by
      intro X hX
      have h1 : embedLocalRing L (X.sum fun r cr => cr • applySiteChannel (conjFhSite h) r) =
          ∑ r ∈ X.support, embedLocalRing L (X r • applySiteChannel (conjFhSite h) r) := by
        rw [Finsupp.sum, embedLocalRing_sum]
      rw [h1]
      conv_lhs => rw [embedLocalRing, Finsupp.sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [embedLocalRing_smul, mul_smul_comm, smul_mul_assoc,
          conj_fieldGate_embedPauliRing L hL h hlen r (fun q hq k hk => by simp at hq; subst q; exact hX r hr k hk)]
    rw [hF_lin A2 hA2_supp]
    congr 1
    dsimp only [A2, A1]
    rw [show (Finsupp.single p (1 : ℂ)).sum (fun p c => c • applySiteChannel (conjKbSite b) p) =
          applySiteChannel (conjKbSite b) p by
      rw [Finsupp.sum_single_index (by simp), one_smul]]
  · have hp0 : p = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hpn)
    subst hp0
    have hK0 : (tensorPow L (kickGate b))ᴴ * tensorPow L (kickGate b) = 1 := by
      rw [tensorPow_eq_siteLayer, siteLayer_conjTranspose, siteLayer_mul]
      have := kickGate_conj b 0; simp [pauliMat_zero] at this
      simp [this, siteLayer_one]
    have hF0 : (tensorPow L (fieldGate h))ᴴ * tensorPow L (fieldGate h) = 1 := by
      rw [tensorPow_eq_siteLayer, siteLayer_conjTranspose, siteLayer_mul]
      have := fieldGate_conj h 0; simp [pauliMat_zero] at this
      simp [this, siteLayer_one]
    have hD0 : (isingDLayer L)ᴴ * isingDLayer L = 1 := by
      ext s t; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isingDLayer, Matrix.one_apply]
      rw [Finset.sum_eq_single t]
      · by_cases hst : s = t
        · subst hst
          simp only [ite_true]
          rw [Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun j _ => ?_
          rw [← Complex.exp_conj, ← Complex.exp_add]
          convert Complex.exp_zero using 2
          simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat]
          ring
        · simp [Ne.symm hst, hst]
      · intro u _ hut; simp [hut]
      · intro habs; exact absurd (Finset.mem_univ t) habs
    have hunit : (circuitUbh L b h)ᴴ * circuitUbh L b h = 1 := by
      simp only [circuitUbh, Matrix.conjTranspose_mul, mul_assoc]
      rw [← mul_assoc (tensorPow L (kickGate b))ᴴ, hK0, one_mul,
          ← mul_assoc (isingDLayer L)ᴴ, hD0, one_mul, hF0]
    rw [embedPauliRing_zero L hL, mul_one, hunit]
    simp [heisenbergUbhInf, applySiteChannel, conjDPauli, embedLocalRing_single, embedPauliRing_zero L hL]

lemma circuitUbh_conj_embedLocalRing (L : ℕ) (hL : 0 < L) (b h : ℝ) {W : ℕ}
    (hLW : 2 * W + 3 ≤ L) (q : LocalOpInf) (hW : ∀ p ∈ q.support, pauliRange p ≤ W) :
    (circuitUbh L b h)ᴴ * embedLocalRing L q * circuitUbh L b h =
      embedLocalRing L (heisenbergUbhInf b h q) := by
  have hlin : heisenbergUbhInf b h q = ∑ p ∈ q.support, q p • heisenbergUbhInf b h (Finsupp.single p 1) := by
    have hsum_add : ∀ (X Y : LocalOpInf), heisenbergUbhInf b h (X + Y) = heisenbergUbhInf b h X + heisenbergUbhInf b h Y := by
      intro X Y; simp only [heisenbergUbhInf]
      have h1 : (X + Y).sum (fun p a => a • applySiteChannel (conjKbSite b) p) =
          X.sum (fun p a => a • applySiteChannel (conjKbSite b) p) +
          Y.sum (fun p a => a • applySiteChannel (conjKbSite b) p) :=
        Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
      rw [h1]
      have h2 : ∀ (A B : LocalOpInf), (A + B).sum (fun p a => a • conjDPauli p) =
          A.sum (fun p a => a • conjDPauli p) + B.sum (fun p a => a • conjDPauli p) :=
        fun A B => Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
      rw [h2]
      exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    have hsum_smul : ∀ (c : ℂ) (X : LocalOpInf), heisenbergUbhInf b h (c • X) = c • heisenbergUbhInf b h X := by
      have hstep : ∀ (f : PauliStringInf → LocalOpInf) (c : ℂ) (A : LocalOpInf),
          (c • A).sum (fun p a => a • f p) = c • A.sum (fun p a => a • f p) := by
        intro f c A
        rw [Finsupp.sum_smul_index' (by intro _; exact zero_smul _ _),
            Finsupp.sum, Finsupp.sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ => by simp only [smul_eq_mul, smul_smul]
      intro c X; simp only [heisenbergUbhInf, hstep]
    have hq_eq : q = ∑ p ∈ q.support, Finsupp.single p (q p) := (Finsupp.sum_single q).symm
    conv_lhs => rw [hq_eq]
    induction q.support using Finset.cons_induction with
    | empty => simp [heisenbergUbhInf]
    | cons p s hp ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hsum_add, ih,
          show Finsupp.single p (q p) = q p • Finsupp.single p 1 by simp, hsum_smul]
  rw [hlin, embedLocalRing_sum]
  conv_lhs => rw [embedLocalRing, Finsupp.sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [embedLocalRing_smul, mul_smul_comm, smul_mul_assoc,
      circuitUbh_conj_embedPauliRing L hL b h hLW p (hW p hp)]

lemma circuitUbh_conj_transInvRingOp (L : ℕ) (hL : 0 < L) (b h : ℝ) {W : ℕ}
    (hLW : 2 * W + 3 ≤ L) (q : LocalOpInf) (hW : ∀ p ∈ q.support, pauliRange p ≤ W) :
    (circuitUbh L b h)ᴴ * transInvRingOp L q * circuitUbh L b h =
      transInvRingOp L (heisenbergUbhInf b h q) := by
  simp only [transInvRingOp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcomm := shiftOp_pow_comm_circuitUbh L j.val b h
  have hcomm_adj : ((shiftOp L) ^ j.val)ᴴ * (circuitUbh L b h)ᴴ = (circuitUbh L b h)ᴴ * ((shiftOp L) ^ j.val)ᴴ := by
    have := congrArg Matrix.conjTranspose hcomm
    simpa only [Matrix.conjTranspose_mul] using this.symm
  have hsu_n : (shiftOp L) ^ j.val * ((shiftOp L) ^ j.val)ᴴ = 1 := by
    induction j.val with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.conjTranspose_mul]
      calc (shiftOp L * (shiftOp L) ^ n) * (((shiftOp L) ^ n)ᴴ * (shiftOp L)ᴴ)
          = shiftOp L * ((shiftOp L) ^ n * ((shiftOp L) ^ n)ᴴ) * (shiftOp L)ᴴ := by simp only [mul_assoc]
        _ = shiftOp L * (shiftOp L)ᴴ := by rw [ih, mul_one]
        _ = 1 := (shiftOp_unitary L).1
  have hsu_n2 : ((shiftOp L) ^ j.val)ᴴ * (shiftOp L) ^ j.val = 1 := by
    induction j.val with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.conjTranspose_mul]
      calc (((shiftOp L) ^ n)ᴴ * (shiftOp L)ᴴ) * (shiftOp L * (shiftOp L) ^ n)
          = ((shiftOp L) ^ n)ᴴ * ((shiftOp L)ᴴ * shiftOp L) * (shiftOp L) ^ n := by simp only [mul_assoc]
        _ = ((shiftOp L) ^ n)ᴴ * (shiftOp L) ^ n := by rw [(shiftOp_unitary L).2, mul_one]
        _ = 1 := ih
  have hcomm_h : (circuitUbh L b h)ᴴ * (shiftOp L) ^ j.val = (shiftOp L) ^ j.val * (circuitUbh L b h)ᴴ := by
    calc (circuitUbh L b h)ᴴ * (shiftOp L) ^ j.val
        = 1 * ((circuitUbh L b h)ᴴ * (shiftOp L) ^ j.val) := (one_mul _).symm
      _ = ((shiftOp L) ^ j.val * ((shiftOp L) ^ j.val)ᴴ) * ((circuitUbh L b h)ᴴ * (shiftOp L) ^ j.val) := by rw [hsu_n]
      _ = (shiftOp L) ^ j.val * (((shiftOp L) ^ j.val)ᴴ * (circuitUbh L b h)ᴴ) * (shiftOp L) ^ j.val := by simp only [mul_assoc]
      _ = (shiftOp L) ^ j.val * ((circuitUbh L b h)ᴴ * ((shiftOp L) ^ j.val)ᴴ) * (shiftOp L) ^ j.val := by rw [hcomm_adj]
      _ = (shiftOp L) ^ j.val * (circuitUbh L b h)ᴴ * (((shiftOp L) ^ j.val)ᴴ * (shiftOp L) ^ j.val) := by simp only [mul_assoc]
      _ = (shiftOp L) ^ j.val * (circuitUbh L b h)ᴴ := by rw [hsu_n2, mul_one]
  have hcomm_h2 : ((shiftOp L) ^ j.val)ᴴ * circuitUbh L b h = circuitUbh L b h * ((shiftOp L) ^ j.val)ᴴ := by
    have := congrArg Matrix.conjTranspose hcomm_h
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using this
  calc (circuitUbh L b h)ᴴ * ((shiftOp L) ^ j.val * embedLocalRing L q * ((shiftOp L) ^ j.val)ᴴ) * circuitUbh L b h
      = ((circuitUbh L b h)ᴴ * (shiftOp L) ^ j.val) * embedLocalRing L q * (((shiftOp L) ^ j.val)ᴴ * circuitUbh L b h) := by simp only [mul_assoc]
    _ = (shiftOp L) ^ j.val * ((circuitUbh L b h)ᴴ * embedLocalRing L q * circuitUbh L b h) * ((shiftOp L) ^ j.val)ᴴ := by
        rw [hcomm_h, hcomm_h2]; simp only [mul_assoc]
    _ = (shiftOp L) ^ j.val * embedLocalRing L (heisenbergUbhInf b h q) * ((shiftOp L) ^ j.val)ᴴ := by
        rw [circuitUbh_conj_embedLocalRing L hL b h hLW q hW]

/-! ### Trace orthogonality and injectivity on range ≤ W + 2 -/

lemma siteLayer_pauliMat_trace_orth (L : ℕ) (f g : Fin L → Fin 4) :
    Matrix.trace ((siteLayer L (fun j => pauliMat (f j)))ᴴ * siteLayer L (fun j => pauliMat (g j))) =
      if f = g then (2 : ℂ) ^ L else 0 := by
  rw [siteLayer_conjTranspose, siteLayer_mul, siteLayer_trace]
  have hsite : ∀ j : Fin L, Matrix.trace ((pauliMat (f j))ᴴ * pauliMat (g j)) =
      if f j = g j then 2 else 0 := by
    intro j
    rw [pauliMat_conjTranspose, pauliMat_mul, Matrix.trace_smul, smul_eq_mul, pauliMat_trace]
    generalize f j = a; generalize g j = b
    fin_cases a <;> fin_cases b <;> simp [pauliMulPhase, pauliMulIdx]
  simp_rw [hsite]
  by_cases hfg : f = g
  · subst hfg; simp
  · rw [ite_eq_right hfg]
    have hex : ∃ j : Fin L, f j ≠ g j := by
      by_contra hall; push Not at hall; exact hfg (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma pauliRange_eq_zero_of_not_nonempty {p : PauliStringInf} (h : ¬ p.support.Nonempty) :
    pauliRange p = 0 := by
  simp [pauliRange, h]

lemma pauliRange_inj_embedSite (L : ℕ) (hL : 0 < L) {R : ℕ} (hLR : R < L)
    (p : PauliStringInf) (hp : pauliRange p ≤ R) :
    ∀ j ∈ p.support, ∀ k ∈ p.support, embedSite L hL j = embedSite L hL k → j = k := by
  intro j hj k hk heq
  have hne : p.support.Nonempty := ⟨j, hj⟩
  have hca : p.support.max' hne - p.support.min' hne < (L : ℤ) := by
    simp only [pauliRange, dite_eq_left hne] at hp; omega
  exact embedSite_inj_on_interval L hL
    (Finset.min'_le _ _ hj) (Finset.le_max' _ _ hj)
    (Finset.min'_le _ _ hk) (Finset.le_max' _ _ hk) hca heq

lemma prevSite_iterate_embedSite (L : ℕ) (hL : 0 < L) (n : ℕ) (j : ℤ) :
    (prevSite L)^[n] (embedSite L hL j) = embedSite L hL (j - (n : ℤ)) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, prevSite_embedSite L hL j, ih]
    congr 1; omega

lemma shiftOp_pow_conj_embedPauliRing (L : ℕ) (hL : 0 < L) (n : ℕ) {R : ℕ} (hLR : R < L)
    (p : PauliStringInf) (hp : pauliRange p ≤ R) :
    (shiftOp L) ^ n * embedPauliRing L p * ((shiftOp L) ^ n)ᴴ =
      embedPauliRing L (shiftPauli (n : ℤ) p) := by
  have hp_inj := pauliRange_inj_embedSite L hL hLR p hp
  have hsp_inj : ∀ j ∈ (shiftPauli (n : ℤ) p).support, ∀ k ∈ (shiftPauli (n : ℤ) p).support,
      embedSite L hL j = embedSite L hL k → j = k :=
    pauliRange_inj_embedSite L hL hLR (shiftPauli (n : ℤ) p) (by rwa [shiftPauli_pauliRange])
  rw [embedPauliRing_eq_siteLayer L hL p hp_inj,
      embedPauliRing_eq_siteLayer L hL (shiftPauli (n : ℤ) p) hsp_inj,
      shiftOp_pow_conj_siteLayer]
  congr 1; funext j; congr 1
  by_cases hex : ∃ k ∈ p.support, embedSite L hL k = (prevSite L)^[n] j
  · obtain ⟨k, hk, hkj⟩ := hex
    have hkn_mem : k + (n : ℤ) ∈ (shiftPauli (n : ℤ) p).support := by
      rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ hk
    have hkn_eq : embedSite L hL (k + (n : ℤ)) = j := by
      have h1 : (prevSite L)^[n] (embedSite L hL (k + (n : ℤ))) = (prevSite L)^[n] j := by
        rw [prevSite_iterate_embedSite L hL n, show k + (n : ℤ) - (n : ℤ) = k by omega, hkj]
      have hbij : Function.Injective (prevSite L)^[n] := by
        refine Function.Injective.iterate (fun a b hab => ?_) n
        rw [← nextSite_prevSite L a, hab, nextSite_prevSite L b]
      exact hbij h1
    rw [← hkn_eq, ringPauli_embedSite L hL _ hsp_inj (k + (n : ℤ)) hkn_mem,
        prevSite_iterate_embedSite L hL n,
        show k + (n : ℤ) - (n : ℤ) = k by omega,
        ringPauli_embedSite L hL p hp_inj k hk,
        shiftPauli_apply, show k + (n : ℤ) - (n : ℤ) = k by omega]
  · rw [ringPauli_eq_zero_of_not_mem L hL p _ (fun k hk hkj => hex ⟨k, hk, hkj⟩)]
    rw [ringPauli_eq_zero_of_not_mem L hL _ j (fun m hm hmj => by
      rw [shiftPauli_support] at hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      apply hex; refine ⟨k, hk, ?_⟩
      rw [← hmj, prevSite_iterate_embedSite L hL n]; congr 1; omega)]

lemma embedPauliRing_shiftPauli_eq_norm (L : ℕ) (hL : 0 < L) {R : ℕ} (hLR : R < L)
    (p : PauliStringInf) (hp : pauliRange p ≤ R) (x : Fin L) :
    (shiftOp L) ^ x.val * embedPauliRing L p * ((shiftOp L) ^ x.val)ᴴ =
      embedPauliRing L (shiftPauli (((x.val : ℤ) + (if h : p.support.Nonempty then p.support.min' h else 0)).emod (L : ℤ)) (normPauli p)) := by
  rw [shiftOp_pow_conj_embedPauliRing L hL x.val hLR p hp]
  by_cases hpn : p.support.Nonempty
  · simp only [dite_eq_left hpn]
    set m := p.support.min' hpn
    set s := ((x.val : ℤ) + m).emod (L : ℤ)
    have h1 : shiftPauli s (normPauli p) = shiftPauli (s - m) p := by
      simp only [normPauli, dite_eq_left hpn, shiftPauli_add]; congr 1
    have hdiff : ∀ j : ℤ, embedSite L hL (j + (x.val : ℤ)) = embedSite L hL (j + (s - m)) := by
      intro j; rw [embedSite_eq_iff]
      change (j + (x.val : ℤ)) % (L : ℤ) = (j + (s - m)) % (L : ℤ)
      have hs : s % (L : ℤ) = ((x.val : ℤ) + m) % (L : ℤ) := Int.emod_emod ..
      rw [Int.add_emod, Int.add_emod (a := j), show (s - m) % (L : ℤ) = (x.val : ℤ) % (L : ℤ) by
        rw [Int.sub_emod, hs, ← Int.sub_emod]; congr 1; omega]
    have hp_inj := pauliRange_inj_embedSite L hL hLR (shiftPauli (x.val : ℤ) p) (by rwa [shiftPauli_pauliRange])
    have hq_inj := pauliRange_inj_embedSite L hL hLR (shiftPauli s (normPauli p)) (by
      rw [shiftPauli_pauliRange, normPauli_pauliRange]; exact hp)
    rw [embedPauliRing_eq_siteLayer L hL _ hp_inj, embedPauliRing_eq_siteLayer L hL _ hq_inj]
    congr 1; funext j; congr 1
    by_cases hex : ∃ a ∈ p.support, embedSite L hL (a + (x.val : ℤ)) = j
    · obtain ⟨a, ha, haj⟩ := hex
      have ha1 : a + (x.val : ℤ) ∈ (shiftPauli (x.val : ℤ) p).support := by
        rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ ha
      have ha2 : a + (s - m) ∈ (shiftPauli s (normPauli p)).support := by
        rw [h1, shiftPauli_support]; exact Finset.mem_image_of_mem _ ha
      rw [← haj, ringPauli_embedSite L hL _ hp_inj _ ha1,
          hdiff a, ringPauli_embedSite L hL _ hq_inj _ ha2,
          h1, shiftPauli_apply, shiftPauli_apply]
      congr 1; omega
    · rw [ringPauli_eq_zero_of_not_mem L hL _ j (fun k hk hkj => by
            rw [shiftPauli_support] at hk
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
            exact hex ⟨a, ha, hkj⟩),
          ringPauli_eq_zero_of_not_mem L hL _ j (fun k hk hkj => by
            rw [h1, shiftPauli_support] at hk
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
            exact hex ⟨a, ha, (hdiff a).trans hkj⟩)]
  · have h0 : p = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hpn)
    subst h0; simp [shiftPauli_zero_op, normPauli_zero]

lemma ringPauli_shift_norm_inj (L : ℕ) (hL : 0 < L) {W : ℕ} (hLW : 2 * W + 3 ≤ L)
    {p p' : PauliStringInf} (hp : p ≠ 0) (hp' : p' ≠ 0)
    (hnp : normPauli p = p) (hnp' : normPauli p' = p')
    (hrp : pauliRange p ≤ W + 2) (hrp' : pauliRange p' ≤ W + 2)
    (x x' : Fin L)
    (heq : ringPauli L hL (shiftPauli (x.val : ℤ) p) = ringPauli L hL (shiftPauli (x'.val : ℤ) p')) :
    p = p' ∧ x = x' := by
  have hne : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp
  have hne' : p'.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp'
  have hmin0 : p.support.min' hne = 0 := by
    obtain ⟨h1, h2⟩ := normPauli_min' hne; simpa [hnp] using h2
  have hmin0' : p'.support.min' hne' = 0 := by
    obtain ⟨h1, h2⟩ := normPauli_min' hne'; simpa [hnp'] using h2
  have hbound : ∀ k ∈ p.support, 0 ≤ k ∧ k ≤ (W : ℤ) + 1 := fun k hk => by
    have h1 := Finset.min'_le _ _ hk
    have h2 := Finset.le_max' _ _ hk
    simp only [pauliRange, dite_eq_left hne] at hrp
    omega
  have hbound' : ∀ k ∈ p'.support, 0 ≤ k ∧ k ≤ (W : ℤ) + 1 := fun k hk => by
    have h1 := Finset.min'_le _ _ hk
    have h2 := Finset.le_max' _ _ hk
    simp only [pauliRange, dite_eq_left hne'] at hrp'
    omega
  have hpinj := pauliRange_inj_embedSite L hL (by omega : W + 2 < L)
    (shiftPauli (x.val : ℤ) p) (by rwa [shiftPauli_pauliRange])
  have hpinj' := pauliRange_inj_embedSite L hL (by omega : W + 2 < L)
    (shiftPauli (x'.val : ℤ) p') (by rwa [shiftPauli_pauliRange])
  have hmatch : ∀ k ∈ p.support, ∃ k' ∈ p'.support,
      embedSite L hL (k + (x.val : ℤ)) = embedSite L hL (k' + (x'.val : ℤ)) ∧ p k = p' k' := by
    intro k hk
    have hk_mem : k + (x.val : ℤ) ∈ (shiftPauli (x.val : ℤ) p).support := by
      rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ hk
    have hval := congrFun heq (embedSite L hL (k + (x.val : ℤ)))
    rw [ringPauli_embedSite L hL _ hpinj _ hk_mem, shiftPauli_apply,
        show k + (x.val : ℤ) - (x.val : ℤ) = k by omega] at hval
    have hpk_ne : p k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have hex' : ∃ m ∈ (shiftPauli (x'.val : ℤ) p').support,
        embedSite L hL m = embedSite L hL (k + (x.val : ℤ)) := by
      by_contra hno; push Not at hno
      have := ringPauli_eq_zero_of_not_mem L hL (shiftPauli (x'.val : ℤ) p') _ hno
      rw [this] at hval; exact hpk_ne hval
    obtain ⟨m, hm, hmeq⟩ := hex'
    rw [shiftPauli_support] at hm
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hm
    refine ⟨k', hk', hmeq.symm, ?_⟩
    rw [← hmeq, ringPauli_embedSite L hL _ hpinj' _ (by rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ hk'),
        shiftPauli_apply, show k' + (x'.val : ℤ) - (x'.val : ℤ) = k' by omega] at hval
    exact hval
  have hmatch' : ∀ k' ∈ p'.support, ∃ k ∈ p.support,
      embedSite L hL (k' + (x'.val : ℤ)) = embedSite L hL (k + (x.val : ℤ)) ∧ p' k' = p k := by
    intro k' hk'
    have hk_mem : k' + (x'.val : ℤ) ∈ (shiftPauli (x'.val : ℤ) p').support := by
      rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ hk'
    have hval := (congrFun heq (embedSite L hL (k' + (x'.val : ℤ)))).symm
    rw [ringPauli_embedSite L hL _ hpinj' _ hk_mem, shiftPauli_apply,
        show k' + (x'.val : ℤ) - (x'.val : ℤ) = k' by omega] at hval
    have hpk_ne : p' k' ≠ 0 := Finsupp.mem_support_iff.mp hk'
    have hex : ∃ m ∈ (shiftPauli (x.val : ℤ) p).support,
        embedSite L hL m = embedSite L hL (k' + (x'.val : ℤ)) := by
      by_contra hno; push Not at hno
      have := ringPauli_eq_zero_of_not_mem L hL (shiftPauli (x.val : ℤ) p) _ hno
      rw [this] at hval; exact hpk_ne hval
    obtain ⟨m, hm, hmeq⟩ := hex
    rw [shiftPauli_support] at hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    refine ⟨k, hk, hmeq.symm, ?_⟩
    rw [← hmeq, ringPauli_embedSite L hL _ hpinj _ (by rw [shiftPauli_support]; exact Finset.mem_image_of_mem _ hk),
        shiftPauli_apply, show k + (x.val : ℤ) - (x.val : ℤ) = k by omega] at hval
    exact hval
  have h0_mem : (0 : ℤ) ∈ p.support := hmin0 ▸ Finset.min'_mem p.support hne
  have h0_mem' : (0 : ℤ) ∈ p'.support := hmin0' ▸ Finset.min'_mem p'.support hne'
  obtain ⟨k', hk', hk'_eq, _⟩ := hmatch 0 h0_mem
  obtain ⟨k, hk, hk_eq, _⟩ := hmatch' 0 h0_mem'
  have hk_b := hbound k hk
  have hk'_b := hbound' k' hk'
  have hdvd : (L : ℤ) ∣ (k + k') := by
    rw [embedSite_eq_iff] at hk'_eq hk_eq
    have h1 : (L : ℤ) ∣ (k' + (x'.val : ℤ) - (x.val : ℤ)) := by
      apply Int.dvd_of_emod_eq_zero
      rw [Int.sub_emod]
      have : (k' + (x'.val : ℤ)) % (L : ℤ) = (x.val : ℤ) % (L : ℤ) := by
        rw [zero_add] at hk'_eq; exact hk'_eq.symm
      rw [this, sub_self]; exact Int.zero_emod _
    have h2 : (L : ℤ) ∣ (k + (x.val : ℤ) - (x'.val : ℤ)) := by
      apply Int.dvd_of_emod_eq_zero
      rw [Int.sub_emod]
      have : (k + (x.val : ℤ)) % (L : ℤ) = (x'.val : ℤ) % (L : ℤ) := by
        rw [zero_add] at hk_eq; exact hk_eq.symm
      rw [this, sub_self]; exact Int.zero_emod _
    have := dvd_add h1 h2
    convert this using 1; ring
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m = 0 := by nlinarith
  rw [hm0, mul_zero] at hm
  have hk0 : k = 0 := by omega
  have hk'0 : k' = 0 := by omega
  have hxx : x = x' := by
    subst hk'0; simp only [zero_add] at hk'_eq
    ext
    have := embedSite_inj_on_interval L hL (a := 0) (b := (L : ℤ) - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) hk'_eq
    omega
  refine ⟨?_, hxx⟩
  subst hxx
  ext j
  by_cases hj : j ∈ p.support
  · obtain ⟨j', hj', heqj, hval⟩ := hmatch j hj
    have hjb := hbound j hj; have hj'b := hbound' j' hj'
    have hjj' : j = j' := by
      rw [embedSite_eq_iff] at heqj
      have hdvd' : (L : ℤ) ∣ (j - j') := by
        have h1 : (L : ℤ) ∣ ((j + (x.val : ℤ)) - (j' + (x.val : ℤ))) :=
          Int.dvd_of_emod_eq_zero (by
            rw [Int.sub_emod]
            have : (j + (x.val : ℤ)) % (L : ℤ) = (j' + (x.val : ℤ)) % (L : ℤ) := heqj
            rw [this, sub_self]; exact Int.zero_emod _)
        convert h1 using 1; ring
      obtain ⟨m', hm'⟩ := hdvd'
      have hm'0 : m' = 0 := by nlinarith
      rw [hm'0, mul_zero] at hm'; omega
    rw [← hjj'] at hval
    exact congrArg Fin.val hval
  · by_cases hj' : j ∈ p'.support
    · obtain ⟨j0, hj0, heqj, hval⟩ := hmatch' j hj'
      have hjb := hbound j0 hj0; have hj'b := hbound' j hj'
      have hj0j : j = j0 := by
        rw [embedSite_eq_iff] at heqj
        have hdvd' : (L : ℤ) ∣ (j - j0) := by
          have h1 : (L : ℤ) ∣ ((j + (x.val : ℤ)) - (j0 + (x.val : ℤ))) :=
            Int.dvd_of_emod_eq_zero (by
              rw [Int.sub_emod]
              have : (j + (x.val : ℤ)) % (L : ℤ) = (j0 + (x.val : ℤ)) % (L : ℤ) := heqj
              rw [this, sub_self]; exact Int.zero_emod _)
          convert h1 using 1; ring
        obtain ⟨m', hm'⟩ := hdvd'
        have hm'0 : m' = 0 := by nlinarith
        rw [hm'0, mul_zero] at hm'; omega
      exact absurd (hj0j ▸ hj0) hj
    · rw [Finsupp.notMem_support_iff.mp hj, Finsupp.notMem_support_iff.mp hj']

lemma heisenbergUbhInf_range_le {b h : ℝ} {W : ℕ} {q : LocalOpInf}
    (hW : ∀ p ∈ q.support, pauliRange p ≤ W) :
    ∀ r ∈ (heisenbergUbhInf b h q).support, pauliRange r ≤ W + 2 := by
  intro r hr
  have hne := Finsupp.mem_support_iff.mp hr
  have hsupp_fh : ∀ (a c : ℤ) (X : LocalOpInf), SupportInInterval X a c →
      SupportInInterval (X.sum fun s cs => cs • applySiteChannel (conjFhSite h) s) a c := by
    intro a c X hX s hs k hk
    have hsne := Finsupp.mem_support_iff.mp hs
    simp only [Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul] at hsne
    have hex : ∃ u ∈ X.support, applySiteChannel (conjFhSite h) u s ≠ 0 := by
      by_contra hno; push Not at hno; apply hsne
      apply Finset.sum_eq_zero; intro u hu; simp [hno u hu]
    obtain ⟨u, hu, hus⟩ := hex
    have hfold : ∀ (l : List ℤ) (acc : LocalOpInf),
        (∀ m ∈ l, a ≤ m ∧ m ≤ c) → SupportInInterval acc a c →
        SupportInInterval (l.foldl (fun x j => localMul x (conjFhSite h j (u j))) acc) a c := by
      intro l; induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons j l ih =>
        intro acc hlb hacc; rw [List.foldl_cons]
        have hj := hlb j (List.mem_cons_self ..)
        refine ih _ (fun m hm => hlb m (List.mem_cons_of_mem j hm)) (localMul_supportInInterval hacc ?_)
        intro t ht m hm; rw [supp_conjFhSite h j (u j) t ht m hm]; exact hj
    exact hfold (u.support.sort (· ≤ ·)) (Finsupp.single 0 1)
      (fun m hm => hX u hu m (Finsupp.mem_support_iff.mp ((Finset.mem_sort _).mp hm)))
      (fun t ht m hm => by simp at ht; subst ht; simp at hm)
      s (Finsupp.mem_support_iff.mpr hus) k hk
  have hsupp_kb : ∀ (a c : ℤ) (X : LocalOpInf), SupportInInterval X a c →
      SupportInInterval (X.sum fun s cs => cs • applySiteChannel (conjKbSite b) s) a c := by
    intro a c X hX s hs k hk
    have hsne := Finsupp.mem_support_iff.mp hs
    simp only [Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul] at hsne
    have hex : ∃ u ∈ X.support, applySiteChannel (conjKbSite b) u s ≠ 0 := by
      by_contra hno; push Not at hno; apply hsne
      apply Finset.sum_eq_zero; intro u hu; simp [hno u hu]
    obtain ⟨u, hu, hus⟩ := hex
    have hfold : ∀ (l : List ℤ) (acc : LocalOpInf),
        (∀ m ∈ l, a ≤ m ∧ m ≤ c) → SupportInInterval acc a c →
        SupportInInterval (l.foldl (fun x j => localMul x (conjKbSite b j (u j))) acc) a c := by
      intro l; induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons j l ih =>
        intro acc hlb hacc; rw [List.foldl_cons]
        have hj := hlb j (List.mem_cons_self ..)
        refine ih _ (fun m hm => hlb m (List.mem_cons_of_mem j hm)) (localMul_supportInInterval hacc ?_)
        intro t ht m hm; rw [supp_conjKbSite b j (u j) t ht m hm]; exact hj
    exact hfold (u.support.sort (· ≤ ·)) (Finsupp.single 0 1)
      (fun m hm => hX u hu m (Finsupp.mem_support_iff.mp ((Finset.mem_sort _).mp hm)))
      (fun t ht m hm => by simp at ht; subst ht; simp at hm)
      s (Finsupp.mem_support_iff.mpr hus) k hk
  have hsupp_d : ∀ (a c : ℤ) (X : LocalOpInf), SupportInInterval X a c →
      SupportInInterval (X.sum fun s cs => cs • conjDPauli s) (a - 1) (c + 1) := by
    intro a c X hX s hs k hk
    have hsne := Finsupp.mem_support_iff.mp hs
    simp only [Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul] at hsne
    have hex : ∃ u ∈ X.support, conjDPauli u s ≠ 0 := by
      by_contra hno; push Not at hno; apply hsne
      apply Finset.sum_eq_zero; intro u hu; simp [hno u hu]
    obtain ⟨u, hu, hus⟩ := hex
    have hu_ac : ∀ m ∈ u.support, a ≤ m ∧ m ≤ c := fun m hm => hX u hu m (Finsupp.mem_support_iff.mp hm)
    have hfold : ∀ (l : List ℤ) (acc : ℂ × PauliStringInf),
        (∀ j ∈ l, a - 1 ≤ j ∧ j ≤ c) →
        SupportInInterval (Finsupp.single acc.2 1) (a - 1) (c + 1) →
        SupportInInterval (Finsupp.single (l.foldl (fun (x : ℂ × PauliStringInf) j =>
          if isInPlane (u j) != isInPlane (u (j + 1)) then
            let (p1, q1) := pauliStringMul x.2 (pauliSite j 3)
            let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
            (x.1 * Complex.I * p1 * p2, q2)
          else x) acc).2 1) (a - 1) (c + 1) := by
      intro l; induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons j l ih =>
        intro acc hlb hacc; rw [List.foldl_cons]
        have hj := hlb j (List.mem_cons_self ..)
        by_cases hc' : (isInPlane (u j) != isInPlane (u (j + 1))) = true
        · simp only [hc', ite_true]
          refine ih _ (fun m hm => hlb m (List.mem_cons_of_mem j hm)) (fun t ht m hm => ?_)
          simp at ht; subst ht
          have h1 := pauliStringMul_snd_apply (pauliStringMul acc.2 (pauliSite j 3)).2 (pauliSite (j + 1) 3) m
          by_cases hm1 : m = j + 1
          · subst hm1; omega
          · rw [pauliSite_apply_ne hm1, pauliMulIdx_zero_right] at h1
            have h2 := pauliStringMul_snd_apply acc.2 (pauliSite j 3) m
            by_cases hm0 : m = j
            · subst hm0; omega
            · rw [pauliSite_apply_ne hm0, pauliMulIdx_zero_right] at h2
              exact hacc acc.2 (by simp) m (h2 ▸ h1 ▸ hm)
        · simp only [hc']; exact ih acc (fun m hm => hlb m (List.mem_cons_of_mem j hm)) hacc
    have hs1 := hfold ((u.support ∪ u.support.image (· - 1)).sort (· ≤ ·)) (1, u)
      (fun j hj => by
        rcases Finset.mem_union.mp ((Finset.mem_sort _).mp hj) with h1 | h2
        · have := hu_ac j h1; omega
        · obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp h2; have := hu_ac m' hm'; omega)
      (fun t ht m' hm' => by simp at ht; subst ht; have := hu_ac m' (Finsupp.mem_support_iff.mpr hm'); omega)
    have hsr : s = (((u.support ∪ u.support.image (· - 1)).sort (· ≤ ·)).foldl (fun (x : ℂ × PauliStringInf) j =>
        if isInPlane (u j) != isInPlane (u (j + 1)) then
          let (p1, q1) := pauliStringMul x.2 (pauliSite j 3)
          let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
          (x.1 * Complex.I * p1 * p2, q2)
        else x) (1, u)).2 := by
      by_contra hne'; apply hus; simp only [conjDPauli]; exact Finsupp.single_eq_of_ne hne'
    exact hs1 s (by simp [hsr]) k hk
  -- Break q into its support terms
  have hex : ∃ p ∈ q.support, heisenbergUbhInf b h (Finsupp.single p 1) r ≠ 0 := by
    by_contra hno; push Not at hno; apply hne
    have hlin : heisenbergUbhInf b h q = ∑ p ∈ q.support, q p • heisenbergUbhInf b h (Finsupp.single p 1) := by
      have hadd : ∀ X Y, heisenbergUbhInf b h (X + Y) = heisenbergUbhInf b h X + heisenbergUbhInf b h Y := by
        intro X Y; simp only [heisenbergUbhInf]
        have h1 : (X + Y).sum (fun p a => a • applySiteChannel (conjKbSite b) p) =
            X.sum (fun p a => a • applySiteChannel (conjKbSite b) p) +
            Y.sum (fun p a => a • applySiteChannel (conjKbSite b) p) :=
          Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
        rw [h1]
        have h2 : ∀ (A B : LocalOpInf), (A + B).sum (fun p a => a • conjDPauli p) =
            A.sum (fun p a => a • conjDPauli p) + B.sum (fun p a => a • conjDPauli p) :=
          fun A B => Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
        rw [h2]
        exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
      have hsm : ∀ (c : ℂ) X, heisenbergUbhInf b h (c • X) = c • heisenbergUbhInf b h X := by
        have hstep : ∀ (f : PauliStringInf → LocalOpInf) (c : ℂ) (A : LocalOpInf),
            (c • A).sum (fun p a => a • f p) = c • A.sum (fun p a => a • f p) := by
          intro f c A
          rw [Finsupp.sum_smul_index' (by intro _; exact zero_smul _ _),
              Finsupp.sum, Finsupp.sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun p _ => by simp only [smul_eq_mul, smul_smul]
        intro c X; simp only [heisenbergUbhInf, hstep]
      have hq_eq : q = ∑ p ∈ q.support, Finsupp.single p (q p) := (Finsupp.sum_single q).symm
      conv_lhs => rw [hq_eq]
      induction q.support using Finset.cons_induction with
      | empty => simp [heisenbergUbhInf]
      | cons p s hp ih =>
        rw [Finset.sum_cons, Finset.sum_cons, hadd, ih,
            show Finsupp.single p (q p) = q p • Finsupp.single p 1 by simp, hsm]
    rw [hlin, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun p hp => by simp [hno p hp]
  obtain ⟨p, hp, hpr⟩ := hex
  by_cases hpn : p.support.Nonempty
  · set a := p.support.min' hpn
    set c := p.support.max' hpn
    have hps : SupportInInterval (Finsupp.single p 1) a c := fun t ht m hm => by
      simp at ht; subst ht
      exact ⟨Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hm),
             Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hm)⟩
    have hsupp := hsupp_fh (a - 1) (c + 1) _ (hsupp_d a c _ (hsupp_kb a c _ hps))
    have hca := hW p hp
    simp only [pauliRange, dite_eq_left hpn] at hca
    by_cases hrn : r.support.Nonempty
    · have hmin_b : a - 1 ≤ r.support.min' hrn :=
        (hsupp r (Finsupp.mem_support_iff.mpr hpr) _ (Finsupp.mem_support_iff.mp (Finset.min'_mem r.support hrn))).1
      have hmax_b : r.support.max' hrn ≤ c + 1 :=
        (hsupp r (Finsupp.mem_support_iff.mpr hpr) _ (Finsupp.mem_support_iff.mp (Finset.max'_mem r.support hrn))).2
      simp only [pauliRange, dite_eq_left hrn]; omega
    · rw [pauliRange_eq_zero_of_not_nonempty hrn]; omega
  · have hp0 : p = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hpn)
    subst hp0
    have : heisenbergUbhInf b h (Finsupp.single 0 1) = Finsupp.single 0 1 := by
      simp [heisenbergUbhInf, applySiteChannel, conjDPauli]
    rw [this] at hpr
    have hr0 : r = 0 := by by_contra hne'; exact hpr (Finsupp.single_eq_of_ne hne')
    subst hr0; simp [pauliRange]

lemma transInvRingOp_eq_sum_norm (L : ℕ) (hL : 0 < L) {W : ℕ} (hLW : 2 * W + 3 ≤ L)
    (A : LocalOpInf) (hA : ∀ r ∈ A.support, pauliRange r ≤ W + 2) :
    transInvRingOp L A =
      ∑ p ∈ A.support.image normPauli,
        transInvCoeff A p • ∑ x : Fin L, embedPauliRing L (shiftPauli (x.val : ℤ) p) := by
  have hshift_sum : ∀ (r : PauliStringInf), pauliRange r ≤ W + 2 →
      ∑ x : Fin L, (shiftOp L) ^ x.val * embedPauliRing L r * ((shiftOp L) ^ x.val)ᴴ =
        ∑ x : Fin L, embedPauliRing L (shiftPauli (x.val : ℤ) (normPauli r)) := by
    intro r hr
    by_cases hrn : r.support.Nonempty
    · let m := r.support.min' hrn
      let e : Fin L ≃ Fin L :=
        Equiv.ofBijective
          (fun x => embedSite L hL ((x.val : ℤ) + m))
          (Finite.injective_iff_bijective.mp fun a b hab => by
            rw [embedSite_eq_iff] at hab
            have hdvd : (L : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) := by
              apply Int.dvd_of_emod_eq_zero
              have h1 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hab
              convert h1 using 1; ring_nf
            obtain ⟨k, hk⟩ := hdvd
            have hk0 : k = 0 := by nlinarith [a.isLt, b.isLt]
            rw [hk0, mul_zero] at hk
            ext; omega)
      refine Fintype.sum_equiv e _ _ fun x => ?_
      rw [embedPauliRing_shiftPauli_eq_norm L hL (by omega : W + 2 < L) r hr x]
      have he_val : ((e x).val : ℤ) = ((x.val : ℤ) + m).emod (L : ℤ) := by
        simp only [e, Equiv.ofBijective_apply, embedSite]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      simp only [dite_eq_left hrn]
      rw [he_val]
    · have h0 : r = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hrn)
      subst h0
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [shiftOp_pow_conj_embedPauliRing L hL x.val (by omega : W + 2 < L) 0 hr, normPauli_zero]
  have h1 : transInvRingOp L A =
      ∑ r ∈ A.support, A r • ∑ x : Fin L, embedPauliRing L (shiftPauli (x.val : ℤ) (normPauli r)) := by
    rw [transInvRingOp]
    simp_rw [embedLocalRing, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp_rw [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
    rw [hshift_sum r (hA r hr)]
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := normPauli) (t := A.support.image normPauli)
        (fun r hr => Finset.mem_image_of_mem _ hr)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hcongr : ∑ r ∈ A.support.filter (fun r => normPauli r = p),
        A r • ∑ x : Fin L, embedPauliRing L (shiftPauli (x.val : ℤ) (normPauli r)) =
      (∑ r ∈ A.support.filter (fun r => normPauli r = p), A r) •
        ∑ x : Fin L, embedPauliRing L (shiftPauli (x.val : ℤ) p) := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
  rw [hcongr]
  congr 1
  obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hp
  by_cases hp0 : normPauli r0 = 0
  · rw [hp0, transInvCoeff_zero_eq]
    have h0r : r0 = 0 := (normPauli_eq_zero_iff r0).mp hp0
    subst h0r
    rw [Finset.sum_eq_single (0 : PauliStringInf)]
    · intro r hr hne
      have := (Finset.mem_filter.mp hr).2
      exact absurd ((normPauli_eq_zero_iff r).mp this) hne
    · intro habs
      exfalso
      apply habs
      rw [Finset.mem_filter]
      exact ⟨hr0, normPauli_zero⟩
  · rw [transInvCoeff_apply_eq_sum A (normPauli r0) hp0, normPauli_idem]


end FiniteRingEmbed
end StrongETHCircuits.NoLocalCons
