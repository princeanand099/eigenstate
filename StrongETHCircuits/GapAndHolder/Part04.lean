import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import StrongETHCircuits.GapAndHolder.Part03

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
local instance : IsDomain (ZMod 2) := NoZeroDivisors.to_isDomain _
/-- `conjDPauli` preserves `localMul`. -/
lemma conjDPauli_map_mul_single (p q : PauliStringInf) :
    localMul (conjDPauli p) (conjDPauli q) =
      (pauliStringMul p q).1 • conjDPauli (pauliStringMul p q).2 := by
  let bondOp (j : ℤ) (A : LocalOpInf) : LocalOpInf :=
    let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let zz := localMul (Finsupp.single (pauliSite j 3) 1)
                       (Finsupp.single (pauliSite (j + 1) 3) 1)
    let U := s • (Finsupp.single 0 1 - Complex.I • zz)
    let Ustar := s • (Finsupp.single 0 1 + Complex.I • zz)
    localMul U (localMul A Ustar)
  have hbond_mul : ∀ (j : ℤ) (X Y : LocalOpInf),
      bondOp j (localMul X Y) = localMul (bondOp j X) (bondOp j Y) := by
    intro j X Y
    dsimp only [bondOp]
    set s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    set zz := localMul (Finsupp.single (pauliSite j 3) 1)
                       (Finsupp.single (pauliSite (j + 1) 3) 1)
    set U := s • (Finsupp.single 0 1 - Complex.I • zz)
    set Ustar := s • (Finsupp.single 0 1 + Complex.I • zz)
    have hzz_sq : localMul zz zz = Finsupp.single 0 1 := by
      have hcomm := localMul_pauliSite_comm_ne (show j ≠ j + 1 by omega) 3 3 1 1
      calc localMul zz zz
          = localMul (Finsupp.single (pauliSite j 3) 1)
              (localMul (Finsupp.single (pauliSite (j + 1) 3) 1)
                (localMul (Finsupp.single (pauliSite j 3) 1)
                  (Finsupp.single (pauliSite (j + 1) 3) 1))) := localMul_assoc _ _ _
        _ = localMul (Finsupp.single (pauliSite j 3) 1)
              (localMul (Finsupp.single (pauliSite j 3) 1)
                (localMul (Finsupp.single (pauliSite (j + 1) 3) 1)
                  (Finsupp.single (pauliSite (j + 1) 3) 1))) := by
            congr 1; rw [← localMul_assoc, ← hcomm, localMul_assoc]
        _ = localMul (Finsupp.single 0 1) (Finsupp.single 0 1) := by
            rw [← localMul_assoc, localMul_pauliSite, localMul_pauliSite]
            have h33 : pauliMulIdx 3 3 = 0 := rfl
            have hp33 : pauliMulPhase 3 3 = 1 := rfl
            simp [h33, hp33, pauliSite_zero]
        _ = Finsupp.single 0 1 := localMul_one_left _
    have hs_sq : s * s = (1 / 2 : ℂ) := by
      have hreal : ((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ)) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [s]; rw [← Complex.ofReal_mul, hreal]; norm_num
    have hUstar_U : localMul Ustar U = Finsupp.single 0 1 := by
      calc localMul Ustar U
          = (s * s) • localMul (Finsupp.single 0 1 + Complex.I • zz)
              (Finsupp.single 0 1 - Complex.I • zz) := by
            rw [localMul_smul_left, localMul_smul_right, smul_smul]
        _ = (1 / 2 : ℂ) • (Finsupp.single 0 1 + Finsupp.single 0 1) := by
            rw [hs_sq, localMul_add_left, localMul_sub_right, localMul_sub_right,
                localMul_one_left, localMul_one_left, localMul_smul_left,
                localMul_one_right, localMul_smul_left,
                localMul_smul_right, smul_smul, hzz_sq, Complex.I_mul_I]
            congr 1; simp only [neg_smul, one_smul, sub_neg_eq_add]; abel
        _ = Finsupp.single 0 1 := by
            rw [← Finsupp.single_add, Finsupp.smul_single, smul_eq_mul]
            congr 1; norm_num
    calc localMul U (localMul (localMul X Y) Ustar)
        = localMul U (localMul X (localMul (Finsupp.single 0 1) (localMul Y Ustar))) := by
          rw [localMul_one_left, localMul_assoc]
      _ = localMul U (localMul X (localMul (localMul Ustar U) (localMul Y Ustar))) := by
          rw [hUstar_U]
      _ = localMul (localMul U (localMul X Ustar)) (localMul U (localMul Y Ustar)) := by
          simp only [localMul_assoc]
  have hbond_smul : ∀ (j : ℤ) (c : ℂ) (X : LocalOpInf),
      bondOp j (c • X) = c • bondOp j X := fun j c X => by
    simp only [bondOp, localMul_smul_left, localMul_smul_right, smul_smul]
    congr 1; ring
  have hfold_eq : ∀ (r : PauliStringInf) (S : Finset ℤ),
      r.support ∪ r.support.image (· - 1) ⊆ S →
      conjDPauli r = (S.sort (· ≤ ·)).foldl (fun A j => bondOp j A) (Finsupp.single r 1) := by
    intro r S hrS
    have hbond_step : ∀ (j : ℤ) (ph : ℂ) (acc : PauliStringInf),
        (∀ m, isInPlane (acc m) = isInPlane (r m)) →
        bondOp j (Finsupp.single acc ph) =
        Finsupp.single
          (if isInPlane (r j) != isInPlane (r (j + 1)) then
            (pauliStringMul (pauliStringMul acc (pauliSite j 3)).2 (pauliSite (j + 1) 3)).2
           else acc)
          (if isInPlane (r j) != isInPlane (r (j + 1)) then
            ph * Complex.I * (pauliStringMul acc (pauliSite j 3)).1 *
              (pauliStringMul (pauliStringMul acc (pauliSite j 3)).2 (pauliSite (j + 1) 3)).1
           else ph) := by
      intro j ph acc hplane
      have h1 := conjDPauli_foldl_eq_conjBond r [j] ph acc hplane
      simp only [List.foldl_cons, List.foldl_nil] at h1
      by_cases hb : (isInPlane (r j) != isInPlane (r (j + 1))) = true
      · simp only [hb, ↓reduceIte] at h1 ⊢; exact h1.symm
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact h1.symm
    have hfilter_eq : ∀ (L : List ℤ) (ph : ℂ) (acc : PauliStringInf),
        (∀ m, isInPlane (acc m) = isInPlane (r m)) →
        (L.filter (fun j => isInPlane (r j) != isInPlane (r (j + 1)))).foldl (fun A j => bondOp j A) (Finsupp.single acc ph) =
        L.foldl (fun A j => bondOp j A) (Finsupp.single acc ph) := by
      intro L
      induction L with
      | nil => intro ph acc _; rfl
      | cons j t ih =>
        intro ph acc hplane
        by_cases hb : (isInPlane (r j) != isInPlane (r (j + 1))) = true
        · simp only [List.filter_cons, hb, ↓reduceIte, List.foldl_cons]
          rw [hbond_step j ph acc hplane]
          simp only [hb, ↓reduceIte]
          apply ih
          intro m
          rw [pauliStringMul_pauliSite_z_inPlane, pauliStringMul_pauliSite_z_inPlane, hplane m]
        · simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
          rw [hbond_step j ph acc hplane]
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          exact ih ph acc hplane
    unfold conjDPauli
    have h1 := conjDPauli_foldl_eq_conjBond r ((r.support ∪ r.support.image (· - 1)).sort (· ≤ ·))
      1 r (fun _ => rfl)
    dsimp only at h1 ⊢
    rw [h1, ← hfilter_eq ((r.support ∪ r.support.image (· - 1)).sort (· ≤ ·)) 1 r (fun _ => rfl),
        ← hfilter_eq (S.sort (· ≤ ·)) 1 r (fun _ => rfl)]
    congr 1
    set B := r.support ∪ r.support.image (· - 1)
    set pred : ℤ → Bool := fun j => isInPlane (r j) != isInPlane (r (j + 1))
    have hnd1 : ((B.sort (· ≤ ·)).filter pred).Nodup := (Finset.sort_nodup B (· ≤ ·)).filter _
    have hnd2 : ((S.sort (· ≤ ·)).filter pred).Nodup := (Finset.sort_nodup S (· ≤ ·)).filter _
    have hs1 : ((B.sort (· ≤ ·)).filter pred).Pairwise (· ≤ ·) := (Finset.pairwise_sort B (· ≤ ·)).filter _
    have hs2 : ((S.sort (· ≤ ·)).filter pred).Pairwise (· ≤ ·) := (Finset.pairwise_sort S (· ≤ ·)).filter _
    refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2) hs1 hs2 ?_
    rw [List.perm_iff_count]
    intro j
    by_cases hjp : pred j = true
    · have hjB : j ∈ B := by
        by_contra hnot
        have hj0 : r j = 0 := Finsupp.notMem_support_iff.mp (fun h => hnot (Finset.mem_union_left _ h))
        have hj1 : r (j + 1) = 0 := Finsupp.notMem_support_iff.mp
          (fun h => hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + 1, h, by omega⟩)))
        simp [pred, hj0, hj1] at hjp
      have hjS : j ∈ S := hrS hjB
      rw [List.count_eq_one_of_mem hnd1 (by simp [List.mem_filter, Finset.mem_sort, hjB, hjp]),
          List.count_eq_one_of_mem hnd2 (by simp [List.mem_filter, Finset.mem_sort, hjS, hjp])]
    · rw [List.count_eq_zero.mpr (by simp [List.mem_filter, hjp]),
          List.count_eq_zero.mpr (by simp [List.mem_filter, hjp])]
  let S := (p.support ∪ p.support.image (· - 1)) ∪
           (q.support ∪ q.support.image (· - 1)) ∪
           ((pauliStringMul p q).2.support ∪ (pauliStringMul p q).2.support.image (· - 1))
  rw [hfold_eq p S (Finset.subset_union_left.trans Finset.subset_union_left),
      hfold_eq q S (Finset.subset_union_right.trans Finset.subset_union_left),
      hfold_eq (pauliStringMul p q).2 S Finset.subset_union_right]
  have hfold_mul : ∀ (L : List ℤ) (X Y : LocalOpInf),
      localMul (L.foldl (fun A j => bondOp j A) X) (L.foldl (fun A j => bondOp j A) Y) =
      L.foldl (fun A j => bondOp j A) (localMul X Y) := by
    intro L
    induction L with
    | nil => intro X Y; rfl
    | cons j t ih => intro X Y; simp only [List.foldl_cons]; rw [ih, hbond_mul]
  rw [hfold_mul]
  have hfold_smul : ∀ (L : List ℤ) (c : ℂ) (X : LocalOpInf),
      L.foldl (fun A j => bondOp j A) (c • X) = c • L.foldl (fun A j => bondOp j A) X := by
    intro L
    induction L with
    | nil => intro c X; rfl
    | cons j t ih => intro c X; simp only [List.foldl_cons]; rw [hbond_smul, ih]
  rw [localMul_single, one_mul, one_mul,
      show Finsupp.single (pauliStringMul p q).2 (pauliStringMul p q).1 =
        (pauliStringMul p q).1 • Finsupp.single (pauliStringMul p q).2 1 by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      hfold_smul]

/-- `tauUhInf h` preserves `localMul`. -/
lemma tauUhInf_map_mul (h : ℝ) (X Y : LocalOpInf) :
    tauUhInf h (localMul X Y) = localMul (tauUhInf h X) (tauUhInf h Y) := by
  have hsingle : ∀ p q : PauliStringInf,
      tauUhInf h (localMul (Finsupp.single p 1) (Finsupp.single q 1)) =
      localMul (tauUhInf h (Finsupp.single p 1)) (tauUhInf h (Finsupp.single q 1)) := by
    intro p q
    rw [localMul_single, one_mul, one_mul,
        show Finsupp.single (pauliStringMul p q).2 (pauliStringMul p q).1 =
          (pauliStringMul p q).1 • Finsupp.single (pauliStringMul p q).2 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        tauUhInf_smul, tauUhInf_single_comp, tauUhInf_single_comp, tauUhInf_single_comp]
    have hK_mul := applySiteChannel_map_mul_single (conjKbSite (Real.pi / 4))
      (fun j => by simp [conjKbSite])
      (fun j a b => by
        have hcos : Real.cos (2 * (Real.pi / 4)) = 0 := by
          rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
        have hsin : Real.sin (2 * (Real.pi / 4)) = 1 := by
          rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
        fin_cases a <;> fin_cases b <;>
          simp [conjKbSite, hcos, hsin, pauliMulIdx, pauliMulPhase, localMul_pauliSite,
                pauliSite_zero, localMul_one_left, localMul_one_right,
                localMul_neg_left, localMul_neg_right, Finsupp.smul_single, smul_eq_mul])
      (fun j₁ j₂ a₁ a₂ hne => conjKbSite_pi_4_comm_ne hne a₁ a₂) p q
    obtain ⟨p1, ph1, _, hph1, heq_p1⟩ := applySiteChannel_conjKbSite_pi_4 p
    obtain ⟨q1, qh1, _, hqh1, heq_q1⟩ := applySiteChannel_conjKbSite_pi_4 q
    obtain ⟨r1, rh1, _, hrh1, heq_r1⟩ := applySiteChannel_conjKbSite_pi_4 (pauliStringMul p q).2
    rw [heq_p1, heq_q1, heq_r1] at hK_mul ⊢
    rw [localMul_single, Finsupp.smul_single, smul_eq_mul] at hK_mul
    have hnorm_fst : ∀ a b : PauliStringInf, ‖(pauliStringMul a b).1‖ = 1 := fun a b => by
      rw [pauliStringMul_fst_eq_prod a b Finset.Subset.rfl, norm_prod]
      refine Finset.prod_eq_one fun m _ => ?_
      have ha : a m = 0 ∨ a m = 1 ∨ a m = 2 ∨ a m = 3 := by omega
      have hb : b m = 0 ∨ b m = 1 ∨ b m = 2 ∨ b m = 3 := by omega
      rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
        simp [ha, hb, pauliMulPhase]
    have hr1_eq : r1 = (pauliStringMul p1 q1).2 := by
      by_contra hne
      have := congrArg (fun x : LocalOpInf => x r1) hK_mul
      rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same] at this
      have hn : ‖(pauliStringMul p q).1 * rh1‖ = 0 := by rw [← this, norm_zero]
      rw [norm_mul, hnorm_fst, hrh1, one_mul] at hn
      norm_num at hn
    have hph_eq : (pauliStringMul p q).1 * rh1 = ph1 * qh1 * (pauliStringMul p1 q1).1 := by
      have := congrArg (fun x : LocalOpInf => x r1) hK_mul
      rw [hr1_eq, Finsupp.single_eq_same, Finsupp.single_eq_same] at this
      exact this.symm
    rw [applyLinInf_single, applyLinInf_single, applyLinInf_single,
        applyLinInf_smul, applyLinInf_smul, applyLinInf_smul,
        smul_smul, localMul_smul_left, localMul_smul_right, smul_smul]
    have hD_mul := conjDPauli_map_mul_single p1 q1
    obtain ⟨p2, ph2, hph2, heq_p2, _⟩ := conjDPauli_toSymp p1
    obtain ⟨q2, qh2, hqh2, heq_q2, _⟩ := conjDPauli_toSymp q1
    obtain ⟨r2, rh2, hrh2, heq_r2, _⟩ := conjDPauli_toSymp r1
    rw [heq_p2, heq_q2, heq_r2, applyLinInf_single, applyLinInf_single, applyLinInf_single,
        smul_smul, localMul_smul_left, localMul_smul_right, smul_smul, smul_smul]
    have hF_mul := applySiteChannel_map_mul_single (conjFhSite h)
      (fun j => by simp [conjFhSite])
      (conjFhSite_mul h)
      (fun j₁ j₂ a₁ a₂ hne => conjFhSite_comm_ne h hne a₁ a₂) p2 q2
    rw [hF_mul, smul_smul]
    rw [hr1_eq] at heq_r2
    rw [heq_p2, heq_q2, heq_r2, localMul_single, Finsupp.smul_single, smul_eq_mul] at hD_mul
    have hr2_eq : r2 = (pauliStringMul p2 q2).2 := by
      by_contra hne
      have := congrArg (fun x : LocalOpInf => x r2) hD_mul
      rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same] at this
      have hn : ‖(pauliStringMul p1 q1).1 * rh2‖ = 0 := by rw [← this, norm_zero]
      rw [norm_mul, hnorm_fst, hrh2, one_mul] at hn
      norm_num at hn
    have hph2_eq : (pauliStringMul p1 q1).1 * rh2 = ph2 * qh2 * (pauliStringMul p2 q2).1 := by
      have := congrArg (fun x : LocalOpInf => x r2) hD_mul
      rw [hr2_eq, Finsupp.single_eq_same, Finsupp.single_eq_same] at this
      exact this.symm
    rw [hr2_eq]
    congr 1
    calc (pauliStringMul p q).1 * rh1 * rh2
        = ph1 * qh1 * ((pauliStringMul p1 q1).1 * rh2) := by rw [hph_eq]; ring
      _ = ph1 * qh1 * (ph2 * qh2 * (pauliStringMul p2 q2).1) := by rw [hph2_eq]
      _ = ph1 * qh1 * ph2 * qh2 * (pauliStringMul p2 q2).1 := by ring
  conv_lhs => rw [← Finsupp.sum_single X, ← Finsupp.sum_single Y]
  conv_rhs => rw [← Finsupp.sum_single X, ← Finsupp.sum_single Y]
  have hsum_tau : ∀ (S : Finset PauliStringInf) (g : PauliStringInf → LocalOpInf),
      tauUhInf h (∑ p ∈ S, g p) = ∑ p ∈ S, tauUhInf h (g p) := by
    intro S g; induction S using Finset.cons_induction with
    | empty => simp [tauUhInf_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, tauUhInf_add, ih]
  rw [Finsupp.sum, Finsupp.sum, localMul_sum_left, hsum_tau, hsum_tau, hsum_tau, localMul_sum_left]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [localMul_sum_right, hsum_tau, localMul_sum_right]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show Finsupp.single p (X p) = X p • Finsupp.single p 1 by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      show Finsupp.single q (Y q) = Y q • Finsupp.single q 1 by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      localMul_smul_left, localMul_smul_right, tauUhInf_smul, tauUhInf_smul,
      tauUhInf_smul, tauUhInf_smul, hsingle p q, localMul_smul_left, localMul_smul_right]

/-- Pullback of an `InfChainState` along `tauUhInf h`. -/
noncomputable def statePullbackTau (h : ℝ) (ω : InfChainState) : InfChainState where
  toFun :=
    { toFun := fun A => ω.toFun (tauUhInf h A)
      map_add' := fun X Y => by rw [tauUhInf_add, map_add]
      map_smul' := fun c X => by rw [tauUhInf_smul, map_smul]; rfl }
  map_one := by dsimp; rw [tauUhInf_one, ω.map_one]
  pos := fun A => by
    dsimp; rw [tauUhInf_map_mul, ← tauUhInf_map_star]
    exact ω.pos (tauUhInf h A)

/-- Single-step perturbation bound on a Pauli string `p`. -/
lemma state_norm_tau_step_diff_le (s : ℝ) (ω : InfChainState) (p : PauliStringInf) :
    ‖ω.toFun (tauUhInf (Real.pi / 4 + s) (Finsupp.single p 1) -
              tauUhInf (Real.pi / 4) (Finsupp.single p 1))‖ ≤
      2 * |s| * ((cliffStep (toSymp p)).1.support.card : ℝ) := by
  rw [tauUhInf_single_comp, tauUhInf_single_comp]
  obtain ⟨p1, ph1, hp1, hph1, heq1⟩ := applySiteChannel_conjKbSite_pi_4 p
  rw [heq1, applyLinInf_single, applyLinInf_smul, applyLinInf_smul]
  obtain ⟨p2, ph2, hph2, heq2, hs2⟩ := conjDPauli_toSymp p1
  rw [heq2, applyLinInf_single, applyLinInf_single,
      smul_smul, smul_smul, ← smul_sub, map_smul, smul_eq_mul,
      norm_mul, norm_mul, hph1, hph2, one_mul, one_mul]
  have hbound := (CStarNormLe_applySiteChannel_conjFhSite_diff s p2).state_norm_le ω
  have hcount : inPlaneCount p2 = (cliffStep (toSymp p)).1.support.card := by
    unfold inPlaneCount
    congr 2
    have hs1 : (toSymp p1).1 = (toSymp p).1 + (toSymp p).2 := by
      ext m
      simp only [toSymp_fst_apply, hp1 m, Finsupp.add_apply, toSymp_snd_apply]
      exact congrArg Prod.fst (conjKbSite_pi_4_symp (p m))
    rw [hs2, hs1]; rfl
  rwa [hcount] at hbound

/-- Forward telescoping bound for `tauUhInf (π/4 + s)^[t]` on a Pauli string `p`. -/
lemma state_norm_tau_iter_diff_le (s : ℝ) :
    ∀ (t : ℕ) (ω : InfChainState) (p : PauliStringInf),
      ‖ω.toFun ((tauUhInf (Real.pi / 4 + s))^[t] (Finsupp.single p 1) -
                (tauUhInf (Real.pi / 4))^[t] (Finsupp.single p 1))‖ ≤
        2 * |s| * ∑ k ∈ Finset.range t, ((cliffStep^[k + 1] (toSymp p)).1.support.card : ℝ)
  | 0, _, _ => by simp
  | t + 1, ω, p => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    obtain ⟨q, ph, hph, hq_eq, hq_symp⟩ := tauUhInf_pi_4_single p
    rw [hq_eq]
    have hsplit :
        (tauUhInf (Real.pi / 4 + s))^[t] (tauUhInf (Real.pi / 4 + s) (Finsupp.single p 1)) -
        (tauUhInf (Real.pi / 4))^[t] (Finsupp.single q ph) =
        (tauUhInf (Real.pi / 4 + s))^[t]
          (tauUhInf (Real.pi / 4 + s) (Finsupp.single p 1) -
           tauUhInf (Real.pi / 4) (Finsupp.single p 1)) +
        ((tauUhInf (Real.pi / 4 + s))^[t] (Finsupp.single q ph) -
         (tauUhInf (Real.pi / 4))^[t] (Finsupp.single q ph)) := by
      have hlin_iter : ∀ (n : ℕ) (X Y : LocalOpInf),
          (tauUhInf (Real.pi / 4 + s))^[n] (X - Y) =
          (tauUhInf (Real.pi / 4 + s))^[n] X - (tauUhInf (Real.pi / 4 + s))^[n] Y := by
        intro n; induction n with
        | zero => intro X Y; rfl
        | succ n ih => intro X Y; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
            Function.iterate_succ_apply, tauUhInf_sub, ih]
      rw [hlin_iter, hq_eq]; abel
    rw [hsplit, map_add]
    have hpull_iter : ∀ (n : ℕ) (ω' : InfChainState),
        ∃ ω'' : InfChainState, ∀ X, ω''.toFun X = ω'.toFun ((tauUhInf (Real.pi / 4 + s))^[n] X) := by
      intro n; induction n with
      | zero => intro ω'; exact ⟨ω', fun _ => rfl⟩
      | succ n ih =>
        intro ω'
        obtain ⟨ω1, hω1⟩ := ih ω'
        exact ⟨statePullbackTau (Real.pi / 4 + s) ω1, fun X => by
          change ω1.toFun (tauUhInf (Real.pi / 4 + s) X) = _
          rw [hω1, Function.iterate_succ_apply]⟩
    obtain ⟨ω_t, hω_t⟩ := hpull_iter t ω
    have h1 : ‖ω.toFun ((tauUhInf (Real.pi / 4 + s))^[t]
        (tauUhInf (Real.pi / 4 + s) (Finsupp.single p 1) -
         tauUhInf (Real.pi / 4) (Finsupp.single p 1)))‖ ≤
        2 * |s| * ((cliffStep (toSymp p)).1.support.card : ℝ) := by
      rw [← hω_t]; exact state_norm_tau_step_diff_le s ω_t p
    have h2 : ‖ω.toFun ((tauUhInf (Real.pi / 4 + s))^[t] (Finsupp.single q ph) -
        (tauUhInf (Real.pi / 4))^[t] (Finsupp.single q ph))‖ ≤
        2 * |s| * ∑ k ∈ Finset.range t, ((cliffStep^[k + 1] (toSymp q)).1.support.card : ℝ) := by
      have hsmul_eq : Finsupp.single q ph = ph • Finsupp.single q 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hlin_s : ∀ (h' : ℝ) (n : ℕ) (c : ℂ) (X : LocalOpInf),
          (tauUhInf h')^[n] (c • X) = c • (tauUhInf h')^[n] X := by
        intro h' n; induction n with
        | zero => intro c X; rfl
        | succ n ih => intro c X; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
            tauUhInf_smul, ih]
      rw [hsmul_eq, hlin_s, hlin_s, ← smul_sub, map_smul, smul_eq_mul, norm_mul, hph, one_mul]
      exact state_norm_tau_iter_diff_le s t ω q
    calc ‖ω.toFun _ + ω.toFun _‖
        ≤ ‖ω.toFun _‖ + ‖ω.toFun _‖ := norm_add_le _ _
      _ ≤ 2 * |s| * ((cliffStep (toSymp p)).1.support.card : ℝ) +
          2 * |s| * ∑ k ∈ Finset.range t, ((cliffStep^[k + 1] (toSymp q)).1.support.card : ℝ) :=
          add_le_add h1 h2
      _ = 2 * |s| * (((cliffStep (toSymp p)).1.support.card : ℝ) +
          ∑ k ∈ Finset.range t, ((cliffStep^[k + 1] (cliffStep (toSymp p))).1.support.card : ℝ)) := by
          rw [hq_symp]; ring
      _ = 2 * |s| * ∑ k ∈ Finset.range (t + 1), ((cliffStep^[k + 1] (toSymp p)).1.support.card : ℝ) := by
          congr 1
          rw [Finset.sum_range_succ']
          simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
          ring

/-! ## Section 5: Light-Cone Bounds, Shift/Tau Invariance, and Perturbation -/

/-- Support bound on `mulT`. -/
lemma mulT_apply (v : ℤ →₀ ZMod 2) (j : ℤ) :
    mulT v j = v (j - 1) + v j + v (j + 1) := by
  unfold mulT
  simp only [Finsupp.add_apply, shiftF2_apply]
  have h1 : j - (-1 : ℤ) = j + 1 := by ring
  rw [h1]
  abel

lemma mulT_eq_zero_of_outside (v : ℤ →₀ ZMod 2) (R : ℤ)
    (h : ∀ j : ℤ, |j| > R → v j = 0) (j : ℤ) (hj : |j| > R + 1) :
    mulT v j = 0 := by
  rw [mulT_apply]
  have h1 : |j - 1| > R := by
    have := abs_sub_abs_le_abs_sub j 1
    simp only [abs_one] at this
    linarith
  have h0 : |j| > R := by linarith
  have h2 : |j + 1| > R := by
    have := abs_sub_abs_le_abs_sub j (-1)
    simp only [sub_neg_eq_add, abs_neg, abs_one] at this
    linarith
  rw [h _ h1, h _ h0, h _ h2, add_zero, add_zero]

/-- Cardinality of `v.support` when supported in `[-R, R]`. -/
lemma card_support_le_Icc (v : ℤ →₀ ZMod 2) (R : ℕ)
    (h : ∀ j : ℤ, |j| > (R : ℤ) → v j = 0) :
    v.support.card ≤ 2 * R + 1 := by
  have hsub : v.support ⊆ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
    intro j hj
    rw [Finsupp.mem_support_iff] at hj
    rw [Finset.mem_Icc]
    by_contra hnot
    apply hj
    apply h
    rw [gt_iff_lt, lt_abs]
    by_contra hle
    push Not at hle
    exact hnot ⟨by linarith [hle.2], hle.1⟩
  calc v.support.card ≤ (Finset.Icc (-(R : ℤ)) (R : ℤ)).card := Finset.card_le_card hsub
    _ = 2 * R + 1 := by simp [Int.card_Icc]; omega

/-- Forward light-cone bound and leading edge for `cliffStep^[k]` on `(δ_0, 0)` and `(0, δ_0)`. -/
lemma cliffStep_iter_light_cone_X0 :
    ∀ k : ℕ,
      (k ≥ 1 → ∀ j : ℤ, |j| > (k : ℤ) - 1 → (cliffStep^[k] (Finsupp.single 0 1, 0)).1 j = 0) ∧
      (∀ j : ℤ, |j| > (k : ℤ) → (cliffStep^[k] (Finsupp.single 0 1, 0)).2 j = 0) ∧
      (k ≥ 1 → (cliffStep^[k] (Finsupp.single 0 1, 0)).2 (k : ℤ) = 1)
  | 0 => ⟨by omega, by intro j _; simp, by omega⟩
  | 1 => by
    refine ⟨?_, ?_, ?_⟩
    · intro _ j hj
      simp only [Function.iterate_one, cliffStep, add_zero]
      have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
      exact Finsupp.single_eq_of_ne hj0
    · intro j hj
      simp only [Function.iterate_one, cliffStep, add_zero, mulT_zero, mulT_apply]
      have h1 : j - 1 ≠ 0 := by intro h; rw [show j = 1 by omega] at hj; norm_num at hj
      have h2 : j + 1 ≠ 0 := by intro h; rw [show j = -1 by omega] at hj; norm_num at hj
      have h3 : j ≠ 0 := by intro h; subst h; norm_num at hj
      simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3]
    · intro _
      simp [cliffStep, mulT_apply]
  | k + 2 => by
    obtain ⟨hu, hv, hlead⟩ := cliffStep_iter_light_cone_X0 (k + 1)
    set u := (cliffStep^[k + 1] (Finsupp.single 0 1, 0)).1
    set v := (cliffStep^[k + 1] (Finsupp.single 0 1, 0)).2
    have hstep : cliffStep^[k + 2] (Finsupp.single 0 1, 0) = cliffStep (u, v) := by
      rw [Function.iterate_succ_apply']
    have hu' : ∀ j : ℤ, |j| > ((k + 2 : ℕ) : ℤ) - 1 → (u + v) j = 0 := by
      intro j hj
      rw [Finsupp.add_apply, hu (by omega) j (by push_cast at hj; omega),
          hv j (by push_cast at hj; omega), add_zero]
    have hv_eq : mulT u + (mulT v + v) = mulT (u + v) + v := by
      rw [mulT_add, add_assoc]
    have hv' : ∀ j : ℤ, |j| > ((k + 2 : ℕ) : ℤ) → (mulT (u + v) + v) j = 0 := by
      intro j hj
      rw [Finsupp.add_apply]
      have hmt := mulT_eq_zero_of_outside (u + v) ((k + 2 : ℕ) - 1) hu' j (by omega)
      have hv0 := hv j (by push_cast at hj; omega)
      rw [hmt, hv0, add_zero]
    have hlead' : (mulT (u + v) + v) ((k + 2 : ℕ) : ℤ) = 1 := by
      rw [Finsupp.add_apply, mulT_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply]
      have h1 : u ((k + 2 : ℕ) - 1) = 0 := hu (by omega) _ (by rw [abs_of_nonneg (by omega)]; push_cast; omega)
      have h2 : u ((k + 2 : ℕ) : ℤ) = 0 := hu (by omega) _ (by rw [abs_of_nonneg (by omega)]; push_cast; omega)
      have h3 : u ((k + 2 : ℕ) + 1) = 0 := hu (by omega) _ (by rw [abs_of_nonneg (by omega)]; push_cast; omega)
      have h4 : v ((k + 2 : ℕ) : ℤ) = 0 := hv _ (by rw [abs_of_nonneg (by omega)]; push_cast; omega)
      have h5 : v ((k + 2 : ℕ) + 1) = 0 := hv _ (by rw [abs_of_nonneg (by omega)]; push_cast; omega)
      have h6 : v ((k + 2 : ℕ) - 1) = 1 := by
        have := hlead (by omega)
        rwa [show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by push_cast; omega]
      rw [h1, h2, h3, h4, h5, h6]; decide
    refine ⟨?_, ?_, ?_⟩
    · intro _ j hj; rw [hstep]; exact hu' j hj
    · intro j hj; rw [hstep]; dsimp only [cliffStep]; rw [hv_eq]; exact hv' j hj
    · intro _; rw [hstep]; dsimp only [cliffStep]; rw [hv_eq]; exact hlead'

lemma cliffStep_iter_light_cone_Z0 :
    ∀ k : ℕ,
      (∀ j : ℤ, |j| > (k : ℤ) - 1 → (cliffStep^[k] (0, Finsupp.single 0 1)).1 j = 0) ∧
      (∀ j : ℤ, |j| > (k : ℤ) → (cliffStep^[k] (0, Finsupp.single 0 1)).2 j = 0)
  | 0 => ⟨by intro j _; simp, by
      intro j hj
      have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
      simp [Finsupp.single_eq_of_ne hj0]⟩
  | k + 1 => by
    obtain ⟨hu, hv⟩ := cliffStep_iter_light_cone_Z0 k
    set u := (cliffStep^[k] (0, Finsupp.single 0 1)).1
    set v := (cliffStep^[k] (0, Finsupp.single 0 1)).2
    have hstep : cliffStep^[k + 1] (0, Finsupp.single 0 1) = cliffStep (u, v) := by
      rw [Function.iterate_succ_apply']
    have hu' : ∀ j : ℤ, |j| > ((k + 1 : ℕ) : ℤ) - 1 → (u + v) j = 0 := by
      intro j hj
      rw [Finsupp.add_apply]
      have hu0 : u j = 0 := hu j (by push_cast at hj; omega)
      have hv0 : v j = 0 := hv j (by push_cast at hj; omega)
      rw [hu0, hv0, add_zero]
    have hv_eq : mulT u + (mulT v + v) = mulT (u + v) + v := by
      rw [mulT_add, add_assoc]
    have hv' : ∀ j : ℤ, |j| > ((k + 1 : ℕ) : ℤ) → (mulT (u + v) + v) j = 0 := by
      intro j hj
      rw [Finsupp.add_apply]
      have hmt := mulT_eq_zero_of_outside (u + v) ((k + 1 : ℕ) - 1) hu' j (by omega)
      have hv0 : v j = 0 := hv j (by push_cast at hj; omega)
      rw [hmt, hv0, add_zero]
    exact ⟨fun j hj => by rw [hstep]; exact hu' j hj,
           fun j hj => by rw [hstep]; dsimp only [cliffStep]; rw [hv_eq]; exact hv' j hj⟩

/-- Backward light-cone bound for `cliffStepInv^[k]` on `(δ_0, 0)` and `(0, δ_0)`. -/
lemma cliffStepInv_iter_light_cone_Z0 :
    ∀ k : ℕ,
      (∀ j : ℤ, |j| > (k : ℤ) - 1 → (cliffStepInv^[k] (0, Finsupp.single 0 1)).1 j = 0) ∧
      (∀ j : ℤ, |j| > (k : ℤ) → (cliffStepInv^[k] (0, Finsupp.single 0 1)).2 j = 0)
  | 0 => ⟨by intro j _; simp, by
      intro j hj
      have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
      simp [Finsupp.single_eq_of_ne hj0]⟩
  | 1 => ⟨by
      intro j hj
      simp only [Function.iterate_one, cliffStepInv, mulT_zero, add_zero, zero_add]
      have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
      exact Finsupp.single_eq_of_ne hj0,
    by
      intro j hj
      simp only [Function.iterate_one, cliffStepInv, mulT_zero, zero_add]
      have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
      exact Finsupp.single_eq_of_ne hj0⟩
  | k + 2 => by
    obtain ⟨hu, hv⟩ := cliffStepInv_iter_light_cone_Z0 (k + 1)
    set u := (cliffStepInv^[k + 1] (0, Finsupp.single 0 1)).1
    set v := (cliffStepInv^[k + 1] (0, Finsupp.single 0 1)).2
    have hstep : cliffStepInv^[k + 2] (0, Finsupp.single 0 1) = cliffStepInv (u, v) := by
      rw [Function.iterate_succ_apply']
    have hv' : ∀ j : ℤ, |j| > ((k + 2 : ℕ) : ℤ) → (mulT u + v) j = 0 := by
      intro j hj
      rw [Finsupp.add_apply]
      have hmt := mulT_eq_zero_of_outside u k (fun i hi => hu i (by push_cast; omega)) j
        (by push_cast at hj; omega)
      have hv0 := hv j (by push_cast at hj; omega)
      rw [hmt, hv0, add_zero]
    have hu' : ∀ j : ℤ, |j| > ((k + 2 : ℕ) : ℤ) - 1 → (mulT u + u + v) j = 0 := by
      intro j hj
      rw [add_right_comm, Finsupp.add_apply]
      have hmt := mulT_eq_zero_of_outside u k (fun i hi => hu i (by push_cast; omega)) j
        (by push_cast at hj; omega)
      have hu0 := hu j (by push_cast at hj; omega)
      have hv0 := hv j (by push_cast at hj; omega)
      rw [Finsupp.add_apply, hmt, hv0, hu0, add_zero, add_zero]
    exact ⟨fun j hj => by rw [hstep]; dsimp only [cliffStepInv]; exact hu' j hj,
           fun j hj => by rw [hstep]; dsimp only [cliffStepInv]; exact hv' j hj⟩

lemma cliffStepInv_iter_light_cone_X0 :
    ∀ k : ℕ,
      (∀ j : ℤ, |j| > (k : ℤ) → (cliffStepInv^[k] (Finsupp.single 0 1, 0)).1 j = 0) ∧
      (∀ j : ℤ, |j| > (k : ℤ) + 1 → (cliffStepInv^[k] (Finsupp.single 0 1, 0)).2 j = 0)
  | 0 => ⟨by
      intro j hj
      have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
      simp [Finsupp.single_eq_of_ne hj0],
    by intro j _; simp⟩
  | k + 1 => by
    obtain ⟨hu, hv⟩ := cliffStepInv_iter_light_cone_X0 k
    set u := (cliffStepInv^[k] (Finsupp.single 0 1, 0)).1
    set v := (cliffStepInv^[k] (Finsupp.single 0 1, 0)).2
    have hstep : cliffStepInv^[k + 1] (Finsupp.single 0 1, 0) = cliffStepInv (u, v) := by
      rw [Function.iterate_succ_apply']
    have hv' : ∀ j : ℤ, |j| > ((k + 1 : ℕ) : ℤ) + 1 → (mulT u + v) j = 0 := by
      intro j hj
      rw [Finsupp.add_apply]
      have hmt := mulT_eq_zero_of_outside u k hu j (by push_cast at hj; omega)
      have hv0 := hv j (by push_cast at hj; omega)
      rw [hmt, hv0, add_zero]
    have hu' : ∀ j : ℤ, |j| > ((k + 1 : ℕ) : ℤ) → (mulT u + u + v) j = 0 := by
      intro j hj
      rw [add_right_comm, Finsupp.add_apply, Finsupp.add_apply]
      have hmt := mulT_eq_zero_of_outside u k hu j (by push_cast at hj; omega)
      have hv0 := hv j (by push_cast at hj; omega)
      have hu0 := hu j (by push_cast at hj; omega)
      rw [hmt, hv0, hu0, add_zero, add_zero]
    exact ⟨fun j hj => by rw [hstep]; dsimp only [cliffStepInv]; exact hu' j hj,
           fun j hj => by rw [hstep]; dsimp only [cliffStepInv]; exact hv' j hj⟩

/-- Sum of `|supp((cliffStep^[k+1] (toSymp X_0)).1)|` for `k < t` is at most `t^2`. -/
lemma sum_light_cone_X0_fwd (t : ℕ) :
    ∑ k ∈ Finset.range t, ((cliffStep^[k + 1] (toSymp (pauliSite 0 1))).1.support.card : ℝ) ≤
      (t : ℝ) ^ 2 := by
  have hnat : ∑ k ∈ Finset.range t, (cliffStep^[k + 1] (toSymp (pauliSite 0 1))).1.support.card ≤ t ^ 2 := by
    calc ∑ k ∈ Finset.range t, (cliffStep^[k + 1] (toSymp (pauliSite 0 1))).1.support.card
        ≤ ∑ k ∈ Finset.range t, (2 * k + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [toSymp_pauliSite]
          simp only [pauliXBit, pauliZBit, Finsupp.single_zero]
          exact card_support_le_Icc _ k (by
            have h := (cliffStep_iter_light_cone_X0 (k + 1)).1 (by omega)
            intro j hj; exact h j (by push_cast at hj ⊢; omega))
      _ = t ^ 2 := by
          induction t with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  exact_mod_cast hnat

lemma sum_light_cone_Z0_fwd (t : ℕ) :
    ∑ k ∈ Finset.range t, ((cliffStep^[k + 1] (toSymp (pauliSite 0 3))).1.support.card : ℝ) ≤
      (t : ℝ) ^ 2 := by
  have hnat : ∑ k ∈ Finset.range t, (cliffStep^[k + 1] (toSymp (pauliSite 0 3))).1.support.card ≤ t ^ 2 := by
    calc ∑ k ∈ Finset.range t, (cliffStep^[k + 1] (toSymp (pauliSite 0 3))).1.support.card
        ≤ ∑ k ∈ Finset.range t, (2 * k + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [toSymp_pauliSite]
          simp only [pauliXBit, pauliZBit, Finsupp.single_zero]
          exact card_support_le_Icc _ k (by
            have h := (cliffStep_iter_light_cone_Z0 (k + 1)).1
            intro j hj; exact h j (by push_cast at hj ⊢; omega))
      _ = t ^ 2 := by
          induction t with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  exact_mod_cast hnat

/-- For negative even time `-t`, `∑_{k=0}^{t-1} |supp((cliffStepInv^[k] (toSymp P)).1)| ≤ t^2`
    for `P ∈ {X_0, Z_0}`. -/
lemma sum_light_cone_Z0_bwd (t : ℕ) :
    ∑ k ∈ Finset.range t, ((cliffStepInv^[k] (toSymp (pauliSite 0 3))).1.support.card : ℝ) ≤
      (t : ℝ) ^ 2 := by
  have hnat : ∑ k ∈ Finset.range t, (cliffStepInv^[k] (toSymp (pauliSite 0 3))).1.support.card ≤ t ^ 2 := by
    calc ∑ k ∈ Finset.range t, (cliffStepInv^[k] (toSymp (pauliSite 0 3))).1.support.card
        ≤ ∑ k ∈ Finset.range t, (2 * k + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [toSymp_pauliSite]
          simp only [pauliXBit, pauliZBit, Finsupp.single_zero]
          cases k with
          | zero =>
            simp only [Function.iterate_zero, id_eq, Finsupp.support_zero, Finset.card_empty]
            omega
          | succ k =>
            exact le_trans (card_support_le_Icc _ k (by
              have h := (cliffStepInv_iter_light_cone_Z0 (k + 1)).1
              intro j hj; exact h j (by push_cast at hj ⊢; linarith))) (by omega)
      _ = t ^ 2 := by
          induction t with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  exact_mod_cast hnat

lemma sum_light_cone_X0_bwd (t : ℕ) :
    ∑ k ∈ Finset.range t, ((cliffStepInv^[k] (toSymp (pauliSite 0 1))).1.support.card : ℝ) ≤
      (t : ℝ) ^ 2 := by
  have hnat : ∑ k ∈ Finset.range t, (cliffStepInv^[k] (toSymp (pauliSite 0 1))).1.support.card ≤ t ^ 2 := by
    calc ∑ k ∈ Finset.range t, (cliffStepInv^[k] (toSymp (pauliSite 0 1))).1.support.card
        ≤ ∑ k ∈ Finset.range t, (2 * k + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [toSymp_pauliSite]
          simp only [pauliXBit, pauliZBit, Finsupp.single_zero]
          exact card_support_le_Icc _ k (by
            have h := (cliffStepInv_iter_light_cone_X0 k).1
            exact h)
      _ = t ^ 2 := by
          induction t with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  exact_mod_cast hnat

/-- Iterated `tauUhInf (π/4)` on a single Pauli string produces a single Hermitian Pauli string. -/
lemma tauUhInf_pi_4_iter_single (t : ℕ) (p : PauliStringInf) :
    ∃ (q : PauliStringInf) (ph : ℂ),
      ‖ph‖ = 1 ∧
      (tauUhInf (Real.pi / 4))^[t] (Finsupp.single p 1) = Finsupp.single q ph ∧
      toSymp q = cliffStep^[t] (toSymp p) := by
  induction t with
  | zero => exact ⟨p, 1, by norm_num, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨q, ph, hph, heq, hsymp⟩ := ih
    rw [Function.iterate_succ_apply', heq,
        show Finsupp.single q ph = ph • Finsupp.single q 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        tauUhInf_smul]
    obtain ⟨r, rh, hrh, hr_eq, hr_symp⟩ := tauUhInf_pi_4_single q
    refine ⟨r, ph * rh, by rw [norm_mul, hph, hrh, one_mul], ?_, ?_⟩
    · rw [hr_eq, Finsupp.smul_single, smul_eq_mul]
    · rw [hr_symp, hsymp, Function.iterate_succ_apply']

/-- Iteration of `cliffStep` followed by `cliffStepInv` cancels. -/
lemma cliffStep_iter_comp_inv (n : ℕ) (u : PauliSymp) :
    cliffStep^[n] (cliffStepInv^[n] u) = u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
        ih, cliffStep_comp_inv]

lemma cliffStepInv_iter_comp (n : ℕ) (u : PauliSymp) :
    cliffStepInv^[n] (cliffStep^[n] u) = u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
        ih, cliffStepInv_comp]

lemma cliffStep_add_comp_inv (k n : ℕ) (hkn : k ≤ n) (u : PauliSymp) :
    cliffStep^[k] (cliffStepInv^[n] u) = cliffStepInv^[n - k] u := by
  have h : n = k + (n - k) := by omega
  conv_lhs => rw [h, Function.iterate_add_apply]
  exact cliffStep_iter_comp_inv k (cliffStepInv^[n - k] u)

/-- Existence of a Pauli string `q` with `toSymp q = u`. -/
lemma exists_pauliString_of_toSymp (u : PauliSymp) :
    ∃ q : PauliStringInf, toSymp q = u := by
  let f : ℤ → Fin 4 := fun j =>
    match (u.1 j).val, (u.2 j).val with
    | 0, 0 => 0
    | 1, 0 => 1
    | 0, 1 => 3
    | _, _ => 2
  have hsupp : Function.HasFiniteSupport f := by
    refine (u.1.support ∪ u.2.support).finite_toSet.subset fun j hj => ?_
    rw [Function.mem_support] at hj
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
    exact hj (by dsimp [f]; rw [hnot.1, hnot.2]; rfl)
  refine ⟨Finsupp.ofSupportFinite f hsupp, ?_⟩
  apply Prod.ext <;> ext j
  · change pauliXBit (f j) = u.1 j
    dsimp [f]
    generalize u.1 j = a; generalize u.2 j = b
    fin_cases a <;> fin_cases b <;> rfl
  · change pauliZBit (f j) = u.2 j
    dsimp [f]
    generalize u.1 j = a; generalize u.2 j = b
    fin_cases a <;> fin_cases b <;> rfl

/-- Action of `shiftOpInf k` on a state invariant under `S^2`. -/
lemma state_shiftInf_even_eq {h : ℝ} {ω : InfChainState}
    (hinv : isTau2Shift2Invariant h ω) :
    ∀ (m : ℤ) (A : LocalOpInf), ω.toFun (shiftOpInf (2 * m) A) = ω.toFun A := by
  have hadd : ∀ (k₁ k₂ : ℤ) (A : LocalOpInf),
      shiftOpInf k₁ (shiftOpInf k₂ A) = shiftOpInf (k₁ + k₂) A := by
    intro k₁ k₂ A
    refine Finsupp.induction_linear A (by simp [shiftOpInf_zero])
      (fun f g hf hg => by rw [shiftOpInf_add, shiftOpInf_add, shiftOpInf_add, hf, hg])
      (fun p c => by rw [shiftOpInf_single, shiftOpInf_single, shiftOpInf_single, shiftPauli_add, add_comm])
  have hstep : ∀ A : LocalOpInf, ω.toFun (shiftOpInf 2 A) = ω.toFun A := fun A => by
    have h2 := hinv.2 A
    change ω.toFun (shiftOpInf 1 (shiftOpInf 1 A)) = ω.toFun A at h2
    rwa [hadd] at h2
  have hstep_neg : ∀ A : LocalOpInf, ω.toFun (shiftOpInf (-2) A) = ω.toFun A := fun A => by
    have := hstep (shiftOpInf (-2) A)
    rw [hadd, show (2 : ℤ) + (-2) = 0 by norm_num, shiftOpInf_zero_shift] at this
    exact this.symm
  intro m A
  induction m using Int.induction_on with
  | zero => rw [mul_zero, shiftOpInf_zero_shift]
  | succ k ih =>
    rw [show 2 * ((k : ℤ) + 1) = 2 + 2 * (k : ℤ) by ring, ← hadd, hstep, ih]
  | pred k ih =>
    rw [show 2 * (-(k : ℤ) - 1) = -2 + 2 * (-(k : ℤ)) by ring, ← hadd, hstep_neg, ih]

lemma state_tau_even_eq {h : ℝ} {ω : InfChainState}
    (hinv : isTau2Shift2Invariant h ω) :
    ∀ (r : ℕ) (A : LocalOpInf), ω.toFun ((tauUhInf h)^[2 * r] A) = ω.toFun A
  | 0, _ => rfl
  | r + 1, A => by
    rw [show 2 * (r + 1) = 2 + 2 * r by omega, Function.iterate_add_apply,
        Function.iterate_succ_apply, Function.iterate_one, hinv.1,
        state_tau_even_eq hinv r A]

/-- Pullback of an `InfChainState` along `shiftOpInf k`. -/
lemma shiftOpInf_map_star (k : ℤ) (A : LocalOpInf) :
    shiftOpInf k (localStar A) = localStar (shiftOpInf k A) :=
  shiftOpInf_localStar k A

/-- A Pauli string `single q ph` is Hermitian if `ph` is real (`starRingEnd ℂ ph = ph`). -/
lemma pauliString_hermitian_of_real_phase (q : PauliStringInf) (ph : ℂ)
    (hreal : starRingEnd ℂ ph = ph) :
    localStar (Finsupp.single q ph) = Finsupp.single q ph := by
  unfold localStar
  simp [hreal]

/-- Two distinct Pauli strings with the same symplectic vector are equal. -/
lemma pauliString_eq_of_toSymp_eq {p q : PauliStringInf} (h : toSymp p = toSymp q) :
    p = q := by
  have hmul : toSymp (pauliStringMul p q).2 = (0, 0) := by
    rw [toSymp_mul, h, f2_add_self, f2_add_self]
  have heq := (toSymp_eq_zero_iff _).mp hmul
  ext j
  have hj := congrArg (fun r : PauliStringInf => r j) heq
  rw [pauliStringMul_snd_apply] at hj
  have ha : p j = 0 ∨ p j = 1 ∨ p j = 2 ∨ p j = 3 := by omega
  have hb : q j = 0 ∨ q j = 1 ∨ q j = 2 ∨ q j = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    simp_all [pauliMulIdx]

/-- Phase of a Hermitian `single q ph` with `‖ph‖ = 1` satisfies `starRingEnd ℂ ph = ph`. -/
lemma phase_real_of_localStar_single {q : PauliStringInf} {ph : ℂ}
    (h : localStar (Finsupp.single q ph) = Finsupp.single q ph) :
    starRingEnd ℂ ph = ph := by
  have := congrArg (fun A : LocalOpInf => A q) h
  unfold localStar at this
  simpa using this

/-- Iterated `tauUhInf (π/4)` preserves `localStar`. -/
lemma tauUhInf_iter_map_star (h : ℝ) (n : ℕ) (A : LocalOpInf) :
    (tauUhInf h)^[n] (localStar A) = localStar ((tauUhInf h)^[n] A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tauUhInf_map_star]


end StrongETHCircuits
