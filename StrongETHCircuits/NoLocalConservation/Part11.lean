import ChallengeDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Single
import Mathlib.Analysis.Complex.Basic
import StrongETHCircuits.NoLocalConservation.Part11d

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits.NoLocalCons
section ThmNoIntegInf
set_option maxHeartbeats 2000000 in
open scoped Classical in
set_option maxHeartbeats 2000000 in
/-- Main infinite-chain theorem (`thm:nointeg`, infinite chain):
when `cos(2b) * sin(2b) * sin(2h) ≠ 0`, no nonzero traceless local translation-invariant
operator is an eigenoperator of `heisenbergUbhInf b h`. -/
theorem thm_nointeg_inf (b h : ℝ)
    (hpar : Real.cos (2 * b) * Real.sin (2 * b) * Real.sin (2 * h) ≠ 0)
    (W : ℕ) (q : LocalOpInf) (lam : ℂ)
    (hq0 : q 0 = 0)
    (hW : ∀ p ∈ q.support, pauliRange p ≤ W)
    (hne : ∃ p : PauliStringInf, transInvCoeff q p ≠ 0) :
    ¬ ∀ p : PauliStringInf,
      transInvCoeff (heisenbergUbhInf b h q) p = lam * transInvCoeff q p := by
  have hc : Real.cos (2 * b) ≠ 0 := fun h0 => hpar (by simp [h0])
  have hs : Real.sin (2 * b) ≠ 0 := fun h0 => hpar (by simp [h0])
  have hsh : Real.sin (2 * h) ≠ 0 := fun h0 => hpar (by simp [h0])
  intro heig_raw
  have heig_q : ∀ p, transInvCoeff (alphaOp b h q) p = lam * transInvCoeff q p := fun p => by
    have := heig_raw p; rwa [heisenbergUbhInf_eq_alphaOp] at this
  -- Pass to canonical representative Q with min' = 0 on every term
  let Q0 := canonRep q
  have hQ0_0 : Q0 0 = 0 := canonRep_zero_coeff q
  have hQ0_ne : Q0 ≠ 0 := by
    obtain ⟨p, hp⟩ := hne
    have hcoeff : transInvCoeff Q0 p ≠ 0 := by rwa [transInvCoeff_canonRep q hq0 p]
    intro h0; rw [h0] at hcoeff; simp [transInvCoeff] at hcoeff
  have hQ0_min : ∀ p ∈ Q0.support, ∃ hp : p.support.Nonempty, p.support.min' hp = 0 :=
    fun _ hp => canonRep_mem_support_min' hp
  have hQ0_range : ∀ p ∈ Q0.support, pauliRange p ≤ W := canonRep_range_le hW
  have hQ0_eig : ∀ p, transInvCoeff (alphaOp b h Q0) p = lam * transInvCoeff Q0 p := fun p => by
    rw [transInvCoeff_alphaOp_canonRep b h q hq0 p, heig_q p, transInvCoeff_canonRep q hq0 p]
  -- Tighten W to the exact maximum range W0 of Q0
  let W0 : ℕ := Q0.support.sup pauliRange
  have hQ0_supp_W0 : SupportInInterval Q0 0 ((W0 : ℤ) - 1) := by
    intro p hp k hk
    obtain ⟨hpn, hmin0⟩ := hQ0_min p hp
    have hmin_le := Finset.min'_le p.support k (Finsupp.mem_support_iff.mpr hk)
    have hle_max := Finset.le_max' p.support k (Finsupp.mem_support_iff.mpr hk)
    have hrange : pauliRange p ≤ W0 := Finset.le_sup (f := pauliRange) hp
    simp only [pauliRange, dite_eq_left hpn, hmin0, sub_zero] at hrange
    omega
  have hW0_ge1 : 1 ≤ W0 := by
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hQ0_ne
    obtain ⟨hpn, _⟩ := hQ0_min p hp
    have hrange : pauliRange p ≤ W0 := Finset.le_sup (f := pauliRange) hp
    simp only [pauliRange, dite_eq_left hpn] at hrange
    have := Finset.min'_le_max' p.support hpn
    omega
  have hlam_norm : ‖lam‖ = 1 :=
    norm_lam_eq_one b h W0 Q0 lam hQ0_ne hQ0_min hQ0_supp_W0 hQ0_eig
  have hlam_ne : lam ≠ 0 := fun h0 => by simp [h0] at hlam_norm
  have hQ0_eig_inv : ∀ p, transInvCoeff (alphaInv b h Q0) p = lam⁻¹ * transInvCoeff Q0 p :=
    transInvCoeff_alphaInv_eigen b h Q0 lam hlam_ne hQ0_eig
  -- Helper: from Q0, extract the maximal-range component and its edge constraints
  have hW0_pos : 0 < W0 := by omega
  let r_end : ℤ := (W0 : ℤ) - 1
  -- The maximal-range component QW has min' = 0 and max' = r_end
  let QW : LocalOpInf := filterOp (fun p => pauliRange p = W0) Q0
  have hQW_ne : QW ≠ 0 := by
    have hne_s := Finsupp.support_nonempty_iff.mpr hQ0_ne
    obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup Q0.support hne_s pauliRange
    intro h0
    have hval := congrArg (fun f => f p) h0
    have hmax' : pauliRange p = W0 := hmax.symm
    simp only [QW, filterOp_apply, Finsupp.zero_apply] at hval
    rw [ite_eq_left hmax'] at hval
    exact Finsupp.mem_support_iff.mp hp hval
  have hQW_ends : ∀ p ∈ QW.support, p 0 ≠ 0 ∧ p r_end ≠ 0 ∧ SupportInInterval (Finsupp.single p 1) 0 r_end := by
    intro p hp
    have hpQ : p ∈ Q0.support := Finsupp.mem_support_iff.mpr (by
      have := Finsupp.mem_support_iff.mp hp; simp only [QW, filterOp_apply] at this
      split_ifs at this
      · exact this
      · exact absurd rfl this)
    have hpr : pauliRange p = W0 := by
      have := Finsupp.mem_support_iff.mp hp; simp only [QW, filterOp_apply] at this
      split_ifs at this with h1
      · exact h1
      · exact absurd rfl this
    obtain ⟨hpn, hmin0⟩ := hQ0_min p hpQ
    have hmax_eq : p.support.max' hpn = r_end := by
      simp only [pauliRange, dite_eq_left hpn, hmin0, sub_zero] at hpr; omega
    refine ⟨Finsupp.mem_support_iff.mp (hmin0 ▸ Finset.min'_mem p.support hpn),
            Finsupp.mem_support_iff.mp (hmax_eq ▸ Finset.max'_mem p.support hpn), ?_⟩
    intro q hq k hk
    have hqp : q = p := by simpa [Finsupp.mem_support_iff, Finsupp.single_apply] using hq
    subst hqp
    exact ⟨hmin0 ▸ Finset.min'_le _ k (Finsupp.mem_support_iff.mpr hk),
           hmax_eq ▸ Finset.le_max' _ k (Finsupp.mem_support_iff.mpr hk)⟩
  obtain ⟨hW0_ge2, hconjM_edge, hQW_edge⟩ :=
    thm_nointeg_edge_constraints b h hs hsh Q0 lam hQ0_0 hQ0_supp_W0
      hQ0_eig hQ0_eig_inv hW0_pos hQW_ne hQW_ends
  obtain ⟨A, B, hA_supp, hB_supp, hQW_uv⟩ :=
    thm_nointeg_uv_decomp b h hs W0 hW0_ge2 QW hQW_ends hconjM_edge hQW_edge
  have hQW_uv : QW = localMul (localMul (uOp b 0) A) (pauliOp r_end 3) + localMul (localMul (pauliOp 0 3) B) (uOp b r_end) := hQW_uv
  have hcontra_of_A_ne :=
    thm_nointeg_contra_of_A_ne b h hc hs hsh lam hlam_norm W0 hW0_ge2
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hQW_ne; rw [hQW_uv, hboth.1, hboth.2]; simp [localMul_zero_right, localMul_zero_left]
  rcases hAB_ne with hAne | hBne
  · exact hcontra_of_A_ne Q0 A B hQ0_eig hQ0_min
      (fun p hp => Finset.le_sup (f := pauliRange) hp) hQW_uv hA_supp hB_supp hAne
  · -- Reflect Q0 across r_end so the reflected A-part is reflectOp r_end B ≠ 0
    have hRB_supp : SupportInInterval (reflectOp r_end B) 1 (r_end - 1) := by
      intro p hp k hk
      have hq : reflectPauli r_end p ∈ B.support := by
        have := Finsupp.mem_support_iff.mp hp; rw [reflectOp_apply] at this
        exact Finsupp.mem_support_iff.mpr this
      have := hB_supp _ hq (r_end - k) (by simpa [reflectPauli_apply] using hk); omega
    have hRA_supp : SupportInInterval (reflectOp r_end A) 1 (r_end - 1) := by
      intro p hp k hk
      have hq : reflectPauli r_end p ∈ A.support := by
        have := Finsupp.mem_support_iff.mp hp; rw [reflectOp_apply] at this
        exact Finsupp.mem_support_iff.mpr this
      have := hA_supp _ hq (r_end - k) (by simpa [reflectPauli_apply] using hk); omega
    have hRB_ne : reflectOp r_end B ≠ 0 := fun h0 =>
      hBne (by have := congrArg (reflectOp r_end) h0; rwa [reflectOp_invol, reflectOp_zero] at this)
    let Qr_raw := reflectOp r_end Q0
    have hQr_raw_0 : Qr_raw 0 = 0 := by
      simp [Qr_raw, reflectOp_apply, reflectPauli_zero, hQ0_0]
    let Qr := canonRep Qr_raw
    have hQr_eig : ∀ p, transInvCoeff (alphaOp b h Qr) p = lam * transInvCoeff Qr p := by
      intro p
      rw [transInvCoeff_alphaOp_canonRep b h Qr_raw hQr_raw_0 p,
          transInvCoeff_canonRep Qr_raw hQr_raw_0 p]
      have h1 : alphaOp b h Qr_raw = reflectOp r_end (alphaOp b h Q0) := (reflectOp_alphaOp r_end b h Q0).symm
      rw [h1, transInvCoeff_reflectOp, transInvCoeff_reflectOp]
      exact hQ0_eig (reflectPauli r_end p)
    have hQr_raw_supp : SupportInInterval Qr_raw 0 r_end := by
      intro p hp k hk
      have hq : reflectPauli r_end p ∈ Q0.support := by
        have := Finsupp.mem_support_iff.mp hp; rw [reflectOp_apply] at this
        exact Finsupp.mem_support_iff.mpr this
      have := hQ0_supp_W0 _ hq (r_end - k) (by simpa [reflectPauli_apply] using hk)
      omega
    have hQr_raw_range : ∀ p ∈ Qr_raw.support, pauliRange p ≤ W0 := by
      intro p hp; have hq : reflectPauli r_end p ∈ Q0.support := by
        have := Finsupp.mem_support_iff.mp hp; rw [reflectOp_apply] at this
        exact Finsupp.mem_support_iff.mpr this
      have := Finset.le_sup (f := pauliRange) hq
      rwa [reflectPauli_pauliRange] at this
    have hQr_min : ∀ p ∈ Qr.support, ∃ hp : p.support.Nonempty, p.support.min' hp = 0 :=
      fun _ hp => canonRep_mem_support_min' hp
    have hQr_range : ∀ p ∈ Qr.support, pauliRange p ≤ W0 :=
      fun p hp => canonRep_range_le hQr_raw_range p hp
    have hQr_supp : SupportInInterval Qr 0 r_end := by
      intro p hp k hk
      obtain ⟨hpn, hpm⟩ := hQr_min p hp
      have hpr := hQr_range p hp
      simp only [pauliRange, dite_eq_left hpn, hpm] at hpr
      have hk_lo := Finset.min'_le p.support k (Finsupp.mem_support_iff.mpr hk)
      have hk_hi := Finset.le_max' p.support k (Finsupp.mem_support_iff.mpr hk)
      omega
    have hQr_raw_W : filterOp (fun p => pauliRange p = W0) Qr_raw =
        localMul (localMul (uOp b 0) (reflectOp r_end B)) (pauliOp r_end 3) +
        localMul (localMul (pauliOp 0 3) (reflectOp r_end A)) (uOp b r_end) := by
      have hf : filterOp (fun p => pauliRange p = W0) Qr_raw = reflectOp r_end QW := by
        ext p; simp [filterOp_apply, Qr_raw, QW, reflectOp_apply, reflectPauli_pauliRange]
      rw [hf, hQW_uv, reflectOp_add, reflectOp_localMul, reflectOp_localMul, reflectOp_localMul,
          reflectOp_localMul, reflectOp_uOp, reflectOp_uOp, reflectOp_pauliOp, reflectOp_pauliOp]
      simp only [sub_zero, sub_self]
      rw [add_comm]
      congr 1
      · -- reflectOp (Z_0 B u_r) = u_0 (reflectOp B) Z_r
        have h1_le_r : (1 : ℤ) ≤ r_end := by omega
        have hr_m1_lt_r : r_end - 1 < r_end := by omega
        have hRB_1r : SupportInInterval (reflectOp r_end B) 1 r_end :=
          fun p hp k hk => ⟨(hRB_supp p hp k hk).1, le_trans (hRB_supp p hp k hk).2 (by omega)⟩
        have hZr_1r : SupportInInterval (pauliOp r_end 3) 1 r_end :=
          fun p hp k hk => ⟨le_trans h1_le_r (pauliOp_supportInInterval r_end 3 p hp k hk).1, (pauliOp_supportInInterval r_end 3 p hp k hk).2⟩
        rw [localMul_comm_of_disjoint_interval
              (localMul_supportInInterval hZr_1r hRB_1r)
              (uOp_supportInInterval b 0) (Or.inr (by norm_num)),
            localMul_comm_of_disjoint_interval (pauliOp_supportInInterval r_end 3) hRB_supp (Or.inr hr_m1_lt_r),
            ← localMul_assoc]
      · -- reflectOp (u_0 A Z_r) = Z_0 (reflectOp A) u_r
        have h1_le_r : (1 : ℤ) ≤ r_end := by omega
        have hr_m1_lt_r : r_end - 1 < r_end := by omega
        have hRA_1r : SupportInInterval (reflectOp r_end A) 1 r_end :=
          fun p hp k hk => ⟨(hRA_supp p hp k hk).1, le_trans (hRA_supp p hp k hk).2 (by omega)⟩
        have hur_1r : SupportInInterval (uOp b r_end) 1 r_end :=
          fun p hp k hk => ⟨le_trans h1_le_r (uOp_supportInInterval b r_end p hp k hk).1, (uOp_supportInInterval b r_end p hp k hk).2⟩
        rw [localMul_comm_of_disjoint_interval
              (localMul_supportInInterval hur_1r hRA_1r)
              (pauliOp_supportInInterval 0 3) (Or.inr (by norm_num)),
            localMul_comm_of_disjoint_interval (uOp_supportInInterval b r_end) hRA_supp (Or.inr hr_m1_lt_r),
            ← localMul_assoc]
    -- Every term of filterOp (pauliRange = W0) Qr_raw already has min' = 0, so canonRep leaves it unchanged
    have hQr_W : filterOp (fun p => pauliRange p = W0) Qr =
        localMul (localMul (uOp b 0) (reflectOp r_end B)) (pauliOp r_end 3) +
        localMul (localMul (pauliOp 0 3) (reflectOp r_end A)) (uOp b r_end) := by
      rw [← hQr_raw_W]
      ext p
      simp only [filterOp_apply, Qr]
      by_cases hpr : pauliRange p = W0
      · rw [ite_eq_left hpr]
        by_cases hpn : p.support.Nonempty
        · by_cases hpm : p.support.min' hpn = 0
          · have hnp : normPauli p = p := by simp [normPauli, hpn, hpm, shiftPauli_zero]
            rw [canonRep_apply, ite_eq_right (show ¬ (p = 0) from fun h0 => by subst h0; simp at hpn),
                hnp, ite_eq_left rfl, transInvCoeff, Finsupp.sum]
            have huniq : ∀ q ∈ Qr_raw.support, (∃ k : ℤ, shiftPauli k q = p) → q = p := by
              intro q hq ⟨k, hk⟩
              have hq_ne : q ≠ 0 := fun h0 => by subst h0; exact (Finsupp.mem_support_iff.mp hq) hQr_raw_0
              have hqn := Finsupp.support_nonempty_iff.mpr hq_ne
              have hq_range : pauliRange q = W0 := by rw [← shiftPauli_pauliRange k q, hk, hpr]
              have hq_lo : 0 ≤ q.support.min' hqn :=
                Finset.le_min' q.support hqn _ (fun j hj => (hQr_raw_supp q hq j (Finsupp.mem_support_iff.mp hj)).1)
              have hq_hi : q.support.max' hqn ≤ r_end :=
                Finset.max'_le q.support hqn _ (fun j hj => (hQr_raw_supp q hq j (Finsupp.mem_support_iff.mp hj)).2)
              have hqm : q.support.min' hqn = 0 := by
                simp only [pauliRange, dite_eq_left hqn] at hq_range; omega
              have hk0 : k = 0 := by
                have hmin_eq : p.support.min' hpn = q.support.min' hqn + k := by
                  have := shiftPauli_support k q
                  rw [hk] at this
                  have hle1 : q.support.min' hqn + k ∈ p.support := by
                    rw [this]; exact Finset.mem_image_of_mem _ (Finset.min'_mem q.support hqn)
                  have h1 : p.support.min' hpn ≤ q.support.min' hqn + k := Finset.min'_le _ _ hle1
                  have h2 : q.support.min' hqn + k ≤ p.support.min' hpn := by
                    have hmem : p.support.min' hpn ∈ q.support.image (· + k) := by
                      rw [← this]; exact Finset.min'_mem p.support hpn
                    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hmem
                    have := Finset.min'_le q.support j hj
                    omega
                  omega
                omega
              subst hk0; simpa [shiftPauli_zero] using hk
            by_cases hm : p ∈ Qr_raw.support
            · rw [Finset.sum_eq_single p]
              · simp only [hpr, ite_true]; exact ite_eq_left ⟨0, shiftPauli_zero p⟩
              · intro q hq hne
                exact ite_eq_right (fun hex => hne (huniq q hq hex))
              · intro habs; exact absurd hm habs
            · rw [Finsupp.notMem_support_iff.mp hm, ite_eq_left hpr]
              apply Finset.sum_eq_zero; intro q hq
              exact ite_eq_right (fun hex => hm (huniq q hq hex ▸ hq))
          · have h0 : canonRep Qr_raw p = 0 := by
              by_contra hne
              obtain ⟨_, hpm'⟩ := canonRep_mem_support_min' (Finsupp.mem_support_iff.mpr hne)
              exact hpm hpm'
            rw [h0]; symm
            have h0' : Qr_raw p = 0 := by
              by_contra hne
              have hp_hi : p.support.max' hpn ≤ r_end :=
                Finset.max'_le p.support hpn _ (fun k hk => (hQr_raw_supp p (Finsupp.mem_support_iff.mpr hne) k (Finsupp.mem_support_iff.mp hk)).2)
              have hp_lo : 0 ≤ p.support.min' hpn :=
                Finset.le_min' p.support hpn _ (fun k hk => (hQr_raw_supp p (Finsupp.mem_support_iff.mpr hne) k (Finsupp.mem_support_iff.mp hk)).1)
              simp only [pauliRange, dite_eq_left hpn] at hpr; omega
            simp [hpr, h0']
        · have hp0 : p = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hpn)
          subst hp0; simp [pauliRange] at hpr; omega
      · simp [hpr]
    exact hcontra_of_A_ne Qr (reflectOp r_end B) (reflectOp r_end A)
      hQr_eig hQr_min hQr_range hQr_W hRB_supp hRA_supp hRB_ne

end ThmNoIntegInf

end StrongETHCircuits.NoLocalCons
