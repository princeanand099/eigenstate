import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import StrongETHCircuits.GapAndHolder.Part02

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
local instance : IsDomain (ZMod 2) := NoZeroDivisors.to_isDomain _
lemma localMul_pauliSite_comm_ne {j₁ j₂ : ℤ} (hne : j₁ ≠ j₂) (x₁ x₂ : Fin 4) (c₁ c₂ : ℂ) :
    localMul (Finsupp.single (pauliSite j₁ x₁) c₁) (Finsupp.single (pauliSite j₂ x₂) c₂) =
    localMul (Finsupp.single (pauliSite j₂ x₂) c₂) (Finsupp.single (pauliSite j₁ x₁) c₁) := by
  have hdisj : Disjoint (pauliSite j₁ x₁).support (pauliSite j₂ x₂).support := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    have h1 : k = j₁ := by
      by_contra h'; exact Finsupp.mem_support_iff.mp hk1 (pauliSite_apply_ne (j := j₁) (a := x₁) h')
    have h2 : k = j₂ := by
      by_contra h'; exact Finsupp.mem_support_iff.mp hk2 (pauliSite_apply_ne (j := j₂) (a := x₂) h')
    exact hne (h1.symm.trans h2)
  have h1 := pauliStringMul_comm_disjoint (pauliSite j₁ x₁) (pauliSite j₂ x₂) hdisj
  have h2 := pauliStringMul_comm_disjoint (pauliSite j₂ x₂) (pauliSite j₁ x₁) hdisj.symm
  rw [localMul_single, localMul_single, h1.1, h1.2, h2.1, h2.2, mul_comm c₁ c₂, add_comm]

lemma localMul_one_pauliSite_comm (j : ℤ) (x : Fin 4) (c : ℂ) :
    localMul (Finsupp.single 0 1) (Finsupp.single (pauliSite j x) c) =
    localMul (Finsupp.single (pauliSite j x) c) (Finsupp.single 0 1) := by
  rw [localMul_one_left, localMul_one_right]

lemma conjFhSite_comm_ne (h : ℝ) {j₁ j₂ : ℤ} (hne : j₁ ≠ j₂) (a₁ a₂ : Fin 4) :
    localMul (conjFhSite h j₁ a₁) (conjFhSite h j₂ a₂) =
    localMul (conjFhSite h j₂ a₂) (conjFhSite h j₁ a₁) := by
  fin_cases a₁ <;> fin_cases a₂ <;>
    simp only [conjFhSite, localMul_add_left, localMul_add_right,
      localMul_one_left, localMul_one_right,
      localMul_pauliSite_comm_ne hne]
  all_goals abel

lemma conjKbSite_pi_4_comm_ne {j₁ j₂ : ℤ} (hne : j₁ ≠ j₂) (a₁ a₂ : Fin 4) :
    localMul (conjKbSite (Real.pi / 4) j₁ a₁) (conjKbSite (Real.pi / 4) j₂ a₂) =
    localMul (conjKbSite (Real.pi / 4) j₂ a₂) (conjKbSite (Real.pi / 4) j₁ a₁) := by
  have hcos : Real.cos (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hsin : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  fin_cases a₁ <;> fin_cases a₂ <;>
    simp only [conjKbSite, hcos, hsin, Complex.ofReal_zero, Complex.ofReal_one,
      Finsupp.single_zero, add_zero, zero_add,
      localMul_one_left, localMul_one_right,
      localMul_pauliSite_comm_ne hne]

lemma conjFhSite_mul (h : ℝ) (j : ℤ) (a b : Fin 4) :
    localMul (conjFhSite h j a) (conjFhSite h j b) =
      (pauliMulPhase a b) • conjFhSite h j (pauliMulIdx a b) := by
  have hcs : ((Real.sin (2 * h) : ℝ) : ℂ) ^ 2 + ((Real.cos (2 * h) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (2 * h)
  have h11 : localMul (Finsupp.single (pauliSite j 1) 1) (Finsupp.single (pauliSite j 1) 1) = Finsupp.single 0 1 := by
    rw [localMul_pauliSite]; simp [pauliMulIdx, pauliMulPhase, pauliSite_zero]
  have h12_eq : ∀ (x y : ℂ),
      localMul (Finsupp.single (pauliSite j 1) x) (Finsupp.single (pauliSite j 2) y) =
      Finsupp.single (pauliSite j 3) (x * y * Complex.I) := fun x y => by
    rw [localMul_pauliSite]; rfl
  have h21_eq : ∀ (x y : ℂ),
      localMul (Finsupp.single (pauliSite j 2) x) (Finsupp.single (pauliSite j 1) y) =
      Finsupp.single (pauliSite j 3) (x * y * -Complex.I) := fun x y => by
    rw [localMul_pauliSite]; rfl
  have h11_eq : ∀ (x y : ℂ),
      localMul (Finsupp.single (pauliSite j 1) x) (Finsupp.single (pauliSite j 1) y) =
      Finsupp.single 0 (x * y) := fun x y => by
    rw [localMul_pauliSite]
    have : pauliMulIdx 1 1 = 0 := rfl
    have : pauliMulPhase 1 1 = 1 := rfl
    simp [pauliMulIdx, pauliMulPhase, pauliSite_zero]
  have h22_eq : ∀ (x y : ℂ),
      localMul (Finsupp.single (pauliSite j 2) x) (Finsupp.single (pauliSite j 2) y) =
      Finsupp.single 0 (x * y) := fun x y => by
    rw [localMul_pauliSite]
    simp [pauliMulIdx, pauliMulPhase, pauliSite_zero]
  have h33_eq : localMul (Finsupp.single (pauliSite j 3) 1) (Finsupp.single (pauliSite j 3) 1) =
      Finsupp.single 0 1 := by
    rw [localMul_pauliSite]; simp [pauliMulIdx, pauliMulPhase, pauliSite_zero]
  have h13_eq : ∀ (x : ℂ),
      localMul (Finsupp.single (pauliSite j 1) x) (Finsupp.single (pauliSite j 3) 1) =
      Finsupp.single (pauliSite j 2) (x * -Complex.I) := fun x => by
    rw [localMul_pauliSite]; simp [pauliMulIdx, pauliMulPhase]
  have h23_eq : ∀ (x : ℂ),
      localMul (Finsupp.single (pauliSite j 2) x) (Finsupp.single (pauliSite j 3) 1) =
      Finsupp.single (pauliSite j 1) (x * Complex.I) := fun x => by
    rw [localMul_pauliSite]; simp [pauliMulIdx, pauliMulPhase]
  have h31_eq : ∀ (x : ℂ),
      localMul (Finsupp.single (pauliSite j 3) 1) (Finsupp.single (pauliSite j 1) x) =
      Finsupp.single (pauliSite j 2) (x * Complex.I) := fun x => by
    rw [localMul_pauliSite]; simp [pauliMulIdx, pauliMulPhase]
  have h32_eq : ∀ (x : ℂ),
      localMul (Finsupp.single (pauliSite j 3) 1) (Finsupp.single (pauliSite j 2) x) =
      Finsupp.single (pauliSite j 1) (x * -Complex.I) := fun x => by
    rw [localMul_pauliSite]; simp [pauliMulIdx, pauliMulPhase]
  have hcombine : ∀ (c1 c2 : ℂ),
      localMul (Finsupp.single (pauliSite j 1) c1 + Finsupp.single (pauliSite j 2) c2)
               (Finsupp.single (pauliSite j 1) c1 + Finsupp.single (pauliSite j 2) c2) =
      Finsupp.single 0 (c1 ^ 2 + c2 ^ 2) := fun c1 c2 => by
    rw [localMul_add_left, localMul_add_right, localMul_add_right,
        h11_eq, h12_eq, h21_eq, h22_eq]
    have h0 : Finsupp.single (pauliSite j 3) (c1 * c2 * Complex.I) +
        Finsupp.single (pauliSite j 3) (c2 * c1 * -Complex.I) = 0 := by
      rw [← Finsupp.single_add]; convert Finsupp.single_zero _; ring
    calc _ = (Finsupp.single 0 (c1 * c1) + Finsupp.single 0 (c2 * c2)) +
             (Finsupp.single (pauliSite j 3) (c1 * c2 * Complex.I) +
              Finsupp.single (pauliSite j 3) (c2 * c1 * -Complex.I)) := by abel
      _ = Finsupp.single 0 (c1 ^ 2 + c2 ^ 2) := by
          rw [h0, add_zero, ← Finsupp.single_add]; congr 1; ring
  have hcross : ∀ (c1 c2 d1 d2 : ℂ),
      localMul (Finsupp.single (pauliSite j 1) c1 + Finsupp.single (pauliSite j 2) c2)
               (Finsupp.single (pauliSite j 1) d1 + Finsupp.single (pauliSite j 2) d2) =
      Finsupp.single 0 (c1 * d1 + c2 * d2) +
      Finsupp.single (pauliSite j 3) ((c1 * d2 - c2 * d1) * Complex.I) := fun c1 c2 d1 d2 => by
    rw [localMul_add_left, localMul_add_right, localMul_add_right,
        h11_eq, h12_eq, h21_eq, h22_eq]
    calc _ = (Finsupp.single 0 (c1 * d1) + Finsupp.single 0 (c2 * d2)) +
             (Finsupp.single (pauliSite j 3) (c1 * d2 * Complex.I) +
              Finsupp.single (pauliSite j 3) (c2 * d1 * -Complex.I)) := by abel
      _ = Finsupp.single 0 (c1 * d1 + c2 * d2) +
          Finsupp.single (pauliSite j 3) ((c1 * d2 - c2 * d1) * Complex.I) := by
          rw [← Finsupp.single_add, ← Finsupp.single_add]; congr 1; ring_nf
  have hz_r : ∀ (c1 c2 : ℂ),
      localMul (Finsupp.single (pauliSite j 1) c1 + Finsupp.single (pauliSite j 2) c2)
               (Finsupp.single (pauliSite j 3) 1) =
      Finsupp.single (pauliSite j 1) (c2 * Complex.I) +
      Finsupp.single (pauliSite j 2) (c1 * -Complex.I) := fun c1 c2 => by
    rw [localMul_add_left, h13_eq, h23_eq, add_comm]
  have hz_l : ∀ (c1 c2 : ℂ),
      localMul (Finsupp.single (pauliSite j 3) 1)
               (Finsupp.single (pauliSite j 1) c1 + Finsupp.single (pauliSite j 2) c2) =
      Finsupp.single (pauliSite j 1) (c2 * -Complex.I) +
      Finsupp.single (pauliSite j 2) (c1 * Complex.I) := fun c1 c2 => by
    rw [localMul_add_right, h31_eq, h32_eq, add_comm]
  fin_cases a <;> fin_cases b
  all_goals
    try (simp [conjFhSite, pauliMulIdx, pauliMulPhase, localMul_one_left, localMul_one_right]; done)
  · change localMul (conjFhSite h j 1) (conjFhSite h j 1) = (1 : ℂ) • conjFhSite h j 0
    simp only [conjFhSite, one_smul, hcombine]; congr 1; linear_combination hcs
  · change localMul (conjFhSite h j 1) (conjFhSite h j 2) = Complex.I • conjFhSite h j 3
    simp only [conjFhSite, Finsupp.smul_single, smul_eq_mul, mul_one, hcross]
    have h0 : ((Real.cos (2 * h) : ℝ) : ℂ) * ((Real.sin (2 * h) : ℝ) : ℂ) +
        -((Real.sin (2 * h) : ℝ) : ℂ) * ((Real.cos (2 * h) : ℝ) : ℂ) = 0 := by ring
    have h1 : (((Real.cos (2 * h) : ℝ) : ℂ) * ((Real.cos (2 * h) : ℝ) : ℂ) -
        -((Real.sin (2 * h) : ℝ) : ℂ) * ((Real.sin (2 * h) : ℝ) : ℂ)) * Complex.I = Complex.I := by
      linear_combination Complex.I * hcs
    rw [h0, h1, Finsupp.single_zero, zero_add]
  · change localMul (conjFhSite h j 1) (conjFhSite h j 3) = (-Complex.I) • conjFhSite h j 2
    simp only [conjFhSite, smul_add, Finsupp.smul_single, smul_eq_mul, hz_r]
    congr 1 <;> (congr 1; ring)
  · change localMul (conjFhSite h j 2) (conjFhSite h j 1) = (-Complex.I) • conjFhSite h j 3
    simp only [conjFhSite, Finsupp.smul_single, smul_eq_mul, mul_one, hcross]
    have h0 : ((Real.sin (2 * h) : ℝ) : ℂ) * ((Real.cos (2 * h) : ℝ) : ℂ) +
        ((Real.cos (2 * h) : ℝ) : ℂ) * -((Real.sin (2 * h) : ℝ) : ℂ) = 0 := by ring
    have h1 : (((Real.sin (2 * h) : ℝ) : ℂ) * -((Real.sin (2 * h) : ℝ) : ℂ) -
        ((Real.cos (2 * h) : ℝ) : ℂ) * ((Real.cos (2 * h) : ℝ) : ℂ)) * Complex.I = -Complex.I := by
      linear_combination -Complex.I * hcs
    rw [h0, h1, Finsupp.single_zero, zero_add]
  · change localMul (conjFhSite h j 2) (conjFhSite h j 2) = (1 : ℂ) • conjFhSite h j 0
    simp only [conjFhSite, one_smul, hcombine]; congr 1
  · change localMul (conjFhSite h j 2) (conjFhSite h j 3) = Complex.I • conjFhSite h j 1
    simp only [conjFhSite, smul_add, Finsupp.smul_single, smul_eq_mul, hz_r]
    congr 1 <;> (congr 1; ring)
  · change localMul (conjFhSite h j 3) (conjFhSite h j 1) = Complex.I • conjFhSite h j 2
    simp only [conjFhSite, smul_add, Finsupp.smul_single, smul_eq_mul, hz_l]
    congr 1 <;> (congr 1; ring)
  · change localMul (conjFhSite h j 3) (conjFhSite h j 2) = (-Complex.I) • conjFhSite h j 1
    simp only [conjFhSite, smul_add, Finsupp.smul_single, smul_eq_mul, hz_l]
    congr 1 <;> (congr 1; ring)
  · change localMul (conjFhSite h j 3) (conjFhSite h j 3) = (1 : ℂ) • conjFhSite h j 0
    simp only [conjFhSite, one_smul, h33_eq]

lemma tauUhInf_map_star (h : ℝ) (A : LocalOpInf) :
    localStar (tauUhInf h A) = tauUhInf h (localStar A) := by
  have hchannel_star : ∀ (f : ℤ → Fin 4 → LocalOpInf),
      (∀ j a, localStar (f j a) = f j a) →
      (∀ j₁ j₂ a₁ a₂, j₁ ≠ j₂ → localMul (f j₁ a₁) (f j₂ a₂) = localMul (f j₂ a₂) (f j₁ a₁)) →
      ∀ p : PauliStringInf, localStar (applySiteChannel f p) = applySiteChannel f p := by
    intro f hf hcomm p
    have hfold : ∀ (L : List ℤ) (acc : LocalOpInf),
        L.Nodup →
        localStar acc = acc →
        (∀ j ∈ L, localMul acc (f j (p j)) = localMul (f j (p j)) acc) →
        localStar (L.foldl (fun a j => localMul a (f j (p j))) acc) =
        L.foldl (fun a j => localMul a (f j (p j))) acc := by
      intro L
      induction L with
      | nil => intro acc _ ha _; simpa using ha
      | cons j t ih =>
        intro acc hnd ha hc
        have hjt : j ∉ t := (List.nodup_cons.mp hnd).1
        have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
        simp only [List.foldl_cons]
        apply ih (localMul acc (f j (p j))) hnd'
        · rw [localStar_localMul, hf j (p j), ha, hc j (by simp)]
        · intro k hk
          have hne : j ≠ k := fun heq => hjt (heq ▸ hk)
          calc localMul (localMul acc (f j (p j))) (f k (p k))
              = localMul acc (localMul (f j (p j)) (f k (p k))) := localMul_assoc _ _ _
            _ = localMul acc (localMul (f k (p k)) (f j (p j))) := by rw [hcomm j k _ _ hne]
            _ = localMul (localMul acc (f k (p k))) (f j (p j)) := (localMul_assoc _ _ _).symm
            _ = localMul (localMul (f k (p k)) acc) (f j (p j)) := by rw [hc k (by simp [hk])]
            _ = localMul (f k (p k)) (localMul acc (f j (p j))) := localMul_assoc _ _ _
    exact hfold (p.support.sort (· ≤ ·)) (Finsupp.single 0 1) (Finset.sort_nodup p.support (· ≤ ·))
      (by simp [localStar_single])
      (fun j _ => by rw [localMul_one_left, localMul_one_right])
  have hsingle : ∀ p : PauliStringInf,
      localStar (tauUhInf h (Finsupp.single p 1)) = tauUhInf h (Finsupp.single p 1) := by
    intro p
    rw [tauUhInf_single_comp]
    obtain ⟨p1, ph1, _, hph1, heq1⟩ := applySiteChannel_conjKbSite_pi_4 p
    rw [heq1, applyLinInf_single, applyLinInf_smul]
    obtain ⟨p2, ph2, hph2, heq2, _⟩ := conjDPauli_toSymp p1
    have hK_real : conj ph1 = ph1 := by
      have hs := hchannel_star (conjKbSite (Real.pi / 4)) localStar_conjKbSite_pi_4
        (fun j₁ j₂ a₁ a₂ hne => conjKbSite_pi_4_comm_ne hne a₁ a₂) p
      rw [heq1, localStar_single] at hs
      have := congrArg (fun x : LocalOpInf => x p1) hs
      simpa using this
    have hD_real : conj ph2 = ph2 := by
      have hs := conjDPauli_hermitian p1
      rw [heq2, localStar_single] at hs
      have := congrArg (fun x : LocalOpInf => x p2) hs
      simpa using this
    rw [heq2, applyLinInf_single, smul_smul, localStar_smul,
        hchannel_star (conjFhSite h) (localStar_conjFhSite h)
          (fun j₁ j₂ a₁ a₂ hne => conjFhSite_comm_ne h hne a₁ a₂) p2]
    simp [hK_real, hD_real]
  conv_lhs => rw [← Finsupp.sum_single A]
  conv_rhs => rw [← Finsupp.sum_single A]
  rw [Finsupp.sum]
  have hsum_tau : ∀ (S : Finset PauliStringInf) (g : PauliStringInf → LocalOpInf),
      tauUhInf h (∑ p ∈ S, g p) = ∑ p ∈ S, tauUhInf h (g p) := by
    intro S g; induction S using Finset.cons_induction with
    | empty => simp [tauUhInf_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, tauUhInf_add, ih]
  rw [hsum_tau, localStar_sum, localStar_sum, hsum_tau]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [localStar_single,
      show Finsupp.single p (A p) = A p • Finsupp.single p 1 by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      tauUhInf_smul, localStar_smul, hsingle p,
      show Finsupp.single p (conj (A p)) = conj (A p) • Finsupp.single p 1 by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      tauUhInf_smul]

/-- `applySiteChannel` preserves `localMul` for any site-wise unital homomorphism `f`
whose outputs on distinct sites commute. -/
lemma applySiteChannel_map_mul_single (f : ℤ → Fin 4 → LocalOpInf)
    (h0 : ∀ j, f j 0 = Finsupp.single 0 1)
    (hmul : ∀ j a b, localMul (f j a) (f j b) = (pauliMulPhase a b) • f j (pauliMulIdx a b))
    (hcomm : ∀ j₁ j₂ a₁ a₂, j₁ ≠ j₂ →
      localMul (f j₁ a₁) (f j₂ a₂) = localMul (f j₂ a₂) (f j₁ a₁))
    (p q : PauliStringInf) :
    localMul (applySiteChannel f p) (applySiteChannel f q) =
      (pauliStringMul p q).1 • applySiteChannel f (pauliStringMul p q).2 := by
  have heq_supp : ∀ (r : PauliStringInf) (S : Finset ℤ), r.support ⊆ S →
      applySiteChannel f r =
      (S.sort (· ≤ ·)).foldl (fun acc j => localMul acc (f j (r j))) (Finsupp.single 0 1) := by
    intro r S hrS
    have hfold_eq : ∀ (L : List ℤ) (acc : LocalOpInf),
        (L.filter (fun j => r j != 0)).foldl (fun a j => localMul a (f j (r j))) acc =
        L.foldl (fun a j => localMul a (f j (r j))) acc := by
      intro L; induction L with
      | nil => intro acc; rfl
      | cons j t ih =>
        intro acc
        by_cases hj : r j = 0
        · simp only [List.filter_cons, hj, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            List.foldl_cons, h0 j, localMul_one_right]
          exact ih acc
        · simp only [List.filter_cons, hj, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte,
            List.foldl_cons]
          exact ih (localMul acc (f j (r j)))
    rw [applySiteChannel, ← hfold_eq (S.sort (· ≤ ·))]
    congr 1
    have hnd1 : (r.support.sort (· ≤ ·)).Nodup := Finset.sort_nodup r.support (· ≤ ·)
    have hnd2 : ((S.sort (· ≤ ·)).filter (fun j => r j != 0)).Nodup :=
      (Finset.sort_nodup S (· ≤ ·)).filter _
    have hsorted1 : (r.support.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort r.support (· ≤ ·)
    have hsorted2 : ((S.sort (· ≤ ·)).filter (fun j => r j != 0)).Pairwise (· ≤ ·) :=
      (Finset.pairwise_sort S (· ≤ ·)).filter _
    exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2) hsorted1 hsorted2
      (by
        rw [List.perm_iff_count]
        intro j
        by_cases hj : j ∈ r.support
        · have hjS : j ∈ S := hrS hj
          have hrj : r j ≠ 0 := Finsupp.mem_support_iff.mp hj
          have hm1 : j ∈ r.support.sort (· ≤ ·) := (Finset.mem_sort _).mpr hj
          have hm2 : j ∈ (S.sort (· ≤ ·)).filter (fun k => r k != 0) :=
            List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr hjS, bne_iff_ne.mpr hrj⟩
          rw [List.count_eq_one_of_mem hnd1 hm1, List.count_eq_one_of_mem hnd2 hm2]
        · have hrj : r j = 0 := by rwa [Finsupp.notMem_support_iff] at hj
          have hm1 : j ∉ r.support.sort (· ≤ ·) := fun h => hj ((Finset.mem_sort _).mp h)
          have hm2 : j ∉ (S.sort (· ≤ ·)).filter (fun k => r k != 0) := by
            intro h; exact (bne_iff_ne.mp (List.mem_filter.mp h).2) hrj
          rw [List.count_eq_zero.mpr hm1, List.count_eq_zero.mpr hm2])
  set S := p.support ∪ q.support
  have hS1 : p.support ⊆ S := Finset.subset_union_left
  have hS2 : q.support ⊆ S := Finset.subset_union_right
  have hS3 : (pauliStringMul p q).2.support ⊆ S := pauliStringMul_support_subset p q
  rw [heq_supp p S hS1, heq_supp q S hS2, heq_supp _ S hS3,
      pauliStringMul_fst_eq_prod p q Finset.Subset.rfl]
  have hprod_eq : ∏ j ∈ S, pauliMulPhase (p j) (q j) =
      (S.sort (· ≤ ·)).foldl (fun acc j => acc * pauliMulPhase (p j) (q j)) 1 := by
    have hfold_prod : ∀ (L : List ℤ) (acc : ℂ),
        L.foldl (fun a j => a * pauliMulPhase (p j) (q j)) acc =
        acc * (L.map (fun j => pauliMulPhase (p j) (q j))).prod := by
      intro L; induction L with
      | nil => intro acc; simp
      | cons j t ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring
    rw [hfold_prod, one_mul]
    have hnd := Finset.sort_nodup S (· ≤ ·)
    have hset : (S.sort (· ≤ ·)).toFinset = S := by ext j; simp
    calc ∏ j ∈ S, pauliMulPhase (p j) (q j)
        = ∏ j ∈ (S.sort (· ≤ ·)).toFinset, pauliMulPhase (p j) (q j) := by rw [hset]
      _ = ((S.sort (· ≤ ·)).map (fun j => pauliMulPhase (p j) (q j))).prod :=
          List.prod_toFinset (fun j => pauliMulPhase (p j) (q j)) hnd
  rw [show ∏ j ∈ p.support ∪ q.support, pauliMulPhase (p j) (q j) =
      ∏ j ∈ S, pauliMulPhase (p j) (q j) from rfl, hprod_eq]
  have hfold_mul : ∀ (L : List ℤ) (accP accQ accR : LocalOpInf) (accPh : ℂ),
      L.Nodup →
      localMul accP accQ = accPh • accR →
      (∀ j ∈ L, ∀ k ∈ L, localMul (f j (p j)) (f k (q k)) = localMul (f k (q k)) (f j (p j)) ∨ j = k) →
      (∀ j ∈ L, localMul accQ (f j (p j)) = localMul (f j (p j)) accQ) →
      localMul
        (L.foldl (fun a j => localMul a (f j (p j))) accP)
        (L.foldl (fun a j => localMul a (f j (q j))) accQ) =
      (L.foldl (fun a j => a * pauliMulPhase (p j) (q j)) accPh) •
        (L.foldl (fun a j => localMul a (f j ((pauliStringMul p q).2 j))) accR) := by
    intro L
    induction L with
    | nil => intro accP accQ accR accPh _ h _ _; simpa using h
    | cons j t ih =>
      intro accP accQ accR accPh hnd h hpair hcommQ
      have hjt : j ∉ t := (List.nodup_cons.mp hnd).1
      have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.foldl_cons]
      have hnew : localMul (localMul accP (f j (p j))) (localMul accQ (f j (q j))) =
          (accPh * pauliMulPhase (p j) (q j)) •
          localMul accR (f j ((pauliStringMul p q).2 j)) := by
        calc localMul (localMul accP (f j (p j))) (localMul accQ (f j (q j)))
            = localMul accP (localMul (localMul (f j (p j)) accQ) (f j (q j))) := by
              simp only [localMul_assoc]
          _ = localMul accP (localMul (localMul accQ (f j (p j))) (f j (q j))) := by
              rw [hcommQ j (by simp)]
          _ = localMul (localMul accP accQ) (localMul (f j (p j)) (f j (q j))) := by
              simp only [localMul_assoc]
          _ = localMul (accPh • accR)
                (pauliMulPhase (p j) (q j) • f j (pauliMulIdx (p j) (q j))) := by
              rw [h, hmul]
          _ = (accPh * pauliMulPhase (p j) (q j)) •
                localMul accR (f j ((pauliStringMul p q).2 j)) := by
              rw [localMul_smul_left, localMul_smul_right, smul_smul, pauliStringMul_snd_apply]
      apply ih _ _ _ _ hnd' hnew
      · intro a ha b hb; exact hpair a (by simp [ha]) b (by simp [hb])
      · intro k hk
        have hne : j ≠ k := fun heq => hjt (heq ▸ hk)
        calc localMul (localMul accQ (f j (q j))) (f k (p k))
            = localMul accQ (localMul (f j (q j)) (f k (p k))) := localMul_assoc _ _ _
          _ = localMul accQ (localMul (f k (p k)) (f j (q j))) := by rw [hcomm j k _ _ hne]
          _ = localMul (localMul accQ (f k (p k))) (f j (q j)) := (localMul_assoc _ _ _).symm
          _ = localMul (localMul (f k (p k)) accQ) (f j (q j)) := by rw [hcommQ k (by simp [hk])]
          _ = localMul (f k (p k)) (localMul accQ (f j (q j))) := localMul_assoc _ _ _
  exact hfold_mul (S.sort (· ≤ ·)) (Finsupp.single 0 1) (Finsupp.single 0 1) (Finsupp.single 0 1) 1
    (Finset.sort_nodup S (· ≤ ·))
    (by rw [localMul_one_left, one_smul])
    (fun j _ k _ => by
      by_cases hjk : j = k
      · exact Or.inr hjk
      · exact Or.inl (hcomm j k _ _ hjk))
    (fun j _ => by rw [localMul_one_left, localMul_one_right])

lemma pauliStringMul_pauliSite_z_inPlane (p : PauliStringInf) (j k : ℤ) :
    isInPlane ((pauliStringMul p (pauliSite k 3)).2 j) = isInPlane (p j) := by
  rw [pauliStringMul_snd_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [pauliSite_apply_self]
    cases h : p j using Fin.cases with
    | zero => decide
    | succ a =>
      fin_cases a <;> decide
  · rw [pauliSite_apply_ne (j := k) (a := 3) hjk]
    cases p j using Fin.cases with
    | zero => rfl
    | succ a => fin_cases a <;> rfl

lemma conjDPauli_foldl_eq_conjBond (p : PauliStringInf) :
    ∀ (L : List ℤ) (ph : ℂ) (acc : PauliStringInf),
      (∀ j, isInPlane (acc j) = isInPlane (p j)) →
      let res := L.foldl
        (fun (a : ℂ × PauliStringInf) j =>
          if isInPlane (p j) != isInPlane (p (j + 1)) then
            let (p1, q1) := pauliStringMul a.2 (pauliSite j 3)
            let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
            (a.1 * Complex.I * p1 * p2, q2)
          else a) (ph, acc)
      Finsupp.single res.2 res.1 =
        L.foldl (fun A j =>
          let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
          let zz := localMul (Finsupp.single (pauliSite j 3) 1)
                             (Finsupp.single (pauliSite (j + 1) 3) 1)
          let U := s • (Finsupp.single 0 1 - Complex.I • zz)
          let Ustar := s • (Finsupp.single 0 1 + Complex.I • zz)
          localMul U (localMul A Ustar)) (Finsupp.single acc ph) := by
  intro L
  induction L with
  | nil => intro ph acc _; rfl
  | cons j t ih =>
    intro ph acc hplane
    simp only [List.foldl_cons]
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
      have h2 : (0 : ℝ) < 2 := by norm_num
      have hreal : ((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ)) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt h2.le]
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
    have hU_Ustar : localMul U Ustar = Finsupp.single 0 1 := by
      calc localMul U Ustar
          = (s * s) • localMul (Finsupp.single 0 1 - Complex.I • zz)
              (Finsupp.single 0 1 + Complex.I • zz) := by
            rw [localMul_smul_left, localMul_smul_right, smul_smul]
        _ = (1 / 2 : ℂ) • (Finsupp.single 0 1 + Finsupp.single 0 1) := by
            rw [hs_sq, localMul_sub_left, localMul_add_right, localMul_add_right,
                localMul_one_left, localMul_one_left, localMul_smul_left,
                localMul_one_right, localMul_smul_left,
                localMul_smul_right, smul_smul, hzz_sq, Complex.I_mul_I]
            congr 1; simp only [neg_smul, one_smul]; abel
        _ = Finsupp.single 0 1 := by
            rw [← Finsupp.single_add, Finsupp.smul_single, smul_eq_mul]
            congr 1; norm_num
    have hzz_comm_site : ∀ k : ℤ,
        localMul (Finsupp.single (pauliSite k 3) 1) (Finsupp.single acc 1) =
        (if isInPlane (acc k) then (-1 : ℂ) else 1) •
        localMul (Finsupp.single acc 1) (Finsupp.single (pauliSite k 3) 1) := by
      intro k
      have hphase : (pauliStringMul (pauliSite k 3) acc).1 =
          (if isInPlane (acc k) then (-1 : ℂ) else 1) * (pauliStringMul acc (pauliSite k 3)).1 := by
        have hS1 : (pauliSite k 3).support ⊆ (pauliSite k 3).support ∪ acc.support := Finset.subset_union_left
        have hS2 : acc.support ⊆ (pauliSite k 3).support ∪ acc.support := Finset.subset_union_right
        rw [pauliStringMul_fst_eq_prod (pauliSite k 3) acc Finset.Subset.rfl,
            pauliStringMul_fst_eq_prod acc (pauliSite k 3)
              (by rw [Finset.union_comm])]
        have hmul_eq : ∀ m : ℤ,
            pauliMulPhase ((pauliSite k 3) m) (acc m) =
            (if m = k ∧ isInPlane (acc k) then (-1 : ℂ) else 1) *
            pauliMulPhase (acc m) ((pauliSite k 3) m) := by
          intro m
          by_cases hmk : m = k
          · subst hmk
            rw [pauliSite_apply_self]
            cases acc m using Fin.cases with
            | zero => simp [isInPlane, pauliMulPhase]
            | succ a => fin_cases a <;> simp [isInPlane, pauliMulPhase]
          · rw [pauliSite_apply_ne (j := k) (a := 3) hmk]
            simp [hmk, pauliMulPhase]
        rw [Finset.prod_congr rfl fun m _ => hmul_eq m, Finset.prod_mul_distrib]
        congr 1
        by_cases hkp : isInPlane (acc k) = true
        · have hk_mem : k ∈ (pauliSite k 3).support ∪ acc.support :=
            Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (by rw [pauliSite_apply_self]; decide))
          rw [Finset.prod_eq_single k]
          · simp [hkp]
          · intro m _ hmk; simp [hmk]
          · intro h; exact absurd hk_mem h
        · simp [hkp]
      have hsnd : (pauliStringMul (pauliSite k 3) acc).2 = (pauliStringMul acc (pauliSite k 3)).2 := by
        ext m; rw [pauliStringMul_snd_apply, pauliStringMul_snd_apply]
        cases (pauliSite k 3) m using Fin.cases with
        | zero => cases acc m using Fin.cases with | zero => rfl | succ b => fin_cases b <;> rfl
        | succ a => cases acc m using Fin.cases with | zero => fin_cases a <;> rfl | succ b => fin_cases a <;> fin_cases b <;> rfl
      rw [localMul_single, localMul_single, Finsupp.smul_single, smul_eq_mul, hphase, hsnd]
      simp only [one_mul]
    have hzz_comm : localMul zz (Finsupp.single acc 1) =
        (if isInPlane (p j) != isInPlane (p (j + 1)) then (-1 : ℂ) else 1) •
        localMul (Finsupp.single acc 1) zz := by
      have hc1 := hzz_comm_site j
      have hc2 := hzz_comm_site (j + 1)
      calc localMul zz (Finsupp.single acc 1)
          = localMul (Finsupp.single (pauliSite j 3) 1)
              (localMul (Finsupp.single (pauliSite (j + 1) 3) 1) (Finsupp.single acc 1)) :=
            localMul_assoc _ _ _
        _ = (if isInPlane (acc (j + 1)) then (-1 : ℂ) else 1) •
            localMul (Finsupp.single (pauliSite j 3) 1)
              (localMul (Finsupp.single acc 1) (Finsupp.single (pauliSite (j + 1) 3) 1)) := by
            rw [hc2, localMul_smul_right]
        _ = (if isInPlane (acc (j + 1)) then (-1 : ℂ) else 1) •
            ((if isInPlane (acc j) then (-1 : ℂ) else 1) •
            localMul (Finsupp.single acc 1) zz) := by
            rw [← localMul_assoc, hc1, localMul_smul_left, localMul_assoc]
        _ = (if isInPlane (p j) != isInPlane (p (j + 1)) then (-1 : ℂ) else 1) •
            localMul (Finsupp.single acc 1) zz := by
            rw [smul_smul, hplane j, hplane (j + 1)]
            congr 1
            cases isInPlane (p j) <;> cases isInPlane (p (j + 1)) <;> norm_num
    have hstep_single : localMul U (localMul (Finsupp.single acc ph) Ustar) =
        Finsupp.single
          (if isInPlane (p j) != isInPlane (p (j + 1)) then
            (pauliStringMul (pauliStringMul acc (pauliSite j 3)).2 (pauliSite (j + 1) 3)).2
           else acc)
          (if isInPlane (p j) != isInPlane (p (j + 1)) then
            ph * Complex.I * (pauliStringMul acc (pauliSite j 3)).1 *
              (pauliStringMul (pauliStringMul acc (pauliSite j 3)).2 (pauliSite (j + 1) 3)).1
           else ph) := by
      have hacc_smul : Finsupp.single acc ph = ph • Finsupp.single acc 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hpull_ph : localMul U (localMul (Finsupp.single acc ph) Ustar) =
          ph • localMul U (localMul (Finsupp.single acc 1) Ustar) := by
        simp only [U, Ustar, hacc_smul, localMul_smul_left, localMul_smul_right, smul_smul]
        congr 1; ring
      rw [hpull_ph]
      by_cases hb : (isInPlane (p j) != isInPlane (p (j + 1))) = true
      · simp only [hb, ↓reduceIte] at hzz_comm ⊢
        have hUA : localMul U (Finsupp.single acc 1) =
            localMul (Finsupp.single acc 1) Ustar := by
          simp only [U, Ustar, localMul_smul_left, localMul_smul_right]
          congr 1
          rw [localMul_sub_left, localMul_add_right, localMul_one_left, localMul_one_right,
              localMul_smul_left, localMul_smul_right, hzz_comm, smul_smul]
          norm_num
        have hconj : localMul U (localMul (Finsupp.single acc 1) Ustar) =
            Complex.I • localMul (Finsupp.single acc 1) zz := by
          rw [← localMul_assoc, hUA, localMul_assoc]
          have hUstar_sq : localMul Ustar Ustar = Complex.I • zz := by
            calc localMul Ustar Ustar
                = (s * s) • localMul (Finsupp.single 0 1 + Complex.I • zz)
                    (Finsupp.single 0 1 + Complex.I • zz) := by
                  rw [localMul_smul_left, localMul_smul_right, smul_smul]
              _ = (1 / 2 : ℂ) • ((2 * Complex.I) • zz) := by
                  rw [hs_sq, localMul_add_left, localMul_add_right, localMul_add_right,
                      localMul_one_left, localMul_one_left, localMul_one_right,
                      localMul_smul_left, localMul_smul_right,
                      smul_smul, hzz_sq, Complex.I_mul_I]
                  have h1 : Finsupp.single (0 : PauliStringInf) (1 : ℂ) +
                      (-1 : ℂ) • Finsupp.single (0 : PauliStringInf) (1 : ℂ) = 0 := by
                    rw [Finsupp.smul_single, smul_eq_mul, mul_one, ← Finsupp.single_add]
                    convert Finsupp.single_zero _; ring
                  rw [show Finsupp.single (0 : PauliStringInf) (1 : ℂ) + Complex.I • zz +
                        (Complex.I • zz + (-1 : ℂ) • Finsupp.single (0 : PauliStringInf) (1 : ℂ)) =
                      (Finsupp.single (0 : PauliStringInf) (1 : ℂ) +
                        (-1 : ℂ) • Finsupp.single (0 : PauliStringInf) (1 : ℂ)) +
                        (Complex.I • zz + Complex.I • zz) by abel,
                      h1, zero_add, ← add_smul]
                  congr 2; ring
              _ = Complex.I • zz := by rw [smul_smul]; congr 1; ring
          rw [hUstar_sq, localMul_smul_right]
        rw [hconj, smul_smul]
        rw [← localMul_assoc, localMul_single, localMul_single,
            Finsupp.smul_single, smul_eq_mul]
        congr 1; ring
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, one_smul] at hzz_comm ⊢
        have hUA : localMul U (Finsupp.single acc 1) =
            localMul (Finsupp.single acc 1) U := by
          simp only [U, localMul_smul_left, localMul_smul_right]
          congr 1
          rw [localMul_sub_left, localMul_sub_right, localMul_one_left, localMul_one_right,
              localMul_smul_left, localMul_smul_right, hzz_comm]
        rw [← localMul_assoc, hUA, localMul_assoc, hU_Ustar, localMul_one_right,
            Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hb : (isInPlane (p j) != isInPlane (p (j + 1))) = true
    · simp only [hb, ↓reduceIte] at hstep_single ⊢
      have hplane' : ∀ m, isInPlane ((pauliStringMul (pauliStringMul acc (pauliSite j 3)).2
          (pauliSite (j + 1) 3)).2 m) = isInPlane (p m) := fun m => by
        rw [pauliStringMul_pauliSite_z_inPlane, pauliStringMul_pauliSite_z_inPlane, hplane m]
      rw [hstep_single]
      exact ih _ _ hplane'
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstep_single ⊢
      rw [hstep_single]
      exact ih ph acc hplane


end StrongETHCircuits
