import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import StrongETHCircuits.GapAndHolder.Part05

open scoped BigOperators Matrix ComplexConjugate
namespace StrongETHCircuits

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
local instance : IsDomain (ZMod 2) := NoZeroDivisors.to_isDomain _
/-- Mutual 3-predicate induction: for all `isSignedBase4 m`,
    `q(2m, m) = q(4m+1, 2m) = q(4m-1, 2m) = 1`. -/
lemma qCoeff_signedBase4_triple :
    ∀ m : ℕ, isSignedBase4 m →
      qCoeff (2 * m) (m : ℤ) = 1 ∧
      qCoeff (4 * m + 1) (2 * m : ℤ) = 1 ∧
      qCoeff (4 * m - 1) (2 * m : ℤ) = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    cases m with
    | zero => exact absurd hm isSignedBase4_zero
    | succ m' =>
      rw [isSignedBase4_unfold _ (by omega)] at hm
      rcases hm with h1 | ⟨h0, hsub⟩ | ⟨h1', hsub⟩ | ⟨h3, hsub⟩
      · have hm'0 : m' = 0 := by omega
        subst hm'0
        have hq21 : qCoeff 2 1 = 1 := by
          change qCoeff (2 * 1) (2 * 0 + 1) = 1
          rw [qCoeff_even_odd 1 0 (by omega)]; simp [qCoeff]
        have hq32 : qCoeff 3 2 = 1 := by
          change qCoeff (2 * 1 + 1) (2 * 1) = 1
          rw [qCoeff_odd_even 1 1 (by omega), hq21]; simp [qCoeff]
        have hq52 : qCoeff 5 2 = 1 := by
          change qCoeff (2 * 2 + 1) (2 * 1) = 1
          rw [qCoeff_odd_even 2 1 (by omega)]
          have hq31 : qCoeff (2 + 1) 1 = 0 := by
            change qCoeff (2 * 1 + 1) (2 * 0 + 1) = 0
            rw [qCoeff_odd_odd 1 0]
          rw [hq31, zero_add, hq21]
        exact ⟨hq21, hq52, hq32⟩
      · set r := (m' + 1) / 4
        have hr_lt : r < m' + 1 := by omega
        have hm_eq : m' + 1 = 4 * r := by omega
        have hr_pos : 1 ≤ r := by
          by_contra hr0; push Not at hr0
          have : r = 0 := by omega
          rw [this] at hsub; exact isSignedBase4_zero hsub
        obtain ⟨hA, hB, hC⟩ := ih r hr_lt hsub
        rw [hm_eq]
        refine ⟨?_, ?_, ?_⟩
        · rw [show ((4 * r : ℕ) : ℤ) = 2 * (2 * (r : ℤ)) by push_cast; ring,
              qCoeff_even_even (4 * r) (2 * r) (by omega),
              show 4 * r = 2 * (2 * r) by ring,
              qCoeff_even_even (2 * r) r (by omega), hA]
        · rw [show 4 * (4 * r) + 1 = 2 * (8 * r) + 1 by ring,
              show (2 * (4 * r : ℕ) : ℤ) = 2 * (4 * (r : ℤ)) by push_cast; ring,
              qCoeff_odd_even (8 * r) (4 * r) (by omega),
              show 8 * r + 1 = 2 * (4 * r) + 1 by ring,
              show 4 * (r : ℤ) = 2 * (2 * (r : ℤ)) by ring,
              qCoeff_odd_even (4 * r) (2 * r) (by omega),
              show 8 * r = 2 * (4 * r) by ring,
              qCoeff_even_even (4 * r) (2 * r) (by omega),
              add_assoc, zmod2_add_self, add_zero, hB]
        · rw [show 4 * (4 * r) - 1 = 2 * (8 * r - 1) + 1 by omega,
              show (2 * (4 * r : ℕ) : ℤ) = 2 * (4 * (r : ℤ)) by push_cast; ring,
              qCoeff_odd_even (8 * r - 1) (4 * r) (by omega),
              show (8 * r - 1) + 1 = 2 * (4 * r) by omega,
              show 4 * (r : ℤ) = 2 * (2 * (r : ℤ)) by ring,
              qCoeff_even_even (4 * r) (2 * r) (by omega),
              show 8 * r - 1 = 2 * (4 * r - 1) + 1 by omega,
              qCoeff_odd_even (4 * r - 1) (2 * r) (by omega),
              show (4 * r - 1) + 1 = 4 * r by omega,
              ← add_assoc, zmod2_add_self, zero_add, hC]
      · set r := (m' + 1) / 4
        have hr_lt : r < m' + 1 := by omega
        have hm_eq : m' + 1 = 4 * r + 1 := by omega
        have hr_pos : 1 ≤ r := by
          by_contra hr0; push Not at hr0
          have : r = 0 := by omega
          rw [this] at hsub; exact isSignedBase4_zero hsub
        obtain ⟨_, hB, _⟩ := ih r hr_lt hsub
        rw [hm_eq]
        refine ⟨?_, ?_, ?_⟩
        · rw [show ((4 * r + 1 : ℕ) : ℤ) = 2 * (2 * (r : ℤ)) + 1 by push_cast; ring,
              qCoeff_even_odd (4 * r + 1) (2 * r) (by omega)]
          have h0 : qCoeff (4 * r + 1) (2 * (r : ℤ) + 1) = 0 := by
            rw [show 4 * r + 1 = 2 * (2 * r) + 1 by ring, qCoeff_odd_odd]
          rw [h0, add_zero, hB]
        · rw [show 4 * (4 * r + 1) + 1 = 2 * (8 * r + 2) + 1 by ring,
              show (2 * (4 * r + 1 : ℕ) : ℤ) = 2 * (4 * (r : ℤ) + 1) by push_cast; ring,
              qCoeff_odd_even (8 * r + 2) (4 * r + 1) (by omega),
              show (8 * r + 2) + 1 = 2 * (4 * r + 1) + 1 by ring,
              show 4 * (r : ℤ) + 1 = 2 * (2 * (r : ℤ)) + 1 by ring,
              qCoeff_odd_odd (4 * r + 1) (2 * r), zero_add,
              show 8 * r + 2 = 2 * (4 * r + 1) by ring,
              qCoeff_even_odd (4 * r + 1) (2 * r) (by omega)]
          have h0 : qCoeff (4 * r + 1) (2 * (r : ℤ) + 1) = 0 := by
            rw [show 4 * r + 1 = 2 * (2 * r) + 1 by ring, qCoeff_odd_odd]
          rw [h0, add_zero, hB]
        · rw [show 4 * (4 * r + 1) - 1 = 2 * (8 * r + 1) + 1 by omega,
              show (2 * (4 * r + 1 : ℕ) : ℤ) = 2 * (4 * (r : ℤ) + 1) by push_cast; ring,
              qCoeff_odd_even (8 * r + 1) (4 * r + 1) (by omega),
              show (8 * r + 1) + 1 = 2 * (4 * r + 1) by ring,
              show 4 * (r : ℤ) + 1 = 2 * (2 * (r : ℤ)) + 1 by ring,
              qCoeff_even_odd (4 * r + 1) (2 * r) (by omega),
              show 8 * r + 1 = 2 * (4 * r) + 1 by ring,
              qCoeff_odd_odd (4 * r) (2 * r), add_zero]
          have h0 : qCoeff (4 * r + 1) (2 * (r : ℤ) + 1) = 0 := by
            rw [show 4 * r + 1 = 2 * (2 * r) + 1 by ring, qCoeff_odd_odd]
          rw [h0, add_zero, hB]
      · set r := (m' + 1 + 1) / 4
        have hr_lt : r < m' + 1 := by omega
        have hm_eq : m' + 1 = 4 * r - 1 := by omega
        have hr_pos : 1 ≤ r := by
          by_contra hr0; push Not at hr0
          have : r = 0 := by omega
          rw [this] at hsub; exact isSignedBase4_zero hsub
        obtain ⟨_, _, hC⟩ := ih r hr_lt hsub
        rw [hm_eq]
        have h0_sub : qCoeff (4 * r - 1) (2 * (r : ℤ) - 1) = 0 := by
          rw [show 4 * r - 1 = 2 * (2 * r - 1) + 1 by omega,
              show 2 * (r : ℤ) - 1 = 2 * ((r : ℤ) - 1) + 1 by ring,
              qCoeff_odd_odd]
        have h2r : 2 * (r : ℤ) - 1 + 1 = 2 * (r : ℤ) := by ring
        refine ⟨?_, ?_, ?_⟩
        · rw [show ((4 * r - 1 : ℕ) : ℤ) = 2 * (2 * (r : ℤ) - 1) + 1 by omega,
              qCoeff_even_odd (4 * r - 1) (2 * r - 1) (by omega),
              h0_sub, zero_add, h2r, hC]
        · rw [show 4 * (4 * r - 1) + 1 = 2 * (8 * r - 2) + 1 by omega,
              show (2 * (4 * r - 1 : ℕ) : ℤ) = 2 * (4 * (r : ℤ) - 1) by omega,
              qCoeff_odd_even (8 * r - 2) (4 * r - 1) (by omega),
              show (8 * r - 2) + 1 = 2 * (4 * r - 1) + 1 by omega,
              show 4 * (r : ℤ) - 1 = 2 * (2 * (r : ℤ) - 1) + 1 by omega,
              qCoeff_odd_odd (4 * r - 1) (2 * r - 1), zero_add,
              show 8 * r - 2 = 2 * (4 * r - 1) by omega,
              qCoeff_even_odd (4 * r - 1) (2 * r - 1) (by omega),
              h0_sub, zero_add, h2r, hC]
        · rw [show 4 * (4 * r - 1) - 1 = 2 * (8 * r - 3) + 1 by omega,
              show (2 * (4 * r - 1 : ℕ) : ℤ) = 2 * (4 * (r : ℤ) - 1) by omega,
              qCoeff_odd_even (8 * r - 3) (4 * r - 1) (by omega),
              show (8 * r - 3) + 1 = 2 * (4 * r - 1) by omega,
              show 4 * (r : ℤ) - 1 = 2 * (2 * (r : ℤ) - 1) + 1 by omega,
              qCoeff_even_odd (4 * r - 1) (2 * r - 1) (by omega),
              show 8 * r - 3 = 2 * (4 * r - 2) + 1 by omega,
              qCoeff_odd_odd (4 * r - 2) (2 * r - 1), add_zero,
              h0_sub, zero_add, h2r, hC]

/-- Subset sum difference `∑_{a ∈ A} 4^a - ∑_{a ∈ B} 4^a` has `isSignedBase4 |d|` for `A ≠ B`. -/
lemma isSignedBase4_of_subset_diff :
    ∀ (K : ℕ) (A B : Fin K → Bool), A ≠ B →
      isSignedBase4 ((∑ i : Fin K, ((if A i then (4 : ℤ) ^ i.val else 0) -
                                     (if B i then (4 : ℤ) ^ i.val else 0))).natAbs)
  | 0, A, B, hne => absurd (funext fun i => i.elim0) hne
  | K + 1, A, B, hne => by
    rw [Fin.sum_univ_succ]
    set d_tail : ℤ := ∑ i : Fin K,
      ((if A i.succ then (4 : ℤ) ^ i.val else 0) - (if B i.succ then (4 : ℤ) ^ i.val else 0))
    have htail_eq : ∑ i : Fin K,
        ((if A i.succ then (4 : ℤ) ^ i.succ.val else 0) -
         (if B i.succ then (4 : ℤ) ^ i.succ.val else 0)) = 4 * d_tail := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ']
      cases A i.succ <;> cases B i.succ <;> simp
    rw [htail_eq]
    have hd_eq : (if A 0 then (4 : ℤ) ^ (0 : Fin (K + 1)).val else 0) -
        (if B 0 then (4 : ℤ) ^ (0 : Fin (K + 1)).val else 0) + 4 * d_tail =
        4 * d_tail + ((if A 0 then 1 else 0) - (if B 0 then 1 else 0)) := by
      simp only [Fin.val_zero, pow_zero]; ring
    rw [hd_eq]
    by_cases htail_eq0 : A ∘ Fin.succ = B ∘ Fin.succ
    · have h0_ne : A 0 ≠ B 0 := by
        intro h0eq
        apply hne; funext i
        refine Fin.cases h0eq ?_ i
        intro j; exact congrFun htail_eq0 j
      have hd0 : d_tail = 0 := by
        dsimp [d_tail]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : A i.succ = B i.succ := congrFun htail_eq0 i
        rw [this, sub_self]
      rw [hd0, mul_zero, zero_add]
      cases hA : A 0 <;> cases hB : B 0
      · exact absurd (hA.trans hB.symm) h0_ne
      · simpa using isSignedBase4_one
      · simpa using isSignedBase4_one
      · exact absurd (hA.trans hB.symm) h0_ne
    · have hsb : isSignedBase4 d_tail.natAbs :=
        isSignedBase4_of_subset_diff K (A ∘ Fin.succ) (B ∘ Fin.succ) htail_eq0
      have hd_ne : d_tail ≠ 0 := by
        intro hz; rw [hz] at hsb; exact isSignedBase4_zero hsb
      have hnat_4 : ∀ (a : ℤ) (e : ℤ), e = 0 ∨ e = 1 ∨ e = -1 →
          isSignedBase4 a.natAbs → isSignedBase4 (4 * a + e).natAbs := by
        intro a e he hsb'
        have ha_ne : a ≠ 0 := by intro hz; rw [hz] at hsb'; exact isSignedBase4_zero hsb'
        have h1 : 1 ≤ a.natAbs := by omega
        have hpos_rhs : (4 * a + e).natAbs ≠ 0 := by rcases he with rfl | rfl | rfl <;> omega
        rw [isSignedBase4_unfold _ hpos_rhs]
        rcases he with rfl | rfl | rfl
        · right; left
          refine ⟨by omega, ?_⟩
          have : (4 * a + 0).natAbs / 4 = a.natAbs := by omega
          rwa [this]
        · by_cases hpos : 0 < a
          · right; right; left
            refine ⟨by omega, ?_⟩
            have : (4 * a + 1).natAbs / 4 = a.natAbs := by omega
            rwa [this]
          · right; right; right
            refine ⟨by omega, ?_⟩
            have : ((4 * a + 1).natAbs + 1) / 4 = a.natAbs := by omega
            rwa [this]
        · by_cases hpos : 0 < a
          · right; right; right
            refine ⟨by omega, ?_⟩
            have : ((4 * a + -1).natAbs + 1) / 4 = a.natAbs := by omega
            rwa [this]
          · right; right; left
            refine ⟨by omega, ?_⟩
            have : (4 * a + -1).natAbs / 4 = a.natAbs := by omega
            rwa [this]
      apply hnat_4 d_tail ((if A 0 then 1 else 0) - (if B 0 then 1 else 0)) _ hsb
      cases A 0 <;> cases B 0 <;> simp
/-- Frobenius squaring on `𝔽₂[y^{±1}]`: `(sqF2 v)(2j) = v(j)` and `(sqF2 v)(2j+1) = 0`. -/
noncomputable def sqF2 (v : ℤ →₀ ZMod 2) : ℤ →₀ ZMod 2 :=
  v.mapDomain (fun j => 2 * j)

lemma sqF2_apply_even (v : ℤ →₀ ZMod 2) (j : ℤ) :
    sqF2 v (2 * j) = v j := by
  unfold sqF2
  refine Finsupp.induction_linear v (by simp)
    (fun a b ha hb => by rw [Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb])
    (fun i c => by
      rw [Finsupp.mapDomain_single, Finsupp.single_apply, Finsupp.single_apply]
      congr 1; exact propext ⟨fun h => by omega, fun h => by subst h; rfl⟩)

lemma sqF2_apply_odd (v : ℤ →₀ ZMod 2) (j : ℤ) :
    sqF2 v (2 * j + 1) = 0 := by
  unfold sqF2
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨a, ha⟩
  dsimp at ha
  omega

lemma sqF2_add (u v : ℤ →₀ ZMod 2) : sqF2 (u + v) = sqF2 u + sqF2 v :=
  Finsupp.mapDomain_add

lemma sqF2_zero : sqF2 0 = 0 := Finsupp.mapDomain_zero

lemma sqF2_single0 : sqF2 (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  unfold sqF2; simp [Finsupp.mapDomain_single]

lemma mulT_sq_apply (v : ℤ →₀ ZMod 2) (k : ℤ) :
    mulT (mulT v) k = v (k - 2) + v k + v (k + 2) := by
  simp only [mulT_apply]
  have h1 : k - 1 - 1 = k - 2 := by ring
  have h2 : k - 1 + 1 = k := by ring
  have h3 : k + 1 - 1 = k := by ring
  have h4 : k + 1 + 1 = k + 2 := by ring
  rw [h1, h2, h3, h4]
  have hz : ∀ x : ZMod 2, x + x = 0 := zmod2_add_self
  calc v (k - 2) + v (k - 1) + v k + (v (k - 1) + v k + v (k + 1)) +
       (v k + v (k + 1) + v (k + 2))
      = v (k - 2) + v k + v (k + 2) + (v (k - 1) + v (k - 1)) +
        (v k + v k) + (v (k + 1) + v (k + 1)) := by abel
    _ = v (k - 2) + v k + v (k + 2) := by simp [hz]

lemma sqF2_mulT (v : ℤ →₀ ZMod 2) :
    sqF2 (mulT v) = mulT (mulT (sqF2 v)) := by
  ext k
  rw [mulT_sq_apply]
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by ring,
        show 2 * j - 2 = 2 * (j - 1) by ring,
        show 2 * j + 2 = 2 * (j + 1) by ring,
        sqF2_apply_even, sqF2_apply_even, sqF2_apply_even, sqF2_apply_even,
        mulT_apply]
  · rw [show 2 * j + 1 - 2 = 2 * (j - 1) + 1 by ring,
        show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring,
        sqF2_apply_odd, sqF2_apply_odd, sqF2_apply_odd, sqF2_apply_odd,
        add_zero, add_zero]

/-- `qCoeff` matches the `x`-component of `cliffStep^[n](0, δ_0)`. -/
lemma cliffStep_Z0_fst_eq_qCoeff (n : ℕ) (k : ℤ) :
    (cliffStep^[n] (0, Finsupp.single 0 1)).1 k = qCoeff n k := by
  let x : ℕ → (ℤ →₀ ZMod 2) := fun m => (cliffStep^[m] (0, Finsupp.single 0 1)).1
  have hx1 : x 1 = Finsupp.single 0 1 := by simp [x, cliffStep]
  have hx_rec : ∀ m : ℕ, x (m + 2) = mulT (x (m + 1)) + x m := by
    intro m
    dsimp only [x]
    rw [show m + 2 = (m + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    set u := (cliffStep^[m] (0, Finsupp.single 0 1)).1
    set v := (cliffStep^[m] (0, Finsupp.single 0 1)).2
    have hstep : (cliffStep (cliffStep (u, v))).1 = u + v + (mulT u + (mulT v + v)) := by
      simp [cliffStep]
    change (cliffStep (cliffStep (u, v))).1 = mulT (u + v) + u
    rw [hstep, mulT_add]
    have hz : v + v = 0 := f2_add_self v
    calc u + v + (mulT u + (mulT v + v))
        = mulT u + mulT v + u + (v + v) := by abel
      _ = mulT u + mulT v + u := by rw [hz, add_zero]
  have hx_rec2 : ∀ m : ℕ, x (m + 4) = mulT (mulT (x (m + 2))) + x m := by
    intro m
    have h1 := hx_rec (m + 2)
    have h2 := hx_rec (m + 1)
    have h3 := hx_rec m
    rw [h1, h2, mulT_add]
    have hz : mulT (x (m + 1)) + x (m + 2) = x m := by
      rw [h3]
      calc mulT (x (m + 1)) + (mulT (x (m + 1)) + x m)
          = (mulT (x (m + 1)) + mulT (x (m + 1))) + x m := by abel
        _ = x m := by rw [f2_add_self, zero_add]
    calc mulT (mulT (x (m + 2))) + mulT (x (m + 1)) + x (m + 2)
        = mulT (mulT (x (m + 2))) + (mulT (x (m + 1)) + x (m + 2)) := by abel
      _ = mulT (mulT (x (m + 2))) + x m := by rw [hz]
  have hx_even : ∀ d : ℕ, x (2 * d) = mulT (sqF2 (x d)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      match d with
      | 0 => simp [x, sqF2_zero, mulT_zero]
      | 1 =>
        have : x 2 = mulT (x 1) + x 0 := hx_rec 0
        rw [show 2 * 1 = 2 by rfl, this, hx1]
        simp [x, sqF2_single0]
      | d' + 2 =>
        have hstep := hx_rec2 (2 * d')
        rw [show 2 * (d' + 2) = 2 * d' + 4 by omega, hstep,
            show 2 * d' + 2 = 2 * (d' + 1) by omega,
            ih (d' + 1) (by omega), ih d' (by omega),
            hx_rec d', sqF2_add, mulT_add, sqF2_mulT]
  have hx_odd : ∀ d : ℕ, x (2 * d + 1) = sqF2 (x (d + 1) + x d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      match d with
      | 0 =>
        rw [show 2 * 0 + 1 = 1 by rfl, hx1]
        simp [x, sqF2_single0]
      | 1 =>
        have h2 : x 2 = mulT (Finsupp.single 0 1) := by
          have := hx_rec 0; rw [hx1] at this; simpa [x] using this
        have h3 : x 3 = mulT (mulT (Finsupp.single 0 1)) + Finsupp.single 0 1 := by
          have := hx_rec 1; rw [this, h2, hx1]
        rw [show 2 * 1 + 1 = 3 by rfl, h3, h2, hx1,
            sqF2_add, sqF2_mulT, sqF2_single0]
      | d' + 2 =>
        have hstep := hx_rec2 (2 * d' + 1)
        rw [show 2 * (d' + 2) + 1 = 2 * d' + 1 + 4 by omega, hstep,
            show 2 * d' + 1 + 2 = 2 * (d' + 1) + 1 by omega,
            ih (d' + 1) (by omega), ih d' (by omega),
            ← sqF2_mulT, ← sqF2_add,
            hx_rec (d' + 1), hx_rec d', mulT_add]
        congr 1; abel
  -- Now prove x m j = qCoeff m j by strong induction on m
  suffices h : ∀ m : ℕ, ∀ j : ℤ, x m j = qCoeff m j from h n k
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro j
    match m with
    | 0 => simp [x, qCoeff]
    | 1 => rw [hx1]; simp [qCoeff, Finsupp.single_apply, eq_comm]
    | m' + 2 =>
      rcases Nat.even_or_odd (m' + 2) with ⟨d, hd⟩ | ⟨d, hd⟩
      · have hd_eq : m' + 2 = 2 * d := by omega
        have hd_pos : 1 ≤ d := by omega
        rw [hd_eq, hx_even d, mulT_apply]
        rcases Int.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [show r + r = 2 * r by ring,
              show 2 * r - 1 = 2 * (r - 1) + 1 by ring,
              show 2 * r + 1 = 2 * r + 1 by rfl,
              sqF2_apply_odd, sqF2_apply_even, sqF2_apply_odd,
              zero_add, add_zero, ih d (by omega), qCoeff_even_even d r hd_pos]
        · rw [show 2 * r + 1 - 1 = 2 * r by ring,
              show 2 * r + 1 + 1 = 2 * (r + 1) by ring,
              sqF2_apply_even, sqF2_apply_odd, sqF2_apply_even,
              add_zero, ih d (by omega), ih d (by omega),
              qCoeff_even_odd d r hd_pos]
      · have hd_eq : m' + 2 = 2 * d + 1 := by omega
        have hd_pos : 1 ≤ d := by omega
        rw [hd_eq, hx_odd d]
        rcases Int.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [show r + r = 2 * r by ring, sqF2_apply_even, Finsupp.add_apply,
              ih (d + 1) (by omega), ih d (by omega),
              qCoeff_odd_even d r hd_pos]
        · rw [sqF2_apply_odd, qCoeff_odd_odd d r]

/-- `Z_0` bound for any `K : ℕ`: `‖ω(Z_0)‖ ≤ 2^{-K/2} + (8/15) |s| (16^K - 1)`. -/
lemma holder_Z0_for_K (s : ℝ) (ω : InfChainState)
    (hinv : isTau2Shift2Invariant (Real.pi / 4 + s) ω) (K : ℕ) :
    ‖ω.toFun pauliZ0‖ ≤
      1 / Real.sqrt ((2 : ℝ) ^ K) + (8 / 15 : ℝ) * |s| * ((16 : ℝ) ^ K - 1) := by
  let N := 2 ^ K
  let bits : Fin N → Fin K → Bool := fun i a => i.val.testBit a.val
  let mOf : Fin N → ℤ := fun i => ∑ a : Fin K, if bits i a then (4 : ℤ) ^ a.val else 0
  let shiftBase : ℤ := ∑ a : Fin K, (4 : ℤ) ^ a.val
  let tOf : Fin N → ℤ := fun i => 4 * mOf i - 2 * shiftBase
  have hbits_inj : Function.Injective bits := by
    intro i j hij
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < K
    · exact congrFun hij ⟨b, hb⟩
    · have hi : i.val < 2 ^ K := i.isLt
      have hj : j.val < 2 ^ K := j.isLt
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega)))]
  have hhex : ∀ i : Fin N,
      ∃ (q : PauliStringInf) (ph : ℂ),
        ‖ph‖ = 1 ∧ starRingEnd ℂ ph = ph ∧
        toSymp q = (if 0 ≤ tOf i then cliffStep^[(tOf i).natAbs] (toSymp (pauliSite 0 3))
                    else cliffStepInv^[(tOf i).natAbs] (toSymp (pauliSite 0 3))) ∧
        ‖ω.toFun (Finsupp.single q ph) - ω.toFun pauliZ0‖ ≤ 2 * |s| * ((tOf i : ℤ) : ℝ) ^ 2 :=
    fun i => exists_tau_even_approx s ω hinv (pauliSite 0 3)
      sum_light_cone_Z0_fwd sum_light_cone_Z0_bwd (tOf i)
      ⟨2 * mOf i - shiftBase, by dsimp [tOf]; ring⟩
  choose q0 ph0 hph0 hreal0 hsymp0 hdiff0 using hhex
  let q : Fin N → PauliStringInf := fun i => shiftPauli (2 * mOf i) (q0 i)
  have havg := clique_avg_bound (by positivity : 0 < N) ω pauliZ0
    (fun i => 2 * |s| * ((tOf i : ℤ) : ℝ) ^ 2) q ph0 hph0 hreal0
    (fun i j hne => by
      have hbits_ne : bits i ≠ bits j := fun h => hne (hbits_inj h)
      set d : ℤ := mOf i - mOf j
      have hd_eq : d = ∑ a : Fin K,
          ((if bits i a then (4 : ℤ) ^ a.val else 0) -
           (if bits j a then (4 : ℤ) ^ a.val else 0)) := by
        dsimp [d, mOf]; rw [Finset.sum_sub_distrib]
      have hsb : isSignedBase4 d.natAbs := by
        rw [hd_eq]; exact isSignedBase4_of_subset_diff K (bits i) (bits j) hbits_ne
      have hd_ne : d ≠ 0 := by intro hz; rw [hz] at hsb; exact isSignedBase4_zero hsb
      have hcore : ∀ {a b : Fin N}, mOf b < mOf a →
          isSignedBase4 (mOf a - mOf b).natAbs →
          sympForm (toSymp (q a)) (toSymp (q b)) 0 = 1 := by
        intro a b hba hsb_ab
        have hshift : sympForm (toSymp (q a)) (toSymp (q b)) 0 =
            sympForm (toSymp (q0 a)) (toSymp (q0 b)) (2 * mOf a - 2 * mOf b) := by
          have hfL : ∀ (x y : ℤ →₀ ZMod 2) (d c : ℤ), f2Pair (shiftF2 d x) y c = f2Pair x y (c + d) := by
            intro x y d c
            have hsupp : (shiftF2 d x).support = x.support.image (· + d) := by
              ext j; simp only [Finsupp.mem_support_iff, shiftF2_apply, Finset.mem_image]
              exact ⟨fun h => ⟨j - d, h, by omega⟩, fun ⟨i, hi, h⟩ => by subst h; simpa using hi⟩
            unfold f2Pair
            rw [hsupp, Finset.sum_image (fun a _ b _ h => by omega)]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [shiftF2_apply, add_sub_cancel_right]
            congr 1; congr 1; ring
          dsimp only [q]
          simp only [toSymp_shiftPauli]
          unfold sympForm
          simp only [f2Pair_shiftF2_right, hfL, zero_add]
          rw [show 2 * mOf a + -(2 * mOf b) = 2 * mOf a - 2 * mOf b by ring]
        rw [hshift, hsymp0 a, hsymp0 b, sympForm_cliffStep_even_diff]
        have hpos : 0 ≤ tOf a - tOf b := by dsimp [tOf]; omega
        simp only [hpos, ↓reduceIte, toSymp_pauliSite, pauliXBit, pauliZBit, Finsupp.single_zero]
        have hnat : (tOf a - tOf b).natAbs = 4 * (mOf a - mOf b).natAbs := by dsimp [tOf]; omega
        rw [hnat]
        unfold sympForm
        have h1 : f2Pair (cliffStep^[4 * (mOf a - mOf b).natAbs] (0, Finsupp.single 0 1)).1
            (Finsupp.single 0 1) (2 * mOf a - 2 * mOf b) =
            qCoeff (4 * (mOf a - mOf b).natAbs) (2 * ((mOf a - mOf b).natAbs : ℤ)) := by
          have hsym_Z0 : ∀ m : ℕ,
              (∀ j : ℤ, (cliffStep^[m] (0, Finsupp.single 0 1)).1 (-j) =
                        (cliffStep^[m] (0, Finsupp.single 0 1)).1 j) ∧
              (∀ j : ℤ, (cliffStep^[m] (0, Finsupp.single 0 1)).2 (-j) =
                        (cliffStep^[m] (0, Finsupp.single 0 1)).2 j) := by
            intro m; induction m with
            | zero => exact ⟨fun _ => rfl, fun j => by simp [Finsupp.single_apply, eq_comm]⟩
            | succ m ih =>
              rw [Function.iterate_succ_apply']
              have hmulT_sym : ∀ v : ℤ →₀ ZMod 2, (∀ j, v (-j) = v j) →
                  ∀ j, mulT v (-j) = mulT v j := by
                intro v hv j; simp only [mulT_apply]
                rw [show -j - 1 = -(j + 1) by ring, show -j + 1 = -(j - 1) by ring, hv, hv, hv]
                abel
              refine ⟨fun j => ?_, fun j => ?_⟩
              · dsimp only [cliffStep]; simp only [Finsupp.add_apply, ih.1 j, ih.2 j]
              · dsimp only [cliffStep]; simp only [Finsupp.add_apply, hmulT_sym _ ih.1 j,
                  hmulT_sym _ ih.2 j, ih.2 j]
          rw [← f2Pair_swap _ (Finsupp.single 0 1) (2 * mOf a - 2 * mOf b)]
          change (Finsupp.single 0 (1 : ZMod 2)).sum (fun j v =>
            v * (cliffStep^[4 * (mOf a - mOf b).natAbs] (0, Finsupp.single 0 1)).1
              (j + -(2 * mOf a - 2 * mOf b))) = _
          rw [Finsupp.sum_single_index (by simp), one_mul, zero_add]
          rw [(hsym_Z0 _).1 (2 * mOf a - 2 * mOf b), cliffStep_Z0_fst_eq_qCoeff]
          congr 1; omega
        have h2 : f2Pair (cliffStep^[4 * (mOf a - mOf b).natAbs] (0, Finsupp.single 0 1)).2 0
            (2 * mOf a - 2 * mOf b) = 0 := by simp [f2Pair]
        rw [h1, h2, add_zero]
        have hpos_d : 1 ≤ (mOf a - mOf b).natAbs := by omega
        rw [show 4 * (mOf a - mOf b).natAbs = 2 * (2 * (mOf a - mOf b).natAbs) by ring,
            qCoeff_even_even (2 * (mOf a - mOf b).natAbs) ((mOf a - mOf b).natAbs : ℤ) (by omega),
            (qCoeff_signedBase4_triple _ hsb_ab).1]
      have hsymp : sympForm (toSymp (q i)) (toSymp (q j)) 0 = 1 := by
        rcases lt_or_gt_of_ne hd_ne with hneg | hpos
        · have := hcore (a := j) (b := i) (by omega) (by
            have : (mOf j - mOf i).natAbs = d.natAbs := by dsimp [d]; omega
            rwa [this])
          rwa [← sympForm_swap, neg_zero] at this
        · exact hcore (by omega) hsb
      have hbase := pauli_single_anticomm_of_sympForm (q i) (q j) 0 hsymp
      have hsh0 : shiftPauli 0 (q j) = q j := by ext k; simp [shiftPauli_apply]
      rw [neg_zero, hsh0] at hbase
      have hs1 : Finsupp.single (q i) (ph0 i) = ph0 i • Finsupp.single (q i) (1 : ℂ) := by
        simp [Finsupp.smul_single]
      have hs2 : Finsupp.single (q j) (ph0 j) = ph0 j • Finsupp.single (q j) (1 : ℂ) := by
        simp [Finsupp.smul_single]
      rw [hs1, hs2, localMul_smul_left, localMul_smul_right, localMul_smul_left,
          localMul_smul_right, smul_smul, smul_smul, mul_comm (ph0 j) (ph0 i)]
      exact eq_neg_of_add_eq_zero_left (by rw [← smul_add, hbase, smul_zero]))
    (fun i => by
      have heq : ω.toFun (Finsupp.single (q i) (ph0 i)) = ω.toFun (Finsupp.single (q0 i) (ph0 i)) := by
        dsimp [q]; rw [← shiftOpInf_single]
        exact state_shiftInf_even_eq hinv (mOf i) _
      rw [heq]; exact hdiff0 i)
  have hsum_sq : ∑ i : Fin N, ((tOf i : ℤ) : ℝ) ^ 2 =
      (4 / 15 : ℝ) * (N : ℝ) * ((16 : ℝ) ^ K - 1) := by
    let fZ : (M : ℕ) → ℕ → ℤ := fun M n =>
      ∑ a ∈ Finset.range M, ((if n.testBit a then (2 : ℤ) else -2) * (4 : ℤ) ^ a)
    have ht_eq : ∀ i : Fin N, tOf i = fZ K i.val := by
      intro i
      dsimp only [tOf, mOf, shiftBase, fZ, bits]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases htb : i.val.testBit a.val = true <;> simp [htb] ; ring
    have hnat : ∀ M : ℕ, 15 * ∑ n ∈ Finset.range (2 ^ M), (fZ M n) ^ 2 =
        4 * (2 : ℤ) ^ M * ((16 : ℤ) ^ M - 1) := by
      intro M
      induction M with
      | zero => simp [fZ]
      | succ M ih =>
        rw [show 2 ^ (M + 1) = 2 ^ M + 2 ^ M by ring, Finset.sum_range_add]
        have hlo : ∀ n ∈ Finset.range (2 ^ M),
            fZ (M + 1) n = fZ M n - 2 * (4 : ℤ) ^ M := by
          intro n hn
          rw [Finset.mem_range] at hn
          dsimp only [fZ]
          rw [Finset.sum_range_succ, Nat.testBit_lt_two_pow hn]
          simp; ring
        have hhi : ∀ n ∈ Finset.range (2 ^ M),
            fZ (M + 1) (2 ^ M + n) = fZ M n + 2 * (4 : ℤ) ^ M := by
          intro n hn
          rw [Finset.mem_range] at hn
          dsimp only [fZ]
          rw [Finset.sum_range_succ]
          have htop : (2 ^ M + n).testBit M = true := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
                show (2 ^ M + n) / 2 ^ M = 1 by
                  rw [Nat.add_comm, Nat.add_div_right n (Nat.two_pow_pos M),
                      Nat.div_eq_of_lt hn]]
            decide
          have hlow : ∀ a ∈ Finset.range M, (2 ^ M + n).testBit a = n.testBit a := by
            intro a ha; rw [Finset.mem_range] at ha
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (2 ^ M + n) / 2 ^ a = 2 ^ (M - a) + n / 2 ^ a := by
              rw [show 2 ^ M = 2 ^ (M - a) * 2 ^ a by rw [← pow_add]; congr 1; omega,
                  Nat.add_comm, Nat.add_mul_div_right n (2 ^ (M - a)) (Nat.two_pow_pos a),
                  Nat.add_comm]
            rw [hdiv, show M - a = (M - a - 1) + 1 by omega, pow_succ]
            simp
          rw [htop, Finset.sum_congr rfl fun a ha => by rw [hlow a ha]]
          simp
        have hsum_eq : ∑ n ∈ Finset.range (2 ^ M), (fZ (M + 1) n) ^ 2 +
            ∑ n ∈ Finset.range (2 ^ M), (fZ (M + 1) (2 ^ M + n)) ^ 2 =
            2 * ∑ n ∈ Finset.range (2 ^ M), (fZ M n) ^ 2 +
            2 * (2 : ℤ) ^ M * (2 * (4 : ℤ) ^ M) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          calc ∑ n ∈ Finset.range (2 ^ M),
                ((fZ (M + 1) n) ^ 2 + (fZ (M + 1) (2 ^ M + n)) ^ 2)
              = ∑ n ∈ Finset.range (2 ^ M),
                (2 * (fZ M n) ^ 2 + 2 * (2 * (4 : ℤ) ^ M) ^ 2) := by
                refine Finset.sum_congr rfl fun n hn => by rw [hlo n hn, hhi n hn]; ring
            _ = 2 * ∑ n ∈ Finset.range (2 ^ M), (fZ M n) ^ 2 +
                2 * (2 : ℤ) ^ M * (2 * (4 : ℤ) ^ M) ^ 2 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                    Finset.card_range]
                simp; ring
        rw [hsum_eq]
        have h16 : ((4 : ℤ) ^ M) ^ 2 = (16 : ℤ) ^ M := by
          rw [← pow_mul, mul_comm M 2, pow_mul]; norm_num
        rw [show (2 * (4 : ℤ) ^ M) ^ 2 = 4 * (16 : ℤ) ^ M by rw [mul_pow, h16]; ring]
        calc 15 * (2 * ∑ n ∈ Finset.range (2 ^ M), (fZ M n) ^ 2 +
                2 * (2 : ℤ) ^ M * (4 * (16 : ℤ) ^ M))
            = 2 * (15 * ∑ n ∈ Finset.range (2 ^ M), (fZ M n) ^ 2) +
              120 * (2 : ℤ) ^ M * (16 : ℤ) ^ M := by ring
          _ = 2 * (4 * (2 : ℤ) ^ M * ((16 : ℤ) ^ M - 1)) +
              120 * (2 : ℤ) ^ M * (16 : ℤ) ^ M := by rw [ih]
          _ = 4 * (2 : ℤ) ^ (M + 1) * ((16 : ℤ) ^ (M + 1) - 1) := by
              rw [pow_succ (2 : ℤ), pow_succ (16 : ℤ)]; ring
    have hfin : ∑ i : Fin N, ((tOf i : ℤ) : ℝ) ^ 2 =
        ∑ n ∈ Finset.range (2 ^ K), ((fZ K n : ℤ) : ℝ) ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ => by rw [ht_eq i]]
      exact Fin.sum_univ_eq_sum_range (fun n => ((fZ K n : ℤ) : ℝ) ^ 2) (2 ^ K)
    have hreal : (15 : ℝ) * ∑ n ∈ Finset.range (2 ^ K), ((fZ K n : ℤ) : ℝ) ^ 2 =
        4 * (2 : ℝ) ^ K * ((16 : ℝ) ^ K - 1) := by
      exact_mod_cast hnat K
    have hN_cast : (N : ℝ) = (2 : ℝ) ^ K := by dsimp [N]; push_cast; rfl
    rw [hfin, hN_cast]; linarith
  have hsum_eps : (∑ i : Fin N, 2 * |s| * ((tOf i : ℤ) : ℝ) ^ 2) / (N : ℝ) =
      (8 / 15 : ℝ) * |s| * ((16 : ℝ) ^ K - 1) := by
    rw [← Finset.mul_sum, hsum_sq]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by positivity)
    field_simp; ring
  have hN_cast : (N : ℝ) = (2 : ℝ) ^ K := by dsimp [N]; push_cast; rfl
  rw [hsum_eps, hN_cast] at havg
  exact havg

/-- Convexity bound: `t⁻¹ + (8/15) t^8 ≤ 3/2` for all `t ∈ [0.695, 0.983]`. -/
lemma z0_opt_convex (t : ℝ) (hlo : (0.695 : ℝ) ≤ t) (hhi : t ≤ 0.983) :
    t⁻¹ + (8 / 15 : ℝ) * t ^ 8 ≤ 3 / 2 := by
  have hinv_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => x⁻¹) := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have hden : 0 < a * x + b * y := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simpa using hy'
      · nlinarith
    simp only [smul_eq_mul]
    rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div]
    field_simp [hden.ne', hx'.ne', hy'.ne']
    have hdiff : (a * x + b * y) * (a * y + x * b) - x * y = a * b * (x - y) ^ 2 := by
      rw [show b = 1 - a by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hpow8_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => x ^ 8) := by
    have hsq : ∀ (u v a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := fun u v a b ha hb hab => by
      have : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
        rw [show b = 1 - a by linarith]; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hx0 : 0 ≤ x := le_of_lt hx
    have hy0 : 0 ≤ y := le_of_lt hy
    have h1 : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := hsq x y a b ha hb hab
    have h2 : (a * x + b * y) ^ 4 ≤ a * x ^ 4 + b * y ^ 4 := by
      calc (a * x + b * y) ^ 4 = ((a * x + b * y) ^ 2) ^ 2 := by ring
        _ ≤ (a * x ^ 2 + b * y ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ ≤ a * (x ^ 2) ^ 2 + b * (y ^ 2) ^ 2 := hsq (x ^ 2) (y ^ 2) a b ha hb hab
        _ = a * x ^ 4 + b * y ^ 4 := by ring
    simp only [smul_eq_mul]
    calc (a * x + b * y) ^ 8 = ((a * x + b * y) ^ 4) ^ 2 := by ring
      _ ≤ (a * x ^ 4 + b * y ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ ≤ a * (x ^ 4) ^ 2 + b * (y ^ 4) ^ 2 := hsq (x ^ 4) (y ^ 4) a b ha hb hab
      _ = a * x ^ 8 + b * y ^ 8 := by ring
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => x⁻¹ + (8 / 15 : ℝ) * x ^ 8) :=
    hinv_conv.add (hpow8_conv.smul (by norm_num : (0 : ℝ) ≤ 8 / 15))
  have hseg : t ∈ segment ℝ (0.695 : ℝ) 0.983 := by
    rw [segment_eq_Icc (by norm_num)]; exact ⟨hlo, hhi⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  have hle := hconv.2 (by norm_num : (0.695 : ℝ) ∈ Set.Ioi 0)
                      (by norm_num : (0.983 : ℝ) ∈ Set.Ioi 0) ha hb hab
  have hfa : (0.695 : ℝ)⁻¹ + (8 / 15 : ℝ) * (0.695 : ℝ) ^ 8 ≤ 3 / 2 := by norm_num
  have hfb : (0.983 : ℝ)⁻¹ + (8 / 15 : ℝ) * (0.983 : ℝ) ^ 8 ≤ 3 / 2 := by norm_num
  calc (a • (0.695 : ℝ) + b • (0.983 : ℝ))⁻¹ + (8 / 15 : ℝ) * (a • (0.695 : ℝ) + b • (0.983 : ℝ)) ^ 8
      ≤ a * ((0.695 : ℝ)⁻¹ + (8 / 15 : ℝ) * (0.695 : ℝ) ^ 8) +
        b * ((0.983 : ℝ)⁻¹ + (8 / 15 : ℝ) * (0.983 : ℝ) ^ 8) := hle
    _ ≤ a * (3 / 2) + b * (3 / 2) := by nlinarith
    _ = (a + b) * (3 / 2) := by ring
    _ = 3 / 2 := by rw [hab, one_mul]

/-- Optimization over `K : ℕ`: `‖ω(Z_0)‖ ≤ (3/2) * |s| ^ (1/9)` for `|s| ∈ [0, π/4]`. -/
lemma holder_Z0_bound (s : ℝ) (ω : InfChainState)
    (hinv : isTau2Shift2Invariant (Real.pi / 4 + s) ω) :
    ‖ω.toFun pauliZ0‖ ≤ (3 / 2 : ℝ) * |s| ^ ((1 : ℝ) / 9) := by
  by_cases h0 : |s| = 0
  · rw [h0, Real.zero_rpow (by norm_num : ((1 : ℝ) / 9) ≠ 0), mul_zero]
    by_contra hpos; push Not at hpos
    obtain ⟨K, hK⟩ := exists_nat_gt ((1 / ‖ω.toFun pauliZ0‖) ^ 2)
    have hb := holder_Z0_for_K s ω hinv K
    rw [h0, mul_zero, zero_mul, add_zero] at hb
    have hpow_gt : (K : ℝ) < (2 : ℝ) ^ K := by
      exact_mod_cast (Nat.lt_two_pow_self (n := K))
    have hN_gt : (1 / ‖ω.toFun pauliZ0‖) ^ 2 < (2 : ℝ) ^ K := lt_trans hK hpow_gt
    have hsqrt_gt : 1 / ‖ω.toFun pauliZ0‖ < Real.sqrt ((2 : ℝ) ^ K) := by
      have := Real.sqrt_lt_sqrt (by positivity) hN_gt
      rwa [Real.sqrt_sq (by positivity)] at this
    have : 1 / Real.sqrt ((2 : ℝ) ^ K) < ‖ω.toFun pauliZ0‖ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hsqrt_gt; linarith
    linarith
  have hd_pos : 0 < |s| := lt_of_le_of_ne (abs_nonneg s) (Ne.symm h0)
  set d := |s|
  by_cases h1 : ((2 / 3 : ℝ) ^ 9 : ℝ) ≤ d
  · have hb := holder_Z0_for_K s ω hinv 0
    simp at hb
    have hrpow : (2 / 3 : ℝ) ≤ d ^ ((1 : ℝ) / 9) := by
      have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 9)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this; exact this
    linarith
  · push Not at h1
    set α := d ^ ((1 : ℝ) / 9)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hd_pos _
    have hα_lt : α < 2 / 3 := by
      have := Real.rpow_lt_rpow hd_pos.le h1 (by norm_num : (0 : ℝ) < 1 / 9)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this; exact this
    set x : ℝ := 0.695 / α
    have hx_gt : 1 < x := by dsimp [x]; rw [lt_div_iff₀ hα_pos]; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set lx : ℝ := Real.log x / Real.log 2
    have hlx_pos : 0 < lx := div_pos (Real.log_pos hx_gt) hlog2_pos
    let K : ℕ := Nat.ceil (2 * lx)
    have hK_lo : 2 * lx ≤ (K : ℝ) := Nat.le_ceil _
    have hK_hi : (K : ℝ) < 2 * lx + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2_lx : (2 : ℝ) ^ lx = x := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : Real.log 2 * lx = Real.log x := mul_div_cancel₀ _ hlog2_pos.ne'
      rw [this, Real.exp_log (by linarith)]
    set sN : ℝ := Real.sqrt ((2 : ℝ) ^ K)
    have hsN_eq : sN = (2 : ℝ) ^ ((K : ℝ) / 2) := by
      dsimp [sN]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hsN_lo : x ≤ sN := by
      rw [hsN_eq]
      calc x = (2 : ℝ) ^ lx := h2_lx.symm
        _ ≤ (2 : ℝ) ^ ((K : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsN_hi : sN ≤ Real.sqrt 2 * x := by
      rw [hsN_eq]
      calc (2 : ℝ) ^ ((K : ℝ) / 2)
          ≤ (2 : ℝ) ^ (lx + 1 / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ lx := by
            rw [Real.rpow_add (by norm_num), mul_comm]
        _ = Real.sqrt 2 * x := by rw [Real.sqrt_eq_rpow, h2_lx]
    set t : ℝ := sN * α
    have ht_lo : (0.695 : ℝ) ≤ t := by
      dsimp [t]; have := mul_le_mul_of_nonneg_right hsN_lo hα_pos.le
      have hxα : x * α = 0.695 := div_mul_cancel₀ _ hα_pos.ne'
      linarith
    have ht_hi : t ≤ 0.983 := by
      dsimp [t]; have hmul := mul_le_mul_of_nonneg_right hsN_hi hα_pos.le
      have hxα : x * α = 0.695 := div_mul_cancel₀ _ hα_pos.ne'
      have hrt2 : Real.sqrt 2 * 0.695 ≤ 0.983 := by
        have h1' : Real.sqrt 2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      calc sN * α ≤ Real.sqrt 2 * x * α := hmul
        _ = Real.sqrt 2 * (x * α) := by ring
        _ = Real.sqrt 2 * 0.695 := by rw [hxα]
        _ ≤ 0.983 := hrt2
    have hb := holder_Z0_for_K s ω hinv K
    have h1_eq : 1 / sN = t⁻¹ * α := by
      dsimp [t]; field_simp [hα_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)).ne']
    have h2_eq : d * (16 : ℝ) ^ K = t ^ 8 * α := by
      dsimp [t, sN, α]
      rw [mul_pow, show Real.sqrt ((2 : ℝ) ^ K) ^ 8 = (16 : ℝ) ^ K by
            rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt (by positivity),
                ← pow_mul, mul_comm K 4, pow_mul]; norm_num,
          mul_comm ((16 : ℝ) ^ K), mul_assoc, ← Real.rpow_natCast (d ^ ((1 : ℝ) / 9)) 8,
          ← Real.rpow_mul hd_pos.le,
          show (1 : ℝ) / 9 * ((8 : ℕ) : ℝ) = 8 / 9 by norm_num]
      conv_lhs =>
        rw [show d = d ^ ((1 : ℝ) / 9) * d ^ ((8 : ℝ) / 9) by
              rw [← Real.rpow_add hd_pos]; norm_num]
      ring
    calc ‖ω.toFun pauliZ0‖
        ≤ 1 / sN + (8 / 15 : ℝ) * d * ((16 : ℝ) ^ K - 1) := hb
      _ ≤ 1 / sN + (8 / 15 : ℝ) * (d * (16 : ℝ) ^ K) := by nlinarith
      _ = (t⁻¹ + (8 / 15 : ℝ) * t ^ 8) * α := by rw [h1_eq, h2_eq]; ring
      _ ≤ (3 / 2 : ℝ) * α := mul_le_mul_of_nonneg_right (z0_opt_convex t ht_lo ht_hi) hα_pos.le

/-! ## Section 8: Symmetries, `Y_0` Bound, and `thm_holder_bounds` -/

/-- `tauUhInf h` is periodic with period `π`. -/
lemma tauUhInf_add_pi (h : ℝ) (A : LocalOpInf) :
    tauUhInf (h + Real.pi) A = tauUhInf h A := by
  have hcos : Real.cos (2 * (h + Real.pi)) = Real.cos (2 * h) := by
    rw [show 2 * (h + Real.pi) = 2 * h + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hsin : Real.sin (2 * (h + Real.pi)) = Real.sin (2 * h) := by
    rw [show 2 * (h + Real.pi) = 2 * h + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hF : conjFhSite (h + Real.pi) = conjFhSite h := by
    funext j a; fin_cases a <;> simp [conjFhSite, hcos, hsin]
  refine Finsupp.induction_linear A (by simp [tauUhInf_zero])
    (fun X Y hX hY => by rw [tauUhInf_add, tauUhInf_add, hX, hY])
    (fun p c => by
      rw [show Finsupp.single p c = c • Finsupp.single p 1 by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one],
          tauUhInf_smul, tauUhInf_smul, tauUhInf_single_comp, tauUhInf_single_comp, hF])

/-- At any field `h`, `tauUhInf h pauliY0 = -pauliZ0`. -/
lemma tauUhInf_pauliY0 (h : ℝ) : tauUhInf h pauliY0 = -pauliZ0 := by
  unfold pauliY0 pauliZ0
  rw [tauUhInf_Y h 0, ← Finsupp.single_neg]

lemma applyLinInf_zero_local (f : PauliStringInf → LocalOpInf) : applyLinInf f 0 = 0 := by
  unfold applyLinInf; simp

lemma shiftOpInf_applyLinInf (k : ℤ) (f : PauliStringInf → LocalOpInf) (A : LocalOpInf)
    (hf : ∀ p, shiftOpInf k (f p) = f (shiftPauli k p)) :
    shiftOpInf k (applyLinInf f A) = applyLinInf f (shiftOpInf k A) := by
  refine Finsupp.induction_linear A (by simp [shiftOpInf_zero, applyLinInf_zero_local])
    (fun X Y hX hY => by rw [applyLinInf_add, shiftOpInf_add, shiftOpInf_add, applyLinInf_add, hX, hY])
    (fun p c => by
      have hs1 : Finsupp.single p c = c • Finsupp.single p (1 : ℂ) := by simp [Finsupp.smul_single]
      have hs2 : Finsupp.single (shiftPauli k p) c = c • Finsupp.single (shiftPauli k p) (1 : ℂ) := by
        simp [Finsupp.smul_single]
      rw [shiftOpInf_single, hs1, hs2, applyLinInf_smul, applyLinInf_smul,
          applyLinInf_single, applyLinInf_single, one_smul, one_smul, shiftOpInf_smul, hf])

lemma sort_image_add_k (S : Finset ℤ) (k : ℤ) :
    (S.image (· + k)).sort (· ≤ ·) = (S.sort (· ≤ ·)).map (· + k) := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) ?_ ?_
  · exact List.Pairwise.map (· + k) (fun _ _ h => by omega) (Finset.pairwise_sort _ _)
  · have hnd1 : ((S.image (· + k)).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hnd2 : ((S.sort (· ≤ ·)).map (· + k)).Nodup :=
      (Finset.sort_nodup _ _).map (fun _ _ h => by omega)
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp only [Finset.mem_sort, Finset.mem_image, List.mem_map]

lemma shiftOpInf_applySiteChannel (k : ℤ) (f : ℤ → Fin 4 → LocalOpInf)
    (hfs : ∀ j a, shiftOpInf k (f j a) = f (j + k) a) (p : PauliStringInf) :
    shiftOpInf k (applySiteChannel f p) = applySiteChannel f (shiftPauli k p) := by
  have hsupp : (shiftPauli k p).support = p.support.image (· + k) := by
    ext j; simp only [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hj
      refine ⟨j - k, ?_, by ring⟩
      rwa [shiftPauli_apply] at hj
    · rintro ⟨a, ha, rfl⟩
      rwa [shiftPauli_apply, add_sub_cancel_right]
  have hsort : (shiftPauli k p).support.sort (· ≤ ·) = (p.support.sort (· ≤ ·)).map (· + k) := by
    rw [hsupp]; exact sort_image_add_k _ _
  unfold applySiteChannel
  rw [hsort]
  have hfold : ∀ (l : List ℤ) (acc : LocalOpInf),
      shiftOpInf k (l.foldl (fun a j => localMul a (f j (p j))) acc) =
      (l.map (· + k)).foldl (fun a j => localMul a (f j (shiftPauli k p j))) (shiftOpInf k acc) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons j rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons]
      rw [ih, shiftOpInf_localMul, hfs, shiftPauli_apply, add_sub_cancel_right]
  rw [hfold, shiftOpInf_one]


end StrongETHCircuits
