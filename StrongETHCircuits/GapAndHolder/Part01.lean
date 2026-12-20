import ChallengeDefs
import StrongETHCircuits.PinchingCliques
import StrongETHCircuits.MagnetizationAndHolder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open scoped BigOperators Matrix ComplexConjugate

namespace StrongETHCircuits

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
local instance : IsDomain (ZMod 2) := NoZeroDivisors.to_isDomain _

/-! ## 1. Symplectic (`𝔽₂`) Encoding and Anticommutation -/

/-- Symplectic encoding of a Pauli string over `ℤ →₀ ZMod 2`: `(vx, vz)`.
`0 ↦ (0,0)`, `X=1 ↦ (1,0)`, `Y=2 ↦ (1,1)`, `Z=3 ↦ (0,1)`. -/
abbrev PauliSymp := (ℤ →₀ ZMod 2) × (ℤ →₀ ZMod 2)

def pauliXBit : Fin 4 → ZMod 2
  | 1 => 1
  | 2 => 1
  | _ => 0

def pauliZBit : Fin 4 → ZMod 2
  | 2 => 1
  | 3 => 1
  | _ => 0

noncomputable def toSymp (p : PauliStringInf) : PauliSymp :=
  (p.mapRange pauliXBit rfl, p.mapRange pauliZBit rfl)

@[simp] lemma toSymp_fst_apply (p : PauliStringInf) (j : ℤ) :
    (toSymp p).1 j = pauliXBit (p j) := rfl

@[simp] lemma toSymp_snd_apply (p : PauliStringInf) (j : ℤ) :
    (toSymp p).2 j = pauliZBit (p j) := rfl

lemma toSymp_zero : toSymp 0 = (0, 0) := by
  apply Prod.ext <;> ext j <;> simp [pauliXBit, pauliZBit]

lemma toSymp_eq_zero_iff (p : PauliStringInf) : toSymp p = (0, 0) ↔ p = 0 := by
  constructor
  · intro h
    ext j
    have hx : pauliXBit (p j) = 0 := by
      have := congrArg (fun u : PauliSymp => u.1 j) h; simpa using this
    have hz : pauliZBit (p j) = 0 := by
      have := congrArg (fun u : PauliSymp => u.2 j) h; simpa using this
    match hp : p j with
    | 0 => rfl
    | 1 => simp [hp, pauliXBit] at hx
    | 2 => simp [hp, pauliXBit] at hx
    | 3 => simp [hp, pauliZBit] at hz
  · rintro rfl; exact toSymp_zero

lemma toSymp_pauliSite (j : ℤ) (a : Fin 4) :
    toSymp (pauliSite j a) =
      (Finsupp.single j (pauliXBit a), Finsupp.single j (pauliZBit a)) := by
  apply Prod.ext <;> ext k
  · simp only [toSymp_fst_apply, Finsupp.single_apply]
    by_cases h : k = j
    · subst h; rw [pauliSite_apply_self]; simp
    · rw [pauliSite_apply_ne h]; simp [Ne.symm h, pauliXBit]
  · simp only [toSymp_snd_apply, Finsupp.single_apply]
    by_cases h : k = j
    · subst h; rw [pauliSite_apply_self]; simp
    · rw [pauliSite_apply_ne h]; simp [Ne.symm h, pauliZBit]

/-- Symplectic product formula: `toSymp (p * q) = toSymp p + toSymp q`. -/
lemma toSymp_mul (p q : PauliStringInf) :
    toSymp (pauliStringMul p q).2 =
      ((toSymp p).1 + (toSymp q).1, (toSymp p).2 + (toSymp q).2) := by
  apply Prod.ext <;> ext j
  · simp only [toSymp_fst_apply, pauliStringMul_snd_apply, Finsupp.add_apply]
    have h : ∀ a b : Fin 4, pauliXBit (pauliMulIdx a b) = pauliXBit a + pauliXBit b := by
      decide
    exact h (p j) (q j)
  · simp only [toSymp_snd_apply, pauliStringMul_snd_apply, Finsupp.add_apply]
    have h : ∀ a b : Fin 4, pauliZBit (pauliMulIdx a b) = pauliZBit a + pauliZBit b := by
      decide
    exact h (p j) (q j)

/-- Shift on `ℤ →₀ ZMod 2`. -/
noncomputable def shiftF2 (k : ℤ) (v : ℤ →₀ ZMod 2) : ℤ →₀ ZMod 2 :=
  v.mapDomain (· + k)

lemma shiftF2_apply (k : ℤ) (v : ℤ →₀ ZMod 2) (j : ℤ) :
    shiftF2 k v j = v (j - k) := by
  unfold shiftF2
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp [Finsupp.mapDomain_add, h₁, h₂]
  | single i a =>
    rw [Finsupp.mapDomain_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : i + k = j
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma shiftF2_add (k : ℤ) (u v : ℤ →₀ ZMod 2) :
    shiftF2 k (u + v) = shiftF2 k u + shiftF2 k v := by
  ext j; simp [shiftF2_apply]

lemma shiftF2_zero (k : ℤ) : shiftF2 k 0 = 0 := by
  ext j; simp [shiftF2_apply]

lemma shiftF2_zero_shift (v : ℤ →₀ ZMod 2) : shiftF2 0 v = v := by
  ext j; simp [shiftF2_apply]

lemma shiftF2_comp (k l : ℤ) (v : ℤ →₀ ZMod 2) :
    shiftF2 k (shiftF2 l v) = shiftF2 (k + l) v := by
  ext j; simp [shiftF2_apply, sub_sub]

lemma shiftF2_single (k j : ℤ) (a : ZMod 2) :
    shiftF2 k (Finsupp.single j a) = Finsupp.single (j + k) a := by
  simp [shiftF2]

lemma toSymp_shiftPauli (k : ℤ) (p : PauliStringInf) :
    toSymp (shiftPauli k p) = (shiftF2 k (toSymp p).1, shiftF2 k (toSymp p).2) := by
  apply Prod.ext <;> ext j <;> simp [shiftPauli_apply, shiftF2_apply]

/-- Pairing `∑ j, u j * v (j + a)` over `ℤ →₀ ZMod 2`. -/
noncomputable def f2Pair (u v : ℤ →₀ ZMod 2) (a : ℤ) : ZMod 2 :=
  ∑ j ∈ u.support, u j * v (j + a)

lemma f2Pair_eq_sum_subset (u v : ℤ →₀ ZMod 2) (a : ℤ) {S : Finset ℤ} (hS : u.support ⊆ S) :
    f2Pair u v a = ∑ j ∈ S, u j * v (j + a) :=
  Finset.sum_subset hS fun j _ hj => by simp [Finsupp.notMem_support_iff.mp hj]

lemma f2Pair_add_left (u₁ u₂ v : ℤ →₀ ZMod 2) (a : ℤ) :
    f2Pair (u₁ + u₂) v a = f2Pair u₁ v a + f2Pair u₂ v a := by
  let S := u₁.support ∪ u₂.support
  have h12 : (u₁ + u₂).support ⊆ S := Finsupp.support_add
  rw [f2Pair_eq_sum_subset _ v a h12, f2Pair_eq_sum_subset u₁ v a Finset.subset_union_left,
      f2Pair_eq_sum_subset u₂ v a Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.add_apply, add_mul]

lemma f2Pair_add_right (u v₁ v₂ : ℤ →₀ ZMod 2) (a : ℤ) :
    f2Pair u (v₁ + v₂) a = f2Pair u v₁ a + f2Pair u v₂ a := by
  unfold f2Pair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.add_apply, mul_add]

lemma f2Pair_shiftF2_right (u v : ℤ →₀ ZMod 2) (d a : ℤ) :
    f2Pair u (shiftF2 d v) a = f2Pair (shiftF2 (-d) u) v a := by
  have hsupp : (shiftF2 (-d) u).support = u.support.image (· - d) := by
    ext j
    simp only [Finsupp.mem_support_iff, shiftF2_apply, Finset.mem_image]
    constructor
    · intro h
      refine ⟨j + d, ?_, by omega⟩
      convert h using 2; omega
    · rintro ⟨i, hi, rfl⟩
      convert hi using 2; omega
  unfold f2Pair
  rw [hsupp, Finset.sum_image (fun x _ y _ h => by omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [shiftF2_apply]
  congr 1 <;> congr 1 <;> omega

lemma f2Pair_swap (u v : ℤ →₀ ZMod 2) (a : ℤ) :
    f2Pair v u (-a) = f2Pair u v a := by
  let S := u.support ∪ v.support.image (· - a)
  have hu : u.support ⊆ S := Finset.subset_union_left
  have hv : v.support ⊆ S.image (· + a) := fun k hk =>
    Finset.mem_image.mpr ⟨k - a, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk), by omega⟩
  rw [f2Pair_eq_sum_subset v u (-a) hv, f2Pair_eq_sum_subset u v a hu,
      Finset.sum_image (fun x _ y _ h => by omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : j + a + -a = j := by omega
  rw [this, mul_comm]

/-- Symplectic pairing at relative shift `a`: equals `1` iff `u` and `S^{-a} v` anticommute. -/
noncomputable def sympForm (u v : PauliSymp) (a : ℤ) : ZMod 2 :=
  f2Pair u.1 v.2 a + f2Pair u.2 v.1 a

lemma sympForm_eq_sum_subset (u v : PauliSymp) (a : ℤ) {S : Finset ℤ}
    (hS : u.1.support ∪ u.2.support ⊆ S) :
    sympForm u v a = ∑ j ∈ S, (u.1 j * v.2 (j + a) + u.2 j * v.1 (j + a)) := by
  unfold sympForm
  rw [f2Pair_eq_sum_subset u.1 v.2 a (le_trans Finset.subset_union_left hS),
      f2Pair_eq_sum_subset u.2 v.1 a (le_trans Finset.subset_union_right hS),
      ← Finset.sum_add_distrib]

lemma sympForm_swap (u v : PauliSymp) (a : ℤ) :
    sympForm v u (-a) = sympForm u v a := by
  unfold sympForm
  rw [f2Pair_swap u.2 v.1 a, f2Pair_swap u.1 v.2 a, add_comm]

lemma pauli_site_anticomm_bit :
    ∀ a b : Fin 4,
      (if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then (1 : ZMod 2) else 0) =
        pauliXBit a * pauliZBit b + pauliZBit a * pauliXBit b := by
  decide

lemma pauli_single_anticomm_iff_sympForm (p q : PauliStringInf) (a : ℤ) :
    Odd ((p.support ∪ (shiftPauli (-a) q).support).filter
      (fun j => p j ≠ 0 ∧ shiftPauli (-a) q j ≠ 0 ∧ p j ≠ shiftPauli (-a) q j)).card ↔
    sympForm (toSymp p) (toSymp q) a = 1 := by
  let S := p.support ∪ (shiftPauli (-a) q).support
  have hsub : (toSymp p).1.support ∪ (toSymp p).2.support ⊆ S := by
    intro j hj
    apply Finset.mem_union_left
    rcases Finset.mem_union.mp hj with hx | hz
    · rw [Finsupp.mem_support_iff, toSymp_fst_apply] at hx
      rw [Finsupp.mem_support_iff]; intro hp; simp [hp, pauliXBit] at hx
    · rw [Finsupp.mem_support_iff, toSymp_snd_apply] at hz
      rw [Finsupp.mem_support_iff]; intro hp; simp [hp, pauliZBit] at hz
  have hsum : sympForm (toSymp p) (toSymp q) a =
      ((S.filter (fun j => p j ≠ 0 ∧ shiftPauli (-a) q j ≠ 0 ∧ p j ≠ shiftPauli (-a) q j)).card : ZMod 2) := by
    rw [sympForm_eq_sum_subset (toSymp p) (toSymp q) a hsub]
    calc ∑ j ∈ S, ((toSymp p).1 j * (toSymp q).2 (j + a) + (toSymp p).2 j * (toSymp q).1 (j + a))
        = ∑ j ∈ S, (if p j ≠ 0 ∧ shiftPauli (-a) q j ≠ 0 ∧ p j ≠ shiftPauli (-a) q j
            then (1 : ZMod 2) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsh : shiftPauli (-a) q j = q (j + a) := by
            rw [shiftPauli_apply]; congr 1; omega
          rw [hsh, toSymp_fst_apply, toSymp_snd_apply, toSymp_fst_apply, toSymp_snd_apply]
          exact (pauli_site_anticomm_bit (p j) (q (j + a))).symm
      _ = ((S.filter (fun j => p j ≠ 0 ∧ shiftPauli (-a) q j ≠ 0 ∧ p j ≠ shiftPauli (-a) q j)).card : ZMod 2) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  rw [hsum]
  constructor
  · rintro ⟨k, hk⟩
    rw [hk]; push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
  · intro h1
    rw [Nat.odd_iff]
    have := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_one] at this
    exact this

lemma pauli_single_anticomm_of_sympForm (p q : PauliStringInf) (a : ℤ)
    (h : sympForm (toSymp p) (toSymp q) a = 1) :
    localMul (Finsupp.single p 1) (Finsupp.single (shiftPauli (-a) q) 1) +
    localMul (Finsupp.single (shiftPauli (-a) q) 1) (Finsupp.single p 1) = 0 :=
  pauli_single_anticomm p (shiftPauli (-a) q) ((pauli_single_anticomm_iff_sympForm p q a).mpr h)

/-! ## 2. Exact Clifford Action of `tauUhInf (Real.pi / 4)` -/

/-- Multiplication by `t = y⁻¹ + 1 + y` on `ℤ →₀ ZMod 2`. -/
noncomputable def mulT (v : ℤ →₀ ZMod 2) : ℤ →₀ ZMod 2 :=
  shiftF2 (-1) v + v + shiftF2 1 v

/-- One step of the Clifford transfer matrix `M = [[1, 1], [t, t+1]]` over `𝔽₂[y^{±1}]`. -/
noncomputable def cliffStep (u : PauliSymp) : PauliSymp :=
  (u.1 + u.2, mulT u.1 + (mulT u.2 + u.2))

/-- Inverse of `cliffStep`: `M⁻¹ = [[t+1, 1], [t, 1]]`. -/
noncomputable def cliffStepInv (u : PauliSymp) : PauliSymp :=
  (mulT u.1 + u.1 + u.2, mulT u.1 + u.2)

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma f2_add_self (v : ℤ →₀ ZMod 2) : v + v = 0 := by
  ext j; exact zmod2_add_self (v j)

lemma zmod2_two_nsmul (a : ZMod 2) : (2 : ℕ) • a = 0 := by
  rw [two_nsmul]; exact zmod2_add_self a

lemma f2_two_nsmul (v : ℤ →₀ ZMod 2) : (2 : ℕ) • v = 0 := by
  rw [two_nsmul]; exact f2_add_self v

lemma mulT_add (u v : ℤ →₀ ZMod 2) : mulT (u + v) = mulT u + mulT v := by
  unfold mulT
  simp only [shiftF2_add]
  abel

lemma mulT_zero : mulT 0 = 0 := by
  simp [mulT, shiftF2_zero]

lemma mulT_shiftF2 (k : ℤ) (v : ℤ →₀ ZMod 2) :
    mulT (shiftF2 k v) = shiftF2 k (mulT v) := by
  unfold mulT
  simp only [shiftF2_add, shiftF2_comp]
  have h1 : -1 + k = k + -1 := by omega
  have h2 : 1 + k = k + 1 := by omega
  rw [h1, h2]

lemma f2Pair_mulT_self_adj (u v : ℤ →₀ ZMod 2) (a : ℤ) :
    f2Pair u (mulT v) a = f2Pair (mulT u) v a := by
  unfold mulT
  simp only [f2Pair_add_right, f2Pair_add_left, f2Pair_shiftF2_right, neg_neg]
  abel

lemma cliffStep_add (u v : PauliSymp) :
    cliffStep (u.1 + v.1, u.2 + v.2) =
      ((cliffStep u).1 + (cliffStep v).1, (cliffStep u).2 + (cliffStep v).2) := by
  apply Prod.ext <;> dsimp only [cliffStep]
  · abel
  · rw [mulT_add, mulT_add]; abel

lemma cliffStep_shiftF2 (k : ℤ) (u : PauliSymp) :
    cliffStep (shiftF2 k u.1, shiftF2 k u.2) =
      (shiftF2 k (cliffStep u).1, shiftF2 k (cliffStep u).2) := by
  apply Prod.ext <;> dsimp only [cliffStep] <;> simp only [shiftF2_add, mulT_shiftF2]

lemma zmod2_add4_cancel (a b c : ZMod 2) : a + b + c + (a + c) = b := by
  ring_nf; have h2 : (2 : ZMod 2) = 0 := rfl; simp [h2]

lemma cliffStep_comp_inv (u : PauliSymp) : cliffStep (cliffStepInv u) = u := by
  apply Prod.ext <;> dsimp only [cliffStep, cliffStepInv]
  · ext j; simp only [Finsupp.add_apply]
    ring_nf; have h2 : (2 : ZMod 2) = 0 := rfl; simp [h2]
  · ext j; simp only [mulT_add, Finsupp.add_apply]
    ring_nf; have h2 : (2 : ZMod 2) = 0 := rfl; simp [h2]

lemma cliffStepInv_comp (u : PauliSymp) : cliffStepInv (cliffStep u) = u := by
  apply Prod.ext <;> dsimp only [cliffStep, cliffStepInv]
  · ext j; simp only [mulT_add, Finsupp.add_apply]
    ring_nf; have h2 : (2 : ZMod 2) = 0 := rfl; simp [h2]
  · ext j; simp only [mulT_add, Finsupp.add_apply]
    ring_nf; have h2 : (2 : ZMod 2) = 0 := rfl; simp [h2]

lemma sympForm_cliffStep (u v : PauliSymp) (a : ℤ) :
    sympForm (cliffStep u) (cliffStep v) a = sympForm u v a := by
  unfold sympForm cliffStep
  dsimp only
  simp only [f2Pair_add_left, f2Pair_add_right, mulT_add, f2Pair_mulT_self_adj]
  generalize f2Pair (mulT u.1) v.1 a = A, f2Pair (mulT u.1) v.2 a = B,
             f2Pair (mulT u.2) v.1 a = C, f2Pair (mulT u.2) v.2 a = D,
             f2Pair u.1 v.2 a = E, f2Pair u.2 v.1 a = F
  ring_nf
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp [h2]

lemma conjFhSite_pi_4 (j : ℤ) (a : Fin 4) :
    conjFhSite (Real.pi / 4) j a = match a with
      | 0 => Finsupp.single 0 1
      | 1 => Finsupp.single (pauliSite j 2) (-1)
      | 2 => Finsupp.single (pauliSite j 1) 1
      | 3 => Finsupp.single (pauliSite j 3) 1 := by
  have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  fin_cases a <;> simp [conjFhSite, h2]

lemma conjFhSite_pi_4_symp (a : Fin 4) :
    (pauliXBit (match a with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3),
     pauliZBit (match a with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3)) =
    (pauliXBit a, pauliXBit a + pauliZBit a) := by
  fin_cases a <;> decide

lemma conjKbSite_pi_4_symp (a : Fin 4) :
    (pauliXBit (match a with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2),
     pauliZBit (match a with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2)) =
    (pauliXBit a + pauliZBit a, pauliZBit a) := by
  fin_cases a <;> decide

lemma applySiteChannel_conjFhSite_pi_4 (p : PauliStringInf) :
    ∃ (q : PauliStringInf) (ph : ℂ),
      (∀ m : ℤ, q m = match p m with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3) ∧
      ‖ph‖ = 1 ∧
      applySiteChannel (conjFhSite (Real.pi / 4)) p = Finsupp.single q ph := by
  unfold applySiteChannel
  have hgen : ∀ (L : List ℤ) (accQ : PauliStringInf) (accPh : ℂ),
      L.Nodup → (∀ j ∈ L, j ∈ p.support) → (∀ j ∈ L, accQ j = 0) → ‖accPh‖ = 1 →
      ∃ (q : PauliStringInf) (ph : ℂ),
        (∀ m : ℤ, q m = if m ∈ L then (match p m with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3) else accQ m) ∧
        ‖ph‖ = 1 ∧
        L.foldl (fun acc j => localMul acc (conjFhSite (Real.pi / 4) j (p j)))
          (Finsupp.single accQ accPh) = Finsupp.single q ph := by
    intro L
    induction L with
    | nil =>
      intro accQ accPh _ _ _ hph
      exact ⟨accQ, accPh, by intro m; simp, hph, rfl⟩
    | cons j t ih =>
      intro accQ accPh hnd hmem hdisj hph
      have hjt : j ∉ t := (List.nodup_cons.mp hnd).1
      have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
      have hjp : p j ≠ 0 := Finsupp.mem_support_iff.mp (hmem j (List.mem_cons_self ..))
      let f : Fin 4 → Fin 4 := fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
      let sg : Fin 4 → ℂ := fun | 1 => -1 | _ => 1
      have hfh : conjFhSite (Real.pi / 4) j (p j) =
          Finsupp.single (pauliSite j (f (p j))) (sg (p j)) := by
        rw [conjFhSite_pi_4]
        match h : p j with
        | 0 => exact absurd h hjp
        | 1 => simp [f, sg]
        | 2 => rfl
        | 3 => rfl
      have hfp : f (p j) ≠ 0 := by
        match h : p j with | 0 => exact absurd h hjp | 1 => decide | 2 => decide | 3 => decide
      have hsg_norm : ‖sg (p j)‖ = 1 := by
        match h : p j with | 0 => exact absurd h hjp | 1 => simp [sg] | 2 => simp [sg] | 3 => simp [sg]
      simp only [List.foldl_cons, hfh, localMul_single]
      have hd := pauliStringMul_comm_disjoint accQ (pauliSite j (f (p j))) (by
        rw [pauliSite_support_eq j hfp, Finset.disjoint_right]
        intro x hx1 hx2; rw [Finset.mem_singleton] at hx1; subst hx1
        exact (Finsupp.mem_support_iff.mp hx2) (hdisj x (List.mem_cons_self ..)))
      rw [hd.1, hd.2, mul_one]
      obtain ⟨q, ph, hq, hph', heq⟩ := ih (accQ + pauliSite j (f (p j))) (accPh * sg (p j)) hnd'
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        (fun x hx => by
          have hxj : x ≠ j := fun h => by subst h; exact hjt hx
          rw [Finsupp.add_apply, hdisj x (List.mem_cons_of_mem _ hx),
              pauliSite_apply_ne hxj, add_zero])
        (by rw [norm_mul, hph, hsg_norm, mul_one])
      refine ⟨q, ph, ?_, hph', heq⟩
      intro m; rw [hq m]
      by_cases hmt : m ∈ t
      · simp [hmt]
      · by_cases hmj : m = j
        · subst hmj; simp [hmt, pauliSite_apply_self, f, hdisj m (List.mem_cons_self ..)]
        · simp [hmt, hmj, pauliSite_apply_ne hmj]
  obtain ⟨q, ph, hq, hph, heq⟩ := hgen (p.support.sort (· ≤ ·)) 0 1 (Finset.sort_nodup _ _)
    (fun j hj => (Finset.mem_sort (· ≤ ·)).mp hj)
    (fun _ _ => rfl) (by simp)
  refine ⟨q, ph, ?_, hph, heq⟩
  intro m; rw [hq m]
  by_cases hm : m ∈ p.support
  · rw [ite_eq_left ((Finset.mem_sort (· ≤ ·)).mpr hm)]
  · rw [ite_eq_right (fun h' => hm ((Finset.mem_sort (· ≤ ·)).mp h'))]
    simp [Finsupp.notMem_support_iff.mp hm]

lemma conjDPauli_toSymp (p : PauliStringInf) :
    ∃ (q : PauliStringInf) (ph : ℂ),
      ‖ph‖ = 1 ∧
      conjDPauli p = Finsupp.single q ph ∧
      toSymp q = ((toSymp p).1, (toSymp p).2 + (shiftF2 (-1) (toSymp p).1 + shiftF2 1 (toSymp p).1)) := by
  let bonds := p.support ∪ p.support.image (· - 1)
  have hgen : ∀ (L : List ℤ) (accPh : ℂ) (accQ : PauliStringInf),
      L.Nodup → ‖accPh‖ = 1 →
      ∃ (ph : ℂ) (q : PauliStringInf),
        ‖ph‖ = 1 ∧
        (toSymp q).1 = (toSymp accQ).1 ∧
        (∀ m : ℤ, (toSymp q).2 m = (toSymp accQ).2 m +
          (if m ∈ L ∧ (isInPlane (p m) != isInPlane (p (m + 1))) then 1 else 0) +
          (if (m - 1) ∈ L ∧ (isInPlane (p (m - 1)) != isInPlane (p m)) then 1 else 0)) ∧
        L.foldl
          (fun (acc : ℂ × PauliStringInf) j =>
            if isInPlane (p j) != isInPlane (p (j + 1)) then
              let (p1, q1) := pauliStringMul acc.2 (pauliSite j 3)
              let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
              (acc.1 * Complex.I * p1 * p2, q2)
            else acc)
          (accPh, accQ) = (ph, q) := by
    intro L
    induction L with
    | nil =>
      intro accPh accQ _ hph
      exact ⟨accPh, accQ, hph, rfl, fun m => by simp, rfl⟩
    | cons j t ih =>
      intro accPh accQ hnd hph
      have hjt : j ∉ t := (List.nodup_cons.mp hnd).1
      have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.foldl_cons]
      by_cases hcond : (isInPlane (p j) != isInPlane (p (j + 1))) = true
      · rw [ite_eq_left hcond]
        set r1 := pauliStringMul accQ (pauliSite j 3)
        set r2 := pauliStringMul r1.2 (pauliSite (j + 1) 3)
        have hr1_norm : ‖r1.1‖ = 1 := by
          change ‖(pauliStringMul accQ (pauliSite j 3)).1‖ = 1
          rw [pauliStringMul_fst_eq_prod _ _ Finset.Subset.rfl, norm_prod]
          exact Finset.prod_eq_one fun x _ => pauliMulPhase_unit _ _
        have hr2_norm : ‖r2.1‖ = 1 := by
          change ‖(pauliStringMul r1.2 (pauliSite (j + 1) 3)).1‖ = 1
          rw [pauliStringMul_fst_eq_prod _ _ Finset.Subset.rfl, norm_prod]
          exact Finset.prod_eq_one fun x _ => pauliMulPhase_unit _ _
        have hph' : ‖accPh * Complex.I * r1.1 * r2.1‖ = 1 := by
          simp [hph, hr1_norm, hr2_norm]
        obtain ⟨ph, q, hph_out, hqx, hqz, heq⟩ := ih (accPh * Complex.I * r1.1 * r2.1) r2.2 hnd' hph'
        refine ⟨ph, q, hph_out, ?_, ?_, heq⟩
        · rw [hqx]
          have hs1 := toSymp_mul accQ (pauliSite j 3)
          have hs2 := toSymp_mul r1.2 (pauliSite (j + 1) 3)
          have h2 := congrArg Prod.fst hs2
          have h1 := congrArg Prod.fst hs1
          simp only [r1, r2, toSymp_pauliSite, pauliXBit, Finsupp.single_zero, add_zero] at h2 h1 ⊢
          rw [h2, h1]
        · intro m
          rw [hqz m]
          have hs1 := toSymp_mul accQ (pauliSite j 3)
          have hs2 := toSymp_mul r1.2 (pauliSite (j + 1) 3)
          have h2z : (toSymp r2.2).2 m = (toSymp accQ).2 m +
              (if m = j then 1 else 0) + (if m = j + 1 then 1 else 0) := by
            have h2 := congrArg (fun u : PauliSymp => u.2 m) hs2
            have h1 := congrArg (fun u : PauliSymp => u.2 m) hs1
            simp only [r1, r2, toSymp_pauliSite, pauliZBit, Finsupp.add_apply, Finsupp.single_apply] at h2 h1 ⊢
            rw [h2, h1]
            by_cases hmj : m = j
            · subst hmj; simp [show m + 1 ≠ m by omega]
            · by_cases hmj1 : m = j + 1
              · subst hmj1; simp [show j ≠ j + 1 by omega]
              · simp [hmj, hmj1, Ne.symm hmj, Ne.symm hmj1]
          rw [h2z]
          by_cases hmj : m = j
          · subst hmj
            have hm1 : m - 1 ≠ m := by omega
            have hm2 : m ≠ m + 1 := by omega
            simp [hcond, hjt, hm1, hm2, List.mem_cons]
          · by_cases hmj1 : m = j + 1
            · subst hmj1
              have hsub : j + 1 - 1 = j := by omega
              simp [hcond, hjt, hsub, List.mem_cons]
              abel
            · have hm1 : m - 1 ≠ j := by omega
              simp [hmj, hmj1, hm1, List.mem_cons]
      · rw [ite_eq_right hcond]
        obtain ⟨ph, q, hph_out, hqx, hqz, heq⟩ := ih accPh accQ hnd' hph
        refine ⟨ph, q, hph_out, hqx, ?_, heq⟩
        intro m; rw [hqz m]
        by_cases hmj : m = j
        · subst hmj; simp [hcond, List.mem_cons]
        · by_cases hmj1 : m - 1 = j
          · have hm_eq : m = j + 1 := by omega
            rw [hmj1, hm_eq]
            simp [hcond, List.mem_cons]
          · simp [hmj, hmj1, List.mem_cons]
  obtain ⟨ph, q, hph, hqx, hqz, heq⟩ := hgen (bonds.sort (· ≤ ·)) 1 p (Finset.sort_nodup _ _) (by simp)
  refine ⟨q, ph, hph, ?_, ?_⟩
  · unfold conjDPauli
    dsimp only [bonds] at heq ⊢
    rw [heq]
  · apply Prod.ext
    · exact hqx
    · ext m
      rw [hqz m]
      have hmem_m : (m ∈ bonds.sort (· ≤ ·) ∧ (isInPlane (p m) != isInPlane (p (m + 1))) = true) ↔
          (isInPlane (p m) != isInPlane (p (m + 1))) = true := by
        constructor
        · exact And.right
        · intro hc
          refine ⟨(Finset.mem_sort (· ≤ ·)).mpr ?_, hc⟩
          by_cases h1 : p m ≠ 0
          · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h1)
          · push Not at h1
            have h2 : p (m + 1) ≠ 0 := by
              intro h2; simp [h1, h2, isInPlane] at hc
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨m + 1, Finsupp.mem_support_iff.mpr h2, by omega⟩)
      have hmem_m1 : (m - 1 ∈ bonds.sort (· ≤ ·) ∧ (isInPlane (p (m - 1)) != isInPlane (p m)) = true) ↔
          (isInPlane (p (m - 1)) != isInPlane (p m)) = true := by
        constructor
        · exact And.right
        · intro hc
          refine ⟨(Finset.mem_sort (· ≤ ·)).mpr ?_, hc⟩
          by_cases h1 : p (m - 1) ≠ 0
          · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h1)
          · push Not at h1
            have h2 : p m ≠ 0 := by
              intro h2; simp [h1, h2, isInPlane] at hc
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨m, Finsupp.mem_support_iff.mpr h2, rfl⟩)
      simp only [hmem_m, hmem_m1, Finsupp.add_apply, shiftF2_apply]
      have hxor : ∀ a b : Fin 4,
          (if (isInPlane a != isInPlane b) = true then (1 : ZMod 2) else 0) =
            pauliXBit a + pauliXBit b := by decide
      rw [hxor (p m) (p (m + 1)), hxor (p (m - 1)) (p m)]
      simp only [toSymp_fst_apply]
      have hsub1 : m - (-1) = m + 1 := by omega
      rw [hsub1]
      calc (toSymp p).2 m + (pauliXBit (p m) + pauliXBit (p (m + 1))) +
              (pauliXBit (p (m - 1)) + pauliXBit (p m))
          = (toSymp p).2 m + (pauliXBit (p m) + pauliXBit (p m)) +
              (pauliXBit (p (m + 1)) + pauliXBit (p (m - 1))) := by abel
        _ = (toSymp p).2 m + (pauliXBit (p (m + 1)) + pauliXBit (p (m - 1))) := by
              rw [zmod2_add_self, add_zero]

lemma tauUhInf_pi_4_single (p : PauliStringInf) :
    ∃ (q : PauliStringInf) (ph : ℂ),
      ‖ph‖ = 1 ∧
      tauUhInf (Real.pi / 4) (Finsupp.single p 1) = Finsupp.single q ph ∧
      toSymp q = cliffStep (toSymp p) := by
  rw [tauUhInf_single_comp]
  obtain ⟨p1, ph1, hp1, hph1, heq1⟩ := applySiteChannel_conjKbSite_pi_4 p
  rw [heq1, applyLinInf_single, applyLinInf_smul]
  obtain ⟨p2, ph2, hph2, heq2, hs2⟩ := conjDPauli_toSymp p1
  rw [heq2, applyLinInf_single, smul_smul]
  obtain ⟨q, ph3, hq, hph3, heq3⟩ := applySiteChannel_conjFhSite_pi_4 p2
  rw [heq3, Finsupp.smul_single, smul_eq_mul]
  refine ⟨q, ph1 * ph2 * ph3, by simp [hph1, hph2, hph3], rfl, ?_⟩
  have hs1 : toSymp p1 = ((toSymp p).1 + (toSymp p).2, (toSymp p).2) := by
    apply Prod.ext <;> ext m
    · simp only [toSymp_fst_apply, hp1 m, Finsupp.add_apply, toSymp_snd_apply]
      exact congrArg Prod.fst (conjKbSite_pi_4_symp (p m))
    · simp only [toSymp_snd_apply, hp1 m]
      exact congrArg Prod.snd (conjKbSite_pi_4_symp (p m))
  have hs3 : toSymp q = ((toSymp p2).1, (toSymp p2).1 + (toSymp p2).2) := by
    apply Prod.ext <;> ext m
    · simp only [toSymp_fst_apply, hq m]
      exact congrArg Prod.fst (conjFhSite_pi_4_symp (p2 m))
    · simp only [toSymp_snd_apply, hq m, Finsupp.add_apply, toSymp_fst_apply]
      exact congrArg Prod.snd (conjFhSite_pi_4_symp (p2 m))
  rw [hs3, hs2, hs1]
  apply Prod.ext <;> dsimp only [cliffStep, mulT]
  · ext m
    simp only [shiftF2_add, Finsupp.add_apply]
    ring_nf

/-! ### Preservation of `localStar` by `tauUhInf h` -/

lemma conjDPauli_hermitian (p : PauliStringInf) :
    localStar (conjDPauli p) = conjDPauli p := by
  have hstep_conj : ∀ (accPh : ℂ) (accQ : PauliStringInf) (j : ℤ),
      conj accPh = accPh →
      (toSymp accQ).1 = (toSymp p).1 →
      (isInPlane (p j) != isInPlane (p (j + 1))) = true →
      conj (accPh * Complex.I * (pauliStringMul accQ (pauliSite j 3)).1 *
        (pauliStringMul (pauliStringMul accQ (pauliSite j 3)).2 (pauliSite (j + 1) 3)).1) =
      accPh * Complex.I * (pauliStringMul accQ (pauliSite j 3)).1 *
        (pauliStringMul (pauliStringMul accQ (pauliSite j 3)).2 (pauliSite (j + 1) 3)).1 := by
    intro accPh accQ j hph hqx hcond
    set r1 := pauliStringMul accQ (pauliSite j 3)
    set r2 := pauliStringMul r1.2 (pauliSite (j + 1) 3)
    have hr1_conj : conj r1.1 = (pauliStringMul (pauliSite j 3) accQ).1 := pauliStringMul_conj _ _
    have hr2_conj : conj r2.1 = (pauliStringMul (pauliSite (j + 1) 3) r1.2).1 := pauliStringMul_conj _ _
    have hsw1 : (pauliStringMul (pauliSite j 3) accQ).1 =
        (if isInPlane (p j) then (-1 : ℂ) else 1) * r1.1 := by
      have h := (pauliStringMul_swap accQ (pauliSite j 3)).2
      rw [h]
      congr 1
      have hj_mem : j ∈ accQ.support ∪ (pauliSite j 3).support :=
        Finset.mem_union_right _ (by rw [pauliSite_support_eq j (by decide)]; simp)
      rw [Finset.prod_eq_single j]
      · simp only [pauliSite_apply_self]
        have hx : pauliXBit (accQ j) = pauliXBit (p j) := by
          have := congrArg (fun v : ℤ →₀ ZMod 2 => v j) hqx; simpa using this
        have hbit : ∀ a b : Fin 4, pauliXBit a = pauliXBit b →
            (if a ≠ 0 ∧ (3 : Fin 4) ≠ 0 ∧ a ≠ 3 then (-1 : ℂ) else 1) =
            (if isInPlane b then (-1 : ℂ) else 1) := by
          intro a b; fin_cases a <;> fin_cases b <;> simp [pauliXBit, isInPlane]
        exact hbit (accQ j) (p j) hx
      · intro k _ hkj; simp [pauliSite_apply_ne hkj]
      · intro hc; exact absurd hj_mem hc
    have hsw2 : (pauliStringMul (pauliSite (j + 1) 3) r1.2).1 =
        (if isInPlane (p (j + 1)) then (-1 : ℂ) else 1) * r2.1 := by
      have h := (pauliStringMul_swap r1.2 (pauliSite (j + 1) 3)).2
      rw [h]
      congr 1
      have hj1_mem : j + 1 ∈ r1.2.support ∪ (pauliSite (j + 1) 3).support :=
        Finset.mem_union_right _ (by rw [pauliSite_support_eq (j + 1) (by decide)]; simp)
      rw [Finset.prod_eq_single (j + 1)]
      · simp only [pauliSite_apply_self]
        have hx1 : (toSymp r1.2).1 = (toSymp p).1 := by
          have hs1 := congrArg Prod.fst (toSymp_mul accQ (pauliSite j 3))
          simp only [r1, toSymp_pauliSite, pauliXBit, Finsupp.single_zero, add_zero] at hs1 ⊢
          rw [hs1, hqx]
        have hx : pauliXBit (r1.2 (j + 1)) = pauliXBit (p (j + 1)) := by
          have := congrArg (fun v : ℤ →₀ ZMod 2 => v (j + 1)) hx1; simpa using this
        have hbit : ∀ a b : Fin 4, pauliXBit a = pauliXBit b →
            (if a ≠ 0 ∧ (3 : Fin 4) ≠ 0 ∧ a ≠ 3 then (-1 : ℂ) else 1) =
            (if isInPlane b then (-1 : ℂ) else 1) := by
          intro a b; fin_cases a <;> fin_cases b <;> simp [pauliXBit, isInPlane]
        exact hbit (r1.2 (j + 1)) (p (j + 1)) hx
      · intro k _ hkj; simp [pauliSite_apply_ne hkj]
      · intro hc; exact absurd hj1_mem hc
    have hsign : (if isInPlane (p j) then (-1 : ℂ) else 1) *
        (if isInPlane (p (j + 1)) then (-1 : ℂ) else 1) = -1 := by
      cases h1 : isInPlane (p j) <;> cases h2 : isInPlane (p (j + 1)) <;> simp [h1, h2] at hcond ⊢
    simp only [map_mul, hph, Complex.conj_I, hr1_conj, hr2_conj, hsw1, hsw2]
    calc accPh * -Complex.I * ((if isInPlane (p j) then -1 else 1) * r1.1) *
            ((if isInPlane (p (j + 1)) then -1 else 1) * r2.1)
        = -(accPh * Complex.I * r1.1 * r2.1) *
            ((if isInPlane (p j) then -1 else 1) * (if isInPlane (p (j + 1)) then -1 else 1)) := by ring
      _ = accPh * Complex.I * r1.1 * r2.1 := by rw [hsign]; ring
  have hgen : ∀ (L : List ℤ) (accPh : ℂ) (accQ : PauliStringInf),
      conj accPh = accPh → (toSymp accQ).1 = (toSymp p).1 →
      localStar (match L.foldl
        (fun (acc : ℂ × PauliStringInf) j =>
          if isInPlane (p j) != isInPlane (p (j + 1)) then
            let (p1, q1) := pauliStringMul acc.2 (pauliSite j 3)
            let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
            (acc.1 * Complex.I * p1 * p2, q2)
          else acc)
        (accPh, accQ) with | (ph, out) => Finsupp.single out ph) =
      (match L.foldl
        (fun (acc : ℂ × PauliStringInf) j =>
          if isInPlane (p j) != isInPlane (p (j + 1)) then
            let (p1, q1) := pauliStringMul acc.2 (pauliSite j 3)
            let (p2, q2) := pauliStringMul q1 (pauliSite (j + 1) 3)
            (acc.1 * Complex.I * p1 * p2, q2)
          else acc)
        (accPh, accQ) with | (ph, out) => Finsupp.single out ph) := by
    intro L
    induction L with
    | nil =>
      intro accPh accQ hph _
      simp [localStar_single, hph]
    | cons j t ih =>
      intro accPh accQ hph hqx
      simp only [List.foldl_cons]
      by_cases hcond : (isInPlane (p j) != isInPlane (p (j + 1))) = true
      · rw [ite_eq_left hcond]
        apply ih
        · exact hstep_conj accPh accQ j hph hqx hcond
        · have hs1 := congrArg Prod.fst (toSymp_mul accQ (pauliSite j 3))
          have hs2 := congrArg Prod.fst (toSymp_mul (pauliStringMul accQ (pauliSite j 3)).2 (pauliSite (j + 1) 3))
          simp only [toSymp_pauliSite, pauliXBit, Finsupp.single_zero, add_zero] at hs1 hs2 ⊢
          rw [hs2, hs1, hqx]
      · rw [ite_eq_right hcond]
        exact ih accPh accQ hph hqx
  exact hgen _ 1 p (by simp) rfl

lemma tauUhInf_pi_4_single_hermitian (p : PauliStringInf) :
    localStar (tauUhInf (Real.pi / 4) (Finsupp.single p 1)) =
      tauUhInf (Real.pi / 4) (Finsupp.single p 1) := by
  have hKb_herm : ∀ q : PauliStringInf,
      localStar (applySiteChannel (conjKbSite (Real.pi / 4)) q) =
        applySiteChannel (conjKbSite (Real.pi / 4)) q := by
    intro q
    unfold applySiteChannel
    have hgen : ∀ (L : List ℤ) (accQ : PauliStringInf) (accPh : ℂ),
        L.Nodup → (∀ j ∈ L, j ∈ q.support) → (∀ j ∈ L, accQ j = 0) → conj accPh = accPh →
        localStar (L.foldl (fun acc j => localMul acc (conjKbSite (Real.pi / 4) j (q j)))
          (Finsupp.single accQ accPh)) =
        L.foldl (fun acc j => localMul acc (conjKbSite (Real.pi / 4) j (q j)))
          (Finsupp.single accQ accPh) := by
      intro L; induction L with
      | nil => intro accQ accPh _ _ _ hph; simp [localStar_single, hph]
      | cons j t ih =>
        intro accQ accPh hnd hmem hdisj hph
        have hjt : j ∉ t := (List.nodup_cons.mp hnd).1
        have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
        have hjp : q j ≠ 0 := Finsupp.mem_support_iff.mp (hmem j (List.mem_cons_self ..))
        let f : Fin 4 → Fin 4 := fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
        let sg : Fin 4 → ℂ := fun | 2 => -1 | _ => 1
        have hkb : conjKbSite (Real.pi / 4) j (q j) =
            Finsupp.single (pauliSite j (f (q j))) (sg (q j)) := by
          rw [conjKbSite_pi_4]
          match h : q j with
          | 0 => exact absurd h hjp | 1 => rfl | 2 => simp [f, sg] | 3 => rfl
        have hfp : f (q j) ≠ 0 := by
          match h : q j with | 0 => exact absurd h hjp | 1 => decide | 2 => decide | 3 => decide
        have hsg_real : conj (sg (q j)) = sg (q j) := by
          match h : q j with | 0 => exact absurd h hjp | 1 => simp [sg] | 2 => simp [sg] | 3 => simp [sg]
        simp only [List.foldl_cons, hkb, localMul_single]
        have hd := pauliStringMul_comm_disjoint accQ (pauliSite j (f (q j))) (by
          rw [pauliSite_support_eq j hfp, Finset.disjoint_right]
          intro x hx1 hx2; rw [Finset.mem_singleton] at hx1; subst hx1
          exact (Finsupp.mem_support_iff.mp hx2) (hdisj x (List.mem_cons_self ..)))
        rw [hd.1, hd.2, mul_one]
        exact ih _ _ hnd' (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) (fun x hx => by
          have hxj : x ≠ j := fun h => by subst h; exact hjt hx
          rw [Finsupp.add_apply, hdisj x (List.mem_cons_of_mem _ hx),
              pauliSite_apply_ne hxj, add_zero]) (by simp [hph, hsg_real])
    exact hgen (q.support.sort (· ≤ ·)) 0 1 (Finset.sort_nodup _ _)
      (fun j hj => (Finset.mem_sort (· ≤ ·)).mp hj) (fun _ _ => rfl) (by simp)
  have hFh_herm : ∀ q : PauliStringInf,
      localStar (applySiteChannel (conjFhSite (Real.pi / 4)) q) =
        applySiteChannel (conjFhSite (Real.pi / 4)) q := by
    intro q
    unfold applySiteChannel
    have hgen : ∀ (L : List ℤ) (accQ : PauliStringInf) (accPh : ℂ),
        L.Nodup → (∀ j ∈ L, j ∈ q.support) → (∀ j ∈ L, accQ j = 0) → conj accPh = accPh →
        localStar (L.foldl (fun acc j => localMul acc (conjFhSite (Real.pi / 4) j (q j)))
          (Finsupp.single accQ accPh)) =
        L.foldl (fun acc j => localMul acc (conjFhSite (Real.pi / 4) j (q j)))
          (Finsupp.single accQ accPh) := by
      intro L; induction L with
      | nil => intro accQ accPh _ _ _ hph; simp [localStar_single, hph]
      | cons j t ih =>
        intro accQ accPh hnd hmem hdisj hph
        have hjt : j ∉ t := (List.nodup_cons.mp hnd).1
        have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
        have hjp : q j ≠ 0 := Finsupp.mem_support_iff.mp (hmem j (List.mem_cons_self ..))
        let f : Fin 4 → Fin 4 := fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
        let sg : Fin 4 → ℂ := fun | 1 => -1 | _ => 1
        have hfh : conjFhSite (Real.pi / 4) j (q j) =
            Finsupp.single (pauliSite j (f (q j))) (sg (q j)) := by
          rw [conjFhSite_pi_4]
          match h : q j with
          | 0 => exact absurd h hjp | 1 => simp [f, sg] | 2 => rfl | 3 => rfl
        have hfp : f (q j) ≠ 0 := by
          match h : q j with | 0 => exact absurd h hjp | 1 => decide | 2 => decide | 3 => decide
        have hsg_real : conj (sg (q j)) = sg (q j) := by
          match h : q j with | 0 => exact absurd h hjp | 1 => simp [sg] | 2 => simp [sg] | 3 => simp [sg]
        simp only [List.foldl_cons, hfh, localMul_single]
        have hd := pauliStringMul_comm_disjoint accQ (pauliSite j (f (q j))) (by
          rw [pauliSite_support_eq j hfp, Finset.disjoint_right]
          intro x hx1 hx2; rw [Finset.mem_singleton] at hx1; subst hx1
          exact (Finsupp.mem_support_iff.mp hx2) (hdisj x (List.mem_cons_self ..)))
        rw [hd.1, hd.2, mul_one]
        exact ih _ _ hnd' (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) (fun x hx => by
          have hxj : x ≠ j := fun h => by subst h; exact hjt hx
          rw [Finsupp.add_apply, hdisj x (List.mem_cons_of_mem _ hx),
              pauliSite_apply_ne hxj, add_zero]) (by simp [hph, hsg_real])
    exact hgen (q.support.sort (· ≤ ·)) 0 1 (Finset.sort_nodup _ _)
      (fun j hj => (Finset.mem_sort (· ≤ ·)).mp hj) (fun _ _ => rfl) (by simp)
  rw [tauUhInf_single_comp]
  obtain ⟨p1, ph1, _, _, heq1⟩ := applySiteChannel_conjKbSite_pi_4 p
  have hph1_real : conj ph1 = ph1 := by
    have hH := hKb_herm p; rw [heq1, localStar_single] at hH
    simpa using congrArg (fun A : LocalOpInf => A p1) hH
  rw [heq1, applyLinInf_single, applyLinInf_smul]
  obtain ⟨p2, ph2, _, heq2, _⟩ := conjDPauli_toSymp p1
  have hph2_real : conj ph2 = ph2 := by
    have hH := conjDPauli_hermitian p1; rw [heq2, localStar_single] at hH
    simpa using congrArg (fun A : LocalOpInf => A p2) hH
  rw [heq2, applyLinInf_single, smul_smul]
  obtain ⟨q, ph3, _, _, heq3⟩ := applySiteChannel_conjFhSite_pi_4 p2
  have hph3_real : conj ph3 = ph3 := by
    have hH := hFh_herm p2; rw [heq3, localStar_single] at hH
    simpa using congrArg (fun A : LocalOpInf => A q) hH
  rw [heq3, Finsupp.smul_single, smul_eq_mul, localStar_single]
  congr 1; simp [hph1_real, hph2_real, hph3_real]

/-! ## 3. Proof of `thm_gap_pi_4` (Main Theorem 3 part (3a)) -/

/-- Reverse polynomial of `f` relative to shift `m`: `revPoly m f = ∑_{i ∈ f.support} X^(m - i)`. -/
noncomputable def revPoly (m : ℕ) (f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  f.support.sum fun i => Polynomial.X ^ (m - i)

lemma zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl hc
  · rfl

lemma eval_one_revPoly (m : ℕ) (f : Polynomial (ZMod 2)) :
    (revPoly m f).eval 1 = f.eval 1 := by
  unfold revPoly
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
    Finset.sum_const, nsmul_eq_mul]
  rw [Polynomial.sum_def]
  have h1 : ∑ e ∈ f.support, f.coeff e = ∑ e ∈ f.support, (1 : ZMod 2) :=
    Finset.sum_congr rfl fun i hi => zmod2_eq_one_of_ne_zero (Polynomial.mem_support_iff.mp hi)
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma revPoly_coeff (m : ℕ) (f : Polynomial (ZMod 2))
    (hdeg : ∀ i ∈ f.support, i ≤ m) (j : ℕ) :
    (revPoly m f).coeff j = if j ≤ m then f.coeff (m - j) else 0 := by
  unfold revPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hjm : j ≤ m
  · rw [ite_eq_left hjm]
    by_cases hmem : m - j ∈ f.support
    · rw [Finset.sum_eq_single (m - j)]
      · have hsub : m - (m - j) = j := by omega
        rw [Polynomial.coeff_X_pow, ite_eq_left hsub.symm]
        exact (zmod2_eq_one_of_ne_zero (Polynomial.mem_support_iff.mp hmem)).symm
      · intro i hi hne
        have hi' := hdeg i hi
        rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]
      · intro h; exact absurd hmem h
    · rw [Polynomial.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero; intro i hi
      have hi' := hdeg i hi
      rw [Polynomial.coeff_X_pow, ite_eq_right]
      intro heq; apply hmem
      convert hi using 1; omega
  · rw [ite_eq_right hjm]
    apply Finset.sum_eq_zero; intro i hi
    rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]

lemma coeff_X_add_one_mul (f : Polynomial (ZMod 2)) (k : ℕ) :
    ((Polynomial.X + 1) * f).coeff k = (if 0 < k then f.coeff (k - 1) else 0) + f.coeff k := by
  rw [add_mul, one_mul, Polynomial.coeff_add]
  congr 1
  cases k with
  | zero => simp
  | succ k' => simp [Polynomial.coeff_X_mul]

lemma revPoly_mul_X_add_one (m : ℕ) (f : Polynomial (ZMod 2))
    (hdeg : ∀ i ∈ f.support, i ≤ m) :
    revPoly (m + 1) ((Polynomial.X + 1) * f) = (Polynomial.X + 1) * revPoly m f := by
  have hdeg' : ∀ i ∈ ((Polynomial.X + 1) * f).support, i ≤ m + 1 := by
    intro i hi
    by_contra hgt; push Not at hgt
    apply Polynomial.mem_support_iff.mp hi
    rw [coeff_X_add_one_mul]
    have h1 : f.coeff i = 0 := by
      by_contra hne; exact absurd (hdeg i (Polynomial.mem_support_iff.mpr hne)) (by omega)
    have h2 : f.coeff (i - 1) = 0 := by
      by_contra hne; exact absurd (hdeg (i - 1) (Polynomial.mem_support_iff.mpr hne)) (by omega)
    split_ifs <;> simp [h1, h2]
  ext k
  rw [revPoly_coeff (m + 1) _ hdeg' k, coeff_X_add_one_mul]
  by_cases hk : k ≤ m + 1
  · rw [ite_eq_left hk, coeff_X_add_one_mul]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [lt_self_iff_false, ite_false, zero_add, Nat.sub_zero, revPoly_coeff m f hdeg 0]
      have htop : f.coeff (m + 1) = 0 := by
        by_contra hne; exact absurd (hdeg (m + 1) (Polynomial.mem_support_iff.mpr hne)) (by omega)
      simp [htop]
    · have hpos : 0 < k := by omega
      rw [ite_eq_left hpos, revPoly_coeff m f hdeg (k - 1), revPoly_coeff m f hdeg k]
      rw [ite_eq_left (show k - 1 ≤ m by omega)]
      by_cases hkm : k ≤ m
      · rw [ite_eq_left hkm, ite_eq_left (show 0 < m + 1 - k by omega)]
        have ha : m - (k - 1) = m + 1 - k := by omega
        have hb : m - k = m + 1 - k - 1 := by omega
        rw [ha, hb, add_comm]
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        simp
  · rw [ite_eq_right hk, coeff_X_add_one_mul]
    rw [revPoly_coeff m f hdeg (k - 1), revPoly_coeff m f hdeg k]
    rw [ite_eq_right (show ¬k - 1 ≤ m by omega), ite_eq_right (show ¬k ≤ m by omega), ite_self, add_zero]


end StrongETHCircuits
