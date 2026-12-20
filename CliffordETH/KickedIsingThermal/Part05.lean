import ChallengeDefs
import CliffordETH.CartierChevalley
import CliffordETH.KickedIsingRenorm
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import CliffordETH.KickedIsingThermal.Part04

namespace CliffordETH
open scoped Matrix
section Case1NonThermal
/-- Ring homomorphism `Laurent1 →+* F2Y` sending `single n 1 ↦ yF ^ n`. -/
noncomputable def laurent1ToF2Y : Laurent1 →+* F2Y :=
  AddMonoidAlgebra.liftNCRingHom (ZMod.castHom (dvd_refl 2) F2Y)
    { toFun := fun n => yF ^ Multiplicative.toAdd n
      map_one' := rfl
      map_mul' := fun a b => by
        have hy : yF ≠ 0 := by
          intro h0
          have hinj := IsFractionRing.injective (Polynomial (ZMod 2)) F2Y
          have hx0 : (Polynomial.X : Polynomial (ZMod 2)) = 0 := hinj (by rw [map_zero]; exact h0)
          exact Polynomial.X_ne_zero hx0
        exact zpow_add₀ hy _ _ }
    (fun _ _ => mul_comm _ _)

lemma laurent1ToF2Y_single (n : ℤ) (c : ZMod 2) :
    laurent1ToF2Y (AddMonoidAlgebra.single n c) = ZMod.castHom (dvd_refl 2) F2Y c * yF ^ n := by
  unfold laurent1ToF2Y
  exact AddMonoidAlgebra.liftNCRingHom_single _ _ _ n c

lemma laurent1ToF2Y_kiTrace : laurent1ToF2Y kiTrace = tF := by
  unfold kiTrace yInv yVar tF
  rw [map_add, map_add, laurent1ToF2Y_single, map_one, laurent1ToF2Y_single]
  simp only [map_one, one_mul, zpow_neg_one, zpow_one]

/-- `laurent1ToF2Y` is injective: `Laurent1 ↪ F2Y`. -/
lemma laurent1ToF2Y_injective : Function.Injective laurent1ToF2Y := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hsupp : f.coeff.support.Nonempty := by
    by_contra hemp
    apply hne
    ext n
    by_contra hcn
    exact hemp ⟨n, Finsupp.mem_support_iff.mpr hcn⟩
  let m : ℤ := f.coeff.support.min' hsupp
  let g : Laurent1 := AddMonoidAlgebra.single (-m) 1 * f
  have hgnz : g ≠ 0 := by
    intro h0
    have hcoeff : g.coeff 0 = 0 := by rw [h0]; rfl
    rw [laurent1_single_one_mul_coeff, show 0 - (-m) = m by omega] at hcoeff
    exact (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp)) hcoeff
  have hnonneg : ∀ n ∈ g.coeff.support, 0 ≤ n := by
    intro n hn
    rw [Finsupp.mem_support_iff, laurent1_single_one_mul_coeff, show n - (-m) = n + m by omega] at hn
    have hle := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hn)
    omega
  let p : Polynomial (ZMod 2) := ∑ n ∈ g.coeff.support, Polynomial.monomial n.toNat (g.coeff n)
  have hpnz : p ≠ 0 := by
    intro hp0
    have h0 : p.coeff 0 = 0 := by rw [hp0]; rfl
    have hc : p.coeff 0 = g.coeff 0 := by
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases h0m : (0 : ℤ) ∈ g.coeff.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro n hn hne0
          have hnn := hnonneg n hn
          have : n.toNat ≠ 0 := by omega
          simp [this]
        · intro h; exact absurd h0m h
      · have hzero : g.coeff 0 = 0 := by
          by_contra hc0; exact h0m (Finsupp.mem_support_iff.mpr hc0)
        rw [hzero]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnn := hnonneg n hn
        have hne0 : n ≠ 0 := fun h => h0m (h ▸ hn)
        have : n.toNat ≠ 0 := by omega
        simp [this]
    rw [hc, laurent1_single_one_mul_coeff, show 0 - (-m) = m by omega] at h0
    exact (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp)) h0
  have hmap : algebraMap (Polynomial (ZMod 2)) F2Y p = laurent1ToF2Y g := by
    simp only [p, map_sum]
    have hg_eq : g = ∑ n ∈ g.coeff.support, AddMonoidAlgebra.single n (g.coeff n) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
      change g.coeff k = (∑ n ∈ g.coeff.support, AddMonoidAlgebra.single n (g.coeff n)).coeff k
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      by_cases hk : k ∈ g.coeff.support
      · rw [Finset.sum_eq_single k]
        · rw [laurent1_single_coeff, ite_eq_left rfl]
        · intro n _ hnk
          rw [laurent1_single_coeff, ite_eq_right hnk]
        · intro h; exact absurd hk h
      · rw [Finset.sum_eq_zero fun n hn => by
          have : n ≠ k := fun h => hk (h ▸ hn)
          rw [laurent1_single_coeff, ite_eq_right this]]
        exact not_not.mp (mt Finsupp.mem_support_iff.mpr hk)
    conv_rhs => rw [hg_eq, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [laurent1ToF2Y_single, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hnn := hnonneg n hn
    have hpow : yF ^ n.toNat = yF ^ n := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    rw [show algebraMap (Polynomial (ZMod 2)) F2Y Polynomial.X = yF from rfl, hpow]
    have hc : algebraMap (Polynomial (ZMod 2)) F2Y (Polynomial.C (g.coeff n)) =
        ZMod.castHom (dvd_refl 2) F2Y (g.coeff n) := by
      rcases zmod2_eq_0_or_1 (g.coeff n) with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    rw [hc]
  have hg0 : laurent1ToF2Y g = 0 := by
    simp only [g, map_mul, hf, mul_zero]
  rw [hg0] at hmap
  exact hpnz (IsFractionRing.injective (Polynomial (ZMod 2)) F2Y (by simpa using hmap))

/-- Ring homomorphism `Laurent1 →+* KiField` sending `single n 1 ↦ yK ^ n`. -/
noncomputable def laurent1ToKi : Laurent1 →+* KiField :=
  (AdjoinRoot.of kiMinPoly).comp laurent1ToF2Y

lemma laurent1ToKi_single (n : ℤ) (c : ZMod 2) :
    laurent1ToKi (AddMonoidAlgebra.single n c) =
      AdjoinRoot.of kiMinPoly (ZMod.castHom (dvd_refl 2) F2Y c) * yK ^ n := by
  simp only [laurent1ToKi, RingHom.comp_apply, laurent1ToF2Y_single, map_mul, map_zpow₀]; rfl

/-- `kiCheb (2 ^ j) ≠ 0`. -/
lemma kiCheb_two_pow_ne_zero (j : ℕ) : kiCheb ((2 : ℤ) ^ j) ≠ 0 := by
  intro h0
  have htop := kiCheb_top_coeff (2 ^ j) (Nat.one_le_pow j 2 (by norm_num))
  push_cast at htop
  rw [h0] at htop
  exact zero_ne_one htop.1

/-- For any nonzero `v : Fin 2 → Laurent1` and any `a b : Laurent1`,
`a • v + b • (kiMatrix.mulVec v) = 0` implies `a = 0 ∧ b = 0`. -/
lemma kiMatrix_lin_indep {v : Fin 2 → Laurent1} (hv : v ≠ 0) {a b : Laurent1}
    (h : a • v + b • kiMatrix.mulVec v = 0) : a = 0 ∧ b = 0 := by
  have h0 : (a + b) * v 0 + b * v 1 = 0 := by
    have hc := congr_fun h 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.mulVec, dotProduct, kiMatrix, Fin.sum_univ_two] at hc
    exact (by
      calc (a + b) * v 0 + b * v 1 = a * v 0 + b * (1 * v 0 + 1 * v 1) := by ring
        _ = 0 := hc)
  have h1 : b * kiTrace * v 0 + (a + b * (kiTrace + 1)) * v 1 = 0 := by
    have hc := congr_fun h 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.mulVec, dotProduct, kiMatrix, Fin.sum_univ_two] at hc
    exact (by
      calc b * kiTrace * v 0 + (a + b * (kiTrace + 1)) * v 1
          = a * v 1 + b * (kiTrace * v 0 + (kiTrace + 1) * v 1) := by ring
        _ = 0 := hc)
  have h2 : (2 : Laurent1) = 0 := by
    ext n; simp [show (2 : ZMod 2) = 0 by decide]
  have hdet_v0 : (a ^ 2 + kiTrace * a * b + b ^ 2) * v 0 = 0 := by
    have hcomb := congr_arg (fun x => x) (by
      linear_combination (a + b * (kiTrace + 1)) * h0 - b * h1 :
        (a ^ 2 + kiTrace * a * b + 2 * a * b + b ^ 2 + kiTrace * b ^ 2 - kiTrace * b ^ 2) * v 0 = 0)
    have hrw : (a ^ 2 + kiTrace * a * b + 2 * a * b + b ^ 2 + kiTrace * b ^ 2 - kiTrace * b ^ 2) * v 0 =
        (a ^ 2 + kiTrace * a * b + b ^ 2) * v 0 + (a * b * v 0) * 2 := by ring
    rw [hrw, h2, mul_zero, add_zero] at hcomb
    exact hcomb
  have hdet_v1 : (a ^ 2 + kiTrace * a * b + b ^ 2) * v 1 = 0 := by
    have hcomb := congr_arg (fun x => x) (by
      linear_combination (a + b) * h1 - b * kiTrace * h0 :
        (a ^ 2 + kiTrace * a * b + 2 * a * b + b ^ 2 + kiTrace * b ^ 2 - kiTrace * b ^ 2) * v 1 = 0)
    have hrw : (a ^ 2 + kiTrace * a * b + 2 * a * b + b ^ 2 + kiTrace * b ^ 2 - kiTrace * b ^ 2) * v 1 =
        (a ^ 2 + kiTrace * a * b + b ^ 2) * v 1 + (a * b * v 1) * 2 := by ring
    rw [hrw, h2, mul_zero, add_zero] at hcomb
    exact hcomb
  have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact hv (funext fun i => by fin_cases i <;> simp [hnot.1, hnot.2])
  have hq : a ^ 2 + kiTrace * a * b + b ^ 2 = 0 := by
    rcases hv_nz with h0nz | h1nz
    · have := congr_arg laurent1ToF2Y hdet_v0
      simp only [map_mul, map_zero] at this
      have hv0F : laurent1ToF2Y (v 0) ≠ 0 := fun hz => h0nz (laurent1ToF2Y_injective (by simpa using hz))
      exact laurent1ToF2Y_injective (by simpa using (mul_eq_zero.mp this).resolve_right hv0F)
    · have := congr_arg laurent1ToF2Y hdet_v1
      simp only [map_mul, map_zero] at this
      have hv1F : laurent1ToF2Y (v 1) ≠ 0 := fun hz => h1nz (laurent1ToF2Y_injective (by simpa using hz))
      exact laurent1ToF2Y_injective (by simpa using (mul_eq_zero.mp this).resolve_right hv1F)
  have hb0 : b = 0 := by
    by_contra hbnz
    have hbF : laurent1ToF2Y b ≠ 0 := fun hz => hbnz (laurent1ToF2Y_injective (by simpa using hz))
    have hqF := congr_arg laurent1ToF2Y hq
    simp only [map_add, map_mul, map_pow, map_zero, laurent1ToF2Y_kiTrace] at hqF
    apply kiMinPoly_no_root (laurent1ToF2Y a / laurent1ToF2Y b)
    field_simp [hbF]
    linear_combination hqF
  have ha0 : a = 0 := by
    rw [hb0] at hq
    have hsq : a ^ 2 = 0 := by simpa using hq
    have := congr_arg laurent1ToF2Y hsq
    simp only [map_pow, map_zero] at this
    exact laurent1ToF2Y_injective (by simpa using eq_zero_of_pow_eq_zero this)
  exact ⟨ha0, hb0⟩

/-- For any nonzero `v`, `j : ℕ`, and `f g : Laurent1`,
`(frob2^[j] f) • v + (frob2^[j] g) • (kiMatrixPow (2^j) *ᵥ v) = 0 → f = 0 ∧ g = 0`. -/
lemma kiOrbit_lin_indep {v : Fin 2 → Laurent1} (hv : v ≠ 0) (j : ℕ) {f g : Laurent1}
    (h : (frob2^[j] f) • v + (frob2^[j] g) • ((kiMatrixPow ((2 : ℤ) ^ j)).mulVec v) = 0) :
    f = 0 ∧ g = 0 := by
  have hrewrite :
      (frob2^[j] f + frob2^[j] g * kiCheb ((2 : ℤ) ^ j - 1)) • v +
      (frob2^[j] g * kiCheb ((2 : ℤ) ^ j)) • kiMatrix.mulVec v = 0 := by
    rw [kiMatrixPow_eq_cheb, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h
    funext i
    have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination hi
  have ⟨ha, hb⟩ := kiMatrix_lin_indep hv hrewrite
  have hgf : frob2^[j] g = 0 := by
    have := congr_arg laurent1ToF2Y hb
    simp only [map_mul, map_zero] at this
    have hc : laurent1ToF2Y (kiCheb ((2 : ℤ) ^ j)) ≠ 0 :=
      fun hz => kiCheb_two_pow_ne_zero j (laurent1ToF2Y_injective (by simpa using hz))
    exact laurent1ToF2Y_injective (by simpa using (mul_eq_zero.mp this).resolve_right hc)
  have hff : frob2^[j] f = 0 := by
    rw [hgf, zero_mul, add_zero] at ha; exact ha
  have hpow_zero : ∀ x : Laurent1, frob2^[j] x = 0 → x = 0 := by
    intro x hx
    rw [frob2_iter_eq_pow] at hx
    have := congr_arg laurent1ToF2Y hx
    simp only [map_pow, map_zero] at this
    exact laurent1ToF2Y_injective (by simpa using eq_zero_of_pow_eq_zero this)
  exact ⟨hpow_zero f hff, hpow_zero g hgf⟩

/-- `kiMatrixPow (2 ^ j)` satisfies the Frobenius-shifted minimal polynomial
`(kiMatrixPow p)^2 + frob2^[j] kiTrace • kiMatrixPow p + 1 = 0`. -/
lemma kiMatrixPow_two_pow_charpoly (j : ℕ) :
    kiMatrixPow ((2 : ℤ) ^ j) * kiMatrixPow ((2 : ℤ) ^ j) +
      frob2^[j] kiTrace • kiMatrixPow ((2 : ℤ) ^ j) + 1 = 0 := by
  have h2 : (2 : Laurent1) = 0 := by
    ext n; simp [show (2 : ZMod 2) = 0 by decide]
  have h2eq : ∀ X : Matrix (Fin 2) (Fin 2) Laurent1, X + X = 0 := by
    intro X; ext i l n; simp [CharTwo.add_self_eq_zero]
  have hbase : kiMatrix * kiMatrix + kiTrace • kiMatrix + 1 = 0 := by
    have h11 : ∀ x : Laurent1, x + x = 0 := fun x => by
      ext n; simp [CharTwo.add_self_eq_zero]
    refine Matrix.ext fun i l => ?_
    fin_cases i <;> fin_cases l
    · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_two,
        kiMatrix, Matrix.of_apply, one_mul, mul_one]
      simp only [ite_true]
      calc (1 : Laurent1) + kiTrace + kiTrace + 1 = (1 + 1) + (kiTrace + kiTrace) := by ring
        _ = 0 := by rw [h11, h11, add_zero]
    · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_two,
        kiMatrix, Matrix.of_apply, one_mul, mul_one]
      rw [ite_eq_right (by decide), add_zero]
      calc (1 : Laurent1) + (kiTrace + 1) + kiTrace = (1 + 1) + (kiTrace + kiTrace) := by ring
        _ = 0 := by rw [h11, h11, add_zero]
    · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_two,
        kiMatrix, Matrix.of_apply, mul_one]
      rw [ite_eq_right (by decide), add_zero]
      calc kiTrace + (kiTrace + 1) * kiTrace + kiTrace * kiTrace
          = (kiTrace + kiTrace) + (kiTrace * kiTrace + kiTrace * kiTrace) := by ring
        _ = 0 := by rw [h11, h11, add_zero]
    · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_two,
        kiMatrix, Matrix.of_apply, mul_one]
      simp only [ite_true]
      linear_combination (kiTrace ^ 2 + 2 * kiTrace + 1) * h2
  induction j with
  | zero =>
    rw [pow_zero, Function.iterate_zero_apply]
    simpa [kiMatrixPow] using hbase
  | succ j ih =>
    have hp : (2 : ℤ) ^ (j + 1) = (2 : ℤ) ^ j + (2 : ℤ) ^ j := by ring
    have hsq : kiMatrixPow ((2 : ℤ) ^ (j + 1)) =
        kiMatrixPow ((2 : ℤ) ^ j) * kiMatrixPow ((2 : ℤ) ^ j) := by
      rw [hp, kiMatrixPow_add]
    set M := kiMatrixPow ((2 : ℤ) ^ j)
    set t := frob2^[j] kiTrace
    have ih' : M * M + t • M + 1 = 0 := ih
    have hM2 : kiMatrixPow ((2 : ℤ) ^ (j + 1)) = t • M + 1 := by
      rw [hsq]
      calc M * M = (M * M + t • M + 1) + (t • M + 1) := by
              have : (M * M + t • M + 1) + (t • M + 1) = M * M + ((t • M + 1) + (t • M + 1)) := by abel
              rw [this, h2eq, add_zero]
        _ = t • M + 1 := by rw [ih', zero_add]
    have hfrob_succ : frob2^[j + 1] kiTrace = t ^ 2 := by
      rw [Function.iterate_succ_apply', frob2_eq_sq]
    rw [hM2, hfrob_succ]
    have hmul : (t • M + 1) * (t • M + 1) = t ^ 2 • (M * M) + 1 := by
      rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, ← sq]
      calc t ^ 2 • (M * M) + t • M + (t • M + 1)
          = t ^ 2 • (M * M) + ((t • M + t • M) + 1) := by abel
        _ = t ^ 2 • (M * M) + 1 := by rw [h2eq, zero_add]
    rw [hmul]
    calc t ^ 2 • (M * M) + 1 + t ^ 2 • (t • M + 1) + 1
        = t ^ 2 • (M * M + t • M + 1) + (1 + 1) := by simp only [smul_add]; abel
      _ = 0 := by rw [ih', smul_zero, zero_add, h2eq]

/-- Helper: iterated circuit phase for `n : ℕ` (structural recursion). -/
noncomputable def kiPhasePowNat (α : CliffordCircuit 2 1 1) : ℕ → PauliVec 2 1 1 → ℂ
  | 0, _ => 1
  | n + 1, u => α.phase u * kiPhasePowNat α n (α.M.mulVec u)

/-- Helper: iterated circuit phase for `k : ℤ` (only used on `Int.ofNat`). -/
noncomputable def kiPhasePow (α : CliffordCircuit 2 1 1) (k : ℤ) (u : PauliVec 2 1 1) : ℂ :=
  match k with
  | Int.ofNat n => kiPhasePowNat α n u
  | Int.negSucc _ => 1

lemma kiPhasePow_pm_one (α : CliffordCircuit 2 1 1) (k : ℤ) (u : PauliVec 2 1 1) :
    kiPhasePow α k u = 1 ∨ kiPhasePow α k u = -1 := by
  have hgen : ∀ n : ℕ, ∀ w : PauliVec 2 1 1,
      kiPhasePowNat α n w = 1 ∨ kiPhasePowNat α n w = -1 := by
    intro n
    induction n with
    | zero => intro _; left; rfl
    | succ n ih =>
      intro w
      have h1 := sq_eq_one_iff.mp (α.phase_order w)
      have h2 := ih (α.M.mulVec w)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [kiPhasePowNat, h1, h2]
  cases k with
  | ofNat n => exact hgen n u
  | negSucc _ => left; rfl

lemma kiPhasePow_shift (α : CliffordCircuit 2 1 1) (k : ℤ) (a : Fin 1 → ℤ) (u : PauliVec 2 1 1) :
    kiPhasePow α k (shiftVec a u) = kiPhasePow α k u := by
  have hgen : ∀ n : ℕ, ∀ w : PauliVec 2 1 1,
      kiPhasePowNat α n (shiftVec a w) = kiPhasePowNat α n w := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro w
      have hs : α.M.mulVec (shiftVec a w) = shiftVec a (α.M.mulVec w) := by
        funext i; simp only [Matrix.mulVec, dotProduct, shiftVec, mul_left_comm, Finset.mul_sum]
      simp only [kiPhasePowNat, α.phase_shift, hs, ih]
  cases k with
  | ofNat n => exact hgen n u
  | negSucc _ => rfl

lemma kiPhasePow_nat_add (α : CliffordCircuit 2 1 1) (m n : ℕ) (u : PauliVec 2 1 1) :
    kiPhasePow α (Int.ofNat (m + n)) u =
    kiPhasePow α (Int.ofNat m) u * kiPhasePow α (Int.ofNat n) ((symplecticPow α.M (m : ℤ)).mulVec u) := by
  change kiPhasePowNat α (m + n) u =
    kiPhasePowNat α m u * kiPhasePowNat α n ((symplecticPow α.M (m : ℤ)).mulVec u)
  induction m generalizing u with
  | zero => simp [kiPhasePowNat, symplecticPow]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [kiPhasePowNat, ih (α.M.mulVec u), mul_assoc]
    congr 2
    rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega,
        symplecticPow_add α.symplectic (m : ℤ) 1, Matrix.mulVec_mulVec]
    have h1 : symplecticPow α.M 1 = α.M := by
      simp only [symplecticPow, pow_one]
    rw [h1]

lemma kiPhasePow_nat_hom (α : CliffordCircuit 2 1 1) (m : ℕ) (u w : PauliVec 2 1 1) :
    kiPhasePow α (Int.ofNat m) u * kiPhasePow α (Int.ofNat m) w *
      weylCocycle ((symplecticPow α.M (m : ℤ)).mulVec u) ((symplecticPow α.M (m : ℤ)).mulVec w) =
    weylCocycle u w * kiPhasePow α (Int.ofNat m) (u + w) := by
  change kiPhasePowNat α m u * kiPhasePowNat α m w *
      weylCocycle ((symplecticPow α.M (m : ℤ)).mulVec u) ((symplecticPow α.M (m : ℤ)).mulVec w) =
    weylCocycle u w * kiPhasePowNat α m (u + w)
  induction m generalizing u w with
  | zero => simp [kiPhasePowNat, symplecticPow]
  | succ m ih =>
    have hstep : ∀ x : PauliVec 2 1 1,
        (symplecticPow α.M ((m + 1 : ℕ) : ℤ)).mulVec x =
        (symplecticPow α.M (m : ℤ)).mulVec (α.M.mulVec x) := by
      intro x
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega,
          symplecticPow_add α.symplectic (m : ℤ) 1, Matrix.mulVec_mulVec]
      congr 1; simp only [symplecticPow, pow_one]
    rw [hstep u, hstep w]
    simp only [kiPhasePowNat]
    have hih : kiPhasePowNat α m (α.M.mulVec u) * kiPhasePowNat α m (α.M.mulVec w) *
        weylCocycle ((symplecticPow α.M (m : ℤ)).mulVec (α.M.mulVec u))
                    ((symplecticPow α.M (m : ℤ)).mulVec (α.M.mulVec w)) =
        weylCocycle (α.M.mulVec u) (α.M.mulVec w) * kiPhasePowNat α m (α.M.mulVec (u + w)) := by
      rw [Matrix.mulVec_add]; exact ih (α.M.mulVec u) (α.M.mulVec w)
    have hα := α.phase_hom u w
    calc α.phase u * kiPhasePowNat α m (α.M.mulVec u) *
          (α.phase w * kiPhasePowNat α m (α.M.mulVec w)) *
          weylCocycle ((symplecticPow α.M (m : ℤ)).mulVec (α.M.mulVec u))
            ((symplecticPow α.M (m : ℤ)).mulVec (α.M.mulVec w))
        = (α.phase u * α.phase w) *
          (kiPhasePowNat α m (α.M.mulVec u) * kiPhasePowNat α m (α.M.mulVec w) *
            weylCocycle ((symplecticPow α.M (m : ℤ)).mulVec (α.M.mulVec u))
              ((symplecticPow α.M (m : ℤ)).mulVec (α.M.mulVec w))) := by ring
      _ = (α.phase u * α.phase w * weylCocycle (α.M.mulVec u) (α.M.mulVec w)) *
          kiPhasePowNat α m (α.M.mulVec (u + w)) := by rw [hih]; ring
      _ = weylCocycle u w * (α.phase (u + w) * kiPhasePowNat α m (α.M.mulVec (u + w))) := by
          rw [hα]; ring

lemma shiftVec_add {d m : ℕ} (a b : Fin d → ℤ) (u : PauliVec 2 d m) :
    shiftVec a (shiftVec b u) = shiftVec (a + b) u := by
  funext i
  simp only [shiftVec, ← mul_assoc, shiftMonomial_mul]

lemma weylCocycle2_comm_of_pairing_zero {d m : ℕ} (u w : PauliVec 2 d m)
    (h : symplecticPairing u w = 0) :
    weylCocycle u w = weylCocycle w u := by
  rw [weylCocycle2_comm, h, ZMod.val_zero, pow_zero, one_mul]

lemma weylCocycle2_pm_one_of_comm {d m : ℕ} (u w : PauliVec 2 d m)
    (h : symplecticPairing u w = 0) :
    weylCocycle u w = 1 ∨ weylCocycle u w = -1 := by
  have hcomm : weylCocycle u w = weylCocycle w u := weylCocycle2_comm_of_pairing_zero u w h
  have hsq : weylCocycle u w ^ 2 = 1 := by
    rw [sq]; nth_rw 2 [hcomm]; exact weylCocycle2_mul_reverse u w
  exact sq_eq_one_iff.mp hsq

lemma antipode1_add (x y : Laurent1) : antipode1 (x + y) = antipode1 x + antipode1 y := by
  unfold antipode1
  exact congrArg AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain_add)

lemma antipode1_mul_left (c x : Laurent1) : antipode1 (c * x) = antipode1 c * antipode1 x := by
  ext n
  have := map_mul (AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mk' (fun k : ℤ => -k) (fun _ _ => by omega))) c x
  exact congrArg (fun q : Laurent1 => q.coeff n) this

lemma kiLambda_add_left (u₁ u₂ w : Fin 2 → Laurent1) :
    kiLambda (u₁ + u₂) w = kiLambda u₁ w + kiLambda u₂ w := by
  unfold kiLambda
  simp only [Pi.add_apply, antipode1_add]
  ring

lemma kiLambda_smul_left (c : Laurent1) (u w : Fin 2 → Laurent1) :
    kiLambda (c • u) w = antipode1 c * kiLambda u w := by
  unfold kiLambda
  simp only [Pi.smul_apply, smul_eq_mul, antipode1_mul_left]
  ring

lemma kiLambda_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 2 → Laurent1) (w : Fin 2 → Laurent1) :
    kiLambda (∑ i ∈ s, f i) w = ∑ i ∈ s, kiLambda (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kiLambda, antipode1]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, kiLambda_add_left, ih]

lemma kiLambda_sum_right {ι : Type*} (s : Finset ι) (u : Fin 2 → Laurent1) (f : ι → Fin 2 → Laurent1) :
    kiLambda u (∑ i ∈ s, f i) = ∑ i ∈ s, kiLambda u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kiLambda]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, kiLambda_add_right, ih]

/-- Pullback of a `WeylState 2 1 1` under `α^r ∘ T^s`. -/
noncomputable def ki_pullbackState (α : CliffordCircuit 2 1 1) (r s : ℕ) (ω : WeylState 2 1 1) :
    WeylState 2 1 1 where
  val u := kiPhasePow α (Int.ofNat r) u *
    ω.val (shiftVec (fun _ => (s : ℤ)) ((symplecticPow α.M (r : ℤ)).mulVec u))
  val_zero := by
    have h0 : ∀ n : ℕ, kiPhasePowNat α n 0 = 1 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [kiPhasePowNat, α.phase_zero, ih]
    have hs0 : shiftVec (fun _ => (s : ℤ)) (0 : PauliVec 2 1 1) = 0 := by
      funext i; simp [shiftVec]
    change kiPhasePowNat α r 0 * ω.val (shiftVec (fun _ => (s : ℤ)) ((symplecticPow α.M (r : ℤ)).mulVec 0)) = 1
    rw [Matrix.mulVec_zero, hs0, h0, ω.val_zero, mul_one]
  pos S c := by
    let f : PauliVec 2 1 1 → PauliVec 2 1 1 := fun u =>
      shiftVec (fun _ => (s : ℤ)) ((symplecticPow α.M (r : ℤ)).mulVec u)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have h1 : (symplecticPow α.M (r : ℤ)).mulVec x = (symplecticPow α.M (r : ℤ)).mulVec y := by
        have := congr_arg (shiftVec (fun _ => -(s : ℤ))) hxy
        dsimp only [f] at this
        have hcancel : ∀ z : PauliVec 2 1 1,
            shiftVec (fun _ => -(s : ℤ)) (shiftVec (fun _ => (s : ℤ)) z) = z := by
          intro z
          rw [shiftVec_add, show (fun _ : Fin 1 => -(s : ℤ)) + (fun _ => (s : ℤ)) = 0 by funext _; simp]
          funext i; simp [shiftVec]
        rw [hcancel, hcancel] at this; exact this
      have := congr_arg (symplecticPow α.M (-(r : ℤ))).mulVec h1
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          ← symplecticPow_add α.symplectic (-(r : ℤ)) (r : ℤ),
          neg_add_cancel, symplecticPow_zero, Matrix.one_mulVec, Matrix.one_mulVec] at this
      exact this
    let d : PauliVec 2 1 1 → ℂ := fun w =>
      ∑ u ∈ S.filter (fun u => f u = w), c u * kiPhasePow α (Int.ofNat r) u
    have hpos := ω.pos (S.image f) (fun w =>
      if h : ∃ u ∈ S, f u = w then c h.choose * kiPhasePow α (Int.ofNat r) h.choose else 0)
    have hterm : ∀ u w : PauliVec 2 1 1,
        starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
          (kiPhasePow α (Int.ofNat r) (w - u) * ω.val (f (w - u))) =
        starRingEnd ℂ (c u * kiPhasePow α (Int.ofNat r) u) *
          (c w * kiPhasePow α (Int.ofNat r) w) *
          weylCocycle (-f u) (f w) * ω.val (f w - f u) := by
      intro u w
      have hhom := kiPhasePow_nat_hom α r (-u) w
      have hneg_ph : kiPhasePow α (Int.ofNat r) (-u) = kiPhasePow α (Int.ofNat r) u := by
        rw [weylCocycle2_neg_eq]
      have hshift_coc : weylCocycle (f (-u)) (f w) =
          weylCocycle ((symplecticPow α.M (r : ℤ)).mulVec (-u)) ((symplecticPow α.M (r : ℤ)).mulVec w) :=
        weylCocycle2_shift _ _ _
      have hf_neg : f (-u) = -f u := by
        dsimp only [f]; rw [weylCocycle2_neg_eq, weylCocycle2_neg_eq]
      have hf_sub : f (w - u) = f w - f u := by
        dsimp only [f]; rw [weylCocycle2_sub_eq_add, weylCocycle2_sub_eq_add, Matrix.mulVec_add]
        funext i; simp [shiftVec, mul_add]
      rw [hf_sub, ← hf_neg]
      rw [show w - u = (-u) + w by abel]
      have hstar_ph : starRingEnd ℂ (kiPhasePow α (Int.ofNat r) u) = kiPhasePow α (Int.ofNat r) u := by
        rcases kiPhasePow_pm_one α (Int.ofNat r) u with h | h <;> rw [h] <;> simp
      rw [map_mul, hstar_ph, ← hneg_ph]
      have hcoc_eq : weylCocycle (-u) w * kiPhasePow α (Int.ofNat r) (-u + w) =
          kiPhasePow α (Int.ofNat r) (-u) * kiPhasePow α (Int.ofNat r) w *
            weylCocycle (f (-u)) (f w) := by
        rw [hshift_coc]; exact hhom.symm
      rw [show f w - f u = f w + -f u by abel, ← hf_neg]
      calc starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
            (kiPhasePow α (Int.ofNat r) (-u + w) * ω.val (f w + f (-u)))
          = starRingEnd ℂ (c u) * c w *
              (weylCocycle (-u) w * kiPhasePow α (Int.ofNat r) (-u + w)) * ω.val (f w + f (-u)) := by ring
        _ = starRingEnd ℂ (c u) * kiPhasePow α (Int.ofNat r) (-u) *
              (c w * kiPhasePow α (Int.ofNat r) w) *
              weylCocycle (f (-u)) (f w) * ω.val (f w + f (-u)) := by rw [hcoc_eq]; ring
    have hsum_eq :
        ∑ u ∈ S, ∑ w ∈ S,
          starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
            (kiPhasePow α (Int.ofNat r) (w - u) * ω.val (f (w - u))) =
        ∑ u' ∈ S.image f, ∑ w' ∈ S.image f,
          starRingEnd ℂ (if h : ∃ u ∈ S, f u = u' then c h.choose * kiPhasePow α (Int.ofNat r) h.choose else 0) *
          (if h : ∃ w ∈ S, f w = w' then c h.choose * kiPhasePow α (Int.ofNat r) h.choose else 0) *
          weylCocycle (-u') w' * ω.val (w' - u') := by
      rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hu_ex : ∃ x ∈ S, f x = f u := ⟨u, hu, rfl⟩
      have hw_ex : ∃ x ∈ S, f x = f w := ⟨w, hw, rfl⟩
      have hu_ch : hu_ex.choose = u := hf_inj hu_ex.choose_spec.2
      have hw_ch : hw_ex.choose = w := hf_inj hw_ex.choose_spec.2
      simp only [hu_ex, hw_ex, ↓reduceDIte, hu_ch, hw_ch]
      exact hterm u w
    rw [hsum_eq]
    exact hpos

/-- Convex combination (uniform average) of `N ≥ 1` `WeylState 2 1 1`s. -/
noncomputable def avgWeylStates {N : ℕ} (hN : 1 ≤ N) (ωs : Fin N → WeylState 2 1 1) :
    WeylState 2 1 1 where
  val u := ((N : ℂ)⁻¹) * ∑ i : Fin N, (ωs i).val u
  val_zero := by
    have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp [Finset.sum_const, (fun i => (ωs i).val_zero), hNz]
  pos S c := by
    have hrew :
        (∑ u ∈ S, ∑ w ∈ S,
          starRingEnd ℂ (c u) * c w * weylCocycle (-u) w *
            ((N : ℂ)⁻¹ * ∑ i : Fin N, (ωs i).val (w - u))) =
        ((N : ℂ)⁻¹) * ∑ i : Fin N,
          ∑ u ∈ S, ∑ w ∈ S,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (ωs i).val (w - u) := by
      conv_lhs =>
        arg 2; ext u; arg 2; ext w
        rw [← mul_assoc, Finset.mul_sum]
      calc ∑ u ∈ S, ∑ w ∈ S, ∑ i : Fin N,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (N : ℂ)⁻¹ * (ωs i).val (w - u)
          = ∑ u ∈ S, ∑ i : Fin N, ∑ w ∈ S,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (N : ℂ)⁻¹ * (ωs i).val (w - u) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin N, ∑ u ∈ S, ∑ w ∈ S,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (N : ℂ)⁻¹ * (ωs i).val (w - u) :=
              Finset.sum_comm
        _ = (N : ℂ)⁻¹ * ∑ i : Fin N, ∑ u ∈ S, ∑ w ∈ S,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (ωs i).val (w - u) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => by ring
    rw [hrew]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hre : (((N : ℂ)⁻¹) * ∑ i : Fin N,
          ∑ u ∈ S, ∑ w ∈ S,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (ωs i).val (w - u)).re =
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          (∑ u ∈ S, ∑ w ∈ S,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (ωs i).val (w - u)).re := by
      have : ((N : ℂ)⁻¹) = ((N : ℝ)⁻¹ : ℂ) := by push_cast; rfl
      rw [this, Complex.mul_re]
      simp [Complex.re_sum]
    have him : (((N : ℂ)⁻¹) * ∑ i : Fin N,
          ∑ u ∈ S, ∑ w ∈ S,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (ωs i).val (w - u)).im =
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          (∑ u ∈ S, ∑ w ∈ S,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (ωs i).val (w - u)).im := by
      have : ((N : ℂ)⁻¹) = ((N : ℝ)⁻¹ : ℂ) := by push_cast; rfl
      rw [this, Complex.mul_im]
      simp [Complex.im_sum]
    constructor
    · rw [him]
      have h0 : ∑ i : Fin N,
          (∑ u ∈ S, ∑ w ∈ S,
            starRingEnd ℂ (c u) * c w * weylCocycle (-u) w * (ωs i).val (w - u)).im = 0 :=
        Finset.sum_eq_zero fun i _ => ((ωs i).pos S c).1
      rw [h0, mul_zero]
    · rw [hre]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hNpos))
        (Finset.sum_nonneg fun i _ => ((ωs i).pos S c).2)

noncomputable def ordPhaseList {α : Type*} (f : α → PauliVec 2 1 1) : List α → ℂ
  | [] => 1
  | i :: rest => weylCocycle (f i) (rest.map f).sum * ordPhaseList f rest


end Case1NonThermal
end CliffordETH
