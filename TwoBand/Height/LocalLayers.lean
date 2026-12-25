import OAI.NumberTheory.Beal.Jets.FontaineBase
import OAI.NumberTheory.Beal.Jets.FontaineDual
import OAI.NumberTheory.Beal.Jets.PrismSeparation
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# M4.4 · Local Layers, Pivot Elimination, and Integrated Layer Bounds

Formalizes `spectral-main.tex` §§2.1–2.3 (`eq:E1gain`, `lem:E1pivots`, `eq:E1separate`,
`lem:E1layers`) and the explicit integrated layer formulas (`B₁`, `B₂`, `D(I, w)`, `G(I)`, `G(J)`)
for the A274721 intervals `I = [2/5, 9/5)` and `J = [4/5, 3/2)`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Height

open OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local
open scoped BigOperators Classical Matrix Polynomial

/-! ## Section 1: Integer Frobenius, Valuations, Contact, and Truncation over `Fontaine p` -/

section IntegerFrobenius

variable {p : Nat.Primes} (F : Fontaine p)

/-- Nonnegative iterates of the Frobenius automorphism `F.frob 1`. -/
def frobNat : ℕ → (F.A ≃+* F.A)
  | 0 => RingEquiv.refl F.A
  | n + 1 => (frobNat n).trans (F.frob 1)

/-- Integer-indexed Frobenius automorphism `φ^s : A ≃+* A` for `s : ℤ`. -/
def frobZ : ℤ → (F.A ≃+* F.A)
  | Int.ofNat n => frobNat F n
  | Int.negSucc n => (frobNat F (n + 1)).symm

@[simp] lemma frobNat_zero (x : F.A) : frobNat F 0 x = x := rfl

@[simp] lemma frobNat_succ (n : ℕ) (x : F.A) :
    frobNat F (n + 1) x = F.frob 1 (frobNat F n x) := rfl

lemma frobNat_succ_comm (n : ℕ) (x : F.A) :
    frobNat F (n + 1) x = frobNat F n (F.frob 1 x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [frobNat_succ, ih, ← frobNat_succ]

lemma frobNat_add (m n : ℕ) (x : F.A) :
    frobNat F (m + n) x = frobNat F m (frobNat F n x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, frobNat_succ, ih, ← frobNat_succ]

lemma frobNat_symm_succ (n : ℕ) (x : F.A) :
    (frobNat F (n + 1)).symm x = (F.frob 1).symm ((frobNat F n).symm x) := by
  apply (frobNat F (n + 1)).injective
  rw [RingEquiv.apply_symm_apply, frobNat_succ_comm, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]

@[simp] lemma frobZ_zero (x : F.A) : frobZ F 0 x = x := rfl

@[simp] lemma frobZ_ofNat (n : ℕ) (x : F.A) : frobZ F (n : ℤ) x = frobNat F n x := rfl

@[simp] lemma frobZ_one (x : F.A) : frobZ F 1 x = F.frob 1 x := rfl

lemma frobZ_add_one (s : ℤ) (x : F.A) : frobZ F (s + 1) x = F.frob 1 (frobZ F s x) := by
  cases s with
  | ofNat n =>
    change frobNat F (n + 1) x = F.frob 1 (frobNat F n x)
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change x = F.frob 1 ((frobNat F 1).symm x)
      exact ((F.frob 1).apply_symm_apply x).symm
    | succ n =>
      change (frobNat F (n + 1)).symm x = F.frob 1 ((frobNat F (n + 2)).symm x)
      rw [frobNat_symm_succ (F := F) (n + 1) x, RingEquiv.apply_symm_apply]

lemma frobZ_sub_one (s : ℤ) (x : F.A) : frobZ F (s - 1) x = (F.frob 1).symm (frobZ F s x) := by
  apply (F.frob 1).injective
  rw [RingEquiv.apply_symm_apply, ← frobZ_add_one, sub_add_cancel]

lemma frobZ_add (s t : ℤ) (x : F.A) : frobZ F (s + t) x = frobZ F s (frobZ F t x) := by
  induction s using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 + t = (k + t) + 1 by ring, frobZ_add_one, ih, ← frobZ_add_one]
  | pred k ih =>
    rw [show (-k : ℤ) - 1 + t = (-k + t) - 1 by ring, frobZ_sub_one, ih, ← frobZ_sub_one]

lemma frobZ_symm (s : ℤ) (x : F.A) : (frobZ F s).symm x = frobZ F (-s) x := by
  apply (frobZ F s).injective
  rw [RingEquiv.apply_symm_apply, ← frobZ_add, add_neg_cancel, frobZ_zero]

lemma frobZ_neg_apply (s : ℤ) (x : F.A) : frobZ F (-s) (frobZ F s x) = x := by
  rw [← frobZ_add, neg_add_cancel, frobZ_zero]

lemma frobZ_apply_neg (s : ℤ) (x : F.A) : frobZ F s (frobZ F (-s) x) = x := by
  rw [← frobZ_add, add_neg_cancel, frobZ_zero]

lemma frobZ_mem (s : ℤ) {x : F.A} (hx : x ∈ F.T) : frobZ F s x ∈ F.T := by
  induction s using Int.induction_on with
  | zero => simpa using hx
  | succ k ih =>
    rw [frobZ_add_one, F.frob_teich 1 ih, pow_one]
    exact F.T.pow_mem ih p.val
  | pred k ih =>
    rw [frobZ_sub_one]
    exact F.frob_mem 1 ih

lemma frobZ_add_nat_T (s : ℤ) (n : ℕ) {x : F.A} (hx : x ∈ F.T) :
    frobZ F (s + n) x = (frobZ F s x) ^ (p.val ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, frobZ_add_one,
      F.frob_teich 1 (frobZ_mem F (s + n) hx), pow_one, ih, ← pow_mul, ← pow_succ]

lemma frobZ_sub_nat_T (s : ℤ) (n : ℕ) {x : F.A} (hx : x ∈ F.T) :
    (frobZ F (s - n) x) ^ (p.val ^ n) = frobZ F s x := by
  have h := frobZ_add_nat_T F (s - n) n hx
  rw [sub_add_cancel] at h
  exact h.symm

/-- Evaluation `θ_s = θ ∘ φ^s : A →+* ℂ_[p]` for any `s : ℤ`. -/
def θZ (s : ℤ) : F.A →+* ℂ_[p] :=
  F.θ.comp (frobZ F s).toRingHom

/-- Generator `ξ_s = φ^{-s}(ξ) ∈ A` of `ker θ_s` for any `s : ℤ`. -/
def ξZ (s : ℤ) : F.A :=
  frobZ F (-s) F.param

/-- Shifted Teichmüller bracket `brZ s x = φ^{-s}(⟨x⟩)` for any `s : ℤ`. -/
def brZ (s : ℤ) (x : ℂ_[p]) : F.A :=
  frobZ F (-s) (F.bracket x)

@[simp] lemma θZ_zero : θZ F 0 = F.θ := by
  ext x; rfl

@[simp] lemma ξZ_zero : ξZ F 0 = F.param := rfl

@[simp] lemma brZ_zero (x : ℂ_[p]) : brZ F 0 x = F.bracket x := rfl

lemma θZ_apply (s : ℤ) (x : F.A) : θZ F s x = F.θ (frobZ F s x) := rfl

lemma θZ_frobZ (s t : ℤ) (x : F.A) : θZ F s (frobZ F t x) = θZ F (s + t) x := by
  rw [θZ_apply, θZ_apply, frobZ_add]

lemma norm_θZ_le (s : ℤ) (x : F.A) : ‖θZ F s x‖ ≤ 1 :=
  F.norm_le _

lemma unit_of_norm_θZ_eq_one {s : ℤ} {x : F.A} (h : ‖θZ F s x‖ = 1) : IsUnit x := by
  have hu : IsUnit (frobZ F s x) := F.unit h
  simpa only [frobZ_neg_apply] using hu.map (frobZ F (-s))

@[simp] lemma frobZ_ξZ (s : ℤ) : frobZ F s (ξZ F s) = F.param :=
  frobZ_apply_neg F s F.param

@[simp] lemma θZ_ξZ_self (s : ℤ) : θZ F s (ξZ F s) = 0 := by
  rw [θZ_apply, frobZ_ξZ, F.θ_param]

lemma ξZ_eq_sub (s : ℤ) : ξZ F s = (p.val : F.A) - brZ F s (p.val : ℂ_[p]) := by
  rw [ξZ, Fontaine.param, map_sub, map_natCast, brZ]

lemma θZ_eq_zero_iff (s : ℤ) (x : F.A) : θZ F s x = 0 ↔ ξZ F s ∣ x := by
  constructor
  · intro hx
    have h : F.param ∣ frobZ F s x := F.ker _ hx
    have h' := map_dvd (frobZ F (-s)) h
    rwa [frobZ_neg_apply] at h'
  · rintro ⟨y, rfl⟩
    rw [map_mul, θZ_ξZ_self, zero_mul]

lemma brZ_mem (s : ℤ) (x : ℂ_[p]) : brZ F s x ∈ F.T :=
  frobZ_mem F (-s) (F.bracket_mem x)

lemma θZ_brZ (s : ℤ) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) : θZ F s (brZ F s x) = x := by
  rw [θZ_apply, brZ, frobZ_apply_neg, F.bracket_spec hx]

lemma θZ_add_nat_T (s : ℤ) (n : ℕ) {x : F.A} (hx : x ∈ F.T) :
    θZ F (s + n) x = (θZ F s x) ^ (p.val ^ n) := by
  rw [θZ_apply, frobZ_add_nat_T F s n hx, map_pow, θZ_apply]

lemma θZ_sub_nat_T (s : ℤ) (n : ℕ) {x : F.A} (hx : x ∈ F.T) :
    (θZ F (s - n) x) ^ (p.val ^ n) = θZ F s x := by
  rw [θZ_apply, ← map_pow, frobZ_sub_nat_T F s n hx, θZ_apply]

lemma norm_θZ_T (s : ℤ) {x : F.A} (hx : x ∈ F.T) :
    ‖θZ F s x‖ = ‖F.θ x‖ ^ ((p.val : ℝ) ^ s) := by
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  cases s with
  | ofNat n =>
    change ‖θZ F (n : ℤ) x‖ = ‖F.θ x‖ ^ ((p.val : ℝ) ^ (n : ℤ))
    have h := θZ_add_nat_T F 0 n hx
    rw [zero_add, θZ_zero] at h
    rw [h, norm_pow, zpow_natCast, ← Nat.cast_pow, Real.rpow_natCast]
  | negSucc n =>
    change ‖θZ F (-(n + 1 : ℕ) : ℤ) x‖ = ‖F.θ x‖ ^ ((p.val : ℝ) ^ (-(n + 1 : ℕ) : ℤ))
    have h := θZ_sub_nat_T F 0 (n + 1) hx
    rw [zero_sub, θZ_zero] at h
    have hpow : ‖θZ F (-(n + 1 : ℕ) : ℤ) x‖ ^ ((p.val : ℝ) ^ (n + 1)) = ‖F.θ x‖ := by
      have h1 : ‖θZ F (-(n + 1 : ℕ) : ℤ) x‖ ^ (p.val ^ (n + 1)) = ‖F.θ x‖ := by
        rw [← norm_pow]; exact congrArg norm h
      rw [← Real.rpow_natCast, Nat.cast_pow] at h1
      exact h1
    have hpos : (0 : ℝ) < (p.val : ℝ) ^ (n + 1) := pow_pos hp_pos _
    rw [zpow_neg, zpow_natCast]
    have h1 : (‖θZ F (-(n + 1 : ℕ) : ℤ) x‖ ^ ((p.val : ℝ) ^ (n + 1))) ^
        (((p.val : ℝ) ^ (n + 1))⁻¹) =
        ‖F.θ x‖ ^ (((p.val : ℝ) ^ (n + 1))⁻¹) := congrArg (· ^ ((p.val : ℝ) ^ (n + 1))⁻¹) hpow
    rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpos.ne', Real.rpow_one] at h1
    exact h1

lemma θZ_T_ne_zero (s : ℤ) {x : F.A} (hx : x ∈ F.T) (hne : x ≠ 0) : θZ F s x ≠ 0 := by
  intro h
  have hθ : F.θ x = 0 := by
    have hn := norm_θZ_T F s hx
    rw [h, norm_zero] at hn
    have hpos : (0 : ℝ) < (p.val : ℝ) ^ s := by
      have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
      exact zpow_pos hp s
    have h0 := (Real.rpow_eq_zero (norm_nonneg _) hpos.ne').mp hn.symm
    exact norm_eq_zero.mp h0
  exact hne (F.T_zero_of hx hθ)

/-! ### Valuations `νR`, `ν`, `wVal` and Contact `κ_{st}` -/

/-- Real-valued valuation `νR(x) = -log ‖x‖` on `ℂ_[p]` (normalized by `νR(p) = log p`). -/
def νR {p : Nat.Primes} (x : ℂ_[p]) : ℝ := -Real.log ‖x‖

/-- Extended valuation `ν : ℂ_[p] → WithTop ℝ` with `ν(0) = ⊤`. -/
def ν {p : Nat.Primes} (x : ℂ_[p]) : WithTop ℝ :=
  if x = 0 then ⊤ else ↑(νR x)

/-- Slot-weighted valuation `p^{-s} ν(x)` in `WithTop ℝ`. -/
def wVal (p : Nat.Primes) (s : ℤ) (x : ℂ_[p]) : WithTop ℝ :=
  if x = 0 then ⊤ else ↑((p.val : ℝ) ^ (-s) * νR x)

/-- Real contact `κ_{st} = p^{-max(s, t)} log p` between distinct slots `s ≠ t`. -/
def contactR (p : Nat.Primes) (s t : ℤ) : ℝ :=
  (p.val : ℝ) ^ (-max s t) * Real.log p.val

/-- Extended contact `κ_{st}` in `WithTop ℝ`, with `κ_{ss} = ⊤`. -/
def contact (p : Nat.Primes) (s t : ℤ) : WithTop ℝ :=
  if s = t then ⊤ else ↑(contactR p s t)

lemma νR_one : νR (1 : ℂ_[p]) = 0 := by simp [νR]

lemma νR_neg (x : ℂ_[p]) : νR (-x) = νR x := by simp [νR]

lemma νR_p : νR (p.val : ℂ_[p]) = Real.log p.val := by
  rw [νR, norm_p, Real.log_inv, neg_neg]

lemma νR_mul {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    νR (x * y) = νR x + νR y := by
  rw [νR, νR, νR, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  ring

lemma νR_div {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    νR (x / y) = νR x - νR y := by
  rw [νR, νR, νR, norm_div, Real.log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  ring

lemma νR_inv {x : ℂ_[p]} : νR x⁻¹ = -νR x := by
  rw [νR, νR, norm_inv, Real.log_inv, neg_neg]

lemma νR_pow {x : ℂ_[p]} (n : ℕ) : νR (x ^ n) = (n : ℝ) * νR x := by
  rw [νR, νR, norm_pow, Real.log_pow]
  ring

lemma νR_nonneg_of_norm_le_one {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) : 0 ≤ νR x := by
  rw [νR, neg_nonneg]
  exact Real.log_nonpos (norm_nonneg _) hx

lemma νR_eq_zero_of_norm_eq_one {x : ℂ_[p]} (hx : ‖x‖ = 1) : νR x = 0 := by
  simp [νR, hx]

lemma νR_le_iff_norm_le {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    νR x ≤ νR y ↔ ‖y‖ ≤ ‖x‖ := by
  rw [νR, νR, neg_le_neg_iff, Real.log_le_log_iff (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)]

lemma νR_lt_iff_norm_lt {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    νR x < νR y ↔ ‖y‖ < ‖x‖ := by
  rw [νR, νR, neg_lt_neg_iff, Real.log_lt_log_iff (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)]

lemma νR_θZ_T (s : ℤ) {x : F.A} (hx : x ∈ F.T) (hne : x ≠ 0) :
    νR (θZ F s x) = (p.val : ℝ) ^ s * νR (F.θ x) := by
  rw [νR, νR, norm_θZ_T F s hx, Real.log_rpow (norm_pos_iff.mpr (mt (F.T_zero_of hx) hne))]
  ring

@[simp] lemma ν_zero : ν (0 : ℂ_[p]) = ⊤ := ite_eq_left rfl

@[simp] lemma ν_one : ν (1 : ℂ_[p]) = 0 := by
  simp [ν, νR]

lemma ν_of_ne_zero {x : ℂ_[p]} (hx : x ≠ 0) : ν x = ↑(νR x) := ite_eq_right hx

lemma ν_le_iff_norm_le (x y : ℂ_[p]) : ν x ≤ ν y ↔ ‖y‖ ≤ ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy; simp
    · simp [ν_of_ne_zero hy, hy]
  · by_cases hy : y = 0
    · subst hy; simp [ν_of_ne_zero hx]
    · rw [ν_of_ne_zero hx, ν_of_ne_zero hy, WithTop.coe_le_coe, νR_le_iff_norm_le hx hy]

lemma ν_mul (x y : ℂ_[p]) : ν (x * y) = ν x + ν y := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp
    · rw [ν_of_ne_zero (mul_ne_zero hx hy), ν_of_ne_zero hx, ν_of_ne_zero hy,
        ← WithTop.coe_add, νR_mul hx hy]

lemma ν_add_ge_min (x y : ℂ_[p]) : min (ν x) (ν y) ≤ ν (x + y) := by
  have h := IsUltrametricDist.norm_add_le_max x y
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · rw [max_eq_right hxy] at h
    exact (min_le_right _ _).trans ((ν_le_iff_norm_le y (x + y)).mpr h)
  · rw [max_eq_left hyx] at h
    exact (min_le_left _ _).trans ((ν_le_iff_norm_le x (x + y)).mpr h)

lemma wVal_zero (p : Nat.Primes) (s : ℤ) : wVal p s (0 : ℂ_[p]) = ⊤ := ite_eq_left rfl

lemma wVal_of_ne_zero (p : Nat.Primes) (s : ℤ) {x : ℂ_[p]} (hx : x ≠ 0) :
    wVal p s x = ↑((p.val : ℝ) ^ (-s) * νR x) := ite_eq_right hx

lemma wVal_neg (p : Nat.Primes) (s : ℤ) (x : ℂ_[p]) : wVal p s (-x) = wVal p s x := by
  by_cases hx : x = 0
  · subst hx; simp [wVal]
  · rw [wVal_of_ne_zero p s (neg_ne_zero.mpr hx), wVal_of_ne_zero p s hx, νR_neg]

lemma wVal_mul (p : Nat.Primes) (s : ℤ) (x y : ℂ_[p]) :
    wVal p s (x * y) = wVal p s x + wVal p s y := by
  by_cases hx : x = 0
  · subst hx; simp [wVal]
  · by_cases hy : y = 0
    · subst hy; simp [wVal]
    · rw [wVal_of_ne_zero p s (mul_ne_zero hx hy), wVal_of_ne_zero p s hx,
        wVal_of_ne_zero p s hy, ← WithTop.coe_add, νR_mul hx hy, mul_add]

lemma wVal_le_iff_norm_le (p : Nat.Primes) (s : ℤ) (x y : ℂ_[p]) :
    wVal p s x ≤ wVal p s y ↔ ‖y‖ ≤ ‖x‖ := by
  have hpos : (0 : ℝ) < (p.val : ℝ) ^ (-s) := by
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
    exact zpow_pos hp (-s)
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy; simp [wVal]
    · rw [wVal_zero, wVal_of_ne_zero p s hy, top_le_iff]
      exact ⟨fun h => (WithTop.coe_ne_top h).elim, fun h => (hy (norm_le_zero_iff.mp (by simpa using h))).elim⟩
  · by_cases hy : y = 0
    · subst hy; simp [wVal_zero]
    · rw [wVal_of_ne_zero p s hx, wVal_of_ne_zero p s hy, WithTop.coe_le_coe,
        mul_le_mul_iff_right₀ hpos, νR_le_iff_norm_le hx hy]

lemma contact_symm (p : Nat.Primes) (s t : ℤ) : contact p s t = contact p t s := by
  unfold contact contactR
  by_cases h : s = t
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), max_comm]

lemma contactR_symm (p : Nat.Primes) (s t : ℤ) : contactR p s t = contactR p t s := by
  unfold contactR; rw [max_comm]

lemma contactR_pos (p : Nat.Primes) (s t : ℤ) : 0 < contactR p s t := by
  unfold contactR
  have hp1 : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  exact mul_pos (zpow_pos (zero_lt_one.trans hp1) _) (Real.log_pos hp1)

/-- Exact contact valuation `wVal p s (θ_s(ξ_t)) = κ_{st}` (`eq:E1contact`). -/
lemma norm_θZ_ξZ {s t : ℤ} (h : s ≠ t) :
    ‖θZ F s (ξZ F t)‖ = ‖(p.val : ℂ_[p])‖ ^ ((p.val : ℝ) ^ (s - max s t)) := by
  have hp1 : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  have hnorm_p_pos : (0 : ℝ) < ‖(p.val : ℂ_[p])‖ := Fontaine.normP_pos p
  have hnorm_p_lt : ‖(p.val : ℂ_[p])‖ < 1 := norm_p_lt_one p.val ℂ_[p]
  rw [ξZ_eq_sub, map_sub, map_natCast]
  have hbr : ‖θZ F s (brZ F t (p.val : ℂ_[p]))‖ =
      ‖(p.val : ℂ_[p])‖ ^ ((p.val : ℝ) ^ (s - t)) := by
    rw [brZ, θZ_frobZ, norm_θZ_T F (s + -t) (F.bracket_mem _),
      F.bracket_spec hnorm_p_lt.le, sub_eq_add_neg]
  rcases h.lt_or_gt with hlt | hgt
  · have hst : s - t < 0 := sub_neg.mpr hlt
    have hexp : (p.val : ℝ) ^ (s - t) < 1 := by
      have : (p.val : ℝ) ^ (s - t) < (p.val : ℝ) ^ (0 : ℤ) :=
        (zpow_lt_zpow_iff_right₀ hp1).mpr hst
      simpa using this
    have hlt_norm : ‖(p.val : ℂ_[p])‖ < ‖θZ F s (brZ F t (p.val : ℂ_[p]))‖ := by
      rw [hbr]
      simpa using Real.rpow_lt_rpow_of_exponent_gt hnorm_p_pos hnorm_p_lt hexp
    rw [norm_sub_rev, Fontaine.norm_sub_of_lt hlt_norm, hbr, max_eq_right hlt.le]
  · have hst : 0 < s - t := sub_pos.mpr hgt
    have hexp : (1 : ℝ) < (p.val : ℝ) ^ (s - t) := by
      have : (p.val : ℝ) ^ (0 : ℤ) < (p.val : ℝ) ^ (s - t) :=
        (zpow_lt_zpow_iff_right₀ hp1).mpr hst
      simpa using this
    have hlt_norm : ‖θZ F s (brZ F t (p.val : ℂ_[p]))‖ < ‖(p.val : ℂ_[p])‖ := by
      rw [hbr]
      simpa using Real.rpow_lt_rpow_of_exponent_gt hnorm_p_pos hnorm_p_lt hexp
    rw [Fontaine.norm_sub_of_lt hlt_norm, max_eq_left hgt.le, sub_self, zpow_zero, Real.rpow_one]

lemma θZ_ξZ_ne_zero {s t : ℤ} (h : s ≠ t) : θZ F s (ξZ F t) ≠ 0 := by
  rw [← norm_pos_iff, norm_θZ_ξZ F h]
  exact Real.rpow_pos_of_pos (Fontaine.normP_pos p) _

lemma ξZ_ne_zero (s : ℤ) : ξZ F s ≠ 0 := by
  intro h
  have := θZ_ξZ_ne_zero F (s := s + 1) (t := s) (by omega)
  rw [h, map_zero] at this
  exact this rfl

lemma νR_θZ_ξZ {s t : ℤ} (h : s ≠ t) :
    νR (θZ F s (ξZ F t)) = (p.val : ℝ) ^ (s - max s t) * Real.log p.val := by
  rw [νR, norm_θZ_ξZ F h, Real.log_rpow (Fontaine.normP_pos p), norm_p, Real.log_inv]
  ring

lemma wVal_θZ_ξZ {s t : ℤ} (h : s ≠ t) :
    wVal p s (θZ F s (ξZ F t)) = contact p s t := by
  have hp_ne : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [wVal_of_ne_zero p s (θZ_ξZ_ne_zero F h), contact, ite_eq_right h, WithTop.coe_eq_coe,
    νR_θZ_ξZ F h, contactR, ← mul_assoc, ← zpow_add₀ hp_ne]
  congr 2
  ring

/-! ### Reduction / truncation identity via `F.hom_ext` (`spectral-main.tex` L901–905) -/

private def frobModP (p : Nat.Primes) {B : Type*} [CommRing B] (hp : (p.val : B) = 0) :
    B →+* B where
  toFun x := x ^ p.val
  map_one' := one_pow _
  map_mul' x y := mul_pow x y p.val
  map_zero' := zero_pow p.prop.ne_zero
  map_add' x y := by
    rw [add_pow]
    have hp_prime : Nat.Prime p.val := p.prop
    have hp_pos : 0 < p.val := hp_prime.pos
    have hmid : ∑ m ∈ Finset.Ioo 0 p.val, x ^ m * y ^ (p.val - m) * (p.val.choose m : B) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      obtain ⟨k, hk⟩ := Nat.Prime.dvd_choose_self hp_prime (Finset.mem_Ioo.mp hm).1.ne'
        (Finset.mem_Ioo.mp hm).2
      rw [hk, Nat.cast_mul, hp, zero_mul, mul_zero]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      mul_one]
    have hsplit : Finset.range p.val = insert 0 (Finset.Ioo 0 p.val) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      omega
    rw [hsplit, Finset.sum_insert (by simp), pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, hmid, add_zero, add_comm]

private def frobModPPow (p : Nat.Primes) {B : Type*} [CommRing B] (hp : (p.val : B) = 0) :
    ℕ → (B →+* B)
  | 0 => RingHom.id B
  | k + 1 => (frobModP p hp).comp (frobModPPow p hp k)

private lemma frobModPPow_apply (p : Nat.Primes) {B : Type*} [CommRing B] (hp : (p.val : B) = 0)
    (k : ℕ) (x : B) : frobModPPow p hp k x = x ^ (p.val ^ k) := by
  induction k with
  | zero => simp [frobModPPow]
  | succ k ih =>
    change (frobModPPow p hp k x) ^ p.val = _
    rw [ih, ← pow_mul, ← pow_succ]

/-- `θ_{s + k}(Y) ≡ θ_s(Y)^{p^k} (mod p)` for every `Y ∈ A` and `k : ℕ`. -/
lemma norm_θZ_frob_congr (s : ℤ) (k : ℕ) (Y : F.A) :
    ‖θZ F (s + k) Y - (θZ F s Y) ^ (p.val ^ k)‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  let I : Ideal (OC p) := Ideal.span {(p.val : OC p)}
  let B := OC p ⧸ I
  let q : OC p →+* B := Ideal.Quotient.mk I
  have hpB : (p.val : B) = 0 := by
    rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let θOC (r : ℤ) : F.A →+* OC p := (θZ F r).codRestrict (OC p) (norm_θZ_le F r)
  let h₁ : F.A →+* B := q.comp (θOC (s + k))
  let h₂ : F.A →+* B := (frobModPPow p hpB k).comp (q.comp (θOC s))
  have heq : h₁ = h₂ := by
    refine F.hom_ext ⟨1, by simp [hpB]⟩ h₁ h₂ fun x hx => ?_
    change q (θOC (s + k) x) = frobModPPow p hpB k (q (θOC s x))
    rw [frobModPPow_apply, ← map_pow]
    congr 1
    apply Subtype.ext
    exact θZ_add_nat_T F s k hx
  have hY : q (θOC (s + k) Y - (θOC s Y) ^ (p.val ^ k)) = 0 := by
    rw [map_sub, map_pow, ← frobModPPow_apply p hpB k]
    exact sub_eq_zero.mpr (RingHom.congr_fun heq Y)
  rw [Ideal.Quotient.eq_zero_iff_dvd] at hY
  exact dvd_iff_norm_le.mp hY

/-- Truncating `p^{-s} ν(θ_s(Y))` at the contact `κ_{st}` is symmetric in `s` and `t`
(`spectral-main.tex` L903–905). -/
lemma min_wVal_contact_symm {s t : ℤ} (h : s ≠ t) (Y : F.A) :
    min (wVal p s (θZ F s Y)) (contact p s t) =
      min (wVal p t (θZ F t Y)) (contact p s t) := by
  suffices H : ∀ {a b : ℤ}, a < b →
      min (wVal p a (θZ F a Y)) (contact p a b) =
        min (wVal p b (θZ F b Y)) (contact p a b) by
    rcases h.lt_or_gt with hlt | hgt
    · exact H hlt
    · rw [contact_symm]
      exact (H hgt).symm
  intro a b hab
  obtain ⟨k, hk⟩ := Int.exists_add_of_le hab.le
  have hk_eq : b = a + (k : ℤ) := by omega
  have hcongr := norm_θZ_frob_congr F a k Y
  rw [← hk_eq] at hcongr
  have hmax : max ‖θZ F b Y‖ ‖(p.val : ℂ_[p])‖ =
      max (‖θZ F a Y‖ ^ (p.val ^ k)) ‖(p.val : ℂ_[p])‖ := by
    apply le_antisymm
    · refine max_le ?_ (le_max_right _ _)
      have h1 : θZ F b Y = (θZ F b Y - (θZ F a Y) ^ (p.val ^ k)) + (θZ F a Y) ^ (p.val ^ k) := by
        ring
      rw [h1]
      calc ‖(θZ F b Y - (θZ F a Y) ^ (p.val ^ k)) + (θZ F a Y) ^ (p.val ^ k)‖
          ≤ max ‖θZ F b Y - (θZ F a Y) ^ (p.val ^ k)‖ ‖(θZ F a Y) ^ (p.val ^ k)‖ :=
            IsUltrametricDist.norm_add_le_max _ _
        _ ≤ max ‖(p.val : ℂ_[p])‖ (‖θZ F a Y‖ ^ (p.val ^ k)) := by
            rw [norm_pow]; exact max_le_max hcongr le_rfl
        _ = max (‖θZ F a Y‖ ^ (p.val ^ k)) ‖(p.val : ℂ_[p])‖ := max_comm _ _
    · refine max_le ?_ (le_max_right _ _)
      have h1 : (θZ F a Y) ^ (p.val ^ k) = θZ F b Y - (θZ F b Y - (θZ F a Y) ^ (p.val ^ k)) := by
        ring
      rw [← norm_pow, h1, sub_eq_add_neg]
      calc ‖θZ F b Y + -(θZ F b Y - (θZ F a Y) ^ (p.val ^ k))‖
          ≤ max ‖θZ F b Y‖ ‖-(θZ F b Y - (θZ F a Y) ^ (p.val ^ k))‖ :=
            IsUltrametricDist.norm_add_le_max _ _
        _ ≤ max ‖θZ F b Y‖ ‖(p.val : ℂ_[p])‖ := by
            rw [norm_neg]; exact max_le_max le_rfl hcongr
  have hlog : -Real.log (max ‖θZ F b Y‖ ‖(p.val : ℂ_[p])‖) =
      -Real.log (max (‖θZ F a Y‖ ^ (p.val ^ k)) ‖(p.val : ℂ_[p])‖) := by
    rw [hmax]
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp_ne : (p.val : ℝ) ≠ 0 := hp_pos.ne'
  have hnorm_p_pos : 0 < ‖(p.val : ℂ_[p])‖ := Fontaine.normP_pos p
  have hκ : contact p a b = ↑((p.val : ℝ) ^ (-b) * Real.log p.val) := by
    rw [contact, ite_eq_right hab.ne, contactR, max_eq_right hab.le]
  have hL : min (wVal p a (θZ F a Y)) (contact p a b) =
      ↑((p.val : ℝ) ^ (-b) * (-Real.log (max (‖θZ F a Y‖ ^ (p.val ^ k)) ‖(p.val : ℂ_[p])‖))) := by
    rw [hκ]
    by_cases h0 : θZ F a Y = 0
    · rw [h0, wVal_zero, min_top_left, norm_zero, zero_pow (pow_ne_zero _ p.prop.ne_zero),
        max_eq_right hnorm_p_pos.le, norm_p, Real.log_inv, neg_neg]
    · rw [wVal_of_ne_zero p a h0, ← WithTop.coe_min, WithTop.coe_eq_coe]
      rcases le_total (‖θZ F a Y‖ ^ (p.val ^ k)) ‖(p.val : ℂ_[p])‖ with hle | hle
      · rw [max_eq_right hle, norm_p, Real.log_inv, neg_neg, min_eq_right]
        have h1 : Real.log (‖θZ F a Y‖ ^ (p.val ^ k)) ≤ Real.log ‖(p.val : ℂ_[p])‖ :=
          Real.log_le_log (pow_pos (norm_pos_iff.mpr h0) _) hle
        rw [Real.log_pow, norm_p, Real.log_inv] at h1
        have h2 : Real.log p.val ≤ (p.val : ℝ) ^ k * νR (θZ F a Y) := by
          unfold νR; push_cast at h1; linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (zpow_pos hp_pos (-b)).le
        have hmul : (p.val : ℝ) ^ (-b) * ((p.val : ℝ) ^ k * νR (θZ F a Y)) =
            (p.val : ℝ) ^ (-a) * νR (θZ F a Y) := by
          rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp_ne, hk_eq]
          congr 2; ring
        rwa [hmul] at h3
      · rw [max_eq_left hle, Real.log_pow, min_eq_left]
        · have hmul : (p.val : ℝ) ^ (-b) * -((p.val ^ k : ℕ) * Real.log ‖θZ F a Y‖) =
              (p.val : ℝ) ^ (-a) * νR (θZ F a Y) := by
            unfold νR
            rw [Nat.cast_pow, show -((p.val : ℝ) ^ k * Real.log ‖θZ F a Y‖) =
              (p.val : ℝ) ^ k * -Real.log ‖θZ F a Y‖ by ring, ← mul_assoc,
              ← zpow_natCast, ← zpow_add₀ hp_ne, hk_eq]
            congr 2; ring
          exact hmul.symm
        · have h1 : Real.log ‖(p.val : ℂ_[p])‖ ≤ Real.log (‖θZ F a Y‖ ^ (p.val ^ k)) :=
            Real.log_le_log hnorm_p_pos hle
          rw [Real.log_pow, norm_p, Real.log_inv] at h1
          have h2 : (p.val : ℝ) ^ k * νR (θZ F a Y) ≤ Real.log p.val := by
            unfold νR; push_cast at h1; linarith
          have h3 := mul_le_mul_of_nonneg_left h2 (zpow_pos hp_pos (-b)).le
          have hmul : (p.val : ℝ) ^ (-b) * ((p.val : ℝ) ^ k * νR (θZ F a Y)) =
              (p.val : ℝ) ^ (-a) * νR (θZ F a Y) := by
            rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp_ne, hk_eq]
            congr 2; ring
          rwa [hmul] at h3
  have hR : min (wVal p b (θZ F b Y)) (contact p a b) =
      ↑((p.val : ℝ) ^ (-b) * (-Real.log (max ‖θZ F b Y‖ ‖(p.val : ℂ_[p])‖))) := by
    rw [hκ]
    by_cases h0 : θZ F b Y = 0
    · rw [h0, wVal_zero, min_top_left, norm_zero, max_eq_right hnorm_p_pos.le, norm_p,
        Real.log_inv, neg_neg]
    · rw [wVal_of_ne_zero p b h0, ← WithTop.coe_min, WithTop.coe_eq_coe]
      rcases le_total ‖θZ F b Y‖ ‖(p.val : ℂ_[p])‖ with hle | hle
      · rw [max_eq_right hle, norm_p, Real.log_inv, neg_neg, min_eq_right]
        have h1 : Real.log ‖θZ F b Y‖ ≤ Real.log ‖(p.val : ℂ_[p])‖ :=
          Real.log_le_log (norm_pos_iff.mpr h0) hle
        rw [norm_p, Real.log_inv] at h1
        exact mul_le_mul_of_nonneg_left (by unfold νR; linarith) (zpow_pos hp_pos (-b)).le
      · rw [max_eq_left hle, min_eq_left]
        · rfl
        · have h1 : Real.log ‖(p.val : ℂ_[p])‖ ≤ Real.log ‖θZ F b Y‖ :=
            Real.log_le_log hnorm_p_pos hle
          rw [norm_p, Real.log_inv] at h1
          exact mul_le_mul_of_nonneg_left (by unfold νR; linarith) (zpow_pos hp_pos (-b)).le
  rw [hL, hR, hlog]

/-! ### Value group `(log p) · ℚ` and bracket realization -/

/-- The rational value group `(log p) · ℚ ⊆ ℝ`. -/
def ValGroup (p : Nat.Primes) : Set ℝ :=
  {x : ℝ | ∃ q : ℚ, x = (q : ℝ) * Real.log p.val}

lemma valGroup_zero (p : Nat.Primes) : (0 : ℝ) ∈ ValGroup p := ⟨0, by simp⟩

lemma valGroup_add {p : Nat.Primes} {x y : ℝ} (hx : x ∈ ValGroup p) (hy : y ∈ ValGroup p) :
    x + y ∈ ValGroup p := by
  rcases hx with ⟨qx, rfl⟩
  rcases hy with ⟨qy, rfl⟩
  exact ⟨qx + qy, by push_cast; ring⟩

lemma valGroup_neg {p : Nat.Primes} {x : ℝ} (hx : x ∈ ValGroup p) : -x ∈ ValGroup p := by
  rcases hx with ⟨qx, rfl⟩
  exact ⟨-qx, by push_cast; ring⟩

lemma valGroup_sub {p : Nat.Primes} {x y : ℝ} (hx : x ∈ ValGroup p) (hy : y ∈ ValGroup p) :
    x - y ∈ ValGroup p := by
  rw [sub_eq_add_neg]; exact valGroup_add hx (valGroup_neg hy)

lemma valGroup_abs {p : Nat.Primes} {x : ℝ} (hx : x ∈ ValGroup p) : |x| ∈ ValGroup p := by
  rcases le_total 0 x with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact valGroup_neg hx

lemma valGroup_max {p : Nat.Primes} {x y : ℝ} (hx : x ∈ ValGroup p) (hy : y ∈ ValGroup p) :
    max x y ∈ ValGroup p := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

lemma valGroup_dense (p : Nat.Primes) : Dense (ValGroup p) := by
  have hlog : 0 < Real.log (p.val : ℝ) := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show (x - r) / Real.log p.val < (x + r) / Real.log p.val by
      exact div_lt_div_of_pos_right (by linarith) hlog)
  refine ⟨(q : ℝ) * Real.log p.val, ?_, ⟨q, rfl⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have h1 : x - r < (q : ℝ) * Real.log p.val := (div_lt_iff₀ hlog).mp hq1
  have h2 : (q : ℝ) * Real.log p.val < x + r := (lt_div_iff₀ hlog).mp hq2
  constructor <;> linarith

lemma exists_T_of_valGroup_nonneg {d : ℝ} (hd : d ∈ ValGroup p) (h0 : 0 ≤ d) :
    ∃ t : F.A, t ∈ F.T ∧ t ≠ 0 ∧ νR (F.θ t) = d := by
  rcases hd with ⟨q, rfl⟩
  have hlog : 0 < Real.log (p.val : ℝ) := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have hq0 : 0 ≤ (q : ℝ) := nonneg_of_mul_nonneg_left h0 hlog
  have hq0' : 0 ≤ q := by exact_mod_cast hq0
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq0'
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnum
  have hden_pos : 0 < q.den := q.pos
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((p.val : ℂ_[p]) ^ m) hden_pos
  have hnorm : ‖α‖ ^ q.den = ‖(p.val : ℂ_[p])‖ ^ m := by
    rw [← norm_pow, hα, norm_pow]
  have hα_ne : α ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow hden_pos.ne'] at hnorm
    exact (pow_pos (Fontaine.normP_pos p) m).ne' hnorm.symm
  have hα_le : ‖α‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hden_pos.ne' zero_le_one
    rw [one_pow, hnorm]
    exact pow_le_one₀ (norm_nonneg _) (norm_p_lt_one p.val ℂ_[p]).le
  refine ⟨F.bracket α, F.bracket_mem α, ?_, ?_⟩
  · intro h
    apply hα_ne
    rw [← F.bracket_spec hα_le, h, map_zero]
  · rw [F.bracket_spec hα_le]
    have h1 : (q.den : ℝ) * νR α = (m : ℝ) * Real.log p.val := by
      have hl := congrArg Real.log hnorm
      rw [Real.log_pow, Real.log_pow, norm_p, Real.log_inv] at hl
      unfold νR; linarith
    have hq_eq : (q : ℝ) = (m : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def, hm, Int.cast_natCast]
    rw [hq_eq, div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hden_pos.ne' : (q.den : ℝ) ≠ 0),
      mul_comm]
    exact h1

lemma exists_T_ratio_of_valGroup {d : ℝ} (hd : d ∈ ValGroup p) :
    ∃ a b : F.A, a ∈ F.T ∧ b ∈ F.T ∧ a ≠ 0 ∧ b ≠ 0 ∧ νR (F.θ a) - νR (F.θ b) = d := by
  rcases le_total 0 d with h | h
  · obtain ⟨t, ht, hne, hval⟩ := exists_T_of_valGroup_nonneg F hd h
    refine ⟨t, 1, ht, F.T.one_mem, hne, ?_, ?_⟩
    · intro h1; have := congrArg F.θ h1; simp at this
    · rw [map_one, νR_one, sub_zero, hval]
  · obtain ⟨t, ht, hne, hval⟩ :=
      exists_T_of_valGroup_nonneg F (valGroup_neg hd) (neg_nonneg.mpr h)
    refine ⟨1, t, F.T.one_mem, ht, ?_, hne, ?_⟩
    · intro h1; have := congrArg F.θ h1; simp at this
    · rw [map_one, νR_one, zero_sub, hval, neg_neg]

end IntegerFrobenius

/-! ## Section 2: `A[1/p]`, Thickening Rings `H_{s,b}`, Division Uniqueness, and Algebraic Lifts -/

section ThickeningRings

variable {p : Nat.Primes} (F : Fontaine p)

/-- The ring `A[1/p]`. -/
abbrev Ainvp := Localization.Away (p.val : F.A)

/-- Canonical inclusion `A →+* A[1/p]`. -/
abbrev toAinvp : F.A →+* Ainvp F := algebraMap F.A (Ainvp F)

lemma p_ne_zero_A : (p.val : F.A) ≠ 0 := by
  intro h
  have := congrArg F.θ h
  rw [map_natCast, map_zero] at this
  exact (Fontaine.normP_pos p).ne' (by rw [this, norm_zero])

lemma toAinvp_injective : Function.Injective (toAinvp F) :=
  @IsLocalization.injective F.A _ (Submonoid.powers (p.val : F.A)) (Ainvp F) _ _ _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (p_ne_zero_A F)))

instance : IsDomain (Ainvp F) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (Ainvp F)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (p_ne_zero_A F)))

/-- Extension of `θ_s : A →+* ℂ_[p]` to `A[1/p] →+* ℂ_[p]`. -/
def θZInvp (s : ℤ) : Ainvp F →+* ℂ_[p] :=
  IsLocalization.Away.lift (p.val : F.A) (g := θZ F s)
    (isUnit_iff_ne_zero.mpr (by rw [map_natCast]; exact norm_pos_iff.mp (Fontaine.normP_pos p)))

@[simp] lemma θZInvp_toAinvp (s : ℤ) (x : F.A) : θZInvp F s (toAinvp F x) = θZ F s x :=
  IsLocalization.Away.lift_eq (p.val : F.A) _ x

lemma θZInvp_surjective (s : ℤ) : Function.Surjective (θZInvp F s) := by
  intro x
  have hlt : ‖(p.val : ℂ_[p])‖ < 1 := norm_p_lt_one p.val ℂ_[p]
  have htend : Filter.Tendsto (fun n : ℕ => ‖(p.val : ℂ_[p])‖ ^ n * ‖x‖) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).mul_const ‖x‖
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  have hle : ‖(p.val : ℂ_[p]) ^ n * x‖ ≤ 1 := by
    rw [norm_mul, norm_pow]; exact hn.le
  let a : F.A := brZ F s ((p.val : ℂ_[p]) ^ n * x)
  let s_pn : Submonoid.powers (p.val : F.A) := ⟨(p.val : F.A) ^ n, ⟨n, rfl⟩⟩
  let b : Ainvp F := IsLocalization.mk' (Ainvp F) a s_pn
  refine ⟨b, ?_⟩
  have hmul : b * toAinvp F ((p.val : F.A) ^ n) = toAinvp F a :=
    IsLocalization.mk'_spec (Ainvp F) a s_pn
  have hθ := congrArg (θZInvp F s) hmul
  rw [map_mul, θZInvp_toAinvp, θZInvp_toAinvp, map_pow, map_natCast, θZ_brZ F s hle] at hθ
  exact mul_right_cancel₀ (pow_ne_zero n (norm_pos_iff.mp (Fontaine.normP_pos p)))
    (hθ.trans (mul_comm _ _))

lemma θZInvp_eq_zero_iff (s : ℤ) (x : Ainvp F) :
    θZInvp F s x = 0 ↔ toAinvp F (ξZ F s) ∣ x := by
  constructor
  · intro hx
    obtain ⟨⟨a, s_sub⟩, hxa⟩ := IsLocalization.surj (Submonoid.powers (p.val : F.A)) x
    have hθa : θZ F s a = 0 := by
      have h1 := congrArg (θZInvp F s) hxa
      rw [map_mul, hx, zero_mul, θZInvp_toAinvp] at h1
      exact h1.symm
    obtain ⟨c, rfl⟩ := (θZ_eq_zero_iff F s a).mp hθa
    refine ⟨IsLocalization.mk' (Ainvp F) c s_sub, ?_⟩
    have hpn : IsUnit (toAinvp F (s_sub : F.A)) :=
      IsLocalization.map_units (Ainvp F) s_sub
    apply hpn.mul_right_cancel
    calc x * toAinvp F (s_sub : F.A)
        = toAinvp F (ξZ F s * c) := hxa
      _ = toAinvp F (ξZ F s) * toAinvp F c := map_mul _ _ _
      _ = toAinvp F (ξZ F s) *
            (IsLocalization.mk' (Ainvp F) c s_sub * toAinvp F (s_sub : F.A)) := by
            rw [IsLocalization.mk'_spec]
      _ = toAinvp F (ξZ F s) * IsLocalization.mk' (Ainvp F) c s_sub *
            toAinvp F (s_sub : F.A) := by ring
  · rintro ⟨y, rfl⟩
    rw [map_mul, θZInvp_toAinvp, θZ_ξZ_self, zero_mul]

/-- Every positive integer maps to a unit in `A[1/p]`. -/
lemma isUnit_natCast_Ainvp {n : ℕ} (hn : n ≠ 0) : IsUnit (n : Ainvp F) := by
  obtain ⟨k, m, hndvd, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p.val p.prop.ne_one
  rw [hkm, Nat.cast_mul, Nat.cast_pow]
  have hp1 : IsUnit (p.val : Ainvp F) := by
    simpa [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := Ainvp F) (p.val : F.A)
  have hp_unit : IsUnit ((p.val : Ainvp F) ^ k) := hp1.pow k
  have hm_unit : IsUnit (m : Ainvp F) := by
    have hnorm : ‖(m : ℂ_[p])‖ = 1 := by
      have hle : ‖(m : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] m
      have hnotlt : ¬‖(m : ℚ_[p])‖ < 1 := by
        intro hlt
        have hdZ : ((p.val : ℤ) ∣ (m : ℤ)) :=
          (Padic.norm_intCast_lt_one_iff (p := p.val) (k := (m : ℤ))).mp
            (by simpa [Int.cast_natCast] using hlt)
        exact hndvd (Int.ofNat_dvd.mp hdZ)
      have hq : ‖(m : ℚ_[p])‖ = 1 := le_antisymm hle (not_lt.mp hnotlt)
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) m, norm_algebraMap', hq]
    have huA : IsUnit (m : F.A) := F.unit (by simpa [map_natCast] using hnorm)
    simpa [map_natCast] using huA.map (toAinvp F)
  exact hp_unit.mul hm_unit

lemma isUnit_intCast_Ainvp {z : ℤ} (hz : z ≠ 0) : IsUnit (z : Ainvp F) := by
  rcases Int.natAbs_eq z with h | h
  · rw [h, Int.cast_natCast]
    exact isUnit_natCast_Ainvp F (Int.natAbs_ne_zero.mpr hz)
  · rw [h, Int.cast_neg, Int.cast_natCast]
    exact (isUnit_natCast_Ainvp F (Int.natAbs_ne_zero.mpr hz)).neg

/-- Canonical `ℚ →+* A[1/p]` ring homomorphism. -/
def ratToAinvp : ℚ →+* Ainvp F :=
  IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom (Ainvp F)) fun y =>
    isUnit_intCast_Ainvp F (mem_nonZeroDivisors_iff_ne_zero.mp y.property)

lemma ratToAinvp_intCast (z : ℤ) : ratToAinvp F z = (z : Ainvp F) :=
  IsLocalization.lift_eq _ z

lemma θZInvp_ratToAinvp (s : ℤ) (q : ℚ) : θZInvp F s (ratToAinvp F q) = (q : ℂ_[p]) := by
  have h : (θZInvp F s).comp (ratToAinvp F) = Rat.castHom ℂ_[p] := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ)
    ext z
    simp
  exact RingHom.congr_fun h q

/-- The thickening ring `H_{s, b} = A[1/p] / (ξ_s^b)`. -/
abbrev H (s : ℤ) (b : ℕ) :=
  Ainvp F ⧸ Ideal.span {(toAinvp F (ξZ F s)) ^ b}

/-- Quotient map `A[1/p] →+* H_{s, b}`. -/
def mkH (s : ℤ) (b : ℕ) : Ainvp F →+* H F s b :=
  Ideal.Quotient.mk _

/-- Composite map `A →+* H_{s, b}`. -/
def ofAH (s : ℤ) (b : ℕ) : F.A →+* H F s b :=
  (mkH F s b).comp (toAinvp F)

lemma mkH_surjective (s : ℤ) (b : ℕ) : Function.Surjective (mkH F s b) :=
  Ideal.Quotient.mk_surjective

lemma mkH_eq_zero_iff (s : ℤ) (b : ℕ) (x : Ainvp F) :
    mkH F s b x = 0 ↔ (toAinvp F (ξZ F s)) ^ b ∣ x :=
  Ideal.Quotient.eq_zero_iff_dvd _ _

/-- Evaluation `H_{s, b} →+* ℂ_[p]` for `b ≥ 1`. -/
def evH (s : ℤ) {b : ℕ} (hb : 1 ≤ b) : H F s b →+* ℂ_[p] :=
  Ideal.Quotient.lift _ (θZInvp F s) fun x hx => by
    rw [Ideal.mem_span_singleton] at hx
    exact (θZInvp_eq_zero_iff F s x).mpr ((dvd_pow_self _ (by omega)).trans hx)

@[simp] lemma evH_mkH (s : ℤ) {b : ℕ} (hb : 1 ≤ b) (x : Ainvp F) :
    evH F s hb (mkH F s b x) = θZInvp F s x := rfl

@[simp] lemma evH_ofAH (s : ℤ) {b : ℕ} (hb : 1 ≤ b) (x : F.A) :
    evH F s hb (ofAH F s b x) = θZ F s x := by
  simp [ofAH]

lemma evH_surjective (s : ℤ) {b : ℕ} (hb : 1 ≤ b) : Function.Surjective (evH F s hb) :=
  fun y => let ⟨x, hx⟩ := θZInvp_surjective F s y; ⟨mkH F s b x, hx⟩

lemma evH_eq_zero_iff (s : ℤ) {b : ℕ} (hb : 1 ≤ b) (z : H F s b) :
    evH F s hb z = 0 ↔ ofAH F s b (ξZ F s) ∣ z := by
  obtain ⟨x, rfl⟩ := mkH_surjective F s b z
  rw [evH_mkH, θZInvp_eq_zero_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨mkH F s b y, by rw [ofAH, RingHom.comp_apply, map_mul]⟩
  · rintro ⟨w, hw⟩
    obtain ⟨y, rfl⟩ := mkH_surjective F s b w
    rw [ofAH, RingHom.comp_apply, ← map_mul, ← sub_eq_zero, ← map_sub, mkH_eq_zero_iff] at hw
    obtain ⟨u, hu⟩ := hw
    have hd : toAinvp F (ξZ F s) ∣ (toAinvp F (ξZ F s)) ^ b * u :=
      (dvd_pow_self _ (by omega)).trans (dvd_mul_right _ _)
    obtain ⟨v, hv⟩ := hd
    exact ⟨y + v, by linear_combination hu + hv⟩

/-- Reduction map `H_{s, b} →+* H_{s, b'}` for `b' ≤ b`. -/
def redH (s : ℤ) {b b' : ℕ} (h : b' ≤ b) : H F s b →+* H F s b' :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h))

@[simp] lemma redH_mkH (s : ℤ) {b b' : ℕ} (h : b' ≤ b) (x : Ainvp F) :
    redH F s h (mkH F s b x) = mkH F s b' x := rfl

lemma redH_surjective (s : ℤ) {b b' : ℕ} (h : b' ≤ b) :
    Function.Surjective (redH F s h) :=
  fun z => let ⟨x, hx⟩ := mkH_surjective F s b' z; ⟨mkH F s b x, hx⟩

lemma evH_redH (s : ℤ) {b b' : ℕ} (hb' : 1 ≤ b') (h : b' ≤ b) (z : H F s b) :
    evH F s hb' (redH F s h z) = evH F s (hb'.trans h) z := by
  obtain ⟨x, rfl⟩ := mkH_surjective F s b z
  rfl

lemma redH_redH (s : ℤ) {b b' b'' : ℕ} (h1 : b'' ≤ b') (h2 : b' ≤ b) (z : H F s b) :
    redH F s h1 (redH F s h2 z) = redH F s (h1.trans h2) z := by
  obtain ⟨x, rfl⟩ := mkH_surjective F s b z
  rfl

lemma ker_redH_succ_sq_zero (s : ℤ) {i : ℕ} (hi : 1 ≤ i) {x y : H F s (i + 1)}
    (hx : redH F s (Nat.le_succ i) x = 0) (hy : redH F s (Nat.le_succ i) y = 0) :
    x * y = 0 := by
  obtain ⟨a, rfl⟩ := mkH_surjective F s (i + 1) x
  obtain ⟨b, rfl⟩ := mkH_surjective F s (i + 1) y
  rw [redH_mkH, mkH_eq_zero_iff] at hx hy
  rw [← map_mul, mkH_eq_zero_iff]
  have hmul : (toAinvp F (ξZ F s)) ^ i * (toAinvp F (ξZ F s)) ^ i ∣ a * b :=
    mul_dvd_mul hx hy
  rw [← pow_add] at hmul
  exact (pow_dvd_pow _ (by omega : i + 1 ≤ i + i)).trans hmul

lemma ofAH_ξZ_pow_eq_zero (s : ℤ) (b : ℕ) : (ofAH F s b (ξZ F s)) ^ b = 0 := by
  rw [ofAH, RingHom.comp_apply, ← map_pow, mkH_eq_zero_iff]

/-- An element of `H_{s, b}` is a unit iff its evaluation in `ℂ_[p]` is nonzero. -/
lemma isUnit_H_iff (s : ℤ) {b : ℕ} (hb : 1 ≤ b) (z : H F s b) :
    IsUnit z ↔ evH F s hb z ≠ 0 := by
  constructor
  · intro hz
    exact (hz.map (evH F s hb)).ne_zero
  · intro hne
    obtain ⟨w, hw⟩ := evH_surjective F s hb (evH F s hb z)⁻¹
    have h1 : evH F s hb (1 - z * w) = 0 := by
      rw [map_sub, map_one, map_mul, hw, mul_inv_cancel₀ hne, sub_self]
    obtain ⟨c, hc⟩ := (evH_eq_zero_iff F s hb (1 - z * w)).mp h1
    have hnil : (1 - z * w) ^ b = 0 := by
      rw [hc, mul_pow, ofAH_ξZ_pow_eq_zero, zero_mul]
    have hsum : (1 - (1 - z * w)) * (∑ k ∈ Finset.range b, (1 - z * w) ^ k) =
        1 - (1 - z * w) ^ b := by
      simpa [mul_comm] using geom_sum_mul_neg (1 - z * w) b
    rw [sub_sub_cancel, hnil, sub_zero] at hsum
    exact isUnit_iff_exists_inv.mpr ⟨w * ∑ k ∈ Finset.range b, (1 - z * w) ^ k, by
      linear_combination hsum⟩

lemma isUnit_ofAH_T (s : ℤ) {b : ℕ} (hb : 1 ≤ b) {t : F.A} (ht : t ∈ F.T) (hne : t ≠ 0) :
    IsUnit (ofAH F s b t) := by
  rw [isUnit_H_iff F s hb, evH_ofAH]
  exact θZ_T_ne_zero F s ht hne

/-- Uniqueness of division by `ξ_s^j` modulo `ξ_s^b` (`spectral-main.tex` L933–936). -/
lemma div_xi_pow_unique (s : ℤ) {b j : ℕ} (hjb : j < b) {w₁ w₂ : Ainvp F}
    (h : mkH F s b ((toAinvp F (ξZ F s)) ^ j * w₁) =
         mkH F s b ((toAinvp F (ξZ F s)) ^ j * w₂)) :
    mkH F s (b - j) w₁ = mkH F s (b - j) w₂ := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, mkH_eq_zero_iff] at h
  rw [← sub_eq_zero, ← map_sub, mkH_eq_zero_iff]
  obtain ⟨u, hu⟩ := h
  have hpow : (toAinvp F (ξZ F s)) ^ b =
      (toAinvp F (ξZ F s)) ^ j * (toAinvp F (ξZ F s)) ^ (b - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjb.le]
  rw [hpow, mul_assoc] at hu
  have hξ : (toAinvp F (ξZ F s)) ^ j ≠ 0 :=
    pow_ne_zero j (by
      intro h0
      exact ξZ_ne_zero F s (toAinvp_injective F (h0.trans (map_zero _).symm)))
  exact ⟨u, mul_left_cancel₀ hξ hu⟩

lemma θZInvp_eq_of_mkH_xi_pow_eq (s : ℤ) {b j : ℕ} (hjb : j < b) {w₁ w₂ : Ainvp F}
    (h : mkH F s b ((toAinvp F (ξZ F s)) ^ j * w₁) =
         mkH F s b ((toAinvp F (ξZ F s)) ^ j * w₂)) :
    θZInvp F s w₁ = θZInvp F s w₂ := by
  have h1 := congrArg (evH F s (by omega : 1 ≤ b - j)) (div_xi_pow_unique F s hjb h)
  simpa using h1

lemma redH_eq_zero_iff_exists_xi_pow (s : ℤ) {b j : ℕ} (hjb : j ≤ b) (z : H F s b) :
    redH F s hjb z = 0 ↔ ∃ w : Ainvp F, z = mkH F s b ((toAinvp F (ξZ F s)) ^ j * w) := by
  obtain ⟨x, rfl⟩ := mkH_surjective F s b z
  rw [redH_mkH, mkH_eq_zero_iff]
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩
    have hsub : (toAinvp F (ξZ F s)) ^ b ∣ x - (toAinvp F (ξZ F s)) ^ j * w :=
      (mkH_eq_zero_iff F s b _).mp (by rw [map_sub, hw, sub_self])
    obtain ⟨u, hu⟩ := hsub
    have hpow : (toAinvp F (ξZ F s)) ^ j ∣ (toAinvp F (ξZ F s)) ^ b := pow_dvd_pow _ hjb
    obtain ⟨v, hv⟩ := hpow
    exact ⟨w + v * u, by linear_combination hu + hv * u⟩

/-- Layer-`j` evaluation `z ↦ θ_s(z / ξ_s^j)` on elements of `H_{s, b}` divisible by `ξ_s^j`. -/
def layerEval (s : ℤ) {b j : ℕ} (_hjb : j < b) (z : H F s b) : ℂ_[p] :=
  if h : ∃ w : Ainvp F, z = mkH F s b ((toAinvp F (ξZ F s)) ^ j * w) then
    θZInvp F s h.choose
  else 0

lemma layerEval_mk_xi_pow (s : ℤ) {b j : ℕ} (hjb : j < b) (w : Ainvp F) :
    layerEval F s hjb (mkH F s b ((toAinvp F (ξZ F s)) ^ j * w)) = θZInvp F s w := by
  have hex : ∃ w' : Ainvp F,
      mkH F s b ((toAinvp F (ξZ F s)) ^ j * w) = mkH F s b ((toAinvp F (ξZ F s)) ^ j * w') :=
    ⟨w, rfl⟩
  rw [layerEval, dite_eq_left hex]
  exact θZInvp_eq_of_mkH_xi_pow_eq F s hjb hex.choose_spec.symm

lemma layerEval_zero (s : ℤ) {b j : ℕ} (hjb : j < b) :
    layerEval F s hjb 0 = 0 := by
  have h := layerEval_mk_xi_pow F s hjb 0
  simpa using h

lemma layerEval_add (s : ℤ) {b j : ℕ} (hjb : j < b) {z₁ z₂ : H F s b}
    (h₁ : redH F s hjb.le z₁ = 0) (h₂ : redH F s hjb.le z₂ = 0) :
    layerEval F s hjb (z₁ + z₂) = layerEval F s hjb z₁ + layerEval F s hjb z₂ := by
  obtain ⟨w₁, rfl⟩ := (redH_eq_zero_iff_exists_xi_pow F s hjb.le z₁).mp h₁
  obtain ⟨w₂, rfl⟩ := (redH_eq_zero_iff_exists_xi_pow F s hjb.le z₂).mp h₂
  rw [← map_add, ← mul_add, layerEval_mk_xi_pow, layerEval_mk_xi_pow,
    layerEval_mk_xi_pow, map_add]

lemma layerEval_mul_ofA (s : ℤ) {b j : ℕ} (hjb : j < b) (a : F.A) {z : H F s b}
    (hz : redH F s hjb.le z = 0) :
    layerEval F s hjb (ofAH F s b a * z) = θZ F s a * layerEval F s hjb z := by
  obtain ⟨w, rfl⟩ := (redH_eq_zero_iff_exists_xi_pow F s hjb.le z).mp hz
  rw [ofAH, RingHom.comp_apply, ← map_mul, mul_left_comm, layerEval_mk_xi_pow,
    layerEval_mk_xi_pow, map_mul, θZInvp_toAinvp]

lemma layerEval_mul_H (s : ℤ) {b j : ℕ} (hjb : j < b) (u : H F s b) {z : H F s b}
    (hz : redH F s hjb.le z = 0) :
    layerEval F s hjb (u * z) = evH F s (by omega : 1 ≤ b) u * layerEval F s hjb z := by
  obtain ⟨x, rfl⟩ := mkH_surjective F s b u
  obtain ⟨w, rfl⟩ := (redH_eq_zero_iff_exists_xi_pow F s hjb.le z).mp hz
  rw [← map_mul, mul_left_comm, layerEval_mk_xi_pow, layerEval_mk_xi_pow,
    evH_mkH, map_mul]

lemma layerEval_eq_zero_iff (s : ℤ) {b j : ℕ} (hjb : j < b) {z : H F s b}
    (hz : redH F s hjb.le z = 0) :
    layerEval F s hjb z = 0 ↔ redH F s hjb z = 0 := by
  obtain ⟨w, rfl⟩ := (redH_eq_zero_iff_exists_xi_pow F s hjb.le z).mp hz
  rw [layerEval_mk_xi_pow, θZInvp_eq_zero_iff, redH_eq_zero_iff_exists_xi_pow F s hjb]
  constructor
  · rintro ⟨w', rfl⟩
    refine ⟨w', ?_⟩
    rw [pow_succ, mul_assoc]
  · rintro ⟨w', hw'⟩
    have h1 := div_xi_pow_unique F s hjb (w₁ := w) (w₂ := toAinvp F (ξZ F s) * w') (by
      rw [← mul_assoc, ← pow_succ]; exact hw')
    have h2 := congrArg (evH F s (by omega : 1 ≤ b - j)) h1
    simp only [evH_mkH, map_mul, θZInvp_toAinvp, θZ_ξZ_self, zero_mul] at h2
    exact (θZInvp_eq_zero_iff F s w).mp h2

/-- Frobenius equivalence `A[1/p] ≃+* A[1/p]` induced by `φ^k`. -/
def frobAinvp (k : ℤ) : Ainvp F ≃+* Ainvp F :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (p.val : F.A))
    (T := Submonoid.powers (p.val : F.A)) (Ainvp F) (Ainvp F) (frobZ F k)
    (by
      ext x
      simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, by simp⟩
      · rintro ⟨n, rfl⟩; exact ⟨(p.val : F.A) ^ n, ⟨n, rfl⟩, by simp⟩)

lemma frobAinvp_toAinvp (k : ℤ) (x : F.A) :
    frobAinvp F k (toAinvp F x) = toAinvp F (frobZ F k x) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ x

/-- Frobenius equivalence `H_{s, b} ≃+* H_{t, b}` induced by `φ^{s - t}`. -/
def frobH (s t : ℤ) (b : ℕ) : H F s b ≃+* H F t b :=
  Ideal.quotientEquiv _ _ (frobAinvp F (s - t)) (by
    have hξ : frobAinvp F (s - t) (toAinvp F (ξZ F s)) = toAinvp F (ξZ F t) := by
      rw [frobAinvp_toAinvp]
      congr 1
      rw [ξZ, ξZ, ← frobZ_add, show (s - t) + (-s) = -t by omega]
    rw [Ideal.map_span, Set.image_singleton, map_pow]
    simp only [RingEquiv.coe_toRingHom, hξ])

lemma frobH_ofAH (s t : ℤ) (b : ℕ) (x : F.A) :
    frobH F s t b (ofAH F s b x) = ofAH F t b (frobZ F (s - t) x) := by
  change Ideal.Quotient.mk _ (frobAinvp F (s - t) (toAinvp F x)) = _
  rw [frobAinvp_toAinvp]
  rfl

lemma evH_frobH (s t : ℤ) {b : ℕ} (hb : 1 ≤ b) (z : H F s b) :
    evH F t hb (frobH F s t b z) = evH F s hb z := by
  obtain ⟨x, rfl⟩ := mkH_surjective F s b z
  obtain ⟨⟨a, s_sub⟩, hxa⟩ := IsLocalization.surj (Submonoid.powers (p.val : F.A)) x
  obtain ⟨n, hn⟩ := s_sub.2
  change (p.val : F.A) ^ n = (s_sub : F.A) at hn
  have h1 : mkH F s b x * ofAH F s b ((p.val : F.A) ^ n) = ofAH F s b a := by
    rw [ofAH, RingHom.comp_apply, ← map_mul, hn]
    exact congrArg (mkH F s b) hxa
  have h2 := congrArg (evH F t hb ∘ frobH F s t b) h1
  simp only [Function.comp_apply, map_mul, frobH_ofAH, evH_ofAH, map_pow, map_natCast] at h2
  have h3 := congrArg (evH F s hb) h1
  simp only [map_mul, evH_ofAH, map_pow, map_natCast] at h3
  have hθ : θZ F t (frobZ F (s - t) a) = θZ F s a := by
    rw [θZ_frobZ, add_sub_cancel]
  rw [hθ, ← h3] at h2
  exact mul_right_cancel₀ (pow_ne_zero n (norm_pos_iff.mp (Fontaine.normP_pos p))) h2

/-! ### Hensel / Newton Lifting and Unique Algebraic Lifts to `H_{s, b}` -/

/-- Exact first-order Taylor expansion `f(d + δ) = f(d) + f'(d) · δ` whenever `δ² = 0`. -/
lemma eval_add_of_sq_zero {R : Type*} [CommRing R] (f : R[X]) (d δ : R) (hδ : δ ^ 2 = 0) :
    f.eval (d + δ) = f.eval d + f.derivative.eval d * δ := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hp, hq]
    ring
  | monomial n c =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    have hpow : (d + δ) ^ n = d ^ n + (n : R) * d ^ (n - 1) * δ := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        cases k with
        | zero => simp
        | succ m =>
          rw [Nat.succ_sub_one, Nat.add_sub_cancel]
          have : (d ^ (m + 1) + ((m + 1 : ℕ) : R) * d ^ m * δ) * (d + δ) =
              d ^ (m + 2) + ((m + 2 : ℕ) : R) * d ^ (m + 1) * δ +
              ((m + 1 : ℕ) : R) * d ^ m * δ ^ 2 := by
            push_cast; ring
          rw [this, hδ, mul_zero, add_zero]
    rw [hpow]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      ring

/-- One Hensel / Newton lifting step `d ↦ d - f(d)/f'(d)` across any surjective ring hom
with square-zero kernel (`spectral-main.tex` L928–931). -/
lemma hensel_step {R S : Type*} [CommRing R] [CommRing S] (π : R →+* S)
    (hsurj : Function.Surjective π)
    (hsq : ∀ x y : R, π x = 0 → π y = 0 → x * y = 0)
    (f : R[X]) (a₀ : S)
    (hroot : (f.map π).eval a₀ = 0)
    (hderiv : IsUnit ((f.derivative.map π).eval a₀)) :
    ∃! a : R, π a = a₀ ∧ f.eval a = 0 := by
  have liftUnit : ∀ x : R, IsUnit (π x) → IsUnit x := by
    intro x hx
    obtain ⟨u, hu⟩ := hx
    obtain ⟨y, hy⟩ := hsurj (u⁻¹ : Sˣ)
    have h0 : π (1 - x * y) = 0 := by
      rw [map_sub, map_one, map_mul, hy, ← hu, Units.mul_inv, sub_self]
    have hmul : x * (y * (1 + (1 - x * y))) = 1 := by
      have hs : (1 - x * y) * (1 - x * y) = 0 := hsq _ _ h0 h0
      linear_combination -hs
    exact isUnit_iff_exists_inv.mpr ⟨_, hmul⟩
  obtain ⟨d, hd⟩ := hsurj a₀
  have hfd_ker : π (f.eval d) = 0 := by
    rw [← Polynomial.eval_map_apply, hd, hroot]
  have hderiv_d : IsUnit (f.derivative.eval d) := by
    apply liftUnit
    rwa [← Polynomial.eval_map_apply, hd]
  obtain ⟨u, hu⟩ := hderiv_d
  let δ : R := -(f.eval d) * (u⁻¹ : Rˣ)
  have hδ_ker : π δ = 0 := by
    simp [δ, map_mul, map_neg, hfd_ker]
  have hδ_sq : δ ^ 2 = 0 := by rw [sq]; exact hsq δ δ hδ_ker hδ_ker
  have hfe : f.eval (d + δ) = 0 := by
    rw [eval_add_of_sq_zero f d δ hδ_sq, ← hu]
    simp only [δ]
    calc f.eval d + (u : R) * (-(f.eval d) * (u⁻¹ : Rˣ))
        = f.eval d - f.eval d * ((u : R) * (u⁻¹ : Rˣ)) := by ring
      _ = f.eval d - f.eval d * 1 := by rw [Units.mul_inv]
      _ = 0 := by ring
  refine ⟨d + δ, ⟨?_, hfe⟩, ?_⟩
  · rw [map_add, hd, hδ_ker, add_zero]
  · rintro a ⟨ha, hfa⟩
    have hker : π (a - (d + δ)) = 0 := by
      rw [map_sub, ha, map_add, hd, hδ_ker, add_zero, sub_self]
    have hsq' : (a - (d + δ)) ^ 2 = 0 := by rw [sq]; exact hsq _ _ hker hker
    have hev := eval_add_of_sq_zero f (d + δ) (a - (d + δ)) hsq'
    rw [add_sub_cancel, hfa, hfe, zero_add] at hev
    have hu' : IsUnit (f.derivative.eval (d + δ)) := by
      apply liftUnit
      rw [← Polynomial.eval_map_apply, map_add, hd, hδ_ker, add_zero]
      exact hderiv
    have hzero : a - (d + δ) = 0 := hu'.mul_right_eq_zero.mp hev.symm
    exact sub_eq_zero.mp hzero

/-- Iterated Hensel lift of a separable root to `H_{s, b}` for every `b ≥ 1`. -/
lemma hensel_lift_H {k : Type*} [CommRing k] (ι : k →+* Ainvp F) (s : ℤ)
    (f : k[X]) (α : ℂ_[p])
    (hroot : (f.map ((θZInvp F s).comp ι)).eval α = 0)
    (hderiv : (f.derivative.map ((θZInvp F s).comp ι)).eval α ≠ 0) :
    ∀ {b : ℕ} (hb : 1 ≤ b),
      ∃! a : H F s b, evH F s hb a = α ∧ (f.map ((mkH F s b).comp ι)).eval a = 0 := by
  intro b hb
  induction b with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero =>
      have hinj : Function.Injective (evH F s le_rfl) := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨x, rfl⟩ := mkH_surjective F s 1 z
        rw [evH_mkH, θZInvp_eq_zero_iff] at hz
        rw [mkH_eq_zero_iff, pow_one]
        exact hz
      obtain ⟨a, ha⟩ := evH_surjective F s le_rfl α
      refine ⟨a, ⟨ha, ?_⟩, fun y ⟨hy, _⟩ => hinj (hy.trans ha.symm)⟩
      apply hinj
      rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, ha]
      exact hroot
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      obtain ⟨a₀, ⟨ha₀_ev, ha₀_root⟩, ha₀_uniq⟩ := ih hm1
      have hderiv₀ : IsUnit ((f.derivative.map ((mkH F s (m + 1)).comp ι)).eval a₀) := by
        rw [isUnit_H_iff F s hm1, ← Polynomial.eval_map_apply, Polynomial.map_map, ha₀_ev]
        exact hderiv
      have hmap : (f.map ((mkH F s (m + 2)).comp ι)).map (redH F s (Nat.le_succ (m + 1))) =
          f.map ((mkH F s (m + 1)).comp ι) := by
        rw [Polynomial.map_map]; rfl
      have hmap_deriv : ((f.map ((mkH F s (m + 2)).comp ι)).derivative).map
          (redH F s (Nat.le_succ (m + 1))) = f.derivative.map ((mkH F s (m + 1)).comp ι) := by
        rw [Polynomial.derivative_map, Polynomial.map_map]; rfl
      obtain ⟨a, ⟨ha_red, ha_root⟩, ha_uniq⟩ :=
        hensel_step (redH F s (Nat.le_succ (m + 1))) (redH_surjective F s _)
          (fun x y hx hy => ker_redH_succ_sq_zero F s hm1 hx hy)
          (f.map ((mkH F s (m + 2)).comp ι)) a₀
          (by rwa [hmap]) (by rwa [hmap_deriv])
      refine ⟨a, ⟨?_, ha_root⟩, ?_⟩
      · rw [← evH_redH F s hm1 (Nat.le_succ (m + 1)) a, ha_red, ha₀_ev]
      · rintro y ⟨hy_ev, hy_root⟩
        have hy_red : redH F s (Nat.le_succ (m + 1)) y = a₀ := by
          apply ha₀_uniq
          refine ⟨?_, ?_⟩
          · rw [evH_redH F s hm1 (Nat.le_succ (m + 1)) y, hy_ev]
          · rw [← hmap, Polynomial.eval_map_apply, hy_root, map_zero]
        exact ha_uniq y ⟨hy_red, hy_root⟩

/-- Abstract unique algebraic lift along any `k`-algebra map `ev : R →ₐ[k] L`
satisfying unique Hensel lifting of separable roots. -/
private lemma existsUnique_algebraicLift_of_hensel
    {k K R L : Type*} [Field k] [CharZero k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    [CommRing R] [Algebra k R] [Field L] [Algebra k L]
    (ev : R →ₐ[k] L) (σ : K →ₐ[k] L)
    (hHensel : ∀ (P : k[X]) (α : L), Polynomial.aeval α P = 0 →
      Polynomial.aeval α P.derivative ≠ 0 → ∃! a : R, ev a = α ∧ Polynomial.aeval a P = 0) :
    ∃! lift : K →ₐ[k] R, ev.comp lift = σ := by
  have huniq_elem : ∀ x : K, ∃! a : R, ev a = σ x ∧ Polynomial.aeval a (minpoly k x) = 0 := by
    intro x
    have : Algebra.IsSeparable k K := inferInstance
    have hsep : (minpoly k x).Separable := Algebra.IsSeparable.isSeparable k x
    obtain ⟨u, v, huv⟩ := hsep
    have hrootK : Polynomial.aeval x (minpoly k x) = 0 := minpoly.aeval k x
    have hderivK : Polynomial.aeval x (minpoly k x).derivative ≠ 0 := by
      intro h0
      have h1 := congrArg (Polynomial.aeval x) huv
      rw [map_add, map_mul, map_mul, map_one, hrootK, h0, mul_zero, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    have hrootL : Polynomial.aeval (σ x) (minpoly k x) = 0 := by
      rw [Polynomial.aeval_algHom_apply, hrootK, map_zero]
    have hderivL : Polynomial.aeval (σ x) (minpoly k x).derivative ≠ 0 := by
      intro h0
      have h2 : σ (Polynomial.aeval x (minpoly k x).derivative) = 0 := by
        rw [← Polynomial.aeval_algHom_apply]
        exact h0
      exact hderivK (σ.injective (h2.trans (map_zero σ).symm))
    exact hHensel (minpoly k x) (σ x) hrootL hderivL
  let f : K → R := fun x => (huniq_elem x).choose
  have hf_ev : ∀ x : K, ev (f x) = σ x := fun x => (huniq_elem x).choose_spec.1.1
  have hf_root : ∀ x : K, Polynomial.aeval (f x) (minpoly k x) = 0 := fun x =>
    (huniq_elem x).choose_spec.1.2
  have hf_uniq : ∀ x : K, ∀ a : R, ev a = σ x → Polynomial.aeval a (minpoly k x) = 0 → a = f x :=
    fun x a ha1 ha2 => (huniq_elem x).choose_spec.2 a ⟨ha1, ha2⟩
  have hf_base : ∀ c : k, f (algebraMap k K c) = algebraMap k R c := by
    intro c
    symm
    apply hf_uniq
    · rw [AlgHom.commutes, AlgHom.commutes]
    · have h1 : Polynomial.aeval (algebraMap k K c) (minpoly k (algebraMap k K c)) = 0 :=
        minpoly.aeval k _
      have h3 : Polynomial.eval c (minpoly k (algebraMap k K c)) = 0 := by
        apply (algebraMap k K).injective
        rw [map_zero, ← Polynomial.eval_map_apply, ← Polynomial.eval₂_eq_eval_map]
        exact h1
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.eval_map_apply, h3,
        map_zero]
  have hf_pair : ∀ x y : K, f (x + y) = f x + f y ∧ f (x * y) = f x * f y := by
    intro x y
    let M : IntermediateField k K := IntermediateField.adjoin k ({x, y} : Set K)
    have : FiniteDimensional k M :=
      IntermediateField.finiteDimensional_adjoin fun z _ =>
        (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    have : Algebra.IsSeparable k M := inferInstance
    obtain ⟨γ, hγ⟩ := Field.exists_primitive_element k M
    have hmem_range : ∀ z : M, ∃ P : k[X], Polynomial.aeval (γ : K) P = (z : K) := by
      intro z
      have hz1 : z ∈ IntermediateField.adjoin k ({γ} : Set M) := by rw [hγ]; trivial
      have hz2 : z ∈ Algebra.adjoin k ({γ} : Set M) := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (Algebra.IsAlgebraic.isAlgebraic γ)]
        exact hz1
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hz2
      obtain ⟨P, hP⟩ := hz2
      refine ⟨P, ?_⟩
      have hP' : M.val (Polynomial.aeval γ P) = M.val z := congrArg M.val hP
      rw [← Polynomial.aeval_algHom_apply] at hP'
      exact hP'
    have hf_poly : ∀ P : k[X], f (Polynomial.aeval (γ : K) P) = Polynomial.aeval (f (γ : K)) P := by
      intro P
      symm
      apply hf_uniq
      · rw [← Polynomial.aeval_algHom_apply, hf_ev, Polynomial.aeval_algHom_apply]
      · rw [← Polynomial.aeval_comp]
        have hdvd : minpoly k (γ : K) ∣ (minpoly k (Polynomial.aeval (γ : K) P)).comp P := by
          apply minpoly.dvd
          rw [Polynomial.aeval_comp]
          exact minpoly.aeval k _
        obtain ⟨Q, hQ⟩ := hdvd
        rw [hQ, map_mul, hf_root (γ : K), zero_mul]
    have hxM : x ∈ M := IntermediateField.subset_adjoin k _ (Set.mem_insert x {y})
    have hyM : y ∈ M := IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem x rfl)
    obtain ⟨Px, hPx⟩ := hmem_range ⟨x, hxM⟩
    obtain ⟨Py, hPy⟩ := hmem_range ⟨y, hyM⟩
    change Polynomial.aeval (γ : K) Px = x at hPx
    change Polynomial.aeval (γ : K) Py = y at hPy
    refine ⟨?_, ?_⟩
    · rw [← hPx, ← hPy, ← map_add, hf_poly, map_add, hf_poly, hf_poly]
    · rw [← hPx, ← hPy, ← map_mul, hf_poly, map_mul, hf_poly, hf_poly]
  let liftAlg : K →ₐ[k] R :=
    { toFun := f
      map_one' := by simpa using hf_base 1
      map_zero' := by simpa using hf_base 0
      map_add' := fun x y => (hf_pair x y).1
      map_mul' := fun x y => (hf_pair x y).2
      commutes' := hf_base }
  refine ⟨liftAlg, AlgHom.ext hf_ev, ?_⟩
  intro g hg
  ext x
  apply hf_uniq x (g x) (AlgHom.congr_fun hg x)
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

/-- Unique algebraic lift of any algebraic extension `K/k` (with `CharZero k` and compatible
base map `ι : k →+* A[1/p]`) into `H_{s, b}` for every `b ≥ 1` (`spectral-main.tex` L921–932). -/
theorem existsUnique_algebraicLift_H {k K : Type*} [Field k] [CharZero k]
    [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (ι : k →+* Ainvp F) (s : ℤ) {b : ℕ} (hb : 1 ≤ b)
    (σ : K →+* ℂ_[p]) (hσ : ∀ c : k, σ (algebraMap k K c) = θZInvp F s (ι c)) :
    ∃! lift : K →+* H F s b,
      (∀ c : k, lift (algebraMap k K c) = mkH F s b (ι c)) ∧
      (∀ x : K, evH F s hb (lift x) = σ x) := by
  let _ : Algebra k (H F s b) := ((mkH F s b).comp ι).toAlgebra
  let _ : Algebra k ℂ_[p] := ((θZInvp F s).comp ι).toAlgebra
  let σAlg : K →ₐ[k] ℂ_[p] := { σ with commutes' := hσ }
  let evAlg : H F s b →ₐ[k] ℂ_[p] := { evH F s hb with commutes' := fun _ => rfl }
  obtain ⟨liftAlg, hcomp, huniq⟩ := existsUnique_algebraicLift_of_hensel evAlg σAlg fun P α h0 h1 => by
    have h0' : (P.map ((θZInvp F s).comp ι)).eval α = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h0; exact h0
    have h1' : (P.derivative.map ((θZInvp F s).comp ι)).eval α ≠ 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h1; exact h1
    obtain ⟨a, ha, hau⟩ := hensel_lift_H F ι s P α h0' h1' hb
    refine ⟨a, ⟨ha.1, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact ha.2⟩,
      fun y hy => hau y ⟨hy.1, by
        have hy2 := hy.2
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hy2
        exact hy2⟩⟩
  refine ⟨liftAlg.toRingHom, ⟨fun c => liftAlg.commutes c, fun x => AlgHom.congr_fun hcomp x⟩, ?_⟩
  rintro g ⟨hg1, hg2⟩
  let gAlg : K →ₐ[k] H F s b := { g with commutes' := hg1 }
  have hEq : gAlg = liftAlg := huniq gAlg (AlgHom.ext hg2)
  exact congrArg AlgHom.toRingHom hEq

private lemma rat_compat {K : Type*} [Field K] [Algebra ℚ K]
    (s : ℤ) (σ : K →+* ℂ_[p]) (q : ℚ) :
    σ (algebraMap ℚ K q) = θZInvp F s (ratToAinvp F q) := by
  rw [θZInvp_ratToAinvp, eq_ratCast (algebraMap ℚ K), map_ratCast]

/-- Canonical unique algebraic lift `K →+* H_{s, b}` for any algebraic extension `K/ℚ`
(in particular any number field `E`). -/
def algebraicLiftH {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (s : ℤ) {b : ℕ} (hb : 1 ≤ b) (σ : K →+* ℂ_[p]) : K →+* H F s b :=
  (existsUnique_algebraicLift_H F (ratToAinvp F) s hb σ (rat_compat F s σ)).choose

lemma algebraicLiftH_ev {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (s : ℤ) {b : ℕ} (hb : 1 ≤ b) (σ : K →+* ℂ_[p]) (x : K) :
    evH F s hb (algebraicLiftH F s hb σ x) = σ x :=
  (existsUnique_algebraicLift_H F (ratToAinvp F) s hb σ (rat_compat F s σ)).choose_spec.1.2 x

lemma algebraicLiftH_unique {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (s : ℤ) {b : ℕ} (hb : 1 ≤ b) (σ : K →+* ℂ_[p]) (g : K →+* H F s b)
    (hg : ∀ x : K, evH F s hb (g x) = σ x) :
    g = algebraicLiftH F s hb σ := by
  refine (existsUnique_algebraicLift_H F (ratToAinvp F) s hb σ
    (rat_compat F s σ)).choose_spec.2 g ⟨?_, hg⟩
  intro q
  have h1 : (mkH F s b).comp (ratToAinvp F) = g.comp (algebraMap ℚ K) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ)
    ext z
    simp
  exact (RingHom.congr_fun h1 q).symm

lemma algebraicLiftH_redH {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (s : ℤ) {b b' : ℕ} (hb' : 1 ≤ b') (h : b' ≤ b) (σ : K →+* ℂ_[p]) (x : K) :
    redH F s h (algebraicLiftH F s (hb'.trans h) σ x) = algebraicLiftH F s hb' σ x := by
  have heq : (redH F s h).comp (algebraicLiftH F s (hb'.trans h) σ) =
      algebraicLiftH F s hb' σ := by
    apply algebraicLiftH_unique
    intro y
    rw [RingHom.comp_apply, evH_redH F s hb' h, algebraicLiftH_ev]
  exact RingHom.congr_fun heq x

lemma algebraicLiftH_comp {K L : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    [Field L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L]
    (s : ℤ) {b : ℕ} (hb : 1 ≤ b) (ι : K →+* L) (σ : L →+* ℂ_[p]) (x : K) :
    algebraicLiftH F s hb σ (ι x) = algebraicLiftH F s hb (σ.comp ι) x := by
  have heq : (algebraicLiftH F s hb σ).comp ι = algebraicLiftH F s hb (σ.comp ι) := by
    apply algebraicLiftH_unique
    intro y
    rw [RingHom.comp_apply, algebraicLiftH_ev, RingHom.comp_apply]
  exact RingHom.congr_fun heq x

lemma algebraicLiftH_frobH {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (s t : ℤ) {b : ℕ} (hb : 1 ≤ b) (σ : K →+* ℂ_[p]) (x : K) :
    frobH F s t b (algebraicLiftH F s hb σ x) = algebraicLiftH F t hb σ x := by
  have heq : (frobH F s t b).toRingHom.comp (algebraicLiftH F s hb σ) =
      algebraicLiftH F t hb σ := by
    apply algebraicLiftH_unique
    intro y
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      evH_frobH, algebraicLiftH_ev]
  exact RingHom.congr_fun heq x

/-! ### Unramified integral lift (`spectral-main.tex` L1036–1045) -/

/-- At an unramified prime (`‖discr E‖ = 1`), the algebraic lift of any `x ∈ 𝓞 E`
lies in the image of `A →+* H_{s, b}` for every `s : ℤ` and `b ≥ 1`. -/
theorem unramified_algebraicLiftH_mem_ofAH {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (hd : ‖(NumberField.discr E : ℂ_[p])‖ = 1)
    (s : ℤ) {b : ℕ} (hb : 1 ≤ b) (σ : E →+* ℂ_[p]) (x : NumberField.RingOfIntegers E) :
    ∃ a : F.A, ofAH F s b a = algebraicLiftH F s hb σ x := by
  suffices h0 : ∃ a : F.A, ofAH F 0 b a = algebraicLiftH F 0 hb σ x by
    obtain ⟨a, ha⟩ := h0
    refine ⟨frobZ F (-s) a, ?_⟩
    have h1 := congrArg (frobH F 0 s b) ha
    rw [frobH_ofAH, zero_sub, algebraicLiftH_frobH] at h1
    exact h1
  obtain ⟨eta, hxi_eq, hev_eta⟩ := F.factor E 0
  let u : F.R E := ∏ τ ∈ Finset.univ.erase σ, eta τ
  have hxi_split : F.xi E 0 = eta σ * u := by
    rw [hxi_eq]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ σ)).symm
  have heta_ker_all : ∀ (τ : Fontaine.Branch p E) (y : F.R E), F.ev 0 τ y = 0 ↔ eta τ ∣ y := by
    intro τ y
    constructor
    · intro hy
      let uτ : F.R E := ∏ υ ∈ Finset.univ.erase τ, eta υ
      have hsp : F.xi E 0 = eta τ * uτ := by
        rw [hxi_eq]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ τ)).symm
      have hreg := F.xi_regular E 0
      rw [hsp, mul_mem_nonZeroDivisors] at hreg
      have hall : ∀ υ, F.ev 0 υ (y * uτ) = 0 := by
        intro υ
        rw [map_mul, mul_eq_zero]
        by_cases hυτ : υ = τ
        · exact Or.inl (by rwa [hυτ])
        · right
          rw [map_prod]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hυτ, Finset.mem_univ _⟩) (hev_eta υ)
      obtain ⟨z, hz⟩ := F.xi_dvd 0 (y * uτ) hall
      exact ⟨z, (mul_cancel_right_mem_nonZeroDivisors hreg.2).mp
        (by rw [hz, hsp, mul_right_comm])⟩
    · rintro ⟨_, rfl⟩
      rw [map_mul, hev_eta τ, zero_mul]
  have heta_ker := heta_ker_all σ
  have hnorm_u : ‖F.ev 0 σ u‖ = 1 := by
    rw [map_prod, norm_prod]
    refine Finset.prod_eq_one fun τ hτ => ?_
    have hne : σ ≠ τ := (Finset.mem_erase.mp hτ).1.symm
    refine (F.norm_ev_le 0 σ (eta τ)).eq_or_lt.resolve_right fun hlt => ?_
    refine hne (Fontaine.unram_ext hd fun y => ?_)
    have htest : eta τ ∣ F.test 0 τ y := (heta_ker_all τ _).mp (F.ev_test_self 0 τ y)
    rw [← F.ev_test 0 τ σ y]
    exact (F.norm_ev_le_of_dvd 0 σ htest).trans_lt hlt
  have heta_reg : eta σ ∈ nonZeroDivisors (F.R E) := by
    have hreg := F.xi_regular E 0
    rw [hxi_split, mul_mem_nonZeroDivisors] at hreg
    exact hreg.1
  have hlifts : ∀ n : ℕ, ∀ y : NumberField.RingOfIntegers E,
      ∃ a : F.A, eta σ ^ n ∣ F.const E y - F.incl E a := by
    intro n y
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨a, z, hz⟩ := ih
      have hu_pow : ‖F.ev 0 σ (u ^ n)‖ = 1 := by rw [map_pow, norm_pow, hnorm_u, one_pow]
      have hdiv_le : ‖F.ev 0 σ z / F.ev 0 σ (u ^ n)‖ ≤ 1 := by
        rw [norm_div, hu_pow, div_one]
        exact F.norm_ev_le 0 σ z
      let c : F.A := F.br 0 (F.ev 0 σ z / F.ev 0 σ (u ^ n))
      have hev_c : F.ev 0 σ (F.incl E c) = F.ev 0 σ z / F.ev 0 σ (u ^ n) := by
        rw [Fontaine.ev_incl, F.br_spec 0 hdiv_le]
      have hzero : F.ev 0 σ (z - u ^ n * F.incl E c) = 0 := by
        rw [map_sub, map_mul, hev_c,
          mul_div_cancel₀ _ (norm_pos_iff.mp (hu_pow.symm ▸ zero_lt_one)), sub_self]
      obtain ⟨w, hw⟩ := (heta_ker _).mp hzero
      refine ⟨a + F.ξ 0 ^ n * c, w, ?_⟩
      have hxi_pow : F.incl E (F.ξ 0 ^ n) = eta σ ^ n * u ^ n := by
        rw [map_pow, ← Fontaine.xi, hxi_split, mul_pow]
      rw [map_add, map_mul, hxi_pow]
      calc F.const E y - (F.incl E a + eta σ ^ n * u ^ n * F.incl E c)
          = (F.const E y - F.incl E a) - eta σ ^ n * (u ^ n * F.incl E c) := by ring
        _ = eta σ ^ n * z - eta σ ^ n * (u ^ n * F.incl E c) := by rw [hz]
        _ = eta σ ^ n * (z - u ^ n * F.incl E c) := by ring
        _ = eta σ ^ n * (eta σ * w) := by rw [hw]
        _ = eta σ ^ (n + 1) * w := by rw [pow_succ]; ring
  have hcancel_u : ∀ n : ℕ, ∀ r : F.R E, eta σ ^ n ∣ u * r → eta σ ^ n ∣ r := by
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro r hr
      have h1 : eta σ ∣ u * r := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans hr
      have h0 : F.ev 0 σ (u * r) = 0 := (heta_ker _).mpr h1
      rw [map_mul, mul_eq_zero] at h0
      have hr0 : F.ev 0 σ r = 0 :=
        h0.resolve_left (norm_pos_iff.mp (hnorm_u.symm ▸ zero_lt_one))
      obtain ⟨r', rfl⟩ := (heta_ker _).mp hr0
      obtain ⟨w, hw⟩ := hr
      have h2 : u * r' = eta σ ^ n * w := by
        apply (mul_cancel_left_mem_nonZeroDivisors heta_reg).mp
        calc eta σ * (u * r') = u * (eta σ * r') := by ring
          _ = eta σ ^ (n + 1) * w := hw
          _ = eta σ * (eta σ ^ n * w) := by rw [pow_succ']; ring
      obtain ⟨q, hq⟩ := ih r' ⟨w, h2⟩
      exact ⟨q, by rw [hq, pow_succ']; ring⟩
  have huniq_incl : ∀ n : ℕ, ∀ z : F.A, eta σ ^ n ∣ F.incl E z → F.ξ 0 ^ n ∣ z := by
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro z hz
      have h1 : F.ev 0 σ (F.incl E z) = 0 :=
        (heta_ker _).mpr ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans hz)
      rw [Fontaine.ev_incl] at h1
      obtain ⟨z', rfl⟩ := F.dvd_of_atShift h1
      obtain ⟨w, hw⟩ := hz
      have h2 : u * F.incl E z' = eta σ ^ n * w := by
        apply (mul_cancel_left_mem_nonZeroDivisors heta_reg).mp
        calc eta σ * (u * F.incl E z') = F.xi E 0 * F.incl E z' := by rw [hxi_split, mul_assoc]
          _ = F.incl E (F.ξ 0 * z') := by rw [Fontaine.xi, map_mul]
          _ = eta σ ^ (n + 1) * w := hw
          _ = eta σ * (eta σ ^ n * w) := by rw [pow_succ']; ring
      obtain ⟨q, hq⟩ := ih z' (hcancel_u n _ ⟨w, h2⟩)
      exact ⟨q, by rw [hq, pow_succ']; ring⟩
  let liftO_fun : NumberField.RingOfIntegers E → F.A :=
    fun y => F.frob 0 (hlifts b y).choose
  have hof_spec : ∀ y : NumberField.RingOfIntegers E,
      eta σ ^ b ∣ F.const E y - F.incl E ((F.frob 0).symm (liftO_fun y)) := by
    intro y
    simp only [liftO_fun, RingEquiv.symm_apply_apply]
    exact (hlifts b y).choose_spec
  have hof_eq : ∀ y₁ y₂ : NumberField.RingOfIntegers E, ∀ a : F.A,
      eta σ ^ b ∣ F.const E y₁ - F.incl E ((F.frob 0).symm a) →
      y₁ = y₂ → ofAH F 0 b a = ofAH F 0 b (liftO_fun y₂) := by
    intro y₁ y₂ a ha heq
    subst heq
    have hdiff : eta σ ^ b ∣ F.incl E ((F.frob 0).symm a - (F.frob 0).symm (liftO_fun y₁)) := by
      rw [map_sub]
      have := dvd_sub (hof_spec y₁) ha
      simpa only [sub_sub_sub_cancel_left] using this
    have hdvd := huniq_incl b _ hdiff
    have hdvd' : F.param ^ b ∣ a - liftO_fun y₁ := by
      have := map_dvd (F.frob 0) hdvd
      rw [map_pow, F.frob_ξ 0, map_sub, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply] at this
      exact this
    rw [← sub_eq_zero, ← map_sub, ofAH, RingHom.comp_apply, mkH_eq_zero_iff, ξZ_zero, ← map_pow]
    exact map_dvd (toAinvp F) hdvd'
  let gO : NumberField.RingOfIntegers E →+* H F 0 b :=
    { toFun := fun y => ofAH F 0 b (liftO_fun y)
      map_one' := by
        symm
        rw [← map_one (ofAH F 0 b)]
        exact hof_eq 1 1 1 (by simp) rfl
      map_zero' := by
        symm
        rw [← map_zero (ofAH F 0 b)]
        exact hof_eq 0 0 0 (by simp) rfl
      map_add' := fun y₁ y₂ => by
        rw [← map_add]
        symm
        apply hof_eq (y₁ + y₂) (y₁ + y₂) (liftO_fun y₁ + liftO_fun y₂) _ rfl
        rw [map_add, map_add, map_add]
        have := dvd_add (hof_spec y₁) (hof_spec y₂)
        convert this using 1; ring
      map_mul' := fun y₁ y₂ => by
        rw [← map_mul]
        symm
        apply hof_eq (y₁ * y₂) (y₁ * y₂) (liftO_fun y₁ * liftO_fun y₂) _ rfl
        rw [map_mul, map_mul, map_mul]
        have h1 := dvd_mul_of_dvd_right (hof_spec y₁) (F.const E y₂)
        have h2 := dvd_mul_of_dvd_right (hof_spec y₂) (F.incl E ((F.frob 0).symm (liftO_fun y₁)))
        have := dvd_add h1 h2
        convert this using 1; ring }
  have hgO_ev : ∀ y : NumberField.RingOfIntegers E, evH F 0 hb (gO y) = σ y := by
    intro y
    change evH F 0 hb (ofAH F 0 b (liftO_fun y)) = σ y
    rw [evH_ofAH, θZ_zero]
    have h1 : eta σ ∣ F.const E y - F.incl E ((F.frob 0).symm (liftO_fun y)) :=
      (dvd_pow_self _ (by omega : b ≠ 0)).trans (hof_spec y)
    have h0 := (heta_ker _).mpr h1
    rw [map_sub, Fontaine.ev_const, Fontaine.ev_incl, Fontaine.atShift_apply,
      RingEquiv.apply_symm_apply, sub_eq_zero] at h0
    exact h0.symm
  let gE : E →+* H F 0 b :=
    IsLocalization.lift (M := nonZeroDivisors (NumberField.RingOfIntegers E)) (g := gO) fun y => by
      rw [isUnit_H_iff F 0 hb, hgO_ev]
      have hy0 : (y : NumberField.RingOfIntegers E) ≠ 0 :=
        mem_nonZeroDivisors_iff_ne_zero.mp y.property
      exact map_ne_zero_of_mem_nonZeroDivisors σ σ.injective
        (mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hy0))
  have hgE_eq : gE = algebraicLiftH F 0 hb σ := by
    apply algebraicLiftH_unique
    have hcomp : (evH F 0 hb).comp gE = σ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (NumberField.RingOfIntegers E))
      ext y
      simp only [RingHom.comp_apply, gE, IsLocalization.lift_eq, hgO_ev]
    intro z
    exact RingHom.congr_fun hcomp z
  refine ⟨liftO_fun x, ?_⟩
  rw [← hgE_eq]
  change gO x = gE (algebraMap (NumberField.RingOfIntegers E) E x)
  exact (IsLocalization.lift_eq (M := nonZeroDivisors (NumberField.RingOfIntegers E)) _ x).symm

end ThickeningRings

/-! ## Section 3: General-Rank Local Pivot Machinery (`lem:E1pivots`, `eq:E1swap`, `eq:E1separate`) -/

section PivotElimination

variable {p : Nat.Primes} (F : Fontaine p)

/-! ### 3.1. Semilinear maps on free rank-`r` submodules and one-step elimination -/

/-- An `F.A`-semilinear map `K → ℂ_[p]` with respect to `θ_s` on a submodule `K ⊆ A^r`. -/
structure SemilinOn (r : ℕ) (s : ℤ) (K : Submodule F.A (Fin r → F.A)) where
  toFun : (Fin r → F.A) → ℂ_[p]
  map_add' : ∀ x y, x ∈ K → y ∈ K → toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (a : F.A) (x : Fin r → F.A), x ∈ K → toFun (a • x) = θZ F s a * toFun x

namespace SemilinOn

variable {F} {r : ℕ} {s : ℤ} {K : Submodule F.A (Fin r → F.A)}

lemma apply_zero (φ : SemilinOn F r s K) : φ.toFun 0 = 0 := by
  have h := φ.map_smul' 0 0 K.zero_mem
  simpa using h

lemma apply_neg (φ : SemilinOn F r s K) {x : Fin r → F.A} (hx : x ∈ K) :
    φ.toFun (-x) = -φ.toFun x := by
  have h := φ.map_smul' (-1) x hx
  simpa using h

lemma apply_sub (φ : SemilinOn F r s K) {x y : Fin r → F.A} (hx : x ∈ K) (hy : y ∈ K) :
    φ.toFun (x - y) = φ.toFun x - φ.toFun y := by
  rw [sub_eq_add_neg, φ.map_add' x (-y) hx (K.neg_mem hy), φ.apply_neg hy, sub_eq_add_neg]

lemma apply_sum {ι : Type*} (φ : SemilinOn F r s K) (S : Finset ι) (g : ι → Fin r → F.A)
    (hg : ∀ i ∈ S, g i ∈ K) :
    φ.toFun (∑ i ∈ S, g i) = ∑ i ∈ S, φ.toFun (g i) := by
  induction S using Finset.induction_on with
  | empty => simp [φ.apply_zero]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      φ.map_add' _ _ (hg a (Finset.mem_insert_self a S))
        (K.sum_mem fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

/-- The intrinsic kernel submodule `{x ∈ K | φ(x) = 0} ⊆ K`. -/
def kerSubmod (φ : SemilinOn F r s K) : Submodule F.A (Fin r → F.A) where
  carrier := {x | x ∈ K ∧ φ.toFun x = 0}
  add_mem' := fun {x y} hx hy =>
    ⟨K.add_mem hx.1 hy.1, by rw [φ.map_add' x y hx.1 hy.1, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨K.zero_mem, φ.apply_zero⟩
  smul_mem' := fun a {x} hx =>
    ⟨K.smul_mem a hx.1, by rw [φ.map_smul' a x hx.1, hx.2, mul_zero]⟩

lemma kerSubmod_le (φ : SemilinOn F r s K) : φ.kerSubmod ≤ K := fun _ hx => hx.1

lemma mem_kerSubmod (φ : SemilinOn F r s K) {x : Fin r → F.A} :
    x ∈ φ.kerSubmod ↔ x ∈ K ∧ φ.toFun x = 0 := Iff.rfl

/-- Restrict `φ` to a smaller submodule `K' ≤ K`. -/
def restrict (φ : SemilinOn F r s K) {K' : Submodule F.A (Fin r → F.A)} (hK' : K' ≤ K) :
    SemilinOn F r s K' where
  toFun := φ.toFun
  map_add' x y hx hy := φ.map_add' x y (hK' hx) (hK' hy)
  map_smul' a x hx := φ.map_smul' a x (hK' hx)

/-- Maximum output norm `sup_{x ∈ K} ‖φ(x)‖` (attained on any free basis). -/
def maxNorm (φ : SemilinOn F r s K) : ℝ :=
  sSup (Set.image (fun x : Fin r → F.A => ‖φ.toFun x‖) (K : Set (Fin r → F.A)))

/-- Intrinsic pivot valuation `m = -log (maxNorm φ) = min_{x ∈ K, φ(x) ≠ 0} ν(φ(x))`. -/
def pivotVal (φ : SemilinOn F r s K) : ℝ :=
  -Real.log φ.maxNorm

private lemma basis_val_repr (b : Module.Basis (Fin r) F.A K) {x : Fin r → F.A} (hxK : x ∈ K) :
    x = ∑ i : Fin r, b.repr ⟨x, hxK⟩ i • (b i : Fin r → F.A) := by
  have h1 := congrArg Subtype.val (b.sum_repr ⟨x, hxK⟩)
  rw [Submodule.coe_sum] at h1
  exact h1.symm

/-- On a free rank-`r` submodule `K` with basis `b`, `φ` attains its maximum norm at a basis
element, and if `φ ≠ 0` on `K` then `ker φ` is again free of rank `r`. -/
theorem step_elimination (φ : SemilinOn F r s K) (b : Module.Basis (Fin r) F.A K)
    (hne : ∃ x ∈ K, φ.toFun x ≠ 0) :
    (∃ i₀ : Fin r, φ.toFun (b i₀) ≠ 0 ∧
      (∀ x ∈ K, ‖φ.toFun x‖ ≤ ‖φ.toFun (b i₀)‖) ∧
      φ.maxNorm = ‖φ.toFun (b i₀)‖ ∧
      φ.pivotVal = νR (φ.toFun (b i₀))) ∧
    Nonempty (Module.Basis (Fin r) F.A φ.kerSubmod) := by
  have hex_i : ∃ i : Fin r, φ.toFun (b i) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨x, hxK, hx0⟩ := hne
    apply hx0
    rw [basis_val_repr b hxK, φ.apply_sum Finset.univ _ (fun i _ => K.smul_mem _ (b i).2)]
    exact Finset.sum_eq_zero fun i _ => by
      rw [φ.map_smul' _ _ (b i).2, hall i, mul_zero]
  obtain ⟨i_wit, hi_wit⟩ := hex_i
  have huniv : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i_wit, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖φ.toFun (b i)‖) huniv
  have hi₀_ne : φ.toFun (b i₀) ≠ 0 := by
    intro h0
    have hle := hi₀_max i_wit (Finset.mem_univ _)
    rw [h0, norm_zero] at hle
    exact hi_wit (norm_le_zero_iff.mp hle)
  have hle_all : ∀ x ∈ K, ‖φ.toFun x‖ ≤ ‖φ.toFun (b i₀)‖ := by
    intro x hxK
    rw [basis_val_repr b hxK, φ.apply_sum Finset.univ _ (fun i _ => K.smul_mem _ (b i).2)]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (norm_nonneg (φ.toFun (b i₀))) fun i _ => ?_)
    rw [φ.map_smul' _ _ (b i).2, norm_mul]
    calc ‖θZ F s (b.repr ⟨x, hxK⟩ i)‖ * ‖φ.toFun (b i)‖
        ≤ 1 * ‖φ.toFun (b i₀)‖ :=
          mul_le_mul (norm_θZ_le F s _) (hi₀_max i (Finset.mem_univ _)) (norm_nonneg _) zero_le_one
      _ = ‖φ.toFun (b i₀)‖ := one_mul _
  have hmaxNorm : φ.maxNorm = ‖φ.toFun (b i₀)‖ := by
    apply le_antisymm
    · refine csSup_le ⟨‖φ.toFun (b i₀)‖, ⟨(b i₀ : Fin r → F.A), (b i₀).2, rfl⟩⟩ ?_
      rintro _ ⟨x, hxK, rfl⟩
      exact hle_all x hxK
    · refine le_csSup ⟨‖φ.toFun (b i₀)‖, ?_⟩ ⟨(b i₀ : Fin r → F.A), (b i₀).2, rfl⟩
      rintro _ ⟨x, hxK, rfl⟩
      exact hle_all x hxK
  have hpivot : φ.pivotVal = νR (φ.toFun (b i₀)) := by
    rw [pivotVal, hmaxNorm, νR]
  let q : Fin r → F.A := fun i => brZ F s (φ.toFun (b i) / φ.toFun (b i₀))
  have hq : ∀ i, θZ F s (q i) = φ.toFun (b i) / φ.toFun (b i₀) := fun i => by
    apply θZ_brZ F s
    rw [norm_div]
    exact div_le_one_of_le₀ (hi₀_max i (Finset.mem_univ _)) (norm_nonneg _)
  let e' : Fin r → φ.kerSubmod := fun i =>
    if i = i₀ then
      ⟨ξZ F s • (b i₀ : Fin r → F.A), K.smul_mem _ (b i₀).2, by
        rw [φ.map_smul' _ _ (b i₀).2, θZ_ξZ_self, zero_mul]⟩
    else
      ⟨(b i : Fin r → F.A) - q i • (b i₀ : Fin r → F.A),
        K.sub_mem (b i).2 (K.smul_mem _ (b i₀).2), by
        rw [φ.apply_sub (b i).2 (K.smul_mem _ (b i₀).2), φ.map_smul' _ _ (b i₀).2, hq i,
          div_mul_cancel₀ _ hi₀_ne, sub_self]⟩
  have hli : LinearIndependent F.A e' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∑ i : Fin r, c i • (e' i : Fin r → F.A) = 0 := by
      have := congrArg Subtype.val hc
      simpa using this
    let d : Fin r → F.A := fun i =>
      if i = i₀ then c i₀ * ξZ F s - ∑ j ∈ Finset.univ.erase i₀, c j * q j else c i
    have hsum_eq : ∑ i : Fin r, d i • (b i : Fin r → F.A) =
        ∑ i : Fin r, c i • (e' i : Fin r → F.A) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : d i₀ • (b i₀ : Fin r → F.A) =
          c i₀ • (e' i₀ : Fin r → F.A) -
          (∑ j ∈ Finset.univ.erase i₀, c j * q j) • (b i₀ : Fin r → F.A) := by
        simp only [d, e', ite_true, sub_smul, mul_smul]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, c j • (e' j : Fin r → F.A) =
          (∑ j ∈ Finset.univ.erase i₀, d j • (b j : Fin r → F.A)) -
          (∑ j ∈ Finset.univ.erase i₀, c j * q j) • (b i₀ : Fin r → F.A) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne_j : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp only [d, e', ite_eq_right hne_j, smul_sub, mul_smul]
      rw [h0, hrest]
      abel
    have hd_zero : ∀ i : Fin r, d i = 0 := by
      have hsumK : ∑ i : Fin r, d i • b i = 0 := by
        apply Subtype.ext
        simpa [hsum_eq] using hval
      exact Fintype.linearIndependent_iff.mp b.linearIndependent d hsumK
    intro i
    by_cases hi : i = i₀
    · subst hi
      have h0 := hd_zero i
      simp only [d, ite_true] at h0
      have hrest0 : ∑ j ∈ Finset.univ.erase i, c j * q j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne_j : j ≠ i := (Finset.mem_erase.mp hj).1
        have hcj := hd_zero j
        simp only [d, ite_eq_right hne_j] at hcj
        rw [hcj, zero_mul]
      rw [hrest0, sub_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right (ξZ_ne_zero F s)
    · have hci := hd_zero i
      simpa [d, ite_eq_right hi] using hci
  have hsp : ⊤ ≤ Submodule.span F.A (Set.range e') := by
    intro y _
    let c : Fin r → F.A := fun i => b.repr ⟨y.1, y.2.1⟩ i
    let rem : F.A := c i₀ + ∑ j ∈ Finset.univ.erase i₀, c j * q j
    have hy_decomp : (y : Fin r → F.A) =
        rem • (b i₀ : Fin r → F.A) + ∑ j ∈ Finset.univ.erase i₀, c j • (e' j : Fin r → F.A) := by
      have hrepr : (y : Fin r → F.A) = ∑ i : Fin r, c i • (b i : Fin r → F.A) :=
        basis_val_repr b y.2.1
      rw [hrepr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, c j • (e' j : Fin r → F.A) =
          (∑ j ∈ Finset.univ.erase i₀, c j • (b j : Fin r → F.A)) -
          (∑ j ∈ Finset.univ.erase i₀, c j * q j) • (b i₀ : Fin r → F.A) := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne_j : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp only [e', ite_eq_right hne_j, smul_sub, mul_smul]
      rw [hrest]
      simp only [rem, add_smul]
      abel
    have hrem_zero : θZ F s rem = 0 := by
      have h0 : φ.toFun y.1 = 0 := y.2.2
      rw [hy_decomp, φ.map_add' _ _ (K.smul_mem _ (b i₀).2)
        (K.sum_mem fun j _ => K.smul_mem _ (e' j).2.1),
        φ.map_smul' _ _ (b i₀).2,
        φ.apply_sum _ _ fun j _ => K.smul_mem _ (e' j).2.1] at h0
      have hsum0 : ∑ j ∈ Finset.univ.erase i₀, φ.toFun (c j • (e' j : Fin r → F.A)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [φ.map_smul' _ _ (e' j).2.1, (e' j).2.2, mul_zero]
      rw [hsum0, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hi₀_ne
    obtain ⟨w, hw⟩ := (θZ_eq_zero_iff F s rem).mp hrem_zero
    have hy_eq : y = w • e' i₀ + ∑ j ∈ Finset.univ.erase i₀, c j • e' j := by
      apply Subtype.ext
      rw [hy_decomp, hw]
      simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, e', ite_true]
      rw [mul_comm, mul_smul]
    rw [hy_eq]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₀, rfl⟩)) ?_
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨⟨i₀, hi₀_ne, hle_all, hmaxNorm, hpivot⟩, ⟨Module.Basis.mk hli hsp⟩⟩

lemma pivotVal_attained (φ : SemilinOn F r s K) (b : Module.Basis (Fin r) F.A K)
    (hne : ∃ x ∈ K, φ.toFun x ≠ 0) :
    ∃ x ∈ K, φ.toFun x ≠ 0 ∧ νR (φ.toFun x) = φ.pivotVal := by
  obtain ⟨⟨i₀, hi₀, _, _, hpiv⟩, _⟩ := φ.step_elimination b hne
  exact ⟨(b i₀ : Fin r → F.A), (b i₀).2, hi₀, hpiv.symm⟩

lemma pivotVal_le_of_mem (φ : SemilinOn F r s K) (b : Module.Basis (Fin r) F.A K)
    (hne : ∃ x ∈ K, φ.toFun x ≠ 0) {x : Fin r → F.A} (hxK : x ∈ K) (hx0 : φ.toFun x ≠ 0) :
    φ.pivotVal ≤ νR (φ.toFun x) := by
  obtain ⟨⟨i₀, hi₀, hle, _, hpiv⟩, _⟩ := φ.step_elimination b hne
  rw [hpiv]
  exact (νR_le_iff_norm_le hi₀ hx0).mpr (hle x hxK)

/-! ### 3.2. Interchanging two steps (`eq:E1swap` & `swap_sum_eq`) -/

/-- Exact swap increment formula (`eq:E1swap`, `spectral-main.tex` L988–1001) for any
normalized lifts `U, V : Fin r → F.A` of `φ₁, φ₂` on a free basis `b` of `K`. -/
theorem swap_increment_eq {s t : ℤ}
    (φ₁ : SemilinOn F r s K) (φ₂ : SemilinOn F r t K)
    (b : Module.Basis (Fin r) F.A K)
    {c₁ c₂ : ℂ_[p]} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {U V : Fin r → F.A} {i₁ i₂ : Fin r}
    (hU : ∀ i, φ₁.toFun (b i) = θZ F s (U i) * c₁)
    (hV : ∀ i, φ₂.toFun (b i) = θZ F t (V i) * c₂)
    (hUi₁ : θZ F s (U i₁) = 1) (hVi₂ : θZ F t (V i₂) = 1)
    (h12 : ∃ x ∈ φ₁.kerSubmod, φ₂.toFun x ≠ 0) :
    (↑((p.val : ℝ) ^ (-t) *
      ((φ₂.restrict φ₁.kerSubmod_le).pivotVal - φ₂.pivotVal)) : WithTop ℝ) =
    min (contact p s t)
      (Finset.univ.inf fun ij : Fin r × Fin r =>
        wVal p t (θZ F t (U ij.1 * V ij.2 - U ij.2 * V ij.1))) := by
  have hi₁_ne : φ₁.toFun (b i₁) ≠ 0 := by rw [hU i₁, hUi₁, one_mul]; exact hc₁
  have hi₂_ne : φ₂.toFun (b i₂) ≠ 0 := by rw [hV i₂, hVi₂, one_mul]; exact hc₂
  have h1_ne : ∃ x ∈ K, φ₁.toFun x ≠ 0 := ⟨(b i₁ : Fin r → F.A), (b i₁).2, hi₁_ne⟩
  have h2_ne : ∃ x ∈ K, φ₂.toFun x ≠ 0 := ⟨(b i₂ : Fin r → F.A), (b i₂).2, hi₂_ne⟩
  have hUi₁_norm : ‖θZ F s (U i₁)‖ = 1 := by rw [hUi₁, norm_one]
  have hVi₂_norm : ‖θZ F t (V i₂)‖ = 1 := by rw [hVi₂, norm_one]
  have hpiv2 : φ₂.pivotVal = νR c₂ := by
    obtain ⟨⟨j₀, hj₀_ne, hj₀_max, _, hpiv⟩, _⟩ := φ₂.step_elimination b h2_ne
    rw [hpiv]
    have hle1 : ‖c₂‖ ≤ ‖φ₂.toFun (b j₀)‖ := by
      have h := hj₀_max (b i₂) (b i₂).2
      rwa [hV i₂, hVi₂, one_mul] at h
    have hle2 : ‖φ₂.toFun (b j₀)‖ ≤ ‖c₂‖ := by
      rw [hV j₀, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_θZ_le F t _)
    unfold νR
    rw [le_antisymm hle2 hle1]
  have hUi₁_unit : IsUnit (U i₁) := unit_of_norm_θZ_eq_one F hUi₁_norm
  obtain ⟨u₁, hu₁⟩ := hUi₁_unit
  have hu1_inv : θZ F s (u₁⁻¹ : F.Aˣ) = 1 := by
    have hm : θZ F s (u₁ : F.A) * θZ F s (u₁⁻¹ : F.Aˣ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h1' : θZ F s (u₁ : F.A) = 1 := by rw [hu₁, hUi₁]
    rw [h1', one_mul] at hm
    exact hm
  let inv1 : F.A := (u₁⁻¹ : F.Aˣ)
  -- Express `ker φ₁` via basis `g` built from `U`.
  let g : Fin r → φ₁.kerSubmod := fun i =>
    if i = i₁ then
      ⟨ξZ F s • (inv1 • (b i₁ : Fin r → F.A)),
        K.smul_mem _ (K.smul_mem _ (b i₁).2), by
        rw [φ₁.map_smul' _ _ (K.smul_mem _ (b i₁).2), θZ_ξZ_self, zero_mul]⟩
    else
      ⟨(b i : Fin r → F.A) - (U i * inv1) • (b i₁ : Fin r → F.A),
        K.sub_mem (b i).2 (K.smul_mem _ (b i₁).2), by
        rw [φ₁.apply_sub (b i).2 (K.smul_mem _ (b i₁).2), φ₁.map_smul' _ _ (b i₁).2,
          map_mul, hu1_inv, mul_one, hU i, hU i₁, hUi₁, one_mul, sub_self]⟩
  have hg_basis : ∃ bg : Module.Basis (Fin r) F.A φ₁.kerSubmod, ∀ i, bg i = g i := by
    have hli : LinearIndependent F.A g := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have hval : ∑ i : Fin r, a i • (g i : Fin r → F.A) = 0 := by
        simpa using congrArg Subtype.val ha
      let d : Fin r → F.A := fun i =>
        if i = i₁ then a i₁ * ξZ F s * inv1 -
          ∑ j ∈ Finset.univ.erase i₁, a j * (U j * inv1) else a i
      have hsum_eq : ∑ i : Fin r, d i • (b i : Fin r → F.A) =
          ∑ i : Fin r, a i • (g i : Fin r → F.A) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
        have h0 : d i₁ • (b i₁ : Fin r → F.A) =
            a i₁ • (g i₁ : Fin r → F.A) -
            (∑ j ∈ Finset.univ.erase i₁, a j * (U j * inv1)) • (b i₁ : Fin r → F.A) := by
          simp only [d, g, ite_true, sub_smul, mul_smul]
        have hrest : ∑ j ∈ Finset.univ.erase i₁, a j • (g j : Fin r → F.A) =
            (∑ j ∈ Finset.univ.erase i₁, d j • (b j : Fin r → F.A)) -
            (∑ j ∈ Finset.univ.erase i₁, a j * (U j * inv1)) • (b i₁ : Fin r → F.A) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne_j : j ≠ i₁ := (Finset.mem_erase.mp hj).1
          simp only [d, g, ite_eq_right hne_j, smul_sub, mul_smul]
        rw [h0, hrest]; abel
      have hd0 : ∀ i, d i = 0 := by
        have hsumK : ∑ i : Fin r, d i • b i = 0 := Subtype.ext (by simpa [hsum_eq] using hval)
        exact Fintype.linearIndependent_iff.mp b.linearIndependent d hsumK
      intro i
      by_cases hi : i = i₁
      · subst hi
        have h0 := hd0 i
        simp only [d, ite_true] at h0
        have hrest0 : ∑ j ∈ Finset.univ.erase i, a j * (U j * inv1) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne_j : j ≠ i := (Finset.mem_erase.mp hj).1
          have haj := hd0 j
          simp only [d, ite_eq_right hne_j] at haj
          rw [haj, zero_mul]
        rw [hrest0, sub_zero] at h0
        have h0' : a i * ξZ F s = 0 := (u₁⁻¹.isUnit.mul_left_eq_zero).mp h0
        exact (mul_eq_zero.mp h0').resolve_right (ξZ_ne_zero F s)
      · simpa [d, ite_eq_right hi] using hd0 i
    have hsp : ⊤ ≤ Submodule.span F.A (Set.range g) := by
      intro y _
      let a : Fin r → F.A := fun i => b.repr ⟨y.1, y.2.1⟩ i
      let rem : F.A := a i₁ + ∑ j ∈ Finset.univ.erase i₁, a j * (U j * inv1)
      have hy_decomp : (y : Fin r → F.A) =
          rem • (b i₁ : Fin r → F.A) + ∑ j ∈ Finset.univ.erase i₁, a j • (g j : Fin r → F.A) := by
        have hrepr : (y : Fin r → F.A) = ∑ i : Fin r, a i • (b i : Fin r → F.A) :=
          basis_val_repr b y.2.1
        rw [hrepr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
        have hrest : ∑ j ∈ Finset.univ.erase i₁, a j • (g j : Fin r → F.A) =
            (∑ j ∈ Finset.univ.erase i₁, a j • (b j : Fin r → F.A)) -
            (∑ j ∈ Finset.univ.erase i₁, a j * (U j * inv1)) • (b i₁ : Fin r → F.A) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne_j : j ≠ i₁ := (Finset.mem_erase.mp hj).1
          simp only [g, ite_eq_right hne_j, smul_sub, mul_smul]
        rw [hrest]; simp only [rem, add_smul]; abel
      have hrem0 : θZ F s rem = 0 := by
        have h0 : φ₁.toFun y.1 = 0 := y.2.2
        rw [hy_decomp, φ₁.map_add' _ _ (K.smul_mem _ (b i₁).2)
          (K.sum_mem fun j _ => K.smul_mem _ (g j).2.1),
          φ₁.map_smul' _ _ (b i₁).2,
          φ₁.apply_sum _ _ fun j _ => K.smul_mem _ (g j).2.1] at h0
        have hsum0 : ∑ j ∈ Finset.univ.erase i₁, φ₁.toFun (a j • (g j : Fin r → F.A)) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [φ₁.map_smul' _ _ (g j).2.1, (g j).2.2, mul_zero]
        rw [hsum0, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right hi₁_ne
      obtain ⟨w, hw⟩ := (θZ_eq_zero_iff F s rem).mp hrem0
      have hy_eq : y = (w * (u₁ : F.A)) • g i₁ + ∑ j ∈ Finset.univ.erase i₁, a j • g j := by
        apply Subtype.ext
        rw [hy_decomp, hw]
        simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, g, ite_true]
        congr 1
        rw [smul_smul, smul_smul]
        congr 1
        calc ξZ F s * w = w * ξZ F s * 1 := by ring
          _ = w * ξZ F s * ((u₁ : F.A) * inv1) := by rw [Units.mul_inv]
          _ = w * (u₁ : F.A) * ξZ F s * inv1 := by ring
      rw [hy_eq]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₁, rfl⟩)) ?_
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    exact ⟨Module.Basis.mk hli hsp, fun i => by simp [Module.Basis.mk_apply]⟩
  obtain ⟨bg, hbg⟩ := hg_basis
  -- Compute `φ₂ (g i)` explicitly in terms of `V'`.
  let V' : Fin r → F.A := fun i =>
    if i = i₁ then inv1 * V i₁ else V i - U i * inv1 * V i₁
  have hφ₂_g : ∀ i, φ₂.toFun (g i) =
      (if i = i₁ then θZ F t (ξZ F s) * θZ F t (V' i₁) else θZ F t (V' i)) * c₂ := by
    intro i
    by_cases hi : i = i₁
    · subst hi
      simp only [g, V', ite_true]
      rw [φ₂.map_smul' _ _ (K.smul_mem _ (b i).2), φ₂.map_smul' _ _ (b i).2,
        map_mul, hV i, mul_assoc, mul_assoc]
    · simp only [g, V', ite_eq_right hi]
      rw [φ₂.apply_sub (b i).2 (K.smul_mem _ (b i₁).2), φ₂.map_smul' _ _ (b i₁).2,
        map_sub, map_mul, map_mul, map_mul, hV i, hV i₁]
      ring
  let M : Fin r × Fin r → F.A := fun ij => U ij.1 * V ij.2 - U ij.2 * V ij.1
  have hu₁_norm_t : ‖θZ F t (u₁ : F.A)‖ = 1 := by
    have hle1 : ‖θZ F t (u₁ : F.A)‖ ≤ 1 := norm_θZ_le F t _
    have hle2 : ‖θZ F t inv1‖ ≤ 1 := norm_θZ_le F t _
    have hmul : ‖θZ F t (u₁ : F.A)‖ * ‖θZ F t inv1‖ = 1 := by
      rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    nlinarith [norm_nonneg (θZ F t (u₁ : F.A)), norm_nonneg (θZ F t inv1)]
  have hV'_minor : ∀ j, j ≠ i₁ → ‖θZ F t (V' j)‖ = ‖θZ F t (M (i₁, j))‖ := by
    intro j hj
    have heq : M (i₁, j) = (u₁ : F.A) * V' j := by
      simp only [M, V', ite_eq_right hj, ← hu₁]
      calc (u₁ : F.A) * V j - U j * V i₁
          = (u₁ : F.A) * V j - U j * ((u₁ : F.A) * inv1) * V i₁ := by
            rw [Units.mul_inv, mul_one]
        _ = (u₁ : F.A) * (V j - U j * inv1 * V i₁) := by ring
    rw [heq, map_mul, norm_mul, hu₁_norm_t, one_mul]
  have hM_le_V' : ∀ ij : Fin r × Fin r,
      ∃ k : Fin r, (k ≠ i₁ ∧ ‖θZ F t (M ij)‖ ≤ ‖θZ F t (V' k)‖) ∨ ‖θZ F t (M ij)‖ = 0 := by
    intro ⟨i, j⟩
    have hV_id : ∀ k, V k = (if k = i₁ then 0 else V' k) + U k * V' i₁ := by
      intro k
      by_cases hk : k = i₁
      · subst hk
        simp only [ite_true, zero_add, V', ← hu₁, ← mul_assoc, inv1, Units.mul_inv, one_mul]
      · simp only [V', ite_eq_right hk, ite_true]
        ring
    have hM_eq : M (i, j) = U i * (if j = i₁ then 0 else V' j) -
        U j * (if i = i₁ then 0 else V' i) := by
      change U i * V j - U j * V i = _
      rw [hV_id j, hV_id i]; ring
    by_cases hi : i = i₁ <;> by_cases hj : j = i₁
    · exact ⟨i₁, Or.inr (by subst hi; subst hj; simp [M])⟩
    · refine ⟨j, Or.inl ⟨hj, ?_⟩⟩
      rw [hM_eq, ite_eq_right hj, ite_eq_left hi, mul_zero, sub_zero, map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_θZ_le F t _)
    · refine ⟨i, Or.inl ⟨hi, ?_⟩⟩
      rw [hM_eq, ite_eq_left hj, mul_zero, zero_sub, ite_eq_right hi, map_neg, norm_neg,
        map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_θZ_le F t _)
    · rw [hM_eq, ite_eq_right hj, ite_eq_right hi]
      have htri := IsUltrametricDist.norm_add_le_max (θZ F t (U i * V' j)) (-θZ F t (U j * V' i))
      rw [← sub_eq_add_neg, ← map_sub, norm_neg] at htri
      rcases le_total ‖θZ F t (U i * V' j)‖ ‖θZ F t (U j * V' i)‖ with hle | hle
      · rw [max_eq_right hle] at htri
        refine ⟨i, Or.inl ⟨hi, htri.trans ?_⟩⟩
        rw [map_mul, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_θZ_le F t _)
      · rw [max_eq_left hle] at htri
        refine ⟨j, Or.inl ⟨hj, htri.trans ?_⟩⟩
        rw [map_mul, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_θZ_le F t _)
  obtain ⟨⟨k₀, hk₀_ne, hk₀_max, _, hpiv2'⟩, _⟩ :=
    (φ₂.restrict φ₁.kerSubmod_le).step_elimination bg h12
  have hmax_V'_one : ∃ k : Fin r, ‖θZ F t (V' k)‖ = 1 := by
    by_cases htail : ∃ k : Fin r, k ≠ i₁ ∧ ‖θZ F t (V' k)‖ = 1
    · obtain ⟨k, _, hk⟩ := htail; exact ⟨k, hk⟩
    · push Not at htail
      refine ⟨i₁, le_antisymm (norm_θZ_le F t _) ?_⟩
      by_contra hlt
      push Not at hlt
      have hVi₂_eq : V i₂ = (if i₂ = i₁ then 0 else V' i₂) + U i₂ * V' i₁ := by
        by_cases h : i₂ = i₁
        · subst h; simp only [ite_true, zero_add, V', ← hu₁, ← mul_assoc, inv1, Units.mul_inv, one_mul]
        · simp only [V', ite_eq_right h, ite_true]; ring
      have hlt_all : ‖θZ F t (V i₂)‖ < 1 := by
        rw [hVi₂_eq, map_add]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
        · by_cases h : i₂ = i₁
          · simp [h]
          · rw [ite_eq_right h]
            exact (norm_θZ_le F t _).lt_of_ne (htail i₂ h)
        · rw [map_mul, norm_mul]
          calc ‖θZ F t (U i₂)‖ * ‖θZ F t (V' i₁)‖
              ≤ 1 * ‖θZ F t (V' i₁)‖ :=
                mul_le_mul_of_nonneg_right (norm_θZ_le F t _) (norm_nonneg _)
            _ < 1 := by rwa [one_mul]
      linarith [hVi₂_norm]
  let R_rat : ℝ := ‖φ₂.toFun (bg k₀)‖ / ‖c₂‖
  have hR_pos : 0 < R_rat := div_pos (norm_pos_iff.mpr hk₀_ne) (norm_pos_iff.mpr hc₂)
  have hR_ge_tail : ∀ k : Fin r, k ≠ i₁ → ‖θZ F t (V' k)‖ ≤ R_rat := by
    intro k hk
    have h1 := hk₀_max (bg k) (bg k).2
    change ‖φ₂.toFun (bg k)‖ ≤ ‖φ₂.toFun (bg k₀)‖ at h1
    rw [hbg k, hφ₂_g k, ite_eq_right hk, norm_mul] at h1
    exact (le_div_iff₀ (norm_pos_iff.mpr hc₂)).mpr h1
  have hR_ge_M : ∀ ij : Fin r × Fin r, ‖θZ F t (M ij)‖ ≤ R_rat := by
    intro ij
    obtain ⟨k, hk⟩ := hM_le_V' ij
    rcases hk with ⟨hkne, hle⟩ | h0
    · exact hle.trans (hR_ge_tail k hkne)
    · rw [h0]; exact hR_pos.le
  have hR_ge_xi : ‖θZ F t (ξZ F s)‖ ≤ R_rat := by
    by_cases htail1 : ∃ k : Fin r, k ≠ i₁ ∧ ‖θZ F t (V' k)‖ = 1
    · obtain ⟨k, hkne, hk1⟩ := htail1
      calc ‖θZ F t (ξZ F s)‖ ≤ 1 := norm_θZ_le F t _
        _ = ‖θZ F t (V' k)‖ := hk1.symm
        _ ≤ R_rat := hR_ge_tail k hkne
    · push Not at htail1
      have hVi₁_1 : ‖θZ F t (V' i₁)‖ = 1 := by
        obtain ⟨k, hk1⟩ := hmax_V'_one
        by_cases hk : k = i₁
        · rwa [← hk]
        · exact (htail1 k hk hk1).elim
      have h1 := hk₀_max (bg i₁) (bg i₁).2
      change ‖φ₂.toFun (bg i₁)‖ ≤ ‖φ₂.toFun (bg k₀)‖ at h1
      rw [hbg i₁, hφ₂_g i₁, ite_eq_left rfl, norm_mul, norm_mul, hVi₁_1, mul_one] at h1
      exact (le_div_iff₀ (norm_pos_iff.mpr hc₂)).mpr h1
  have hR_le : R_rat ≤ ‖θZ F t (ξZ F s)‖ ∨ ∃ ij : Fin r × Fin r, R_rat ≤ ‖θZ F t (M ij)‖ := by
    by_cases hk0 : k₀ = i₁
    · left
      have h1 : ‖φ₂.toFun (bg k₀)‖ = ‖θZ F t (ξZ F s)‖ * ‖θZ F t (V' i₁)‖ * ‖c₂‖ := by
        rw [hbg k₀, hk0, hφ₂_g i₁, ite_eq_left rfl, norm_mul, norm_mul]
      rw [show R_rat = ‖φ₂.toFun (bg k₀)‖ / ‖c₂‖ from rfl, h1,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc₂)]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_θZ_le F t _)
    · right
      refine ⟨(i₁, k₀), ?_⟩
      have h1 : ‖φ₂.toFun (bg k₀)‖ = ‖θZ F t (V' k₀)‖ * ‖c₂‖ := by
        rw [hbg k₀, hφ₂_g k₀, ite_eq_right hk0, norm_mul]
      rw [show R_rat = ‖φ₂.toFun (bg k₀)‖ / ‖c₂‖ from rfl, h1,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc₂), hV'_minor k₀ hk0]
  have hdiff : (p.val : ℝ) ^ (-t) * ((φ₂.restrict φ₁.kerSubmod_le).pivotVal - φ₂.pivotVal) =
      (p.val : ℝ) ^ (-t) * (-Real.log R_rat) := by
    have hk₀_ne' : φ₂.toFun (bg k₀) ≠ 0 := hk₀_ne
    rw [hpiv2', hpiv2]
    change (p.val : ℝ) ^ (-t) * (-Real.log ‖φ₂.toFun (bg k₀)‖ - -Real.log ‖c₂‖) = _
    rw [show R_rat = ‖φ₂.toFun (bg k₀)‖ / ‖c₂‖ from rfl,
      Real.log_div (norm_ne_zero_iff.mpr hk₀_ne') (norm_ne_zero_iff.mpr hc₂)]
    ring
  have hL_eq : (↑((p.val : ℝ) ^ (-t) *
      ((φ₂.restrict φ₁.kerSubmod_le).pivotVal - φ₂.pivotVal)) : WithTop ℝ) =
      wVal p t (φ₂.toFun (bg k₀) / c₂) := by
    have hdiv_ne : φ₂.toFun (bg k₀) / c₂ ≠ 0 := div_ne_zero hk₀_ne hc₂
    rw [hdiff, wVal_of_ne_zero p t hdiv_ne, WithTop.coe_eq_coe]
    unfold νR
    rw [norm_div]
  have hxi_wval : contact p s t = wVal p t (θZ F t (ξZ F s)) := by
    by_cases hst : s = t
    · subst hst; simp [contact, wVal_zero]
    · rw [contact_symm, ← wVal_θZ_ξZ F (Ne.symm hst)]
  rw [hL_eq, hxi_wval]
  apply le_antisymm
  · refine le_min ?_ ?_
    · rw [wVal_le_iff_norm_le, norm_div]; exact hR_ge_xi
    · rw [Finset.le_inf_iff]
      intro ij _
      rw [wVal_le_iff_norm_le, norm_div]
      exact hR_ge_M ij
  · rcases hR_le with hxi_le | ⟨ij, hij_le⟩
    · refine (min_le_left _ _).trans ?_
      rw [wVal_le_iff_norm_le, norm_div]
      exact hxi_le
    · refine (min_le_right _ _).trans ((Finset.inf_le (Finset.mem_univ ij)).trans ?_)
      rw [wVal_le_iff_norm_le, norm_div]
      exact hij_le

/-- Weighted pivot sum is symmetric under swapping two admissible adjacent steps
(`spectral-main.tex` L1003–1008). -/
theorem swap_sum_eq {s t : ℤ}
    (φ₁ : SemilinOn F r s K) (φ₂ : SemilinOn F r t K)
    (b : Module.Basis (Fin r) F.A K)
    (h12 : ∃ x ∈ φ₁.kerSubmod, φ₂.toFun x ≠ 0)
    (h21 : ∃ x ∈ φ₂.kerSubmod, φ₁.toFun x ≠ 0) :
    (p.val : ℝ) ^ (-s) * φ₁.pivotVal +
      (p.val : ℝ) ^ (-t) * (φ₂.restrict φ₁.kerSubmod_le).pivotVal =
    (p.val : ℝ) ^ (-t) * φ₂.pivotVal +
      (p.val : ℝ) ^ (-s) * (φ₁.restrict φ₂.kerSubmod_le).pivotVal := by
  have h1_ne : ∃ x ∈ K, φ₁.toFun x ≠ 0 :=
    let ⟨x, hx, hne⟩ := h21; ⟨x, hx.1, hne⟩
  have h2_ne : ∃ x ∈ K, φ₂.toFun x ≠ 0 :=
    let ⟨x, hx, hne⟩ := h12; ⟨x, hx.1, hne⟩
  obtain ⟨⟨i₁, hi₁_ne, hi₁_max, _, _⟩, _⟩ := φ₁.step_elimination b h1_ne
  obtain ⟨⟨i₂, hi₂_ne, hi₂_max, _, _⟩, _⟩ := φ₂.step_elimination b h2_ne
  let c₁ : ℂ_[p] := φ₁.toFun (b i₁)
  let c₂ : ℂ_[p] := φ₂.toFun (b i₂)
  let U : Fin r → F.A := fun i => brZ F s (φ₁.toFun (b i) / c₁)
  let V : Fin r → F.A := fun i => brZ F t (φ₂.toFun (b i) / c₂)
  have hU_ev : ∀ i, θZ F s (U i) = φ₁.toFun (b i) / c₁ := fun i =>
    θZ_brZ F s (by rw [norm_div]; exact div_le_one_of_le₀ (hi₁_max _ (b i).2) (norm_nonneg _))
  have hV_ev : ∀ i, θZ F t (V i) = φ₂.toFun (b i) / c₂ := fun i =>
    θZ_brZ F t (by rw [norm_div]; exact div_le_one_of_le₀ (hi₂_max _ (b i).2) (norm_nonneg _))
  have hU : ∀ i, φ₁.toFun (b i) = θZ F s (U i) * c₁ := fun i => by
    rw [hU_ev i, div_mul_cancel₀ _ hi₁_ne]
  have hV : ∀ i, φ₂.toFun (b i) = θZ F t (V i) * c₂ := fun i => by
    rw [hV_ev i, div_mul_cancel₀ _ hi₂_ne]
  have hUi₁ : θZ F s (U i₁) = 1 := by rw [hU_ev i₁, div_self hi₁_ne]
  have hVi₂ : θZ F t (V i₂) = 1 := by rw [hV_ev i₂, div_self hi₂_ne]
  have hinc2 := swap_increment_eq φ₁ φ₂ b hi₁_ne hi₂_ne hU hV hUi₁ hVi₂ h12
  have hinc1 := swap_increment_eq φ₂ φ₁ b hi₂_ne hi₁_ne hV hU hVi₂ hUi₁ h21
  have hsymm :
      min (contact p s t)
        (Finset.univ.inf fun ij : Fin r × Fin r =>
          wVal p t (θZ F t (U ij.1 * V ij.2 - U ij.2 * V ij.1))) =
      min (contact p t s)
        (Finset.univ.inf fun ij : Fin r × Fin r =>
          wVal p s (θZ F s (V ij.1 * U ij.2 - V ij.2 * U ij.1))) := by
    have hneg_minor : ∀ (q : ℤ) (ij : Fin r × Fin r),
        wVal p q (θZ F q (V ij.1 * U ij.2 - V ij.2 * U ij.1)) =
        wVal p q (θZ F q (U ij.1 * V ij.2 - U ij.2 * V ij.1)) := by
      intro q ij
      rw [show V ij.1 * U ij.2 - V ij.2 * U ij.1 = -(U ij.1 * V ij.2 - U ij.2 * V ij.1) by ring,
        map_neg, wVal_neg]
    simp_rw [hneg_minor]
    by_cases hst : s = t
    · subst hst; rfl
    · rw [contact_symm p t s]
      have hdist : ∀ (a : WithTop ℝ) (g : Fin r × Fin r → WithTop ℝ),
          min a (Finset.univ.inf g) = Finset.univ.inf (fun ij => min a (g ij)) := by
        intro a g
        apply le_antisymm
        · rw [Finset.le_inf_iff]
          intro ij _
          exact le_min (min_le_left _ _) ((min_le_right _ _).trans (Finset.inf_le (Finset.mem_univ ij)))
        · refine le_min ?_ ?_
          · exact (Finset.inf_le (Finset.mem_univ (i₁, i₁))).trans (min_le_left _ _)
          · rw [Finset.le_inf_iff]
            intro ij _
            exact (Finset.inf_le (Finset.mem_univ ij)).trans (min_le_right _ _)
      rw [hdist, hdist]
      refine Finset.inf_congr rfl fun ij _ => ?_
      rw [min_comm (contact p s t), min_comm (contact p s t)]
      exact (min_wVal_contact_symm F hst _).symm
  have hcoe_eq : (↑((p.val : ℝ) ^ (-t) *
      ((φ₂.restrict φ₁.kerSubmod_le).pivotVal - φ₂.pivotVal)) : WithTop ℝ) =
      (↑((p.val : ℝ) ^ (-s) *
      ((φ₁.restrict φ₂.kerSubmod_le).pivotVal - φ₁.pivotVal)) : WithTop ℝ) :=
    hinc2.trans (hsymm.trans hinc1.symm)
  have hreal_eq := WithTop.coe_eq_coe.mp hcoe_eq
  linarith

end SemilinOn

/-! ### 3.3. Chinese Remainder Theorem across slots and Neumann-series right inverse -/

lemma isCoprime_xiZ_Ainvp {s t : ℤ} (h : s ≠ t) :
    IsCoprime (toAinvp F (ξZ F s)) (toAinvp F (ξZ F t)) := by
  have hne : θZ F s (ξZ F t) ≠ 0 := θZ_ξZ_ne_zero F h
  obtain ⟨u, hu⟩ := θZInvp_surjective F s (θZ F s (ξZ F t))⁻¹
  have h0 : θZInvp F s (1 - u * toAinvp F (ξZ F t)) = 0 := by
    rw [map_sub, map_one, map_mul, hu, θZInvp_toAinvp, inv_mul_cancel₀ hne, sub_self]
  obtain ⟨v, hv⟩ := (θZInvp_eq_zero_iff F s _).mp h0
  refine ⟨v, u, ?_⟩
  linear_combination -hv

/-- Chinese Remainder Theorem across finitely many distinct slots in `A[1/p]`. -/
lemma crt_H_surjective (S : Finset ℤ) (b : ℤ → ℕ)
    (y : ∀ s : S, H F s.1 (b s.1)) :
    ∃ x : Ainvp F, ∀ s : S, mkH F s.1 (b s.1) x = y s := by
  let I : S → Ideal (Ainvp F) := fun s => Ideal.span {(toAinvp F (ξZ F s.1)) ^ (b s.1)}
  have hpair : Pairwise (Function.onFun IsCoprime I) := by
    intro s₁ s₂ hne
    have hst : s₁.1 ≠ s₂.1 := fun h => hne (Subtype.ext h)
    obtain ⟨u, v, huv⟩ := (isCoprime_xiZ_Ainvp F hst).pow (m := b s₁.1) (n := b s₂.1)
    rw [Function.onFun, Ideal.isCoprime_iff_add, Ideal.one_eq_top, Ideal.eq_top_iff_one, ← huv]
    exact Submodule.add_mem_sup
      (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _))
      (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _))
  let e := Ideal.quotientInfRingEquivPiQuotient I hpair
  obtain ⟨q, hq⟩ := e.surjective y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨x, fun s => ?_⟩
  exact congrFun hq s

/-- Clearing `p`-denominators for a finite vector over `A[1/p]`. -/
lemma exists_clear_p_vec {r : ℕ} (v : Fin r → Ainvp F) :
    ∃ (k : ℕ) (c : Fin r → F.A),
      ∀ j : Fin r, toAinvp F ((p.val : F.A) ^ k) * v j = toAinvp F (c j) := by
  have h1 : ∀ j : Fin r, ∃ (n : ℕ) (a : F.A),
      toAinvp F ((p.val : F.A) ^ n) * v j = toAinvp F a := by
    intro j
    obtain ⟨⟨a, s_sub⟩, hxa⟩ := IsLocalization.surj (Submonoid.powers (p.val : F.A)) (v j)
    obtain ⟨n, hn⟩ := s_sub.2
    change (p.val : F.A) ^ n = (s_sub : F.A) at hn
    exact ⟨n, a, by rw [mul_comm, hn]; exact hxa⟩
  choose n a hna using h1
  let k : ℕ := Finset.univ.sup n
  refine ⟨k, fun j => (p.val : F.A) ^ (k - n j) * a j, fun j => ?_⟩
  have hle : n j ≤ k := Finset.le_sup (Finset.mem_univ j)
  rw [map_mul, ← hna j, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]

/-- At a single slot `s`, rows in `H_{s, b}^r` that are linearly independent over `ℂ_[p]`
after evaluation have a right-inverse over `H_{s, b}` (via Neumann series). -/
lemma exists_vec_H_of_eval_linIndep {r : ℕ} (s : ℤ) {b : ℕ} (hb : 1 ≤ b)
    {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α (Fin r) (H F s b))
    (hind : LinearIndependent ℂ_[p] (fun (i : α) (j : Fin r) => evH F s hb (M i j)))
    (target : α → H F s b) :
    ∃ v : Fin r → H F s b, ∀ i : α, ∑ j : Fin r, M i j * v j = target i := by
  let MC : Matrix α (Fin r) ℂ_[p] := Matrix.of fun i j => evH F s hb (M i j)
  have hker : LinearMap.ker (Matrix.mulVecLin MCᵀ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hsum : ∑ i : α, c i • (fun j : Fin r => evH F s hb (M i j)) = 0 := by
      ext j
      have hj : (MCᵀ *ᵥ c) j = 0 := congrFun hc j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, MC, Matrix.of_apply] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using hj
    have hc0 := Fintype.linearIndependent_iff.mp hind c hsum
    exact funext hc0
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin MCᵀ) hker
  let R : Matrix (Fin r) α ℂ_[p] := Matrix.of fun j i => g (Pi.single j 1) i
  have hMR : MC * R = 1 := by
    ext i k
    have h1 := congrFun (LinearMap.congr_fun hg (Pi.single i 1)) k
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have hmul : Matrix.mulVecLin MCᵀ (Pi.single i 1) = ∑ j : Fin r, MC i j • Pi.single j 1 := by
      ext j
      simp [MC, Pi.single_apply, Finset.sum_apply]
    rw [hmul, map_sum] at h1
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp only [Matrix.mul_apply, Matrix.one_apply, R, Matrix.of_apply, Pi.single_apply] at h1 ⊢
    simpa [eq_comm] using h1
  -- Lift `R` entrywise through `evH F s hb`.
  have hlift : ∀ j i, ∃ x : H F s b, evH F s hb x = R j i :=
    fun j i => evH_surjective F s hb (R j i)
  let RH : Matrix (Fin r) α (H F s b) := Matrix.of fun j i => (hlift j i).choose
  have hRH : ∀ j i, evH F s hb (RH j i) = R j i := fun j i => (hlift j i).choose_spec
  let N : Matrix α α (H F s b) := 1 - M * RH
  have hN_ev : ∀ i k, evH F s hb (N i k) = 0 := by
    intro i k
    simp only [N, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, map_sub, map_sum,
      map_mul, hRH]
    have h1 := congrFun (congrFun hMR i) k
    simp only [Matrix.mul_apply, Matrix.one_apply, MC, Matrix.of_apply] at h1
    rw [h1]
    split_ifs <;> simp
  have hN_div : ∀ i k, ∃ c : H F s b, N i k = ofAH F s b (ξZ F s) * c := fun i k =>
    (evH_eq_zero_iff F s hb (N i k)).mp (hN_ev i k)
  let N₀ : Matrix α α (H F s b) := Matrix.of fun i k => (hN_div i k).choose
  have hN_smul : ∀ i k, N i k = ofAH F s b (ξZ F s) * N₀ i k := fun i k => (hN_div i k).choose_spec
  have hpow_entry : ∀ (n : ℕ) (i k : α), (N ^ n) i k = ofAH F s b (ξZ F s) ^ n * (N₀ ^ n) i k := by
    intro n
    induction n with
    | zero =>
      intro i k; simp [Matrix.one_apply]
    | succ n ih =>
      intro i k
      rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ih i l, hN_smul l k]; ring
  have hN_nil : N ^ b = 0 := by
    ext i k
    rw [hpow_entry b i k, ofAH_ξZ_pow_eq_zero, zero_mul, Matrix.zero_apply]
  -- Neumann series `(1 - N) * ∑_{k < b} N^k = 1 - N^b = 1`.
  have hgeom : ∀ n : ℕ, (1 - N) * (∑ k ∈ Finset.range n, N ^ k) = 1 - N ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  let S_mat : Matrix α α (H F s b) := ∑ k ∈ Finset.range b, N ^ k
  have hMR' : M * (RH * S_mat) = 1 := by
    rw [← Matrix.mul_assoc]
    have hM_eq : M * RH = 1 - N := by simp [N]
    rw [hM_eq, hgeom b, hN_nil, sub_zero]
  refine ⟨(RH * S_mat).mulVec target, fun i => ?_⟩
  have h1 := congrFun (Matrix.mulVec_mulVec target M (RH * S_mat)) i
  rw [hMR', Matrix.one_mulVec] at h1
  simpa [Matrix.mulVec, dotProduct] using h1

/-! ### 3.4. `RowSpec`, `PivotSystem`, Value-Group Shifts, Freeness, and Order Independence -/

/-- Specification of a single row in `H_{s, b}^r` with order `≤ b`. -/
structure RowSpec (F : Fontaine p) (r : ℕ) where
  slot : ℤ
  thick : ℕ
  thick_pos : 1 ≤ thick
  row : Fin r → H F slot thick
  order : ℕ
  order_le : order ≤ thick

/-- A finite multi-slot system of rows in rank `r`, independent after evaluation at each slot. -/
structure PivotSystem (F : Fontaine p) (r : ℕ) where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  rows : ι → RowSpec F r
  slot_indep : ∀ s : ℤ, LinearIndependent ℂ_[p]
    (fun (i : {i : ι // (rows i).slot = s}) (j : Fin r) =>
      evH F (rows i.1).slot (rows i.1).thick_pos ((rows i.1).row j))

attribute [instance] PivotSystem.fintype PivotSystem.decEq

/-- Chosen Teichmüller ratio `(a, b) ∈ F.T × F.T` realizing a value-group shift `d ∈ ValGroup p`. -/
def valGroupPair {d : ℝ} (hd : d ∈ ValGroup p) : F.A × F.A :=
  ((exists_T_ratio_of_valGroup F hd).choose, (exists_T_ratio_of_valGroup F hd).choose_spec.choose)

lemma valGroupPair_fst_mem {d : ℝ} (hd : d ∈ ValGroup p) : (valGroupPair F hd).1 ∈ F.T :=
  (exists_T_ratio_of_valGroup F hd).choose_spec.choose_spec.1

lemma valGroupPair_snd_mem {d : ℝ} (hd : d ∈ ValGroup p) : (valGroupPair F hd).2 ∈ F.T :=
  (exists_T_ratio_of_valGroup F hd).choose_spec.choose_spec.2.1

lemma valGroupPair_fst_ne {d : ℝ} (hd : d ∈ ValGroup p) : (valGroupPair F hd).1 ≠ 0 :=
  (exists_T_ratio_of_valGroup F hd).choose_spec.choose_spec.2.2.1

lemma valGroupPair_snd_ne {d : ℝ} (hd : d ∈ ValGroup p) : (valGroupPair F hd).2 ≠ 0 :=
  (exists_T_ratio_of_valGroup F hd).choose_spec.choose_spec.2.2.2.1

lemma valGroupPair_val {d : ℝ} (hd : d ∈ ValGroup p) :
    νR (F.θ (valGroupPair F hd).1) - νR (F.θ (valGroupPair F hd).2) = d :=
  (exists_T_ratio_of_valGroup F hd).choose_spec.choose_spec.2.2.2.2

/-- The shift unit `T_d ∈ (H_{s, b})ˣ` for `d ∈ ValGroup p`. -/
def shiftUnit {d : ℝ} (hd : d ∈ ValGroup p) (s : ℤ) {b : ℕ} (hb : 1 ≤ b) : (H F s b)ˣ :=
  (isUnit_ofAH_T F s hb (valGroupPair_fst_mem F hd) (valGroupPair_fst_ne F hd)).unit *
  ((isUnit_ofAH_T F s hb (valGroupPair_snd_mem F hd) (valGroupPair_snd_ne F hd)).unit)⁻¹

lemma shiftUnit_mul_snd {d : ℝ} (hd : d ∈ ValGroup p) (s : ℤ) {b : ℕ} (hb : 1 ≤ b) :
    (shiftUnit F hd s hb : H F s b) * ofAH F s b (valGroupPair F hd).2 =
    ofAH F s b (valGroupPair F hd).1 := by
  let u₁ := (isUnit_ofAH_T F s hb (valGroupPair_fst_mem F hd) (valGroupPair_fst_ne F hd)).unit
  let u₂ := (isUnit_ofAH_T F s hb (valGroupPair_snd_mem F hd) (valGroupPair_snd_ne F hd)).unit
  have hu₁ : (u₁ : H F s b) = ofAH F s b (valGroupPair F hd).1 :=
    (isUnit_ofAH_T F s hb (valGroupPair_fst_mem F hd) (valGroupPair_fst_ne F hd)).unit_spec
  have hu₂ : (u₂ : H F s b) = ofAH F s b (valGroupPair F hd).2 :=
    (isUnit_ofAH_T F s hb (valGroupPair_snd_mem F hd) (valGroupPair_snd_ne F hd)).unit_spec
  change ((u₁ * u₂⁻¹ : (H F s b)ˣ) : H F s b) * ofAH F s b (valGroupPair F hd).2 =
    ofAH F s b (valGroupPair F hd).1
  rw [← hu₁, ← hu₂, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]

lemma evH_shiftUnit_ne {d : ℝ} (hd : d ∈ ValGroup p) (s : ℤ) {b : ℕ} (hb : 1 ≤ b) :
    evH F s hb (shiftUnit F hd s hb : H F s b) ≠ 0 :=
  ((shiftUnit F hd s hb).isUnit.map (evH F s hb)).ne_zero

lemma νR_evH_shiftUnit {d : ℝ} (hd : d ∈ ValGroup p) (s : ℤ) {b : ℕ} (hb : 1 ≤ b) :
    νR (evH F s hb (shiftUnit F hd s hb : H F s b)) = (p.val : ℝ) ^ s * d := by
  have h1 := congrArg (evH F s hb) (shiftUnit_mul_snd F hd s hb)
  rw [map_mul, evH_ofAH, evH_ofAH] at h1
  have h2 := congrArg νR h1
  rw [νR_mul (evH_shiftUnit_ne F hd s hb)
    (θZ_T_ne_zero F s (valGroupPair_snd_mem F hd) (valGroupPair_snd_ne F hd)),
    νR_θZ_T F s (valGroupPair_fst_mem F hd) (valGroupPair_fst_ne F hd),
    νR_θZ_T F s (valGroupPair_snd_mem F hd) (valGroupPair_snd_ne F hd)] at h2
  have hv := valGroupPair_val F hd
  calc νR (evH F s hb (shiftUnit F hd s hb : H F s b))
      = (p.val : ℝ) ^ s * νR (F.θ (valGroupPair F hd).1) -
        (p.val : ℝ) ^ s * νR (F.θ (valGroupPair F hd).2) := by linarith
    _ = (p.val : ℝ) ^ s * (νR (F.θ (valGroupPair F hd).1) -
        νR (F.θ (valGroupPair F hd).2)) := by ring
    _ = (p.val : ℝ) ^ s * d := by rw [hv]

/-- If `d ≤ d'` in `ValGroup p`, then `T_{d'} = t · T_d` for a single `t ∈ F.A`
(simultaneously at all slots `s` and thicknesses `b`). -/
lemma shiftUnit_of_le {d d' : ℝ} (hd : d ∈ ValGroup p) (hd' : d' ∈ ValGroup p) (hle : d ≤ d') :
    ∃ t : F.A, ∀ (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
      (shiftUnit F hd' s hb : H F s b) = ofAH F s b t * (shiftUnit F hd s hb : H F s b) := by
  let a := (valGroupPair F hd).1
  let b0 := (valGroupPair F hd).2
  let a' := (valGroupPair F hd').1
  let b0' := (valGroupPair F hd').2
  have ha : a ∈ F.T := valGroupPair_fst_mem F hd
  have hb0 : b0 ∈ F.T := valGroupPair_snd_mem F hd
  have ha' : a' ∈ F.T := valGroupPair_fst_mem F hd'
  have hb0' : b0' ∈ F.T := valGroupPair_snd_mem F hd'
  have hne1 : F.θ (a * b0') ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (mt (F.T_zero_of ha) (valGroupPair_fst_ne F hd))
      (mt (F.T_zero_of hb0') (valGroupPair_snd_ne F hd'))
  have hne2 : F.θ (a' * b0) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (mt (F.T_zero_of ha') (valGroupPair_fst_ne F hd'))
      (mt (F.T_zero_of hb0) (valGroupPair_snd_ne F hd))
  have hnorm : ‖F.θ (a' * b0)‖ ≤ ‖F.θ (a * b0')‖ := by
    rw [← νR_le_iff_norm_le hne1 hne2, map_mul, map_mul,
      νR_mul (mt (F.T_zero_of ha) (valGroupPair_fst_ne F hd))
        (mt (F.T_zero_of hb0') (valGroupPair_snd_ne F hd')),
      νR_mul (mt (F.T_zero_of ha') (valGroupPair_fst_ne F hd'))
        (mt (F.T_zero_of hb0) (valGroupPair_snd_ne F hd))]
    have hv := valGroupPair_val F hd
    have hv' := valGroupPair_val F hd'
    linarith
  obtain ⟨t, ht⟩ := F.T_dvd (F.T.mul_mem ha hb0') (F.T.mul_mem ha' hb0) hnorm
  refine ⟨t, fun s {b} hb => ?_⟩
  have hu_b0 : IsUnit (ofAH F s b b0) := isUnit_ofAH_T F s hb hb0 (valGroupPair_snd_ne F hd)
  have hu_b0' : IsUnit (ofAH F s b b0') := isUnit_ofAH_T F s hb hb0' (valGroupPair_snd_ne F hd')
  apply (hu_b0.mul hu_b0').mul_right_cancel
  have h1 := shiftUnit_mul_snd F hd' s hb
  have h2 := shiftUnit_mul_snd F hd s hb
  have htH : ofAH F s b a' * ofAH F s b b0 = ofAH F s b a * ofAH F s b b0' * ofAH F s b t := by
    rw [← map_mul, ← map_mul, ← map_mul, ht]
  calc (shiftUnit F hd' s hb : H F s b) * (ofAH F s b b0 * ofAH F s b b0')
      = ((shiftUnit F hd' s hb : H F s b) * ofAH F s b b0') * ofAH F s b b0 := by ring
    _ = ofAH F s b a' * ofAH F s b b0 := by rw [h1]
    _ = ofAH F s b a * ofAH F s b b0' * ofAH F s b t := htH
    _ = ((shiftUnit F hd s hb : H F s b) * ofAH F s b b0) * ofAH F s b b0' * ofAH F s b t := by
        rw [h2]
    _ = ofAH F s b t * (shiftUnit F hd s hb : H F s b) *
          (ofAH F s b b0 * ofAH F s b b0') := by ring

/-- Shifting by `d + x` equals `u · T_x · T_d` for a single unit `u ∈ F.Aˣ`. -/
lemma shiftUnit_add {d x : ℝ} (hd : d ∈ ValGroup p) (hx : x ∈ ValGroup p) :
    ∃ u : F.Aˣ, ∀ (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
      (shiftUnit F (valGroup_add hd hx) s hb : H F s b) =
      ofAH F s b (u : F.A) * (shiftUnit F hx s hb : H F s b) * (shiftUnit F hd s hb : H F s b) := by
  let a₁ := (valGroupPair F hd).1; let b₁ := (valGroupPair F hd).2
  let a₂ := (valGroupPair F hx).1; let b₂ := (valGroupPair F hx).2
  let a₃ := (valGroupPair F (valGroup_add hd hx)).1
  let b₃ := (valGroupPair F (valGroup_add hd hx)).2
  have hT1 : a₁ * a₂ * b₃ ∈ F.T :=
    F.T.mul_mem (F.T.mul_mem (valGroupPair_fst_mem F hd) (valGroupPair_fst_mem F hx))
      (valGroupPair_snd_mem F (valGroup_add hd hx))
  have hT2 : a₃ * b₁ * b₂ ∈ F.T :=
    F.T.mul_mem (F.T.mul_mem (valGroupPair_fst_mem F (valGroup_add hd hx)) (valGroupPair_snd_mem F hd))
      (valGroupPair_snd_mem F hx)
  have hne1 : F.θ (a₁ * a₂ * b₃) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero (mt (F.T_zero_of (valGroupPair_fst_mem F hd)) (valGroupPair_fst_ne F hd))
      (mt (F.T_zero_of (valGroupPair_fst_mem F hx)) (valGroupPair_fst_ne F hx)))
      (mt (F.T_zero_of (valGroupPair_snd_mem F (valGroup_add hd hx)))
        (valGroupPair_snd_ne F (valGroup_add hd hx)))
  have hne2 : F.θ (a₃ * b₁ * b₂) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero
      (mt (F.T_zero_of (valGroupPair_fst_mem F (valGroup_add hd hx)))
        (valGroupPair_fst_ne F (valGroup_add hd hx)))
      (mt (F.T_zero_of (valGroupPair_snd_mem F hd)) (valGroupPair_snd_ne F hd)))
      (mt (F.T_zero_of (valGroupPair_snd_mem F hx)) (valGroupPair_snd_ne F hx))
  have hval_eq : νR (F.θ (a₁ * a₂ * b₃)) = νR (F.θ (a₃ * b₁ * b₂)) := by
    rw [map_mul, map_mul, map_mul, map_mul,
      νR_mul (mul_ne_zero (mt (F.T_zero_of (valGroupPair_fst_mem F hd)) (valGroupPair_fst_ne F hd))
        (mt (F.T_zero_of (valGroupPair_fst_mem F hx)) (valGroupPair_fst_ne F hx)))
        (mt (F.T_zero_of (valGroupPair_snd_mem F (valGroup_add hd hx)))
          (valGroupPair_snd_ne F (valGroup_add hd hx))),
      νR_mul (mt (F.T_zero_of (valGroupPair_fst_mem F hd)) (valGroupPair_fst_ne F hd))
        (mt (F.T_zero_of (valGroupPair_fst_mem F hx)) (valGroupPair_fst_ne F hx)),
      νR_mul (mul_ne_zero
        (mt (F.T_zero_of (valGroupPair_fst_mem F (valGroup_add hd hx)))
          (valGroupPair_fst_ne F (valGroup_add hd hx)))
        (mt (F.T_zero_of (valGroupPair_snd_mem F hd)) (valGroupPair_snd_ne F hd)))
        (mt (F.T_zero_of (valGroupPair_snd_mem F hx)) (valGroupPair_snd_ne F hx)),
      νR_mul (mt (F.T_zero_of (valGroupPair_fst_mem F (valGroup_add hd hx)))
        (valGroupPair_fst_ne F (valGroup_add hd hx)))
        (mt (F.T_zero_of (valGroupPair_snd_mem F hd)) (valGroupPair_snd_ne F hd))]
    have hv1 := valGroupPair_val F hd
    have hv2 := valGroupPair_val F hx
    have hv3 := valGroupPair_val F (valGroup_add hd hx)
    linarith
  have hnorm_eq : ‖F.θ (a₃ * b₁ * b₂)‖ = ‖F.θ (a₁ * a₂ * b₃)‖ := by
    exact le_antisymm ((νR_le_iff_norm_le hne1 hne2).mp hval_eq.le)
      ((νR_le_iff_norm_le hne2 hne1).mp hval_eq.ge)
  obtain ⟨uA, huA⟩ := F.T_dvd hT1 hT2 hnorm_eq.le
  have huA_unit : IsUnit uA := by
    apply F.unit
    have h1 : ‖F.θ (a₁ * a₂ * b₃)‖ = ‖F.θ (a₁ * a₂ * b₃)‖ * ‖F.θ uA‖ := by
      rw [← norm_mul, ← map_mul, ← huA, hnorm_eq]
    have hpos : 0 < ‖F.θ (a₁ * a₂ * b₃)‖ := norm_pos_iff.mpr hne1
    nlinarith
  obtain ⟨u, hu⟩ := huA_unit
  refine ⟨u, fun s {b} hb => ?_⟩
  have hub₁ : IsUnit (ofAH F s b b₁) := isUnit_ofAH_T F s hb (valGroupPair_snd_mem F hd) (valGroupPair_snd_ne F hd)
  have hub₂ : IsUnit (ofAH F s b b₂) := isUnit_ofAH_T F s hb (valGroupPair_snd_mem F hx) (valGroupPair_snd_ne F hx)
  have hub₃ : IsUnit (ofAH F s b b₃) := isUnit_ofAH_T F s hb (valGroupPair_snd_mem F (valGroup_add hd hx))
    (valGroupPair_snd_ne F (valGroup_add hd hx))
  apply ((hub₁.mul hub₂).mul hub₃).mul_right_cancel
  have hs1 := shiftUnit_mul_snd F hd s hb
  have hs2 := shiftUnit_mul_snd F hx s hb
  have hs3 := shiftUnit_mul_snd F (valGroup_add hd hx) s hb
  have hEq : ofAH F s b a₃ * ofAH F s b b₁ * ofAH F s b b₂ =
      ofAH F s b a₁ * ofAH F s b a₂ * ofAH F s b b₃ * ofAH F s b (u : F.A) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hu, huA]
  calc (shiftUnit F (valGroup_add hd hx) s hb : H F s b) *
          (ofAH F s b b₁ * ofAH F s b b₂ * ofAH F s b b₃)
      = ((shiftUnit F (valGroup_add hd hx) s hb : H F s b) * ofAH F s b b₃) *
          ofAH F s b b₁ * ofAH F s b b₂ := by ring
    _ = ofAH F s b a₃ * ofAH F s b b₁ * ofAH F s b b₂ := by rw [hs3]
    _ = ofAH F s b a₁ * ofAH F s b a₂ * ofAH F s b b₃ * ofAH F s b (u : F.A) := hEq
    _ = ((shiftUnit F hd s hb : H F s b) * ofAH F s b b₁) *
          ((shiftUnit F hx s hb : H F s b) * ofAH F s b b₂) *
          ofAH F s b b₃ * ofAH F s b (u : F.A) := by rw [hs1, hs2]
    _ = ofAH F s b (u : F.A) * (shiftUnit F hx s hb : H F s b) *
          (shiftUnit F hd s hb : H F s b) *
          (ofAH F s b b₁ * ofAH F s b b₂ * ofAH F s b b₃) := by ring

/-- Shifted row evaluation `λ_s · (diag(T_d) c)` in `H_{s, b}`. -/
def evalRow {r : ℕ} (R : RowSpec F r) {d : Fin r → ℝ} (hd : ∀ k, d k ∈ ValGroup p)
    (c : Fin r → F.A) : H F R.slot R.thick :=
  ∑ k : Fin r, R.row k * (shiftUnit F (hd k) R.slot R.thick_pos : H F R.slot R.thick) *
    ofAH F R.slot R.thick (c k)

lemma evalRow_zero {r : ℕ} (R : RowSpec F r) {d : Fin r → ℝ} (hd : ∀ k, d k ∈ ValGroup p) :
    evalRow F R hd 0 = 0 := by
  simp [evalRow]

lemma evalRow_add {r : ℕ} (R : RowSpec F r) {d : Fin r → ℝ} (hd : ∀ k, d k ∈ ValGroup p)
    (c₁ c₂ : Fin r → F.A) :
    evalRow F R hd (c₁ + c₂) = evalRow F R hd c₁ + evalRow F R hd c₂ := by
  simp only [evalRow, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

lemma evalRow_smul {r : ℕ} (R : RowSpec F r) {d : Fin r → ℝ} (hd : ∀ k, d k ∈ ValGroup p)
    (a : F.A) (c : Fin r → F.A) :
    evalRow F R hd (a • c) = ofAH F R.slot R.thick a * evalRow F R hd c := by
  simp only [evalRow, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma redH_eq_zero_iff_dvd (s : ℤ) {b j : ℕ} (h : j ≤ b) (z : H F s b) :
    redH F s h z = 0 ↔ ofAH F s b (ξZ F s) ^ j ∣ z := by
  rw [redH_eq_zero_iff_exists_xi_pow F s h]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨mkH F s b w, ?_⟩
    rw [map_mul, map_pow]; rfl
  · rintro ⟨q, rfl⟩
    obtain ⟨w, rfl⟩ := mkH_surjective F s b q
    refine ⟨w, ?_⟩
    rw [map_mul, map_pow]; rfl

/-- The kernel submodule `K(st, d) ⊆ A^r` of columns annihilated by the first `st i` layers
of each row `i`. -/
def kerState {r : ℕ} (sys : PivotSystem F r) {d : Fin r → ℝ} (hd : ∀ k, d k ∈ ValGroup p)
    (st : sys.ι → ℕ) : Submodule F.A (Fin r → F.A) where
  carrier := {c | ∀ i : sys.ι,
    ofAH F (sys.rows i).slot (sys.rows i).thick (ξZ F (sys.rows i).slot) ^ (st i) ∣
      evalRow F (sys.rows i) hd c}
  zero_mem' := fun i => by rw [evalRow_zero]; exact dvd_zero _
  add_mem' := fun {c₁ c₂} h₁ h₂ i => by rw [evalRow_add]; exact dvd_add (h₁ i) (h₂ i)
  smul_mem' := fun a {c} hc i => by rw [evalRow_smul]; exact dvd_mul_of_dvd_right (hc i) _

lemma kerState_zero {r : ℕ} (sys : PivotSystem F r) {d : Fin r → ℝ} (hd : ∀ k, d k ∈ ValGroup p) :
    kerState F sys hd (fun _ => 0) = ⊤ := by
  ext c
  simp only [Submodule.mem_top, iff_true]
  intro i
  rw [pow_zero]
  exact one_dvd _

/-- The layer-`st i` semilinear map for row `i` on `kerState F sys hd st`. -/
def layerMap {r : ℕ} (sys : PivotSystem F r) {d : Fin r → ℝ} (hd : ∀ k, d k ∈ ValGroup p)
    (st : sys.ι → ℕ) (i : sys.ι) (hi : st i < (sys.rows i).order) :
    SemilinOn F r (sys.rows i).slot (kerState F sys hd st) where
  toFun c := layerEval F (sys.rows i).slot (lt_of_lt_of_le hi (sys.rows i).order_le)
    (evalRow F (sys.rows i) hd c)
  map_add' c₁ c₂ h₁ h₂ := by
    have hle : st i ≤ (sys.rows i).thick := (lt_of_lt_of_le hi (sys.rows i).order_le).le
    rw [evalRow_add, layerEval_add F (sys.rows i).slot _
      ((redH_eq_zero_iff_dvd F _ hle _).mpr (h₁ i))
      ((redH_eq_zero_iff_dvd F _ hle _).mpr (h₂ i))]
  map_smul' a c hc := by
    have hle : st i ≤ (sys.rows i).thick := (lt_of_lt_of_le hi (sys.rows i).order_le).le
    rw [evalRow_smul, layerEval_mul_ofA F (sys.rows i).slot _ a
      ((redH_eq_zero_iff_dvd F _ hle _).mpr (hc i))]

lemma layerMap_kerSubmod {r : ℕ} (sys : PivotSystem F r) {d : Fin r → ℝ}
    (hd : ∀ k, d k ∈ ValGroup p) (st : sys.ι → ℕ) (i : sys.ι)
    (hi : st i < (sys.rows i).order) :
    (layerMap F sys hd st i hi).kerSubmod = kerState F sys hd (Function.update st i (st i + 1)) := by
  ext c
  simp only [SemilinOn.mem_kerSubmod]
  have hlt : st i < (sys.rows i).thick := lt_of_lt_of_le hi (sys.rows i).order_le
  constructor
  · rintro ⟨hc, h0⟩ j
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, ← redH_eq_zero_iff_dvd F _ hlt]
      exact (layerEval_eq_zero_iff F (sys.rows j).slot hlt
        ((redH_eq_zero_iff_dvd F _ hlt.le _).mpr (hc j))).mp h0
    · rw [Function.update_of_ne hji]
      exact hc j
  · intro hc
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji
        have hsucc := hc j
        rw [Function.update_self] at hsucc
        exact (pow_dvd_pow _ (Nat.le_succ (st j))).trans hsucc
      · have hj := hc j
        rwa [Function.update_of_ne hji] at hj
    · have hsucc := hc i
      rw [Function.update_self] at hsucc
      have hpre : redH F (sys.rows i).slot hlt.le (evalRow F (sys.rows i) hd c) = 0 :=
        (redH_eq_zero_iff_dvd F _ hlt.le _).mpr ((pow_dvd_pow _ (Nat.le_succ (st i))).trans hsucc)
      exact (layerEval_eq_zero_iff F (sys.rows i).slot hlt hpre).mpr
        ((redH_eq_zero_iff_dvd F _ hlt _).mpr hsucc)

/-- Every new layer map is nonzero on the current kernel (`spectral-main.tex` L958–968). -/
lemma layerMap_ne_zero {r : ℕ} (sys : PivotSystem F r) {d : Fin r → ℝ}
    (hd : ∀ k, d k ∈ ValGroup p) (st : sys.ι → ℕ)
    (_hst : ∀ k, st k ≤ (sys.rows k).order) (i₀ : sys.ι) (hi₀ : st i₀ < (sys.rows i₀).order) :
    ∃ c ∈ kerState F sys hd st, (layerMap F sys hd st i₀ hi₀).toFun c ≠ 0 := by
  let S : Finset ℤ := Finset.univ.image (fun i : sys.ι => (sys.rows i).slot)
  let bMax : ℤ → ℕ := fun s =>
    max 1 ((Finset.univ.filter fun i : sys.ι => (sys.rows i).slot = s).sup fun i => (sys.rows i).thick)
  have hbMax_pos : ∀ s, 1 ≤ bMax s := fun s => le_max_left _ _
  have hbMax_ge : ∀ i : sys.ι, (sys.rows i).thick ≤ bMax (sys.rows i).slot := fun i => by
    have hmem : i ∈ Finset.univ.filter fun j : sys.ι => (sys.rows j).slot = (sys.rows i).slot :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    exact (Finset.le_sup (f := fun j => (sys.rows j).thick) hmem).trans (le_max_right _ _)
  -- At each slot `s ∈ S`, find a vector `v_s : Fin r → Ainvp F` giving `ξ_s^{st i₀}` on `i₀`
  -- and `0` on all other rows at slot `s`.
  have hslot_sol : ∀ s : S, ∃ v : Fin r → Ainvp F,
      ∀ (i : sys.ι), (sys.rows i).slot = s.1 →
        ∑ k : Fin r, (sys.rows i).row k *
            (shiftUnit F (hd k) (sys.rows i).slot (sys.rows i).thick_pos :
              H F (sys.rows i).slot (sys.rows i).thick) *
            mkH F (sys.rows i).slot (sys.rows i).thick (v k) =
        if i = i₀ then (ofAH F (sys.rows i).slot (sys.rows i).thick (ξZ F (sys.rows i).slot)) ^ (st i₀)
        else 0 := by
    intro ⟨s, hs⟩
    let α := {i : sys.ι // (sys.rows i).slot = s}
    have hlift_row : ∀ (i : α) (k : Fin r), ∃ x : Ainvp F,
        mkH F (sys.rows i.1).slot (sys.rows i.1).thick x =
        (sys.rows i.1).row k *
          (shiftUnit F (hd k) (sys.rows i.1).slot (sys.rows i.1).thick_pos :
            H F (sys.rows i.1).slot (sys.rows i.1).thick) := fun i k =>
      mkH_surjective F (sys.rows i.1).slot (sys.rows i.1).thick _
    let M : Matrix α (Fin r) (H F s (bMax s)) :=
      Matrix.of fun i k => mkH F s (bMax s) (hlift_row i k).choose
    have hM_ev : ∀ (i : α) (k : Fin r),
        evH F s (hbMax_pos s) (M i k) =
        evH F (sys.rows i.1).slot (sys.rows i.1).thick_pos ((sys.rows i.1).row k) *
        evH F s (hbMax_pos s) (shiftUnit F (hd k) s (hbMax_pos s) : H F s (bMax s)) := by
      intro ⟨i, hi⟩ k
      have h1 := congrArg (evH F (sys.rows i).slot (sys.rows i).thick_pos) (hlift_row ⟨i, hi⟩ k).choose_spec
      rw [evH_mkH, map_mul] at h1
      change θZInvp F s (hlift_row ⟨i, hi⟩ k).choose = _
      have hθ : ∀ x : Ainvp F, θZInvp F s x = θZInvp F (sys.rows i).slot x := fun x => by rw [hi]
      rw [hθ, h1]
      congr 1
      have hsu : ∀ (s₁ s₂ : ℤ) (h : s₁ = s₂) (hb₁ : 1 ≤ bMax s₁) (hb₂ : 1 ≤ bMax s₂),
          evH F s₁ hb₁ (shiftUnit F (hd k) s₁ hb₁ : H F s₁ (bMax s₁)) =
          evH F s₂ hb₂ (shiftUnit F (hd k) s₂ hb₂ : H F s₂ (bMax s₂)) := by
        rintro s₁ _ rfl hb₁ hb₂; rfl
      rw [hsu s (sys.rows i).slot hi.symm (hbMax_pos s) (hbMax_pos (sys.rows i).slot)]
      have h2 := congrArg (evH F (sys.rows i).slot (sys.rows i).thick_pos)
        (shiftUnit_mul_snd F (hd k) (sys.rows i).slot (sys.rows i).thick_pos)
      have h3 := congrArg (evH F (sys.rows i).slot (hbMax_pos (sys.rows i).slot))
        (shiftUnit_mul_snd F (hd k) (sys.rows i).slot (hbMax_pos (sys.rows i).slot))
      simp only [map_mul, evH_ofAH] at h2 h3
      exact mul_right_cancel₀
        (θZ_T_ne_zero F _ (valGroupPair_snd_mem F (hd k)) (valGroupPair_snd_ne F (hd k)))
        (h2.trans h3.symm)
    have hM_ind : LinearIndependent ℂ_[p] (fun (i : α) (k : Fin r) => evH F s (hbMax_pos s) (M i k)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum0 : ∑ i : α, c i • (fun k : Fin r =>
          evH F (sys.rows i.1).slot (sys.rows i.1).thick_pos ((sys.rows i.1).row k)) = 0 := by
        ext k
        have hck := congrFun hc k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hM_ev] at hck ⊢
        have hfac : ∑ i : α, c i * (evH F (sys.rows i.1).slot (sys.rows i.1).thick_pos
            ((sys.rows i.1).row k) * evH F s (hbMax_pos s) (shiftUnit F (hd k) s (hbMax_pos s))) =
            (∑ i : α, c i * evH F (sys.rows i.1).slot (sys.rows i.1).thick_pos
              ((sys.rows i.1).row k)) *
            evH F s (hbMax_pos s) (shiftUnit F (hd k) s (hbMax_pos s)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hfac] at hck
        exact (mul_eq_zero.mp hck).resolve_right (evH_shiftUnit_ne F (hd k) s (hbMax_pos s))
      exact Fintype.linearIndependent_iff.mp (sys.slot_indep s) c hsum0
    let target : α → H F s (bMax s) := fun i =>
      if i.1 = i₀ then (ofAH F s (bMax s) (ξZ F s)) ^ (st i₀) else 0
    obtain ⟨vH, hvH⟩ := exists_vec_H_of_eval_linIndep F s (hbMax_pos s) M hM_ind target
    have hlift_v : ∀ k : Fin r, ∃ x : Ainvp F, mkH F s (bMax s) x = vH k :=
      fun k => mkH_surjective F s (bMax s) (vH k)
    refine ⟨fun k => (hlift_v k).choose, fun i his => ?_⟩
    change (sys.rows i).slot = s at his
    have hle_i : (sys.rows i).thick ≤ bMax s := by rw [← his]; exact hbMax_ge i
    have hvi := congrArg (redH F s hle_i) (hvH ⟨i, his⟩)
    simp only [map_sum, map_mul, M, Matrix.of_apply, redH_mkH, target] at hvi
    have h_v_red : ∀ k : Fin r, redH F s hle_i (vH k) = mkH F s (sys.rows i).thick (hlift_v k).choose := by
      intro k
      have hv_k := (hlift_v k).choose_spec
      rw [← redH_mkH F s hle_i, hv_k]
    simp_rw [h_v_red] at hvi
    have h_target_red : redH F s hle_i (if i = i₀ then ofAH F s (bMax s) (ξZ F s) ^ st i₀ else 0) =
        if i = i₀ then ofAH F s (sys.rows i).thick (ξZ F s) ^ st i₀ else 0 := by
      by_cases hi : i = i₀
      · subst hi; simp [ofAH]
      · simp [hi]
    rw [h_target_red] at hvi
    cases his
    simpa only [(hlift_row ⟨i, rfl⟩ _).choose_spec] using hvi
  choose v_slot hv_slot using hslot_sol
  -- Combine `v_slot` across slots via CRT in `A[1/p]`, coordinate by coordinate.
  have hcrt : ∀ k : Fin r, ∃ x : Ainvp F, ∀ s : S, mkH F s.1 (bMax s.1) x = mkH F s.1 (bMax s.1) (v_slot s k) :=
    fun k => crt_H_surjective F S bMax (fun s => mkH F s.1 (bMax s.1) (v_slot s k))
  choose vA hvA using hcrt
  obtain ⟨m, c, hmc⟩ := exists_clear_p_vec F vA
  have hmc_eval : ∀ i : sys.ι,
      evalRow F (sys.rows i) hd c =
      ofAH F (sys.rows i).slot (sys.rows i).thick ((p.val : F.A) ^ m) *
        (if i = i₀ then
          (ofAH F (sys.rows i).slot (sys.rows i).thick (ξZ F (sys.rows i).slot)) ^ (st i₀)
        else 0) := by
    intro i
    let s : S := ⟨(sys.rows i).slot, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    have hspec := hv_slot s i rfl
    rw [← hspec, Finset.mul_sum]
    unfold evalRow
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ofAH F (sys.rows i).slot (sys.rows i).thick (c k) =
        ofAH F (sys.rows i).slot (sys.rows i).thick ((p.val : F.A) ^ m) *
        mkH F (sys.rows i).slot (sys.rows i).thick (v_slot s k) := by
      have hred_eq : mkH F (sys.rows i).slot (sys.rows i).thick (vA k) =
          mkH F (sys.rows i).slot (sys.rows i).thick (v_slot s k) := by
        have h1 : redH F (sys.rows i).slot (hbMax_ge i) (mkH F (sys.rows i).slot (bMax (sys.rows i).slot) (vA k)) =
            redH F (sys.rows i).slot (hbMax_ge i) (mkH F (sys.rows i).slot (bMax (sys.rows i).slot) (v_slot s k)) :=
          congrArg (redH F (sys.rows i).slot (hbMax_ge i)) (hvA k s)
        simpa only [redH_mkH] using h1
      rw [← hred_eq]
      have h1 := congrArg (mkH F (sys.rows i).slot (sys.rows i).thick) (hmc k)
      rw [map_mul] at h1
      exact h1.symm
    rw [hk]; ring
  refine ⟨c, ?_, ?_⟩
  · intro i
    rw [hmc_eval i]
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl]
      exact dvd_mul_left _ _
    · rw [ite_eq_right hi, mul_zero]
      exact dvd_zero _
  · change layerEval F (sys.rows i₀).slot (lt_of_lt_of_le hi₀ (sys.rows i₀).order_le)
      (evalRow F (sys.rows i₀) hd c) ≠ 0
    rw [hmc_eval i₀, ite_eq_left rfl]
    have harg : ofAH F (sys.rows i₀).slot (sys.rows i₀).thick ((p.val : F.A) ^ m) *
        (ofAH F (sys.rows i₀).slot (sys.rows i₀).thick (ξZ F (sys.rows i₀).slot)) ^ (st i₀) =
        mkH F (sys.rows i₀).slot (sys.rows i₀).thick
          ((toAinvp F (ξZ F (sys.rows i₀).slot)) ^ (st i₀) * toAinvp F ((p.val : F.A) ^ m)) := by
      simp only [ofAH, RingHom.comp_apply, map_mul, map_pow, mul_comm]
    rw [harg, layerEval_mk_xi_pow, θZInvp_toAinvp, map_pow, map_natCast]
    exact pow_ne_zero m (norm_pos_iff.mp (Fontaine.normP_pos p))

/-- Every state kernel `K(st, d)` (with `st ≤ order`) is a free `F.A`-module of rank `r`
(`lem:E1pivots`, freeness part). -/
theorem kerState_free {r : ℕ} (sys : PivotSystem F r) {d : Fin r → ℝ}
    (hd : ∀ k, d k ∈ ValGroup p) (st : sys.ι → ℕ)
    (hst : ∀ k, st k ≤ (sys.rows k).order) :
    Nonempty (Module.Basis (Fin r) F.A (kerState F sys hd st)) := by
  have hind : ∀ N : ℕ, ∀ st : sys.ι → ℕ, (∀ k, st k ≤ (sys.rows k).order) →
      (∑ k : sys.ι, st k) = N → Nonempty (Module.Basis (Fin r) F.A (kerState F sys hd st)) := by
    intro N
    induction N with
    | zero =>
      intro st _ hsum
      have hst0 : st = fun _ => 0 := by
        funext k
        have hle : st k ≤ ∑ j : sys.ι, st j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (st j)) (Finset.mem_univ k)
        omega
      rw [hst0, kerState_zero]
      exact ⟨(Pi.basisFun F.A (Fin r)).map (Submodule.topEquiv.symm)⟩
    | succ N ih =>
      intro st hst hsum
      have hex : ∃ i : sys.ι, 0 < st i := by
        by_contra hall
        push Not at hall
        have h0 : ∑ k : sys.ι, st k = 0 :=
          Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (hall k)
        omega
      obtain ⟨i, hi_pos⟩ := hex
      let st' : sys.ι → ℕ := Function.update st i (st i - 1)
      have hst'_le : ∀ k, st' k ≤ (sys.rows k).order := by
        intro k
        by_cases hk : k = i
        · subst hk; simp only [st', Function.update_self]; have := hst k; omega
        · simp only [st', Function.update_of_ne hk]; exact hst k
      have hst'_lt : st' i < (sys.rows i).order := by
        simp only [st', Function.update_self]; have := hst i; omega
      have hsum' : ∑ k : sys.ι, st' k = N := by
        have h1 : ∑ k : sys.ι, st k = st i + ∑ k ∈ Finset.univ.erase i, st k :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have h2 : ∑ k : sys.ι, st' k = st' i + ∑ k ∈ Finset.univ.erase i, st' k :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have hrest : ∑ k ∈ Finset.univ.erase i, st' k = ∑ k ∈ Finset.univ.erase i, st k :=
          Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
        rw [hrest] at h2
        have hsti : st' i = st i - 1 := Function.update_self i _ st
        omega
      obtain ⟨b'⟩ := ih st' hst'_le hsum'
      have hne := layerMap_ne_zero F sys hd st' hst'_le i hst'_lt
      obtain ⟨_, hb_ker⟩ := (layerMap F sys hd st' i hst'_lt).step_elimination b' hne
      have hupd : Function.update st' i (st' i + 1) = st := by
        funext k
        by_cases hk : k = i
        · subst hk; simp only [st', Function.update_self]; omega
        · simp only [st', Function.update_of_ne hk]
      rw [layerMap_kerSubmod, hupd] at hb_ker
      exact hb_ker
  exact hind (∑ k : sys.ι, st k) st hst rfl

/-- Weighted pivot sum along a list of row indices `L : List sys.ι` starting at state `st`. -/
def weightedPivotSumFrom {r : ℕ} (sys : PivotSystem F r) {d : Fin r → ℝ}
    (hd : ∀ k, d k ∈ ValGroup p) (st : sys.ι → ℕ) : List sys.ι → ℝ
  | [] => 0
  | i :: rest =>
    if h : st i < (sys.rows i).order then
      (p.val : ℝ) ^ (-(sys.rows i).slot) * (layerMap F sys hd st i h).pivotVal +
        weightedPivotSumFrom sys hd (Function.update st i (st i + 1)) rest
    else 0

/-- The `k`-th weighted pivot along a list `L : List sys.ι` starting at state `st`. -/
def weightedPivotAt {r : ℕ} (sys : PivotSystem F r) {d : Fin r → ℝ}
    (hd : ∀ k, d k ∈ ValGroup p) (st : sys.ι → ℕ) : List sys.ι → ℕ → ℝ
  | [], _ => 0
  | i :: _, 0 =>
    if h : st i < (sys.rows i).order then
      (p.val : ℝ) ^ (-(sys.rows i).slot) * (layerMap F sys hd st i h).pivotVal
    else 0
  | i :: rest, k + 1 =>
    if _ : st i < (sys.rows i).order then
      weightedPivotAt sys hd (Function.update st i (st i + 1)) rest k
    else 0

lemma weightedPivotSumFrom_eq_sum_at {r : ℕ} (sys : PivotSystem F r) {d : Fin r → ℝ}
    (hd : ∀ k, d k ∈ ValGroup p) (st : sys.ι → ℕ) (L : List sys.ι)
    (hL : ∀ i, st i + L.count i ≤ (sys.rows i).order) :
    weightedPivotSumFrom F sys hd st L =
      ∑ k ∈ Finset.range L.length, weightedPivotAt F sys hd st L k := by
  induction L generalizing st with
  | nil => simp [weightedPivotSumFrom]
  | cons i rest ih =>
    have hi : st i < (sys.rows i).order := by
      have := hL i; rw [List.count_cons_self] at this; omega
    have hrest : ∀ j, Function.update st i (st i + 1) j + rest.count j ≤ (sys.rows j).order := by
      intro j
      have := hL j
      by_cases hji : j = i
      · subst hji; rw [Function.update_self]; rw [List.count_cons_self] at this; omega
      · rw [Function.update_of_ne hji]; rw [List.count_cons_of_ne (Ne.symm hji)] at this; exact this
    rw [weightedPivotSumFrom, dite_eq_left hi, ih _ hrest, List.length_cons,
      Finset.sum_range_succ']
    simp only [weightedPivotAt, dite_eq_left hi, add_comm]

/-- Order independence of the weighted pivot sum (`lem:E1pivots`, `eq:E1swap`):
any permutation of a valid request list yields the exact same weighted pivot sum. -/
theorem weightedPivotSumFrom_perm_eq {r : ℕ} (sys : PivotSystem F r) {d : Fin r → ℝ}
    (hd : ∀ k, d k ∈ ValGroup p) {L₁ L₂ : List sys.ι} (hperm : L₁.Perm L₂)
    (st : sys.ι → ℕ) (hL : ∀ i, st i + L₁.count i ≤ (sys.rows i).order) :
    weightedPivotSumFrom F sys hd st L₁ = weightedPivotSumFrom F sys hd st L₂ := by
  induction hperm generalizing st with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
    have hx : st x < (sys.rows x).order := by
      have := hL x; rw [List.count_cons_self] at this; omega
    have hl : ∀ j, Function.update st x (st x + 1) j + l₁.count j ≤ (sys.rows j).order := by
      intro j
      have := hL j
      by_cases hjx : j = x
      · subst hjx; rw [Function.update_self]; rw [List.count_cons_self] at this; omega
      · rw [Function.update_of_ne hjx]; rw [List.count_cons_of_ne (Ne.symm hjx)] at this; exact this
    simp only [weightedPivotSumFrom, dite_eq_left hx]
    congr 1
    exact ih _ hl
  | @swap x y l =>
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hx : st x < (sys.rows x).order := by
        have := hL x
        rw [List.count_cons_of_ne (Ne.symm hxy), List.count_cons_self] at this; omega
      have hy : st y < (sys.rows y).order := by
        have := hL y
        rw [List.count_cons_self] at this; omega
      have hst_le : ∀ k, st k ≤ (sys.rows k).order := fun k => le_trans (Nat.le_add_right _ _) (hL k)
      have hy_after_x : Function.update st x (st x + 1) y < (sys.rows y).order := by
        rw [Function.update_of_ne (Ne.symm hxy)]; exact hy
      have hx_after_y : Function.update st y (st y + 1) x < (sys.rows x).order := by
        rw [Function.update_of_ne hxy]; exact hx
      have hupd_comm : Function.update (Function.update st y (st y + 1)) x (st x + 1) =
          Function.update (Function.update st x (st x + 1)) y (st y + 1) :=
        (Function.update_comm hxy (st x + 1) (st y + 1) st).symm
      simp only [weightedPivotSumFrom, dite_eq_left hx, dite_eq_left hy,
        dite_eq_left hy_after_x, dite_eq_left hx_after_y]
      rw [Function.update_of_ne hxy, Function.update_of_ne (Ne.symm hxy), hupd_comm,
        ← add_assoc, ← add_assoc]
      congr 1
      obtain ⟨b⟩ := kerState_free F sys hd st hst_le
      let φ₁ := layerMap F sys hd st y hy
      let φ₂ := layerMap F sys hd st x hx
      have hker1 : φ₁.kerSubmod = kerState F sys hd (Function.update st y (st y + 1)) :=
        layerMap_kerSubmod F sys hd st y hy
      have hker2 : φ₂.kerSubmod = kerState F sys hd (Function.update st x (st x + 1)) :=
        layerMap_kerSubmod F sys hd st x hx
      have h12 : ∃ c ∈ φ₁.kerSubmod, φ₂.toFun c ≠ 0 := by
        rw [hker1]
        have hst1 : ∀ k, Function.update st y (st y + 1) k ≤ (sys.rows k).order := by
          intro k; by_cases hk : k = y
          · subst hk; simp only [Function.update_self]; omega
          · rw [Function.update_of_ne hk]; exact hst_le k
        obtain ⟨c, hc, hne⟩ := layerMap_ne_zero F sys hd (Function.update st y (st y + 1)) hst1 x hx_after_y
        refine ⟨c, hc, ?_⟩
        simpa [φ₂, layerMap, Function.update_of_ne hxy] using hne
      have h21 : ∃ c ∈ φ₂.kerSubmod, φ₁.toFun c ≠ 0 := by
        rw [hker2]
        have hst2 : ∀ k, Function.update st x (st x + 1) k ≤ (sys.rows k).order := by
          intro k; by_cases hk : k = x
          · subst hk; simp only [Function.update_self]; omega
          · rw [Function.update_of_ne hk]; exact hst_le k
        obtain ⟨c, hc, hne⟩ := layerMap_ne_zero F sys hd (Function.update st x (st x + 1)) hst2 y hy_after_x
        refine ⟨c, hc, ?_⟩
        simpa [φ₁, layerMap, Function.update_of_ne (Ne.symm hxy)] using hne
      have hswap := SemilinOn.swap_sum_eq φ₁ φ₂ b h12 h21
      have hpiv12 : (φ₂.restrict φ₁.kerSubmod_le).pivotVal =
          (layerMap F sys hd (Function.update st y (st y + 1)) x hx_after_y).pivotVal := by
        unfold SemilinOn.pivotVal SemilinOn.maxNorm
        congr 3
        ext v
        simp only [Set.mem_image, SetLike.mem_coe, hker1]
        constructor <;> rintro ⟨c, hc, rfl⟩ <;>
          exact ⟨c, hc, by simp [φ₂, SemilinOn.restrict, layerMap, Function.update_of_ne hxy]⟩
      have hpiv21 : (φ₁.restrict φ₂.kerSubmod_le).pivotVal =
          (layerMap F sys hd (Function.update st x (st x + 1)) y hy_after_x).pivotVal := by
        unfold SemilinOn.pivotVal SemilinOn.maxNorm
        congr 3
        ext v
        simp only [Set.mem_image, SetLike.mem_coe, hker2]
        constructor <;> rintro ⟨c, hc, rfl⟩ <;>
          exact ⟨c, hc, by simp [φ₁, SemilinOn.restrict, layerMap, Function.update_of_ne (Ne.symm hxy)]⟩
      rw [hpiv12, hpiv21] at hswap
      exact hswap
  | @trans l₁ l₂ l₃ h12 _ ih1 ih2 =>
    have hL2 : ∀ i, st i + l₂.count i ≤ (sys.rows i).order := fun i => by
      rw [← h12.count_eq]; exact hL i
    exact (ih1 st hL).trans (ih2 st hL2)

/-- A canonical complete admissible request list for `sys`. -/
def PivotSystem.canonOrder {r : ℕ} (sys : PivotSystem F r) : List sys.ι :=
  Finset.univ.toList.flatMap fun i => List.replicate (sys.rows i).order i

lemma PivotSystem.canonOrder_count {r : ℕ} (sys : PivotSystem F r) (i : sys.ι) :
    sys.canonOrder.count i = (sys.rows i).order := by
  unfold PivotSystem.canonOrder
  rw [List.count_flatMap]
  have h1 : (Finset.univ.toList.map (List.count i ∘ fun j => List.replicate (sys.rows j).order j)).sum =
      ∑ j ∈ Finset.univ, (List.replicate (sys.rows j).order j).count i := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [h1, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [List.count_replicate]; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-! ### 3.5. Monotonicity, 1-Lipschitz continuity, and unique real-shift extension (`lem:E1pivots`) -/

/-- Weighted pivot value `p^{-s} · m_{s, st(i)}(d)` at a single step `(st, i)` for `d ∈ ValGroup^r`. -/
def stepPivotVal {r : ℕ} (sys : PivotSystem F r) {d : Fin r → ℝ}
    (hd : ∀ k, d k ∈ ValGroup p) (st : sys.ι → ℕ) (i : sys.ι)
    (hi : st i < (sys.rows i).order) : ℝ :=
  (p.val : ℝ) ^ (-(sys.rows i).slot) * (layerMap F sys hd st i hi).pivotVal

/-- Monotonicity of each individual pivot in the shifts `d ∈ ValGroup^r`
(`spectral-main.tex` L1013–1016). -/
lemma stepPivotVal_mono {r : ℕ} (sys : PivotSystem F r) {d d' : Fin r → ℝ}
    (hd : ∀ k, d k ∈ ValGroup p) (hd' : ∀ k, d' k ∈ ValGroup p)
    (hle : ∀ k, d k ≤ d' k) (st : sys.ι → ℕ) (hst : ∀ k, st k ≤ (sys.rows k).order)
    (i : sys.ι) (hi : st i < (sys.rows i).order) :
    stepPivotVal F sys hd st i hi ≤ stepPivotVal F sys hd' st i hi := by
  have hp_pos : (0 : ℝ) < (p.val : ℝ) ^ (-(sys.rows i).slot) :=
    zpow_pos (by exact_mod_cast p.prop.pos) _
  unfold stepPivotVal
  refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
  have ht_ex : ∀ k : Fin r, ∃ t : F.A, ∀ (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
      (shiftUnit F (hd' k) s hb : H F s b) = ofAH F s b t * (shiftUnit F (hd k) s hb : H F s b) :=
    fun k => shiftUnit_of_le F (hd k) (hd' k) (hle k)
  let t : Fin r → F.A := fun k => (ht_ex k).choose
  have ht : ∀ (k : Fin r) (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
      (shiftUnit F (hd' k) s hb : H F s b) = ofAH F s b (t k) * (shiftUnit F (hd k) s hb : H F s b) :=
    fun k s {b} hb => (ht_ex k).choose_spec s hb
  let Ψ : (Fin r → F.A) → (Fin r → F.A) := fun c k => t k * c k
  have heval_eq : ∀ (R : RowSpec F r) (c : Fin r → F.A),
      evalRow F R hd' c = evalRow F R hd (Ψ c) := by
    intro R c
    simp only [evalRow, Ψ, map_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ht k R.slot R.thick_pos]
    ring
  have hΨ_ker : ∀ c ∈ kerState F sys hd' st, Ψ c ∈ kerState F sys hd st := by
    intro c hc j
    rw [← heval_eq]
    exact hc j
  have hΨ_layer : ∀ c : Fin r → F.A,
      (layerMap F sys hd' st i hi).toFun c = (layerMap F sys hd st i hi).toFun (Ψ c) := by
    intro c
    simp only [layerMap, heval_eq]
  obtain ⟨b⟩ := kerState_free F sys hd st hst
  obtain ⟨b'⟩ := kerState_free F sys hd' st hst
  have hne := layerMap_ne_zero F sys hd st hst i hi
  have hne' := layerMap_ne_zero F sys hd' st hst i hi
  obtain ⟨⟨j₀, hj₀_ne, hj₀_le, _, hj₀_piv⟩, _⟩ := (layerMap F sys hd st i hi).step_elimination b hne
  obtain ⟨⟨i₀, hi₀_ne, _, _, hi₀_piv⟩, _⟩ := (layerMap F sys hd' st i hi).step_elimination b' hne'
  rw [hj₀_piv, hi₀_piv, νR_le_iff_norm_le hj₀_ne hi₀_ne, hΨ_layer]
  exact hj₀_le (Ψ (b' i₀)) (hΨ_ker _ (b' i₀).2)

/-- Uniform shift equivariance on `ValGroup^r`: shifting all coordinates by `x ∈ ValGroup p`
adds `x` to every individual weighted pivot (`spectral-main.tex` L1016–1018). -/
lemma stepPivotVal_add_const {r : ℕ} (sys : PivotSystem F r) {d : Fin r → ℝ}
    (hd : ∀ k, d k ∈ ValGroup p) {x : ℝ} (hx : x ∈ ValGroup p)
    (st : sys.ι → ℕ) (hst : ∀ k, st k ≤ (sys.rows k).order)
    (i : sys.ι) (hi : st i < (sys.rows i).order) :
    stepPivotVal F sys (fun k => valGroup_add (hd k) hx) st i hi =
      stepPivotVal F sys hd st i hi + x := by
  let hd' : ∀ k, (d k + x) ∈ ValGroup p := fun k => valGroup_add (hd k) hx
  have hu_ex : ∀ k : Fin r, ∃ u : F.Aˣ, ∀ (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
      (shiftUnit F (hd' k) s hb : H F s b) =
        ofAH F s b (u : F.A) * (shiftUnit F hx s hb : H F s b) * (shiftUnit F (hd k) s hb : H F s b) :=
    fun k => shiftUnit_add F (hd k) hx
  let u : Fin r → F.Aˣ := fun k => (hu_ex k).choose
  have hu : ∀ (k : Fin r) (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
      (shiftUnit F (hd' k) s hb : H F s b) =
        ofAH F s b (u k : F.A) * (shiftUnit F hx s hb : H F s b) *
          (shiftUnit F (hd k) s hb : H F s b) :=
    fun k s {b} hb => (hu_ex k).choose_spec s hb
  let U : (Fin r → F.A) → (Fin r → F.A) := fun c k => (u k : F.A) * c k
  let Uinv : (Fin r → F.A) → (Fin r → F.A) := fun c k => (((u k)⁻¹ : F.Aˣ) : F.A) * c k
  have hU_Uinv : ∀ c, U (Uinv c) = c := fun c => by
    funext k
    simp only [U, Uinv, ← mul_assoc]
    rw [Units.mul_inv, one_mul]
  have heval_U : ∀ (R : RowSpec F r) (c : Fin r → F.A),
      evalRow F R hd' c = (shiftUnit F hx R.slot R.thick_pos : H F R.slot R.thick) * evalRow F R hd (U c) := by
    intro R c
    simp only [evalRow, U, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hu k R.slot R.thick_pos]
    ring
  have hker_iff : ∀ c, c ∈ kerState F sys hd' st ↔ U c ∈ kerState F sys hd st := by
    intro c
    constructor <;> intro hc j
    · have h1 := hc j
      rw [heval_U] at h1
      let su := shiftUnit F hx (sys.rows j).slot (sys.rows j).thick_pos
      rcases h1 with ⟨w, hw⟩
      refine ⟨((su⁻¹ : (H F (sys.rows j).slot (sys.rows j).thick)ˣ) :
          H F (sys.rows j).slot (sys.rows j).thick) * w, ?_⟩
      apply su.isUnit.mul_left_cancel
      calc (su : H F (sys.rows j).slot (sys.rows j).thick) * evalRow F (sys.rows j) hd (U c)
          = ofAH F (sys.rows j).slot (sys.rows j).thick (ξZ F (sys.rows j).slot) ^ st j * w := hw
        _ = ((su : H F (sys.rows j).slot (sys.rows j).thick) *
              ((su⁻¹ : (H F (sys.rows j).slot (sys.rows j).thick)ˣ) :
                H F (sys.rows j).slot (sys.rows j).thick)) *
            (ofAH F (sys.rows j).slot (sys.rows j).thick (ξZ F (sys.rows j).slot) ^ st j * w) := by
            rw [Units.mul_inv, one_mul]
        _ = (su : H F (sys.rows j).slot (sys.rows j).thick) *
            (ofAH F (sys.rows j).slot (sys.rows j).thick (ξZ F (sys.rows j).slot) ^ st j *
              (((su⁻¹ : (H F (sys.rows j).slot (sys.rows j).thick)ˣ) :
                H F (sys.rows j).slot (sys.rows j).thick) * w)) := by ring
    · rw [heval_U]
      exact dvd_mul_of_dvd_right (hc j) _
  have hlayer_U : ∀ c ∈ kerState F sys hd' st,
      (layerMap F sys hd' st i hi).toFun c =
        evH F (sys.rows i).slot (sys.rows i).thick_pos
          (shiftUnit F hx (sys.rows i).slot (sys.rows i).thick_pos :
            H F (sys.rows i).slot (sys.rows i).thick) *
        (layerMap F sys hd st i hi).toFun (U c) := by
    intro c hc
    have hlt : st i < (sys.rows i).thick := lt_of_lt_of_le hi (sys.rows i).order_le
    have hpre : redH F (sys.rows i).slot hlt.le (evalRow F (sys.rows i) hd (U c)) = 0 :=
      (redH_eq_zero_iff_dvd F _ hlt.le _).mpr (((hker_iff c).mp hc) i)
    simp only [layerMap, heval_U]
    exact layerEval_mul_H F (sys.rows i).slot hlt _ hpre
  obtain ⟨b⟩ := kerState_free F sys hd st hst
  obtain ⟨b'⟩ := kerState_free F sys hd' st hst
  have hne := layerMap_ne_zero F sys hd st hst i hi
  have hne' := layerMap_ne_zero F sys hd' st hst i hi
  obtain ⟨⟨j₀, hj₀_ne, hj₀_le, _, hj₀_piv⟩, _⟩ := (layerMap F sys hd st i hi).step_elimination b hne
  obtain ⟨⟨i₀, hi₀_ne, hi₀_le, _, hi₀_piv⟩, _⟩ := (layerMap F sys hd' st i hi).step_elimination b' hne'
  set evx := evH F (sys.rows i).slot (sys.rows i).thick_pos
    (shiftUnit F hx (sys.rows i).slot (sys.rows i).thick_pos :
      H F (sys.rows i).slot (sys.rows i).thick)
  have hevx_ne : evx ≠ 0 := evH_shiftUnit_ne F hx (sys.rows i).slot (sys.rows i).thick_pos
  have hnorm_eq : ‖(layerMap F sys hd' st i hi).toFun (b' i₀)‖ =
      ‖evx‖ * ‖(layerMap F sys hd st i hi).toFun (b j₀)‖ := by
    apply le_antisymm
    · rw [hlayer_U (b' i₀) (b' i₀).2, norm_mul]
      exact mul_le_mul_of_nonneg_left (hj₀_le (U (b' i₀)) ((hker_iff _).mp (b' i₀).2)) (norm_nonneg _)
    · have hmem_inv : Uinv (b j₀) ∈ kerState F sys hd' st := by
        rw [hker_iff, hU_Uinv]; exact (b j₀).2
      have h1 := hi₀_le (Uinv (b j₀)) hmem_inv
      rwa [hlayer_U (Uinv (b j₀)) hmem_inv, hU_Uinv, norm_mul] at h1
  have hpiv_eq : (layerMap F sys hd' st i hi).pivotVal =
      (p.val : ℝ) ^ (sys.rows i).slot * x + (layerMap F sys hd st i hi).pivotVal := by
    rw [hi₀_piv, hj₀_piv]
    unfold νR
    rw [hnorm_eq, Real.log_mul (norm_ne_zero_iff.mpr hevx_ne) (norm_ne_zero_iff.mpr hj₀_ne), neg_add]
    have hν := νR_evH_shiftUnit F hx (sys.rows i).slot (sys.rows i).thick_pos
    unfold νR at hν
    linarith
  have hp_ne : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  unfold stepPivotVal
  rw [hpiv_eq, mul_add, ← mul_assoc, ← zpow_add₀ hp_ne, neg_add_cancel, zpow_zero, one_mul, add_comm]

lemma exists_valGroup_between (p : Nat.Primes) {a b : ℝ} (hab : a < b) :
    ∃ q ∈ ValGroup p, a < q ∧ q < b :=
  (valGroup_dense p).exists_between hab

/-- Unique continuous extension of a single weighted pivot `p^{-s} m_{s, st(i)}(d)` to all real
shifts `d : Fin r → ℝ` (`lem:E1pivots`, `spectral-main.tex` L1013–1020). -/
def realStepPivotVal {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (_hst : ∀ k, st k ≤ (sys.rows k).order) (i : sys.ι)
    (hi : st i < (sys.rows i).order) (d : Fin r → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (q : Fin r → ℝ) (hq : ∀ k, q k ∈ ValGroup p),
    (∀ k, q k ≤ d k) ∧ v = stepPivotVal F sys hq st i hi}

private lemma realStepPivotVal_set_nonempty {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (i : sys.ι) (hi : st i < (sys.rows i).order) (d : Fin r → ℝ) :
    {v : ℝ | ∃ (q : Fin r → ℝ) (hq : ∀ k, q k ∈ ValGroup p),
      (∀ k, q k ≤ d k) ∧ v = stepPivotVal F sys hq st i hi}.Nonempty := by
  have hex : ∀ k : Fin r, ∃ q ∈ ValGroup p, d k - 1 < q ∧ q < d k :=
    fun k => exists_valGroup_between p (by linarith)
  exact ⟨stepPivotVal F sys (fun k => (hex k).choose_spec.1) st i hi,
    fun k => (hex k).choose, fun k => (hex k).choose_spec.1,
    fun k => (hex k).choose_spec.2.2.le, rfl⟩

private lemma realStepPivotVal_set_bddAbove {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (hst : ∀ k, st k ≤ (sys.rows k).order) (i : sys.ι)
    (hi : st i < (sys.rows i).order) (d : Fin r → ℝ) :
    BddAbove {v : ℝ | ∃ (q : Fin r → ℝ) (hq : ∀ k, q k ∈ ValGroup p),
      (∀ k, q k ≤ d k) ∧ v = stepPivotVal F sys hq st i hi} := by
  have hex : ∀ k : Fin r, ∃ q ∈ ValGroup p, d k < q ∧ q < d k + 1 :=
    fun k => exists_valGroup_between p (by linarith)
  refine ⟨stepPivotVal F sys (fun k => (hex k).choose_spec.1) st i hi, ?_⟩
  rintro v ⟨q, hq, hqle, rfl⟩
  exact stepPivotVal_mono F sys hq (fun k => (hex k).choose_spec.1)
    (fun k => (hqle k).trans (hex k).choose_spec.2.1.le) st hst i hi

lemma realStepPivotVal_valGroup {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (hst : ∀ k, st k ≤ (sys.rows k).order) (i : sys.ι)
    (hi : st i < (sys.rows i).order) {d : Fin r → ℝ} (hd : ∀ k, d k ∈ ValGroup p) :
    realStepPivotVal F sys st hst i hi d = stepPivotVal F sys hd st i hi := by
  unfold realStepPivotVal
  apply le_antisymm
  · refine csSup_le (realStepPivotVal_set_nonempty F sys st i hi d) ?_
    rintro v ⟨q, hq, hqle, rfl⟩
    exact stepPivotVal_mono F sys hq hd hqle st hst i hi
  · exact le_csSup (realStepPivotVal_set_bddAbove F sys st hst i hi d) ⟨d, hd, fun _ => le_rfl, rfl⟩

lemma realStepPivotVal_mono {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (hst : ∀ k, st k ≤ (sys.rows k).order) (i : sys.ι)
    (hi : st i < (sys.rows i).order) {d d' : Fin r → ℝ} (hle : ∀ k, d k ≤ d' k) :
    realStepPivotVal F sys st hst i hi d ≤ realStepPivotVal F sys st hst i hi d' := by
  unfold realStepPivotVal
  refine csSup_le_csSup (realStepPivotVal_set_bddAbove F sys st hst i hi d')
    (realStepPivotVal_set_nonempty F sys st i hi d) ?_
  rintro v ⟨q, hq, hqle, rfl⟩
  exact ⟨q, hq, fun k => (hqle k).trans (hle k), rfl⟩

private lemma realStepPivotVal_add_valGroup {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (hst : ∀ k, st k ≤ (sys.rows k).order) (i : sys.ι)
    (hi : st i < (sys.rows i).order) (d : Fin r → ℝ) {x : ℝ} (hx : x ∈ ValGroup p) :
    realStepPivotVal F sys st hst i hi (fun k => d k + x) =
      realStepPivotVal F sys st hst i hi d + x := by
  apply le_antisymm
  · unfold realStepPivotVal
    refine csSup_le (realStepPivotVal_set_nonempty F sys st i hi (fun k => d k + x)) ?_
    rintro v ⟨q, hq, hqle, rfl⟩
    let q' : Fin r → ℝ := fun k => q k - x
    have hq' : ∀ k, q' k ∈ ValGroup p := fun k => valGroup_sub (hq k) hx
    have hq'_le : ∀ k, q' k ≤ d k := fun k => by dsimp [q']; linarith [hqle k]
    have hstep_eq : stepPivotVal F sys hq st i hi = stepPivotVal F sys hq' st i hi + x := by
      have h1 := stepPivotVal_add_const F sys hq' hx st hst i hi
      have hq_eq : (fun k => q' k + x) = q := by funext k; dsimp [q']; ring
      convert h1 using 1
      simp only [hq_eq]
    rw [hstep_eq]
    have hle_sup : stepPivotVal F sys hq' st i hi ≤
        sSup {v : ℝ | ∃ (q : Fin r → ℝ) (hq : ∀ k, q k ∈ ValGroup p),
          (∀ k, q k ≤ d k) ∧ v = stepPivotVal F sys hq st i hi} :=
      le_csSup (realStepPivotVal_set_bddAbove F sys st hst i hi d) ⟨q', hq', hq'_le, rfl⟩
    linarith
  · rw [← le_sub_iff_add_le]
    unfold realStepPivotVal
    refine csSup_le (realStepPivotVal_set_nonempty F sys st i hi d) ?_
    rintro v ⟨q, hq, hqle, rfl⟩
    rw [le_sub_iff_add_le]
    have hle_sup : stepPivotVal F sys (fun k => valGroup_add (hq k) hx) st i hi ≤
        sSup {v : ℝ | ∃ (q : Fin r → ℝ) (hq : ∀ k, q k ∈ ValGroup p),
          (∀ k, q k ≤ d k + x) ∧ v = stepPivotVal F sys hq st i hi} :=
      le_csSup (realStepPivotVal_set_bddAbove F sys st hst i hi (fun k => d k + x))
        ⟨fun k => q k + x, fun k => valGroup_add (hq k) hx, fun k => by linarith [hqle k], rfl⟩
    rwa [stepPivotVal_add_const F sys hq hx st hst i hi] at hle_sup

/-- Uniform shift equivariance for ALL real shifts `x : ℝ`. -/
lemma realStepPivotVal_add_const {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (hst : ∀ k, st k ≤ (sys.rows k).order) (i : sys.ι)
    (hi : st i < (sys.rows i).order) (d : Fin r → ℝ) (x : ℝ) :
    realStepPivotVal F sys st hst i hi (fun k => d k + x) =
      realStepPivotVal F sys st hst i hi d + x := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨x₁, hx₁, hx₁_lo, hx₁_hi⟩ := exists_valGroup_between p (show x - ε < x by linarith)
  obtain ⟨x₂, hx₂, hx₂_lo, hx₂_hi⟩ := exists_valGroup_between p (show x < x + ε by linarith)
  have hlo : realStepPivotVal F sys st hst i hi d + x₁ ≤
      realStepPivotVal F sys st hst i hi (fun k => d k + x) := by
    rw [← realStepPivotVal_add_valGroup F sys st hst i hi d hx₁]
    exact realStepPivotVal_mono F sys st hst i hi fun k => by linarith
  have hhi : realStepPivotVal F sys st hst i hi (fun k => d k + x) ≤
      realStepPivotVal F sys st hst i hi d + x₂ := by
    rw [← realStepPivotVal_add_valGroup F sys st hst i hi d hx₂]
    exact realStepPivotVal_mono F sys st hst i hi fun k => by linarith
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- Every individual weighted pivot is `1`-Lipschitz in the sup norm on `Fin r → ℝ`
(`lem:E1pivots`, `spectral-main.tex` L1018–1020). -/
theorem realStepPivotVal_lipschitz {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (hst : ∀ k, st k ≤ (sys.rows k).order) (i : sys.ι)
    (hi : st i < (sys.rows i).order) :
    LipschitzWith 1 (realStepPivotVal F sys st hst i hi) := by
  refine LipschitzWith.of_dist_le_mul fun d₁ d₂ => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have h12 : ∀ k, d₁ k ≤ d₂ k + dist d₁ d₂ := fun k => by
    have hk : |d₁ k - d₂ k| ≤ dist d₁ d₂ := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist d₁ d₂ k
    linarith [(abs_le.mp hk).2]
  have h21 : ∀ k, d₂ k ≤ d₁ k + dist d₁ d₂ := fun k => by
    have hk : |d₁ k - d₂ k| ≤ dist d₁ d₂ := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist d₁ d₂ k
    linarith [(abs_le.mp hk).1]
  have hu1 := (realStepPivotVal_mono F sys st hst i hi h12).trans_eq
    (realStepPivotVal_add_const F sys st hst i hi d₂ (dist d₁ d₂))
  have hu2 := (realStepPivotVal_mono F sys st hst i hi h21).trans_eq
    (realStepPivotVal_add_const F sys st hst i hi d₁ (dist d₁ d₂))
  constructor <;> linarith

theorem realStepPivotVal_continuous {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (hst : ∀ k, st k ≤ (sys.rows k).order) (i : sys.ι)
    (hi : st i < (sys.rows i).order) :
    Continuous (realStepPivotVal F sys st hst i hi) :=
  (realStepPivotVal_lipschitz F sys st hst i hi).continuous

/-- Uniqueness of the continuous extension from `ValGroup^r` to `ℝ^r`. -/
theorem realStepPivotVal_unique {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (hst : ∀ k, st k ≤ (sys.rows k).order) (i : sys.ι)
    (hi : st i < (sys.rows i).order) {g : (Fin r → ℝ) → ℝ}
    (hg_cont : Continuous g)
    (hg_eq : ∀ (d : Fin r → ℝ) (hd : ∀ k, d k ∈ ValGroup p),
      g d = stepPivotVal F sys hd st i hi) :
    g = realStepPivotVal F sys st hst i hi := by
  have hdense : Dense {d : Fin r → ℝ | ∀ k, d k ∈ ValGroup p} := by
    have hset : {d : Fin r → ℝ | ∀ k, d k ∈ ValGroup p} = Set.univ.pi (fun _ : Fin r => ValGroup p) := by
      ext d; simp
    rw [hset]
    exact dense_pi Set.univ fun _ _ => valGroup_dense p
  refine Continuous.ext_on hdense hg_cont (realStepPivotVal_continuous F sys st hst i hi) fun d hd => ?_
  rw [hg_eq d hd, realStepPivotVal_valGroup F sys st hst i hi hd]

/-- Real-shift weighted pivot sum along a list `L` starting from state `st`. -/
def realWeightedPivotSumFrom {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (L : List sys.ι) (d : Fin r → ℝ) : ℝ :=
  match L with
  | [] => 0
  | i :: rest =>
    if hst : ∀ k, st k ≤ (sys.rows k).order then
      if hi : st i < (sys.rows i).order then
        realStepPivotVal F sys st hst i hi d +
          realWeightedPivotSumFrom sys (Function.update st i (st i + 1)) rest d
      else 0
    else 0

lemma realWeightedPivotSumFrom_valGroup {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (L : List sys.ι) (hL : ∀ i, st i + L.count i ≤ (sys.rows i).order)
    {d : Fin r → ℝ} (hd : ∀ k, d k ∈ ValGroup p) :
    realWeightedPivotSumFrom F sys st L d = weightedPivotSumFrom F sys hd st L := by
  induction L generalizing st with
  | nil => rfl
  | cons i rest ih =>
    have hst : ∀ k, st k ≤ (sys.rows k).order := fun k => le_trans (Nat.le_add_right _ _) (hL k)
    have hi : st i < (sys.rows i).order := by
      have := hL i; rw [List.count_cons_self] at this; omega
    have hrest : ∀ j, Function.update st i (st i + 1) j + rest.count j ≤ (sys.rows j).order := by
      intro j
      have := hL j
      by_cases hji : j = i
      · subst hji; rw [Function.update_self]; rw [List.count_cons_self] at this; omega
      · rw [Function.update_of_ne hji]; rw [List.count_cons_of_ne (Ne.symm hji)] at this; exact this
    simp only [realWeightedPivotSumFrom, weightedPivotSumFrom, dite_eq_left hst, dite_eq_left hi]
    rw [realStepPivotVal_valGroup F sys st hst i hi hd, ih _ hrest]
    rfl

lemma realWeightedPivotSumFrom_continuous {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (L : List sys.ι) :
    Continuous (realWeightedPivotSumFrom F sys st L) := by
  induction L generalizing st with
  | nil => exact continuous_const
  | cons i rest ih =>
    have hfun : realWeightedPivotSumFrom F sys st (i :: rest) =
        fun d => if hst : ∀ k, st k ≤ (sys.rows k).order then
          if hi : st i < (sys.rows i).order then
            realStepPivotVal F sys st hst i hi d +
              realWeightedPivotSumFrom F sys (Function.update st i (st i + 1)) rest d
          else 0
        else 0 := rfl
    rw [hfun]
    by_cases hst : ∀ k, st k ≤ (sys.rows k).order
    · simp only [dite_eq_left hst]
      by_cases hi : st i < (sys.rows i).order
      · simp only [dite_eq_left hi]
        exact (realStepPivotVal_continuous F sys st hst i hi).add (ih _)
      · simp only [dite_eq_right hi]; exact continuous_const
    · simp only [dite_eq_right hst]; exact continuous_const

lemma realWeightedPivotSumFrom_mono {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (L : List sys.ι) {d d' : Fin r → ℝ} (hle : ∀ k, d k ≤ d' k) :
    realWeightedPivotSumFrom F sys st L d ≤ realWeightedPivotSumFrom F sys st L d' := by
  induction L generalizing st with
  | nil => exact le_rfl
  | cons i rest ih =>
    simp only [realWeightedPivotSumFrom]
    by_cases hst : ∀ k, st k ≤ (sys.rows k).order
    · simp only [dite_eq_left hst]
      by_cases hi : st i < (sys.rows i).order
      · simp only [dite_eq_left hi]
        exact add_le_add (realStepPivotVal_mono F sys st hst i hi hle) (ih _)
      · simp only [dite_eq_right hi]; exact le_rfl
    · simp only [dite_eq_right hst]; exact le_rfl

lemma realWeightedPivotSumFrom_add_const {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (L : List sys.ι) (hL : ∀ i, st i + L.count i ≤ (sys.rows i).order)
    (d : Fin r → ℝ) (x : ℝ) :
    realWeightedPivotSumFrom F sys st L (fun k => d k + x) =
      realWeightedPivotSumFrom F sys st L d + (L.length : ℝ) * x := by
  induction L generalizing st with
  | nil => simp [realWeightedPivotSumFrom]
  | cons i rest ih =>
    have hst : ∀ k, st k ≤ (sys.rows k).order := fun k => le_trans (Nat.le_add_right _ _) (hL k)
    have hi : st i < (sys.rows i).order := by
      have := hL i; rw [List.count_cons_self] at this; omega
    have hrest : ∀ j, Function.update st i (st i + 1) j + rest.count j ≤ (sys.rows j).order := by
      intro j
      have := hL j
      by_cases hji : j = i
      · subst hji; rw [Function.update_self]; rw [List.count_cons_self] at this; omega
      · rw [Function.update_of_ne hji]; rw [List.count_cons_of_ne (Ne.symm hji)] at this; exact this
    simp only [realWeightedPivotSumFrom, dite_eq_left hst, dite_eq_left hi]
    rw [realStepPivotVal_add_const F sys st hst i hi d x, ih _ hrest, List.length_cons]
    push_cast; ring

/-- Order independence of the real-shift weighted pivot sum (`lem:E1pivots`). -/
theorem realWeightedPivotSumFrom_perm_eq {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    {L₁ L₂ : List sys.ι} (hperm : L₁.Perm L₂)
    (hL₁ : ∀ i, st i + L₁.count i ≤ (sys.rows i).order) (d : Fin r → ℝ) :
    realWeightedPivotSumFrom F sys st L₁ d = realWeightedPivotSumFrom F sys st L₂ d := by
  have hL₂ : ∀ i, st i + L₂.count i ≤ (sys.rows i).order := fun i => by
    rw [← hperm.count_eq]; exact hL₁ i
  have hdense : Dense {q : Fin r → ℝ | ∀ k, q k ∈ ValGroup p} := by
    have hset : {q : Fin r → ℝ | ∀ k, q k ∈ ValGroup p} = Set.univ.pi (fun _ : Fin r => ValGroup p) := by
      ext q; simp
    rw [hset]
    exact dense_pi Set.univ fun _ _ => valGroup_dense p
  have hfun := Continuous.ext_on hdense (realWeightedPivotSumFrom_continuous F sys st L₁)
    (realWeightedPivotSumFrom_continuous F sys st L₂) fun q hq => by
      rw [realWeightedPivotSumFrom_valGroup F sys st L₁ hL₁ hq,
        realWeightedPivotSumFrom_valGroup F sys st L₂ hL₂ hq]
      exact weightedPivotSumFrom_perm_eq F sys hq hperm st hL₁
  exact congrFun hfun d

/-- Total weighted pivot sum `∑_{s, j} p^{-s} m_{s, j}(d)` of `sys` at real shifts `d : Fin r → ℝ`,
independent of the reading order (`lem:E1pivots`). -/
def realWeightedPivotSum {r : ℕ} (sys : PivotSystem F r) (d : Fin r → ℝ) : ℝ :=
  realWeightedPivotSumFrom F sys (fun _ => 0) sys.canonOrder d

theorem realWeightedPivotSum_eq_of_count {r : ℕ} (sys : PivotSystem F r)
    (L : List sys.ι) (hcount : ∀ i, L.count i = (sys.rows i).order) (d : Fin r → ℝ) :
    realWeightedPivotSumFrom F sys (fun _ => 0) L d = realWeightedPivotSum F sys d := by
  have hperm : L.Perm sys.canonOrder := List.perm_iff_count.mpr fun i => by
    rw [hcount i, PivotSystem.canonOrder_count F sys i]
  exact realWeightedPivotSumFrom_perm_eq F sys (fun _ => 0) hperm (fun i => by rw [zero_add, hcount i]) d

lemma realWeightedPivotSum_valGroup {r : ℕ} (sys : PivotSystem F r)
    {d : Fin r → ℝ} (hd : ∀ k, d k ∈ ValGroup p) :
    realWeightedPivotSum F sys d = weightedPivotSumFrom F sys hd (fun _ => 0) sys.canonOrder :=
  realWeightedPivotSumFrom_valGroup F sys (fun _ => 0) sys.canonOrder
    (fun i => by rw [zero_add, PivotSystem.canonOrder_count F sys i]) hd

lemma realWeightedPivotSum_continuous {r : ℕ} (sys : PivotSystem F r) :
    Continuous (realWeightedPivotSum F sys) :=
  realWeightedPivotSumFrom_continuous F sys (fun _ => 0) sys.canonOrder

lemma realWeightedPivotSum_mono {r : ℕ} (sys : PivotSystem F r) {d d' : Fin r → ℝ}
    (hle : ∀ k, d k ≤ d' k) :
    realWeightedPivotSum F sys d ≤ realWeightedPivotSum F sys d' :=
  realWeightedPivotSumFrom_mono F sys (fun _ => 0) sys.canonOrder hle

lemma realWeightedPivotSum_append {r : ℕ} (sys : PivotSystem F r) (st : sys.ι → ℕ)
    (L₁ L₂ : List sys.ι) (hL : ∀ i, st i + (L₁ ++ L₂).count i ≤ (sys.rows i).order)
    (d : Fin r → ℝ) :
    realWeightedPivotSumFrom F sys st (L₁ ++ L₂) d =
      realWeightedPivotSumFrom F sys st L₁ d +
      realWeightedPivotSumFrom F sys (fun i => st i + L₁.count i) L₂ d := by
  induction L₁ generalizing st with
  | nil =>
    simp [realWeightedPivotSumFrom]
  | cons a rest ih =>
    have hst : ∀ k, st k ≤ (sys.rows k).order := fun k => le_trans (Nat.le_add_right _ _) (hL k)
    have ha : st a < (sys.rows a).order := by
      have := hL a; rw [List.cons_append, List.count_cons_self] at this; omega
    have hrest : ∀ j, Function.update st a (st a + 1) j + (rest ++ L₂).count j ≤ (sys.rows j).order := by
      intro j
      have := hL j
      by_cases hja : j = a
      · subst hja; rw [Function.update_self]; rw [List.cons_append, List.count_cons_self] at this; omega
      · rw [Function.update_of_ne hja]; rw [List.cons_append, List.count_cons_of_ne (Ne.symm hja)] at this
        exact this
    have hfun_eq : (fun j => Function.update st a (st a + 1) j + rest.count j) =
        (fun j => st j + (a :: rest).count j) := by
      funext j
      by_cases hja : j = a
      · subst hja; rw [Function.update_self, List.count_cons_self]; omega
      · rw [Function.update_of_ne hja, List.count_cons_of_ne (Ne.symm hja)]
    simp only [List.cons_append, realWeightedPivotSumFrom, dite_eq_left hst, dite_eq_left ha]
    rw [ih _ hrest, hfun_eq, add_assoc]

/-! ### 3.6. Invariance, Unramified Vanishing, Scalar Input Identity, and Separating Slots -/

/-- Helper: if `ofAH (ξ_s^j)` divides `ofAH z` in `H_{s, b}` with `j ≤ b`, then `ξ_s^j ∣ z` in `F.A`. -/
lemma xiZ_pow_dvd_of_ofAH_dvd (s : ℤ) {b j : ℕ} (hjb : j ≤ b) {z : F.A}
    (hdvd : ofAH F s b (ξZ F s) ^ j ∣ ofAH F s b z) :
    (ξZ F s) ^ j ∣ z := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    have h1 : ofAH F s b (ξZ F s) ∣ ofAH F s b z :=
      (dvd_pow_self _ (Nat.succ_ne_zero j)).trans hdvd
    have hev : θZ F s z = 0 := by
      rcases h1 with ⟨w, hw⟩
      have h2 := congrArg (evH F s (by omega : 1 ≤ b)) hw
      rw [evH_ofAH, map_mul, evH_ofAH, θZ_ξZ_self, zero_mul] at h2
      exact h2
    have hξ : ξZ F s ∣ z := (θZ_eq_zero_iff F s z).mp hev
    rcases hξ with ⟨w, rfl⟩
    have hred : redH F s (by omega : j + 1 ≤ b) (ofAH F s b (ξZ F s * w)) = 0 :=
      (redH_eq_zero_iff_dvd F s (by omega : j + 1 ≤ b) _).mpr hdvd
    obtain ⟨q, hq⟩ := (redH_eq_zero_iff_exists_xi_pow F s (by omega : j + 1 ≤ b) _).mp hred
    have hstep_dvd : ofAH F s b (ξZ F s) ^ j ∣ ofAH F s b w := by
      -- Since `mkH s b (toAinvp (ξ_s * w)) = mkH s b (toAinvp ξ_s ^ (j + 1) * q)`,
      -- `toAinvp ξ_s ^ b ∣ toAinvp ξ_s * (toAinvp w - toAinvp ξ_s ^ j * q)` in `Ainvp F`.
      have hmk_eq : mkH F s b (toAinvp F (ξZ F s) * toAinvp F w) =
          mkH F s b (toAinvp F (ξZ F s) * (toAinvp F (ξZ F s) ^ j * q)) := by
        calc mkH F s b (toAinvp F (ξZ F s) * toAinvp F w)
            = ofAH F s b (ξZ F s * w) := by simp [ofAH]
          _ = mkH F s b (toAinvp F (ξZ F s) ^ (j + 1) * q) := hq
          _ = mkH F s b (toAinvp F (ξZ F s) * (toAinvp F (ξZ F s) ^ j * q)) := by
              rw [pow_succ', mul_assoc]
      have hdiff0 : mkH F s b (toAinvp F (ξZ F s) * (toAinvp F w - toAinvp F (ξZ F s) ^ j * q)) = 0 := by
        rw [mul_sub, map_sub, hmk_eq, sub_self]
      rw [mkH, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hdiff0
      rcases hdiff0 with ⟨r', hr'⟩
      have hξ_ne : toAinvp F (ξZ F s) ≠ 0 := fun h0 =>
        ξZ_ne_zero F s (toAinvp_injective F (by rwa [map_zero]))
      have hpow_split : toAinvp F (ξZ F s) ^ b = toAinvp F (ξZ F s) * toAinvp F (ξZ F s) ^ (b - 1) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
      rw [hpow_split, mul_assoc] at hr'
      have hsub := mul_left_cancel₀ hξ_ne hr'
      have hjb' : j ≤ b - 1 := by omega
      have hpow_dvd : toAinvp F (ξZ F s) ^ j ∣ toAinvp F w := by
        have h1 : toAinvp F w = toAinvp F (ξZ F s) ^ j * q + toAinvp F (ξZ F s) ^ (b - 1) * r' := by
          rw [← hsub]; ring
        rw [h1]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ hjb') _)
      rcases hpow_dvd with ⟨t', ht'⟩
      refine ⟨mkH F s b t', ?_⟩
      calc ofAH F s b w = mkH F s b (toAinvp F w) := rfl
        _ = mkH F s b (toAinvp F (ξZ F s) ^ j * t') := by rw [ht']
        _ = ofAH F s b (ξZ F s) ^ j * mkH F s b t' := by rw [map_mul, map_pow]; rfl
    rcases ih (by omega : j ≤ b) hstep_dvd with ⟨t, rfl⟩
    exact ⟨t, by rw [pow_succ', mul_assoc]⟩

/-- Helper: `shiftUnit` at shift `0` is the image of a unit of `F.A` simultaneously at all slots. -/
lemma shiftUnit_zero_eq_ofAH :
    ∃ u : F.Aˣ, ∀ (s : ℤ) {b : ℕ} (hb : 1 ≤ b),
      (shiftUnit F (valGroup_zero p) s hb : H F s b) = ofAH F s b (u : F.A) := by
  let a := (valGroupPair F (valGroup_zero p)).1
  let b0 := (valGroupPair F (valGroup_zero p)).2
  have ha : a ∈ F.T := valGroupPair_fst_mem F (valGroup_zero p)
  have hb0 : b0 ∈ F.T := valGroupPair_snd_mem F (valGroup_zero p)
  have ha_ne : F.θ a ≠ 0 := mt (F.T_zero_of ha) (valGroupPair_fst_ne F (valGroup_zero p))
  have hb0_ne : F.θ b0 ≠ 0 := mt (F.T_zero_of hb0) (valGroupPair_snd_ne F (valGroup_zero p))
  have hval : νR (F.θ a) = νR (F.θ b0) := by
    have := valGroupPair_val F (valGroup_zero p); linarith
  have hnorm : ‖F.θ a‖ = ‖F.θ b0‖ :=
    le_antisymm ((νR_le_iff_norm_le hb0_ne ha_ne).mp hval.ge)
      ((νR_le_iff_norm_le ha_ne hb0_ne).mp hval.le)
  obtain ⟨uA, huA⟩ := F.T_dvd hb0 ha hnorm.le
  have huA_unit : IsUnit uA := by
    apply F.unit
    have h1 : ‖F.θ b0‖ = ‖F.θ b0‖ * ‖F.θ uA‖ := by
      rw [← norm_mul, ← map_mul, ← huA, hnorm]
    have hpos : 0 < ‖F.θ b0‖ := norm_pos_iff.mpr hb0_ne
    nlinarith
  obtain ⟨u, hu⟩ := huA_unit
  refine ⟨u, fun s {b} hb => ?_⟩
  apply (isUnit_ofAH_T F s hb hb0 (valGroupPair_snd_ne F (valGroup_zero p))).mul_right_cancel
  rw [shiftUnit_mul_snd, ← map_mul, mul_comm (u : F.A), hu]
  change ofAH F s b a = ofAH F s b (b0 * uA)
  rw [huA]

/-- Primitive-representative invariance (`lem:E1pivots`, `spectral-main.tex` L1027–1028):
multiplying each row `i` by a unit of `H_{s_i, b_i}` of valuation zero leaves every weighted pivot
and the total weighted pivot sum unchanged for all real shifts `d`. -/
theorem realWeightedPivotSum_unit_row_rescale {r : ℕ}
    (sys₁ sys₂ : PivotSystem F r) (heq_ι : sys₁.ι = sys₂.ι)
    (hslot : ∀ i : sys₁.ι, (sys₂.rows (cast heq_ι i)).slot = (sys₁.rows i).slot)
    (hthick : ∀ i : sys₁.ι, (sys₂.rows (cast heq_ι i)).thick = (sys₁.rows i).thick)
    (horder : ∀ i : sys₁.ι, (sys₂.rows (cast heq_ι i)).order = (sys₁.rows i).order)
    (hscale : ∀ i : sys₁.ι, ∃ u : (H F (sys₁.rows i).slot (sys₁.rows i).thick)ˣ,
      ‖evH F (sys₁.rows i).slot (sys₁.rows i).thick_pos (u : H _ _ _)‖ = 1 ∧
      ∀ k : Fin r,
        (sys₂.rows (cast heq_ι i)).row k =
          cast (by rw [hslot i, hthick i]) ((u : H _ _ _) * (sys₁.rows i).row k))
    (d : Fin r → ℝ) :
    realWeightedPivotSum F sys₂ d = realWeightedPivotSum F sys₁ d := by
  -- Transport via `heq_ι` so both systems have the exact same index type `ι`.
  cases sys₁ with | @mk ι₁ f₁ d₁ rows₁ hind₁ =>
  cases sys₂ with | @mk ι₂ f₂ d₂ rows₂ hind₂ =>
  dsimp only at heq_ι
  subst heq_ι
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim d₁ d₂
  have hdense : Dense {q : Fin r → ℝ | ∀ k, q k ∈ ValGroup p} := by
    have hset : {q : Fin r → ℝ | ∀ k, q k ∈ ValGroup p} = Set.univ.pi (fun _ : Fin r => ValGroup p) := by
      ext q; simp
    rw [hset]
    exact dense_pi Set.univ fun _ _ => valGroup_dense p
  let S₁ : PivotSystem F r := @PivotSystem.mk p F r ι₁ f₁ d₁ rows₁ hind₁
  let S₂ : PivotSystem F r := @PivotSystem.mk p F r ι₁ f₁ d₁ rows₂ hind₂
  have hslot' : ∀ i : ι₁, (S₂.rows i).slot = (S₁.rows i).slot := hslot
  have hthick' : ∀ i : ι₁, (S₂.rows i).thick = (S₁.rows i).thick := hthick
  have horder' : ∀ i : ι₁, (S₂.rows i).order = (S₁.rows i).order := horder
  have hfun := Continuous.ext_on hdense (realWeightedPivotSum_continuous F S₂)
    (realWeightedPivotSum_continuous F S₁) fun q hq => by
      have hcount : ∀ i : ι₁, S₁.canonOrder.count i = (S₂.rows i).order := fun i => by
        rw [PivotSystem.canonOrder_count F S₁ i, ← horder' i]
      rw [← realWeightedPivotSum_eq_of_count F S₂ S₁.canonOrder hcount q,
        realWeightedPivotSumFrom_valGroup F S₂ (fun _ => 0) S₁.canonOrder
          (fun i => by rw [zero_add, hcount i]) hq,
        realWeightedPivotSum_valGroup F S₁ hq]
      -- Prove step-by-step equality on any list `L` from any state `st`
      have hrow_eq : ∀ (i : ι₁) (c : Fin r → F.A),
          ∃ u : (H F (S₁.rows i).slot (S₁.rows i).thick)ˣ,
            ‖evH F (S₁.rows i).slot (S₁.rows i).thick_pos (u : H _ _ _)‖ = 1 ∧
            evalRow F (S₂.rows i) hq c =
              cast (by rw [hslot' i, hthick' i]) ((u : H _ _ _) * evalRow F (S₁.rows i) hq c) := by
        intro i c
        obtain ⟨u, hunorm, huro⟩ := hscale i
        refine ⟨u, hunorm, ?_⟩
        have hs : (S₂.rows i).slot = (S₁.rows i).slot := hslot' i
        have hb : (S₂.rows i).thick = (S₁.rows i).thick := hthick' i
        -- Abstract over equal `s, b` to avoid `cast` inside `Finset.sum`
        have hgen : ∀ (s₁ s₂ : ℤ) (b₁ b₂ : ℕ) (hs' : s₂ = s₁) (hb' : b₂ = b₁)
            (h1 : 1 ≤ b₁) (h2 : 1 ≤ b₂)
            (r₁ : Fin r → H F s₁ b₁) (r₂ : Fin r → H F s₂ b₂)
            (u' : (H F s₁ b₁)ˣ),
            (∀ k, r₂ k = cast (by rw [hs', hb']) ((u' : H F s₁ b₁) * r₁ k)) →
            (∑ k : Fin r, r₂ k * (shiftUnit F (hq k) s₂ h2 : H F s₂ b₂) * ofAH F s₂ b₂ (c k)) =
            cast (by rw [hs', hb'])
              ((u' : H F s₁ b₁) * ∑ k : Fin r, r₁ k * (shiftUnit F (hq k) s₁ h1 : H F s₁ b₁) *
                ofAH F s₁ b₁ (c k)) := by
          rintro s₁ _ b₁ _ rfl rfl h1 h2 r₁ r₂ u' hr
          simp only [cast_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hr k]; simp only [cast_eq]; ring
        exact hgen (S₁.rows i).slot (S₂.rows i).slot (S₁.rows i).thick (S₂.rows i).thick
          hs hb (S₁.rows i).thick_pos (S₂.rows i).thick_pos (S₁.rows i).row (S₂.rows i).row u huro
      have hker_eq : ∀ st : ι₁ → ℕ, kerState F S₂ hq st = kerState F S₁ hq st := by
        intro st
        ext c
        simp only [kerState, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
        refine forall_congr' fun i => ?_
        obtain ⟨u, _, hrew⟩ := hrow_eq i c
        have hs : (S₂.rows i).slot = (S₁.rows i).slot := hslot' i
        have hb : (S₂.rows i).thick = (S₁.rows i).thick := hthick' i
        have hgen : ∀ (s₁ s₂ : ℤ) (b₁ b₂ : ℕ) (hs' : s₂ = s₁) (hb' : b₂ = b₁)
            (z₁ : H F s₁ b₁) (z₂ : H F s₂ b₂) (u' : (H F s₁ b₁)ˣ),
            z₂ = cast (by rw [hs', hb']) ((u' : H F s₁ b₁) * z₁) →
            (ofAH F s₂ b₂ (ξZ F s₂) ^ st i ∣ z₂ ↔ ofAH F s₁ b₁ (ξZ F s₁) ^ st i ∣ z₁) := by
          rintro s₁ _ b₁ _ rfl rfl z₁ z₂ u' rfl
          simp only [cast_eq]
          exact u'.isUnit.dvd_mul_left
        exact hgen _ _ _ _ hs hb _ _ u hrew
      have hstep_eq : ∀ (st : ι₁ → ℕ) (i : ι₁) (hi₁ : st i < (S₁.rows i).order)
          (hi₂ : st i < (S₂.rows i).order),
          (p.val : ℝ) ^ (-(S₂.rows i).slot) * (layerMap F S₂ hq st i hi₂).pivotVal =
          (p.val : ℝ) ^ (-(S₁.rows i).slot) * (layerMap F S₁ hq st i hi₁).pivotVal := by
        intro st i hi₁ hi₂
        have hs : (S₂.rows i).slot = (S₁.rows i).slot := hslot' i
        have hb : (S₂.rows i).thick = (S₁.rows i).thick := hthick' i
        congr 1
        · rw [hs]
        · unfold SemilinOn.pivotVal SemilinOn.maxNorm
          congr 3
          ext v
          simp only [Set.mem_image, SetLike.mem_coe, hker_eq st]
          have hnorm_c : ∀ c ∈ kerState F S₁ hq st,
              ‖(layerMap F S₂ hq st i hi₂).toFun c‖ = ‖(layerMap F S₁ hq st i hi₁).toFun c‖ := by
            intro c hc
            obtain ⟨u, hunorm, hrew⟩ := hrow_eq i c
            have hgen : ∀ (s₁ s₂ : ℤ) (b₁ b₂ : ℕ) (hs' : s₂ = s₁) (hb' : b₂ = b₁)
                (h1 : st i < b₁) (h2 : st i < b₂) (hb1 : 1 ≤ b₁)
                (z₁ : H F s₁ b₁) (z₂ : H F s₂ b₂) (u' : (H F s₁ b₁)ˣ),
                ‖evH F s₁ hb1 (u' : H F s₁ b₁)‖ = 1 →
                ofAH F s₁ b₁ (ξZ F s₁) ^ st i ∣ z₁ →
                z₂ = cast (by rw [hs', hb']) ((u' : H F s₁ b₁) * z₁) →
                ‖layerEval F s₂ h2 z₂‖ = ‖layerEval F s₁ h1 z₁‖ := by
              rintro _ s₂ _ b₂ rfl rfl h1 h2 hb1 z₁ z₂ u' hun hdvd rfl
              simp only [cast_eq]
              have hpre : redH F s₂ h1.le z₁ = 0 := (redH_eq_zero_iff_dvd F s₂ h1.le z₁).mpr hdvd
              rw [layerEval_mul_H F s₂ h1 (u' : H F s₂ b₂) hpre, norm_mul, hun, one_mul]
            exact hgen _ _ _ _ hs hb (lt_of_lt_of_le hi₁ (S₁.rows i).order_le)
              (lt_of_lt_of_le hi₂ (S₂.rows i).order_le) (S₁.rows i).thick_pos _ _ u hunorm (hc i) hrew
          constructor <;> rintro ⟨c, hc, rfl⟩ <;> exact ⟨c, hc, by rw [hnorm_c c hc]⟩
      have hlist : ∀ (L : List ι₁) (st : ι₁ → ℕ),
          (∀ i, st i + L.count i ≤ (S₁.rows i).order) →
          weightedPivotSumFrom F S₂ hq st L = weightedPivotSumFrom F S₁ hq st L := by
        intro L
        induction L with
        | nil => intro st _; rfl
        | cons i rest ih =>
          intro st hL
          have hi₁ : st i < (S₁.rows i).order := by
            have := hL i; rw [List.count_cons_self] at this; omega
          have hi₂ : st i < (S₂.rows i).order := by rw [horder' i]; exact hi₁
          have hrest : ∀ j, Function.update st i (st i + 1) j + rest.count j ≤ (S₁.rows j).order := by
            intro j
            have := hL j
            by_cases hji : j = i
            · subst hji; rw [Function.update_self]; rw [List.count_cons_self] at this; omega
            · rw [Function.update_of_ne hji]; rw [List.count_cons_of_ne (Ne.symm hji)] at this; exact this
          simp only [weightedPivotSumFrom, dite_eq_left hi₁, dite_eq_left hi₂]
          rw [hstep_eq st i hi₁ hi₂, ih _ hrest]
      exact hlist S₁.canonOrder (fun _ => 0) (fun i => by rw [zero_add, PivotSystem.canonOrder_count F S₁ i])
  exact congrFun hfun d

/-- Rank-2 flag completion change invariance (`lem:E1pivots`, `spectral-main.tex` L1030–1032):
replacing `β_v` by `±β_v + k α_v` transforms row `(R_0, R_1)` to `(R_0 + m R_1, u₀ R_1)`
with `u₀ ∈ F.Aˣ`, `m ∈ F.A`, leaving the total weighted pivot sum unchanged whenever `d 1 ≤ d 0`
(i.e. `w_v ≥ 0` for shifts `(x/2, -x/2)`). -/
theorem realWeightedPivotSum_rank2_completion_change
    (sys₁ sys₂ : PivotSystem F 2) (heq_ι : sys₁.ι = sys₂.ι)
    (hslot : ∀ i : sys₁.ι, (sys₂.rows (cast heq_ι i)).slot = (sys₁.rows i).slot)
    (hthick : ∀ i : sys₁.ι, (sys₂.rows (cast heq_ι i)).thick = (sys₁.rows i).thick)
    (horder : ∀ i : sys₁.ι, (sys₂.rows (cast heq_ι i)).order = (sys₁.rows i).order)
    (u₀ : F.Aˣ) (m : F.A)
    (hrow0 : ∀ i : sys₁.ι, (sys₂.rows (cast heq_ι i)).row 0 =
      cast (by rw [hslot i, hthick i])
        ((sys₁.rows i).row 0 + ofAH F (sys₁.rows i).slot (sys₁.rows i).thick m * (sys₁.rows i).row 1))
    (hrow1 : ∀ i : sys₁.ι, (sys₂.rows (cast heq_ι i)).row 1 =
      cast (by rw [hslot i, hthick i])
        (ofAH F (sys₁.rows i).slot (sys₁.rows i).thick (u₀ : F.A) * (sys₁.rows i).row 1))
    (d : Fin 2 → ℝ) (hd_le : d 1 ≤ d 0) :
    realWeightedPivotSum F sys₂ d = realWeightedPivotSum F sys₁ d := by
  cases sys₁ with | @mk ι₁ f₁ d₁ rows₁ hind₁ =>
  cases sys₂ with | @mk ι₂ f₂ d₂ rows₂ hind₂ =>
  dsimp only at heq_ι
  subst heq_ι
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim d₁ d₂
  let S₁ : PivotSystem F 2 := @PivotSystem.mk p F 2 ι₁ f₁ d₁ rows₁ hind₁
  let S₂ : PivotSystem F 2 := @PivotSystem.mk p F 2 ι₁ f₁ d₁ rows₂ hind₂
  have hslot' : ∀ i : ι₁, (S₂.rows i).slot = (S₁.rows i).slot := hslot
  have hthick' : ∀ i : ι₁, (S₂.rows i).thick = (S₁.rows i).thick := hthick
  have horder' : ∀ i : ι₁, (S₂.rows i).order = (S₁.rows i).order := horder
  -- First prove equality for every `q ∈ ValGroup^2` with `q 1 ≤ q 0`.
  have hval : ∀ (q : Fin 2 → ℝ) (hq : ∀ k, q k ∈ ValGroup p), q 1 ≤ q 0 →
      realWeightedPivotSum F S₂ q = realWeightedPivotSum F S₁ q := by
    intro q hq hq_le
    obtain ⟨t, ht⟩ := shiftUnit_of_le F (hq 1) (hq 0) hq_le
    let Φ : (Fin 2 → F.A) → (Fin 2 → F.A) := fun c =>
      ![c 0, (u₀ : F.A) * c 1 + m * t * c 0]
    let Φinv : (Fin 2 → F.A) → (Fin 2 → F.A) := fun c =>
      ![c 0, ((u₀⁻¹ : F.Aˣ) : F.A) * (c 1 - m * t * c 0)]
    have hΦ_inv : ∀ c, Φ (Φinv c) = c := by
      intro c; funext k; fin_cases k
      · rfl
      · simp only [Φ, Φinv, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hu : (u₀ : F.A) * ((u₀⁻¹ : F.Aˣ) : F.A) = 1 := Units.mul_inv u₀
        calc (u₀ : F.A) * (((u₀⁻¹ : F.Aˣ) : F.A) * (c 1 - m * t * c 0)) + m * t * c 0
            = ((u₀ : F.A) * ((u₀⁻¹ : F.Aˣ) : F.A)) * (c 1 - m * t * c 0) + m * t * c 0 := by ring
          _ = 1 * (c 1 - m * t * c 0) + m * t * c 0 := by rw [hu]
          _ = c 1 := by ring
    have hinv_Φ : ∀ c, Φinv (Φ c) = c := by
      intro c; funext k; fin_cases k
      · rfl
      · simp only [Φ, Φinv, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hu : ((u₀⁻¹ : F.Aˣ) : F.A) * (u₀ : F.A) = 1 := Units.inv_mul u₀
        calc ((u₀⁻¹ : F.Aˣ) : F.A) * ((u₀ : F.A) * c 1 + m * t * c 0 - m * t * c 0)
            = (((u₀⁻¹ : F.Aˣ) : F.A) * (u₀ : F.A)) * c 1 := by ring
          _ = 1 * c 1 := by rw [hu]
          _ = c 1 := one_mul _
    have heval : ∀ (i : ι₁) (c : Fin 2 → F.A),
        evalRow F (S₂.rows i) hq c =
          cast (by rw [hslot' i, hthick' i]) (evalRow F (S₁.rows i) hq (Φ c)) := by
      intro i c
      have hgen : ∀ (s₁ s₂ : ℤ) (b₁ b₂ : ℕ) (hs' : s₂ = s₁) (hb' : b₂ = b₁)
          (h1 : 1 ≤ b₁) (h2 : 1 ≤ b₂)
          (r₁ : Fin 2 → H F s₁ b₁) (r₂ : Fin 2 → H F s₂ b₂),
          r₂ 0 = cast (by rw [hs', hb']) (r₁ 0 + ofAH F s₁ b₁ m * r₁ 1) →
          r₂ 1 = cast (by rw [hs', hb']) (ofAH F s₁ b₁ (u₀ : F.A) * r₁ 1) →
          (∑ k : Fin 2, r₂ k * (shiftUnit F (hq k) s₂ h2 : H F s₂ b₂) * ofAH F s₂ b₂ (c k)) =
          cast (by rw [hs', hb'])
            (∑ k : Fin 2, r₁ k * (shiftUnit F (hq k) s₁ h1 : H F s₁ b₁) * ofAH F s₁ b₁ (Φ c k)) := by
        rintro s₁ _ b₁ _ rfl rfl h1 h2 r₁ r₂ hr0 hr1
        simp only [cast_eq, Fin.sum_univ_two, hr0, hr1, Φ, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_add, map_mul]
        rw [ht _ h1]
        ring
      exact hgen _ _ _ _ (hslot' i) (hthick' i) (S₁.rows i).thick_pos (S₂.rows i).thick_pos
        (S₁.rows i).row (S₂.rows i).row (hrow0 i) (hrow1 i)
    have hker : ∀ (st : ι₁ → ℕ) (c : Fin 2 → F.A),
        c ∈ kerState F S₂ hq st ↔ Φ c ∈ kerState F S₁ hq st := by
      intro st c
      simp only [kerState, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      refine forall_congr' fun i => ?_
      have hgen : ∀ (s₁ s₂ : ℤ) (b₁ b₂ : ℕ) (hs' : s₂ = s₁) (hb' : b₂ = b₁)
          (z₁ : H F s₁ b₁) (z₂ : H F s₂ b₂),
          z₂ = cast (by rw [hs', hb']) z₁ →
          (ofAH F s₂ b₂ (ξZ F s₂) ^ st i ∣ z₂ ↔ ofAH F s₁ b₁ (ξZ F s₁) ^ st i ∣ z₁) := by
        rintro s₁ _ b₁ _ rfl rfl z₁ z₂ rfl; rfl
      exact hgen _ _ _ _ (hslot' i) (hthick' i) _ _ (heval i c)
    have hlayer : ∀ (st : ι₁ → ℕ) (i : ι₁) (hi₁ : st i < (S₁.rows i).order)
        (hi₂ : st i < (S₂.rows i).order) (c : Fin 2 → F.A),
        (layerMap F S₂ hq st i hi₂).toFun c = (layerMap F S₁ hq st i hi₁).toFun (Φ c) := by
      intro st i hi₁ hi₂ c
      have hgen : ∀ (s₁ s₂ : ℤ) (b₁ b₂ : ℕ) (hs' : s₂ = s₁) (hb' : b₂ = b₁)
          (h1 : st i < b₁) (h2 : st i < b₂) (z₁ : H F s₁ b₁) (z₂ : H F s₂ b₂),
          z₂ = cast (by rw [hs', hb']) z₁ → layerEval F s₂ h2 z₂ = layerEval F s₁ h1 z₁ := by
        rintro s₁ _ b₁ _ rfl rfl h1 h2 z₁ z₂ rfl; rfl
      exact hgen _ _ _ _ (hslot' i) (hthick' i) (lt_of_lt_of_le hi₁ (S₁.rows i).order_le)
        (lt_of_lt_of_le hi₂ (S₂.rows i).order_le) _ _ (heval i c)
    have hstep : ∀ (st : ι₁ → ℕ) (i : ι₁) (hi₁ : st i < (S₁.rows i).order)
        (hi₂ : st i < (S₂.rows i).order),
        (p.val : ℝ) ^ (-(S₂.rows i).slot) * (layerMap F S₂ hq st i hi₂).pivotVal =
        (p.val : ℝ) ^ (-(S₁.rows i).slot) * (layerMap F S₁ hq st i hi₁).pivotVal := by
      intro st i hi₁ hi₂
      congr 1
      · rw [hslot' i]
      · unfold SemilinOn.pivotVal SemilinOn.maxNorm
        congr 3
        ext v
        simp only [Set.mem_image, SetLike.mem_coe]
        constructor
        · rintro ⟨c, hc, rfl⟩
          exact ⟨Φ c, (hker st c).mp hc, by rw [hlayer st i hi₁ hi₂ c]⟩
        · rintro ⟨c, hc, rfl⟩
          exact ⟨Φinv c, (hker st (Φinv c)).mpr (by rw [hΦ_inv]; exact hc),
            by rw [hlayer st i hi₁ hi₂, hΦ_inv]⟩
    have hcount : ∀ i : ι₁, S₁.canonOrder.count i = (S₂.rows i).order := fun i => by
      rw [PivotSystem.canonOrder_count F S₁ i, ← horder' i]
    rw [← realWeightedPivotSum_eq_of_count F S₂ S₁.canonOrder hcount q,
      realWeightedPivotSumFrom_valGroup F S₂ (fun _ => 0) S₁.canonOrder
        (fun i => by rw [zero_add, hcount i]) hq,
      realWeightedPivotSum_valGroup F S₁ hq]
    have hlist : ∀ (L : List ι₁) (st : ι₁ → ℕ),
        (∀ i, st i + L.count i ≤ (S₁.rows i).order) →
        weightedPivotSumFrom F S₂ hq st L = weightedPivotSumFrom F S₁ hq st L := by
      intro L
      induction L with
      | nil => intro st _; rfl
      | cons i rest ih =>
        intro st hL
        have hi₁ : st i < (S₁.rows i).order := by
          have := hL i; rw [List.count_cons_self] at this; omega
        have hi₂ : st i < (S₂.rows i).order := by rw [horder' i]; exact hi₁
        have hrest : ∀ j, Function.update st i (st i + 1) j + rest.count j ≤ (S₁.rows j).order := by
          intro j
          have := hL j
          by_cases hji : j = i
          · subst hji; rw [Function.update_self]; rw [List.count_cons_self] at this; omega
          · rw [Function.update_of_ne hji]; rw [List.count_cons_of_ne (Ne.symm hji)] at this; exact this
        simp only [weightedPivotSumFrom, dite_eq_left hi₁, dite_eq_left hi₂]
        rw [hstep st i hi₁ hi₂, ih _ hrest]
    exact hlist S₁.canonOrder (fun _ => 0) (fun i => by rw [zero_add, PivotSystem.canonOrder_count F S₁ i])
  -- Extend from `{q ∈ ValGroup^2 | q 1 ≤ q 0}` to `d` with `d 1 ≤ d 0` by continuity.
  apply eq_of_forall_dist_le
  intro ε hε
  have hc1 := Metric.continuous_iff.mp (realWeightedPivotSum_continuous F S₁) d (ε / 2) (by linarith)
  have hc2 := Metric.continuous_iff.mp (realWeightedPivotSum_continuous F S₂) d (ε / 2) (by linarith)
  obtain ⟨δ₁, hδ₁, h1⟩ := hc1
  obtain ⟨δ₂, hδ₂, h2⟩ := hc2
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  -- Pick `q ∈ ValGroup^2` with `q 1 ≤ q 0` and `dist q d < δ`.
  obtain ⟨q₁, hq₁_mem, hq₁_lo, hq₁_hi⟩ := exists_valGroup_between p (show d 1 - δ < d 1 by linarith)
  have hq0_ex : ∃ q₀ ∈ ValGroup p, q₁ ≤ q₀ ∧ |q₀ - d 0| < δ := by
    obtain ⟨q₀, hq₀_mem, hq₀_lo, hq₀_hi⟩ :=
      exists_valGroup_between p (show d 0 < d 0 + δ by linarith)
    exact ⟨q₀, hq₀_mem, by linarith, by rw [abs_lt]; constructor <;> linarith⟩
  obtain ⟨q₀, hq₀_mem, hq_le, hq₀_dist⟩ := hq0_ex
  let q : Fin 2 → ℝ := ![q₀, q₁]
  have hq_mem : ∀ k, q k ∈ ValGroup p := fun k => by fin_cases k <;> assumption
  have hq_dist : dist q d < δ := by
    rw [dist_pi_lt_iff hδ]
    intro k; fin_cases k
    · simpa [q, Real.dist_eq] using hq₀_dist
    · change dist q₁ (d 1) < δ
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have heq_q := hval q hq_mem hq_le
  have hd1 := h1 q (lt_of_lt_of_le hq_dist (min_le_left _ _))
  have hd2 := h2 q (lt_of_lt_of_le hq_dist (min_le_right _ _))
  rw [dist_comm] at hd2
  calc dist (realWeightedPivotSum F S₂ d) (realWeightedPivotSum F S₁ d)
      ≤ dist (realWeightedPivotSum F S₂ d) (realWeightedPivotSum F S₂ q) +
        dist (realWeightedPivotSum F S₂ q) (realWeightedPivotSum F S₁ d) := dist_triangle _ _ _
    _ = dist (realWeightedPivotSum F S₂ d) (realWeightedPivotSum F S₂ q) +
        dist (realWeightedPivotSum F S₁ q) (realWeightedPivotSum F S₁ d) := by rw [heq_q]
    _ ≤ ε / 2 + ε / 2 := add_le_add hd2.le hd1.le
    _ = ε := by ring

/-- Unramified single-slot vanishing (`lem:E1pivots`, `spectral-main.tex` L1036–1045):
a single row at slot `s` whose entries lie in `ofAH(F.A)` with a unit entry has every pivot equal
to `0` at shift `0`, so its total weighted pivot sum vanishes. -/
theorem unramified_single_slot_zero {r : ℕ} (s : ℤ) (a b : ℕ) (hb : 1 ≤ b) (hab : a ≤ b)
    (y : Fin r → F.A) (k₀ : Fin r) (hy₀ : IsUnit (y k₀)) :
    let R : RowSpec F r := {
      slot := s
      thick := b
      thick_pos := hb
      order := a
      order_le := hab
      row := fun k => ofAH F s b (y k)
    }
    let sys : PivotSystem F r := {
      ι := Unit
      rows := fun _ => R
      slot_indep := fun s' => by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rintro ⟨u, hu⟩
        have hck := congrFun hc k₀
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck
        have hsum : ∑ i : Subtype (fun _ : Unit => R.slot = s'), c i * evH F R.slot R.thick_pos (R.row k₀) =
            c ⟨u, hu⟩ * evH F R.slot R.thick_pos (R.row k₀) := by
          refine Finset.sum_eq_single (⟨u, hu⟩ : Subtype (fun _ : Unit => R.slot = s')) ?_ ?_
          · rintro ⟨⟨⟩, _⟩ _ hne; exact (hne rfl).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum] at hck
        have hne : evH F R.slot R.thick_pos (R.row k₀) ≠ 0 := by
          change evH F s hb (ofAH F s b (y k₀)) ≠ 0
          rw [evH_ofAH]
          exact (hy₀.map (θZ F s)).ne_zero
        exact (mul_eq_zero.mp hck).resolve_right hne
    }
    realWeightedPivotSum F sys 0 = 0 := by
  intro R sys
  obtain ⟨u₀, hu₀⟩ := shiftUnit_zero_eq_ofAH F
  let g : Fin r → F.A := fun k => (u₀ : F.A) * y k
  have hg₀ : IsUnit (g k₀) := u₀.isUnit.mul hy₀
  obtain ⟨ug₀, hug₀⟩ := hg₀
  have hd0 : ∀ k : Fin r, (0 : Fin r → ℝ) k ∈ ValGroup p := fun _ => valGroup_zero p
  have heval_g : ∀ c : Fin r → F.A, evalRow F R hd0 c = ofAH F s b (∑ k : Fin r, g k * c k) := by
    intro c
    simp only [evalRow, R, hu₀ s hb, map_sum, map_mul, g]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hstep_zero : ∀ (j : ℕ) (hj : j < a),
      stepPivotVal F sys hd0 (fun _ => j) () hj = 0 := by
    intro j hj
    unfold stepPivotVal
    suffices hpiv : (layerMap F sys hd0 (fun _ => j) () hj).pivotVal = 0 by
      rw [hpiv, mul_zero]
    have hst : ∀ k : Unit, (fun _ : Unit => j) k ≤ (sys.rows k).order := fun _ => hj.le
    obtain ⟨B⟩ := kerState_free F sys hd0 (fun _ => j) hst
    have hne := layerMap_ne_zero F sys hd0 (fun _ => j) hst () hj
    obtain ⟨⟨i₀, _, hi₀_le, hmax, _⟩, _⟩ :=
      (layerMap F sys hd0 (fun _ => j) () hj).step_elimination B hne
    have hmax_le : ‖(layerMap F sys hd0 (fun _ => j) () hj).toFun (B i₀)‖ ≤ 1 := by
      have hdvd : ofAH F s b (ξZ F s) ^ j ∣ ofAH F s b (∑ k : Fin r, g k * (B i₀ : Fin r → F.A) k) := by
        rw [← heval_g]; exact (B i₀).2 ()
      obtain ⟨w, hw⟩ := xiZ_pow_dvd_of_ofAH_dvd F s (lt_of_lt_of_le hj hab).le hdvd
      have harg : evalRow F R hd0 (B i₀) =
          mkH F s b (toAinvp F (ξZ F s) ^ j * toAinvp F w) := by
        rw [heval_g, hw]
        simp only [ofAH, RingHom.comp_apply, map_mul, map_pow]
      change ‖layerEval F s (lt_of_lt_of_le hj hab) (evalRow F R hd0 (B i₀))‖ ≤ 1
      rw [harg, layerEval_mk_xi_pow, θZInvp_toAinvp]
      exact norm_θZ_le F s w
    let c₀ : Fin r → F.A := fun k => if k = k₀ then (ξZ F s) ^ j * ((ug₀⁻¹ : F.Aˣ) : F.A) else 0
    have hsum_c₀ : ∑ k : Fin r, g k * c₀ k = (ξZ F s) ^ j := by
      rw [Finset.sum_eq_single k₀]
      · simp only [c₀, ite_true, ← hug₀]
        calc (ug₀ : F.A) * (ξZ F s ^ j * ((ug₀⁻¹ : F.Aˣ) : F.A))
            = ((ug₀ : F.A) * ((ug₀⁻¹ : F.Aˣ) : F.A)) * ξZ F s ^ j := by ring
          _ = 1 * ξZ F s ^ j := by rw [Units.mul_inv]
          _ = ξZ F s ^ j := one_mul _
      · intro k _ hk; simp [c₀, hk]
      · intro h; exact (h (Finset.mem_univ k₀)).elim
    have hc₀_mem : c₀ ∈ kerState F sys hd0 (fun _ => j) := by
      intro _
      rw [heval_g, hsum_c₀, map_pow]
    have hc₀_val : (layerMap F sys hd0 (fun _ => j) () hj).toFun c₀ = 1 := by
      change layerEval F s (lt_of_lt_of_le hj hab) (evalRow F R hd0 c₀) = 1
      have harg : evalRow F R hd0 c₀ = mkH F s b (toAinvp F (ξZ F s) ^ j * toAinvp F 1) := by
        rw [heval_g, hsum_c₀, map_one, mul_one]; simp only [ofAH, RingHom.comp_apply, map_pow]
      rw [harg, layerEval_mk_xi_pow, θZInvp_toAinvp, map_one]
    have hmax_ge : 1 ≤ ‖(layerMap F sys hd0 (fun _ => j) () hj).toFun (B i₀)‖ := by
      have h1 := hi₀_le c₀ hc₀_mem
      rwa [hc₀_val, norm_one] at h1
    have hmax_eq : (layerMap F sys hd0 (fun _ => j) () hj).maxNorm = 1 :=
      hmax.trans (le_antisymm hmax_le hmax_ge)
    rw [SemilinOn.pivotVal, hmax_eq, Real.log_one, neg_zero]
  rw [realWeightedPivotSum_valGroup F sys hd0]
  have hrep : sys.canonOrder = List.replicate a () := by
    apply List.eq_replicate_iff.mpr
    refine ⟨?_, fun x _ => rfl⟩
    have hc := PivotSystem.canonOrder_count F sys ()
    have hlen : sys.canonOrder.length = sys.canonOrder.count () := by
      induction sys.canonOrder with
      | nil => simp
      | cons x xs ih =>
        have hx : x = () := rfl
        rw [hx, List.length_cons, List.count_cons_self, ih]
    rw [hlen, hc]
  rw [hrep]
  have hsum_rep : ∀ (n m : ℕ), n + m ≤ a →
      weightedPivotSumFrom F sys hd0 (fun _ => n) (List.replicate m ()) = 0 := by
    intro n m
    induction m generalizing n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hnm
      have hn : n < (sys.rows ()).order := by change n < a; omega
      simp only [List.replicate_succ, weightedPivotSumFrom, dite_eq_left hn]
      have hupd : Function.update (fun _ : Unit => n) () (n + 1) = fun _ => n + 1 := by
        funext ⟨⟩; simp
      rw [hupd, ih (n + 1) (by omega), add_zero]
      exact hstep_zero n hn
  exact hsum_rep 0 a (by omega)

/-- Unramified large-prime vanishing (`lem:E1pivots`, `spectral-main.tex` L1036–1045):
for a finite Galois field `E/ℚ` unramified at `p` (`‖discr E‖ = 1`), any primitive row `y : Fin r → 𝒪_E`
(having an entry of norm `1` under `σ : E →+* ℂ_[p]`) lifted algebraically to `H_{s, b}` at a single
slot `s` with shift `0` has total weighted pivot sum `0`. -/
theorem unramified_galois_single_slot_zero {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (hdiscr : ‖(NumberField.discr E : ℂ_[p])‖ = 1) (σ : E →+* ℂ_[p])
    {r : ℕ} (s : ℤ) (a b : ℕ) (hb : 1 ≤ b) (hab : a ≤ b)
    (y : Fin r → NumberField.RingOfIntegers E) (k₀ : Fin r) (hprim : ‖σ (y k₀)‖ = 1) :
    let R : RowSpec F r := {
      slot := s
      thick := b
      thick_pos := hb
      order := a
      order_le := hab
      row := fun k => algebraicLiftH F s hb σ (y k)
    }
    let sys : PivotSystem F r := {
      ι := Unit
      rows := fun _ => R
      slot_indep := fun s' => by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rintro ⟨u, hu⟩
        have hck := congrFun hc k₀
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck
        have hsum : ∑ i : Subtype (fun _ : Unit => R.slot = s'), c i * evH F R.slot R.thick_pos (R.row k₀) =
            c ⟨u, hu⟩ * evH F R.slot R.thick_pos (R.row k₀) := by
          refine Finset.sum_eq_single (⟨u, hu⟩ : Subtype (fun _ : Unit => R.slot = s')) ?_ ?_
          · rintro ⟨⟨⟩, _⟩ _ hne; exact (hne rfl).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum] at hck
        have hne : evH F R.slot R.thick_pos (R.row k₀) ≠ 0 := by
          change evH F s hb (algebraicLiftH F s hb σ (y k₀)) ≠ 0
          rw [algebraicLiftH_ev]
          exact norm_ne_zero_iff.mp (by rw [hprim]; norm_num)
        exact (mul_eq_zero.mp hck).resolve_right hne
    }
    realWeightedPivotSum F sys 0 = 0 := by
  intro R sys
  have hmem : ∀ k : Fin r, ∃ a_k : F.A, ofAH F s b a_k = algebraicLiftH F s hb σ (y k) :=
    fun k => unramified_algebraicLiftH_mem_ofAH F hdiscr s hb σ (y k)
  let yA : Fin r → F.A := fun k => (hmem k).choose
  have hyA : ∀ k, ofAH F s b (yA k) = algebraicLiftH F s hb σ (y k) := fun k => (hmem k).choose_spec
  have hyA₀_unit : IsUnit (yA k₀) := by
    have hθ : ‖F.θ (frobZ F s (yA k₀))‖ = 1 := by
      change ‖θZ F s (yA k₀)‖ = 1
      rw [← evH_ofAH F s hb, hyA k₀, algebraicLiftH_ev]
      exact hprim
    have hfunit : IsUnit (frobZ F s (yA k₀)) := F.unit hθ
    rcases hfunit with ⟨u, hu⟩
    have h1 : yA k₀ = (frobZ F s).symm (u : F.A) := by
      rw [hu, RingEquiv.symm_apply_apply]
    rw [h1]
    exact u.isUnit.map (frobZ F s).symm.toRingHom
  let R' : RowSpec F r := {
    slot := s
    thick := b
    thick_pos := hb
    order := a
    order_le := hab
    row := fun k => ofAH F s b (yA k)
  }
  let sys' : PivotSystem F r := {
    ι := Unit
    rows := fun _ => R'
    slot_indep := fun s' => by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rintro ⟨u, hu⟩
      have hck := congrFun hc k₀
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck
      have hsum : ∑ i : Subtype (fun _ : Unit => R'.slot = s'), c i * evH F R'.slot R'.thick_pos (R'.row k₀) =
          c ⟨u, hu⟩ * evH F R'.slot R'.thick_pos (R'.row k₀) := by
        refine Finset.sum_eq_single (⟨u, hu⟩ : Subtype (fun _ : Unit => R'.slot = s')) ?_ ?_
        · rintro ⟨⟨⟩, _⟩ _ hne; exact (hne rfl).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum] at hck
      have hne : evH F R'.slot R'.thick_pos (R'.row k₀) ≠ 0 := by
        change evH F s hb (ofAH F s b (yA k₀)) ≠ 0
        rw [evH_ofAH]
        exact (hyA₀_unit.map (θZ F s)).ne_zero
      exact (mul_eq_zero.mp hck).resolve_right hne
  }
  have hmain : realWeightedPivotSum F sys' 0 = 0 :=
    unramified_single_slot_zero F s a b hb hab yA k₀ hyA₀_unit
  have hEq := realWeightedPivotSum_unit_row_rescale F sys' sys rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => ⟨1, by simp, fun k => by simp only [Units.val_one, one_mul, cast_eq]; exact (hyA k).symm⟩) 0
  exact hEq.trans hmain

/-! #### Scalar input identity (`spectral-main.tex` L1054–1066) -/

/-- Helper: distinct `ξ_s` are mutually prime in `F.A` in the sense that divisibility by a finite
family of powers `ξ_t^{e_t}` is equivalent to divisibility by their product. -/
lemma prod_xiZ_pow_dvd_iff {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (slot : ι → ℤ) (hinj : Set.InjOn slot (S : Set ι)) (e : ι → ℕ) (z : F.A) :
    (∀ i ∈ S, (ξZ F (slot i)) ^ (e i) ∣ z) ↔ (∏ i ∈ S, (ξZ F (slot i)) ^ (e i)) ∣ z := by
  constructor
  · intro hall
    induction S using Finset.induction_on generalizing z with
    | empty => simp
    | @insert a S' ha ih =>
      rw [Finset.prod_insert ha]
      have ha_dvd : (ξZ F (slot a)) ^ (e a) ∣ z := hall a (Finset.mem_insert_self a S')
      rcases ha_dvd with ⟨w, rfl⟩
      have hS'_dvd : ∀ i ∈ S', (ξZ F (slot i)) ^ (e i) ∣ w := by
        intro i hi
        have hia : slot i ≠ slot a := fun heq =>
          ha ((hinj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a S') heq) ▸ hi)
        have hmul_dvd : (ξZ F (slot i)) ^ (e i) ∣ (ξZ F (slot a)) ^ (e a) * w :=
          hall i (Finset.mem_insert_of_mem hi)
        -- Induct on `e i` using `θZ F (slot i) (ξZ F (slot a)) ≠ 0`.
        have hcancel : ∀ n : ℕ, ∀ w' : F.A,
            (ξZ F (slot i)) ^ n ∣ (ξZ F (slot a)) ^ (e a) * w' → (ξZ F (slot i)) ^ n ∣ w' := by
          intro n
          induction n with
          | zero => intro _ _; simp
          | succ n ihn =>
            intro w' hdvd'
            have h1 : ξZ F (slot i) ∣ (ξZ F (slot a)) ^ (e a) * w' :=
              (dvd_pow_self _ (Nat.succ_ne_zero n)).trans hdvd'
            have hθ0 : θZ F (slot i) ((ξZ F (slot a)) ^ (e a) * w') = 0 := by
              rcases h1 with ⟨q, hq⟩; rw [hq, map_mul, θZ_ξZ_self, zero_mul]
            rw [map_mul, map_pow, mul_eq_zero] at hθ0
            have hξ_ne : θZ F (slot i) (ξZ F (slot a)) ≠ 0 := by
              intro h0
              have hnorm := norm_θZ_ξZ F hia
              rw [h0, norm_zero] at hnorm
              exact (Real.rpow_pos_of_pos (Fontaine.normP_pos p) _).ne hnorm
            have hw0 : θZ F (slot i) w' = 0 := hθ0.resolve_left (pow_ne_zero _ hξ_ne)
            have hw_dvd : ξZ F (slot i) ∣ w' := (θZ_eq_zero_iff F (slot i) w').mp hw0
            rcases hw_dvd with ⟨w'', rfl⟩
            have hdvd'' : (ξZ F (slot i)) ^ n ∣ (ξZ F (slot a)) ^ (e a) * w'' := by
              rcases hdvd' with ⟨q, hq⟩
              refine ⟨q, ?_⟩
              have hne_xi : ξZ F (slot i) ≠ 0 := ξZ_ne_zero F (slot i)
              have hmul : ξZ F (slot i) * ((ξZ F (slot a)) ^ (e a) * w'') =
                  ξZ F (slot i) * ((ξZ F (slot i)) ^ n * q) := by
                calc ξZ F (slot i) * ((ξZ F (slot a)) ^ (e a) * w'')
                    = (ξZ F (slot a)) ^ (e a) * (ξZ F (slot i) * w'') := by ring
                  _ = (ξZ F (slot i)) ^ (n + 1) * q := hq
                  _ = ξZ F (slot i) * ((ξZ F (slot i)) ^ n * q) := by rw [pow_succ', mul_assoc]
              exact mul_left_cancel₀ hne_xi hmul
            rcases ihn w'' hdvd'' with ⟨t, rfl⟩
            exact ⟨t, by rw [pow_succ', mul_assoc]⟩
        exact hcancel (e i) w hmul_dvd
      have hinj' : Set.InjOn slot (S' : Set ι) :=
        hinj.mono (Finset.coe_subset.mpr (Finset.subset_insert a S'))
      rcases ih hinj' w hS'_dvd with ⟨t, rfl⟩
      exact ⟨t, by ring⟩
  · intro hdvd i hi
    exact (Finset.dvd_prod_of_mem _ hi).trans hdvd

/-- Rank-1 scalar system: row `1` of order `a s` at each slot `s ∈ S`. -/
def scalarPivotSystem (S : Finset ℤ) (a : ℤ → ℕ) : PivotSystem F 1 where
  ι := S
  rows s := {
    slot := s.1
    thick := max 1 (a s.1)
    thick_pos := le_max_left _ _
    order := a s.1
    order_le := le_max_right _ _
    row := fun _ => 1
  }
  slot_indep s' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rintro ⟨⟨u, huS⟩, hu⟩
    have hck := congrFun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_one, mul_one] at hck
    have hsum : ∑ i : {i : S // i.1 = s'}, c i = c ⟨⟨u, huS⟩, hu⟩ := by
      refine Finset.sum_eq_single (⟨⟨u, huS⟩, hu⟩ : {i : S // i.1 = s'}) ?_ ?_
      · rintro ⟨⟨v, hvS⟩, hv⟩ _ hne
        exact (hne (Subtype.ext (Subtype.ext (hv.trans hu.symm)))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [hsum] at hck

/-- Pointwise scalar input identity (`spectral-main.tex` L1054–1066):
in rank 1 with shift `0` and row `1` of order `a s` at each slot `s ∈ S`, the weighted pivot sum
equals `∑_{s ∈ S} ∑_{t ∈ S, s < t} a(s) · a(t) · κ_{st}`. -/
theorem scalar_pivotSum_eq (S : Finset ℤ) (a : ℤ → ℕ) :
    realWeightedPivotSum F (scalarPivotSystem F S a) 0 =
      ∑ s ∈ S, ∑ t ∈ S.filter (fun t => s < t), (a s : ℝ) * (a t : ℝ) * contactR p s t := by
  let sys := scalarPivotSystem F S a
  have hd0 : ∀ k : Fin 1, (0 : Fin 1 → ℝ) k ∈ ValGroup p := fun _ => valGroup_zero p
  obtain ⟨u₀, hu₀⟩ := shiftUnit_zero_eq_ofAH F
  -- First compute `stepPivotVal` at any state `st` and any slot `i : S`.
  have hstep : ∀ (st : S → ℕ) (hst : ∀ k, st k ≤ a k.1) (i : S) (hi : st i < a i.1),
      stepPivotVal F sys hd0 st i hi =
        ∑ t ∈ Finset.univ.erase i, (st t : ℝ) * contactR p i.1 t.1 := by
    intro st hst i hi
    let P : F.A := ∏ t : S, (ξZ F t.1) ^ (st t)
    let Q : F.A := ∏ t ∈ Finset.univ.erase i, (ξZ F t.1) ^ (st t)
    have hPQ : P = (ξZ F i.1) ^ (st i) * Q := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have heval : ∀ (j : S) (c : Fin 1 → F.A),
        evalRow F (sys.rows j) hd0 c = ofAH F j.1 (max 1 (a j.1)) ((u₀ : F.A) * c 0) := by
      intro j c
      change (∑ k : Fin 1, (1 : H F j.1 (max 1 (a j.1))) *
        (shiftUnit F (hd0 k) j.1 (le_max_left 1 (a j.1)) : H F j.1 (max 1 (a j.1))) *
        ofAH F j.1 (max 1 (a j.1)) (c k)) = _
      rw [Finset.sum_eq_single (0 : Fin 1) (fun k _ hk => (hk (Fin.eq_zero k)).elim)
        (fun h => (h (Finset.mem_univ 0)).elim), one_mul, hu₀ j.1 (le_max_left 1 (a j.1)), map_mul]
    have hker_iff : ∀ c : Fin 1 → F.A, c ∈ kerState F sys hd0 st ↔ P ∣ c 0 := by
      intro c
      constructor
      · intro hc
        apply (prod_xiZ_pow_dvd_iff F Finset.univ (fun t : S => t.1)
          (fun x _ y _ h => Subtype.ext h) st (c 0)).mp
        intro j _
        have hj := hc j
        rw [heval j c] at hj
        have h1 : (ξZ F j.1) ^ (st j) ∣ (u₀ : F.A) * c 0 :=
          xiZ_pow_dvd_of_ofAH_dvd F j.1 (le_trans (hst j) (le_max_right _ _)) hj
        exact (u₀.isUnit.dvd_mul_left).mp h1
      · intro hdvd j
        rw [heval j c, map_mul]
        have hj_dvd : (ξZ F j.1) ^ (st j) ∣ c 0 :=
          (Finset.dvd_prod_of_mem (fun t : S => (ξZ F t.1) ^ (st t)) (Finset.mem_univ j)).trans hdvd
        rcases hj_dvd with ⟨w, hw⟩
        rw [hw, map_mul, map_pow]
        refine ⟨ofAH F j.1 (max 1 (a j.1)) (u₀ : F.A) * ofAH F j.1 (max 1 (a j.1)) w, ?_⟩
        change ofAH F j.1 (max 1 (a j.1)) (u₀ : F.A) *
            (ofAH F j.1 (max 1 (a j.1)) (ξZ F j.1) ^ st j * ofAH F j.1 (max 1 (a j.1)) w) =
          ofAH F j.1 (max 1 (a j.1)) (ξZ F j.1) ^ st j *
            (ofAH F j.1 (max 1 (a j.1)) (u₀ : F.A) * ofAH F j.1 (max 1 (a j.1)) w)
        exact mul_left_comm _ _ _
    have hlayer_val : ∀ (w : F.A),
        (layerMap F sys hd0 st i hi).toFun (fun _ => P * w) =
          θZ F i.1 (u₀ : F.A) * θZ F i.1 Q * θZ F i.1 w := by
      intro w
      change layerEval F i.1 (lt_of_lt_of_le hi (le_max_right _ _)) (evalRow F (sys.rows i) hd0 _) = _
      have harg : evalRow F (sys.rows i) hd0 (fun _ => P * w) =
          mkH F i.1 (max 1 (a i.1))
            (toAinvp F (ξZ F i.1) ^ (st i) * toAinvp F ((u₀ : F.A) * Q * w)) := by
        rw [heval i, hPQ]
        change mkH F i.1 (max 1 (a i.1)) (toAinvp F ((u₀ : F.A) * (ξZ F i.1 ^ st i * Q * w))) = _
        congr 1
        simp only [map_mul, map_pow]
        ring
      rw [harg, layerEval_mk_xi_pow, θZInvp_toAinvp, map_mul, map_mul]
    obtain ⟨B⟩ := kerState_free F sys hd0 st hst
    have hne := layerMap_ne_zero F sys hd0 st hst i hi
    obtain ⟨⟨i₀, _, hi₀_le, hmax, _⟩, _⟩ := (layerMap F sys hd0 st i hi).step_elimination B hne
    have hθu₀ : ‖θZ F i.1 (u₀ : F.A)‖ = 1 := by
      have hle1 := norm_θZ_le F i.1 (u₀ : F.A)
      have hle2 := norm_θZ_le F i.1 ((u₀⁻¹ : F.Aˣ) : F.A)
      have hmul : ‖θZ F i.1 (u₀ : F.A)‖ * ‖θZ F i.1 ((u₀⁻¹ : F.Aˣ) : F.A)‖ = 1 := by
        rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
      nlinarith [norm_nonneg (θZ F i.1 (u₀ : F.A)), norm_nonneg (θZ F i.1 ((u₀⁻¹ : F.Aˣ) : F.A))]
    have hmax_eq : (layerMap F sys hd0 st i hi).maxNorm = ‖θZ F i.1 Q‖ := by
      rw [hmax]
      apply le_antisymm
      · obtain ⟨w, hw⟩ := (hker_iff (B i₀)).mp (B i₀).2
        have hBi₀ : (B i₀ : Fin 1 → F.A) = fun _ => P * w := by
          funext k; fin_cases k; exact hw
        rw [hBi₀, hlayer_val w, norm_mul, norm_mul, hθu₀, one_mul]
        calc ‖θZ F i.1 Q‖ * ‖θZ F i.1 w‖ ≤ ‖θZ F i.1 Q‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_θZ_le F i.1 w) (norm_nonneg _)
          _ = ‖θZ F i.1 Q‖ := mul_one _
      · have hP_mem : (fun _ : Fin 1 => P * 1) ∈ kerState F sys hd0 st := by
          rw [hker_iff]; exact ⟨1, rfl⟩
        have h1 := hi₀_le (fun _ => P * 1) hP_mem
        rw [hlayer_val 1, map_one, mul_one, norm_mul, hθu₀, one_mul] at h1
        exact h1
    have hθQ_ne : θZ F i.1 Q ≠ 0 := by
      simp only [Q, map_prod, map_pow]
      rw [Finset.prod_ne_zero_iff]
      intro t ht
      have hti : i.1 ≠ t.1 := fun heq => (Finset.mem_erase.mp ht).1 (Subtype.ext heq.symm)
      have hnorm := norm_θZ_ξZ F hti
      exact pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hnorm]; exact (Real.rpow_pos_of_pos (Fontaine.normP_pos p) _).ne'))
    unfold stepPivotVal
    rw [SemilinOn.pivotVal, hmax_eq]
    change (p.val : ℝ) ^ (-i.1) * νR (θZ F i.1 Q) = _
    have hνQ : νR (θZ F i.1 Q) = ∑ t ∈ Finset.univ.erase i, (st t : ℝ) * νR (θZ F i.1 (ξZ F t.1)) := by
      have hprod_ne : ∀ s' : Finset S, (∀ t ∈ s', i.1 ≠ t.1) →
          νR (∏ t ∈ s', (θZ F i.1 (ξZ F t.1)) ^ (st t)) =
            ∑ t ∈ s', (st t : ℝ) * νR (θZ F i.1 (ξZ F t.1)) := by
        intro s'
        induction s' using Finset.induction_on with
        | empty => intro _; simp [νR]
        | @insert t s'' ht ih =>
          intro hne'
          rw [Finset.prod_insert ht, Finset.sum_insert ht]
          have h1_ne : (θZ F i.1 (ξZ F t.1)) ^ (st t) ≠ 0 := by
            have hnorm := norm_θZ_ξZ F (hne' t (Finset.mem_insert_self t s''))
            exact pow_ne_zero _ (norm_ne_zero_iff.mp
              (by rw [hnorm]; exact (Real.rpow_pos_of_pos (Fontaine.normP_pos p) _).ne'))
          have h2_ne : ∏ u ∈ s'', (θZ F i.1 (ξZ F u.1)) ^ (st u) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro u hu
            have hnorm := norm_θZ_ξZ F (hne' u (Finset.mem_insert_of_mem hu))
            exact pow_ne_zero _ (norm_ne_zero_iff.mp
              (by rw [hnorm]; exact (Real.rpow_pos_of_pos (Fontaine.normP_pos p) _).ne'))
          rw [νR_mul h1_ne h2_ne, νR_pow, ih (fun u hu => hne' u (Finset.mem_insert_of_mem hu))]
      simp only [Q, map_prod, map_pow]
      exact hprod_ne (Finset.univ.erase i) fun t ht hEq =>
        (Finset.mem_erase.mp ht).1 (Subtype.ext hEq.symm)
    rw [hνQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hti : i.1 ≠ t.1 := fun heq => (Finset.mem_erase.mp ht).1 (Subtype.ext heq.symm)
    have hcontact : (p.val : ℝ) ^ (-i.1) * νR (θZ F i.1 (ξZ F t.1)) = contactR p i.1 t.1 := by
      have h1 := wVal_θZ_ξZ F hti
      have hnorm := norm_θZ_ξZ F hti
      have hne_ξ : θZ F i.1 (ξZ F t.1) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hnorm]; exact (Real.rpow_pos_of_pos (Fontaine.normP_pos p) _).ne')
      rw [wVal_of_ne_zero p i.1 hne_ξ, contact, ite_eq_right hti] at h1
      exact WithTop.coe_injective h1
    calc (p.val : ℝ) ^ (-i.1) * ((st t : ℝ) * νR (θZ F i.1 (ξZ F t.1)))
        = (st t : ℝ) * ((p.val : ℝ) ^ (-i.1) * νR (θZ F i.1 (ξZ F t.1))) := by ring
      _ = (st t : ℝ) * contactR p i.1 t.1 := by rw [hcontact]
  -- Choose the sorted order on `S` (increasing in `ℤ`) so earlier slots are precisely `{t ∈ S | t < s}`.
  let Lsort : List S := (S.sort (· ≤ ·)).attach.map fun ⟨x, hx⟩ => ⟨x, (Finset.mem_sort (· ≤ ·)).mp hx⟩
  have hLsort_nodup : Lsort.Nodup := by
    have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
    refine (hnd.attach).map ?_
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    exact Subtype.ext (by simpa using congrArg Subtype.val hxy)
  have hLsort_mem : ∀ x : S, x ∈ Lsort := by
    intro ⟨x, hx⟩
    rw [List.mem_map]
    exact ⟨⟨x, (Finset.mem_sort (· ≤ ·)).mpr hx⟩, List.mem_attach _ _, rfl⟩
  let L : List S := Lsort.flatMap fun s => List.replicate (a s.1) s
  have hL_count_S : ∀ i : S, L.count i = (sys.rows i).order := by
    intro i
    simp only [L, List.count_flatMap, sys, scalarPivotSystem]
    have h1 : (Lsort.map (List.count i ∘ fun s : S => List.replicate (a s.1) s)).sum =
        ∑ s ∈ Lsort.toFinset, (List.replicate (a s.1) s).count i :=
      (List.sum_toFinset (fun s : S => (List.replicate (a s.1) s).count i) hLsort_nodup).symm
    rw [h1, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [List.count_replicate]; simp [hji]
    · intro hi; exact (hi (List.mem_toFinset.mpr (hLsort_mem i))).elim
  have hcount_beq : ∀ (i : S) (l : List S),
      @List.count S (@instBEqOfDecidableEq S inferInstance) i l =
        @List.count S Subtype.instBEq i l := by
    intro i l
    rw [@List.count_eq_countP S (@instBEqOfDecidableEq S inferInstance),
      @List.count_eq_countP S Subtype.instBEq]
    congr 1; funext y
    by_cases h : y = i
    · subst h
      rw [@beq_self_eq_true S (@instBEqOfDecidableEq S inferInstance) _ y,
        @beq_self_eq_true S Subtype.instBEq _ y]
    · rw [@beq_false_of_ne S (@instBEqOfDecidableEq S inferInstance) _ y i h,
        @beq_false_of_ne S Subtype.instBEq _ y i h]
  have hL_count : ∀ i : sys.ι, @List.count sys.ι instBEqOfDecidableEq i L = (sys.rows i).order :=
    fun i => (hcount_beq i L).trans (hL_count_S i)
  rw [← realWeightedPivotSum_eq_of_count F sys L hL_count 0,
    realWeightedPivotSumFrom_valGroup F sys (fun _ => 0) L
      (fun i => by rw [zero_add, hL_count i]) hd0]
  -- Induct along any nodup prefix `ls` of `S` (starting from state `st` with `st i = 0` for `i ∈ ls`).
  have hflat : ∀ (ls : List S) (st : S → ℕ), ls.Nodup →
      (∀ i ∈ ls, st i = 0) → (∀ i, st i ≤ a i.1) →
      weightedPivotSumFrom F sys hd0 st (ls.flatMap fun s => List.replicate (a s.1) s) =
        ∑ s ∈ ls.toFinset, (a s.1 : ℝ) *
          (∑ t ∈ Finset.univ.erase s,
            (if t ∈ ls ∧ ls.idxOf t < ls.idxOf s then (a t.1 : ℝ) else (st t : ℝ)) *
              contactR p s.1 t.1) := by
    intro ls
    induction ls with
    | nil =>
      intro st _ _ _
      change weightedPivotSumFrom F sys hd0 st [] = _
      simp [weightedPivotSumFrom]
    | cons s₀ rest ih =>
      intro st hnd hzero hle
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hs₀_not, hrest_nd⟩
      change weightedPivotSumFrom F sys hd0 st
          (List.replicate (a s₀.1) s₀ ++ rest.flatMap fun s => List.replicate (a s.1) s) = _
      have hst_s₀ : st s₀ = 0 := hzero s₀ List.mem_cons_self
      let upd : ℕ → (S → ℕ) := fun m j => if j = s₀ then m else st j
      -- Evaluate `a s₀.1` repetitions of `s₀`: each gives the same `stepPivotVal`!
      have hrep_eval : ∀ (m k : ℕ), m + k ≤ a s₀.1 →
          weightedPivotSumFrom F sys hd0 (upd m)
            (List.replicate k s₀ ++ rest.flatMap fun s => List.replicate (a s.1) s) =
          (k : ℝ) * (∑ t ∈ Finset.univ.erase s₀, (st t : ℝ) * contactR p s₀.1 t.1) +
          weightedPivotSumFrom F sys hd0 (upd (m + k))
            (rest.flatMap fun s => List.replicate (a s.1) s) := by
        intro m k
        induction k generalizing m with
        | zero =>
          intro _
          simp only [List.replicate_zero, List.nil_append, Nat.cast_zero, zero_mul, zero_add, add_zero]
          rfl
        | succ k ihk =>
          intro hmk
          have hm : upd m s₀ < (sys.rows s₀).order := by
            simp only [upd, ite_true]; change m < a s₀.1; omega
          have hst_upd : ∀ j, upd m j ≤ a j.1 := by
            intro j; by_cases hj : j = s₀
            · subst hj; simp only [upd, ite_true]; omega
            · simp only [upd, ite_eq_right hj]; exact hle j
          have hupd2 : Function.update (upd m) s₀ (upd m s₀ + 1) = upd (m + 1) := by
            funext j
            by_cases hj : j = s₀
            · subst hj; simp [upd]
            · rw [Function.update_of_ne hj]; simp [upd, hj]
          have hstep_cons : weightedPivotSumFrom F sys hd0 (upd m)
              (List.replicate (k + 1) s₀ ++ rest.flatMap fun s => List.replicate (a s.1) s) =
              stepPivotVal F sys hd0 (upd m) s₀ hm +
              weightedPivotSumFrom F sys hd0 (upd (m + 1))
                (List.replicate k s₀ ++ rest.flatMap fun s => List.replicate (a s.1) s) := by
            change (if h : upd m s₀ < (sys.rows s₀).order then _ else 0) = _
            rw [dite_eq_left hm]
            congr 1
            exact congrArg (fun f : sys.ι → ℕ => weightedPivotSumFrom F sys hd0 f
              (List.replicate k s₀ ++ rest.flatMap fun s => List.replicate (a s.1) s)) hupd2
          rw [hstep_cons]
          have hstep_m := hstep (upd m) hst_upd s₀ hm
          have hsum_upd : ∑ t ∈ Finset.univ.erase s₀,
              (upd m t : ℝ) * contactR p s₀.1 t.1 =
              ∑ t ∈ Finset.univ.erase s₀, (st t : ℝ) * contactR p s₀.1 t.1 :=
            Finset.sum_congr rfl fun t ht => by
              simp only [upd, ite_eq_right (Finset.mem_erase.mp ht).1]
          rw [hsum_upd] at hstep_m
          rw [ihk (m + 1) (by omega), show m + 1 + k = m + (k + 1) by omega, hstep_m]
          push_cast; ring
      have hupd0 : upd 0 = st := by
        funext j; by_cases hj : j = s₀
        · subst hj; simp [upd, hst_s₀]
        · simp [upd, hj]
      have h1 := hrep_eval 0 (a s₀.1) (by omega)
      rw [hupd0, zero_add] at h1
      exact h1.trans (by
        have hzero' : ∀ i ∈ rest, upd (a s₀.1) i = 0 := fun i hi => by
          have hne : i ≠ s₀ := fun h => hs₀_not (h ▸ hi)
          simp only [upd, ite_eq_right hne]
          exact hzero i (List.mem_cons_of_mem s₀ hi)
        have hle' : ∀ i, upd (a s₀.1) i ≤ a i.1 := fun i => by
          by_cases hi : i = s₀
          · subst hi; simp [upd]
          · simp only [upd, ite_eq_right hi]; exact hle i
        rw [ih (upd (a s₀.1)) hrest_nd hzero' hle', List.toFinset_cons,
          Finset.sum_insert (by rwa [List.mem_toFinset])]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun t ht => ?_
          have hidx0 : (s₀ :: rest).idxOf s₀ = 0 := List.idxOf_cons_self
          simp [hidx0]
        · refine Finset.sum_congr rfl fun s hs => ?_
          have hs_mem : s ∈ rest := List.mem_toFinset.mp hs
          have hne_s : s ≠ s₀ := fun h => hs₀_not (h ▸ hs_mem)
          congr 1
          refine Finset.sum_congr rfl fun t ht => ?_
          by_cases ht0 : t = s₀
          · subst t
            have hmem_idx : s₀ ∈ s₀ :: rest ∧ (s₀ :: rest).idxOf s₀ < (s₀ :: rest).idxOf s := by
              refine ⟨List.mem_cons_self, ?_⟩
              rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne_s.symm]
              exact Nat.succ_pos _
            simp only [upd, ite_true]
            rw [ite_eq_right (fun h => hs₀_not h.1), ite_eq_left hmem_idx]
          · simp only [upd, ite_eq_right ht0]
            have hiff : (t ∈ rest ∧ rest.idxOf t < rest.idxOf s) ↔
                (t ∈ s₀ :: rest ∧ (s₀ :: rest).idxOf t < (s₀ :: rest).idxOf s) := by
              rw [List.mem_cons, or_iff_right ht0, List.idxOf_cons_ne _ (Ne.symm ht0),
                List.idxOf_cons_ne _ hne_s.symm, Nat.succ_lt_succ_iff]
            by_cases hc : t ∈ rest ∧ rest.idxOf t < rest.idxOf s
            · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
            · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)])
  refine (hflat Lsort (fun _ => 0) hLsort_nodup (fun _ _ => rfl) (fun _ => Nat.zero_le _)).trans ?_
  -- Show `t ∈ Lsort ∧ Lsort.idxOf t < Lsort.idxOf s ↔ t.1 < s.1` using sortedness of `S.sort (· ≤ ·)`.
  have hidx_iff : ∀ s t : S, Lsort.idxOf t < Lsort.idxOf s ↔ t.1 < s.1 := by
    have hpw : Lsort.Pairwise (fun x y : S => x.1 < y.1) := by
      have hpw_le : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
      have hpw_ne : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
      have hpw_lt : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
        (hpw_le.and hpw_ne).imp fun h => lt_of_le_of_ne h.1 h.2
      rw [List.pairwise_iff_getElem] at hpw_lt ⊢
      intro i j hi hj hij
      simpa [Lsort] using hpw_lt i j (by simpa [Lsort] using hi) (by simpa [Lsort] using hj) hij
    intro s t
    have hs_lt : Lsort.idxOf s < Lsort.length := List.idxOf_lt_length_iff.mpr (hLsort_mem s)
    have ht_lt : Lsort.idxOf t < Lsort.length := List.idxOf_lt_length_iff.mpr (hLsort_mem t)
    have hget_s : Lsort[Lsort.idxOf s]'hs_lt = s := List.getElem_idxOf hs_lt
    have hget_t : Lsort[Lsort.idxOf t]'ht_lt = t := List.getElem_idxOf ht_lt
    constructor
    · intro hlt
      have := (List.pairwise_iff_getElem.mp hpw) (Lsort.idxOf t) (Lsort.idxOf s) ht_lt hs_lt hlt
      rwa [hget_t, hget_s] at this
    · intro hlt
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hgt | heq
      · have := (List.pairwise_iff_getElem.mp hpw) (Lsort.idxOf s) (Lsort.idxOf t) hs_lt ht_lt hgt
        rw [hget_s, hget_t] at this
        omega
      · have hst : s = t := by rw [← hget_s, ← hget_t]; congr 1
        rw [hst] at hlt; exact lt_irrefl _ hlt
  have htoFinset : Lsort.toFinset = Finset.univ := by
    ext x; simp [hLsort_mem x]
  rw [htoFinset]
  -- Swap the order of summation from `t < s` to `s < t`.
  have hstep1 : ∑ s : S, (a s.1 : ℝ) *
        (∑ t ∈ Finset.univ.erase s,
          (if t ∈ Lsort ∧ Lsort.idxOf t < Lsort.idxOf s then (a t.1 : ℝ) else 0) *
            contactR p s.1 t.1) =
      ∑ s ∈ S, ∑ t ∈ S, if t < s then (a s : ℝ) * (a t : ℝ) * contactR p s t else 0 := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_attach S]
    have herase : ∑ t ∈ (Finset.univ : Finset S).erase s,
        (a s.1 : ℝ) * ((if t ∈ Lsort ∧ Lsort.idxOf t < Lsort.idxOf s then (a t.1 : ℝ) else 0) *
          contactR p s.1 t.1) =
        ∑ t : S, (a s.1 : ℝ) * ((if t ∈ Lsort ∧ Lsort.idxOf t < Lsort.idxOf s then (a t.1 : ℝ) else 0) *
          contactR p s.1 t.1) := by
      refine (Finset.sum_erase_eq_sub (Finset.mem_univ s)).trans ?_
      simp
    rw [herase]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hLsort_mem t, true_and, hidx_iff s t]
    by_cases hlt : t.1 < s.1
    · rw [ite_eq_left hlt, ite_eq_left hlt]; ring
    · rw [ite_eq_right hlt, ite_eq_right hlt]; ring
  simp only [Nat.cast_zero]
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hlt : s < t
  · rw [ite_eq_left hlt, ite_eq_left hlt, contactR_symm]; ring
  · rw [ite_eq_right hlt, ite_eq_right hlt]

/-- Integrated scalar input identity (`spectral-main.tex` L1060–1066, `eq:E1gain`):
integrating `∑_{s < t} a(p^s u) a(p^t u) κ_{st}` over `u ∈ [1, p)` against `dR(u) = du / u^2`
equals `C_p^0(a) = (log p) ∑_{k ≥ 1} ∫ a(z) a(z / p^k) dz / z^2`. -/
theorem scalar_integral_eq_Cp0 (p : Nat.Primes) (a : ℝ → ℝ) (N : ℕ)
    (hsupp : ∀ z : ℝ, z < (p.val : ℝ) ^ (-(N : ℤ)) ∨ (p.val : ℝ) ^ ((N : ℤ) + 1) ≤ z → a z = 0)
    (hint : ∀ (s t : ℤ), IntervalIntegrable
      (fun u => a ((p.val : ℝ) ^ s * u) * a ((p.val : ℝ) ^ t * u) / u ^ 2)
      MeasureTheory.volume 1 p.val) :
    (∫ u in (1 : ℝ)..(p.val : ℝ),
      (∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ t ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun t => s < t),
          a ((p.val : ℝ) ^ s * u) * a ((p.val : ℝ) ^ t * u) * contactR p s t) / u ^ 2) =
    Real.log p.val * ∑ k ∈ Finset.Icc 1 (2 * N),
      ∫ z in ((p.val : ℝ) ^ (-(N : ℤ)))..((p.val : ℝ) ^ ((N : ℤ) + 1)),
        a z * a (z / (p.val : ℝ) ^ k) / z ^ 2 := by
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp_ne : (p.val : ℝ) ≠ 0 := hp_pos.ne'
  -- Helper: change of variables `z = p^t * u` on `u ∈ [1, p]` for `s < t`, `k = (t - s).toNat`.
  have hcov : ∀ (s t : ℤ), s < t →
      (∫ u in (1 : ℝ)..(p.val : ℝ),
        a ((p.val : ℝ) ^ s * u) * a ((p.val : ℝ) ^ t * u) * contactR p s t / u ^ 2) =
      Real.log p.val * ∫ z in ((p.val : ℝ) ^ t)..((p.val : ℝ) ^ (t + 1)),
        a z * a (z / (p.val : ℝ) ^ (t - s).toNat) / z ^ 2 := by
    intro s t hst
    let k : ℕ := (t - s).toNat
    have hk_eq : (k : ℤ) = t - s := Int.toNat_of_nonneg (by omega)
    have hpt_pos : (0 : ℝ) < (p.val : ℝ) ^ t := zpow_pos hp_pos t
    have hpt_ne : (p.val : ℝ) ^ t ≠ 0 := hpt_pos.ne'
    have hmax : max s t = t := max_eq_right hst.le
    let f : ℝ → ℝ := fun z => a z * a (z / (p.val : ℝ) ^ k) / z ^ 2
    have hintegrand : ∀ u : ℝ,
        a ((p.val : ℝ) ^ s * u) * a ((p.val : ℝ) ^ t * u) * contactR p s t / u ^ 2 =
        Real.log p.val * ((p.val : ℝ) ^ t * f ((p.val : ℝ) ^ t * u)) := by
      intro u
      have hdiv : (p.val : ℝ) ^ t * u / (p.val : ℝ) ^ k = (p.val : ℝ) ^ s * u := by
        rw [mul_div_right_comm, ← zpow_natCast, ← zpow_sub₀ hp_ne, hk_eq, sub_sub_cancel]
      simp only [f, hdiv, contactR, hmax]
      by_cases hu : u = 0
      · subst hu; simp
      · have hpt_neg : (p.val : ℝ) ^ (-t) = ((p.val : ℝ) ^ t)⁻¹ := zpow_neg _ _
        rw [hpt_neg]
        field_simp [hpt_ne, hu]
    simp_rw [hintegrand]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (1 : ℝ)) (b := (p.val : ℝ)) f hpt_ne
    rw [mul_one, show (p.val : ℝ) ^ t * (p.val : ℝ) = (p.val : ℝ) ^ (t + 1) by
      rw [zpow_add_one₀ hp_ne]] at hcomp
    rw [hcomp, smul_eq_mul, ← mul_assoc ((p.val : ℝ) ^ t), mul_inv_cancel₀ hpt_ne, one_mul]
  -- Move the integral inside the double sum.
  have hsum_int :
      (∫ u in (1 : ℝ)..(p.val : ℝ),
        (∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ t ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun t => s < t),
            a ((p.val : ℝ) ^ s * u) * a ((p.val : ℝ) ^ t * u) * contactR p s t) / u ^ 2) =
      ∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ t ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun t => s < t),
          ∫ u in (1 : ℝ)..(p.val : ℝ),
            a ((p.val : ℝ) ^ s * u) * a ((p.val : ℝ) ^ t * u) * contactR p s t / u ^ 2 := by
    have hrew : ∀ u : ℝ,
        (∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ t ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun t => s < t),
            a ((p.val : ℝ) ^ s * u) * a ((p.val : ℝ) ^ t * u) * contactR p s t) / u ^ 2 =
        ∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ t ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun t => s < t),
            a ((p.val : ℝ) ^ s * u) * a ((p.val : ℝ) ^ t * u) * contactR p s t / u ^ 2 := by
      intro u
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_div _ _ _
    simp_rw [hrew]
    have hint_term : ∀ s t : ℤ, IntervalIntegrable
        (fun u => a ((p.val : ℝ) ^ s * u) * a ((p.val : ℝ) ^ t * u) * contactR p s t / u ^ 2)
        MeasureTheory.volume 1 p.val := by
      intro s t
      have h1 := (hint s t).mul_const (contactR p s t)
      refine h1.congr fun u _ => ?_
      ring
    rw [intervalIntegral.integral_finsetSum fun s _ =>
      (IntervalIntegrable.sum _ fun t _ => hint_term s t).congr fun u _ => by
        rw [Finset.sum_apply]]
    refine Finset.sum_congr rfl fun s _ =>
      intervalIntegral.integral_finsetSum fun t _ => hint_term s t
  rw [hsum_int]
  -- Apply change of variables to each pair `(s, t)` with `s < t`.
  have h1 : (∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ t ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun t => s < t),
          ∫ u in (1 : ℝ)..(p.val : ℝ),
            a ((p.val : ℝ) ^ s * u) * a ((p.val : ℝ) ^ t * u) * contactR p s t / u ^ 2) =
      Real.log p.val * ∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ t ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun t => s < t),
          ∫ z in ((p.val : ℝ) ^ t)..((p.val : ℝ) ^ (t + 1)),
            a z * a (z / (p.val : ℝ) ^ (t - s).toNat) / z ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => hcov s t (Finset.mem_filter.mp ht).2
  rw [h1]
  congr 1
  -- Reindex the double sum by `k = (t - s).toNat ∈ [1, 2N]` and `t ∈ [-N, N]`.
  have hpiece_int : ∀ (k : ℕ) (t : ℤ),
      IntervalIntegrable (fun z => a z * a (z / (p.val : ℝ) ^ k) / z ^ 2)
        MeasureTheory.volume ((p.val : ℝ) ^ t) ((p.val : ℝ) ^ (t + 1)) := by
    intro k t
    have hpt_pos : (0 : ℝ) < (p.val : ℝ) ^ t := zpow_pos hp_pos t
    have hpt_ne : (p.val : ℝ) ^ t ≠ 0 := hpt_pos.ne'
    have h1 := (hint (t - (k : ℤ)) t).const_mul (((p.val : ℝ) ^ t) ^ 2)⁻¹
    have h2 : IntervalIntegrable (fun u =>
        a ((p.val : ℝ) ^ t * u) * a (((p.val : ℝ) ^ t * u) / (p.val : ℝ) ^ k) /
          ((p.val : ℝ) ^ t * u) ^ 2) MeasureTheory.volume 1 p.val := by
      refine h1.congr_ae ?_
      filter_upwards with u
      have hdiv : (p.val : ℝ) ^ t * u / (p.val : ℝ) ^ k = (p.val : ℝ) ^ (t - (k : ℤ)) * u := by
        rw [mul_div_right_comm, ← zpow_natCast, ← zpow_sub₀ hp_ne]
      rw [hdiv]
      by_cases hu : u = 0
      · subst hu; simp
      · field_simp [hpt_ne, hu]
    have h3 := h2.comp_mul_left (c := ((p.val : ℝ) ^ t)⁻¹)
    rw [div_inv_eq_mul, one_mul, div_inv_eq_mul, mul_comm (p.val : ℝ), ← zpow_add_one₀ hp_ne] at h3
    refine h3.congr fun z _ => ?_
    rw [← mul_assoc, mul_inv_cancel₀ hpt_ne, one_mul]
  have hpiece_zero : ∀ (k : ℕ) (t : ℤ), t - (k : ℤ) < -(N : ℤ) →
      (∫ z in ((p.val : ℝ) ^ t)..((p.val : ℝ) ^ (t + 1)),
        a z * a (z / (p.val : ℝ) ^ k) / z ^ 2) = 0 := by
    intro k t hlt
    have hle : (p.val : ℝ) ^ t ≤ (p.val : ℝ) ^ (t + 1) :=
      zpow_le_zpow_right₀ (by exact_mod_cast p.prop.one_le) (by omega)
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    have hz_lt : z < (p.val : ℝ) ^ (t + 1) := hz.2
    have hdiv_lt : z / (p.val : ℝ) ^ k < (p.val : ℝ) ^ (-(N : ℤ)) := by
      have h1 : z / (p.val : ℝ) ^ k < (p.val : ℝ) ^ (t + 1) / (p.val : ℝ) ^ k :=
        div_lt_div_of_pos_right hz_lt (pow_pos hp_pos k)
      have h2 : (p.val : ℝ) ^ (t + 1) / (p.val : ℝ) ^ k = (p.val : ℝ) ^ (t + 1 - (k : ℤ)) := by
        rw [← zpow_natCast, ← zpow_sub₀ hp_ne]
      have h3 : (p.val : ℝ) ^ (t + 1 - (k : ℤ)) ≤ (p.val : ℝ) ^ (-(N : ℤ)) :=
        zpow_le_zpow_right₀ (by exact_mod_cast p.prop.one_le) (by omega)
      linarith
    rw [hsupp _ (Or.inl hdiv_lt), mul_zero, zero_div]
  -- Split each `k`-integral `∫_{p^{-N}}^{p^{N+1}}` into `∑_{t = -N}^{N} ∫_{p^t}^{p^{t+1}}`.
  have hsplit_k : ∀ k : ℕ,
      (∫ z in ((p.val : ℝ) ^ (-(N : ℤ)))..((p.val : ℝ) ^ ((N : ℤ) + 1)),
        a z * a (z / (p.val : ℝ) ^ k) / z ^ 2) =
      ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∫ z in ((p.val : ℝ) ^ t)..((p.val : ℝ) ^ (t + 1)),
          a z * a (z / (p.val : ℝ) ^ k) / z ^ 2 := by
    intro k
    let g : ℕ → ℝ := fun n => (p.val : ℝ) ^ (-(N : ℤ) + (n : ℤ))
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := fun z => a z * a (z / (p.val : ℝ) ^ k) / z ^ 2) (a := g) (n := 2 * N + 1)
      (fun m _ => by
        have hgm : g (m + 1) = (p.val : ℝ) ^ ((-(N : ℤ) + (m : ℤ)) + 1) := by
          simp only [g]; push_cast; congr 1; omega
        rw [hgm]
        exact hpiece_int k (-(N : ℤ) + (m : ℤ)))
    have hg0 : g 0 = (p.val : ℝ) ^ (-(N : ℤ)) := by simp [g]
    have hgN : g (2 * N + 1) = (p.val : ℝ) ^ ((N : ℤ) + 1) := by
      simp only [g]; congr 1; omega
    rw [hg0, hgN] at hsum
    rw [← hsum]
    refine Finset.sum_nbij (fun m : ℕ => -(N : ℤ) + (m : ℤ)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc]; omega
    · intro m₁ _ m₂ _ h
      dsimp only at h; omega
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_Icc] at ht
      refine ⟨(t + (N : ℤ)).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only; omega
    · intro m _
      simp only [g]
      congr 2; push_cast; omega
  -- Now compare the two double sums over `Icc (-N) N × Icc (-N) N` vs `Icc 1 (2N) × Icc (-N) N`.
  simp_rw [hsplit_k]
  rw [Finset.sum_comm]
  have hleft_rew :
      (∑ s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ t ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun t => s < t),
          ∫ z in ((p.val : ℝ) ^ t)..((p.val : ℝ) ^ (t + 1)),
            a z * a (z / (p.val : ℝ) ^ (t - s).toNat) / z ^ 2) =
      ∑ t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ s ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun s => s < t),
          ∫ z in ((p.val : ℝ) ^ t)..((p.val : ℝ) ^ (t + 1)),
            a z * a (z / (p.val : ℝ) ^ (t - s).toNat) / z ^ 2 := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hleft_rew]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_Icc] at ht
  -- On the RHS, terms with `t - k < -N` vanish by `hpiece_zero`.
  have hrhs_filter :
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 * N),
        ∫ z in ((p.val : ℝ) ^ t)..((p.val : ℝ) ^ (t + 1)),
          a z * a (z / (p.val : ℝ) ^ k) / z ^ 2 =
      ∑ k ∈ (Finset.Icc (1 : ℕ) (2 * N)).filter (fun k : ℕ => -(N : ℤ) ≤ t - (k : ℤ)),
        ∫ z in ((p.val : ℝ) ^ t)..((p.val : ℝ) ^ (t + 1)),
          a z * a (z / (p.val : ℝ) ^ k) / z ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : -(N : ℤ) ≤ t - (k : ℤ)
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk]; exact hpiece_zero k t (by omega)
  rw [hrhs_filter]
  refine Finset.sum_nbij (fun s : ℤ => (t - s).toNat) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_Icc] at hs
    rw [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro s₁ hs₁ s₂ hs₂ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hs₁ hs₂
    dsimp only at h
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    refine ⟨t - (k : ℤ), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by omega⟩), ?_⟩
    dsimp only; omega
  · intro _ _; rfl

/-! #### Separating slots (`eq:E1separate`, `spectral-main.tex` L1098–1118) -/

/-- Restrict a `PivotSystem` to the rows belonging to group `g` under a partition `grp : sys.ι → G`. -/
def PivotSystem.restrictGroup {r : ℕ} (sys : PivotSystem F r) {G : Type*} [DecidableEq G]
    (grp : sys.ι → G) (g : G) : PivotSystem F r where
  ι := {i : sys.ι // grp i = g}
  rows i := sys.rows i.1
  slot_indep s := by
    have hcomp := (sys.slot_indep s).comp (fun i : {i : {j : sys.ι // grp j = g} // (sys.rows i.1).slot = s} =>
      (⟨i.1.1, i.2⟩ : {j : sys.ι // (sys.rows j).slot = s}))
      (fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
    exact hcomp

/-- Cross-group scalar contact `C_cross` at a base frequency (`spectral-main.tex` L1102–1106). -/
def crossContact {r : ℕ} (sys : PivotSystem F r) {G : Type*} [DecidableEq G]
    (grp : sys.ι → G) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : sys.ι, ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ grp i),
    ((sys.rows i).order : ℝ) * ((sys.rows j).order : ℝ) *
      contactR p (sys.rows i).slot (sys.rows j).slot

/-- Pointwise separating slots (`eq:E1separate`, `spectral-main.tex` L1104–1114):
for any grouping of slots (`grp i ≠ grp j → slot i ≠ slot j`) and any real shifts `d : Fin r → ℝ`,
`0 ≤ D(sys, d) - ∑_g D(sys|_g, d) ≤ crossContact sys grp`. -/
theorem separate_slots_pointwise {r : ℕ} (sys : PivotSystem F r) {G : Type*}
    [Fintype G] [DecidableEq G] (grp : sys.ι → G)
    (hslot_grp : ∀ i j : sys.ι, grp i ≠ grp j → (sys.rows i).slot ≠ (sys.rows j).slot)
    (d : Fin r → ℝ) :
    0 ≤ realWeightedPivotSum F sys d -
          ∑ g : G, realWeightedPivotSum F (sys.restrictGroup F grp g) d ∧
    realWeightedPivotSum F sys d -
          ∑ g : G, realWeightedPivotSum F (sys.restrictGroup F grp g) d ≤
      crossContact F sys grp := by
  -- Prove both bounds on `ValGroup^r` first, then extend to all `d : Fin r → ℝ` by continuity!
  have hval : ∀ (q : Fin r → ℝ) (hq : ∀ k, q k ∈ ValGroup p),
      0 ≤ realWeightedPivotSum F sys q -
            ∑ g : G, realWeightedPivotSum F (sys.restrictGroup F grp g) q ∧
      realWeightedPivotSum F sys q -
            ∑ g : G, realWeightedPivotSum F (sys.restrictGroup F grp g) q ≤
        crossContact F sys grp := by
    intro q hq
    -- First, single-step bounds comparing `sys` at state `st` to `sys.restrictGroup grp g` at `st|_g`.
    have hstep_bounds : ∀ (st : sys.ι → ℕ) (hst : ∀ k, st k ≤ (sys.rows k).order)
        (i : sys.ι) (hi : st i < (sys.rows i).order),
        let g := grp i
        let sys_g := sys.restrictGroup F grp g
        let st_g : sys_g.ι → ℕ := fun j => st j.1
        stepPivotVal F sys_g hq st_g ⟨i, rfl⟩ hi ≤ stepPivotVal F sys hq st i hi ∧
        stepPivotVal F sys hq st i hi ≤
          stepPivotVal F sys_g hq st_g ⟨i, rfl⟩ hi +
            ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
              (st j : ℝ) * contactR p (sys.rows i).slot (sys.rows j).slot := by
      intro st hst i hi
      dsimp only
      set g := grp i
      set sys_g := sys.restrictGroup F grp g
      let st_g : sys_g.ι → ℕ := fun j => st j.1
      have hst_g : ∀ j : sys_g.ι, st_g j ≤ (sys_g.rows j).order := fun j => hst j.1
      obtain ⟨B⟩ := kerState_free F sys hq st hst
      obtain ⟨Bg⟩ := kerState_free F sys_g hq st_g hst_g
      have hne := layerMap_ne_zero F sys hq st hst i hi
      have hneg := layerMap_ne_zero F sys_g hq st_g hst_g ⟨i, rfl⟩ hi
      obtain ⟨⟨i₀, hi₀_ne, hi₀_le, _, hi₀_piv⟩, _⟩ :=
        (layerMap F sys hq st i hi).step_elimination B hne
      obtain ⟨⟨j₀, hj₀_ne, hj₀_le, _, hj₀_piv⟩, _⟩ :=
        (layerMap F sys_g hq st_g ⟨i, rfl⟩ hi).step_elimination Bg hneg
      have hp_pos : (0 : ℝ) < (p.val : ℝ) ^ (-(sys.rows i).slot) :=
        zpow_pos (by exact_mod_cast p.prop.pos) _
      constructor
      · -- Lower bound: `kerState sys ⊆ kerState sys_g`.
        unfold stepPivotVal
        refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
        rw [hi₀_piv, hj₀_piv, νR_le_iff_norm_le hj₀_ne hi₀_ne]
        have hmem_g : (B i₀ : Fin r → F.A) ∈ kerState F sys_g hq st_g := fun j => (B i₀).2 j.1
        exact hj₀_le (B i₀) hmem_g
      · -- Upper bound: multiply `Bg j₀` by `Q = ∏_{grp j ≠ g} ξ_{slot j}^{st j}`.
        let Q : F.A := ∏ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
          (ξZ F (sys.rows j).slot) ^ (st j)
        let c' : Fin r → F.A := Q • (Bg j₀ : Fin r → F.A)
        have hc'_mem : c' ∈ kerState F sys hq st := by
          intro j
          rw [evalRow_smul]
          by_cases hj : grp j = g
          · exact dvd_mul_of_dvd_right ((Bg j₀).2 ⟨j, hj⟩) _
          · have hmem_f : j ∈ Finset.univ.filter (fun j => grp j ≠ g) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            have hdvd_Q : (ξZ F (sys.rows j).slot) ^ (st j) ∣ Q :=
              Finset.dvd_prod_of_mem _ hmem_f
            rcases hdvd_Q with ⟨w, hw⟩
            rw [hw, map_mul, map_pow]
            exact ⟨ofAH F _ _ w * evalRow F (sys.rows j) hq (Bg j₀), by ring⟩
        have hc'_val : (layerMap F sys hq st i hi).toFun c' =
            θZ F (sys.rows i).slot Q * (layerMap F sys_g hq st_g ⟨i, rfl⟩ hi).toFun (Bg j₀) := by
          have hlt : st i < (sys.rows i).thick := lt_of_lt_of_le hi (sys.rows i).order_le
          have hpre : redH F (sys.rows i).slot hlt.le (evalRow F (sys.rows i) hq (Bg j₀)) = 0 :=
            (redH_eq_zero_iff_dvd F _ hlt.le _).mpr ((Bg j₀).2 ⟨i, rfl⟩)
          change layerEval F (sys.rows i).slot hlt (evalRow F (sys.rows i) hq (Q • (Bg j₀ : Fin r → F.A))) = _
          rw [evalRow_smul]
          exact layerEval_mul_ofA F (sys.rows i).slot hlt Q hpre
        have hθQ_ne : θZ F (sys.rows i).slot Q ≠ 0 := by
          simp only [Q, map_prod, map_pow]
          rw [Finset.prod_ne_zero_iff]
          intro j hj
          have hne_s : (sys.rows i).slot ≠ (sys.rows j).slot :=
            hslot_grp i j (Ne.symm (Finset.mem_filter.mp hj).2)
          have hnorm := norm_θZ_ξZ F hne_s
          exact pow_ne_zero _ (norm_ne_zero_iff.mp
            (by rw [hnorm]; exact (Real.rpow_pos_of_pos (Fontaine.normP_pos p) _).ne'))
        have hnorm_le : ‖θZ F (sys.rows i).slot Q * (layerMap F sys_g hq st_g ⟨i, rfl⟩ hi).toFun (Bg j₀)‖ ≤
            ‖(layerMap F sys hq st i hi).toFun (B i₀)‖ := by
          rw [← hc'_val]; exact hi₀_le c' hc'_mem
        have hν_le : νR ((layerMap F sys hq st i hi).toFun (B i₀)) ≤
            νR (θZ F (sys.rows i).slot Q) + νR ((layerMap F sys_g hq st_g ⟨i, rfl⟩ hi).toFun (Bg j₀)) := by
          rw [← νR_mul hθQ_ne hj₀_ne]
          exact (νR_le_iff_norm_le hi₀_ne (mul_ne_zero hθQ_ne hj₀_ne)).mpr hnorm_le
        have hνQ : (p.val : ℝ) ^ (-(sys.rows i).slot) * νR (θZ F (sys.rows i).slot Q) =
            ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
              (st j : ℝ) * contactR p (sys.rows i).slot (sys.rows j).slot := by
          have hprod_ν : ∀ s' : Finset sys.ι, (∀ j ∈ s', (sys.rows i).slot ≠ (sys.rows j).slot) →
              νR (∏ j ∈ s', (θZ F (sys.rows i).slot (ξZ F (sys.rows j).slot)) ^ (st j)) =
                ∑ j ∈ s', (st j : ℝ) * νR (θZ F (sys.rows i).slot (ξZ F (sys.rows j).slot)) := by
            intro s'
            induction s' using Finset.induction_on with
            | empty => intro _; simp [νR]
            | @insert j s'' hj ih =>
              intro hne'
              rw [Finset.prod_insert hj, Finset.sum_insert hj]
              have h1_ne : (θZ F (sys.rows i).slot (ξZ F (sys.rows j).slot)) ^ (st j) ≠ 0 := by
                have hnorm := norm_θZ_ξZ F (hne' j (Finset.mem_insert_self j s''))
                exact pow_ne_zero _ (norm_ne_zero_iff.mp
                  (by rw [hnorm]; exact (Real.rpow_pos_of_pos (Fontaine.normP_pos p) _).ne'))
              have h2_ne : ∏ u ∈ s'', (θZ F (sys.rows i).slot (ξZ F (sys.rows u).slot)) ^ (st u) ≠ 0 := by
                rw [Finset.prod_ne_zero_iff]
                intro u hu
                have hnorm := norm_θZ_ξZ F (hne' u (Finset.mem_insert_of_mem hu))
                exact pow_ne_zero _ (norm_ne_zero_iff.mp
                  (by rw [hnorm]; exact (Real.rpow_pos_of_pos (Fontaine.normP_pos p) _).ne'))
              rw [νR_mul h1_ne h2_ne, νR_pow, ih (fun u hu => hne' u (Finset.mem_insert_of_mem hu))]
          simp only [Q, map_prod, map_pow]
          rw [hprod_ν _ fun j hj => hslot_grp i j (Ne.symm (Finset.mem_filter.mp hj).2), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne_s := hslot_grp i j (Ne.symm (Finset.mem_filter.mp hj).2)
          have h1 := wVal_θZ_ξZ F hne_s
          have hnorm := norm_θZ_ξZ F hne_s
          have hne_ξ : θZ F (sys.rows i).slot (ξZ F (sys.rows j).slot) ≠ 0 :=
            norm_ne_zero_iff.mp (by rw [hnorm]; exact (Real.rpow_pos_of_pos (Fontaine.normP_pos p) _).ne')
          rw [wVal_of_ne_zero p (sys.rows i).slot hne_ξ, contact, ite_eq_right hne_s] at h1
          have hcont : (p.val : ℝ) ^ (-(sys.rows i).slot) *
              νR (θZ F (sys.rows i).slot (ξZ F (sys.rows j).slot)) =
              contactR p (sys.rows i).slot (sys.rows j).slot := WithTop.coe_injective h1
          calc (p.val : ℝ) ^ (-(sys.rows i).slot) *
                ((st j : ℝ) * νR (θZ F (sys.rows i).slot (ξZ F (sys.rows j).slot)))
              = (st j : ℝ) * ((p.val : ℝ) ^ (-(sys.rows i).slot) *
                  νR (θZ F (sys.rows i).slot (ξZ F (sys.rows j).slot))) := by ring
            _ = (st j : ℝ) * contactR p (sys.rows i).slot (sys.rows j).slot := by rw [hcont]
        unfold stepPivotVal
        rw [hi₀_piv, hj₀_piv]
        have hmul := mul_le_mul_of_nonneg_left hν_le hp_pos.le
        rw [mul_add, hνQ] at hmul
        change (p.val : ℝ) ^ (-(sys.rows i).slot) * νR ((layerMap F sys hq st i hi).toFun (B i₀)) ≤
          (p.val : ℝ) ^ (-(sys.rows i).slot) *
            νR ((layerMap F sys_g hq st_g ⟨i, rfl⟩ hi).toFun (Bg j₀)) +
            ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
              (st j : ℝ) * contactR p (sys.rows i).slot (sys.rows j).slot
        linarith
    -- Now pick a grouped reading order `L` built by iterating `gs = Finset.univ.toList` of `G`,
    -- and within each group `g`, using `(sys.restrictGroup grp g).canonOrder`.
    let gs : List G := Finset.univ.toList
    have hgs_nd : gs.Nodup := Finset.nodup_toList _
    have hgs_mem : ∀ g : G, g ∈ gs := fun g => Finset.mem_toList.mpr (Finset.mem_univ g)
    let Lgroup : G → List sys.ι := fun g =>
      (sys.restrictGroup F grp g).canonOrder.map Subtype.val
    let L : List sys.ι := gs.flatMap Lgroup
    have hLg_count : ∀ (g : G) (i : sys.ι),
        (Lgroup g).count i = if grp i = g then (sys.rows i).order else 0 := by
      intro g i
      by_cases hgi : grp i = g
      · rw [ite_eq_left hgi]
        simp only [Lgroup]
        have hcm := List.count_map_of_injective (sys.restrictGroup F grp g).canonOrder
          Subtype.val Subtype.val_injective ⟨i, hgi⟩
        exact hcm.trans (PivotSystem.canonOrder_count F (sys.restrictGroup F grp g) ⟨i, hgi⟩)
      · rw [ite_eq_right hgi, List.count_eq_zero]
        intro hmem
        rcases List.mem_map.mp hmem with ⟨⟨j, hj⟩, _, rfl⟩
        exact hgi hj
    have hL_count : ∀ i : sys.ι, L.count i = (sys.rows i).order := by
      intro i
      simp only [L, List.count_flatMap]
      have h1 : (gs.map (List.count i ∘ Lgroup)).sum = ∑ g ∈ gs.toFinset, (Lgroup g).count i :=
        (List.sum_toFinset (fun g : G => (Lgroup g).count i) hgs_nd).symm
      rw [h1, Finset.sum_eq_single (grp i)]
      · rw [hLg_count, ite_eq_left rfl]
      · intro g _ hne; rw [hLg_count, ite_eq_right (Ne.symm hne)]
      · intro h; exact (h (List.mem_toFinset.mpr (hgs_mem (grp i)))).elim
    -- Evaluate `weightedPivotSumFrom` along one group's list `Lg.map Subtype.val`, starting from a state `st`
    -- whose other-group coordinates are fixed!
    have hblock : ∀ (g : G) (Lg : List (sys.restrictGroup F grp g).ι) (st : sys.ι → ℕ),
        (∀ j, st j ≤ (sys.rows j).order) →
        (∀ j : (sys.restrictGroup F grp g).ι, st j.1 + Lg.count j ≤ (sys.rows j.1).order) →
        weightedPivotSumFrom F (sys.restrictGroup F grp g) hq (fun j => st j.1) Lg ≤
          weightedPivotSumFrom F sys hq st (Lg.map Subtype.val) ∧
        weightedPivotSumFrom F sys hq st (Lg.map Subtype.val) ≤
          weightedPivotSumFrom F (sys.restrictGroup F grp g) hq (fun j => st j.1) Lg +
            (Lg.map fun i => ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
              (st j : ℝ) * contactR p (sys.rows i.1).slot (sys.rows j).slot).sum := by
      intro g Lg
      induction Lg with
      | nil =>
        intro st _ _
        change weightedPivotSumFrom F (sys.restrictGroup F grp g) hq (fun j => st j.1) [] ≤
            weightedPivotSumFrom F sys hq st [] ∧
          weightedPivotSumFrom F sys hq st [] ≤
            weightedPivotSumFrom F (sys.restrictGroup F grp g) hq (fun j => st j.1) [] + 0
        simp [weightedPivotSumFrom]
      | cons i rest ih =>
        intro st hst hLg
        have hi : st i.1 < (sys.rows i.1).order := by
          have := hLg i; rw [List.count_cons_self] at this; omega
        have hst' : ∀ j, Function.update st i.1 (st i.1 + 1) j ≤ (sys.rows j).order := by
          intro j; by_cases hj : j = i.1
          · subst hj; rw [Function.update_self]; omega
          · rw [Function.update_of_ne hj]; exact hst j
        have hrest : ∀ j : (sys.restrictGroup F grp g).ι,
            Function.update st i.1 (st i.1 + 1) j.1 + rest.count j ≤ (sys.rows j.1).order := by
          intro j
          have := hLg j
          by_cases hj : j = i
          · subst hj; rw [Function.update_self]; rw [List.count_cons_self] at this; omega
          · have hne_val : j.1 ≠ i.1 := fun h => hj (Subtype.ext h)
            rw [Function.update_of_ne hne_val]
            rw [List.count_cons_of_ne (Ne.symm hj)] at this
            exact this
        have hupd_g : (fun j : (sys.restrictGroup F grp g).ι =>
            Function.update st i.1 (st i.1 + 1) j.1) =
            Function.update (fun j : (sys.restrictGroup F grp g).ι => st j.1) i (st i.1 + 1) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · rw [Function.update_of_ne hj, Function.update_of_ne (fun h => hj (Subtype.ext h))]
        have hstep_i := hstep_bounds st hst i.1 hi
        have hgi : grp i.1 = g := i.2
        have hst_other : ∀ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
            Function.update st i.1 (st i.1 + 1) j = st j := fun j hj => by
          rw [Function.update_of_ne (fun h => (Finset.mem_filter.mp hj).2 (by rw [h, hgi]))]
        have hih := ih (Function.update st i.1 (st i.1 + 1)) hst' hrest
        rw [hupd_g] at hih
        have hmap_eq : (rest.map fun k => ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
              (Function.update st i.1 (st i.1 + 1) j : ℝ) *
                contactR p (sys.rows k.1).slot (sys.rows j).slot) =
            (rest.map fun k => ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
              (st j : ℝ) * contactR p (sys.rows k.1).slot (sys.rows j).slot) := by
          refine List.map_congr_left fun k _ => Finset.sum_congr rfl fun j hj => ?_
          rw [hst_other j hj]
        rw [hmap_eq] at hih
        -- Match `sys.restrictGroup F grp (grp i.1)` with `sys.restrictGroup F grp g` using `i.2 : grp i.1 = g`.
        have hstep_g :
            stepPivotVal F (sys.restrictGroup F grp g) hq (fun j => st j.1) i hi ≤
              stepPivotVal F sys hq st i.1 hi ∧
            stepPivotVal F sys hq st i.1 hi ≤
              stepPivotVal F (sys.restrictGroup F grp g) hq (fun j => st j.1) i hi +
                ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
                  (st j : ℝ) * contactR p (sys.rows i.1).slot (sys.rows j).slot := by
          rcases i with ⟨i₁, rfl⟩
          exact hstep_i
        have hhi_g : (fun j => st j.1) i < ((sys.restrictGroup F grp g).rows i).order := hi
        have hstep_sys : weightedPivotSumFrom F sys hq st (List.map Subtype.val (i :: rest)) =
            stepPivotVal F sys hq st i.1 hi +
            weightedPivotSumFrom F sys hq (Function.update st i.1 (st i.1 + 1)) (List.map Subtype.val rest) := by
          change (if h : st i.1 < (sys.rows i.1).order then _ else 0) = _
          rw [dite_eq_left hi]; rfl
        have hstep_grp : weightedPivotSumFrom F (sys.restrictGroup F grp g) hq (fun j => st j.1) (i :: rest) =
            stepPivotVal F (sys.restrictGroup F grp g) hq (fun j => st j.1) i hhi_g +
            weightedPivotSumFrom F (sys.restrictGroup F grp g) hq
              (Function.update (fun j => st j.1) i (st i.1 + 1)) rest := by
          change (if h : (fun j => st j.1) i < ((sys.restrictGroup F grp g).rows i).order then _ else 0) = _
          rw [dite_eq_left hhi_g]; rfl
        constructor
        · calc weightedPivotSumFrom F (sys.restrictGroup F grp g) hq (fun j => st j.1) (i :: rest)
              = stepPivotVal F (sys.restrictGroup F grp g) hq (fun j => st j.1) i hhi_g +
                weightedPivotSumFrom F (sys.restrictGroup F grp g) hq
                  (Function.update (fun j => st j.1) i (st i.1 + 1)) rest := hstep_grp
            _ ≤ stepPivotVal F sys hq st i.1 hi +
                weightedPivotSumFrom F sys hq (Function.update st i.1 (st i.1 + 1))
                  (List.map Subtype.val rest) := add_le_add hstep_g.1 hih.1
            _ = weightedPivotSumFrom F sys hq st (List.map Subtype.val (i :: rest)) := hstep_sys.symm
        · calc weightedPivotSumFrom F sys hq st (List.map Subtype.val (i :: rest))
              = stepPivotVal F sys hq st i.1 hi +
                weightedPivotSumFrom F sys hq (Function.update st i.1 (st i.1 + 1))
                  (List.map Subtype.val rest) := hstep_sys
            _ ≤ (stepPivotVal F (sys.restrictGroup F grp g) hq (fun j => st j.1) i hhi_g +
                  ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
                    (st j : ℝ) * contactR p (sys.rows i.1).slot (sys.rows j).slot) +
                (weightedPivotSumFrom F (sys.restrictGroup F grp g) hq
                  (Function.update (fun j => st j.1) i (st i.1 + 1)) rest +
                  (rest.map fun k => ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
                    (st j : ℝ) * contactR p (sys.rows k.1).slot (sys.rows j).slot).sum) :=
                add_le_add hstep_g.2 hih.2
            _ = (stepPivotVal F (sys.restrictGroup F grp g) hq (fun j => st j.1) i hhi_g +
                  weightedPivotSumFrom F (sys.restrictGroup F grp g) hq
                    (Function.update (fun j => st j.1) i (st i.1 + 1)) rest) +
                ((∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
                    (st j : ℝ) * contactR p (sys.rows i.1).slot (sys.rows j).slot) +
                  (rest.map fun k => ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
                    (st j : ℝ) * contactR p (sys.rows k.1).slot (sys.rows j).slot).sum) := by ring
            _ = weightedPivotSumFrom F (sys.restrictGroup F grp g) hq (fun j => st j.1) (i :: rest) +
                ((i :: rest).map fun k => ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g),
                    (st j : ℝ) * contactR p (sys.rows k.1).slot (sys.rows j).slot).sum := by
                rw [← hstep_grp, List.map_cons, List.sum_cons]
    -- Now induct over any nodup list of groups `ls : List G` starting from a state `st` that is `0`
    -- on all groups in `ls` and `(sys.rows j).order` on groups already processed.
    have hgroups : ∀ (ls : List G) (st : sys.ι → ℕ), ls.Nodup →
        (∀ j, grp j ∈ ls → st j = 0) →
        (∀ j, grp j ∉ ls → st j = (sys.rows j).order) →
        ∑ g ∈ ls.toFinset, realWeightedPivotSum F (sys.restrictGroup F grp g) q ≤
          weightedPivotSumFrom F sys hq st (ls.flatMap Lgroup) ∧
        weightedPivotSumFrom F sys hq st (ls.flatMap Lgroup) ≤
          (∑ g ∈ ls.toFinset, realWeightedPivotSum F (sys.restrictGroup F grp g) q) +
            ∑ g ∈ ls.toFinset, ∑ i ∈ Finset.univ.filter (fun i => grp i = g),
              ∑ j ∈ Finset.univ.filter (fun j => grp j ∉ ls ∨
                (grp j ∈ ls ∧ ls.idxOf (grp j) < ls.idxOf g)),
                ((sys.rows i).order : ℝ) * ((sys.rows j).order : ℝ) *
                  contactR p (sys.rows i).slot (sys.rows j).slot := by
      intro ls
      induction ls with
      | nil =>
        intro st _ _ _; simp [weightedPivotSumFrom]
      | cons g₀ rest ih =>
        intro st hnd hzero hdone
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hg₀_not, hrest_nd⟩
        rw [List.flatMap_cons]
        have hst_le : ∀ j, st j ≤ (sys.rows j).order := fun j => by
          by_cases hj : grp j ∈ g₀ :: rest
          · rw [hzero j hj]; exact Nat.zero_le _
          · rw [hdone j hj]
        have hst_g₀ : (fun j : (sys.restrictGroup F grp g₀).ι => st j.1) = fun _ => 0 :=
          funext fun j => hzero j.1 (j.2.symm ▸ List.mem_cons_self)
        -- Split `weightedPivotSumFrom` on `Lgroup g₀ ++ rest.flatMap Lgroup` using `realWeightedPivotSumFrom_append`.
        have hcount_app : ∀ j, st j + (Lgroup g₀ ++ rest.flatMap Lgroup).count j ≤ (sys.rows j).order := by
          intro j
          by_cases hj : grp j ∈ g₀ :: rest
          · rw [hzero j hj, zero_add, List.count_append, hLg_count]
            by_cases hj0 : grp j = g₀
            · rw [ite_eq_left hj0]
              have hrest0 : (rest.flatMap Lgroup).count j = 0 := by
                rw [List.count_eq_zero, List.mem_flatMap]
                rintro ⟨g, hg, hmem⟩
                rcases List.mem_map.mp hmem with ⟨⟨k, hk⟩, _, rfl⟩
                exact hg₀_not (hj0 ▸ hk ▸ hg)
              omega
            · rw [ite_eq_right hj0, zero_add]
              rw [List.mem_cons] at hj
              have hjr : grp j ∈ rest := hj.resolve_left hj0
              rw [List.count_flatMap]
              have h1 : (rest.map (List.count j ∘ Lgroup)).sum =
                  ∑ g ∈ rest.toFinset, (Lgroup g).count j :=
                (List.sum_toFinset (fun g : G => (Lgroup g).count j) hrest_nd).symm
              rw [h1, Finset.sum_eq_single (grp j)]
              · rw [hLg_count, ite_eq_left rfl]
              · intro g _ hne; rw [hLg_count, ite_eq_right (Ne.symm hne)]
              · intro h; exact (h (List.mem_toFinset.mpr hjr)).elim
          · rw [hdone j hj]
            have h0 : (Lgroup g₀ ++ rest.flatMap Lgroup).count j = 0 := by
              rw [List.count_eq_zero, List.mem_append]
              rintro (h1 | h2)
              · rcases List.mem_map.mp h1 with ⟨⟨k, hk⟩, _, rfl⟩
                exact hj (hk.symm ▸ List.mem_cons_self)
              · rcases List.mem_flatMap.mp h2 with ⟨g, hg, hmem⟩
                rcases List.mem_map.mp hmem with ⟨⟨k, hk⟩, _, rfl⟩
                exact hj (hk.symm ▸ List.mem_cons_of_mem g₀ hg)
            omega
        have happ : weightedPivotSumFrom F sys hq st (Lgroup g₀ ++ rest.flatMap Lgroup) =
            weightedPivotSumFrom F sys hq st (Lgroup g₀) +
            weightedPivotSumFrom F sys hq (fun j => st j + (Lgroup g₀).count j)
              (rest.flatMap Lgroup) := by
          rw [← realWeightedPivotSumFrom_valGroup F sys st _ hcount_app hq,
            realWeightedPivotSum_append F sys st (Lgroup g₀) (rest.flatMap Lgroup) hcount_app q,
            realWeightedPivotSumFrom_valGroup F sys st (Lgroup g₀)
              (fun j => le_trans (by rw [List.count_append]; omega) (hcount_app j)) hq,
            realWeightedPivotSumFrom_valGroup F sys (fun j => st j + (Lgroup g₀).count j)
              (rest.flatMap Lgroup)
              (fun j => by have := hcount_app j; rw [List.count_append] at this; omega) hq]
        rw [happ]
        -- Apply `hblock` to `g₀`!
        have hb0 := hblock g₀ (sys.restrictGroup F grp g₀).canonOrder st hst_le
          (fun j => by
            rw [hzero j.1 (j.2.symm ▸ List.mem_cons_self), zero_add,
              PivotSystem.canonOrder_count F (sys.restrictGroup F grp g₀) j]
            exact le_rfl)
        rw [hst_g₀, ← realWeightedPivotSum_valGroup F (sys.restrictGroup F grp g₀) hq] at hb0
        -- Compute the sum of cross-contacts over `Lgroup g₀`.
        have hsum_g₀ :
            ((sys.restrictGroup F grp g₀).canonOrder.map fun i =>
              ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g₀),
                (st j : ℝ) * contactR p (sys.rows i.1).slot (sys.rows j).slot).sum =
            ∑ i ∈ Finset.univ.filter (fun i => grp i = g₀),
              ∑ j ∈ Finset.univ.filter (fun j => grp j ∉ g₀ :: rest ∨
                (grp j ∈ g₀ :: rest ∧ (g₀ :: rest).idxOf (grp j) < (g₀ :: rest).idxOf g₀)),
                ((sys.rows i).order : ℝ) * ((sys.rows j).order : ℝ) *
                  contactR p (sys.rows i).slot (sys.rows j).slot := by
          let f : (sys.restrictGroup F grp g₀).ι → ℝ := fun i =>
            ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g₀),
              (st j : ℝ) * contactR p (sys.rows i.1).slot (sys.rows j).slot
          have hcanon_sum : ((sys.restrictGroup F grp g₀).canonOrder.map f).sum =
              ∑ i : (sys.restrictGroup F grp g₀).ι, ((sys.rows i.1).order : ℝ) * f i := by
            have h1 : ∀ (ls' : List (sys.restrictGroup F grp g₀).ι),
                ((ls'.flatMap fun i => List.replicate (sys.rows i.1).order i).map f).sum =
                (ls'.map fun i => ((sys.rows i.1).order : ℝ) * f i).sum := by
              intro ls'
              induction ls' with
              | nil => simp
              | cons a rs ihr =>
                rw [List.flatMap_cons, List.map_append, List.sum_append, ihr, List.map_replicate,
                  List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons]
            change (((Finset.univ : Finset (sys.restrictGroup F grp g₀).ι).toList.flatMap
              fun i => List.replicate (sys.rows i.1).order i).map f).sum = _
            rw [h1, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
            rfl
          rw [hcanon_sum]
          have hsub_eq : ∑ i : (sys.restrictGroup F grp g₀).ι, ((sys.rows i.1).order : ℝ) * f i =
              ∑ i ∈ Finset.univ.filter (fun i => grp i = g₀), ((sys.rows i).order : ℝ) *
                ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ g₀),
                  (st j : ℝ) * contactR p (sys.rows i).slot (sys.rows j).slot := by
            refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro i hi; exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [hsub_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [List.idxOf_cons_self]
          simp only [Nat.not_lt_zero, and_false, or_false]
          by_cases hj : grp j ∉ g₀ :: rest
          · have hne : grp j ≠ g₀ := fun h => hj (h.symm ▸ List.mem_cons_self)
            rw [ite_eq_left hne, ite_eq_left hj, hdone j hj]; ring
          · push Not at hj
            rw [ite_eq_right (not_not.mpr hj)]
            by_cases hne : grp j ≠ g₀
            · rw [ite_eq_left hne, hzero j hj]; simp
            · rw [ite_eq_right hne]
        rw [hsum_g₀] at hb0
        -- Apply IH to `rest` with updated state `st' j = st j + (Lgroup g₀).count j`.
        let st' : sys.ι → ℕ := fun j => st j + (Lgroup g₀).count j
        have hzero' : ∀ j, grp j ∈ rest → st' j = 0 := fun j hj => by
          have hne : grp j ≠ g₀ := fun h => hg₀_not (h ▸ hj)
          simp only [st', hzero j (List.mem_cons_of_mem g₀ hj), hLg_count, ite_eq_right hne]
        have hdone' : ∀ j, grp j ∉ rest → st' j = (sys.rows j).order := fun j hj => by
          by_cases hj0 : grp j = g₀
          · simp only [st', hzero j (hj0.symm ▸ List.mem_cons_self), zero_add, hLg_count, ite_eq_left hj0]
          · have hnot : grp j ∉ g₀ :: rest := by rw [List.mem_cons]; push Not; exact ⟨hj0, hj⟩
            simp only [st', hdone j hnot, hLg_count, ite_eq_right hj0, add_zero]
        have hih := ih st' hrest_nd hzero' hdone'
        rw [List.toFinset_cons, Finset.sum_insert (by rwa [List.mem_toFinset]),
          Finset.sum_insert (by rwa [List.mem_toFinset])]
        have hrest_cross :
            ∑ g ∈ rest.toFinset, ∑ i ∈ Finset.univ.filter (fun i => grp i = g),
              ∑ j ∈ Finset.univ.filter (fun j => grp j ∉ rest ∨
                (grp j ∈ rest ∧ rest.idxOf (grp j) < rest.idxOf g)),
                ((sys.rows i).order : ℝ) * ((sys.rows j).order : ℝ) *
                  contactR p (sys.rows i).slot (sys.rows j).slot =
            ∑ g ∈ rest.toFinset, ∑ i ∈ Finset.univ.filter (fun i => grp i = g),
              ∑ j ∈ Finset.univ.filter (fun j => grp j ∉ g₀ :: rest ∨
                (grp j ∈ g₀ :: rest ∧ (g₀ :: rest).idxOf (grp j) < (g₀ :: rest).idxOf g)),
                ((sys.rows i).order : ℝ) * ((sys.rows j).order : ℝ) *
                  contactR p (sys.rows i).slot (sys.rows j).slot := by
          refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun i _ => ?_
          have hg_mem : g ∈ rest := List.mem_toFinset.mp hg
          have hg_ne : g ≠ g₀ := fun h => hg₀_not (h ▸ hg_mem)
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hj0 : grp j = g₀
          · rw [hj0]
            simp only [hg₀_not, not_false_eq_true, true_or, List.mem_cons_self,
              List.idxOf_cons_self, List.idxOf_cons_ne _ hg_ne.symm, Nat.succ_pos, and_self, or_true]
          · simp only [List.mem_cons, hj0, false_or, List.idxOf_cons_ne _ (Ne.symm hj0),
              List.idxOf_cons_ne _ hg_ne.symm, Nat.succ_lt_succ_iff]
        rw [hrest_cross] at hih
        constructor <;> linarith [hb0.1, hb0.2, hih.1, hih.2]
    have hmain := hgroups gs (fun _ => 0) hgs_nd (fun _ _ => rfl) (fun j hj => (hj (hgs_mem (grp j))).elim)
    have htoF : gs.toFinset = Finset.univ := by ext g; simp [hgs_mem g]
    rw [htoF] at hmain
    rw [← realWeightedPivotSum_eq_of_count F sys L hL_count q,
      realWeightedPivotSumFrom_valGroup F sys (fun _ => 0) L
        (fun i => by rw [zero_add, hL_count i]) hq]
    -- Show the upper-bound cross-sum equals `crossContact F sys grp` (each pair `{g₁, g₂}` counted once!).
    have hcross_eq :
        ∑ g : G, ∑ i ∈ Finset.univ.filter (fun i => grp i = g),
          ∑ j ∈ Finset.univ.filter (fun j => grp j ∉ gs ∨
            (grp j ∈ gs ∧ gs.idxOf (grp j) < gs.idxOf g)),
            ((sys.rows i).order : ℝ) * ((sys.rows j).order : ℝ) *
              contactR p (sys.rows i).slot (sys.rows j).slot =
        crossContact F sys grp := by
      let W : sys.ι → sys.ι → ℝ := fun i j =>
        ((sys.rows i).order : ℝ) * ((sys.rows j).order : ℝ) *
          contactR p (sys.rows i).slot (sys.rows j).slot
      have hW_symm : ∀ i j, W i j = W j i := fun i j => by
        simp only [W, contactR_symm]; ring
      have hLHS : ∑ g : G, ∑ i ∈ Finset.univ.filter (fun i => grp i = g),
          ∑ j ∈ Finset.univ.filter (fun j => grp j ∉ gs ∨
            (grp j ∈ gs ∧ gs.idxOf (grp j) < gs.idxOf g)), W i j =
          ∑ i : sys.ι, ∑ j : sys.ι, if gs.idxOf (grp j) < gs.idxOf (grp i) then W i j else 0 := by
        have hpart : ∑ i : sys.ι, (∑ j : sys.ι,
              if gs.idxOf (grp j) < gs.idxOf (grp i) then W i j else 0) =
            ∑ g : G, ∑ i ∈ Finset.univ.filter (fun i => grp i = g),
              ∑ j : sys.ι, if gs.idxOf (grp j) < gs.idxOf (grp i) then W i j else 0 :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
        rw [hpart]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i hi => ?_
        have hgi : grp i = g := (Finset.mem_filter.mp hi).2
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hgs_mem (grp j), not_true_eq_false, false_or, true_and, hgi]
      have hLHS2 : ∑ i : sys.ι, ∑ j : sys.ι,
            (if gs.idxOf (grp j) < gs.idxOf (grp i) then W i j else 0) =
          ∑ i : sys.ι, ∑ j : sys.ι,
            (if gs.idxOf (grp i) < gs.idxOf (grp j) then W i j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : gs.idxOf (grp i) < gs.idxOf (grp j)
        · rw [ite_eq_left h, ite_eq_left h, hW_symm]
        · rw [ite_eq_right h, ite_eq_right h]
      have hadd : (∑ i : sys.ι, ∑ j : sys.ι,
            if gs.idxOf (grp j) < gs.idxOf (grp i) then W i j else 0) +
          (∑ i : sys.ι, ∑ j : sys.ι,
            if gs.idxOf (grp i) < gs.idxOf (grp j) then W i j else 0) =
          ∑ i : sys.ι, ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ grp i), W i j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hinj : gs.idxOf (grp j) = gs.idxOf (grp i) ↔ grp j = grp i := by
          constructor
          · intro heq
            have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hgs_mem (grp j)))
            have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hgs_mem (grp i)))
            rw [← h1, ← h2]; congr 1
          · intro h; rw [h]
        rcases lt_trichotomy (gs.idxOf (grp j)) (gs.idxOf (grp i)) with hlt | heq | hgt
        · have hne : grp j ≠ grp i := fun h => hlt.ne (hinj.mpr h)
          rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hne, add_zero]
        · have hEq : grp j = grp i := hinj.mp heq
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (not_not.mpr hEq), add_zero]
        · have hne : grp j ≠ grp i := fun h => hgt.ne' (hinj.mpr h)
          rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, ite_eq_left hne, zero_add]
      rw [hLHS]
      unfold crossContact
      change _ = (1 / 2 : ℝ) * ∑ i : sys.ι, ∑ j ∈ Finset.univ.filter (fun j => grp j ≠ grp i), W i j
      linarith
    rw [hcross_eq] at hmain
    constructor <;> linarith [hmain.1, hmain.2]
  -- Extend both inequalities from `ValGroup^r` to arbitrary `d : Fin r → ℝ` by continuity!
  let diff : (Fin r → ℝ) → ℝ := fun x =>
    realWeightedPivotSum F sys x - ∑ g : G, realWeightedPivotSum F (sys.restrictGroup F grp g) x
  have hcont : Continuous diff :=
    (realWeightedPivotSum_continuous F sys).sub
      (continuous_finsetSum _ fun g _ => realWeightedPivotSum_continuous F (sys.restrictGroup F grp g))
  have hdense : Dense {q : Fin r → ℝ | ∀ k, q k ∈ ValGroup p} := by
    have hset : {q : Fin r → ℝ | ∀ k, q k ∈ ValGroup p} = Set.univ.pi (fun _ : Fin r => ValGroup p) := by
      ext q; simp
    rw [hset]
    exact dense_pi Set.univ fun _ _ => valGroup_dense p
  have hmem_Icc : diff d ∈ Set.Icc 0 (crossContact F sys grp) := by
    have hcl : IsClosed (diff ⁻¹' Set.Icc 0 (crossContact F sys grp)) :=
      isClosed_Icc.preimage hcont
    have hsub : {q : Fin r → ℝ | ∀ k, q k ∈ ValGroup p} ⊆
        diff ⁻¹' Set.Icc 0 (crossContact F sys grp) := fun q hq => hval q hq
    have hcl_sub : closure {q : Fin r → ℝ | ∀ k, q k ∈ ValGroup p} ⊆
        diff ⁻¹' Set.Icc 0 (crossContact F sys grp) := hcl.closure_subset_iff.mpr hsub
    rw [hdense.closure_eq] at hcl_sub
    exact hcl_sub trivial
  exact hmem_Icc

/-- Isolated-slot lower bound (`eq:E1separate`, `spectral-main.tex` L1117–1118):
dropping all cross-slot interactions can only decrease the weighted pivot sum. -/
theorem isolated_slots_lower_bound {r : ℕ} (sys : PivotSystem F r) (d : Fin r → ℝ) :
    let S : Finset ℤ := Finset.univ.image (fun i : sys.ι => (sys.rows i).slot)
    ∑ s : S, realWeightedPivotSum F (sys.restrictGroup F
        (fun i : sys.ι => (⟨(sys.rows i).slot, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : S)) s) d ≤
      realWeightedPivotSum F sys d := by
  intro S
  let grp : sys.ι → S := fun i => ⟨(sys.rows i).slot, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have h := (separate_slots_pointwise F sys grp (fun i j hij hEq => hij (Subtype.ext hEq)) d).1
  linarith

/-- Integrated separating-slots inequality (`eq:E1separate`, `spectral-main.tex` L1104–1118):
if `D_all`, `D_grp g`, and `C_cr` satisfy the pointwise bounds on `[1, p)` and are integrable
against `du / u^2`, then `0 ≤ ∫ D_all dR - ∑_g ∫ D_grp g dR ≤ ∫ C_cr dR`, and in particular
subtracting `(1/2) C_p^0` gives `G_v ≥ ∑_g D_{v,g}^0 - C_p^0 / 2`. -/
theorem separate_slots_integral (p : Nat.Primes) {G : Type*} [Fintype G]
    (D_all : ℝ → ℝ) (D_grp : G → ℝ → ℝ) (C_cr : ℝ → ℝ)
    (h_int_all : IntervalIntegrable (fun u => D_all u / u ^ 2) MeasureTheory.volume 1 p.val)
    (h_int_grp : ∀ g, IntervalIntegrable (fun u => D_grp g u / u ^ 2) MeasureTheory.volume 1 p.val)
    (h_int_cr : IntervalIntegrable (fun u => C_cr u / u ^ 2) MeasureTheory.volume 1 p.val)
    (h_lo : ∀ u ∈ Set.Icc (1 : ℝ) p.val, 0 ≤ D_all u - ∑ g : G, D_grp g u)
    (h_hi : ∀ u ∈ Set.Icc (1 : ℝ) p.val, D_all u - ∑ g : G, D_grp g u ≤ C_cr u) :
    0 ≤ (∫ u in (1 : ℝ)..(p.val : ℝ), D_all u / u ^ 2) -
          ∑ g : G, (∫ u in (1 : ℝ)..(p.val : ℝ), D_grp g u / u ^ 2) ∧
    (∫ u in (1 : ℝ)..(p.val : ℝ), D_all u / u ^ 2) -
          ∑ g : G, (∫ u in (1 : ℝ)..(p.val : ℝ), D_grp g u / u ^ 2) ≤
      ∫ u in (1 : ℝ)..(p.val : ℝ), C_cr u / u ^ 2 := by
  have h1p : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have hsum_int_pt : IntervalIntegrable (fun u => ∑ g : G, D_grp g u / u ^ 2)
      MeasureTheory.volume 1 p.val :=
    (IntervalIntegrable.sum (s := Finset.univ) fun g _ => h_int_grp g).congr fun u _ =>
      Finset.sum_apply u Finset.univ (fun g u => D_grp g u / u ^ 2)
  have hsum_int : IntervalIntegrable (fun u => (∑ g : G, D_grp g u) / u ^ 2)
      MeasureTheory.volume 1 p.val :=
    hsum_int_pt.congr fun u _ => (Finset.sum_div _ _ _).symm
  have hdiff_eq : (∫ u in (1 : ℝ)..(p.val : ℝ), D_all u / u ^ 2) -
        ∑ g : G, (∫ u in (1 : ℝ)..(p.val : ℝ), D_grp g u / u ^ 2) =
      ∫ u in (1 : ℝ)..(p.val : ℝ), (D_all u - ∑ g : G, D_grp g u) / u ^ 2 := by
    rw [← intervalIntegral.integral_finsetSum fun g _ => h_int_grp g,
      ← intervalIntegral.integral_sub h_int_all hsum_int_pt]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← Finset.sum_div, sub_div]
  have hdiff_int : IntervalIntegrable (fun u => (D_all u - ∑ g : G, D_grp g u) / u ^ 2)
      MeasureTheory.volume 1 p.val :=
    (h_int_all.sub hsum_int).congr fun u _ => (sub_div _ _ _).symm
  rw [hdiff_eq]
  constructor
  · have h0 := intervalIntegral.integral_mono_on h1p intervalIntegrable_const hdiff_int
      fun u hu => div_nonneg (h_lo u hu) (sq_nonneg u)
    simpa using h0
  · exact intervalIntegral.integral_mono_on h1p hdiff_int h_int_cr
      fun u hu => div_le_div_of_nonneg_right (h_hi u hu) (sq_nonneg u)

end PivotElimination

/-! ## Section 4: First-Order Differential `∂`, Polynomial Rules, and Isolated Layers (`lem:E1layers`) -/

section FirstTwoLayers

variable {p : Nat.Primes} (F : Fontaine p)

/-! ### 4.1. Intrinsic differential `∂t` and compatibility with `Fontaine.D` -/

/-- Lift of `F.dual : F.A →+* DualNumber ℂ_[p]` to `A[1/p]`. -/
def dualAinvp : Ainvp F →+* DualNumber ℂ_[p] :=
  IsLocalization.Away.lift (p.val : F.A) (g := F.dual) (by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, F.fst_dual, map_natCast, isUnit_iff_ne_zero]
    exact norm_pos_iff.mp (Fontaine.normP_pos p))

lemma dualAinvp_toAinvp (a : F.A) : dualAinvp F (toAinvp F a) = F.dual a :=
  IsLocalization.Away.lift_eq (p.val : F.A) _ a

lemma fst_dualAinvp (x : Ainvp F) : (dualAinvp F x).fst = θZInvp F 0 x := by
  have heq : (TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp (dualAinvp F) = θZInvp F 0 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p.val : F.A))
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      TrivSqZeroExt.fstHom_apply, dualAinvp_toAinvp, F.fst_dual, θZInvp_toAinvp, θZ_zero]
  exact RingHom.congr_fun heq x

/-- Factor `F.dual` through `H_{0, 2} = A[1/p] / (ξ²)`. -/
def dualH : H F 0 2 →+* DualNumber ℂ_[p] :=
  Ideal.Quotient.lift (Ideal.span {(toAinvp F (ξZ F 0)) ^ 2}) (dualAinvp F) (by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨y, rfl⟩
    rw [map_mul, map_pow, dualAinvp_toAinvp, ξZ_zero]
    have hsq0 : (F.dual F.param) ^ 2 = 0 := by
      rw [sq]
      apply TrivSqZeroExt.ext
      · simp [F.fst_dual, F.θ_param]
      · simp [F.fst_dual, F.θ_param]
    rw [hsq0, zero_mul])

lemma dualH_mkH (x : Ainvp F) : dualH F (mkH F 0 2 x) = dualAinvp F x := rfl

lemma dualH_ofAH (a : F.A) : dualH F (ofAH F 0 2 a) = F.dual a :=
  dualAinvp_toAinvp F a

lemma fst_dualH (z : H F 0 2) : (dualH F z).fst = evH F 0 (by omega) z := by
  obtain ⟨x, rfl⟩ := mkH_surjective F 0 2 z
  rw [dualH_mkH, evH_mkH, fst_dualAinvp]

/-- Helper: `redH F s hb z = 0 ↔ evH F s hb z = 0` for `1 ≤ b`. -/
lemma redH_one_eq_zero_iff_evH (s : ℤ) {b : ℕ} (hb : 1 ≤ b) (z : H F s b) :
    redH F s hb z = 0 ↔ evH F s hb z = 0 := by
  obtain ⟨x, rfl⟩ := mkH_surjective F s b z
  rw [redH_eq_zero_iff_exists_xi_pow F s hb, evH_mkH, θZInvp_eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    have h1 := congrArg (evH F s hb) hw
    rw [evH_mkH, evH_mkH, pow_one, map_mul, θZInvp_toAinvp, θZ_ξZ_self, zero_mul] at h1
    exact (θZInvp_eq_zero_iff F s x).mp h1
  · rintro ⟨w, rfl⟩
    exact ⟨w, by rw [pow_one]⟩

/-- Every algebraic lift `t̃ ∈ H_{0, 2}` has zero dual part under `dualH`. -/
theorem dualH_algebraicLiftH {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (t : K) :
    dualH F (algebraicLiftH F 0 (by omega) σ t) = TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p] (σ t) := by
  set z := dualH F (algebraicLiftH F 0 (by omega) σ t)
  have hfst : z.fst = σ t := by
    rw [fst_dualH, algebraicLiftH_ev]
  set δ : DualNumber ℂ_[p] := z - TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p] (σ t)
  have hδ_fst : δ.fst = 0 := by simp [δ, hfst]
  have hδ_sq : δ ^ 2 = 0 := by
    rw [sq]
    apply TrivSqZeroExt.ext
    · simp [hδ_fst]
    · simp [hδ_fst]
  have hz_eq : z = TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p] (σ t) + δ := by simp [δ]
  let P : ℚ[X] := minpoly ℚ t
  have hP_int : IsIntegral ℚ t := (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
  have hP_sep : P.Separable := (minpoly.irreducible hP_int).separable
  have hP_eval_K : (P.map (algebraMap ℚ K)).eval t = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  let φ : K →+* DualNumber ℂ_[p] := (dualH F).comp (algebraicLiftH F 0 (by omega) σ)
  have hφ_rat : φ.comp (algebraMap ℚ K) = algebraMap ℚ (DualNumber ℂ_[p]) :=
    RingHom.ext fun q => by
      have hden_unit : IsUnit ((q.den : ℕ) : DualNumber ℂ_[p]) := by
        rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
        have hfst : (((q.den : ℕ) : DualNumber ℂ_[p])).fst = (q.den : ℂ_[p]) := by
          change (TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]) ((q.den : ℕ) : DualNumber ℂ_[p]) = _
          exact map_natCast _ _
        rw [hfst]
        exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr q.den_nz)
      apply hden_unit.mul_right_cancel
      have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
      have hL : φ (algebraMap ℚ K q) * ((q.den : ℕ) : DualNumber ℂ_[p]) = (q.num : DualNumber ℂ_[p]) := by
        rw [← map_natCast φ q.den, ← map_mul, ← map_natCast (algebraMap ℚ K) q.den, ← map_mul,
          hq_mul, map_intCast, map_intCast]
      have hR : algebraMap ℚ (DualNumber ℂ_[p]) q * ((q.den : ℕ) : DualNumber ℂ_[p]) =
          (q.num : DualNumber ℂ_[p]) := by
        rw [← map_natCast (algebraMap ℚ (DualNumber ℂ_[p])) q.den, ← map_mul, hq_mul, map_intCast]
      exact hL.trans hR.symm
  have hP_eval_z : (P.map (algebraMap ℚ (DualNumber ℂ_[p]))).eval z = 0 := by
    have h1 := congrArg φ hP_eval_K
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂, hφ_rat, ← Polynomial.eval_map] at h1
    exact h1
  rw [hz_eq, eval_add_of_sq_zero _ _ _ hδ_sq] at hP_eval_z
  have h_inl_rat : (TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).comp (algebraMap ℚ ℂ_[p]) =
      algebraMap ℚ (DualNumber ℂ_[p]) := rfl
  have hP_eval_σ : (P.map (algebraMap ℚ ℂ_[p])).eval (σ t) = 0 := by
    have hσ_rat : σ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ_[p] := RingHom.ext fun q => by
      change σ (q : K) = (q : ℂ_[p]); rw [map_ratCast]
    have h1 := congrArg σ hP_eval_K
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂, hσ_rat, ← Polynomial.eval_map] at h1
    exact h1
  have hP_inl : (P.map (algebraMap ℚ (DualNumber ℂ_[p]))).eval (TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p] (σ t)) = 0 := by
    have h1 := congrArg (TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]) hP_eval_σ
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂, h_inl_rat, ← Polynomial.eval_map] at h1
    exact h1
  have hPd_inl : ((P.map (algebraMap ℚ (DualNumber ℂ_[p]))).derivative).eval
      (TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p] (σ t)) =
      TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p] ((P.derivative.map (algebraMap ℚ ℂ_[p])).eval (σ t)) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← h_inl_rat, ← Polynomial.hom_eval₂,
      ← Polynomial.eval_map]
  rw [hP_inl, zero_add, hPd_inl] at hP_eval_z
  have hsnd := congrArg TrivSqZeroExt.snd hP_eval_z
  simp only [TrivSqZeroExt.snd_zero, DualNumber.snd_mul, TrivSqZeroExt.inlHom_apply,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, hδ_fst, mul_zero, add_zero] at hsnd
  have hderiv_ne : (P.derivative.map (algebraMap ℚ ℂ_[p])).eval (σ t) ≠ 0 := by
    have hcop : IsCoprime (P.map (algebraMap ℚ ℂ_[p])) (P.derivative.map (algebraMap ℚ ℂ_[p])) := by
      have hs : (P.map (algebraMap ℚ ℂ_[p])).Separable := hP_sep.map
      rwa [Polynomial.Separable, Polynomial.derivative_map] at hs
    rcases hcop with ⟨a, b, hab⟩
    intro h0
    have h1 := congrArg (Polynomial.eval (σ t)) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hP_eval_σ, h0,
      mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hδ_snd : δ.snd = 0 := (mul_eq_zero.mp hsnd).resolve_left hderiv_ne
  apply TrivSqZeroExt.ext
  · simp [hfst]
  · simp only [TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.snd_inl]
    have h1 : δ.snd = z.snd := by simp [δ]
    rwa [← h1]

/-- Intrinsic first-order differential `∂t = θ((t̃ - ⟨t⟩) / ξ)` (`spectral-main.tex` L1127). -/
def partialDiff {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (t : K) : ℂ_[p] :=
  layerEval F 0 (b := 2) (j := 1) (by omega)
    (algebraicLiftH F 0 (by omega) σ t - ofAH F 0 2 (F.bracket (σ t)))

/-- Exact compatibility with `Fontaine.D`: for integral `t`, `∂t = F.D (σ t)` with matching sign. -/
theorem partialDiff_eq_Fontaine_D {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) {t : K} (ht : ‖σ t‖ ≤ 1) :
    partialDiff F σ t = F.D (σ t) := by
  set diffH : H F 0 2 := algebraicLiftH F 0 (by omega) σ t - ofAH F 0 2 (F.bracket (σ t))
  have hev0 : evH F 0 (by omega) diffH = 0 := by
    simp only [diffH, map_sub, algebraicLiftH_ev, evH_ofAH, θZ_zero, F.bracket_spec ht, sub_self]
  have hred0 : redH F 0 (by omega : 1 ≤ 2) diffH = 0 :=
    (redH_one_eq_zero_iff_evH F 0 (by omega) diffH).mpr hev0
  obtain ⟨w, hw⟩ := (redH_eq_zero_iff_exists_xi_pow F 0 (by omega : 1 ≤ 2) diffH).mp hred0
  have hpart : partialDiff F σ t = θZInvp F 0 w := by
    unfold partialDiff
    change layerEval F 0 (b := 2) (j := 1) (by omega) diffH = _
    rw [hw, layerEval_mk_xi_pow]
  have hdual_lhs : (dualH F diffH).snd = -F.D (σ t) := by
    simp only [diffH, map_sub, dualH_algebraicLiftH, dualH_ofAH, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.snd_inl, F.D_of ht, zero_sub]
  have hdual_rhs : (dualH F diffH).snd = -θZInvp F 0 w := by
    rw [hw, dualH_mkH, pow_one, map_mul, dualAinvp_toAinvp, ξZ_zero, DualNumber.snd_mul,
      F.fst_dual, F.θ_param, zero_mul, zero_add, F.snd_dual_param, fst_dualAinvp, neg_one_mul]
  rw [hpart]
  exact neg_injective (hdual_rhs.symm.trans hdual_lhs)

/-- Exact evaluation `F.D p = 1` (since `F.param = p - ⟨p⟩` and `snd (F.dual F.param) = -1`). -/
theorem D_p_eq_one : F.D (p.val : ℂ_[p]) = 1 := by
  have hp_le : ‖(p.val : ℂ_[p])‖ ≤ 1 := by
    rw [norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast p.prop.one_le)
  have h1 : (F.dual F.param).snd = (F.dual ((p.val : F.A) - F.bracket (p.val : ℂ_[p]))).snd := rfl
  rw [F.snd_dual_param, map_sub, map_natCast, TrivSqZeroExt.snd_sub, F.D_of hp_le] at h1
  have hnat0 : ((p.val : DualNumber ℂ_[p])).snd = 0 := by simp
  rw [hnat0, zero_sub] at h1
  exact neg_injective h1.symm

/-- Changing the multiplicative bracket of `t` changes `∂t` by an element of `t · 𝒪_{ℂ_p}`
(`spectral-main.tex` L1130–1135). -/
theorem partialDiff_bracket_change {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) {t : K} (_ht : ‖σ t‖ ≤ 1) {b₁ b₂ : F.A}
    (hb₁ : b₁ ∈ F.T) (hb₂ : b₂ ∈ F.T) (hθ₁ : F.θ b₁ = σ t) (hθ₂ : F.θ b₂ = σ t) :
    ‖layerEval F 0 (b := 2) (j := 1) (by omega)
        (algebraicLiftH F 0 (by omega) σ t - ofAH F 0 2 b₁) -
      layerEval F 0 (b := 2) (j := 1) (by omega)
        (algebraicLiftH F 0 (by omega) σ t - ofAH F 0 2 b₂)‖ ≤ ‖σ t‖ := by
  by_cases h0 : σ t = 0
  · have hb10 : b₁ = 0 := F.T_zero_of hb₁ (hθ₁.trans h0)
    have hb20 : b₂ = 0 := F.T_zero_of hb₂ (hθ₂.trans h0)
    rw [hb10, hb20, sub_self, norm_zero]
    exact norm_nonneg _
  · have hle : ‖F.θ b₁‖ ≤ ‖F.θ b₂‖ := by rw [hθ₁, hθ₂]
    obtain ⟨u, hu⟩ := F.T_dvd hb₂ hb₁ hle
    have hθu : F.θ u = 1 := by
      have h1 := congrArg F.θ hu
      rw [map_mul, hθ₁, hθ₂] at h1
      exact mul_left_cancel₀ h0 (by rw [← h1, mul_one])
    have hu_sub : F.θ (u - 1) = 0 := by rw [map_sub, hθu, map_one, sub_self]
    obtain ⟨q, hq⟩ := F.ker _ hu_sub
    have hdiff_A : b₂ - b₁ = F.param * (-q * b₂) := by
      have hu1 : u = 1 + F.param * q := eq_add_of_sub_eq' hq
      rw [hu, hu1]; ring
    have hev2 : redH F 0 (by omega : 1 ≤ 2)
        (algebraicLiftH F 0 (by omega) σ t - ofAH F 0 2 b₂) = 0 :=
      (redH_one_eq_zero_iff_evH F 0 (by omega) _).mpr (by
        simp [algebraicLiftH_ev, evH_ofAH, θZ_zero, hθ₂])
    have hsub_H : (algebraicLiftH F 0 (by omega) σ t - ofAH F 0 2 b₁) =
        (algebraicLiftH F 0 (by omega) σ t - ofAH F 0 2 b₂) + ofAH F 0 2 (b₂ - b₁) := by
      rw [map_sub]; ring
    have hred_diff : redH F 0 (by omega : 1 ≤ 2) (ofAH F 0 2 (b₂ - b₁)) = 0 :=
      (redH_one_eq_zero_iff_evH F 0 (by omega) _).mpr (by
        rw [evH_ofAH, θZ_zero, map_sub, hθ₂, hθ₁, sub_self])
    rw [hsub_H, layerEval_add F 0 (by omega) hev2 hred_diff, add_sub_cancel_left]
    have harg : ofAH F 0 2 (b₂ - b₁) = mkH F 0 2 (toAinvp F (ξZ F 0) ^ 1 * toAinvp F (-q * b₂)) := by
      rw [hdiff_A, pow_one]
      change mkH F 0 2 (toAinvp F (ξZ F 0 * (-q * b₂))) = _
      rw [map_mul]
    rw [harg, layerEval_mk_xi_pow, θZInvp_toAinvp, θZ_zero, map_mul, map_neg, hθ₂,
      norm_mul, norm_neg]
    calc ‖F.θ q‖ * ‖σ t‖ ≤ 1 * ‖σ t‖ := mul_le_mul_of_nonneg_right (F.norm_le q) (norm_nonneg _)
      _ = ‖σ t‖ := one_mul _

/-! ### 4.2. Differential, polynomial, and quotient rules for `F.D` -/

private lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by linarith)

lemma norm_intCast_le_one (F : Fontaine p) (n : ℤ) : ‖(n : ℂ_[p])‖ ≤ 1 := by
  have h1 : (n : ℂ_[p]) = F.θ (n : F.A) := by simp
  rw [h1]
  exact F.norm_le _

lemma norm_natCast_le_one (F : Fontaine p) (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 := by
  simpa using norm_intCast_le_one F (n : ℤ)

/-- Every integer has integral defect `‖F.D n‖ ≤ 1`. -/
lemma norm_D_intCast_le_one (n : ℤ) : ‖F.D (n : ℂ_[p])‖ ≤ 1 := by
  have hle := norm_intCast_le_one F n
  have hmem : F.dual (F.bracket (n : ℂ_[p]) - (n : F.A)) ∈ F.dual.range := ⟨_, rfl⟩
  have hfst : (F.dual (F.bracket (n : ℂ_[p]) - (n : F.A))).fst = 0 := by
    rw [F.fst_dual, map_sub, F.bracket_spec hle, map_intCast, sub_self]
  have hbd := F.range_bound hmem hfst
  have hsnd : (F.dual (F.bracket (n : ℂ_[p]) - (n : F.A))).snd = F.D (n : ℂ_[p]) := by
    rw [map_sub, map_intCast, TrivSqZeroExt.snd_sub, F.D_of hle]
    have h0 : ((n : DualNumber ℂ_[p])).snd = 0 := by simp
    rw [h0, sub_zero]
  rwa [hsnd] at hbd

lemma norm_D_natCast_le_one (n : ℕ) : ‖F.D (n : ℂ_[p])‖ ≤ 1 := by
  simpa using norm_D_intCast_le_one F (n : ℤ)

lemma norm_D_neg_add_le (x : ℂ_[p]) : ‖F.D (-x) + F.D x‖ ≤ ‖x‖ := by
  have h := F.D_add x (-x)
  rw [add_neg_cancel, F.D_zero, norm_neg, max_self, zero_sub,
    show -F.D x - F.D (-x) = -(F.D (-x) + F.D x) by ring, norm_neg] at h
  exact h

lemma norm_D_sub_le (x y : ℂ_[p]) : ‖F.D (x - y) - F.D x + F.D y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := F.D_add (x - y) y
  rw [sub_add_cancel] at h
  have hnorm : max ‖x - y‖ ‖y‖ ≤ max ‖x‖ ‖y‖ := by
    refine max_le ?_ (le_max_right _ _)
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (by rw [norm_neg])
  have hrew : F.D (x - y) - F.D x + F.D y = -(F.D x - F.D (x - y) - F.D y) := by ring
  rw [hrew, norm_neg]
  exact h.trans hnorm

/-- Power rule for `F.D`: `‖F.D (x^n) - n · x^{n-1} · F.D x‖ ≤ ‖x‖^n`. -/
lemma norm_D_pow_sub_le (n : ℕ) (x : ℂ_[p]) :
    ‖F.D (x ^ n) - (n : ℂ_[p]) * x ^ (n - 1) * F.D x‖ ≤ ‖x‖ ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero]
    simpa using norm_D_natCast_le_one F 1
  | succ n ih =>
    cases n with
    | zero =>
      simp
    | succ n =>
      have hmul := F.D_mul x (x ^ (n + 1))
      rw [← pow_succ', norm_pow] at hmul
      have hterm : F.D (x ^ (n + 2)) - ((n + 2 : ℕ) : ℂ_[p]) * x ^ (n + 1) * F.D x =
          (F.D (x ^ (n + 2)) - x * F.D (x ^ (n + 1)) - x ^ (n + 1) * F.D x) +
          x * (F.D (x ^ (n + 1)) - ((n + 1 : ℕ) : ℂ_[p]) * x ^ n * F.D x) := by
        push_cast; rw [pow_succ' x n]; ring
      change ‖F.D (x ^ (n + 2)) - ((n + 2 : ℕ) : ℂ_[p]) * x ^ (n + 1) * F.D x‖ ≤ ‖x‖ ^ (n + 2)
      rw [hterm]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rwa [← pow_succ'] at hmul
      · rw [norm_mul]
        calc ‖x‖ * ‖F.D (x ^ (n + 1)) - ((n + 1 : ℕ) : ℂ_[p]) * x ^ n * F.D x‖
            ≤ ‖x‖ * ‖x‖ ^ (n + 1) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
          _ = ‖x‖ ^ (n + 2) := (pow_succ' ‖x‖ (n + 1)).symm

/-- Finite-sum rule for `F.D` on integral elements: if `∀ i ∈ s, ‖f i‖ ≤ 1`, then
`‖F.D (∑ i ∈ s, f i) - ∑ i ∈ s, F.D (f i)‖ ≤ 1`. -/
lemma norm_D_sum_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ_[p])
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖F.D (∑ i ∈ s, f i) - ∑ i ∈ s, F.D (f i)‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum_le : ‖∑ i ∈ s', f i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
    have hadd := F.D_add (f a) (∑ i ∈ s', f i)
    have hsplit : F.D (f a + ∑ i ∈ s', f i) - (F.D (f a) + ∑ i ∈ s', F.D (f i)) =
        (F.D (f a + ∑ i ∈ s', f i) - F.D (f a) - F.D (∑ i ∈ s', f i)) +
        (F.D (∑ i ∈ s', f i) - ∑ i ∈ s', F.D (f i)) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hadd.trans (max_le (hf a (Finset.mem_insert_self a s')) hsum_le)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

/-- General polynomial rule for `F.D` (`a274721-audit/application.md` L60–64):
for any polynomial `P ∈ ℂ_[p][X]` with integral coefficients (`∀ i, ‖P.coeff i‖ ≤ 1`)
and any integral `x` (`‖x‖ ≤ 1`),
`‖F.D (P.eval x) - P.derivative.eval x * F.D x - ∑ i ∈ P.support, F.D (P.coeff i) * x ^ i‖ ≤ 1`. -/
theorem norm_D_eval_poly_le (P : (ℂ_[p])[X]) (hP : ∀ i, ‖P.coeff i‖ ≤ 1)
    {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    ‖F.D (P.eval x) - P.derivative.eval x * F.D x -
      ∑ i ∈ P.support, F.D (P.coeff i) * x ^ i‖ ≤ 1 := by
  have heval : P.eval x = ∑ i ∈ P.support, P.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum]; rfl
  have hderiv : P.derivative.eval x * F.D x =
      ∑ i ∈ P.support, P.coeff i * ((i : ℂ_[p]) * x ^ (i - 1) * F.D x) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    have hsupp_sub : P.support ⊆ Finset.range (P.natDegree + 1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
    have hrhs : ∑ i ∈ P.support, P.coeff i * ((i : ℂ_[p]) * x ^ (i - 1) * F.D x) =
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((i : ℂ_[p]) * x ^ (i - 1) * F.D x) :=
      Finset.sum_subset hsupp_sub fun i _ hi => by
        rw [Polynomial.notMem_support_iff.mp hi, zero_mul]
    rw [hrhs]
    conv_rhs => rw [Finset.sum_range_succ']
    have hzero0 : P.coeff 0 * ((0 : ℂ_[p]) * x ^ (0 - 1) * F.D x) = 0 := by ring
    rw [Nat.cast_zero, hzero0, add_zero]
    have hrange_eq : ∑ i ∈ Finset.range (P.derivative.natDegree + 1),
          P.derivative.coeff i * x ^ i * F.D x =
        ∑ i ∈ Finset.range P.natDegree, P.derivative.coeff i * x ^ i * F.D x := by
      rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
      · have hP0 : P.derivative = 0 := by
          obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
          exact Polynomial.derivative_C
        rw [h0, hP0]; simp
      · have hle : P.derivative.natDegree + 1 ≤ P.natDegree := by
          have := Polynomial.natDegree_derivative_le P
          omega
        exact Finset.sum_subset (Finset.range_mono hle) fun i _ hi => by
          rw [Finset.mem_range] at hi
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show P.derivative.natDegree < i by omega)]
    rw [hrange_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_cancel, Polynomial.coeff_derivative]; push_cast; ring
  rw [heval, hderiv]
  have hsum_err := norm_D_sum_sub_le F P.support (fun i => P.coeff i * x ^ i) (fun i _ => by
    rw [norm_mul, norm_pow]
    exact mul_le_one_of_le_one (hP i) (pow_nonneg (norm_nonneg _) i) (pow_le_one₀ (norm_nonneg _) hx))
  have hterm_err : ∀ i ∈ P.support,
      ‖F.D (P.coeff i * x ^ i) - P.coeff i * ((i : ℂ_[p]) * x ^ (i - 1) * F.D x) -
        F.D (P.coeff i) * x ^ i‖ ≤ 1 := by
    intro i _
    have hm := F.D_mul (P.coeff i) (x ^ i)
    have hp := norm_D_pow_sub_le F i x
    have hrew : F.D (P.coeff i * x ^ i) - P.coeff i * ((i : ℂ_[p]) * x ^ (i - 1) * F.D x) -
        F.D (P.coeff i) * x ^ i =
        (F.D (P.coeff i * x ^ i) - P.coeff i * F.D (x ^ i) - x ^ i * F.D (P.coeff i)) +
        P.coeff i * (F.D (x ^ i) - (i : ℂ_[p]) * x ^ (i - 1) * F.D x) := by ring
    rw [hrew]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hm.trans (by
        rw [norm_pow]
        exact mul_le_one_of_le_one (hP i) (pow_nonneg (norm_nonneg _) i) (pow_le_one₀ (norm_nonneg _) hx))
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
        (mul_le_one_of_le_one (hP i) (pow_nonneg (norm_nonneg _) i) (pow_le_one₀ (norm_nonneg _) hx))
  have hsplit :
      F.D (∑ i ∈ P.support, P.coeff i * x ^ i) -
        ∑ i ∈ P.support, P.coeff i * ((i : ℂ_[p]) * x ^ (i - 1) * F.D x) -
        ∑ i ∈ P.support, F.D (P.coeff i) * x ^ i =
      (F.D (∑ i ∈ P.support, P.coeff i * x ^ i) - ∑ i ∈ P.support, F.D (P.coeff i * x ^ i)) +
      ∑ i ∈ P.support, (F.D (P.coeff i * x ^ i) -
        P.coeff i * ((i : ℂ_[p]) * x ^ (i - 1) * F.D x) - F.D (P.coeff i) * x ^ i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsum_err
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one hterm_err))

/-- Integer-polynomial rule (`a274721-audit/application.md` L60–64):
if `P ∈ ℤ[X]` vanishes at an integral `x ∈ ℂ_[p]` (`‖x‖ ≤ 1`), then `‖P'(x) · F.D x‖ ≤ 1`. -/
theorem norm_deriv_mul_D_le_one_of_int_poly (P : ℤ[X]) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1)
    (hroot : (P.map (Int.castRingHom ℂ_[p])).eval x = 0) :
    ‖(P.derivative.map (Int.castRingHom ℂ_[p])).eval x * F.D x‖ ≤ 1 := by
  let Q : (ℂ_[p])[X] := P.map (Int.castRingHom ℂ_[p])
  have hQ_int : ∀ i, ‖Q.coeff i‖ ≤ 1 := fun i => by
    rw [Polynomial.coeff_map]; exact norm_intCast_le_one F _
  have hmain := norm_D_eval_poly_le F Q hQ_int hx
  rw [hroot, F.D_zero, zero_sub] at hmain
  have hcoeff_sum : ‖∑ i ∈ Q.support, F.D (Q.coeff i) * x ^ i‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [Polynomial.coeff_map, norm_mul, norm_pow]
    exact mul_le_one_of_le_one (norm_D_intCast_le_one F _) (pow_nonneg (norm_nonneg _) i)
      (pow_le_one₀ (norm_nonneg _) hx)
  have hrew : (P.derivative.map (Int.castRingHom ℂ_[p])).eval x * F.D x =
      -((-(Q.derivative.eval x * F.D x) - ∑ i ∈ Q.support, F.D (Q.coeff i) * x ^ i) +
        ∑ i ∈ Q.support, F.D (Q.coeff i) * x ^ i) := by
    rw [← Polynomial.derivative_map]; ring
  rw [hrew, norm_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hmain hcoeff_sum)

/-- General integral-polynomial root rule: if `P ∈ ℂ_[p][X]` has integral coefficients with
`∀ i, ‖F.D (P.coeff i)‖ ≤ M` (`1 ≤ M`) and `P.eval x = 0` (`‖x‖ ≤ 1`), then `‖P'(x) · F.D x‖ ≤ M`. -/
theorem norm_deriv_mul_D_le_of_poly (P : (ℂ_[p])[X]) (hP : ∀ i, ‖P.coeff i‖ ≤ 1)
    {M : ℝ} (hM : 1 ≤ M) (hPD : ∀ i, ‖F.D (P.coeff i)‖ ≤ M)
    {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hroot : P.eval x = 0) :
    ‖P.derivative.eval x * F.D x‖ ≤ M := by
  have hmain := norm_D_eval_poly_le F P hP hx
  rw [hroot, F.D_zero, zero_sub] at hmain
  have hcoeff_sum : ‖∑ i ∈ P.support, F.D (P.coeff i) * x ^ i‖ ≤ M := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by linarith) fun i _ => ?_
    rw [norm_mul, norm_pow]
    calc ‖F.D (P.coeff i)‖ * ‖x‖ ^ i ≤ M * 1 :=
          mul_le_mul (hPD i) (pow_le_one₀ (norm_nonneg _) hx) (pow_nonneg (norm_nonneg _) i) (by linarith)
      _ = M := mul_one M
  have hrew : P.derivative.eval x * F.D x =
      -((-(P.derivative.eval x * F.D x) - ∑ i ∈ P.support, F.D (P.coeff i) * x ^ i) +
        ∑ i ∈ P.support, F.D (P.coeff i) * x ^ i) := by ring
  rw [hrew, norm_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hmain.trans hM) hcoeff_sum)

/-- Unramified integral root corollary: if `P ∈ ℤ[X]`, `P(x) = 0`, `‖x‖ ≤ 1`, and `‖P'(x)‖ = 1`,
then `‖F.D x‖ ≤ 1`. -/
theorem norm_D_le_one_of_unram_int_root (P : ℤ[X]) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1)
    (hroot : (P.map (Int.castRingHom ℂ_[p])).eval x = 0)
    (hunram : ‖(P.derivative.map (Int.castRingHom ℂ_[p])).eval x‖ = 1) :
    ‖F.D x‖ ≤ 1 := by
  have h := norm_deriv_mul_D_le_one_of_int_poly F P hx hroot
  rwa [norm_mul, hunram, one_mul] at h

/-- Quotient rule for `F.D` (`a274721-audit/application.md` L76–83):
if `B * t = A` with `‖B‖ ≤ 1` and `‖t‖ ≤ 1`, then `‖B · F.D t - (F.D A - t · F.D B)‖ ≤ 1`. -/
theorem norm_mul_D_quotient_le {A B t : ℂ_[p]} (hB : ‖B‖ ≤ 1) (ht : ‖t‖ ≤ 1) (heq : B * t = A) :
    ‖B * F.D t - (F.D A - t * F.D B)‖ ≤ 1 := by
  have h := F.D_mul B t
  rw [heq] at h
  have hrew : B * F.D t - (F.D A - t * F.D B) = -(F.D A - B * F.D t - t * F.D B) := by ring
  rw [hrew, norm_neg]
  exact h.trans (mul_le_one_of_le_one hB (norm_nonneg _) ht)

/-! ### 4.3. Isolated-layer functions `I₁`, `I₂` and `lem:E1layers` -/

/-- Order-1 isolated-layer lower-bound function `I₁(x) = min(x/2, c - x/2)` (`lem:E1layers`). -/
def I₁ (c x : ℝ) : ℝ := min (x / 2) (c - x / 2)

/-- Order-2 isolated-layer lower-bound function `I₂(x) = min(x, d, 2c - x)` (`lem:E1layers`). -/
def I₂ (c d x : ℝ) : ℝ := min x (min d (2 * c - x))

/-- Exact order-1 isolated-layer function allowing `t = 0` (`ν(0) = +∞`). -/
def I₁_exact (t : ℂ_[p]) (x : ℝ) : ℝ :=
  if t = 0 then x / 2 else min (x / 2) (νR t - x / 2)

/-- Exact order-2 isolated-layer function allowing `t = 0` or `∂t = 0`. -/
def I₂_exact (t dt : ℂ_[p]) (x : ℝ) : ℝ :=
  if t = 0 then x
  else if dt = 0 then min x (2 * νR t - x)
  else min x (min (νR dt) (2 * νR t - x))

lemma I₁_exact_continuous (t : ℂ_[p]) : Continuous (I₁_exact t) := by
  unfold I₁_exact
  by_cases h : t = 0
  · simp only [ite_eq_left h]; exact continuous_id.div_const 2
  · simp only [ite_eq_right h]
    exact (continuous_id.div_const 2).min (continuous_const.sub (continuous_id.div_const 2))

lemma I₂_exact_continuous (t dt : ℂ_[p]) : Continuous (I₂_exact t dt) := by
  unfold I₂_exact
  by_cases ht : t = 0
  · simp only [ite_eq_left ht]; exact continuous_id
  · simp only [ite_eq_right ht]
    by_cases hdt : dt = 0
    · simp only [ite_eq_left hdt]
      exact continuous_id.min (continuous_const.sub continuous_id)
    · simp only [ite_eq_right hdt]
      exact continuous_id.min (continuous_const.min (continuous_const.sub continuous_id))

lemma I₁_le_I₁_exact {t : ℂ_[p]} {c : ℝ} (ht : t = 0 ∨ c ≤ νR t) (x : ℝ) :
    I₁ c x ≤ I₁_exact t x := by
  unfold I₁ I₁_exact
  rcases ht with rfl | hle
  · simp
  · by_cases h0 : t = 0
    · simp [h0]
    · simp only [ite_eq_right h0]
      exact min_le_min le_rfl (by linarith)

lemma I₂_le_I₂_exact {t dt : ℂ_[p]} {c d : ℝ}
    (ht : t = 0 ∨ c ≤ νR t) (hdt : dt = 0 ∨ d ≤ νR dt) (x : ℝ) :
    I₂ c d x ≤ I₂_exact t dt x := by
  unfold I₂ I₂_exact
  by_cases ht0 : t = 0
  · simp [ht0]
  · have hc : c ≤ νR t := ht.resolve_left ht0
    simp only [ite_eq_right ht0]
    by_cases hdt0 : dt = 0
    · simp only [ite_eq_left hdt0]
      exact min_le_min le_rfl ((min_le_right _ _).trans (by linarith))
    · have hd : d ≤ νR dt := hdt.resolve_left hdt0
      simp only [ite_eq_right hdt0]
      exact min_le_min le_rfl (min_le_min hd (by linarith))

/-- Bracket-change invariance of `I₂_exact`: perturbing `dt` by an element of norm `≤ ‖t‖`
(valuation `≥ ν(t)`) leaves `I₂_exact` unchanged (`spectral-main.tex` L1191–1193). -/
lemma I₂_exact_bracket_invar {t dt dt' : ℂ_[p]} (hdiff : ‖dt' - dt‖ ≤ ‖t‖) (x : ℝ) :
    I₂_exact t dt' x = I₂_exact t dt x := by
  by_cases ht0 : t = 0
  · simp [I₂_exact, ht0]
  have hmin_le : min x (2 * νR t - x) ≤ νR t := by
    rcases le_total x (νR t) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hrew : ∀ (z : ℂ_[p]),
      I₂_exact t z x = min (min x (2 * νR t - x)) (if z = 0 then νR t else min (νR t) (νR z)) := by
    intro z
    unfold I₂_exact
    rw [ite_eq_right ht0]
    by_cases hz : z = 0
    · rw [ite_eq_left hz, ite_eq_left hz, min_eq_left hmin_le]
    · rw [ite_eq_right hz, ite_eq_right hz]
      have : min (min x (2 * νR t - x)) (min (νR t) (νR z)) =
          min (min (min x (2 * νR t - x)) (νR t)) (νR z) := (min_assoc _ _ _).symm
      rw [this, min_eq_left hmin_le]
      rw [min_assoc, min_comm (2 * νR t - x) (νR z)]
  rw [hrew dt', hrew dt]
  congr 1
  -- Show `min (ν t) (ν dt') = min (ν t) (ν dt)` by the ultrametric triangle inequality.
  have hmax_norm : max ‖t‖ ‖dt'‖ = max ‖t‖ ‖dt‖ := by
    apply le_antisymm
    · refine max_le (le_max_left _ _) ?_
      rw [show dt' = dt + (dt' - dt) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (le_max_right _ _) (hdiff.trans (le_max_left _ _)))
    · refine max_le (le_max_left _ _) ?_
      rw [show dt = dt' + -(dt' - dt) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (le_max_right _ _) (by rw [norm_neg]; exact hdiff.trans (le_max_left _ _)))
  have hlog : ∀ z : ℂ_[p],
      (if z = 0 then νR t else min (νR t) (νR z)) = -Real.log (max ‖t‖ ‖z‖) := by
    intro z
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hz, norm_zero, max_eq_left (norm_nonneg t)]; rfl
    · rw [ite_eq_right hz]
      rcases le_total ‖z‖ ‖t‖ with hle | hle
      · rw [max_eq_left hle, min_eq_left ((νR_le_iff_norm_le ht0 hz).mpr hle)]; rfl
      · rw [max_eq_right hle, min_eq_right ((νR_le_iff_norm_le hz ht0).mpr hle)]; rfl
  rw [hlog dt', hlog dt, hmax_norm]

/-- Single-slot rank-2 row `(1, t̃)` in `H_{s, 2}` for the mark `P = [α_v + t β_v]`. -/
abbrev isolatedMarkRow {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) (ord : ℕ) (hord2 : ord ≤ 2) (t : K) : RowSpec F 2 where
  slot := s
  thick := 2
  thick_pos := by omega
  order := ord
  order_le := hord2
  row := ![1, algebraicLiftH F s (by omega) σ t]

/-- Isolated single-slot `PivotSystem` in rank 2 for `[α_v + t β_v]` of order `ord ≤ 2`. -/
abbrev isolatedMarkSystem {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) (ord : ℕ) (hord2 : ord ≤ 2) (t : K) : PivotSystem F 2 where
  ι := Unit
  rows := fun _ => isolatedMarkRow F σ s ord hord2 t
  slot_indep := fun s' => by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rintro ⟨u, hu⟩
    have hck := congrFun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck
    have hsum : ∑ i : Subtype (fun _ : Unit => (isolatedMarkRow F σ s ord hord2 t).slot = s'),
        c i * evH F (isolatedMarkRow F σ s ord hord2 t).slot
          (isolatedMarkRow F σ s ord hord2 t).thick_pos
          ((isolatedMarkRow F σ s ord hord2 t).row 0) =
        c ⟨u, hu⟩ * evH F (isolatedMarkRow F σ s ord hord2 t).slot
          (isolatedMarkRow F σ s ord hord2 t).thick_pos
          ((isolatedMarkRow F σ s ord hord2 t).row 0) := by
      refine Finset.sum_eq_single (⟨u, hu⟩ : Subtype (fun _ : Unit => _)) ?_ ?_
      · rintro ⟨⟨⟩, _⟩ _ hne; exact (hne rfl).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum] at hck
    have h1 : evH F (isolatedMarkRow F σ s ord hord2 t).slot
        (isolatedMarkRow F σ s ord hord2 t).thick_pos
        ((isolatedMarkRow F σ s ord hord2 t).row 0) = 1 := by
      change evH F s (by omega) (1 : H F s 2) = 1
      exact map_one _
    rw [h1, mul_one] at hck
    exact hck

/-- `layerEval` is invariant under the Frobenius isomorphism `frobH`. -/
lemma layerEval_frobH (s t : ℤ) {b j : ℕ} (hjb : j < b) (z : H F s b) :
    layerEval F t hjb (frobH F s t b z) = layerEval F s hjb z := by
  by_cases hred : redH F s hjb.le z = 0
  · obtain ⟨w, rfl⟩ := (redH_eq_zero_iff_exists_xi_pow F s hjb.le z).mp hred
    have hξ : frobAinvp F (s - t) (toAinvp F (ξZ F s)) = toAinvp F (ξZ F t) := by
      rw [frobAinvp_toAinvp]; congr 1; rw [ξZ, ξZ, ← frobZ_add, show (s - t) + (-s) = -t by omega]
    have hfrob_mk : frobH F s t b (mkH F s b (toAinvp F (ξZ F s) ^ j * w)) =
        mkH F t b (toAinvp F (ξZ F t) ^ j * frobAinvp F (s - t) w) := by
      change mkH F t b (frobAinvp F (s - t) (toAinvp F (ξZ F s) ^ j * w)) = _
      rw [map_mul, map_pow, hξ]
    rw [hfrob_mk, layerEval_mk_xi_pow, layerEval_mk_xi_pow]
    have hθ_eq : (θZInvp F t).comp (frobAinvp F (s - t)).toRingHom = θZInvp F s := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (p.val : F.A))
      ext a
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        frobAinvp_toAinvp, θZInvp_toAinvp, θZ_frobZ, add_sub_cancel]
    exact RingHom.congr_fun hθ_eq w
  · have hnot_s : ¬ ∃ w : Ainvp F, z = mkH F s b (toAinvp F (ξZ F s) ^ j * w) := fun hex =>
      hred ((redH_eq_zero_iff_exists_xi_pow F s hjb.le z).mpr hex)
    have hnot_t : ¬ ∃ w : Ainvp F, frobH F s t b z = mkH F t b (toAinvp F (ξZ F t) ^ j * w) := by
      rintro ⟨w, hw⟩
      apply hnot_s
      refine ⟨(frobAinvp F (s - t)).symm w, ?_⟩
      apply (frobH F s t b).injective
      rw [hw]
      have hξ : frobAinvp F (s - t) (toAinvp F (ξZ F s)) = toAinvp F (ξZ F t) := by
        rw [frobAinvp_toAinvp]; congr 1; rw [ξZ, ξZ, ← frobZ_add, show (s - t) + (-s) = -t by omega]
      change mkH F t b (toAinvp F (ξZ F t) ^ j * w) =
        mkH F t b (frobAinvp F (s - t) (toAinvp F (ξZ F s) ^ j * (frobAinvp F (s - t)).symm w))
      congr 1
      rw [map_mul, map_pow, hξ, RingEquiv.apply_symm_apply]
    unfold layerEval
    rw [dite_eq_right hnot_t, dite_eq_right hnot_s]

lemma valGroup_zpow_mul (s : ℤ) {y : ℝ} (hy : y ∈ ValGroup p) :
    (p.val : ℝ) ^ s * y ∈ ValGroup p := by
  rcases hy with ⟨q, rfl⟩
  refine ⟨(p.val : ℚ) ^ s * q, ?_⟩
  push_cast
  ring

/-- Frobenius transport of `shiftUnit` from slot `s` to slot `0`:
`frobH F s 0 b (shiftUnit y s) = ofAH u * shiftUnit (p^s * y) 0` for a unit `u ∈ F.Aˣ`. -/
lemma frobH_shiftUnit_to_zero (s : ℤ) {y : ℝ} (hy : y ∈ ValGroup p) {b : ℕ} (hb : 1 ≤ b) :
    ∃ u : F.Aˣ, frobH F s 0 b (shiftUnit F hy s hb : H F s b) =
      ofAH F 0 b (u : F.A) * (shiftUnit F (valGroup_zpow_mul s hy) 0 hb : H F 0 b) := by
  let a := (valGroupPair F hy).1; let b0 := (valGroupPair F hy).2
  let a' := (valGroupPair F (valGroup_zpow_mul s hy)).1
  let b0' := (valGroupPair F (valGroup_zpow_mul s hy)).2
  have ha : frobZ F s a ∈ F.T := frobZ_mem F s (valGroupPair_fst_mem F hy)
  have hb0 : frobZ F s b0 ∈ F.T := frobZ_mem F s (valGroupPair_snd_mem F hy)
  have ha' : a' ∈ F.T := valGroupPair_fst_mem F (valGroup_zpow_mul s hy)
  have hb0' : b0' ∈ F.T := valGroupPair_snd_mem F (valGroup_zpow_mul s hy)
  have ha_ne : frobZ F s a ≠ 0 := fun h => valGroupPair_fst_ne F hy ((frobZ F s).injective (by rwa [map_zero]))
  have hb0_ne : frobZ F s b0 ≠ 0 := fun h => valGroupPair_snd_ne F hy ((frobZ F s).injective (by rwa [map_zero]))
  have hθa_ne : F.θ (frobZ F s a) ≠ 0 := mt (F.T_zero_of ha) ha_ne
  have hθb0_ne : F.θ (frobZ F s b0) ≠ 0 := mt (F.T_zero_of hb0) hb0_ne
  have hθa'_ne : F.θ a' ≠ 0 := mt (F.T_zero_of ha') (valGroupPair_fst_ne F _)
  have hθb0'_ne : F.θ b0' ≠ 0 := mt (F.T_zero_of hb0') (valGroupPair_snd_ne F _)
  have hT1 : a' * frobZ F s b0 ∈ F.T := F.T.mul_mem ha' hb0
  have hT2 : frobZ F s a * b0' ∈ F.T := F.T.mul_mem ha hb0'
  have hne1 : F.θ (a' * frobZ F s b0) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hθa'_ne hθb0_ne
  have hne2 : F.θ (frobZ F s a * b0') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hθa_ne hθb0'_ne
  have hval : νR (F.θ (a' * frobZ F s b0)) = νR (F.θ (frobZ F s a * b0')) := by
    rw [map_mul, map_mul, νR_mul hθa'_ne hθb0_ne, νR_mul hθa_ne hθb0'_ne]
    have hv1 : νR (F.θ (frobZ F s a)) = (p.val : ℝ) ^ s * νR (F.θ a) :=
      νR_θZ_T F s (valGroupPair_fst_mem F hy) (valGroupPair_fst_ne F hy)
    have hv2 : νR (F.θ (frobZ F s b0)) = (p.val : ℝ) ^ s * νR (F.θ b0) :=
      νR_θZ_T F s (valGroupPair_snd_mem F hy) (valGroupPair_snd_ne F hy)
    have hv_y : νR (F.θ a) - νR (F.θ b0) = y := valGroupPair_val F hy
    have hv_y' : νR (F.θ a') - νR (F.θ b0') = (p.val : ℝ) ^ s * y :=
      valGroupPair_val F (valGroup_zpow_mul s hy)
    rw [hv1, hv2]
    linear_combination hv_y' - (p.val : ℝ) ^ s * hv_y
  have hnorm : ‖F.θ (frobZ F s a * b0')‖ = ‖F.θ (a' * frobZ F s b0)‖ :=
    le_antisymm ((νR_le_iff_norm_le hne1 hne2).mp hval.le)
      ((νR_le_iff_norm_le hne2 hne1).mp hval.ge)
  obtain ⟨uA, huA⟩ := F.T_dvd hT1 hT2 hnorm.le
  have huA_unit : IsUnit uA := by
    apply F.unit
    have h1 : ‖F.θ (a' * frobZ F s b0)‖ = ‖F.θ (a' * frobZ F s b0)‖ * ‖F.θ uA‖ := by
      rw [← norm_mul, ← map_mul, ← huA, hnorm]
    have hpos : 0 < ‖F.θ (a' * frobZ F s b0)‖ := norm_pos_iff.mpr hne1
    nlinarith
  obtain ⟨u, hu⟩ := huA_unit
  refine ⟨u, ?_⟩
  have hu1 : IsUnit (ofAH F 0 b (frobZ F s b0)) := isUnit_ofAH_T F 0 hb hb0 hb0_ne
  have hu2 : IsUnit (ofAH F 0 b b0') := isUnit_ofAH_T F 0 hb hb0' (valGroupPair_snd_ne F _)
  apply (hu1.mul hu2).mul_right_cancel
  have hs1 := congrArg (frobH F s 0 b) (shiftUnit_mul_snd F hy s hb)
  rw [map_mul, frobH_ofAH, frobH_ofAH, sub_zero] at hs1
  have hs2 := shiftUnit_mul_snd F (valGroup_zpow_mul s hy) 0 hb
  have hEq : ofAH F 0 b (frobZ F s a) * ofAH F 0 b b0' =
      ofAH F 0 b a' * ofAH F 0 b (frobZ F s b0) * ofAH F 0 b (u : F.A) := by
    rw [← map_mul, ← map_mul, ← map_mul, hu, huA]
  calc frobH F s 0 b (shiftUnit F hy s hb : H F s b) * (ofAH F 0 b (frobZ F s b0) * ofAH F 0 b b0')
      = (frobH F s 0 b (shiftUnit F hy s hb : H F s b) * ofAH F 0 b (frobZ F s b0)) * ofAH F 0 b b0' := by ring
    _ = ofAH F 0 b (frobZ F s a) * ofAH F 0 b b0' := by rw [hs1]
    _ = ofAH F 0 b a' * ofAH F 0 b (frobZ F s b0) * ofAH F 0 b (u : F.A) := hEq
    _ = ((shiftUnit F (valGroup_zpow_mul s hy) 0 hb : H F 0 b) * ofAH F 0 b b0') *
          ofAH F 0 b (frobZ F s b0) * ofAH F 0 b (u : F.A) := by rw [hs2]
    _ = ofAH F 0 b (u : F.A) * (shiftUnit F (valGroup_zpow_mul s hy) 0 hb : H F 0 b) *
          (ofAH F 0 b (frobZ F s b0) * ofAH F 0 b b0') := by ring

/-- Canonical order for an isolated mark system at slot `s` of order `ord` is `replicate ord ()`. -/
lemma isolatedMarkSystem_canonOrder {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) (ord : ℕ) (hord2 : ord ≤ 2) (t : K) :
    (isolatedMarkSystem F σ s ord hord2 t).canonOrder = List.replicate ord () := by
  have hc : List.count () (isolatedMarkSystem F σ s ord hord2 t).canonOrder = ord :=
    PivotSystem.canonOrder_count F (isolatedMarkSystem F σ s ord hord2 t) ()
  have hlen : ∀ l : List Unit, l.length = l.count () := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => cases x; simp [ih]
  apply List.eq_replicate_iff.mpr
  exact ⟨(hlen _).trans hc, fun x _ => by cases x; rfl⟩

/-- Explicit formula for `evalRow` on `isolatedMarkRow`. -/
lemma evalRow_isolatedMarkRow {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) (ord : ℕ) (hord2 : ord ≤ 2) (t : K)
    {d : Fin 2 → ℝ} (hd : ∀ k, d k ∈ ValGroup p) (c : Fin 2 → F.A) :
    evalRow F (isolatedMarkRow F σ s ord hord2 t) hd c =
      (shiftUnit F (hd 0) s (b := 2) (by omega) : H F s 2) * ofAH F s 2 (c 0) +
      algebraicLiftH F s (by omega) σ t *
        (shiftUnit F (hd 1) s (b := 2) (by omega) : H F s 2) * ofAH F s 2 (c 1) := by
  unfold evalRow isolatedMarkRow
  dsimp only
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]

/-- One step of `weightedPivotSumFrom` on `isolatedMarkSystem`. -/
lemma weightedPivotSumFrom_isolatedMarkSystem_cons {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (σ : K →+* ℂ_[p]) (s : ℤ) (ord : ℕ) (hord2 : ord ≤ 2) (t : K)
    {d : Fin 2 → ℝ} (hd : ∀ k, d k ∈ ValGroup p) (n : ℕ) (hn : n < ord) (rest : List Unit) :
    weightedPivotSumFrom F (isolatedMarkSystem F σ s ord hord2 t) hd (fun _ => n) (() :: rest) =
      (p.val : ℝ) ^ (-s) *
        (layerMap F (isolatedMarkSystem F σ s ord hord2 t) hd (fun _ => n) () hn).pivotVal +
      weightedPivotSumFrom F (isolatedMarkSystem F σ s ord hord2 t) hd (fun _ => n + 1) rest := by
  change (if h : n < ord then _ else 0) = _
  rw [dite_eq_left hn]
  congr 1

lemma weightedPivotSumFrom_isolatedMarkSystem_nil {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (σ : K →+* ℂ_[p]) (s : ℤ) (ord : ℕ) (hord2 : ord ≤ 2) (t : K)
    {d : Fin 2 → ℝ} (hd : ∀ k, d k ∈ ValGroup p) (n : ℕ) :
    weightedPivotSumFrom F (isolatedMarkSystem F σ s ord hord2 t) hd (fun _ => n) [] = 0 := rfl

/-- Slot transport for an isolated mark system: applying `φ^s` transports slot `s` to slot `0`
while scaling the shifts by `p^s` (`spectral-main.tex` L1157–1159). -/
theorem isolatedMarkSystem_slot_transport {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) (ord : ℕ) (hord2 : ord ≤ 2) (t : K) (y : ℝ) :
    realWeightedPivotSum F (isolatedMarkSystem F σ s ord hord2 t) ![y, -y] =
      (p.val : ℝ) ^ (-s) *
        realWeightedPivotSum F (isolatedMarkSystem F σ 0 ord hord2 t)
          ![(p.val : ℝ) ^ s * y, -((p.val : ℝ) ^ s * y)] := by
  have hcont_l : Continuous (fun y : ℝ =>
      realWeightedPivotSum F (isolatedMarkSystem F σ s ord hord2 t) ![y, -y]) := by
    refine (realWeightedPivotSum_continuous F (isolatedMarkSystem F σ s ord hord2 t)).comp ?_
    refine continuous_pi fun k => ?_; fin_cases k
    · exact continuous_id
    · exact continuous_neg
  have hcont_r : Continuous (fun y : ℝ => (p.val : ℝ) ^ (-s) *
      realWeightedPivotSum F (isolatedMarkSystem F σ 0 ord hord2 t)
        ![(p.val : ℝ) ^ s * y, -((p.val : ℝ) ^ s * y)]) := by
    refine continuous_const.mul
      ((realWeightedPivotSum_continuous F (isolatedMarkSystem F σ 0 ord hord2 t)).comp ?_)
    refine continuous_pi fun k => ?_; fin_cases k
    · exact continuous_const.mul continuous_id
    · exact (continuous_const.mul continuous_id).neg
  have hfun := Continuous.ext_on (valGroup_dense p) hcont_l hcont_r fun y hy => by
    let d_s : Fin 2 → ℝ := ![y, -y]
    have hd_s : ∀ k, d_s k ∈ ValGroup p := fun k => by
      fin_cases k
      · exact hy
      · exact valGroup_neg hy
    let y' : ℝ := (p.val : ℝ) ^ s * y
    have hy' : y' ∈ ValGroup p := valGroup_zpow_mul s hy
    let d_0 : Fin 2 → ℝ := ![y', -y']
    have hd_0 : ∀ k, d_0 k ∈ ValGroup p := fun k => by
      fin_cases k
      · exact hy'
      · exact valGroup_neg hy'
    obtain ⟨u₀, hu₀⟩ := frobH_shiftUnit_to_zero F s (hd_s 0) (b := 2) (by omega)
    obtain ⟨u₁, hu₁⟩ := frobH_shiftUnit_to_zero F s (hd_s 1) (b := 2) (by omega)
    have hsh_congr : ∀ {a b : ℝ} (ha : a ∈ ValGroup p) (hb : b ∈ ValGroup p), a = b →
        (shiftUnit F ha 0 (b := 2) (by omega) : H F 0 2) =
          (shiftUnit F hb 0 (b := 2) (by omega) : H F 0 2) := by
      rintro a _ ha hb rfl; rfl
    have hpos_y' : (p.val : ℝ) ^ s * d_s 0 = d_0 0 := rfl
    have hu₀' : frobH F s 0 2 (shiftUnit F (hd_s 0) s (b := 2) (by omega) : H F s 2) =
        ofAH F 0 2 (u₀ : F.A) * (shiftUnit F (hd_0 0) 0 (b := 2) (by omega) : H F 0 2) := by
      rw [← hsh_congr (valGroup_zpow_mul s (hd_s 0)) (hd_0 0) hpos_y']
      exact hu₀
    have hneg_y' : (p.val : ℝ) ^ s * d_s 1 = d_0 1 := by
      change (p.val : ℝ) ^ s * (-y) = -((p.val : ℝ) ^ s * y); ring
    have hu₁' : frobH F s 0 2 (shiftUnit F (hd_s 1) s (b := 2) (by omega) : H F s 2) =
        ofAH F 0 2 (u₁ : F.A) * (shiftUnit F (hd_0 1) 0 (b := 2) (by omega) : H F 0 2) := by
      rw [← hsh_congr (valGroup_zpow_mul s (hd_s 1)) (hd_0 1) hneg_y']
      exact hu₁
    let Ψ : (Fin 2 → F.A) → (Fin 2 → F.A) := fun c =>
      ![(u₀ : F.A) * frobZ F s (c 0), (u₁ : F.A) * frobZ F s (c 1)]
    let Ψinv : (Fin 2 → F.A) → (Fin 2 → F.A) := fun c =>
      ![(frobZ F s).symm (((u₀⁻¹ : F.Aˣ) : F.A) * c 0),
        (frobZ F s).symm (((u₁⁻¹ : F.Aˣ) : F.A) * c 1)]
    have hΨ_inv : ∀ c, Ψ (Ψinv c) = c := by
      intro c; funext k; fin_cases k
      · change (u₀ : F.A) * frobZ F s ((frobZ F s).symm (((u₀⁻¹ : F.Aˣ) : F.A) * c 0)) = c 0
        rw [RingEquiv.apply_symm_apply, ← mul_assoc, Units.mul_inv, one_mul]
      · change (u₁ : F.A) * frobZ F s ((frobZ F s).symm (((u₁⁻¹ : F.Aˣ) : F.A) * c 1)) = c 1
        rw [RingEquiv.apply_symm_apply, ← mul_assoc, Units.mul_inv, one_mul]
    have heval_frob : ∀ c : Fin 2 → F.A,
        frobH F s 0 2 (evalRow F (isolatedMarkRow F σ s ord hord2 t) hd_s c) =
          evalRow F (isolatedMarkRow F σ 0 ord hord2 t) hd_0 (Ψ c) := by
      intro c
      rw [evalRow_isolatedMarkRow, evalRow_isolatedMarkRow]
      simp only [map_add, map_mul, algebraicLiftH_frobH, frobH_ofAH, sub_zero, Ψ,
        Matrix.cons_val_zero, Matrix.cons_val_one, hu₀', hu₁']
      ring
    have hker_iff : ∀ (j : ℕ) (c : Fin 2 → F.A),
        c ∈ kerState F (isolatedMarkSystem F σ s ord hord2 t) hd_s (fun _ => j) ↔
          Ψ c ∈ kerState F (isolatedMarkSystem F σ 0 ord hord2 t) hd_0 (fun _ => j) := by
      intro j c
      constructor <;> intro hc _
      · rcases hc () with ⟨w, hw⟩
        have hw' : evalRow F (isolatedMarkRow F σ s ord hord2 t) hd_s c =
            ofAH F s 2 (ξZ F s) ^ j * (w : H F s 2) := hw
        have h1 := congrArg (frobH F s 0 2) hw'
        rw [heval_frob, map_mul, map_pow, frobH_ofAH, sub_zero, frobZ_ξZ, ← ξZ_zero] at h1
        exact ⟨frobH F s 0 2 w, h1⟩
      · rcases hc () with ⟨w, hw⟩
        have hw' : evalRow F (isolatedMarkRow F σ 0 ord hord2 t) hd_0 (Ψ c) =
            ofAH F 0 2 (ξZ F 0) ^ j * (w : H F 0 2) := hw
        refine ⟨(frobH F s 0 2).symm w, ?_⟩
        change evalRow F (isolatedMarkRow F σ s ord hord2 t) hd_s c =
          ofAH F s 2 (ξZ F s) ^ j * (frobH F s 0 2).symm w
        apply (frobH F s 0 2).injective
        rw [heval_frob, map_mul, map_pow, frobH_ofAH, sub_zero, frobZ_ξZ, ← ξZ_zero,
          RingEquiv.apply_symm_apply]
        exact hw'
    have hpiv_eq : ∀ (j : ℕ) (hj : j < ord),
        (layerMap F (isolatedMarkSystem F σ s ord hord2 t) hd_s (fun _ => j) () hj).pivotVal =
          (layerMap F (isolatedMarkSystem F σ 0 ord hord2 t) hd_0 (fun _ => j) () hj).pivotVal := by
      intro j hj
      have hj2 : j < 2 := lt_of_lt_of_le hj hord2
      unfold SemilinOn.pivotVal SemilinOn.maxNorm
      congr 3
      ext v
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨c, hc, rfl⟩
        refine ⟨Ψ c, (hker_iff j c).mp hc, ?_⟩
        have hL := congrArg norm (layerEval_frobH F s 0 hj2
          (evalRow F (isolatedMarkRow F σ s ord hord2 t) hd_s c))
        rw [heval_frob] at hL
        exact hL
      · rintro ⟨c, hc, rfl⟩
        refine ⟨Ψinv c, (hker_iff j (Ψinv c)).mpr (by rw [hΨ_inv]; exact hc), ?_⟩
        have hL := congrArg norm (layerEval_frobH F s 0 hj2
          (evalRow F (isolatedMarkRow F σ s ord hord2 t) hd_s (Ψinv c)))
        rw [heval_frob, hΨ_inv] at hL
        exact hL.symm
    rw [realWeightedPivotSum_valGroup F (isolatedMarkSystem F σ s ord hord2 t) hd_s,
      realWeightedPivotSum_valGroup F (isolatedMarkSystem F σ 0 ord hord2 t) hd_0,
      isolatedMarkSystem_canonOrder, isolatedMarkSystem_canonOrder]
    have hind : ∀ n m : ℕ, n + m ≤ ord →
        weightedPivotSumFrom F (isolatedMarkSystem F σ s ord hord2 t) hd_s
            (fun _ => n) (List.replicate m ()) =
          (p.val : ℝ) ^ (-s) *
            weightedPivotSumFrom F (isolatedMarkSystem F σ 0 ord hord2 t) hd_0
              (fun _ => n) (List.replicate m ()) := by
      intro n m
      induction m generalizing n with
      | zero =>
        intro _
        rw [List.replicate_zero, weightedPivotSumFrom_isolatedMarkSystem_nil,
          weightedPivotSumFrom_isolatedMarkSystem_nil, mul_zero]
      | succ m ih =>
        intro hnm
        have hn : n < ord := by omega
        rw [List.replicate_succ,
          weightedPivotSumFrom_isolatedMarkSystem_cons F σ s ord hord2 t hd_s n hn,
          weightedPivotSumFrom_isolatedMarkSystem_cons F σ 0 ord hord2 t hd_0 n hn,
          ih (n + 1) (by omega), hpiv_eq n hn, neg_zero, zpow_zero, one_mul, mul_add]
    exact hind 0 ord (by omega)
  exact congrFun hfun y

/-- Exact order-1 calculation at slot `0` (`lem:E1layers`). -/
lemma lem_E1layers_order1_slot0 {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (t : K) (y : ℝ) :
    realWeightedPivotSum F (isolatedMarkSystem F σ 0 1 (by omega) t) ![y, -y] =
      I₁_exact (σ t) (2 * y) := by
  have hcont_l : Continuous (fun y : ℝ =>
      realWeightedPivotSum F (isolatedMarkSystem F σ 0 1 (by omega) t) ![y, -y]) := by
    refine (realWeightedPivotSum_continuous F (isolatedMarkSystem F σ 0 1 (by omega) t)).comp ?_
    refine continuous_pi fun k => ?_; fin_cases k
    · exact continuous_id
    · exact continuous_neg
  have hcont_r : Continuous (fun y : ℝ => I₁_exact (σ t) (2 * y)) :=
    (I₁_exact_continuous (σ t)).comp (continuous_const.mul continuous_id)
  have hfun := Continuous.ext_on (valGroup_dense p) hcont_l hcont_r fun y hy => by
    let d : Fin 2 → ℝ := ![y, -y]
    have hd : ∀ k, d k ∈ ValGroup p := fun k => by fin_cases k <;> [exact hy; exact valGroup_neg hy]
    rw [realWeightedPivotSum_valGroup F (isolatedMarkSystem F σ 0 1 (by omega) t) hd,
      isolatedMarkSystem_canonOrder]
    have h0 : (0 : ℕ) < 1 := by omega
    rw [List.replicate_one,
      weightedPivotSumFrom_isolatedMarkSystem_cons F σ 0 1 (by omega) t hd 0 h0 [],
      weightedPivotSumFrom_isolatedMarkSystem_nil, add_zero, neg_zero, zpow_zero, one_mul]
    let φ₀ := layerMap F (isolatedMarkSystem F σ 0 1 (by omega) t) hd (fun _ => 0) () h0
    let e : Fin 2 → kerState F (isolatedMarkSystem F σ 0 1 (by omega) t) hd (fun _ => 0) := fun k =>
      ⟨Pi.single k (1 : F.A), by rw [kerState_zero]; trivial⟩
    have hφ₀_apply : ∀ c : Fin 2 → F.A,
        φ₀.toFun c =
          evH F 0 (b := 2) (by omega) (shiftUnit F (hd 0) 0 (b := 2) (by omega) : H F 0 2) * F.θ (c 0) +
          σ t * evH F 0 (b := 2) (by omega) (shiftUnit F (hd 1) 0 (b := 2) (by omega) : H F 0 2) * F.θ (c 1) := by
      intro c
      have hle0 : ∀ z : H F 0 2, layerEval F 0 (b := 2) (j := 0) (by omega) z = evH F 0 (by omega) z := by
        intro z
        obtain ⟨x, rfl⟩ := mkH_surjective F 0 2 z
        have h1 : mkH F 0 2 x = mkH F 0 2 (toAinvp F (ξZ F 0) ^ 0 * x) := by simp
        rw [h1, layerEval_mk_xi_pow, ← h1, evH_mkH]
      have hstep : φ₀.toFun c =
          evH F 0 (b := 2) (by omega) (evalRow F (isolatedMarkRow F σ 0 1 (by omega) t) hd c) :=
        hle0 (evalRow F (isolatedMarkRow F σ 0 1 (by omega) t) hd c)
      rw [hstep, evalRow_isolatedMarkRow]
      simp only [map_add, map_mul, algebraicLiftH_ev, evH_ofAH, θZ_zero]
    set u₀ := evH F 0 (b := 2) (by omega) (shiftUnit F (hd 0) 0 (b := 2) (by omega) : H F 0 2)
    set u₁ := evH F 0 (b := 2) (by omega) (shiftUnit F (hd 1) 0 (b := 2) (by omega) : H F 0 2)
    have hu₀_ne : u₀ ≠ 0 := evH_shiftUnit_ne F (hd 0) 0 (b := 2) (by omega)
    have hu₁_ne : u₁ ≠ 0 := evH_shiftUnit_ne F (hd 1) 0 (b := 2) (by omega)
    have hνu₀ : νR u₀ = y := by simpa [u₀, d] using νR_evH_shiftUnit F (hd 0) 0 (b := 2) (by omega)
    have hνu₁ : νR u₁ = -y := by simpa [u₁, d] using νR_evH_shiftUnit F (hd 1) 0 (b := 2) (by omega)
    have hφe0 : φ₀.toFun (e 0) = u₀ := by simp [hφ₀_apply, e]
    have hφe1 : φ₀.toFun (e 1) = σ t * u₁ := by simp [hφ₀_apply, e]
    have hnorm0 : ∀ c : Fin 2 → F.A, ‖φ₀.toFun c‖ ≤ max ‖u₀‖ ‖σ t * u₁‖ := fun c => by
      rw [hφ₀_apply]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
      · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_le _)
      · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_le _)
    have hmax : φ₀.maxNorm = max ‖u₀‖ ‖σ t * u₁‖ := by
      unfold SemilinOn.maxNorm
      apply le_antisymm
      · refine csSup_le ⟨‖u₀‖, ⟨(e 0 : Fin 2 → F.A), (e 0).2, congrArg norm hφe0⟩⟩ ?_
        rintro _ ⟨c, _, rfl⟩; exact hnorm0 c
      · have hbdd : BddAbove (Set.image (fun x : Fin 2 → F.A => ‖φ₀.toFun x‖)
            (kerState F (isolatedMarkSystem F σ 0 1 (by omega) t) hd (fun _ => 0) : Set (Fin 2 → F.A))) :=
          ⟨max ‖u₀‖ ‖σ t * u₁‖, by rintro _ ⟨c, _, rfl⟩; exact hnorm0 c⟩
        exact max_le
          (le_csSup hbdd ⟨(e 0 : Fin 2 → F.A), (e 0).2, congrArg norm hφe0⟩)
          (le_csSup hbdd ⟨(e 1 : Fin 2 → F.A), (e 1).2, congrArg norm hφe1⟩)
    rw [SemilinOn.pivotVal, hmax]
    unfold I₁_exact
    by_cases ht0 : σ t = 0
    · rw [ite_eq_left ht0, ht0, zero_mul, norm_zero, max_eq_left (norm_nonneg _)]
      change νR u₀ = 2 * y / 2
      rw [hνu₀]; ring
    · rw [ite_eq_right ht0]
      have hne1 : σ t * u₁ ≠ 0 := mul_ne_zero ht0 hu₁_ne
      have hν1 : νR (σ t * u₁) = νR (σ t) - y := by rw [νR_mul ht0 hu₁_ne, hνu₁]; ring
      rcases le_total ‖σ t * u₁‖ ‖u₀‖ with hle | hle
      · rw [max_eq_left hle]
        have hν_le : y ≤ νR (σ t) - y := by
          rw [← hν1, ← hνu₀]; exact (νR_le_iff_norm_le hu₀_ne hne1).mpr hle
        change νR u₀ = _
        rw [hνu₀, min_eq_left (by linarith)]; ring
      · rw [max_eq_right hle]
        have hν_le : νR (σ t) - y ≤ y := by
          rw [← hν1, ← hνu₀]; exact (νR_le_iff_norm_le hne1 hu₀_ne).mpr hle
        change νR (σ t * u₁) = _
        rw [hν1, min_eq_right (by linarith)]; ring
  exact congrFun hfun y

/-- Exact order-2 calculation at slot `0` (`lem:E1layers`, `spectral-main.tex` L1160–1194). -/
lemma lem_E1layers_order2_slot0 {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) {t : K} (ht : ‖σ t‖ ≤ 1) (y : ℝ) :
    realWeightedPivotSum F (isolatedMarkSystem F σ 0 2 (by omega) t) ![y, -y] =
      I₂_exact (σ t) (F.D (σ t)) (2 * y) := by
  have hcont_l : Continuous (fun y : ℝ =>
      realWeightedPivotSum F (isolatedMarkSystem F σ 0 2 (by omega) t) ![y, -y]) := by
    refine (realWeightedPivotSum_continuous F (isolatedMarkSystem F σ 0 2 (by omega) t)).comp ?_
    refine continuous_pi fun k => ?_; fin_cases k
    · exact continuous_id
    · exact continuous_neg
  have hcont_r : Continuous (fun y : ℝ => I₂_exact (σ t) (F.D (σ t)) (2 * y)) :=
    (I₂_exact_continuous (σ t) (F.D (σ t))).comp (continuous_const.mul continuous_id)
  have hfun := Continuous.ext_on (valGroup_dense p) hcont_l hcont_r fun y hy => by
    let d : Fin 2 → ℝ := ![y, -y]
    have hd : ∀ k, d k ∈ ValGroup p := fun k => by fin_cases k <;> [exact hy; exact valGroup_neg hy]
    rw [realWeightedPivotSum_valGroup F (isolatedMarkSystem F σ 0 2 (by omega) t) hd,
      isolatedMarkSystem_canonOrder]
    have h0 : (0 : ℕ) < 2 := by omega
    have h1 : (1 : ℕ) < 2 := by omega
    rw [show List.replicate 2 () = [(), ()] from rfl,
      weightedPivotSumFrom_isolatedMarkSystem_cons F σ 0 2 (by omega) t hd 0 h0 [()],
      weightedPivotSumFrom_isolatedMarkSystem_cons F σ 0 2 (by omega) t hd 1 h1 [],
      weightedPivotSumFrom_isolatedMarkSystem_nil, add_zero, neg_zero, zpow_zero, one_mul, one_mul]
    -- Write `t̃ = ofAH ⟨σ t⟩ + ofAH F.param * zH` in `H F 0 2` with `evH zH = F.D (σ t)`.
    set diffH : H F 0 2 := algebraicLiftH F 0 (by omega) σ t - ofAH F 0 2 (F.bracket (σ t))
    have hred_diff : redH F 0 (by omega : 1 ≤ 2) diffH = 0 :=
      (redH_one_eq_zero_iff_evH F 0 (by omega) diffH).mpr (by
        simp [diffH, algebraicLiftH_ev, evH_ofAH, θZ_zero, F.bracket_spec ht])
    obtain ⟨wZ, hwZ⟩ := (redH_eq_zero_iff_exists_xi_pow F 0 (by omega : 1 ≤ 2) diffH).mp hred_diff
    let zH : H F 0 2 := mkH F 0 2 wZ
    have hZ_ev : evH F 0 (by omega) zH = F.D (σ t) := by
      rw [← partialDiff_eq_Fontaine_D F σ ht]
      unfold partialDiff
      change evH F 0 (by omega) (mkH F 0 2 wZ) = layerEval F 0 (b := 2) (j := 1) (by omega) diffH
      rw [evH_mkH, hwZ, layerEval_mk_xi_pow]
    have ht_decomp : algebraicLiftH F 0 (by omega) σ t =
        ofAH F 0 2 (F.bracket (σ t)) + ofAH F 0 2 F.param * zH := by
      have h1 : diffH = ofAH F 0 2 F.param * zH := by
        rw [hwZ, pow_one, map_mul]; rfl
      rw [← h1]; simp [diffH]
    -- Set up shift units and evaluations.
    set Tpos : H F 0 2 := (shiftUnit F (hd 0) 0 (b := 2) (by omega) : H F 0 2)
    set Tneg : H F 0 2 := (shiftUnit F (hd 1) 0 (b := 2) (by omega) : H F 0 2)
    set u₀ := evH F 0 (b := 2) (by omega) Tpos
    set u₁ := evH F 0 (b := 2) (by omega) Tneg
    have hu₀_ne : u₀ ≠ 0 := evH_shiftUnit_ne F (hd 0) 0 (b := 2) (by omega)
    have hu₁_ne : u₁ ≠ 0 := evH_shiftUnit_ne F (hd 1) 0 (b := 2) (by omega)
    have hνu₀ : νR u₀ = y := by simpa [u₀, Tpos, d] using νR_evH_shiftUnit F (hd 0) 0 (b := 2) (by omega)
    have hνu₁ : νR u₁ = -y := by simpa [u₁, Tneg, d] using νR_evH_shiftUnit F (hd 1) 0 (b := 2) (by omega)
    let φ₀ := layerMap F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 0) () h0
    let φ₁ := layerMap F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 1) () h1
    have hφ₀_apply : ∀ c : Fin 2 → F.A,
        φ₀.toFun c = u₀ * F.θ (c 0) + σ t * u₁ * F.θ (c 1) := by
      intro c
      have hle0 : ∀ z : H F 0 2, layerEval F 0 (b := 2) (j := 0) (by omega) z = evH F 0 (by omega) z := by
        intro z; obtain ⟨x, rfl⟩ := mkH_surjective F 0 2 z
        have h1 : mkH F 0 2 x = mkH F 0 2 (toAinvp F (ξZ F 0) ^ 0 * x) := by simp
        rw [h1, layerEval_mk_xi_pow, ← h1, evH_mkH]
      have hstep : φ₀.toFun c =
          evH F 0 (b := 2) (by omega) (evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd c) :=
        hle0 (evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd c)
      rw [hstep, evalRow_isolatedMarkRow]
      simp only [map_add, map_mul, algebraicLiftH_ev, evH_ofAH, θZ_zero]; rfl
    have heval_c : ∀ c : Fin 2 → F.A,
        evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd c =
          Tpos * ofAH F 0 2 (c 0) +
            (ofAH F 0 2 (F.bracket (σ t)) + ofAH F 0 2 F.param * zH) * Tneg * ofAH F 0 2 (c 1) := by
      intro c
      rw [evalRow_isolatedMarkRow, ht_decomp]
    have hξ0 : ofAH F 0 2 (ξZ F 0) = ofAH F 0 2 F.param := congrArg (ofAH F 0 2) (ξZ_zero F)
    -- Helper: `layerEval` of `ofAH F.param * w` in `H F 0 2` equals `evH w`!
    have hlayer_param : ∀ z : H F 0 2,
        layerEval F 0 (b := 2) (j := 1) (by omega) (ofAH F 0 2 F.param * z) = evH F 0 (by omega) z := by
      intro z
      obtain ⟨x, rfl⟩ := mkH_surjective F 0 2 z
      have harg : ofAH F 0 2 F.param * mkH F 0 2 x =
          mkH F 0 2 (toAinvp F (ξZ F 0) ^ 1 * x) := by
        change mkH F 0 2 (toAinvp F F.param) * mkH F 0 2 x = _
        rw [← map_mul]
        congr 1
        rw [pow_one, ξZ_zero]
      rw [harg, layerEval_mk_xi_pow, evH_mkH]
    -- Helper: Teichmüller pairs for `hd 0` and `hd 1`.
    let apos := (valGroupPair F (hd 0)).1; let bpos := (valGroupPair F (hd 0)).2
    let aneg := (valGroupPair F (hd 1)).1; let bneg := (valGroupPair F (hd 1)).2
    have hTpos_spec : Tpos * ofAH F 0 2 bpos = ofAH F 0 2 apos := shiftUnit_mul_snd F (hd 0) 0 (by omega)
    have hTneg_spec : Tneg * ofAH F 0 2 bneg = ofAH F 0 2 aneg := shiftUnit_mul_snd F (hd 1) 0 (by omega)
    have hbpos_unit : IsUnit (ofAH F 0 2 bpos) :=
      isUnit_ofAH_T F 0 (by omega) (valGroupPair_snd_mem F (hd 0)) (valGroupPair_snd_ne F (hd 0))
    have hbneg_unit : IsUnit (ofAH F 0 2 bneg) :=
      isUnit_ofAH_T F 0 (by omega) (valGroupPair_snd_mem F (hd 1)) (valGroupPair_snd_ne F (hd 1))
    have hθbpos_ne : F.θ bpos ≠ 0 := mt (F.T_zero_of (valGroupPair_snd_mem F (hd 0))) (valGroupPair_snd_ne F (hd 0))
    have hθbneg_ne : F.θ bneg ≠ 0 := mt (F.T_zero_of (valGroupPair_snd_mem F (hd 1))) (valGroupPair_snd_ne F (hd 1))
    have hu₀_mul : u₀ * F.θ bpos = F.θ apos := by
      have := congrArg (evH F 0 (by omega)) hTpos_spec; simpa [evH_ofAH, θZ_zero] using this
    have hu₁_mul : u₁ * F.θ bneg = F.θ aneg := by
      have := congrArg (evH F 0 (by omega)) hTneg_spec; simpa [evH_ofAH, θZ_zero] using this
    have hnorm0 : ∀ c : Fin 2 → F.A, ‖φ₀.toFun c‖ ≤ max ‖u₀‖ ‖σ t * u₁‖ := fun c => by
      rw [hφ₀_apply]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
      · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_le _)
      · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_le _)
    have hmax0 : φ₀.maxNorm = max ‖u₀‖ ‖σ t * u₁‖ := by
      let e0 : Fin 2 → F.A := ![1, 0]; let e1 : Fin 2 → F.A := ![0, 1]
      have h0mem : e0 ∈ kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 0) := by
        rw [kerState_zero]; trivial
      have h1mem : e1 ∈ kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 0) := by
        rw [kerState_zero]; trivial
      have hφe0 : φ₀.toFun e0 = u₀ := by simp [hφ₀_apply, e0]
      have hφe1 : φ₀.toFun e1 = σ t * u₁ := by simp [hφ₀_apply, e1]
      unfold SemilinOn.maxNorm
      apply le_antisymm
      · refine csSup_le ⟨‖u₀‖, ⟨e0, h0mem, congrArg norm hφe0⟩⟩ ?_
        rintro _ ⟨c, _, rfl⟩; exact hnorm0 c
      · have hbdd : BddAbove (Set.image (fun x : Fin 2 → F.A => ‖φ₀.toFun x‖)
            (kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 0) : Set (Fin 2 → F.A))) :=
          ⟨max ‖u₀‖ ‖σ t * u₁‖, by rintro _ ⟨c, _, rfl⟩; exact hnorm0 c⟩
        exact max_le
          (le_csSup hbdd ⟨e0, h0mem, congrArg norm hφe0⟩)
          (le_csSup hbdd ⟨e1, h1mem, congrArg norm hφe1⟩)
    -- Split into the two cases for which column attains `max ‖u₀‖ ‖σ t * u₁‖`!
    rcases le_or_gt ‖σ t * u₁‖ ‖u₀‖ with hcase | hcase
    · -- Case 1: `‖σ t * u₁‖ ≤ ‖u₀‖` (includes `σ t = 0`).
      have hnorm_T : ‖F.θ (F.bracket (σ t) * aneg * bpos)‖ ≤ ‖F.θ (apos * bneg)‖ := by
        simp only [map_mul, F.bracket_spec ht, norm_mul, ← hu₀_mul, ← hu₁_mul]
        calc ‖σ t‖ * (‖u₁‖ * ‖F.θ bneg‖) * ‖F.θ bpos‖
            = ‖σ t * u₁‖ * (‖F.θ bneg‖ * ‖F.θ bpos‖) := by rw [norm_mul]; ring
          _ ≤ ‖u₀‖ * (‖F.θ bneg‖ * ‖F.θ bpos‖) := mul_le_mul_of_nonneg_right hcase (by positivity)
          _ = ‖u₀‖ * ‖F.θ bpos‖ * ‖F.θ bneg‖ := by ring
      have hT1 : apos * bneg ∈ F.T := F.T.mul_mem (valGroupPair_fst_mem F (hd 0)) (valGroupPair_snd_mem F (hd 1))
      have hT2 : F.bracket (σ t) * aneg * bpos ∈ F.T :=
        F.T.mul_mem (F.T.mul_mem (F.bracket_mem (σ t)) (valGroupPair_fst_mem F (hd 1)))
          (valGroupPair_snd_mem F (hd 0))
      obtain ⟨q, hq⟩ := F.T_dvd hT1 hT2 hnorm_T
      have hq_H : ofAH F 0 2 (F.bracket (σ t)) * Tneg = ofAH F 0 2 q * Tpos := by
        apply (hbpos_unit.mul hbneg_unit).mul_right_cancel
        have hq' := congrArg (ofAH F 0 2) hq
        simp only [map_mul] at hq'
        calc (ofAH F 0 2 (F.bracket (σ t)) * Tneg) * (ofAH F 0 2 bpos * ofAH F 0 2 bneg)
            = ofAH F 0 2 (F.bracket (σ t)) * (Tneg * ofAH F 0 2 bneg) * ofAH F 0 2 bpos := by ring
          _ = ofAH F 0 2 (F.bracket (σ t)) * ofAH F 0 2 aneg * ofAH F 0 2 bpos := by rw [hTneg_spec]
          _ = ofAH F 0 2 apos * ofAH F 0 2 bneg * ofAH F 0 2 q := hq'
          _ = (Tpos * ofAH F 0 2 bpos) * ofAH F 0 2 bneg * ofAH F 0 2 q := by rw [hTpos_spec]
          _ = (ofAH F 0 2 q * Tpos) * (ofAH F 0 2 bpos * ofAH F 0 2 bneg) := by ring
      have hθq : u₀ * F.θ q = σ t * u₁ := by
        have h1 := congrArg (evH F 0 (by omega)) hq_H
        simp only [map_mul, evH_ofAH, θZ_zero, F.bracket_spec ht] at h1
        rw [mul_comm]; exact h1.symm
      -- Explicit basis `v₀ = ![F.param, 0]`, `v₁ = ![-q, 1]` of `kerState ... (fun _ => 1)`.
      let v₀ : Fin 2 → F.A := ![F.param, 0]
      let v₁ : Fin 2 → F.A := ![-q, 1]
      have hv₀_eval : evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd v₀ =
          ofAH F 0 2 F.param * Tpos := by
        rw [heval_c]; simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_zero, add_zero]
        ring
      have hv₁_eval : evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd v₁ =
          ofAH F 0 2 F.param * (zH * Tneg) := by
        rw [heval_c]
        simp only [v₁, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one, mul_one]
        calc Tpos * -ofAH F 0 2 q + (ofAH F 0 2 (F.bracket (σ t)) + ofAH F 0 2 F.param * zH) * Tneg
            = (ofAH F 0 2 (F.bracket (σ t)) * Tneg - ofAH F 0 2 q * Tpos) +
              ofAH F 0 2 F.param * (zH * Tneg) := by ring
          _ = ofAH F 0 2 F.param * (zH * Tneg) := by rw [hq_H, sub_self, zero_add]
      have hv₀_mem : v₀ ∈ kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 1) := by
        intro _; rw [pow_one, hξ0, hv₀_eval]; exact dvd_mul_right _ _
      have hv₁_mem : v₁ ∈ kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 1) := by
        intro _; rw [pow_one, hξ0, hv₁_eval]; exact dvd_mul_right _ _
      have hφ₁_v0 : φ₁.toFun v₀ = u₀ := by
        change layerEval F 0 (b := 2) (j := 1) (by omega)
          (evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd v₀) = u₀
        rw [hv₀_eval, hlayer_param]
      have hφ₁_v1 : φ₁.toFun v₁ = F.D (σ t) * u₁ := by
        change layerEval F 0 (b := 2) (j := 1) (by omega)
          (evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd v₁) = _
        rw [hv₁_eval, hlayer_param, map_mul, hZ_ev]
      have hspan : ∀ c ∈ kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 1),
          ∃ a₀ a₁ : F.A, c = a₀ • v₀ + a₁ • v₁ := by
        intro c hc
        have hev0 : φ₀.toFun c = 0 := by
          have hc1 : ofAH F 0 2 (ξZ F 0) ^ 1 ∣ evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd c := hc ()
          have hred := (redH_eq_zero_iff_dvd F 0 (by omega : 1 ≤ 2) _).mpr hc1
          have hpre : redH F 0 (by omega : 0 ≤ 2) (evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd c) = 0 :=
            (redH_eq_zero_iff_dvd F 0 (by omega : 0 ≤ 2) _).mpr (by rw [pow_zero]; exact one_dvd _)
          exact (layerEval_eq_zero_iff F 0 (b := 2) (j := 0) (by omega) hpre).mpr hred
        rw [hφ₀_apply, ← hθq] at hev0
        have hθ_sum : F.θ (c 0 + q * c 1) = 0 := by
          apply mul_left_cancel₀ hu₀_ne
          rw [mul_zero, map_add, map_mul]; linear_combination hev0
        obtain ⟨a₀, ha₀⟩ := F.ker _ hθ_sum
        change c 0 + q * c 1 = F.param * a₀ at ha₀
        refine ⟨a₀, c 1, ?_⟩
        funext k; fin_cases k
        · change c 0 = a₀ * F.param + c 1 * (-q)
          linear_combination ha₀
        · change c 1 = a₀ * 0 + c 1 * 1
          ring
      have hmax1 : φ₁.maxNorm = max ‖u₀‖ ‖F.D (σ t) * u₁‖ := by
        unfold SemilinOn.maxNorm
        have hle_all : ∀ c ∈ kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 1),
            ‖φ₁.toFun c‖ ≤ max ‖u₀‖ ‖F.D (σ t) * u₁‖ := by
          intro c hc
          obtain ⟨a₀, a₁, rfl⟩ := hspan c hc
          rw [φ₁.map_add' _ _ (Submodule.smul_mem _ _ hv₀_mem) (Submodule.smul_mem _ _ hv₁_mem),
            φ₁.map_smul' a₀ v₀ hv₀_mem, φ₁.map_smul' a₁ v₁ hv₁_mem, hφ₁_v0, hφ₁_v1, θZ_zero]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
          · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (F.norm_le _)
          · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (F.norm_le _)
        apply le_antisymm
        · refine csSup_le ⟨‖u₀‖, ⟨v₀, hv₀_mem, congrArg norm hφ₁_v0⟩⟩ ?_
          rintro _ ⟨c, hc, rfl⟩; exact hle_all c hc
        · have hbdd : BddAbove (Set.image (fun x : Fin 2 → F.A => ‖φ₁.toFun x‖)
              (kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 1) : Set (Fin 2 → F.A))) :=
            ⟨max ‖u₀‖ ‖F.D (σ t) * u₁‖, by rintro _ ⟨c, hc, rfl⟩; exact hle_all c hc⟩
          exact max_le (le_csSup hbdd ⟨v₀, hv₀_mem, congrArg norm hφ₁_v0⟩)
            (le_csSup hbdd ⟨v₁, hv₁_mem, congrArg norm hφ₁_v1⟩)
      rw [SemilinOn.pivotVal, SemilinOn.pivotVal, hmax0, max_eq_left hcase, hmax1]
      have hν0 : -Real.log ‖u₀‖ = y := hνu₀
      rw [hν0]
      unfold I₂_exact
      by_cases ht0 : σ t = 0
      · rw [ite_eq_left ht0, ht0, F.D_zero, zero_mul, norm_zero, max_eq_left (norm_nonneg _), hν0]
        ring
      · rw [ite_eq_right ht0]
        have hne1 : σ t * u₁ ≠ 0 := mul_ne_zero ht0 hu₁_ne
        have hcase_ν : y ≤ νR (σ t) - y := by
          have h1 := (νR_le_iff_norm_le hu₀_ne hne1).mpr hcase
          rw [hνu₀, νR_mul ht0 hu₁_ne, hνu₁] at h1; linarith
        by_cases hdt0 : F.D (σ t) = 0
        · rw [ite_eq_left hdt0, hdt0, zero_mul, norm_zero, max_eq_left (norm_nonneg _), hν0]
          rw [min_eq_left (by linarith)]; ring
        · rw [ite_eq_right hdt0]
          have hne_dt : F.D (σ t) * u₁ ≠ 0 := mul_ne_zero hdt0 hu₁_ne
          have hν_dt : νR (F.D (σ t) * u₁) = νR (F.D (σ t)) - y := by
            rw [νR_mul hdt0 hu₁_ne, hνu₁]; ring
          rcases le_total ‖F.D (σ t) * u₁‖ ‖u₀‖ with hle_dt | hle_dt
          · rw [max_eq_left hle_dt, hν0]
            have h1 := (νR_le_iff_norm_le hu₀_ne hne_dt).mpr hle_dt
            rw [hνu₀, hν_dt] at h1
            rw [min_eq_left (le_min (by linarith) (by linarith))]; ring
          · rw [max_eq_right hle_dt]
            have h1 := (νR_le_iff_norm_le hne_dt hu₀_ne).mpr hle_dt
            rw [hνu₀, hν_dt] at h1
            change y + νR (F.D (σ t) * u₁) = _
            have hmin_eq : min (2 * y) (min (νR (F.D (σ t))) (2 * νR (σ t) - 2 * y)) = νR (F.D (σ t)) := by
              rw [min_eq_left (by linarith : νR (F.D (σ t)) ≤ 2 * νR (σ t) - 2 * y),
                min_eq_right (by linarith : νR (F.D (σ t)) ≤ 2 * y)]
            rw [hν_dt, hmin_eq]; ring
    · -- Case 2: `‖u₀‖ < ‖σ t * u₁‖` (so `σ t ≠ 0` and `νR (σ t) - y < y`).
      have ht0 : σ t ≠ 0 := by
        intro h; rw [h, zero_mul, norm_zero] at hcase; linarith [norm_nonneg u₀]
      have hne1 : σ t * u₁ ≠ 0 := mul_ne_zero ht0 hu₁_ne
      have hnorm_T : ‖F.θ (apos * bneg)‖ ≤ ‖F.θ (F.bracket (σ t) * aneg * bpos)‖ := by
        simp only [map_mul, F.bracket_spec ht, norm_mul, ← hu₀_mul, ← hu₁_mul]
        calc ‖u₀‖ * ‖F.θ bpos‖ * ‖F.θ bneg‖
            = ‖u₀‖ * (‖F.θ bneg‖ * ‖F.θ bpos‖) := by ring
          _ ≤ ‖σ t * u₁‖ * (‖F.θ bneg‖ * ‖F.θ bpos‖) := mul_le_mul_of_nonneg_right hcase.le (by positivity)
          _ = ‖σ t‖ * (‖u₁‖ * ‖F.θ bneg‖) * ‖F.θ bpos‖ := by rw [norm_mul]; ring
      have hT1 : F.bracket (σ t) * aneg * bpos ∈ F.T :=
        F.T.mul_mem (F.T.mul_mem (F.bracket_mem (σ t)) (valGroupPair_fst_mem F (hd 1)))
          (valGroupPair_snd_mem F (hd 0))
      have hT2 : apos * bneg ∈ F.T := F.T.mul_mem (valGroupPair_fst_mem F (hd 0)) (valGroupPair_snd_mem F (hd 1))
      obtain ⟨q, hq⟩ := F.T_dvd hT1 hT2 hnorm_T
      have hq_H : Tpos = ofAH F 0 2 q * (ofAH F 0 2 (F.bracket (σ t)) * Tneg) := by
        apply (hbpos_unit.mul hbneg_unit).mul_right_cancel
        have hq' := congrArg (ofAH F 0 2) hq
        simp only [map_mul] at hq'
        calc Tpos * (ofAH F 0 2 bpos * ofAH F 0 2 bneg)
            = (Tpos * ofAH F 0 2 bpos) * ofAH F 0 2 bneg := by ring
          _ = ofAH F 0 2 apos * ofAH F 0 2 bneg := by rw [hTpos_spec]
          _ = ofAH F 0 2 (F.bracket (σ t)) * ofAH F 0 2 aneg * ofAH F 0 2 bpos * ofAH F 0 2 q := hq'
          _ = ofAH F 0 2 (F.bracket (σ t)) * (Tneg * ofAH F 0 2 bneg) * ofAH F 0 2 bpos * ofAH F 0 2 q := by
                rw [hTneg_spec]
          _ = (ofAH F 0 2 q * (ofAH F 0 2 (F.bracket (σ t)) * Tneg)) *
                (ofAH F 0 2 bpos * ofAH F 0 2 bneg) := by ring
      have hθq : σ t * u₁ * F.θ q = u₀ := by
        have h1 := congrArg (evH F 0 (by omega)) hq_H
        simp only [map_mul, evH_ofAH, θZ_zero, F.bracket_spec ht] at h1
        linear_combination -h1
      have hθq_ne : F.θ q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hθq; exact hu₀_ne hθq.symm
      -- Explicit basis `v₀ = ![1, -q]`, `v₁ = ![0, F.param]` of `kerState ... (fun _ => 1)`.
      let v₀ : Fin 2 → F.A := ![1, -q]
      let v₁ : Fin 2 → F.A := ![0, F.param]
      have hpar_sq : ofAH F 0 2 F.param * ofAH F 0 2 F.param = 0 := by
        rw [← sq, ← ξZ_zero]; exact ofAH_ξZ_pow_eq_zero F 0 2
      have hv₀_eval : evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd v₀ =
          ofAH F 0 2 F.param * (-(ofAH F 0 2 q * zH * Tneg)) := by
        rw [heval_c]
        simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg, mul_one]
        calc Tpos + (ofAH F 0 2 (F.bracket (σ t)) + ofAH F 0 2 F.param * zH) * Tneg * -ofAH F 0 2 q
            = (Tpos - ofAH F 0 2 q * (ofAH F 0 2 (F.bracket (σ t)) * Tneg)) +
              ofAH F 0 2 F.param * (-(ofAH F 0 2 q * zH * Tneg)) := by ring
          _ = ofAH F 0 2 F.param * (-(ofAH F 0 2 q * zH * Tneg)) := by rw [← hq_H, sub_self, zero_add]
      have hv₁_eval : evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd v₁ =
          ofAH F 0 2 F.param * (ofAH F 0 2 (F.bracket (σ t)) * Tneg) := by
        rw [heval_c]
        simp only [v₁, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_zero, zero_add]
        calc (ofAH F 0 2 (F.bracket (σ t)) + ofAH F 0 2 F.param * zH) * Tneg * ofAH F 0 2 F.param
            = ofAH F 0 2 F.param * (ofAH F 0 2 (F.bracket (σ t)) * Tneg) +
              (ofAH F 0 2 F.param * ofAH F 0 2 F.param) * (zH * Tneg) := by ring
          _ = ofAH F 0 2 F.param * (ofAH F 0 2 (F.bracket (σ t)) * Tneg) := by rw [hpar_sq, zero_mul, add_zero]
      have hv₀_mem : v₀ ∈ kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 1) := by
        intro _; rw [pow_one, hξ0, hv₀_eval]; exact dvd_mul_right _ _
      have hv₁_mem : v₁ ∈ kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 1) := by
        intro _; rw [pow_one, hξ0, hv₁_eval]; exact dvd_mul_right _ _
      have hφ₁_v0 : φ₁.toFun v₀ = -(F.θ q * F.D (σ t) * u₁) := by
        change layerEval F 0 (b := 2) (j := 1) (by omega)
          (evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd v₀) = _
        rw [hv₀_eval, hlayer_param, map_neg, map_mul, map_mul, evH_ofAH, θZ_zero, hZ_ev]
      have hφ₁_v1 : φ₁.toFun v₁ = σ t * u₁ := by
        change layerEval F 0 (b := 2) (j := 1) (by omega)
          (evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd v₁) = _
        rw [hv₁_eval, hlayer_param, map_mul, evH_ofAH, θZ_zero, F.bracket_spec ht]
      have hspan : ∀ c ∈ kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 1),
          ∃ a₀ a₁ : F.A, c = a₀ • v₀ + a₁ • v₁ := by
        intro c hc
        have hev0 : φ₀.toFun c = 0 := by
          have hc1 : ofAH F 0 2 (ξZ F 0) ^ 1 ∣ evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd c := hc ()
          have hred := (redH_eq_zero_iff_dvd F 0 (by omega : 1 ≤ 2) _).mpr hc1
          have hpre : redH F 0 (by omega : 0 ≤ 2) (evalRow F (isolatedMarkRow F σ 0 2 (by omega) t) hd c) = 0 :=
            (redH_eq_zero_iff_dvd F 0 (by omega : 0 ≤ 2) _).mpr (by rw [pow_zero]; exact one_dvd _)
          exact (layerEval_eq_zero_iff F 0 (b := 2) (j := 0) (by omega) hpre).mpr hred
        rw [hφ₀_apply, ← hθq] at hev0
        have hθ_sum : F.θ (q * c 0 + c 1) = 0 := by
          apply mul_left_cancel₀ hne1
          rw [mul_zero, map_add, map_mul]; linear_combination hev0
        obtain ⟨a₁, ha₁⟩ := F.ker _ hθ_sum
        change q * c 0 + c 1 = F.param * a₁ at ha₁
        refine ⟨c 0, a₁, ?_⟩
        funext k; fin_cases k
        · change c 0 = c 0 * 1 + a₁ * 0
          ring
        · change c 1 = c 0 * (-q) + a₁ * F.param
          linear_combination ha₁
      have hmax1 : φ₁.maxNorm = max ‖σ t * u₁‖ ‖F.θ q * F.D (σ t) * u₁‖ := by
        unfold SemilinOn.maxNorm
        have hle_all : ∀ c ∈ kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 1),
            ‖φ₁.toFun c‖ ≤ max ‖σ t * u₁‖ ‖F.θ q * F.D (σ t) * u₁‖ := by
          intro c hc
          obtain ⟨a₀, a₁, rfl⟩ := hspan c hc
          rw [φ₁.map_add' _ _ (Submodule.smul_mem _ _ hv₀_mem) (Submodule.smul_mem _ _ hv₁_mem),
            φ₁.map_smul' a₀ v₀ hv₀_mem, φ₁.map_smul' a₁ v₁ hv₁_mem, hφ₁_v0, hφ₁_v1, θZ_zero]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_mul, norm_neg]
            exact (mul_le_of_le_one_left (norm_nonneg _) (F.norm_le _)).trans (le_max_right _ _)
          · rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (F.norm_le _)).trans (le_max_left _ _)
        apply le_antisymm
        · refine csSup_le ⟨‖σ t * u₁‖, ⟨v₁, hv₁_mem, congrArg norm hφ₁_v1⟩⟩ ?_
          rintro _ ⟨c, hc, rfl⟩; exact hle_all c hc
        · have hbdd : BddAbove (Set.image (fun x : Fin 2 → F.A => ‖φ₁.toFun x‖)
              (kerState F (isolatedMarkSystem F σ 0 2 (by omega) t) hd (fun _ => 1) : Set (Fin 2 → F.A))) :=
            ⟨max ‖σ t * u₁‖ ‖F.θ q * F.D (σ t) * u₁‖, by rintro _ ⟨c, hc, rfl⟩; exact hle_all c hc⟩
          exact max_le (le_csSup hbdd ⟨v₁, hv₁_mem, congrArg norm hφ₁_v1⟩)
            (le_csSup hbdd ⟨v₀, hv₀_mem, (congrArg norm hφ₁_v0).trans (norm_neg _)⟩)
      rw [SemilinOn.pivotVal, SemilinOn.pivotVal, hmax0, max_eq_right hcase.le, hmax1]
      have hν1 : -Real.log ‖σ t * u₁‖ = νR (σ t) - y := by
        change νR (σ t * u₁) = _; rw [νR_mul ht0 hu₁_ne, hνu₁]; ring
      have hνq : νR (F.θ q) = 2 * y - νR (σ t) := by
        have h1 := congrArg νR hθq
        rw [νR_mul hne1 hθq_ne, hνu₀, νR_mul ht0 hu₁_ne, hνu₁] at h1; linarith
      have hcase_ν : νR (σ t) - y ≤ y := by
        have h1 := (νR_le_iff_norm_le hne1 hu₀_ne).mpr hcase.le
        rw [hνu₀, νR_mul ht0 hu₁_ne, hνu₁] at h1; linarith
      rw [hν1]
      unfold I₂_exact
      rw [ite_eq_right ht0]
      by_cases hdt0 : F.D (σ t) = 0
      · rw [ite_eq_left hdt0, hdt0, mul_zero, zero_mul, norm_zero, max_eq_left (norm_nonneg _), hν1]
        rw [min_eq_right (by linarith)]; ring
      · rw [ite_eq_right hdt0]
        have hne_dt : F.θ q * F.D (σ t) * u₁ ≠ 0 := mul_ne_zero (mul_ne_zero hθq_ne hdt0) hu₁_ne
        have hν_dt : νR (F.θ q * F.D (σ t) * u₁) = νR (F.D (σ t)) - (νR (σ t) - y) := by
          rw [νR_mul (mul_ne_zero hθq_ne hdt0) hu₁_ne, νR_mul hθq_ne hdt0, hνq, hνu₁]; ring
        rcases le_total ‖F.θ q * F.D (σ t) * u₁‖ ‖σ t * u₁‖ with hle_dt | hle_dt
        · rw [max_eq_left hle_dt, hν1]
          have h1 := (νR_le_iff_norm_le hne1 hne_dt).mpr hle_dt
          change νR (σ t * u₁) ≤ _ at h1
          rw [νR_mul ht0 hu₁_ne, hνu₁, hν_dt] at h1
          have hmin_eq : min (2 * y) (min (νR (F.D (σ t))) (2 * νR (σ t) - 2 * y)) =
              2 * νR (σ t) - 2 * y := by
            rw [min_eq_right (by linarith : 2 * νR (σ t) - 2 * y ≤ νR (F.D (σ t))),
              min_eq_right (by linarith : 2 * νR (σ t) - 2 * y ≤ 2 * y)]
          linarith
        · rw [max_eq_right hle_dt]
          have h1 := (νR_le_iff_norm_le hne_dt hne1).mpr hle_dt
          change _ ≤ νR (σ t * u₁) at h1
          rw [νR_mul ht0 hu₁_ne, hνu₁, hν_dt] at h1
          change (νR (σ t) - y) + νR (F.θ q * F.D (σ t) * u₁) = _
          rw [hν_dt]
          have hmin_eq : min (2 * y) (min (νR (F.D (σ t))) (2 * νR (σ t) - 2 * y)) =
              νR (F.D (σ t)) := by
            rw [min_eq_left (by linarith : νR (F.D (σ t)) ≤ 2 * νR (σ t) - 2 * y),
              min_eq_right (by linarith : νR (F.D (σ t)) ≤ 2 * y)]
          linarith
  exact congrFun hfun y

/-- Exact isolated-slot order-1 formula (`lem:E1layers`) at any slot `s : ℤ` and any real `u, w`. -/
theorem lem_E1layers_order1_exact {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) (t : K) (u w : ℝ) :
    realWeightedPivotSum F (isolatedMarkSystem F σ s 1 (by omega) t) ![u * w / 2, -(u * w / 2)] =
      (p.val : ℝ) ^ (-s) * I₁_exact (σ t) ((p.val : ℝ) ^ s * u * w) := by
  rw [isolatedMarkSystem_slot_transport, lem_E1layers_order1_slot0 F σ t]
  congr 2; ring

/-- Exact isolated-slot order-2 formula (`lem:E1layers`) at any slot `s : ℤ` and any real `u, w`. -/
theorem lem_E1layers_order2_exact {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) {t : K} (ht : ‖σ t‖ ≤ 1) (u w : ℝ) :
    realWeightedPivotSum F (isolatedMarkSystem F σ s 2 (by omega) t) ![u * w / 2, -(u * w / 2)] =
      (p.val : ℝ) ^ (-s) * I₂_exact (σ t) (F.D (σ t)) ((p.val : ℝ) ^ s * u * w) := by
  rw [isolatedMarkSystem_slot_transport, lem_E1layers_order2_slot0 F σ ht]
  congr 2; ring

/-- Order-1 lower bound (`lem:E1layers`): if `ν(t) ≥ c`, then at `x = p^s · u · w`,
the isolated weighted pivot sum is at least `p^{-s} · I₁(c, x)`. -/
theorem lem_E1layers_order1_ge {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) {t : K} {c : ℝ}
    (hc : σ t = 0 ∨ c ≤ νR (σ t)) (u w : ℝ) :
    (p.val : ℝ) ^ (-s) * I₁ c ((p.val : ℝ) ^ s * u * w) ≤
      realWeightedPivotSum F (isolatedMarkSystem F σ s 1 (by omega) t) ![u * w / 2, -(u * w / 2)] := by
  rw [lem_E1layers_order1_exact F σ s t u w]
  have hp : (0 : ℝ) < (p.val : ℝ) ^ (-s) := zpow_pos (by exact_mod_cast p.prop.pos) _
  exact mul_le_mul_of_nonneg_left (I₁_le_I₁_exact hc _) hp.le

/-- Order-2 lower bound (`lem:E1layers`): if `ν(t) ≥ c` and `ν(∂t) ≥ d`, then at `x = p^s · u · w`,
the isolated weighted pivot sum is at least `p^{-s} · I₂(c, d, x)`. -/
theorem lem_E1layers_order2_ge {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) {t : K} (ht : ‖σ t‖ ≤ 1) {c d : ℝ}
    (hc : σ t = 0 ∨ c ≤ νR (σ t)) (hd : F.D (σ t) = 0 ∨ d ≤ νR (F.D (σ t))) (u w : ℝ) :
    (p.val : ℝ) ^ (-s) * I₂ c d ((p.val : ℝ) ^ s * u * w) ≤
      realWeightedPivotSum F (isolatedMarkSystem F σ s 2 (by omega) t) ![u * w / 2, -(u * w / 2)] := by
  rw [lem_E1layers_order2_exact F σ s ht u w]
  have hp : (0 : ℝ) < (p.val : ℝ) ^ (-s) := zpow_pos (by exact_mod_cast p.prop.pos) _
  exact mul_le_mul_of_nonneg_left (I₂_le_I₂_exact hc hd _) hp.le

end FirstTwoLayers

/-! ## Section 5: Explicit Integrated Layer Formulas (`B₁`, `B₂`, `D(I, w)`, `G(I)`, `G(J)`) -/

section IntegratedLayers

/-- The triangle integrand `min (w * z) (2 - w * z)`. -/
def tri (w z : ℝ) : ℝ := min (w * z) (2 - w * z)

/-- Reciprocal frequency mass `R([a, b)) = ∫_a^b dz / z²`. -/
def intervalMass (a b : ℝ) : ℝ := ∫ z in a..b, (1 : ℝ) / z ^ 2

/-- Signed integrated triangle `D([a, b), w) = ∫_a^b min(w z, 2 - w z) dz / z²`. -/
def D_int (a b w : ℝ) : ℝ := ∫ z in a..b, tri w z / z ^ 2

/-- Integrated order-1 layer bound `B₁(c, w; [a, b)) = ∫_a^b I₁(c, w z) dz / z²`. -/
def B₁ (c w a b : ℝ) : ℝ := ∫ z in a..b, I₁ c (w * z) / z ^ 2

/-- Integrated order-2 layer bound `B₂(c, d, w; [a, b)) = ∫_a^b I₂(c, d, w z) dz / z²`. -/
def B₂ (c d w a b : ℝ) : ℝ := ∫ z in a..b, I₂ c d (w * z) / z ^ 2

/-- Averaged signed triangle `G([a, b)) = (1/2) (D([a, b), 1) + D([a, b), 3/4))`
(`oeis-a274721-direct.tex` L186). -/
def G_int (a b : ℝ) : ℝ := (1 / 2 : ℝ) * (D_int a b 1 + D_int a b (3 / 4))

private lemma continuousOn_inv_sq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun z : ℝ => (1 : ℝ) / z ^ 2) (Set.uIcc a b) := by
  refine continuousOn_const.div (continuousOn_pow 2) fun z hz => ?_
  have hz_pos : 0 < z := lt_of_lt_of_le (lt_min ha hb) hz.1
  exact pow_ne_zero 2 hz_pos.ne'

private lemma continuousOn_inv_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun z : ℝ => (1 : ℝ) / z) (Set.uIcc a b) := by
  refine continuousOn_const.div continuousOn_id fun z hz => ?_
  have hz_pos : 0 < z := lt_of_lt_of_le (lt_min ha hb) hz.1
  exact hz_pos.ne'

private lemma continuousOn_tri_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ) :
    ContinuousOn (fun z : ℝ => tri w z / z ^ 2) (Set.uIcc a b) := by
  have htri : Continuous (fun z : ℝ => tri w z) :=
    (continuous_const.mul continuous_id).min (continuous_const.sub (continuous_const.mul continuous_id))
  refine htri.continuousOn.div (continuousOn_pow 2) fun z hz => ?_
  have hz_pos : 0 < z := lt_of_lt_of_le (lt_min ha hb) hz.1
  exact pow_ne_zero 2 hz_pos.ne'

/-- Exact formula `R([a, b)) = 1/a - 1/b` for `0 < a, 0 < b`. -/
theorem R_int_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    intervalMass a b = 1 / a - 1 / b := by
  unfold intervalMass
  have hderiv : ∀ z ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => -(1 / t)) (1 / z ^ 2) z := by
    intro z hz
    have hz_ne : z ≠ 0 := (lt_of_lt_of_le (lt_min ha hb) hz.1).ne'
    have h1 := (hasDerivAt_inv hz_ne).neg
    convert h1 using 1
    · funext t; simp [one_div]
    · simp [one_div]
  have hint : IntervalIntegrable (fun z : ℝ => (1 : ℝ) / z ^ 2) MeasureTheory.volume a b :=
    (continuousOn_inv_sq_of_pos ha hb).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Equality of `D_int a b w` with the Lebesgue set integral over `[a, b)` (`Ico`). -/
theorem D_int_eq_setIntegral_Ico {a b : ℝ} (hab : a ≤ b) (w : ℝ) :
    D_int a b w = ∫ z in Set.Ico a b, tri w z / z ^ 2 := by
  unfold D_int
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Ico_eq_integral_Ioo]

/-- Change of variables for slot `s`: integrating `p^{-s} f(p^s u) / u²` on `[a, b]`
equals integrating `f(z) / z²` on `[p^s a, p^s b]`. -/
theorem integral_slot_change_of_var (p : Nat.Primes) (s : ℤ) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ u in a..b, (p.val : ℝ) ^ (-s) * f ((p.val : ℝ) ^ s * u) / u ^ 2) =
      ∫ z in ((p.val : ℝ) ^ s * a)..((p.val : ℝ) ^ s * b), f z / z ^ 2 := by
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hps_pos : (0 : ℝ) < (p.val : ℝ) ^ s := zpow_pos hp_pos s
  have hps_ne : (p.val : ℝ) ^ s ≠ 0 := hps_pos.ne'
  have hrew : ∀ u : ℝ,
      (p.val : ℝ) ^ (-s) * f ((p.val : ℝ) ^ s * u) / u ^ 2 =
      (p.val : ℝ) ^ s * (f ((p.val : ℝ) ^ s * u) / ((p.val : ℝ) ^ s * u) ^ 2) := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · rw [zpow_neg]
      field_simp [hps_ne, hu]
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun z => f z / z ^ 2) hps_ne,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hps_ne, one_mul]

/-- Closed-form `D([a, b), w)` when `w * b ≤ 1`: `D([a, b), w) = w * log(b / a)`. -/
theorem D_int_eq_of_mul_le_one {a b w : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 ≤ w)
    (hwb : w * b ≤ 1) :
    D_int a b w = w * Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  unfold D_int
  have hcongr : Set.EqOn (fun z : ℝ => tri w z / z ^ 2) (fun z : ℝ => w * (1 / z)) (Set.uIcc a b) := by
    intro z hz
    rw [Set.uIcc_of_le hab] at hz
    have hz_pos : 0 < z := lt_of_lt_of_le ha hz.1
    have hwz : w * z ≤ 1 := (mul_le_mul_of_nonneg_left hz.2 hw).trans hwb
    simp only [tri, min_eq_left (by linarith : w * z ≤ 2 - w * z)]
    field_simp [hz_pos.ne']
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_one_div_of_pos ha hb]

/-- Closed-form `D([a, b), w)` when `1 ≤ w * a`:
`D([a, b), w) = 2 * (1/a - 1/b) - w * log(b / a)` (`oeis-a274721-direct.tex` L203). -/
theorem D_int_eq_of_one_le_mul {a b w : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 ≤ w)
    (hwa : 1 ≤ w * a) :
    D_int a b w = 2 * (1 / a - 1 / b) - w * Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  unfold D_int
  have hcongr : Set.EqOn (fun z : ℝ => tri w z / z ^ 2)
      (fun z : ℝ => 2 * (1 / z ^ 2) - w * (1 / z)) (Set.uIcc a b) := by
    intro z hz
    rw [Set.uIcc_of_le hab] at hz
    have hz_pos : 0 < z := lt_of_lt_of_le ha hz.1
    have hwz : 1 ≤ w * z := hwa.trans (mul_le_mul_of_nonneg_left hz.1 hw)
    simp only [tri, min_eq_right (by linarith : 2 - w * z ≤ w * z)]
    field_simp [hz_pos.ne']
  have hint1 : IntervalIntegrable (fun z : ℝ => 2 * (1 / z ^ 2)) MeasureTheory.volume a b :=
    (continuousOn_inv_sq_of_pos ha hb).intervalIntegrable.const_mul 2
  have hint2 : IntervalIntegrable (fun z : ℝ => w * (1 / z)) MeasureTheory.volume a b :=
    (continuousOn_inv_of_pos ha hb).intervalIntegrable.const_mul w
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_div_of_pos ha hb]
  change 2 * intervalMass a b - w * Real.log (b / a) = _
  rw [R_int_eq ha hb]

/-- Closed-form `D([a, b), w)` when `w * a ≤ 1 ≤ w * b` (straddling `1/w`):
`D([a, b), w) = w * (2 - log(w² * a * b)) - 2 / b` (`oeis-a274721-direct.tex` L203). -/
theorem D_int_eq_of_straddle {a b w : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hwa : w * a ≤ 1) (hwb : 1 ≤ w * b) :
    D_int a b w = w * (2 - Real.log (w ^ 2 * a * b)) - 2 / b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hw_pos : 0 < w := by
    by_contra h
    push Not at h
    have : w * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hb.le
    linarith
  have h1w_pos : 0 < 1 / w := one_div_pos.mpr hw_pos
  have ha_le : a ≤ 1 / w := by
    rw [le_div_iff₀ hw_pos]; linarith
  have hb_ge : 1 / w ≤ b := by
    rw [div_le_iff₀ hw_pos]; linarith
  have hint_l : IntervalIntegrable (fun z : ℝ => tri w z / z ^ 2) MeasureTheory.volume a (1 / w) :=
    (continuousOn_tri_div_sq ha h1w_pos w).intervalIntegrable
  have hint_r : IntervalIntegrable (fun z : ℝ => tri w z / z ^ 2) MeasureTheory.volume (1 / w) b :=
    (continuousOn_tri_div_sq h1w_pos hb w).intervalIntegrable
  have hsplit : D_int a b w = D_int a (1 / w) w + D_int (1 / w) b w := by
    unfold D_int
    exact (intervalIntegral.integral_add_adjacent_intervals hint_l hint_r).symm
  rw [hsplit,
    D_int_eq_of_mul_le_one ha ha_le hw_pos.le (by rw [mul_one_div_cancel hw_pos.ne']),
    D_int_eq_of_one_le_mul h1w_pos hb_ge hw_pos.le (by rw [mul_one_div_cancel hw_pos.ne'])]
  have hlog1 : Real.log ((1 / w) / a) = -Real.log (w * a) := by
    rw [show (1 / w) / a = (w * a)⁻¹ by field_simp [hw_pos.ne', ha.ne'], Real.log_inv]
  have hlog2 : Real.log (b / (1 / w)) = Real.log (w * b) := by
    congr 1; field_simp [hw_pos.ne']
  have hlog_sum : Real.log (w * a) + Real.log (w * b) = Real.log (w ^ 2 * a * b) := by
    rw [← Real.log_mul (mul_pos hw_pos ha).ne' (mul_pos hw_pos hb).ne']
    congr 1; ring
  have hinv_inv : 1 / (1 / w) = w := one_div_one_div w
  rw [hlog1, hlog2, hinv_inv]
  linear_combination -w * hlog_sum

/-- Unified closed-form `D([a, b), w)` for ANY `0 < a ≤ b` and `0 ≤ w`. -/
theorem D_int_closed_form {a b w : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 ≤ w) :
    D_int a b w =
      if w * b ≤ 1 then w * Real.log (b / a)
      else if 1 ≤ w * a then 2 * (1 / a - 1 / b) - w * Real.log (b / a)
      else w * (2 - Real.log (w ^ 2 * a * b)) - 2 / b := by
  by_cases h1 : w * b ≤ 1
  · rw [ite_eq_left h1]; exact D_int_eq_of_mul_le_one ha hab hw h1
  · rw [ite_eq_right h1]
    by_cases h2 : 1 ≤ w * a
    · rw [ite_eq_left h2]; exact D_int_eq_of_one_le_mul ha hab hw h2
    · rw [ite_eq_right h2]
      exact D_int_eq_of_straddle ha hab (le_of_not_ge h2) (le_of_not_ge h1)

/-! ### Scaling helpers for `B₁` and `B₂` (used by M5.2 `SpectralBound17`) -/

/-- Exact scaling identity `B₁(c, λ c; [a, b)) = (c / 2) * D([a, b), λ)` for `c ≥ 0`. -/
theorem B₁_eq_half_mul_D_int {c lam a b : ℝ} (hc : 0 ≤ c) :
    B₁ c (lam * c) a b = (c / 2) * D_int a b lam := by
  unfold B₁ D_int I₁ tri
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z _ => ?_
  have h1 : min (lam * c * z / 2) (c - lam * c * z / 2) =
      (c / 2) * min (lam * z) (2 - lam * z) := by
    rw [mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ c / 2)]
    congr 1 <;> ring
  rw [h1]; ring

/-- Order-2 lower bound at `p = 17` (where `d = c - δ`, `δ ≥ 0`):
`B₂(c, c - δ, λ c; [a, b)) ≥ c * D([a, b), λ) - δ * R([a, b))`. -/
theorem B₂_ge_mul_D_int_sub {c δ lam a b : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (ha : 0 < a) (hab : a ≤ b) :
    c * D_int a b lam - δ * intervalMass a b ≤ B₂ c (c - δ) (lam * c) a b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  unfold B₂ D_int intervalMass
  have hcont_I2 : ContinuousOn (fun z : ℝ => I₂ c (c - δ) (lam * c * z) / z ^ 2) (Set.uIcc a b) := by
    have hI2 : Continuous (fun z : ℝ => I₂ c (c - δ) (lam * c * z)) :=
      (continuous_const.mul continuous_id).min
        (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_id)))
    refine hI2.continuousOn.div (continuousOn_pow 2) fun z hz => ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le (lt_min ha hb) hz.1).ne'
  have hint_tri : IntervalIntegrable (fun z : ℝ => c * (tri lam z / z ^ 2)) MeasureTheory.volume a b :=
    (continuousOn_tri_div_sq ha hb lam).intervalIntegrable.const_mul c
  have hint_R : IntervalIntegrable (fun z : ℝ => δ * (1 / z ^ 2)) MeasureTheory.volume a b :=
    (continuousOn_inv_sq_of_pos ha hb).intervalIntegrable.const_mul δ
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hint_tri hint_R]
  refine intervalIntegral.integral_mono_on hab (hint_tri.sub hint_R) hcont_I2.intervalIntegrable ?_
  intro z hz
  have hz_pos : 0 < z := lt_of_lt_of_le ha hz.1
  have hpt : c * tri lam z - δ ≤ I₂ c (c - δ) (lam * c * z) := by
    unfold I₂ tri
    have htri_le1 : min (lam * z) (2 - lam * z) ≤ 1 := by
      rcases le_total (lam * z) 1 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    have hcmul : c * min (lam * z) (2 - lam * z) = min (lam * c * z) (2 * c - lam * c * z) := by
      rw [mul_min_of_nonneg _ _ hc]; congr 1 <;> ring
    rw [hcmul]
    refine le_min ?_ (le_min ?_ ?_)
    · linarith [min_le_left (lam * c * z) (2 * c - lam * c * z)]
    · have : min (lam * c * z) (2 * c - lam * c * z) ≤ c := by
        rw [← hcmul]; calc c * min (lam * z) (2 - lam * z) ≤ c * 1 :=
            mul_le_mul_of_nonneg_left htri_le1 hc
          _ = c := mul_one c
      linarith
    · linarith [min_le_right (lam * c * z) (2 * c - lam * c * z)]
  have hdiv := div_le_div_of_nonneg_right hpt (sq_nonneg z)
  have hlhs : c * (tri lam z / z ^ 2) - δ * (1 / z ^ 2) = (c * tri lam z - δ) / z ^ 2 := by
    field_simp [hz_pos.ne']
  rwa [hlhs]

/-- Order-2 exact constant value when `d = -c` and `0 ≤ λ * a`, `λ * b ≤ 3`
(e.g. `p ∣ M`, `p > 3`, `p ≠ 17` on `J = [4/5, 3/2)` with `λ = 3/2` or `λ = 0`):
`B₂(c, -c, λ c; [a, b)) = -c * R([a, b))`. -/
theorem B₂_eq_neg_mul_R_int {c lam a b : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (ha : 0 < a) (hab : a ≤ b) (h3 : lam * b ≤ 3) :
    B₂ c (-c) (lam * c) a b = -c * intervalMass a b := by
  unfold B₂ intervalMass
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [Set.uIcc_of_le hab] at hz
  have hz_pos : 0 < z := lt_of_lt_of_le ha hz.1
  have h1 : 0 ≤ lam * z := mul_nonneg hlam hz_pos.le
  have h2 : lam * z ≤ 3 := (mul_le_mul_of_nonneg_left hz.2 hlam).trans h3
  have hI2 : I₂ c (-c) (lam * c * z) = -c := by
    unfold I₂
    have hle1 : -c ≤ 2 * c - lam * c * z := by
      have : lam * c * z ≤ 3 * c := by nlinarith
      linarith
    have hle2 : -c ≤ lam * c * z := by
      have : 0 ≤ lam * c * z := by nlinarith
      linarith
    rw [min_eq_left hle1, min_eq_right hle2]
  rw [hI2]; ring

/-- Zero-weight layer integrals (for small primes `p = 2, 3` or weight-zero places):
if `c ≥ 0` and `d ≤ 0`, then `B₁(c, 0; [a, b)) = 0` and `B₂(c, d, 0; [a, b)) = d * R([a, b))`. -/
theorem B₁_zero_weight {c a b : ℝ} (hc : 0 ≤ c) : B₁ c 0 a b = 0 := by
  unfold B₁ I₁
  have h0 : ∀ z : ℝ, min (0 * z / 2) (c - 0 * z / 2) / z ^ 2 = 0 := fun z => by
    simp [min_eq_left hc]
  simp_rw [h0]
  exact intervalIntegral.integral_zero

theorem B₂_zero_weight {c d a b : ℝ} (hc : 0 ≤ c) (hd : d ≤ 0) :
    B₂ c d 0 a b = d * intervalMass a b := by
  unfold B₂ intervalMass I₂
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z _ => ?_
  have hmin : min (0 * z) (min d (2 * c - 0 * z)) = d := by
    simp only [zero_mul, sub_zero, min_eq_left (by linarith : d ≤ 2 * c), min_eq_right hd]
  rw [hmin]; ring

/-- Integrated order-1 layer lower bound (`lem:E1layers` integrated against `dR(u)`):
for any `0 < a ≤ b` and isolated mark `P = [α_v + t β_v]` at slot `s` with `ν(t) ≥ c`,
`B₁(c, w; [p^s a, p^s b)) ≤ ∫ u in a..b, realWeightedPivotSum (isolatedMarkSystem s 1 t) ![u w / 2, -u w / 2] / u²`. -/
theorem lem_E1layers_order1_integral_ge {p : Nat.Primes} (F : Fontaine p)
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) {t : K} {c : ℝ}
    (hc : σ t = 0 ∨ c ≤ νR (σ t)) {w a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    B₁ c w ((p.val : ℝ) ^ s * a) ((p.val : ℝ) ^ s * b) ≤
      ∫ u in a..b,
        realWeightedPivotSum F (isolatedMarkSystem F σ s 1 (by omega) t)
          ![u * w / 2, -(u * w / 2)] / u ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  unfold B₁
  have hchg := integral_slot_change_of_var p s (fun z => I₁ c (w * z)) a b
  rw [← hchg]
  have hcont_l : ContinuousOn
      (fun u : ℝ => (p.val : ℝ) ^ (-s) * I₁ c (w * ((p.val : ℝ) ^ s * u)) / u ^ 2) (Set.uIcc a b) := by
    have hI1 : Continuous (fun u : ℝ => I₁ c (w * ((p.val : ℝ) ^ s * u))) := by
      unfold I₁
      have hlin : Continuous (fun u : ℝ => w * ((p.val : ℝ) ^ s * u) / 2) :=
        (continuous_const.mul (continuous_const.mul continuous_id)).div_const 2
      exact hlin.min (continuous_const.sub hlin)
    refine (continuous_const.mul hI1).continuousOn.div (continuousOn_pow 2) fun u hu => ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le (lt_min ha hb) hu.1).ne'
  have hcont_r : ContinuousOn
      (fun u : ℝ => realWeightedPivotSum F (isolatedMarkSystem F σ s 1 (by omega) t)
        ![u * w / 2, -(u * w / 2)] / u ^ 2) (Set.uIcc a b) := by
    have hnum : Continuous (fun u : ℝ =>
        realWeightedPivotSum F (isolatedMarkSystem F σ s 1 (by omega) t)
          ![u * w / 2, -(u * w / 2)]) := by
      refine (realWeightedPivotSum_continuous F (isolatedMarkSystem F σ s 1 (by omega) t)).comp ?_
      refine continuous_pi fun k => ?_; fin_cases k
      · exact (continuous_id.mul continuous_const).div_const 2
      · exact ((continuous_id.mul continuous_const).div_const 2).neg
    refine hnum.continuousOn.div (continuousOn_pow 2) fun u hu => ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le (lt_min ha hb) hu.1).ne'
  refine intervalIntegral.integral_mono_on hab hcont_l.intervalIntegrable hcont_r.intervalIntegrable ?_
  intro u _
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg u)
  have hpt := lem_E1layers_order1_ge F σ s hc u w
  rwa [show (p.val : ℝ) ^ s * u * w = w * ((p.val : ℝ) ^ s * u) by ring] at hpt

/-- Integrated order-2 layer lower bound (`lem:E1layers` integrated against `dR(u)`):
for any `0 < a ≤ b` and isolated mark `P = [α_v + t β_v]` at slot `s` with `‖σ t‖ ≤ 1`,
`ν(t) ≥ c`, `ν(∂t) ≥ d`,
`B₂(c, d, w; [p^s a, p^s b)) ≤ ∫ u in a..b, realWeightedPivotSum (isolatedMarkSystem s 2 t) ![u w / 2, -u w / 2] / u²`. -/
theorem lem_E1layers_order2_integral_ge {p : Nat.Primes} (F : Fontaine p)
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) {t : K} (ht : ‖σ t‖ ≤ 1) {c d : ℝ}
    (hc : σ t = 0 ∨ c ≤ νR (σ t)) (hd : F.D (σ t) = 0 ∨ d ≤ νR (F.D (σ t)))
    {w a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    B₂ c d w ((p.val : ℝ) ^ s * a) ((p.val : ℝ) ^ s * b) ≤
      ∫ u in a..b,
        realWeightedPivotSum F (isolatedMarkSystem F σ s 2 (by omega) t)
          ![u * w / 2, -(u * w / 2)] / u ^ 2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  unfold B₂
  have hchg := integral_slot_change_of_var p s (fun z => I₂ c d (w * z)) a b
  rw [← hchg]
  have hcont_l : ContinuousOn
      (fun u : ℝ => (p.val : ℝ) ^ (-s) * I₂ c d (w * ((p.val : ℝ) ^ s * u)) / u ^ 2) (Set.uIcc a b) := by
    have hI2 : Continuous (fun u : ℝ => I₂ c d (w * ((p.val : ℝ) ^ s * u))) := by
      unfold I₂
      have hlin : Continuous (fun u : ℝ => w * ((p.val : ℝ) ^ s * u)) :=
        continuous_const.mul (continuous_const.mul continuous_id)
      exact hlin.min (continuous_const.min (continuous_const.sub hlin))
    refine (continuous_const.mul hI2).continuousOn.div (continuousOn_pow 2) fun u hu => ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le (lt_min ha hb) hu.1).ne'
  have hcont_r : ContinuousOn
      (fun u : ℝ => realWeightedPivotSum F (isolatedMarkSystem F σ s 2 (by omega) t)
        ![u * w / 2, -(u * w / 2)] / u ^ 2) (Set.uIcc a b) := by
    have hnum : Continuous (fun u : ℝ =>
        realWeightedPivotSum F (isolatedMarkSystem F σ s 2 (by omega) t)
          ![u * w / 2, -(u * w / 2)]) := by
      refine (realWeightedPivotSum_continuous F (isolatedMarkSystem F σ s 2 (by omega) t)).comp ?_
      refine continuous_pi fun k => ?_; fin_cases k
      · exact (continuous_id.mul continuous_const).div_const 2
      · exact ((continuous_id.mul continuous_const).div_const 2).neg
    refine hnum.continuousOn.div (continuousOn_pow 2) fun u hu => ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le (lt_min ha hb) hu.1).ne'
  refine intervalIntegral.integral_mono_on hab hcont_l.intervalIntegrable hcont_r.intervalIntegrable ?_
  intro u _
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg u)
  have hpt := lem_E1layers_order2_ge F σ s ht hc hd u w
  rwa [show (p.val : ℝ) ^ s * u * w = w * ((p.val : ℝ) ^ s * u) by ring] at hpt

/-! ### Exact values and certified numerical bounds for `I = [2/5, 9/5)` and `J = [4/5, 3/2)` -/

theorem R_I_val : intervalMass (2 / 5) (9 / 5) = 35 / 18 := by
  rw [R_int_eq (by norm_num) (by norm_num)]; norm_num

theorem R_J_val : intervalMass (4 / 5) (3 / 2) = 7 / 12 := by
  rw [R_int_eq (by norm_num) (by norm_num)]; norm_num

theorem R_total_val : intervalMass (2 / 5) (9 / 5) + intervalMass (4 / 5) (3 / 2) = 91 / 36 := by
  rw [R_I_val, R_J_val]; norm_num

theorem D_I_one : D_int (2 / 5) (9 / 5) 1 = 8 / 9 - Real.log (18 / 25) := by
  rw [D_int_eq_of_straddle (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num; ring

theorem D_I_three_quarters :
    D_int (2 / 5) (9 / 5) (3 / 4) = 7 / 18 - (3 / 4) * Real.log (81 / 200) := by
  rw [D_int_eq_of_straddle (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num; ring

theorem D_J_one : D_int (4 / 5) (3 / 2) 1 = 2 / 3 - Real.log (6 / 5) := by
  rw [D_int_eq_of_straddle (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num; ring

theorem D_J_three_quarters :
    D_int (4 / 5) (3 / 2) (3 / 4) = 1 / 6 - (3 / 4) * Real.log (27 / 40) := by
  rw [D_int_eq_of_straddle (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num; ring

theorem D_I_three_halves :
    D_int (2 / 5) (9 / 5) (3 / 2) = 17 / 9 - (3 / 2) * Real.log (81 / 50) := by
  rw [D_int_eq_of_straddle (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num; ring

theorem D_J_three_halves :
    D_int (4 / 5) (3 / 2) (3 / 2) = 7 / 6 - (3 / 2) * Real.log (15 / 8) := by
  rw [D_int_eq_of_one_le_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Twice the flag heights for the two classes at `p > 3` (`oeis-a274721-direct.tex` L156). -/
def h0_const : ℝ := Real.log (2 / Real.sqrt 3)
def h1_const : ℝ := Real.log (2 * Real.sqrt 3)

/-- Constants `𝒫` and `Q` in equation (5) of `oeis-a274721-direct.tex` L190, L194. -/
def P_const : ℝ := G_int (2 / 5) (9 / 5) + G_int (4 / 5) (3 / 2) - (1 / 2) * (h0_const + (3 / 4) * h1_const)
def Q_const : ℝ :=
  2 * intervalMass (4 / 5) (3 / 2) - (1 / 2) * (D_int (2 / 5) (9 / 5) (3 / 2) - D_int (4 / 5) (3 / 2) (3 / 2)) +
    (3 / 4) * h0_const

private lemma h0_const_expand : h0_const = Real.log 2 - (1 / 2) * Real.log 3 := by
  unfold h0_const
  rw [Real.log_div (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
    Real.log_sqrt (by norm_num)]
  ring

private lemma h1_const_expand : h1_const = Real.log 2 + (1 / 2) * Real.log 3 := by
  unfold h1_const
  rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
    Real.log_sqrt (by norm_num)]
  ring

/-- Exact closed form of `Q`: `Q = 29/36 + (3/8) log(2⁶ · 3⁵ / 5⁶)`. -/
theorem Q_const_eq : Q_const = 29 / 36 + (3 / 8) * Real.log ((2 ^ 6 * 3 ^ 5 : ℝ) / 5 ^ 6) := by
  unfold Q_const
  rw [R_J_val, D_I_three_halves, D_J_three_halves, h0_const_expand]
  have hlog1 : Real.log (81 / 50 : ℝ) = 4 * Real.log 3 - Real.log 2 - 2 * Real.log 5 := by
    rw [show (81 / 50 : ℝ) = (3 : ℝ) ^ 4 / (2 * (5 : ℝ) ^ 2) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog2 : Real.log (15 / 8 : ℝ) = Real.log 3 + Real.log 5 - 3 * Real.log 2 := by
    rw [show (15 / 8 : ℝ) = (3 * 5 : ℝ) / (2 : ℝ) ^ 3 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  have hlog3 : Real.log ((2 ^ 6 * 3 ^ 5 : ℝ) / 5 ^ 6) =
      6 * Real.log 2 + 5 * Real.log 3 - 6 * Real.log 5 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog1, hlog2, hlog3]; ring

/-- Exact closed form of `Q + R / 3`: `Q + R / 3 = 89/54 + (3/8) log(2⁶ · 3⁵ / 5⁶)`
(`oeis-a274721-direct.tex` L207). -/
theorem Q_const_add_R_div_3_eq :
    Q_const + (intervalMass (2 / 5) (9 / 5) + intervalMass (4 / 5) (3 / 2)) / 3 =
      89 / 54 + (3 / 8) * Real.log ((2 ^ 6 * 3 ^ 5 : ℝ) / 5 ^ 6) := by
  rw [Q_const_eq, R_total_val]; ring

/-- Exact closed form of `𝒫 + Q`: `𝒫 + Q = 67/36 + (1/16) log(2⁴² · 5⁶ / 3³⁵)`
(`oeis-a274721-direct.tex` L206). -/
theorem P_const_add_Q_const_eq :
    P_const + Q_const = 67 / 36 + (1 / 16) * Real.log ((2 ^ 42 * 5 ^ 6 : ℝ) / 3 ^ 35) := by
  rw [Q_const_eq]
  unfold P_const G_int
  rw [D_I_one, D_I_three_quarters, D_J_one, D_J_three_quarters, h0_const_expand, h1_const_expand]
  have h1 : Real.log (18 / 25 : ℝ) = Real.log 2 + 2 * Real.log 3 - 2 * Real.log 5 := by
    rw [show (18 / 25 : ℝ) = (2 * (3 : ℝ) ^ 2) / (5 : ℝ) ^ 2 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have h2 : Real.log (81 / 200 : ℝ) = 4 * Real.log 3 - 3 * Real.log 2 - 2 * Real.log 5 := by
    rw [show (81 / 200 : ℝ) = (3 : ℝ) ^ 4 / ((2 : ℝ) ^ 3 * (5 : ℝ) ^ 2) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have h3 : Real.log (6 / 5 : ℝ) = Real.log 2 + Real.log 3 - Real.log 5 := by
    rw [show (6 / 5 : ℝ) = (2 * 3 : ℝ) / 5 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by norm_num)]
  have h4 : Real.log (27 / 40 : ℝ) = 3 * Real.log 3 - 3 * Real.log 2 - Real.log 5 := by
    rw [show (27 / 40 : ℝ) = (3 : ℝ) ^ 3 / ((2 : ℝ) ^ 3 * 5) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have h5 : Real.log ((2 ^ 6 * 3 ^ 5 : ℝ) / 5 ^ 6) =
      6 * Real.log 2 + 5 * Real.log 3 - 6 * Real.log 5 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have h6 : Real.log ((2 ^ 42 * 5 ^ 6 : ℝ) / 3 ^ 35) =
      42 * Real.log 2 + 6 * Real.log 5 - 35 * Real.log 3 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [h1, h2, h3, h4, h5, h6]; ring

/-- Elementary Padé lower bound `2(r - 1)/(r + 1) ≤ log r` for `r ≥ 1`
(`oeis-a274721-direct.tex` L210). -/
theorem log_ge_two_mul_sub_div_add {r : ℝ} (hr : 1 ≤ r) :
    2 * (r - 1) / (r + 1) ≤ Real.log r := by
  let f : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ht.ne'
    have ht1_ne : t + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hlog := Real.hasDerivAt_log ht_ne
    have hnum : HasDerivAt (fun x : ℝ => 2 * (x - 1)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hq := hnum.div hden ht1_ne
    have hsub := hlog.sub hq
    convert hsub using 1
    field_simp [ht_ne, ht1_ne]
    ring
  have hcont : ContinuousOn f (Set.Ici 1) := fun t ht =>
    (hderiv t (Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one ht))).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici (1 : ℝ))) := fun t ht => by
    rw [interior_Ici] at ht
    exact (hderiv t (Set.mem_Ioi.mpr (lt_trans zero_lt_one ht))).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont hdiff fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hderiv t (Set.mem_Ioi.mpr (lt_trans zero_lt_one ht))).deriv]
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    positivity
  have hle : f 1 ≤ f r := hmono Set.self_mem_Ici hr hr
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1] at hle
  dsimp only [f] at hle
  linarith

/-- Certified bound `Q > 0` (`oeis-a274721-direct.tex` L196, L210). -/
theorem Q_const_pos : 0 < Q_const := by
  rw [Q_const_eq]
  have hlog := Real.one_sub_inv_le_log_of_pos (x := ((2 ^ 6 * 3 ^ 5 : ℝ) / 5 ^ 6)) (by positivity)
  linarith [show (0 : ℝ) < 29 / 36 + (3 / 8) * (1 - ((2 ^ 6 * 3 ^ 5 : ℝ) / 5 ^ 6)⁻¹) by norm_num]

/-- Certified bound `Q + R / 3 < 1.647` (`oeis-a274721-direct.tex` L207). -/
theorem Q_const_add_R_div_3_lt :
    Q_const + (intervalMass (2 / 5) (9 / 5) + intervalMass (4 / 5) (3 / 2)) / 3 < 1647 / 1000 := by
  rw [Q_const_add_R_div_3_eq]
  have hlog := Real.log_le_sub_one_of_pos (x := ((2 ^ 6 * 3 ^ 5 : ℝ) / 5 ^ 6)) (by positivity)
  linarith [show (89 / 54 : ℝ) + (3 / 8) * ((2 ^ 6 * 3 ^ 5 : ℝ) / 5 ^ 6 - 1) < 1647 / 1000 by norm_num]

/-- Certified bound `𝒫 + Q > 1.880` (`oeis-a274721-direct.tex` L206). -/
theorem P_const_add_Q_const_gt : (1880 / 1000 : ℝ) < P_const + Q_const := by
  rw [P_const_add_Q_const_eq]
  have hr : (1 : ℝ) ≤ (2 ^ 42 * 5 ^ 6 : ℝ) / 3 ^ 35 := by norm_num
  have hlog := log_ge_two_mul_sub_div_add hr
  linarith [show (1880 / 1000 : ℝ) < 67 / 36 +
    (1 / 16) * (2 * ((2 ^ 42 * 5 ^ 6 : ℝ) / 3 ^ 35 - 1) / ((2 ^ 42 * 5 ^ 6 : ℝ) / 3 ^ 35 + 1)) by
    norm_num]

end IntegratedLayers

end TwoBand.Height
