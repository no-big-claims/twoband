import TwoBand.Core.TwoBandSpec
import TwoBand.Height.LocalLayers
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic · General Field Setup and Local Data for `M = x² + D` (`D > 0`)

Constructs the generic quadratic-form number field and local two-band data for ANY positive
integer `D > 0` and ANY natural number `x : ℕ` with `M = x² + D`:
1. `E0Subfield D x = ℚ(i, ζ₃, √D, √M, U) ⊆ ℂ`, where `U³ = i * (x + √M) / √D`:
   finite-dimensional, Galois (`IsSplittingField`), complex conjugation `conjAut`, rational
   Galois group (`IsRationalGroup`), and `rationalBaseField D x hD : RationalBaseField`.
2. Mark `markP D x = (1 - U, ζ₃ - ζ₃² U)` and global hexagonal height bound
   `hHex_markP_le : hHex (markP D x) ≤ (1/12) log M + (1/12) log D + 2` (for `D ≤ 2 * x`).
3. Six rational flags `TwoBand.Core.flagSix`, exact local contact at every good prime
   `q ∤ 6 * D, q ∣ M`, equal `1/2` weight of the two `ℚ(i√D)`-classes (`sum_weight_classes_eq_half`),
   complete local assignment (`placeFlag`, `placeC`, `placeWeight`, `placeD`), universal Fontaine
   derivative lower bound `placeD_le_val_D` at ALL primes (including a single unified lemma for
   all bad primes `q ∣ 6 * D`), and half-mass stability `half_mass_stability`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Quadratic

open scoped BigOperators Classical Polynomial Real
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open TwoBand.Core TwoBand.Height

/-! ## Section 1 · Explicit Number Field `E0 D x = ℚ(i, ζ₃, √D, √M, U)` -/

/-- The quadratic value `M = x² + D`. -/
def M_val (D x : ℕ) : ℕ := x ^ 2 + D

lemma M_val_pos {D : ℕ} (hD : 0 < D) (x : ℕ) : 0 < M_val D x := by unfold M_val; omega

lemma M_val_ne_zero {D : ℕ} (hD : 0 < D) (x : ℕ) : M_val D x ≠ 0 := (M_val_pos hD x).ne'

/-- Primitive cube root of unity `ζ₃ = (-1 + i√3) / 2 ∈ ℂ`. -/
def zetaC : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma zetaC_sq_add : zetaC ^ 2 + zetaC + 1 = 0 := by
  apply Complex.ext <;> simp [zetaC, sq, Complex.mul_re, Complex.mul_im]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ring

lemma zetaC_cube : zetaC ^ 3 = 1 := by
  linear_combination (zetaC - 1) * zetaC_sq_add

lemma zetaC_ne_one : zetaC ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp [zetaC] at hre
  norm_num at hre

lemma star_zetaC : starRingEnd ℂ zetaC = zetaC ^ 2 := by
  apply Complex.ext <;> simp [zetaC, sq, Complex.mul_re, Complex.mul_im]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ring

/-- Primitive 12th root of unity `e^{iπ/6} = (√3 + i) / 2 ∈ ℂ`, satisfying `(e^{iπ/6})³ = i`. -/
def ePi6C : ℂ := ⟨Real.sqrt 3 / 2, 1 / 2⟩

lemma ePi6C_cube : ePi6C ^ 3 = Complex.I := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [ePi6C, pow_three, Complex.mul_re, Complex.mul_im]
  · ring_nf
    rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 * (Real.sqrt 3 * Real.sqrt 3) by ring, hsq]
    ring
  · nlinarith

lemma star_ePi6C : starRingEnd ℂ ePi6C = -zetaC * ePi6C := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [ePi6C, zetaC, Complex.mul_re, Complex.mul_im]
  · nlinarith
  · nlinarith

/-- Positive real square roots `√D` and `√M` inside `ℂ`. -/
def sqrtDC (D : ℕ) : ℂ := ((Real.sqrt (D : ℝ) : ℝ) : ℂ)
def sqrtMC (D x : ℕ) : ℂ := ((Real.sqrt (M_val D x : ℝ) : ℝ) : ℂ)

lemma sqrtDC_sq (D : ℕ) : sqrtDC D ^ 2 = (D : ℂ) := by
  unfold sqrtDC
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D), Complex.ofReal_natCast]

lemma sqrtMC_sq (D x : ℕ) : sqrtMC D x ^ 2 = (M_val D x : ℂ) := by
  unfold sqrtMC
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

lemma star_sqrtDC (D : ℕ) : starRingEnd ℂ (sqrtDC D) = sqrtDC D :=
  Complex.conj_ofReal _

lemma star_sqrtMC (D x : ℕ) : starRingEnd ℂ (sqrtMC D x) = sqrtMC D x :=
  Complex.conj_ofReal _

/-- Positive real unit-like quantity `δ = (x + √(x² + D)) / √D > 0`. -/
def deltaR (D x : ℕ) : ℝ := ((x : ℝ) + Real.sqrt (M_val D x : ℝ)) / Real.sqrt (D : ℝ)

lemma deltaR_pos {D : ℕ} (hD : 0 < D) (x : ℕ) : 0 < deltaR D x := by
  unfold deltaR
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hMpos : (0 : ℝ) < M_val D x := by exact_mod_cast M_val_pos hD x
  have h1 : 0 < Real.sqrt (M_val D x : ℝ) := Real.sqrt_pos.mpr hMpos
  have h2 : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
  positivity

lemma deltaR_mul_conj {D : ℕ} (hD : 0 < D) (x : ℕ) :
    deltaR D x * ((Real.sqrt (M_val D x : ℝ) - (x : ℝ)) / Real.sqrt (D : ℝ)) = 1 := by
  unfold deltaR
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hsqM : Real.sqrt (M_val D x : ℝ) ^ 2 = (x : ℝ) ^ 2 + (D : ℝ) := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]; unfold M_val; push_cast; ring
  have hsqD : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  have hsD_ne : Real.sqrt (D : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  field_simp [hsD_ne]
  nlinarith

lemma one_lt_deltaR {D x : ℕ} (hD : 0 < D) (hx : 1 ≤ x) : 1 < deltaR D x := by
  unfold deltaR
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hsD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
  rw [one_lt_div hsD_pos]
  have hlt : (D : ℝ) < (M_val D x : ℝ) := by
    unfold M_val; push_cast
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    nlinarith
  have hsqrt : Real.sqrt (D : ℝ) < Real.sqrt (M_val D x : ℝ) := Real.sqrt_lt_sqrt hDpos.le hlt
  linarith [Nat.cast_nonneg (α := ℝ) x]

lemma deltaR_lt_two_sqrtM_div_sqrtD {D : ℕ} (hD : 0 < D) (x : ℕ) :
    deltaR D x < 2 * Real.sqrt (M_val D x : ℝ) / Real.sqrt (D : ℝ) := by
  unfold deltaR
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hsD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
  rw [div_lt_div_iff_of_pos_right hsD_pos]
  have hxlt : (x : ℝ) < Real.sqrt (M_val D x : ℝ) := by
    rw [Real.lt_sqrt (Nat.cast_nonneg x)]
    unfold M_val; push_cast; linarith
  linarith

/-- Complex generator `U = e^{iπ/6} · δ^{1/3}`, satisfying `U³ = i · (x + √M) / √D`. -/
def UC (D x : ℕ) : ℂ := ePi6C * ((deltaR D x ^ (1 / 3 : ℝ) : ℝ) : ℂ)

lemma UC_cube {D : ℕ} (hD : 0 < D) (x : ℕ) :
    UC D x ^ 3 = Complex.I * (((x : ℂ) + sqrtMC D x) / sqrtDC D) := by
  unfold UC
  rw [mul_pow, ePi6C_cube, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (deltaR_pos hD x).le]
  norm_num
  unfold deltaR sqrtMC sqrtDC
  push_cast
  rfl

lemma star_UC (D x : ℕ) : starRingEnd ℂ (UC D x) = -zetaC * UC D x := by
  unfold UC
  rw [map_mul, star_ePi6C, Complex.conj_ofReal]
  ring

/-- The explicit number field `E0 D x = ℚ(i, ζ₃, √D, √M, U)` as an intermediate field of `ℂ / ℚ`. -/
def E0Subfield (D x : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({Complex.I, zetaC, sqrtDC D, sqrtMC D x, UC D x} : Set ℂ)

/-- Underlying type of `E0 D x`. -/
abbrev E0 (D x : ℕ) : Type := ↥(E0Subfield D x)

def i0 (D x : ℕ) : E0 D x := ⟨Complex.I, IntermediateField.subset_adjoin _ _ (by simp)⟩
def zeta0 (D x : ℕ) : E0 D x := ⟨zetaC, IntermediateField.subset_adjoin _ _ (by simp)⟩
def sD0 (D x : ℕ) : E0 D x := ⟨sqrtDC D, IntermediateField.subset_adjoin _ _ (by simp)⟩
def sM0 (D x : ℕ) : E0 D x := ⟨sqrtMC D x, IntermediateField.subset_adjoin _ _ (by simp)⟩
def U0 (D x : ℕ) : E0 D x := ⟨UC D x, IntermediateField.subset_adjoin _ _ (by simp)⟩

/-- `δ₀ = (x + √M) / √D ∈ E0 D x`. -/
def delta0 (D x : ℕ) : E0 D x := ((x : E0 D x) + sM0 D x) / sD0 D x

lemma i0_sq (D x : ℕ) : i0 D x ^ 2 = -1 := Subtype.ext (by simp [i0, Complex.I_sq])

lemma i0_ne_zero (D x : ℕ) : i0 D x ≠ 0 := by
  intro h; have := i0_sq D x; rw [h] at this; norm_num at this

lemma zeta0_sq_add (D x : ℕ) : zeta0 D x ^ 2 + zeta0 D x + 1 = 0 :=
  Subtype.ext (by simpa [zeta0] using zetaC_sq_add)

lemma zeta0_cube (D x : ℕ) : zeta0 D x ^ 3 = 1 :=
  Subtype.ext (by simpa [zeta0] using zetaC_cube)

lemma zeta0_ne_one (D x : ℕ) : zeta0 D x ≠ 1 := fun h => zetaC_ne_one (congrArg Subtype.val h)

lemma zeta0_ne_zero (D x : ℕ) : zeta0 D x ≠ 0 := by
  intro h; have := zeta0_cube D x; rw [h] at this; norm_num at this

lemma sD0_sq (D x : ℕ) : sD0 D x ^ 2 = (D : E0 D x) :=
  Subtype.ext (by simpa [sD0] using sqrtDC_sq D)

lemma sD0_ne_zero {D : ℕ} (hD : 0 < D) (x : ℕ) : sD0 D x ≠ 0 := by
  intro h
  have h1 := sD0_sq D x
  rw [h, zero_pow two_ne_zero] at h1
  exact Nat.cast_ne_zero.mpr hD.ne' h1.symm

lemma sM0_sq (D x : ℕ) : sM0 D x ^ 2 = (M_val D x : E0 D x) :=
  Subtype.ext (by simpa [sM0] using sqrtMC_sq D x)

lemma sM0_ne_zero {D : ℕ} (hD : 0 < D) (x : ℕ) : sM0 D x ≠ 0 := by
  intro h
  have h1 := sM0_sq D x
  rw [h, zero_pow two_ne_zero] at h1
  exact Nat.cast_ne_zero.mpr (M_val_ne_zero hD x) h1.symm

lemma delta0_mul_conj {D : ℕ} (hD : 0 < D) (x : ℕ) :
    delta0 D x * ((sM0 D x - (x : E0 D x)) / sD0 D x) = 1 := by
  unfold delta0
  have hsD : sD0 D x ≠ 0 := sD0_ne_zero hD x
  have hM : sM0 D x ^ 2 = (x : E0 D x) ^ 2 + (D : E0 D x) := by
    rw [sM0_sq]; unfold M_val; push_cast; ring
  have hDsq : sD0 D x ^ 2 = (D : E0 D x) := sD0_sq D x
  field_simp [hsD]
  linear_combination hM - hDsq

lemma delta0_ne_zero {D : ℕ} (hD : 0 < D) (x : ℕ) : delta0 D x ≠ 0 := by
  intro h; have := delta0_mul_conj hD x; rw [h, zero_mul] at this; exact zero_ne_one this

lemma U0_cube {D : ℕ} (hD : 0 < D) (x : ℕ) : U0 D x ^ 3 = i0 D x * delta0 D x :=
  Subtype.ext (by simpa [U0, i0, delta0, sM0, sD0] using UC_cube hD x)

lemma U0_ne_zero {D : ℕ} (hD : 0 < D) (x : ℕ) : U0 D x ≠ 0 := by
  intro h
  have h1 := U0_cube hD x
  rw [h, zero_pow (by norm_num)] at h1
  exact mul_ne_zero (i0_ne_zero D x) (delta0_ne_zero hD x) h1.symm

lemma U0_inv_cube {D : ℕ} (hD : 0 < D) (x : ℕ) :
    (U0 D x)⁻¹ ^ 3 = i0 D x * (((x : E0 D x) - sM0 D x) / sD0 D x) := by
  have hprod : U0 D x ^ 3 * (i0 D x * (((x : E0 D x) - sM0 D x) / sD0 D x)) = 1 := by
    rw [U0_cube hD x]
    have hconj := delta0_mul_conj hD x
    have hi := i0_sq D x
    have hneg : ((x : E0 D x) - sM0 D x) / sD0 D x = -((sM0 D x - (x : E0 D x)) / sD0 D x) := by
      ring
    rw [hneg]
    calc i0 D x * delta0 D x * (i0 D x * -((sM0 D x - (x : E0 D x)) / sD0 D x))
        = -(i0 D x ^ 2) * (delta0 D x * ((sM0 D x - (x : E0 D x)) / sD0 D x)) := by ring
      _ = 1 := by rw [hi, hconj]; ring
  rw [inv_pow]
  exact inv_eq_of_mul_eq_one_right hprod

lemma U0_six_sub_one {D : ℕ} (hD : 0 < D) (x : ℕ) :
    U0 D x ^ 6 - 1 = (-2 * sM0 D x * delta0 D x) / sD0 D x := by
  have hsD : sD0 D x ≠ 0 := sD0_ne_zero hD x
  have h6 : U0 D x ^ 6 = -(delta0 D x ^ 2) := by
    calc U0 D x ^ 6 = (U0 D x ^ 3) ^ 2 := by ring
      _ = (i0 D x * delta0 D x) ^ 2 := by rw [U0_cube hD x]
      _ = i0 D x ^ 2 * delta0 D x ^ 2 := by ring
      _ = -(delta0 D x ^ 2) := by rw [i0_sq]; ring
  rw [h6]
  unfold delta0
  have hM : sM0 D x ^ 2 = (x : E0 D x) ^ 2 + (D : E0 D x) := by
    rw [sM0_sq]; unfold M_val; push_cast; ring
  have hDsq : sD0 D x ^ 2 = (D : E0 D x) := sD0_sq D x
  field_simp [hsD]
  linear_combination hM - hDsq

lemma U0_poly_i {D : ℕ} (hD : 0 < D) (x : ℕ) :
    sD0 D x * U0 D x ^ 6 - 2 * i0 D x * (x : E0 D x) * U0 D x ^ 3 + sD0 D x = 0 := by
  have hsum : U0 D x ^ 3 + (U0 D x)⁻¹ ^ 3 = 2 * i0 D x * (x : E0 D x) / sD0 D x := by
    rw [U0_cube hD x, U0_inv_cube hD x, delta0]
    field_simp [sD0_ne_zero hD x]; ring
  have hprod : U0 D x ^ 3 * (U0 D x)⁻¹ ^ 3 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (U0_ne_zero hD x), one_pow]
  have hsD := sD0_ne_zero hD x
  have h0 : sD0 D x * (U0 D x ^ 3 + (U0 D x)⁻¹ ^ 3) = 2 * i0 D x * (x : E0 D x) := by
    rw [hsum]; field_simp [hsD]
  linear_combination U0 D x ^ 3 * h0 - sD0 D x * hprod

lemma U0_inv_poly_i {D : ℕ} (hD : 0 < D) (x : ℕ) :
    sD0 D x * (U0 D x)⁻¹ ^ 6 - 2 * i0 D x * (x : E0 D x) * (U0 D x)⁻¹ ^ 3 + sD0 D x = 0 := by
  have hsum : (U0 D x)⁻¹ ^ 3 + U0 D x ^ 3 = 2 * i0 D x * (x : E0 D x) / sD0 D x := by
    rw [U0_cube hD x, U0_inv_cube hD x, delta0]
    field_simp [sD0_ne_zero hD x]; ring
  have hprod : (U0 D x)⁻¹ ^ 3 * U0 D x ^ 3 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (U0_ne_zero hD x), one_pow]
  have hsD := sD0_ne_zero hD x
  have h0 : sD0 D x * ((U0 D x)⁻¹ ^ 3 + U0 D x ^ 3) = 2 * i0 D x * (x : E0 D x) := by
    rw [hsum]; field_simp [hsD]
  linear_combination (U0 D x)⁻¹ ^ 3 * h0 - sD0 D x * hprod

lemma U0_poly_rat {D : ℕ} (hD : 0 < D) (x : ℕ) :
    (D : E0 D x) * (U0 D x ^ 6 + 1) ^ 2 + 4 * (x : E0 D x) ^ 2 * U0 D x ^ 6 = 0 := by
  have h1 : sD0 D x * (U0 D x ^ 6 + 1) = 2 * i0 D x * (x : E0 D x) * U0 D x ^ 3 := by
    linear_combination U0_poly_i hD x
  have hsq : (sD0 D x * (U0 D x ^ 6 + 1)) ^ 2 = (2 * i0 D x * (x : E0 D x) * U0 D x ^ 3) ^ 2 :=
    congrArg (· ^ 2) h1
  linear_combination hsq - (U0 D x ^ 6 + 1) ^ 2 * sD0_sq D x +
    4 * (x : E0 D x) ^ 2 * U0 D x ^ 6 * i0_sq D x

/-! ### Integrality, Splitting Field, `NumberField`, and `IsGalois` -/

lemma isIntegral_i0 (D x : ℕ) : IsIntegral ℤ (i0 D x) :=
  ⟨Polynomial.X ^ 2 + 1, by monicity!, by simp [i0_sq]⟩

lemma isIntegral_zeta0 (D x : ℕ) : IsIntegral ℤ (zeta0 D x) :=
  ⟨Polynomial.X ^ 2 + Polynomial.X + 1, by monicity!, by simp [zeta0_sq_add]⟩

lemma isIntegral_sD0 (D x : ℕ) : IsIntegral ℤ (sD0 D x) :=
  ⟨Polynomial.X ^ 2 - Polynomial.C (D : ℤ), by monicity!, by simp [sD0_sq]⟩

lemma isIntegral_sM0 (D x : ℕ) : IsIntegral ℤ (sM0 D x) :=
  ⟨Polynomial.X ^ 2 - Polynomial.C (M_val D x : ℤ), by monicity!, by simp [sM0_sq]⟩

/-- Rational polynomial whose splitting field is `E0 D x`. -/
def definingPoly (D x : ℕ) : ℚ[X] :=
  (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) *
    (Polynomial.X ^ 2 - Polynomial.C (D : ℚ)) *
    (Polynomial.X ^ 2 - Polynomial.C (M_val D x : ℚ)) *
    (Polynomial.C (D : ℚ) * (Polynomial.X ^ 6 + 1) ^ 2 +
      Polynomial.C (4 * (x : ℚ) ^ 2) * Polynomial.X ^ 6)

lemma definingPoly_ne_zero {D : ℕ} (hD : 0 < D) (x : ℕ) : definingPoly D x ≠ 0 := by
  unfold definingPoly
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
  · intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this
  · intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this
  · intro h; have := congrArg (fun p => p.coeff 2) h; norm_num at this
  · intro h; have := congrArg (fun p => p.coeff 2) h; norm_num at this
  · intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero, zero_pow (by norm_num : 6 ≠ 0),
      zero_add, one_pow, mul_one, mul_zero, add_zero] at h0
    exact Nat.cast_ne_zero.mpr hD.ne' h0

private lemma isIntegral_rat_of_int {R : Type*} [CommRing R] [Algebra ℚ R] {a : R}
    (ha : IsIntegral ℤ a) : IsIntegral ℚ a :=
  IsIntegral.tower_top (R := ℤ) (A := ℚ) ha

private lemma isIntegral_rat_UC (D x : ℕ) : IsIntegral ℚ (UC D x) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have h0 : UC 0 x = 0 := by simp [UC, deltaR]
    rw [h0]; exact isIntegral_zero
  · refine ⟨(Polynomial.X ^ 6 + 1) ^ 2 + Polynomial.C (4 * (x : ℚ) ^ 2 / (D : ℚ)) * Polynomial.X ^ 6,
      ?_, ?_⟩
    · have h1 : ((Polynomial.X ^ 6 + 1 : ℚ[X]) ^ 2).Monic := by monicity!
      have hd1 : ((Polynomial.X ^ 6 + 1 : ℚ[X]) ^ 2).degree = 12 := by compute_degree!
      have hd2 : (Polynomial.C (4 * (x : ℚ) ^ 2 / (D : ℚ)) * Polynomial.X ^ 6).degree ≤ 6 := by
        compute_degree!
      exact h1.add_of_left (lt_of_le_of_lt hd2 (by rw [hd1]; decide))
    · have hU := congrArg (E0Subfield D x).val (U0_poly_rat hD x)
      simp only [map_add, map_mul, map_pow, map_natCast, map_one, map_ofNat, map_zero] at hU
      change (D : ℂ) * (UC D x ^ 6 + 1) ^ 2 + 4 * (x : ℂ) ^ 2 * UC D x ^ 6 = 0 at hU
      have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one, Polynomial.eval₂_C, eq_ratCast, Rat.cast_div, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
      apply mul_left_cancel₀ hDne
      rw [mul_zero]
      calc (D : ℂ) * ((UC D x ^ 6 + 1) ^ 2 + 4 * (x : ℂ) ^ 2 / (D : ℂ) * UC D x ^ 6)
          = (D : ℂ) * (UC D x ^ 6 + 1) ^ 2 + 4 * (x : ℂ) ^ 2 * UC D x ^ 6 := by
            field_simp [hDne]
        _ = 0 := hU

instance instFiniteDimensionalE0 (D x : ℕ) : FiniteDimensional ℚ (E0 D x) := by
  unfold E0 E0Subfield
  have hfin : ({Complex.I, zetaC, sqrtDC D, sqrtMC D x, UC D x} : Set ℂ).Finite := by simp
  have : Finite ({Complex.I, zetaC, sqrtDC D, sqrtMC D x, UC D x} : Set ℂ) := hfin.to_subtype
  refine IntermediateField.finiteDimensional_adjoin fun c hc => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact isIntegral_rat_of_int ⟨Polynomial.X ^ 2 + 1, by monicity!, by simp [Complex.I_sq]⟩
  · exact isIntegral_rat_of_int ⟨Polynomial.X ^ 2 + Polynomial.X + 1, by monicity!,
      by simp [zetaC_sq_add]⟩
  · exact isIntegral_rat_of_int ⟨Polynomial.X ^ 2 - Polynomial.C (D : ℤ), by monicity!,
      by simp [sqrtDC_sq]⟩
  · exact isIntegral_rat_of_int ⟨Polynomial.X ^ 2 - Polynomial.C (M_val D x : ℤ), by monicity!,
      by simp [sqrtMC_sq]⟩
  · exact isIntegral_rat_UC D x

instance instNumberFieldE0 (D x : ℕ) : NumberField (E0 D x) where
  to_charZero := inferInstance
  to_finiteDimensional := instFiniteDimensionalE0 D x

private lemma factor_cube_sub (D x : ℕ) (a : E0 D x) :
    Polynomial.X ^ 3 - Polynomial.C (a ^ 3) =
      (Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C (zeta0 D x * a)) *
      (Polynomial.X - Polynomial.C (zeta0 D x ^ 2 * a)) := by
  have hz1 := zeta0_sq_add D x
  have hz3 := zeta0_cube D x
  apply Polynomial.ext
  intro n
  have hcoef : (Polynomial.X ^ 3 - Polynomial.C (a ^ 3) : (E0 D x)[X]) -
      (Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C (zeta0 D x * a)) *
      (Polynomial.X - Polynomial.C (zeta0 D x ^ 2 * a)) = 0 := by
    calc (Polynomial.X ^ 3 - Polynomial.C (a ^ 3) : (E0 D x)[X]) -
          (Polynomial.X - Polynomial.C a) *
          (Polynomial.X - Polynomial.C (zeta0 D x * a)) *
          (Polynomial.X - Polynomial.C (zeta0 D x ^ 2 * a))
        = Polynomial.C (a * (zeta0 D x ^ 2 + zeta0 D x + 1)) * Polynomial.X ^ 2 -
          Polynomial.C (a ^ 2 * zeta0 D x * (zeta0 D x ^ 2 + zeta0 D x + 1)) * Polynomial.X +
          Polynomial.C (a ^ 3 * (zeta0 D x ^ 3 - 1)) := by
            simp only [map_add, map_sub, map_mul, map_pow, map_one]; ring
      _ = 0 := by rw [hz1, hz3]; simp
  exact sub_eq_zero.mp (congrArg (fun p : (E0 D x)[X] => p.coeff n) hcoef)

private lemma splits_cube_sub (D x : ℕ) (a : E0 D x) :
    (Polynomial.X ^ 3 - Polynomial.C (a ^ 3) : (E0 D x)[X]).Splits := by
  rw [factor_cube_sub D x a]
  exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
    (Polynomial.Splits.X_sub_C _)

lemma isSplittingField_E0 {D : ℕ} (hD : 0 < D) (x : ℕ) :
    Polynomial.IsSplittingField ℚ (E0 D x) (definingPoly D x) := by
  refine Polynomial.IsSplittingField.mk ?_ ?_
  · unfold definingPoly
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, eq_ratCast, Rat.cast_natCast,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    refine Polynomial.Splits.mul (Polynomial.Splits.mul (Polynomial.Splits.mul
      (Polynomial.Splits.mul ?_ ?_) ?_) ?_) ?_
    · have h1 : (Polynomial.X ^ 2 + 1 : (E0 D x)[X]) =
          (Polynomial.X - Polynomial.C (i0 D x)) * (Polynomial.X - Polynomial.C (-i0 D x)) := by
        have hi := i0_sq D x
        calc (Polynomial.X ^ 2 + 1 : (E0 D x)[X])
            = Polynomial.X ^ 2 - Polynomial.C (i0 D x ^ 2) := by rw [hi]; simp
          _ = (Polynomial.X - Polynomial.C (i0 D x)) * (Polynomial.X - Polynomial.C (-i0 D x)) := by
              simp only [map_neg, map_pow]; ring
      rw [h1]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    · have h2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : (E0 D x)[X]) =
          (Polynomial.X - Polynomial.C (zeta0 D x)) * (Polynomial.X - Polynomial.C (zeta0 D x ^ 2)) := by
        have hz1 := zeta0_sq_add D x
        have hz3 := zeta0_cube D x
        have hsub : (Polynomial.X ^ 2 + Polynomial.X + 1 : (E0 D x)[X]) -
            (Polynomial.X - Polynomial.C (zeta0 D x)) * (Polynomial.X - Polynomial.C (zeta0 D x ^ 2)) = 0 := by
          calc _ = Polynomial.C (zeta0 D x ^ 2 + zeta0 D x + 1) * Polynomial.X +
                  Polynomial.C (1 - zeta0 D x ^ 3) := by
                    simp only [map_add, map_sub, map_pow, map_one]; ring
            _ = 0 := by rw [hz1, hz3]; simp
        exact sub_eq_zero.mp hsub
      rw [h2]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    · have h3 : (Polynomial.X ^ 2 - Polynomial.C (D : E0 D x) : (E0 D x)[X]) =
          (Polynomial.X - Polynomial.C (sD0 D x)) * (Polynomial.X - Polynomial.C (-sD0 D x)) := by
        rw [← sD0_sq D x]; simp only [map_neg, map_pow]; ring
      rw [h3]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    · have h4 : (Polynomial.X ^ 2 - Polynomial.C (M_val D x : E0 D x) : (E0 D x)[X]) =
          (Polynomial.X - Polynomial.C (sM0 D x)) * (Polynomial.X - Polynomial.C (-sM0 D x)) := by
        rw [← sM0_sq D x]; simp only [map_neg, map_pow]; ring
      rw [h4]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    · have hsD := sD0_ne_zero hD x
      have h5 : (Polynomial.C (D : E0 D x) * (Polynomial.X ^ 6 + 1) ^ 2 +
            Polynomial.C (4 * (x : E0 D x) ^ 2) * Polynomial.X ^ 6 : (E0 D x)[X]) =
          Polynomial.C (D : E0 D x) *
          ((Polynomial.X ^ 3 - Polynomial.C (U0 D x ^ 3)) *
           (Polynomial.X ^ 3 - Polynomial.C ((U0 D x)⁻¹ ^ 3)) *
           (Polynomial.X ^ 3 - Polynomial.C ((-U0 D x) ^ 3)) *
           (Polynomial.X ^ 3 - Polynomial.C ((-(U0 D x)⁻¹) ^ 3))) := by
        have hsum : U0 D x ^ 3 + (U0 D x)⁻¹ ^ 3 = 2 * i0 D x * (x : E0 D x) / sD0 D x := by
          rw [U0_cube hD x, U0_inv_cube hD x, delta0]; field_simp [hsD]; ring
        have hprod : U0 D x ^ 3 * (U0 D x)⁻¹ ^ 3 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (U0_ne_zero hD x), one_pow]
        have hi := i0_sq D x
        have hDsq := sD0_sq D x
        have hneg1 : (-U0 D x) ^ 3 = -(U0 D x ^ 3) := by ring
        have hneg2 : (-(U0 D x)⁻¹) ^ 3 = -((U0 D x)⁻¹ ^ 3) := by ring
        rw [hneg1, hneg2]
        set c : E0 D x := 2 * i0 D x * (x : E0 D x) / sD0 D x
        have hfac1 : (Polynomial.X ^ 3 - Polynomial.C (U0 D x ^ 3)) *
            (Polynomial.X ^ 3 - Polynomial.C ((U0 D x)⁻¹ ^ 3)) =
            Polynomial.X ^ 6 - Polynomial.C c * Polynomial.X ^ 3 + 1 := by
          rw [show c = U0 D x ^ 3 + (U0 D x)⁻¹ ^ 3 from hsum.symm]
          calc _ = Polynomial.X ^ 6 - Polynomial.C (U0 D x ^ 3 + (U0 D x)⁻¹ ^ 3) * Polynomial.X ^ 3 +
                  Polynomial.C (U0 D x ^ 3 * (U0 D x)⁻¹ ^ 3) := by
                    simp only [map_add, map_mul]; ring
            _ = _ := by rw [hprod, map_one]
        have hfac2 : (Polynomial.X ^ 3 - Polynomial.C (-(U0 D x ^ 3))) *
            (Polynomial.X ^ 3 - Polynomial.C (-((U0 D x)⁻¹ ^ 3))) =
            Polynomial.X ^ 6 + Polynomial.C c * Polynomial.X ^ 3 + 1 := by
          rw [show c = U0 D x ^ 3 + (U0 D x)⁻¹ ^ 3 from hsum.symm]
          calc _ = Polynomial.X ^ 6 + Polynomial.C (U0 D x ^ 3 + (U0 D x)⁻¹ ^ 3) * Polynomial.X ^ 3 +
                  Polynomial.C (U0 D x ^ 3 * (U0 D x)⁻¹ ^ 3) := by
                    simp only [map_add, map_neg, map_mul]; ring
            _ = _ := by rw [hprod, map_one]
        have hcsq : (D : E0 D x) * c ^ 2 = -(4 * (x : E0 D x) ^ 2) := by
          dsimp [c]
          rw [← hDsq]
          field_simp [hsD]
          linear_combination 4 * (x : E0 D x) ^ 2 * hi
        calc (Polynomial.C (D : E0 D x) * (Polynomial.X ^ 6 + 1) ^ 2 +
              Polynomial.C (4 * (x : E0 D x) ^ 2) * Polynomial.X ^ 6 : (E0 D x)[X])
            = Polynomial.C (D : E0 D x) * ((Polynomial.X ^ 6 + 1) ^ 2 -
                (Polynomial.C c * Polynomial.X ^ 3) ^ 2) := by
              rw [mul_pow, ← map_pow, ← pow_mul, mul_sub, ← mul_assoc, ← map_mul, hcsq, map_neg]
              ring
          _ = Polynomial.C (D : E0 D x) *
                ((Polynomial.X ^ 6 - Polynomial.C c * Polynomial.X ^ 3 + 1) *
                 (Polynomial.X ^ 6 + Polynomial.C c * Polynomial.X ^ 3 + 1)) := by ring
          _ = _ := by rw [← hfac1, ← hfac2]; ring
      rw [h5]
      exact (Polynomial.Splits.C _).mul ((((splits_cube_sub D x (U0 D x)).mul
        (splits_cube_sub D x (U0 D x)⁻¹)).mul (splits_cube_sub D x (-U0 D x))).mul
        (splits_cube_sub D x (-(U0 D x)⁻¹)))
  · have hmem_root : ∀ a ∈ ({i0 D x, zeta0 D x, sD0 D x, sM0 D x, U0 D x} : Set (E0 D x)),
        a ∈ (definingPoly D x).rootSet (E0 D x) := by
      intro a ha
      rw [Polynomial.mem_rootSet_of_ne (definingPoly_ne_zero hD x)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      unfold definingPoly
      simp only [map_mul, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
        Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast, Rat.cast_ofNat]
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · rw [i0_sq]; ring
      · rw [zeta0_sq_add]; ring
      · rw [sD0_sq]; ring
      · rw [sM0_sq]; ring
      · rw [U0_poly_rat hD x]; ring
    have hadj_top :
        IntermediateField.adjoin ℚ ({i0 D x, zeta0 D x, sD0 D x, sM0 D x, U0 D x} : Set (E0 D x)) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      let S : IntermediateField ℚ ℂ :=
        (IntermediateField.adjoin ℚ ({i0 D x, zeta0 D x, sD0 D x, sM0 D x, U0 D x} : Set (E0 D x))).map
          (E0Subfield D x).val
      have hsub : E0Subfield D x ≤ S := by
        unfold E0Subfield
        rw [IntermediateField.adjoin_le_iff]
        intro c hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · exact ⟨i0 D x, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨zeta0 D x, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨sD0 D x, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨sM0 D x, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨U0 D x, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      obtain ⟨z, hz, hzy⟩ := hsub y.2
      rwa [← Subtype.ext hzy]
    have halg : ∀ a ∈ (definingPoly D x).rootSet (E0 D x), IsAlgebraic ℚ a := fun a _ =>
      Algebra.IsAlgebraic.isAlgebraic a
    apply Algebra.adjoin_eq_top_of_intermediateField halg
    rw [eq_top_iff, ← hadj_top]
    exact IntermediateField.adjoin_le_iff.mpr fun a ha =>
      IntermediateField.subset_adjoin _ _ (hmem_root a ha)

lemma isGalois_E0 {D : ℕ} (hD : 0 < D) (x : ℕ) : IsGalois ℚ (E0 D x) := by
  have : Polynomial.IsSplittingField ℚ (E0 D x) (definingPoly D x) := isSplittingField_E0 hD x
  have : Normal ℚ (E0 D x) := Normal.of_isSplittingField (definingPoly D x)
  exact {}

/-! ### Complex Conjugation and Rational Galois Group -/

private lemma conj_mem_E0Subfield (D x : ℕ) {z : ℂ} (hz : z ∈ E0Subfield D x) :
    starRingEnd ℂ z ∈ E0Subfield D x := by
  let S : IntermediateField ℚ ℂ := (E0Subfield D x).comap
    { toRingHom := starRingEnd ℂ
      commutes' := fun q => by simp }
  have hle : E0Subfield D x ≤ S := by
    unfold E0Subfield
    rw [IntermediateField.adjoin_le_iff]
    intro c hc
    change starRingEnd ℂ c ∈ E0Subfield D x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [Complex.conj_I]; exact (E0Subfield D x).neg_mem (i0 D x).2
    · rw [star_zetaC]; exact (E0Subfield D x).pow_mem (zeta0 D x).2 2
    · rw [star_sqrtDC]; exact (sD0 D x).2
    · rw [star_sqrtMC]; exact (sM0 D x).2
    · rw [star_UC]; exact (E0Subfield D x).mul_mem ((E0Subfield D x).neg_mem (zeta0 D x).2) (U0 D x).2
  exact hle hz

/-- Complex conjugation restricted to `E0 D x`. -/
def conjAut (D x : ℕ) : E0 D x ≃ₐ[ℚ] E0 D x where
  toFun y := ⟨starRingEnd ℂ y.1, conj_mem_E0Subfield D x y.2⟩
  invFun y := ⟨starRingEnd ℂ y.1, conj_mem_E0Subfield D x y.2⟩
  left_inv y := Subtype.ext (Complex.conj_conj y.1)
  right_inv y := Subtype.ext (Complex.conj_conj y.1)
  map_mul' a b := Subtype.ext (map_mul (starRingEnd ℂ) a.1 b.1)
  map_add' a b := Subtype.ext (map_add (starRingEnd ℂ) a.1 b.1)
  commutes' q := Subtype.ext (by simp)

@[simp] lemma conjAut_i0 (D x : ℕ) : conjAut D x (i0 D x) = -i0 D x := Subtype.ext Complex.conj_I
@[simp] lemma conjAut_zeta0 (D x : ℕ) : conjAut D x (zeta0 D x) = zeta0 D x ^ 2 := Subtype.ext star_zetaC
@[simp] lemma conjAut_sD0 (D x : ℕ) : conjAut D x (sD0 D x) = sD0 D x := Subtype.ext (star_sqrtDC D)
@[simp] lemma conjAut_sM0 (D x : ℕ) : conjAut D x (sM0 D x) = sM0 D x := Subtype.ext (star_sqrtMC D x)
@[simp] lemma conjAut_U0 (D x : ℕ) : conjAut D x (U0 D x) = -zeta0 D x * U0 D x := Subtype.ext (star_UC D x)

lemma conjAut_invol (D x : ℕ) : conjAut D x * conjAut D x = 1 := by
  ext y; exact Complex.conj_conj y.1

lemma conjAut_inv (D x : ℕ) : (conjAut D x)⁻¹ = conjAut D x :=
  inv_eq_of_mul_eq_one_right (conjAut_invol D x)

lemma conjAut_ne_one (D x : ℕ) : conjAut D x ≠ 1 := fun h => by
  have hi := congrArg (fun g : E0 D x ≃ₐ[ℚ] E0 D x => (g (i0 D x) : ℂ)) h
  rw [conjAut_i0, AlgEquiv.one_apply] at hi
  have hI : -Complex.I = Complex.I := hi
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -hI
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2

lemma algEquiv_ext_gens {D : ℕ} (_hD : 0 < D) {x : ℕ} {g₁ g₂ : E0 D x ≃ₐ[ℚ] E0 D x}
    (hi : g₁ (i0 D x) = g₂ (i0 D x))
    (hζ : g₁ (zeta0 D x) = g₂ (zeta0 D x))
    (hsD : g₁ (sD0 D x) = g₂ (sD0 D x))
    (hsM : g₁ (sM0 D x) = g₂ (sM0 D x))
    (hU : g₁ (U0 D x) = g₂ (U0 D x)) : g₁ = g₂ := by
  have heq : (g₁.toAlgHom : E0 D x →ₐ[ℚ] E0 D x) = g₂.toAlgHom := by
    have htop :
        IntermediateField.adjoin ℚ ({i0 D x, zeta0 D x, sD0 D x, sM0 D x, U0 D x} : Set (E0 D x)) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      let S : IntermediateField ℚ ℂ :=
        (IntermediateField.adjoin ℚ ({i0 D x, zeta0 D x, sD0 D x, sM0 D x, U0 D x} : Set (E0 D x))).map
          (E0Subfield D x).val
      have hsub : E0Subfield D x ≤ S := by
        unfold E0Subfield
        rw [IntermediateField.adjoin_le_iff]
        intro c hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · exact ⟨i0 D x, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨zeta0 D x, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨sD0 D x, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨sM0 D x, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨U0 D x, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      obtain ⟨z, hz, hzy⟩ := hsub y.2
      rwa [← Subtype.ext hzy]
    have halg : Algebra.adjoin ℚ ({i0 D x, zeta0 D x, sD0 D x, sM0 D x, U0 D x} : Set (E0 D x)) = ⊤ :=
      Algebra.adjoin_eq_top_of_intermediateField (fun a _ => Algebra.IsAlgebraic.isAlgebraic a) htop
    refine AlgHom.ext fun y => ?_
    have hy : y ∈ Algebra.adjoin ℚ ({i0 D x, zeta0 D x, sD0 D x, sM0 D x, U0 D x} : Set (E0 D x)) := by
      rw [halg]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro q; simp
    · intro a b _ _ ha hb; simp only [map_add]; exact congrArg₂ (· + ·) ha hb
    · intro a b _ _ ha hb; simp only [map_mul]; exact congrArg₂ (· * ·) ha hb
  exact AlgEquiv.ext (AlgHom.congr_fun heq)

private lemma aut_i0_cases {D x : ℕ} (g : E0 D x ≃ₐ[ℚ] E0 D x) :
    g (i0 D x) = i0 D x ∨ g (i0 D x) = -i0 D x := by
  have h : g (i0 D x) ^ 2 = i0 D x ^ 2 := by rw [← map_pow, i0_sq, map_neg, map_one]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

private lemma aut_zeta0_cases {D x : ℕ} (g : E0 D x ≃ₐ[ℚ] E0 D x) :
    g (zeta0 D x) = zeta0 D x ∨ g (zeta0 D x) = zeta0 D x ^ 2 := by
  have h : (g (zeta0 D x) - zeta0 D x) * (g (zeta0 D x) - zeta0 D x ^ 2) = 0 := by
    have hg : g (zeta0 D x) ^ 2 + g (zeta0 D x) + 1 = 0 := by
      have := congrArg g (zeta0_sq_add D x)
      simpa only [map_add, map_pow, map_one, map_zero] using this
    linear_combination hg - g (zeta0 D x) * zeta0_sq_add D x + zeta0_cube D x
  rcases mul_eq_zero.mp h with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (sub_eq_zero.mp h2)

private lemma aut_sD0_cases {D x : ℕ} (g : E0 D x ≃ₐ[ℚ] E0 D x) :
    g (sD0 D x) = sD0 D x ∨ g (sD0 D x) = -sD0 D x := by
  have h : g (sD0 D x) ^ 2 = sD0 D x ^ 2 := by rw [← map_pow, sD0_sq, map_natCast]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

private lemma aut_sM0_cases {D x : ℕ} (g : E0 D x ≃ₐ[ℚ] E0 D x) :
    g (sM0 D x) = sM0 D x ∨ g (sM0 D x) = -sM0 D x := by
  have h : g (sM0 D x) ^ 2 = sM0 D x ^ 2 := by rw [← map_pow, sM0_sq, map_natCast]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

private lemma cube_eq_one_cases {D x : ℕ} {c : E0 D x} (hc : c ^ 3 = 1) :
    c = 1 ∨ c = zeta0 D x ∨ c = zeta0 D x ^ 2 := by
  have hfac : (c - 1) * (c - zeta0 D x) * (c - zeta0 D x ^ 2) = 0 := by
    have hq : (c - zeta0 D x) * (c - zeta0 D x ^ 2) = c ^ 2 + c + 1 := by
      linear_combination -c * zeta0_sq_add D x + zeta0_cube D x
    rw [mul_assoc, hq]
    linear_combination hc
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

/-- For EVERY `D > 0` and EVERY `x : ℕ`, `Gal(E0 D x / ℚ)` is a rational group. -/
theorem isRationalGroup_E0 {D : ℕ} (hD : 0 < D) (x : ℕ) :
    TwoBand.Volume.IsRationalGroup (E0 D x ≃ₐ[ℚ] E0 D x) := by
  let Fbase : IntermediateField ℚ (E0 D x) :=
    IntermediateField.adjoin ℚ ({i0 D x, zeta0 D x, sD0 D x, sM0 D x} : Set (E0 D x))
  let N : Subgroup (E0 D x ≃ₐ[ℚ] E0 D x) := Fbase.fixingSubgroup
  have hmemN : ∀ h : E0 D x ≃ₐ[ℚ] E0 D x,
      h ∈ N ↔ h (i0 D x) = i0 D x ∧ h (zeta0 D x) = zeta0 D x ∧
        h (sD0 D x) = sD0 D x ∧ h (sM0 D x) = sM0 D x := by
    intro h
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hh
      exact ⟨hh _ (IntermediateField.subset_adjoin _ _ (by simp)),
             hh _ (IntermediateField.subset_adjoin _ _ (by simp)),
             hh _ (IntermediateField.subset_adjoin _ _ (by simp)),
             hh _ (IntermediateField.subset_adjoin _ _ (by simp))⟩
    · rintro ⟨hi, hζ, hsD, hsM⟩ y hy
      have halg : Algebra.adjoin ℚ ({i0 D x, zeta0 D x, sD0 D x, sM0 D x} : Set (E0 D x)) =
          Fbase.toSubalgebra :=
        (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun a _ =>
          Algebra.IsAlgebraic.isAlgebraic a).symm
      have hy' : y ∈ Algebra.adjoin ℚ ({i0 D x, zeta0 D x, sD0 D x, sM0 D x} : Set (E0 D x)) := by
        rw [halg]; exact hy
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy'
      · intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> assumption
      · intro q; exact h.commutes q
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]
  have hN_normal : N.Normal := by
    refine ⟨fun h hh g => (hmemN _).mpr ?_⟩
    obtain ⟨hi, hζ, hsD, hsM⟩ := (hmemN h).mp hh
    have hact : ∀ y : E0 D x, (g * h * g⁻¹) y = g (h (g⁻¹ y)) := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hact]
      rcases aut_i0_cases g⁻¹ with h1 | h1
      · rw [h1, hi]; have := congrArg g h1; simpa using this.symm
      · rw [h1, map_neg, hi, map_neg]; have := congrArg g h1; simpa using this.symm
    · rw [hact]
      rcases aut_zeta0_cases g⁻¹ with h1 | h1
      · rw [h1, hζ]; have := congrArg g h1; simpa using this.symm
      · rw [h1, map_pow, hζ]; have := congrArg g h1; simpa using this.symm
    · rw [hact]
      rcases aut_sD0_cases g⁻¹ with h1 | h1
      · rw [h1, hsD]; have := congrArg g h1; simpa using this.symm
      · rw [h1, map_neg, hsD, map_neg]; have := congrArg g h1; simpa using this.symm
    · rw [hact]
      rcases aut_sM0_cases g⁻¹ with h1 | h1
      · rw [h1, hsM]; have := congrArg g h1; simpa using this.symm
      · rw [h1, map_neg, hsM, map_neg]; have := congrArg g h1; simpa using this.symm
  have : N.Normal := hN_normal
  have hQ : ∀ g : E0 D x ≃ₐ[ℚ] E0 D x, g ^ 2 ∈ N := by
    intro g
    rw [hmemN]
    have hsq_act : ∀ y : E0 D x, (g ^ 2) y = g (g y) := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsq_act]; rcases aut_i0_cases g with h1 | h1 <;> simp [h1]
    · rw [hsq_act]
      rcases aut_zeta0_cases g with h1 | h1
      · rw [h1, h1]
      · rw [h1, map_pow, h1, ← pow_mul]
        calc zeta0 D x ^ 4 = zeta0 D x ^ 3 * zeta0 D x := by ring
          _ = zeta0 D x := by rw [zeta0_cube, one_mul]
    · rw [hsq_act]; rcases aut_sD0_cases g with h1 | h1 <;> simp [h1]
    · rw [hsq_act]; rcases aut_sM0_cases g with h1 | h1 <;> simp [h1]
  have hN_action : ∀ h ∈ N, ∃ c : E0 D x, c ^ 3 = 1 ∧ h (U0 D x) = c * U0 D x := by
    intro h hh
    obtain ⟨hi, _, hsD, hsM⟩ := (hmemN h).mp hh
    refine ⟨h (U0 D x) / U0 D x, ?_, (div_mul_cancel₀ _ (U0_ne_zero hD x)).symm⟩
    rw [div_pow, ← map_pow, U0_cube hD x, map_mul, hi, delta0, map_div₀, map_add, map_natCast,
      hsM, hsD, ← delta0, ← U0_cube hD x, div_self (pow_ne_zero 3 (U0_ne_zero hD x))]
  have hN_card : Nat.card N ∣ 3 := by
    let uζ : (E0 D x)ˣ := Units.mk0 (zeta0 D x) (zeta0_ne_zero D x)
    let C3 : Subgroup (E0 D x)ˣ := Subgroup.zpowers uζ
    have huζ_ord : orderOf uζ = 3 := by
      apply orderOf_eq_prime (by ext; simp [uζ, zeta0_cube])
      intro h1; exact zeta0_ne_one D x (congrArg Units.val h1)
    have hC3_card : Nat.card C3 = 3 := by rw [Nat.card_zpowers, huζ_ord]
    let φ : N →* C3 :=
      { toFun := fun h =>
          let hdiv_ne : h.1 (U0 D x) / U0 D x ≠ 0 := div_ne_zero (by
            intro h0; exact U0_ne_zero hD x (h.1.injective (h0.trans (map_zero h.1).symm)))
            (U0_ne_zero hD x)
          ⟨Units.mk0 (h.1 (U0 D x) / U0 D x) hdiv_ne, by
            obtain ⟨c, hc3, hce⟩ := hN_action h.1 h.2
            have hval : h.1 (U0 D x) / U0 D x = c := by
              rw [hce, mul_div_cancel_right₀ _ (U0_ne_zero hD x)]
            rcases cube_eq_one_cases hc3 with rfl | rfl | rfl
            · have : Units.mk0 (h.1 (U0 D x) / U0 D x) hdiv_ne = (1 : (E0 D x)ˣ) := Units.ext hval
              rw [this]; exact C3.one_mem
            · have : Units.mk0 (h.1 (U0 D x) / U0 D x) hdiv_ne = uζ := Units.ext hval
              rw [this]; exact Subgroup.mem_zpowers uζ
            · have : Units.mk0 (h.1 (U0 D x) / U0 D x) hdiv_ne = uζ ^ 2 :=
                Units.ext (by simpa [uζ] using hval)
              rw [this]; exact C3.pow_mem (Subgroup.mem_zpowers uζ) 2⟩
        map_one' := by apply Subtype.ext; apply Units.ext; exact div_self (U0_ne_zero hD x)
        map_mul' := fun h₁ h₂ => by
          apply Subtype.ext; apply Units.ext
          obtain ⟨c₂, hc₂3, hce₂⟩ := hN_action h₂.1 h₂.2
          obtain ⟨_, hζ₁, _, _⟩ := (hmemN h₁.1).mp h₁.2
          have hc₂_fix : h₁.1 c₂ = c₂ := by
            rcases cube_eq_one_cases hc₂3 with rfl | rfl | rfl
            · exact map_one _
            · exact hζ₁
            · rw [map_pow, hζ₁]
          change (h₁.1 (h₂.1 (U0 D x))) / U0 D x =
            (h₁.1 (U0 D x) / U0 D x) * (h₂.1 (U0 D x) / U0 D x)
          rw [hce₂, map_mul, hc₂_fix]
          have hu := U0_ne_zero hD x
          field_simp [hu] }
    have hφ_inj : Function.Injective φ := by
      intro h₁ h₂ heq
      apply Subtype.ext
      obtain ⟨hi₁, hζ₁, hsD₁, hsM₁⟩ := (hmemN h₁.1).mp h₁.2
      obtain ⟨hi₂, hζ₂, hsD₂, hsM₂⟩ := (hmemN h₂.1).mp h₂.2
      have hUdiv : h₁.1 (U0 D x) / U0 D x = h₂.1 (U0 D x) / U0 D x :=
        congrArg (fun a : C3 => (a.1 : E0 D x)) heq
      have hU : h₁.1 (U0 D x) = h₂.1 (U0 D x) := (div_left_inj' (U0_ne_zero hD x)).mp hUdiv
      exact algEquiv_ext_gens hD (hi₁.trans hi₂.symm) (hζ₁.trans hζ₂.symm)
        (hsD₁.trans hsD₂.symm) (hsM₁.trans hsM₂.symm) hU
    have hcard_range : Nat.card N = Nat.card φ.range :=
      Nat.card_congr (Equiv.ofBijective (φ.rangeRestrict)
        ⟨fun a b h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩)
    rw [hcard_range, ← hC3_card]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hinv : ∃ τ : E0 D x ≃ₐ[ℚ] E0 D x, ∀ h ∈ N, τ * h * τ⁻¹ = h⁻¹ := by
    refine ⟨conjAut D x, fun h hh => ?_⟩
    obtain ⟨hi, hζ, hsD, hsM⟩ := (hmemN h).mp hh
    obtain ⟨c, hc3, hce⟩ := hN_action h hh
    have hinvN : h⁻¹ ∈ N := N.inv_mem hh
    obtain ⟨hi', hζ', hsD', hsM'⟩ := (hmemN h⁻¹).mp hinvN
    have hc_fix : h c = c := by
      rcases cube_eq_one_cases hc3 with rfl | rfl | rfl
      · exact map_one _
      · exact hζ
      · rw [map_pow, hζ]
    have hconj_c : conjAut D x c = c⁻¹ := by
      rcases cube_eq_one_cases hc3 with rfl | rfl | rfl
      · simp
      · simp [inv_eq_of_mul_eq_one_right (show zeta0 D x * zeta0 D x ^ 2 = 1 by
          rw [← pow_succ', zeta0_cube])]
      · simp only [map_pow, conjAut_zeta0, ← pow_mul]
        have h4 : zeta0 D x ^ 4 = zeta0 D x := by
          calc zeta0 D x ^ 4 = zeta0 D x ^ 3 * zeta0 D x := by ring
            _ = zeta0 D x := by rw [zeta0_cube, one_mul]
        rw [h4]
        exact (inv_eq_of_mul_eq_one_left (show zeta0 D x * zeta0 D x ^ 2 = 1 by
          rw [← pow_succ', zeta0_cube])).symm
    have hinv_U : h⁻¹ (U0 D x) = c⁻¹ * U0 D x := by
      apply h.injective
      change (h * h⁻¹) (U0 D x) = h (c⁻¹ * U0 D x)
      rw [mul_inv_cancel, AlgEquiv.one_apply, map_mul, hce]
      have hcinv_fix : h c⁻¹ = c⁻¹ := by rw [map_inv₀, hc_fix]
      rw [hcinv_fix, ← mul_assoc, inv_mul_cancel₀ (by
        intro h0; rw [h0] at hc3; norm_num at hc3), one_mul]
    rw [conjAut_inv]
    refine algEquiv_ext_gens hD ?_ ?_ ?_ ?_ ?_
    · change conjAut D x (h (conjAut D x (i0 D x))) = h⁻¹ (i0 D x)
      rw [conjAut_i0, map_neg, hi, map_neg, conjAut_i0, neg_neg, hi']
    · change conjAut D x (h (conjAut D x (zeta0 D x))) = h⁻¹ (zeta0 D x)
      rw [conjAut_zeta0, map_pow, hζ, map_pow, conjAut_zeta0, ← pow_mul, hζ']
      calc zeta0 D x ^ 4 = zeta0 D x ^ 3 * zeta0 D x := by ring
        _ = zeta0 D x := by rw [zeta0_cube, one_mul]
    · change conjAut D x (h (conjAut D x (sD0 D x))) = h⁻¹ (sD0 D x)
      rw [conjAut_sD0, hsD, conjAut_sD0, hsD']
    · change conjAut D x (h (conjAut D x (sM0 D x))) = h⁻¹ (sM0 D x)
      rw [conjAut_sM0, hsM, conjAut_sM0, hsM']
    · change conjAut D x (h (conjAut D x (U0 D x))) = h⁻¹ (U0 D x)
      rw [conjAut_U0, map_mul, map_neg, hζ, hce, map_mul, map_mul, map_neg,
        conjAut_zeta0, hconj_c, conjAut_U0, hinv_U]
      calc -(zeta0 D x ^ 2) * (c⁻¹ * (-zeta0 D x * U0 D x))
          = zeta0 D x ^ 3 * c⁻¹ * U0 D x := by ring
        _ = c⁻¹ * U0 D x := by rw [zeta0_cube, one_mul]
  exact TwoBand.Volume.isRationalGroup_a274721 N hN_card hQ hinv

/-- Packages `E0 D x` as a `TwoBand.Core.RationalBaseField` for ANY `0 < D` and ANY `x : ℕ`. -/
def rationalBaseField {D : ℕ} (hD : 0 < D) (x : ℕ) : RationalBaseField where
  K₀Subfield := E0Subfield D x
  finDim := inferInstance
  isGalois := isGalois_E0 hD x
  hRat := isRationalGroup_E0 hD x
  conjAut := conjAut D x
  conjAut_invol := conjAut_invol D x
  conjAut_ne_one := conjAut_ne_one D x
  coe_conjAut := fun _ => rfl

/-- When `0 < D` and `D ≤ 2 * x`, `x² < x² + D < (x + 1)²` so `M_val D x` is not a rational square. -/
lemma not_isSquare_M_val_rat {D x : ℕ} (hD : 0 < D) (hx : D ≤ 2 * x) (q : ℚ) :
    q ^ 2 ≠ (M_val D x : ℚ) := by
  intro hq
  have h1 : (q.num : ℤ) ^ 2 = (M_val D x : ℤ) * (q.den : ℤ) ^ 2 := by
    have h := congrArg (fun r : ℚ => r * (q.den : ℚ) ^ 2) hq
    have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hl : q ^ 2 * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by rw [← mul_pow, hmul]
    rw [hl] at h
    exact_mod_cast h
  have hnat : q.num.natAbs ^ 2 = M_val D x * q.den ^ 2 := by
    have h2 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((M_val D x * q.den ^ 2 : ℕ) : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq, h1]
    exact_mod_cast h2
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hden_dvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨M_val D x, by linarith⟩
  have hden_one : q.den ^ 2 = 1 :=
    Nat.eq_one_of_dvd_one ((hcop.pow 2 2).gcd_eq_one ▸ Nat.dvd_gcd hden_dvd dvd_rfl)
  rw [hden_one, mul_one] at hnat
  unfold M_val at hnat
  have hlt1 : x ^ 2 < q.num.natAbs ^ 2 := by omega
  have hlt2 : q.num.natAbs ^ 2 < (x + 1) ^ 2 := by nlinarith
  have hx1 : x < q.num.natAbs := by
    by_contra! h; have := Nat.pow_le_pow_left h 2; omega
  have hx2 : q.num.natAbs < x + 1 := by
    by_contra! h; have := Nat.pow_le_pow_left h 2; omega
  omega

/-- For `0 < D` and `D ≤ 2 * x`, there exists `γ ∈ Gal(E0 D x / ℚ)` sending `√M ↦ -√M`. -/
theorem exists_aut_neg_sM0 {D x : ℕ} (hD : 0 < D) (hx : D ≤ 2 * x) :
    ∃ γ : E0 D x ≃ₐ[ℚ] E0 D x, γ (sM0 D x) = -sM0 D x := by
  have : Polynomial.IsSplittingField ℚ (E0 D x) (definingPoly D x) := isSplittingField_E0 hD x
  have : Normal ℚ (E0 D x) := Normal.of_isSplittingField (definingPoly D x)
  let pM : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (M_val D x : ℚ)
  have hpM_deg : pM.natDegree = 2 := by dsimp [pM]; compute_degree!
  have hpM_monic : pM.Monic := by dsimp [pM]; monicity!
  have hirr : Irreducible pM := by
    rw [irreducible_iff]
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hpM_monic.ne_zero hab
      have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hpM_monic.ne_zero hab
      have hdeg := Polynomial.natDegree_mul ha0 hb0
      rw [← hab, hpM_deg] at hdeg
      by_cases ha : a.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h =>
          ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero]))
      · by_cases hb : b.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h =>
            hb0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero]))
        · exfalso
          have ha1 : a.natDegree = 1 := by omega
          let r : ℚ := -(a.coeff 0) / a.leadingCoeff
          have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
          have ha_eq : a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le |> fun h => by
              rw [Polynomial.leadingCoeff, ha1]; exact h
          have har : a.eval r = 0 := by rw [ha_eq]; simp [r]; field_simp [hlc]; ring
          have hpr : pM.eval r = 0 := by rw [hab, Polynomial.eval_mul, har, zero_mul]
          dsimp [pM] at hpr
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, sub_eq_zero] at hpr
          exact not_isSquare_M_val_rat hD hx r hpr
  have : Fact (Irreducible pM) := ⟨hirr⟩
  let i₁ : AdjoinRoot pM →ₐ[ℚ] E0 D x :=
    AdjoinRoot.liftAlgHom pM (Algebra.ofId ℚ (E0 D x)) (sM0 D x) (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp [sM0_sq])
  let i₂ : AdjoinRoot pM →ₐ[ℚ] E0 D x :=
    AdjoinRoot.liftAlgHom pM (Algebra.ofId ℚ (E0 D x)) (-sM0 D x) (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp [sM0_sq])
  let _ : Algebra (AdjoinRoot pM) (E0 D x) := i₁.toRingHom.toAlgebra
  have : IsScalarTower ℚ (AdjoinRoot pM) (E0 D x) :=
    IsScalarTower.of_algebraMap_eq fun q => (i₁.commutes q).symm
  let γ := AlgEquiv.ofBijective (i₂.liftNormal (E0 D x))
    (AlgHom.normal_bijective ℚ (E0 D x) (E0 D x) (i₂.liftNormal (E0 D x)))
  refine ⟨γ, ?_⟩
  have h1 : algebraMap (AdjoinRoot pM) (E0 D x) (AdjoinRoot.root pM) = sM0 D x :=
    AdjoinRoot.liftAlgHom_root pM _ _ _
  have h2 : i₂ (AdjoinRoot.root pM) = -sM0 D x := AdjoinRoot.liftAlgHom_root pM _ _ _
  calc γ (sM0 D x) = (i₂.liftNormal (E0 D x)) (algebraMap (AdjoinRoot pM) (E0 D x) (AdjoinRoot.root pM)) := by
        rw [h1]; rfl
    _ = algebraMap (E0 D x) (E0 D x) (i₂ (AdjoinRoot.root pM)) :=
        AlgHom.liftNormal_commutes i₂ (E0 D x) (AdjoinRoot.root pM)
    _ = -sM0 D x := by rw [h2]; rfl

/-! ## Section 2 · Mark `P`, Local Absolute Values, and Global Hexagonal Height Bound -/

/-- Marked projective point `P = (1 - U, ζ₃ - ζ₃² U) ∈ (E0 D x)²`. -/
def markP (D x : ℕ) : Fin 2 → E0 D x := ![1 - U0 D x, zeta0 D x - zeta0 D x ^ 2 * U0 D x]

lemma markP_ne_zero (D x : ℕ) : markP D x ≠ 0 := by
  intro h
  have h0 : 1 - U0 D x = 0 := congrFun h 0
  have h1 : zeta0 D x - zeta0 D x ^ 2 * U0 D x = 0 := congrFun h 1
  have hU : U0 D x = 1 := (sub_eq_zero.mp h0).symm
  rw [hU, mul_one] at h1
  have hζ : zeta0 D x = zeta0 D x ^ 2 := sub_eq_zero.mp h1
  have hmul : zeta0 D x * (1 - zeta0 D x) = 0 := by linear_combination hζ
  rcases mul_eq_zero.mp hmul with hz | hz
  · exact zeta0_ne_zero D x hz
  · exact zeta0_ne_one D x (sub_eq_zero.mp hz).symm

/-- For every complex embedding `σ : E0 D x →+* ℂ`, `‖σ(U)‖ = δ^{1/3}` or `δ^{-1/3}` depending
only on the sign of `σ(√M)`. -/
theorem norm_embed_U0_cases {D : ℕ} (hD : 0 < D) (x : ℕ) (σ : E0 D x →+* ℂ) :
    (σ (sM0 D x) = sqrtMC D x ∧ ‖σ (U0 D x)‖ = deltaR D x ^ (1 / 3 : ℝ)) ∨
    (σ (sM0 D x) = -sqrtMC D x ∧ ‖σ (U0 D x)‖ = (deltaR D x ^ (1 / 3 : ℝ))⁻¹) := by
  have hi_sq : σ (i0 D x) ^ 2 = -1 := by rw [← map_pow, i0_sq, map_neg, map_one]
  have hi_norm : ‖σ (i0 D x)‖ = 1 := by
    have h := congrArg norm hi_sq
    rw [norm_pow, norm_neg, norm_one] at h
    nlinarith [norm_nonneg (σ (i0 D x))]
  have hsD_sq : σ (sD0 D x) ^ 2 = sqrtDC D ^ 2 := by
    rw [← map_pow, sD0_sq, map_natCast, sqrtDC_sq]
  have hsD_norm : ‖σ (sD0 D x)‖ = Real.sqrt (D : ℝ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsD_sq with h | h
    · rw [h]; unfold sqrtDC; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    · rw [h, norm_neg]; unfold sqrtDC; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsM_sq : σ (sM0 D x) ^ 2 = sqrtMC D x ^ 2 := by
    rw [← map_pow, sM0_sq, map_natCast, sqrtMC_sq]
  have hU3 : ‖σ (U0 D x)‖ ^ 3 = ‖(x : ℂ) + σ (sM0 D x)‖ / Real.sqrt (D : ℝ) := by
    rw [← norm_pow, ← map_pow, U0_cube hD x, map_mul, norm_mul, hi_norm, one_mul, delta0,
      map_div₀, map_add, map_natCast, norm_div, hsD_norm]
  have hrpow3 : ∀ r : ℝ, 0 < r → (r ^ (1 / 3 : ℝ)) ^ 3 = r := fun r hr => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  have hpow_inj : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 3 = b ^ 3 → a = b := fun a b ha hb h => by
    have hfac : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsM_sq with hsM | hsM
  · left
    refine ⟨hsM, ?_⟩
    rw [hsM] at hU3
    have hnum_pos : 0 < (x : ℝ) + Real.sqrt (M_val D x : ℝ) := by
      have : (0 : ℝ) < M_val D x := by exact_mod_cast M_val_pos hD x
      linarith [Nat.cast_nonneg (α := ℝ) x, Real.sqrt_pos.mpr this]
    have hnorm : ‖(x : ℂ) + sqrtMC D x‖ / Real.sqrt (D : ℝ) = deltaR D x := by
      have hcast : (x : ℂ) + sqrtMC D x = (((x : ℝ) + Real.sqrt (M_val D x : ℝ) : ℝ) : ℂ) := by
        unfold sqrtMC; push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg hnum_pos.le]; rfl
    rw [hnorm] at hU3
    exact hpow_inj _ _ (norm_nonneg _) (Real.rpow_nonneg (deltaR_pos hD x).le _)
      (hU3.trans (hrpow3 (deltaR D x) (deltaR_pos hD x)).symm)
  · right
    refine ⟨hsM, ?_⟩
    rw [hsM] at hU3
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    have hconj_pos : 0 < Real.sqrt (M_val D x : ℝ) - (x : ℝ) := by
      have h1 := deltaR_mul_conj hD x
      have h2 := deltaR_pos hD x
      have h3 : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
      have h4 : 0 < (Real.sqrt (M_val D x : ℝ) - (x : ℝ)) / Real.sqrt (D : ℝ) := by nlinarith
      exact (div_pos_iff_of_pos_right h3).mp h4
    have hnorm : ‖(x : ℂ) + -sqrtMC D x‖ / Real.sqrt (D : ℝ) = (deltaR D x)⁻¹ := by
      have hcast : (x : ℂ) + -sqrtMC D x = -(((Real.sqrt (M_val D x : ℝ) - (x : ℝ) : ℝ) : ℂ)) := by
        unfold sqrtMC; push_cast; ring
      rw [hcast, norm_neg, Complex.norm_real, Real.norm_of_nonneg hconj_pos.le]
      exact (inv_eq_of_mul_eq_one_right (deltaR_mul_conj hD x)).symm
    rw [hnorm] at hU3
    have hinv3 : ((deltaR D x ^ (1 / 3 : ℝ))⁻¹) ^ 3 = (deltaR D x)⁻¹ := by
      rw [inv_pow, hrpow3 (deltaR D x) (deltaR_pos hD x)]
    exact hpow_inj _ _ (norm_nonneg _) (inv_nonneg.mpr (Real.rpow_nonneg (deltaR_pos hD x).le _))
      (hU3.trans hinv3.symm)

theorem norm_embed_U0_ne_one {D x : ℕ} (hD : 0 < D) (hx : 1 ≤ x) (σ : E0 D x →+* ℂ) :
    ‖σ (U0 D x)‖ ≠ 1 := by
  have hlt : 1 < deltaR D x ^ (1 / 3 : ℝ) :=
    Real.one_lt_rpow (one_lt_deltaR hD hx) (by norm_num)
  rcases norm_embed_U0_cases hD x σ with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]; exact hlt.ne'
  · rw [h]; exact (inv_lt_one_of_one_lt₀ hlt).ne

/-! ### Finite-Place Absolute Values of `sD0`, `sM0`, `delta0`, and `U0` -/

lemma abv_natCast_eq_padicVal {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) {m : ℕ} (hm : m ≠ 0) :
    v.abv (m : K) = (v.resPrime.val : ℝ) ^ (-(padicValNat v.resPrime.val m : ℤ)) := by
  set p := v.resPrime.val
  have hp : p.Prime := v.resPrime.property
  have : Fact p.Prime := ⟨hp⟩
  have hfac : p ^ padicValNat p m * (m / p ^ padicValNat p m) = m :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  have hndvd : ¬ p ∣ (m / p ^ padicValNat p m) := by
    intro hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hpow : p ^ (padicValNat p m + 1) ∣ m := ⟨t, by
      calc m = p ^ padicValNat p m * (m / p ^ padicValNat p m) := hfac.symm
        _ = p ^ padicValNat p m * (p * t) := by rw [ht]
        _ = p ^ (padicValNat p m + 1) * t := by rw [pow_succ]; ring⟩
    have hle := (padicValNat_dvd_iff_le hm).mp hpow
    omega
  have hm0_abv : v.abv ((m / p ^ padicValNat p m : ℕ) : K) = 1 :=
    (v.abv_eq_one_iff ((m / p ^ padicValNat p m : ℕ) : 𝓞 K)).mpr (by rwa [v.natCast_mem])
  have hp_abv : v.abv (p : K) = (p : ℝ)⁻¹ := v.abv_resPrime
  calc v.abv (m : K) = v.abv (((p ^ padicValNat p m * (m / p ^ padicValNat p m) : ℕ) : K)) := by
        rw [hfac]
    _ = v.abv (p : K) ^ padicValNat p m * v.abv ((m / p ^ padicValNat p m : ℕ) : K) := by
        push_cast; rw [map_mul, map_pow]
    _ = (p : ℝ) ^ (-(padicValNat p m : ℤ)) := by
        rw [hp_abv, hm0_abv, mul_one, zpow_neg, zpow_natCast, inv_pow]

lemma abv_natCast_eq_one_of_not_dvd {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) {m : ℕ} (hndvd : ¬ v.resPrime.val ∣ m) : v.abv (m : K) = 1 :=
  (v.abv_eq_one_iff (m : 𝓞 K)).mpr (by rwa [v.natCast_mem])

lemma abv_i0_eq_one {D : ℕ} (_hD : 0 < D) (x : ℕ) (v : FinPlace (E0 D x)) :
    v.abv (i0 D x) = 1 := by
  have hsq : v.abv (i0 D x) ^ 2 = 1 := by rw [← map_pow, i0_sq, v.abv.map_neg, map_one]
  nlinarith [v.abv.nonneg (i0 D x)]

lemma abv_zeta0_eq_one {D : ℕ} (_hD : 0 < D) (x : ℕ) (v : FinPlace (E0 D x)) :
    v.abv (zeta0 D x) = 1 := by
  have h3 : v.abv (zeta0 D x) ^ 3 = 1 := by rw [← map_pow, zeta0_cube, map_one]
  have hn := v.abv.nonneg (zeta0 D x)
  have hfac : (v.abv (zeta0 D x) - 1) * (v.abv (zeta0 D x) ^ 2 + v.abv (zeta0 D x) + 1) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp hfac with h0 | hpos
  · exact sub_eq_zero.mp h0
  · exfalso; nlinarith

lemma abv_sD0 {D : ℕ} (hD : 0 < D) (x : ℕ) (v : FinPlace (E0 D x)) :
    v.abv (sD0 D x) = (v.resPrime.val : ℝ) ^ (-((padicValNat v.resPrime.val D : ℝ) / 2)) := by
  have hp_pos : (0 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
  have hsq : v.abv (sD0 D x) ^ 2 = (v.resPrime.val : ℝ) ^ (-(padicValNat v.resPrime.val D : ℤ)) := by
    rw [← map_pow, sD0_sq, abv_natCast_eq_padicVal v hD.ne']
  have hrpow_sq :
      ((v.resPrime.val : ℝ) ^ (-((padicValNat v.resPrime.val D : ℝ) / 2))) ^ 2 =
      (v.resPrime.val : ℝ) ^ (-(padicValNat v.resPrime.val D : ℤ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_intCast]
    congr 1; simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat]; ring
  nlinarith [v.abv.nonneg (sD0 D x), Real.rpow_nonneg hp_pos.le (-((padicValNat v.resPrime.val D : ℝ) / 2))]

lemma abv_sM0 {D : ℕ} (hD : 0 < D) (x : ℕ) (v : FinPlace (E0 D x)) :
    v.abv (sM0 D x) = (v.resPrime.val : ℝ) ^ (-((padicValNat v.resPrime.val (M_val D x) : ℝ) / 2)) := by
  have hp_pos : (0 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
  have hsq : v.abv (sM0 D x) ^ 2 = (v.resPrime.val : ℝ) ^ (-(padicValNat v.resPrime.val (M_val D x) : ℤ)) := by
    rw [← map_pow, sM0_sq, abv_natCast_eq_padicVal v (M_val_ne_zero hD x)]
  have hrpow_sq :
      ((v.resPrime.val : ℝ) ^ (-((padicValNat v.resPrime.val (M_val D x) : ℝ) / 2))) ^ 2 =
      (v.resPrime.val : ℝ) ^ (-(padicValNat v.resPrime.val (M_val D x) : ℤ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_intCast]
    congr 1; simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat]; ring
  nlinarith [v.abv.nonneg (sM0 D x), Real.rpow_nonneg hp_pos.le (-((padicValNat v.resPrime.val (M_val D x) : ℝ) / 2))]

lemma abv_sD0_eq_one_of_not_dvd {D : ℕ} (hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)} (hndvd : ¬ v.resPrime.val ∣ D) :
    v.abv (sD0 D x) = 1 := by
  rw [abv_sD0 hD]
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  rw [padicValNat.eq_zero_of_not_dvd hndvd]; simp

lemma abv_delta0_eq_one_of_not_dvd {D : ℕ} (hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)} (hndvd : ¬ v.resPrime.val ∣ D) :
    v.abv (delta0 D x) = 1 := by
  have hsD1 : v.abv (sD0 D x) = 1 := abv_sD0_eq_one_of_not_dvd hD x hndvd
  have h1 : v.abv (delta0 D x) ≤ 1 := by
    unfold delta0
    rw [map_div₀, hsD1, div_one]
    exact (FinPlace.isIntegral_iff _).mp ((isIntegral_natCast x).add (isIntegral_sM0 D x)) v
  have h2 : v.abv ((sM0 D x - (x : E0 D x)) / sD0 D x) ≤ 1 := by
    rw [map_div₀, hsD1, div_one]
    exact (FinPlace.isIntegral_iff _).mp ((isIntegral_sM0 D x).sub (isIntegral_natCast x)) v
  have hmul : v.abv (delta0 D x) * v.abv ((sM0 D x - (x : E0 D x)) / sD0 D x) = 1 := by
    rw [← map_mul, delta0_mul_conj hD x, map_one]
  nlinarith [v.abv.nonneg (delta0 D x), v.abv.nonneg ((sM0 D x - (x : E0 D x)) / sD0 D x)]

lemma abv_U0_eq_one_of_not_dvd {D : ℕ} (hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)} (hndvd : ¬ v.resPrime.val ∣ D) :
    v.abv (U0 D x) = 1 := by
  have h3 : v.abv (U0 D x) ^ 3 = 1 := by
    rw [← map_pow, U0_cube hD x, map_mul, abv_i0_eq_one hD x v,
      abv_delta0_eq_one_of_not_dvd hD x hndvd, one_mul]
  have hn := v.abv.nonneg (U0 D x)
  have hfac : (v.abv (U0 D x) - 1) * (v.abv (U0 D x) ^ 2 + v.abv (U0 D x) + 1) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp hfac with h0 | hpos
  · exact sub_eq_zero.mp h0
  · exfalso; nlinarith

/-- Universal finite-place bound on `U0` and `U0⁻¹`:
`max (v.abv U0) (v.abv U0⁻¹) ≤ q ^ (padicValNat q D / 6)`. -/
lemma abv_U0_and_inv_le {D : ℕ} (hD : 0 < D) (x : ℕ) (v : FinPlace (E0 D x)) :
    v.abv (U0 D x) ≤ (v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val D : ℝ) / 6) ∧
    v.abv (U0 D x)⁻¹ ≤ (v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val D : ℝ) / 6) := by
  have hp_pos : (0 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
  have hp1 : (1 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.one_le
  set e : ℝ := (padicValNat v.resPrime.val D : ℝ)
  have he_nn : 0 ≤ e := Nat.cast_nonneg _
  have hr_ge1 : (1 : ℝ) ≤ (v.resPrime.val : ℝ) ^ (e / 6) :=
    Real.one_le_rpow hp1 (by positivity)
  have hsum : U0 D x ^ 3 + (U0 D x)⁻¹ ^ 3 = 2 * i0 D x * (x : E0 D x) / sD0 D x := by
    rw [U0_cube hD x, U0_inv_cube hD x, delta0]
    field_simp [sD0_ne_zero hD x]; ring
  have hsum_le : v.abv (U0 D x ^ 3 + (U0 D x)⁻¹ ^ 3) ≤ (v.resPrime.val : ℝ) ^ (e / 2) := by
    rw [hsum, map_div₀, map_mul, map_mul, abv_i0_eq_one hD x v, mul_one, abv_sD0 hD]
    have h2le : v.abv (2 : E0 D x) ≤ 1 := by
      simpa using (FinPlace.isIntegral_iff _).mp (isIntegral_natCast (R := ℤ) (B := E0 D x) 2) v
    have hxle : v.abv (x : E0 D x) ≤ 1 := (FinPlace.isIntegral_iff _).mp (isIntegral_natCast x) v
    have hnum_le : v.abv (2 : E0 D x) * v.abv (x : E0 D x) ≤ 1 := by
      calc v.abv (2 : E0 D x) * v.abv (x : E0 D x) ≤ 1 * 1 :=
            mul_le_mul h2le hxle (v.abv.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hden_pos : 0 < (v.resPrime.val : ℝ) ^ (-(e / 2)) := Real.rpow_pos_of_pos hp_pos _
    calc v.abv (2 : E0 D x) * v.abv (x : E0 D x) / (v.resPrime.val : ℝ) ^ (-(e / 2))
        ≤ 1 / (v.resPrime.val : ℝ) ^ (-(e / 2)) := div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ = (v.resPrime.val : ℝ) ^ (e / 2) := by rw [one_div, ← Real.rpow_neg hp_pos.le, neg_neg]
  have hbound : ∀ u : E0 D x, u = U0 D x ∨ u = (U0 D x)⁻¹ →
      v.abv u ≤ (v.resPrime.val : ℝ) ^ (e / 6) := fun u hu => by
    by_cases hle1 : v.abv u ≤ 1
    · exact hle1.trans hr_ge1
    · push Not at hle1
      have hu_ne : u ≠ 0 := by rcases hu with rfl | rfl; exact U0_ne_zero hD x; exact inv_ne_zero (U0_ne_zero hD x)
      have hinv_lt1 : v.abv u⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hle1
      have hu3_gt : 1 < v.abv (u ^ 3) := by rw [map_pow]; exact one_lt_pow₀ hle1 (by norm_num)
      have huinv3_lt : v.abv (u⁻¹ ^ 3) < 1 := by
        rw [map_pow]; exact pow_lt_one₀ (v.abv.nonneg _) hinv_lt1 (by norm_num)
      have heq_sum : u ^ 3 + u⁻¹ ^ 3 = U0 D x ^ 3 + (U0 D x)⁻¹ ^ 3 := by
        rcases hu with rfl | rfl
        · rfl
        · rw [inv_inv, add_comm]
      have hu3_le : v.abv (u ^ 3) ≤ v.abv (u ^ 3 + u⁻¹ ^ 3) := by
        have hback : u ^ 3 = (u ^ 3 + u⁻¹ ^ 3) + -(u⁻¹ ^ 3) := by ring
        have htri := v.isNonarchimedean (u ^ 3 + u⁻¹ ^ 3) (-(u⁻¹ ^ 3))
        rw [← hback, v.abv.map_neg] at htri
        rcases le_max_iff.mp htri with hok | hbad
        · exact hok
        · linarith
      have h3le : v.abv u ^ 3 ≤ ((v.resPrime.val : ℝ) ^ (e / 6)) ^ 3 := by
        rw [← map_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
          show e / 6 * (3 : ℕ) = e / 2 by push_cast; ring]
        exact hu3_le.trans (heq_sum ▸ hsum_le)
      by_contra! hgt
      have := pow_lt_pow_left₀ hgt (Real.rpow_nonneg hp_pos.le _) (by norm_num : 3 ≠ 0)
      linarith
  exact ⟨hbound (U0 D x) (Or.inl rfl), hbound (U0 D x)⁻¹ (Or.inr rfl)⟩

lemma abv_U0_le {D : ℕ} (hD : 0 < D) (x : ℕ) (v : FinPlace (E0 D x)) :
    v.abv (U0 D x) ≤ (v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val D : ℝ) / 6) :=
  (abv_U0_and_inv_le hD x v).1

/-- Unique prime factorization of `D` in logarithmic form:
`log D = ∑_{q ∈ D.primeFactors} padicValNat q D * log q`. -/
lemma log_nat_eq_sum_primeFactors {m : ℕ} (hm : m ≠ 0) :
    Real.log (m : ℝ) = ∑ q ∈ m.primeFactors, (padicValNat q m : ℝ) * Real.log (q : ℝ) := by
  have hfac := Nat.prod_factorization_pow_eq_self hm
  have hprod_nat : ∏ q ∈ m.primeFactors, q ^ padicValNat q m = m := by
    calc ∏ q ∈ m.primeFactors, q ^ padicValNat q m
        = ∏ q ∈ m.factorization.support, q ^ (m.factorization q) := by
            rw [Nat.support_factorization]
            refine Finset.prod_congr rfl fun q hq => ?_
            rw [Nat.factorization_def m (Nat.prime_of_mem_primeFactors hq)]
      _ = m := hfac
  have hprod_real : (m : ℝ) = ∏ q ∈ m.primeFactors, (q : ℝ) ^ padicValNat q m := by
    exact_mod_cast hprod_nat.symm
  rw [hprod_real, Real.log_prod (fun q hq =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Real.log_pow]

/-- Exact global hexagonal height bound for `markP D x` (`0 < D`, `D ≤ 2 * x`):
`hHex (markP D x) ≤ (1/4) log 3 + (1/2) log (δ^{1/3} + δ^{-1/3}) + (1/6) log D`. -/
theorem hHex_markP_le_exact {D x : ℕ} (hD : 0 < D) (hx : D ≤ 2 * x) :
    hMetric hexMat (markP D x) ≤
      (1 / 4 : ℝ) * Real.log 3 +
        (1 / 2 : ℝ) * Real.log (deltaR D x ^ (1 / 3 : ℝ) + (deltaR D x ^ (1 / 3 : ℝ))⁻¹) +
        (1 / 6 : ℝ) * Real.log (D : ℝ) := by
  unfold hMetric
  -- Step 1: Finite places bound `≤ (1/6) log D`.
  have hfin_le :
      (∑ᶠ v : FinPlace (E0 D x),
        v.place.weight * Real.log (max (v.abv (markP D x 0)) (v.abv (markP D x 1)))) ≤
      (1 / 6 : ℝ) * Real.log (D : ℝ) := by
    let VD : Finset (FinPlace (E0 D x)) := D.primeFactors.biUnion (fun q => pPlaces (E0 D x) q)
    have hpt_le : ∀ v : FinPlace (E0 D x),
        v.place.weight * Real.log (max (v.abv (markP D x 0)) (v.abv (markP D x 1))) ≤
        if v.resPrime.val ∣ D then
          v.place.weight * (((padicValNat v.resPrime.val D : ℝ) / 6) * Real.log v.resPrime.val)
        else 0 := by
      intro v
      have hp_pos : (0 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
      have hp1 : (1 : ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.one_le
      have hmax_pos : 0 < max (v.abv (markP D x 0)) (v.abv (markP D x 1)) :=
        max_abv_pos_of_ne_zero v (markP_ne_zero D x)
      have hζ1 : v.abv (zeta0 D x) = 1 := abv_zeta0_eq_one hD x v
      have hU_le : v.abv (U0 D x) ≤ (v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val D : ℝ) / 6) :=
        abv_U0_le hD x v
      have hpow_ge1 : (1 : ℝ) ≤ (v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val D : ℝ) / 6) :=
        Real.one_le_rpow hp1 (by positivity)
      have hP0_le : v.abv (markP D x 0) ≤
          (v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val D : ℝ) / 6) := by
        simp only [markP, Matrix.cons_val_zero, sub_eq_add_neg]
        refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
        · rw [map_one]; exact hpow_ge1
        · rw [v.abv.map_neg]; exact hU_le
      have hP1_le : v.abv (markP D x 1) ≤
          (v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val D : ℝ) / 6) := by
        simp only [markP, Matrix.cons_val_one, sub_eq_add_neg]
        refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
        · rw [hζ1]; exact hpow_ge1
        · rw [v.abv.map_neg, map_mul, map_pow, hζ1, one_pow, one_mul]; exact hU_le
      have hlog_le : Real.log (max (v.abv (markP D x 0)) (v.abv (markP D x 1))) ≤
          ((padicValNat v.resPrime.val D : ℝ) / 6) * Real.log v.resPrime.val := by
        calc Real.log (max (v.abv (markP D x 0)) (v.abv (markP D x 1)))
            ≤ Real.log ((v.resPrime.val : ℝ) ^ ((padicValNat v.resPrime.val D : ℝ) / 6)) :=
              Real.log_le_log hmax_pos (max_le hP0_le hP1_le)
          _ = ((padicValNat v.resPrime.val D : ℝ) / 6) * Real.log v.resPrime.val :=
              Real.log_rpow hp_pos _
      by_cases hdiv : v.resPrime.val ∣ D
      · rw [ite_eq_left hdiv]
        exact mul_le_mul_of_nonneg_left hlog_le v.place.weight_pos.le
      · rw [ite_eq_right hdiv]
        have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
        rw [padicValNat.eq_zero_of_not_dvd hdiv] at hlog_le
        simp only [Nat.cast_zero, zero_div, zero_mul] at hlog_le
        exact mul_nonpos_of_nonneg_of_nonpos v.place.weight_pos.le hlog_le
    have hsupp_rhs : Function.HasFiniteSupport (fun v : FinPlace (E0 D x) =>
        if v.resPrime.val ∣ D then
          v.place.weight * (((padicValNat v.resPrime.val D : ℝ) / 6) * Real.log v.resPrime.val)
        else 0) := by
      refine VD.finite_toSet.subset fun v hv => ?_
      simp only [Function.mem_support, ne_eq] at hv
      have hdiv : v.resPrime.val ∣ D := by
        by_contra hnd; exact hv (ite_eq_right hnd)
      simp only [Finset.mem_coe, VD, Finset.mem_biUnion, mem_pPlaces]
      exact ⟨v.resPrime.val, Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hdiv, hD.ne'⟩, rfl⟩
    have hsum_le :
        (∑ᶠ v : FinPlace (E0 D x),
          v.place.weight * Real.log (max (v.abv (markP D x 0)) (v.abv (markP D x 1)))) ≤
        ∑ᶠ v : FinPlace (E0 D x),
          if v.resPrime.val ∣ D then
            v.place.weight * (((padicValNat v.resPrime.val D : ℝ) / 6) * Real.log v.resPrime.val)
          else 0 :=
      finsum_le_finsum (hasFiniteSupport_fin_log_max (markP_ne_zero D x)) hsupp_rhs hpt_le
    refine hsum_le.trans (le_of_eq ?_)
    rw [finsum_eq_sum_of_support_subset _ (s := VD)]
    · rw [Finset.sum_biUnion]
      · rw [log_nat_eq_sum_primeFactors hD.ne', Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have : Fact q.Prime := ⟨hqp⟩
        have hqd : q ∣ D := Nat.dvd_of_mem_primeFactors hq
        have hinner : ∑ v ∈ pPlaces (E0 D x) q,
            (if v.resPrime.val ∣ D then
              v.place.weight * (((padicValNat v.resPrime.val D : ℝ) / 6) * Real.log v.resPrime.val)
            else 0) =
            (∑ v ∈ pPlaces (E0 D x) q, v.place.weight) *
              (((padicValNat q D : ℝ) / 6) * Real.log q) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvq : v.resPrime.val = q := mem_pPlaces.mp hv
          rw [hvq, ite_eq_left hqd]
        rw [hinner, sum_weight_pPlaces, one_mul]; ring
      · intro q₁ _ q₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hne ((mem_pPlaces.mp hv₁).symm.trans (mem_pPlaces.mp hv₂))
    · intro v hv
      simp only [Function.mem_support, ne_eq] at hv
      have hdiv : v.resPrime.val ∣ D := by by_contra hnd; exact hv (ite_eq_right hnd)
      exact Finset.mem_biUnion.mpr
        ⟨v.resPrime.val, Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hdiv, hD.ne'⟩,
          mem_pPlaces.mpr rfl⟩
  -- Step 2: Archimedean average via pairing `σ` with `σ ∘ γ` where `γ(√M) = -√M`.
  obtain ⟨γ, hγ⟩ := exists_aut_neg_sM0 hD hx
  let b : ℝ := deltaR D x ^ (1 / 3 : ℝ)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (deltaR_pos hD x) _
  have hpair : ∀ σ : E0 D x →+* ℂ,
      (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun j => σ (markP D x j))) +
      (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun j => (σ.comp γ.toRingHom) (markP D x j))) =
      2 * ((1 / 4 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log (b + b⁻¹)) := by
    intro σ
    have heval : ∀ τ : E0 D x →+* ℂ,
        metricNormSq hexMat (fun j => τ (markP D x j)) = Real.sqrt 3 * (1 + ‖τ (U0 D x)‖ ^ 2) := fun τ => by
      have hvec : (fun j : Fin 2 => τ (markP D x j)) =
          ![1 - τ (U0 D x), τ (zeta0 D x) - τ (zeta0 D x) ^ 2 * τ (U0 D x)] := by
        funext j; fin_cases j <;> simp [markP]
      have hζ : τ (zeta0 D x) ^ 2 + τ (zeta0 D x) + 1 = 0 := by
        have := congrArg τ (zeta0_sq_add D x); simpa using this
      rw [hvec]; exact hexNormSq_mark_embed hζ
    rw [heval σ, heval (σ.comp γ.toRingHom)]
    have hprod_norm :
        (1 + ‖σ (U0 D x)‖ ^ 2) * (1 + ‖(σ.comp γ.toRingHom) (U0 D x)‖ ^ 2) = (b + b⁻¹) ^ 2 := by
      have hneg_ne : sqrtMC D x ≠ -sqrtMC D x := by
        intro h
        have h2 : sqrtMC D x = 0 := by linear_combination h / 2
        have hsq := sqrtMC_sq D x
        rw [h2, zero_pow two_ne_zero] at hsq
        exact Nat.cast_ne_zero.mpr (M_val_ne_zero hD x) hsq.symm
      rcases norm_embed_U0_cases hD x σ with ⟨hs, hu⟩ | ⟨hs, hu⟩
      · have hu_b : ‖σ (U0 D x)‖ = b := hu
        have hs' : (σ.comp γ.toRingHom) (sM0 D x) = -sqrtMC D x := by simp [hγ, hs]
        have hu' : ‖(σ.comp γ.toRingHom) (U0 D x)‖ = b⁻¹ := by
          rcases norm_embed_U0_cases hD x (σ.comp γ.toRingHom) with ⟨hbad, _⟩ | ⟨_, hok⟩
          · exact (hneg_ne (hbad.symm.trans hs')).elim
          · exact hok
        rw [hu_b, hu']; field_simp [hb_pos.ne']; ring
      · have hu_b : ‖σ (U0 D x)‖ = b⁻¹ := hu
        have hs' : (σ.comp γ.toRingHom) (sM0 D x) = sqrtMC D x := by simp [hγ, hs]
        have hu' : ‖(σ.comp γ.toRingHom) (U0 D x)‖ = b := by
          rcases norm_embed_U0_cases hD x (σ.comp γ.toRingHom) with ⟨_, hok⟩ | ⟨hbad, _⟩
          · exact hok
          · exact (hneg_ne (hs'.symm.trans hbad)).elim
        rw [hu_b, hu']; field_simp [hb_pos.ne']; ring
    have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hp1 : 0 < Real.sqrt 3 * (1 + ‖σ (U0 D x)‖ ^ 2) := by positivity
    have hp2 : 0 < Real.sqrt 3 * (1 + ‖(σ.comp γ.toRingHom) (U0 D x)‖ ^ 2) := by positivity
    have hmul : (Real.sqrt 3 * (1 + ‖σ (U0 D x)‖ ^ 2)) *
        (Real.sqrt 3 * (1 + ‖(σ.comp γ.toRingHom) (U0 D x)‖ ^ 2)) = 3 * (b + b⁻¹) ^ 2 := by
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      calc _ = (Real.sqrt 3 * Real.sqrt 3) *
              ((1 + ‖σ (U0 D x)‖ ^ 2) * (1 + ‖(σ.comp γ.toRingHom) (U0 D x)‖ ^ 2)) := by ring
        _ = 3 * (b + b⁻¹) ^ 2 := by rw [hsq3, hprod_norm]
    have hlog_sum :
        Real.log (Real.sqrt 3 * (1 + ‖σ (U0 D x)‖ ^ 2)) +
          Real.log (Real.sqrt 3 * (1 + ‖(σ.comp γ.toRingHom) (U0 D x)‖ ^ 2)) =
        Real.log 3 + 2 * Real.log (b + b⁻¹) := by
      rw [← Real.log_mul hp1.ne' hp2.ne', hmul,
        Real.log_mul (by norm_num) (pow_pos (add_pos hb_pos (inv_pos.mpr hb_pos)) 2).ne',
        Real.log_pow]
      push_cast; ring
    linarith
  have hbij : (𝔼 σ : E0 D x →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun j => σ (markP D x j)))) =
      𝔼 σ : E0 D x →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun j => (σ.comp γ.toRingHom) (markP D x j))) := by
    let e : (E0 D x →+* ℂ) ≃ (E0 D x →+* ℂ) :=
      { toFun := fun σ => σ.comp γ.toRingHom
        invFun := fun σ => σ.comp γ.symm.toRingHom
        left_inv := fun σ => by ext y; simp
        right_inv := fun σ => by ext y; simp }
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
    congr 1
    exact (Equiv.sum_comp e _).symm
  have harch_eq :
      (𝔼 σ : E0 D x →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun j => σ (markP D x j)))) =
        (1 / 4 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log (b + b⁻¹) := by
    have h2 : 2 * (𝔼 σ : E0 D x →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun j => σ (markP D x j)))) =
        2 * ((1 / 4 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log (b + b⁻¹)) := by
      calc _ = (𝔼 σ : E0 D x →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun j => σ (markP D x j)))) +
            (𝔼 σ : E0 D x →+* ℂ, (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun j => (σ.comp γ.toRingHom) (markP D x j)))) := by
              rw [← hbij]; ring
        _ = 𝔼 σ : E0 D x →+* ℂ,
              ((1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun j => σ (markP D x j))) +
               (1 / 2 : ℝ) * Real.log (metricNormSq hexMat (fun j => (σ.comp γ.toRingHom) (markP D x j)))) :=
              (Finset.expect_add_distrib ..).symm
        _ = 𝔼 _σ : E0 D x →+* ℂ, 2 * ((1 / 4 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log (b + b⁻¹)) :=
              Finset.expect_congr rfl fun σ _ => hpair σ
        _ = 2 * ((1 / 4 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log (b + b⁻¹)) :=
              Finset.expect_const (Finset.univ_nonempty (α := E0 D x →+* ℂ)) _
    linarith
  linarith

/-- Clean global height bound for `markP D x`:
`hHex (markP D x) < (1/12) log M + (1/12) log D + 2` for every `0 < D`, `D ≤ 2 * x`. -/
theorem hHex_markP_lt {D x : ℕ} (hD : 0 < D) (hx : D ≤ 2 * x) :
    hMetric hexMat (markP D x) <
      (1 / 12 : ℝ) * Real.log (M_val D x : ℝ) + (1 / 12 : ℝ) * Real.log (D : ℝ) + 2 := by
  have hx1 : 1 ≤ x := by omega
  have hex := hHex_markP_le_exact hD hx
  set b : ℝ := deltaR D x ^ (1 / 3 : ℝ)
  have hb1 : 1 < b := Real.one_lt_rpow (one_lt_deltaR hD hx1) (by norm_num)
  have hb_inv : b⁻¹ < b := (inv_lt_one_of_one_lt₀ hb1).trans hb1
  have hsum_lt : b + b⁻¹ < 2 * b := by linarith
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hMpos : (0 : ℝ) < (M_val D x : ℝ) := by exact_mod_cast M_val_pos hD x
  have hδ := deltaR_lt_two_sqrtM_div_sqrtD hD x
  have hlog_b : Real.log b <
      (1 / 3 : ℝ) * Real.log 2 + (1 / 6 : ℝ) * Real.log (M_val D x : ℝ) -
        (1 / 6 : ℝ) * Real.log (D : ℝ) := by
    have h1 : Real.log b = (1 / 3 : ℝ) * Real.log (deltaR D x) :=
      Real.log_rpow (deltaR_pos hD x) (1 / 3)
    have h2 : Real.log (deltaR D x) < Real.log (2 * Real.sqrt (M_val D x : ℝ) / Real.sqrt (D : ℝ)) :=
      Real.log_lt_log (deltaR_pos hD x) hδ
    have h3 : Real.log (2 * Real.sqrt (M_val D x : ℝ) / Real.sqrt (D : ℝ)) =
        Real.log 2 + (1 / 2 : ℝ) * Real.log (M_val D x : ℝ) - (1 / 2 : ℝ) * Real.log (D : ℝ) := by
      rw [Real.log_div (by positivity) (Real.sqrt_pos.mpr hDpos).ne',
        Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hMpos).ne',
        Real.log_sqrt hMpos.le, Real.log_sqrt hDpos.le]
      ring
    linarith
  have hlog_sum : Real.log (b + b⁻¹) <
      (4 / 3 : ℝ) * Real.log 2 + (1 / 6 : ℝ) * Real.log (M_val D x : ℝ) -
        (1 / 6 : ℝ) * Real.log (D : ℝ) := by
    have h1 : Real.log (b + b⁻¹) < Real.log (2 * b) :=
      Real.log_lt_log (add_pos (zero_lt_one.trans hb1) (inv_pos.mpr (zero_lt_one.trans hb1))) hsum_lt
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans hb1).ne'] at h1
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

/-! ## Section 3 · Six Rational Flags, Contact, Equal-Half Classes, and Local Assignment -/

def mu6 (D x : ℕ) : Fin 6 → E0 D x
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => zeta0 D x
  | ⟨2, _⟩ => zeta0 D x ^ 2
  | ⟨3, _⟩ => -1
  | ⟨4, _⟩ => -zeta0 D x
  | ⟨5, _⟩ => -(zeta0 D x ^ 2)

def crossCoeff6 (D x : ℕ) : Fin 6 → E0 D x
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => zeta0 D x
  | ⟨2, _⟩ => -(zeta0 D x ^ 2)
  | ⟨3, _⟩ => zeta0 D x - zeta0 D x ^ 2
  | ⟨4, _⟩ => 1 - zeta0 D x ^ 2
  | ⟨5, _⟩ => zeta0 D x - 1

def pivotConst6 (D x : ℕ) : Fin 6 → E0 D x
  | ⟨0, _⟩ => zeta0 D x - zeta0 D x ^ 2
  | ⟨1, _⟩ => 1 - zeta0 D x
  | ⟨2, _⟩ => 1 - zeta0 D x ^ 2
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => -(zeta0 D x ^ 2)
  | ⟨5, _⟩ => -zeta0 D x

def pivotLin6 (D x : ℕ) : Fin 6 → E0 D x
  | ⟨0, _⟩ => -(zeta0 D x ^ 2)
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => zeta0 D x
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => -1

lemma mu6_cube_short (D x : ℕ) {j : Fin 6} (hj : j.val < 3) : mu6 D x j ^ 3 = 1 := by
  fin_cases j
  · simp [mu6]
  · simp [mu6, zeta0_cube]
  · simp only [mu6]; rw [← pow_mul, mul_comm, pow_mul, zeta0_cube, one_pow]
  · simp at hj
  · simp at hj
  · simp at hj

lemma mu6_cube_long (D x : ℕ) {j : Fin 6} (hj : 3 ≤ j.val) : mu6 D x j ^ 3 = -1 := by
  fin_cases j
  · simp at hj
  · simp at hj
  · simp at hj
  · simp only [mu6]; norm_num
  · simp only [mu6]; rw [show (-zeta0 D x) ^ 3 = -(zeta0 D x ^ 3) by ring, zeta0_cube]
  · simp only [mu6]
    have h6 : (zeta0 D x ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, zeta0_cube, one_pow]
    linear_combination -h6

lemma mu6_pow_six (D x : ℕ) (j : Fin 6) : mu6 D x j ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul]
  by_cases hj : j.val < 3
  · rw [mu6_cube_short D x hj, one_pow]
  · rw [mu6_cube_long D x (by omega)]; norm_num

lemma flagSix_cross_markP (D x : ℕ) (j : Fin 6) :
    (flagSix j).cross (markP D x) = crossCoeff6 D x j * (U0 D x - mu6 D x j) := by
  have hz2 : zeta0 D x ^ 2 = -zeta0 D x - 1 := by linear_combination zeta0_sq_add D x
  have hz3 : zeta0 D x ^ 3 = 1 := zeta0_cube D x
  have hz4 : zeta0 D x ^ 4 = zeta0 D x := by linear_combination zeta0 D x * hz3
  fin_cases j <;> simp only [flagSix, UnimodFlag.cross, markP, crossCoeff6, mu6,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one, Int.cast_neg,
    Int.cast_ofNat] <;>
    (ring_nf; try simp only [hz4, hz3, hz2]; try ring)

lemma flagSix_pivot_markP (D x : ℕ) (j : Fin 6) :
    (flagSix j).pivot (markP D x) = pivotConst6 D x j + pivotLin6 D x j * (U0 D x - mu6 D x j) := by
  have hz2 : zeta0 D x ^ 2 = -zeta0 D x - 1 := by linear_combination zeta0_sq_add D x
  fin_cases j <;> simp only [flagSix, UnimodFlag.pivot, markP, pivotConst6, pivotLin6, mu6,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one, Int.cast_neg] <;>
    (ring_nf; try simp only [hz2]; try ring)

lemma crossCoeff6_ne_zero (D x : ℕ) (j : Fin 6) : crossCoeff6 D x j ≠ 0 := by
  have h1z : 1 - zeta0 D x ≠ 0 := sub_ne_zero.mpr (zeta0_ne_one D x).symm
  have hz1 : zeta0 D x - 1 ≠ 0 := sub_ne_zero.mpr (zeta0_ne_one D x)
  have h1z2 : 1 - zeta0 D x ^ 2 ≠ 0 := by
    intro h
    have hmul : (1 - zeta0 D x) * (1 - zeta0 D x ^ 2) = 3 := by
      linear_combination -zeta0_sq_add D x + zeta0_cube D x
    rw [h, mul_zero] at hmul; norm_num at hmul
  have hzz2 : zeta0 D x - zeta0 D x ^ 2 ≠ 0 := by
    intro h
    have hsq : (zeta0 D x - zeta0 D x ^ 2) ^ 2 = -3 := by
      linear_combination zeta0_sq_add D x + (zeta0 D x - 2) * zeta0_cube D x
    rw [h, zero_pow two_ne_zero] at hsq; norm_num at hsq
  fin_cases j
  · exact one_ne_zero
  · exact zeta0_ne_zero D x
  · exact neg_ne_zero.mpr (pow_ne_zero 2 (zeta0_ne_zero D x))
  · exact hzz2
  · exact h1z2
  · exact hz1

theorem markP_cross_flagSix_ne_zero {D x : ℕ} (hD : 0 < D) (hx : 1 ≤ x)
    (j : Fin 6) (g : E0 D x ≃ₐ[ℚ] E0 D x) :
    (flagSix j).cross (fun i => g (markP D x i)) ≠ 0 := by
  have hmap : (flagSix j).cross (fun i => g (markP D x i)) = g ((flagSix j).cross (markP D x)) :=
    ((flagSix j).map_cross g.toRingHom (markP D x)).symm
  rw [hmap, flagSix_cross_markP, map_mul]
  refine mul_ne_zero ((map_ne_zero_iff g.toRingHom g.injective).mpr (crossCoeff6_ne_zero D x j)) ?_
  intro h
  have hUeq : g (U0 D x) = g (mu6 D x j) := sub_eq_zero.mp (by simpa using h)
  let σ : E0 D x →+* ℂ := (E0Subfield D x).val.toRingHom.comp g.toRingHom
  have hnorm6 : ‖σ (U0 D x)‖ ^ 6 = 1 := by
    have h1 : σ (U0 D x) = σ (mu6 D x j) := congrArg (E0Subfield D x).val hUeq
    rw [← norm_pow, h1, ← map_pow, mu6_pow_six, map_one, norm_one]
  have hnorm1 : ‖σ (U0 D x)‖ = 1 := by
    have hle := norm_nonneg (σ (U0 D x))
    have hfac : (‖σ (U0 D x)‖ - 1) * (‖σ (U0 D x)‖ ^ 5 + ‖σ (U0 D x)‖ ^ 4 + ‖σ (U0 D x)‖ ^ 3 +
        ‖σ (U0 D x)‖ ^ 2 + ‖σ (U0 D x)‖ + 1) = 0 := by linear_combination hnorm6
    rcases mul_eq_zero.mp hfac with h0 | hpos
    · exact sub_eq_zero.mp h0
    · exfalso; nlinarith [pow_nonneg hle 5, pow_nonneg hle 4, pow_nonneg hle 3, pow_nonneg hle 2]
  exact norm_embed_U0_ne_one hD hx σ hnorm1

lemma U0_six_sub_one_eq_prod (D x : ℕ) :
    U0 D x ^ 6 - 1 = ∏ j : Fin 6, (U0 D x - mu6 D x j) := by
  rw [Fin.prod_univ_six]; simp only [mu6]
  have hz1 := zeta0_sq_add D x
  have hz3 := zeta0_cube D x
  have hplus : (U0 D x - 1) * (U0 D x - zeta0 D x) * (U0 D x - zeta0 D x ^ 2) = U0 D x ^ 3 - 1 := by
    have hq : (U0 D x - zeta0 D x) * (U0 D x - zeta0 D x ^ 2) = U0 D x ^ 2 + U0 D x + 1 := by
      linear_combination -U0 D x * hz1 + hz3
    rw [mul_assoc, hq]; ring
  have hminus : (U0 D x - -1) * (U0 D x - -zeta0 D x) * (U0 D x - -(zeta0 D x ^ 2)) =
      U0 D x ^ 3 + 1 := by
    have hq : (U0 D x - -zeta0 D x) * (U0 D x - -(zeta0 D x ^ 2)) = U0 D x ^ 2 - U0 D x + 1 := by
      linear_combination U0 D x * hz1 + hz3
    rw [mul_assoc, hq]; ring
  calc U0 D x ^ 6 - 1 = (U0 D x ^ 3 - 1) * (U0 D x ^ 3 + 1) := by ring
    _ = ((U0 D x - 1) * (U0 D x - zeta0 D x) * (U0 D x - zeta0 D x ^ 2)) *
        ((U0 D x - -1) * (U0 D x - -zeta0 D x) * (U0 D x - -(zeta0 D x ^ 2))) := by
        rw [hplus, hminus]
    _ = _ := by ring

lemma isIntegral_mu6 (D x : ℕ) (j : Fin 6) : IsIntegral ℤ (mu6 D x j) := by
  fin_cases j
  · exact isIntegral_one
  · exact isIntegral_zeta0 D x
  · exact (isIntegral_zeta0 D x).pow 2
  · exact isIntegral_one.neg
  · exact (isIntegral_zeta0 D x).neg
  · exact ((isIntegral_zeta0 D x).pow 2).neg

lemma isIntegral_pivotLin6 (D x : ℕ) (j : Fin 6) : IsIntegral ℤ (pivotLin6 D x j) := by
  fin_cases j
  · exact ((isIntegral_zeta0 D x).pow 2).neg
  · exact isIntegral_one.neg
  · exact isIntegral_one.neg
  · exact isIntegral_zeta0 D x
  · exact isIntegral_one.neg
  · exact isIntegral_one.neg

/-- A prime `q` is good for `(D, x)` when `¬ q ∣ 6 * D` and `q ∣ M_val D x`. -/
def goodPrimeCond (D x q : ℕ) : Prop := ¬ q ∣ 6 * D ∧ q ∣ M_val D x

lemma gt_three_and_not_dvd_D_of_not_dvd_6D {D q : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ 6 * D) :
    3 < q ∧ ¬ q ∣ D := by
  have hne2 : q ≠ 2 := fun h => hnd (by rw [h]; exact ⟨3 * D, by ring⟩)
  have hne3 : q ≠ 3 := fun h => hnd (by rw [h]; exact ⟨2 * D, by ring⟩)
  have hndD : ¬ q ∣ D := fun h => hnd (dvd_mul_of_dvd_right h 6)
  have hq2 := hq.two_le
  have hne4 : q ≠ 4 := fun h => by subst h; exact absurd hq (by decide)
  exact ⟨by omega, hndD⟩

lemma abv_two_unit_of_gt_three {D : ℕ} (_hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)} (hp3 : 3 < v.resPrime.val) :
    v.abv (2 : E0 D x) = 1 :=
  abv_natCast_eq_one_of_not_dvd v fun h => by
    have hle : v.resPrime.val ≤ 2 := Nat.le_of_dvd (by decide) h; omega

lemma abv_three_unit_of_gt_three {D : ℕ} (_hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)} (hp3 : 3 < v.resPrime.val) :
    v.abv (3 : E0 D x) = 1 :=
  abv_natCast_eq_one_of_not_dvd v fun h => by
    have hle : v.resPrime.val ≤ 3 := Nat.le_of_dvd (by decide) h; omega

lemma abv_crossCoeff6_eq_one {D : ℕ} (hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)} (hp3 : 3 < v.resPrime.val) (j : Fin 6) :
    v.abv (crossCoeff6 D x j) = 1 := by
  have hz2 : zeta0 D x ^ 2 = -zeta0 D x - 1 := by linear_combination zeta0_sq_add D x
  have hζ : v.abv (zeta0 D x) = 1 := abv_zeta0_eq_one hD x v
  have h3 : v.abv (3 : E0 D x) = 1 := abv_three_unit_of_gt_three hD x hp3
  have h1z : v.abv (1 - zeta0 D x) = 1 := by
    have hmul : (1 - zeta0 D x) * (1 - zeta0 D x ^ 2) = 3 := by
      linear_combination -zeta0_sq_add D x + zeta0_cube D x
    have hle1 : v.abv (1 - zeta0 D x) ≤ 1 :=
      (FinPlace.isIntegral_iff _).mp (isIntegral_one.sub (isIntegral_zeta0 D x)) v
    have hle2 : v.abv (1 - zeta0 D x ^ 2) ≤ 1 :=
      (FinPlace.isIntegral_iff _).mp (isIntegral_one.sub ((isIntegral_zeta0 D x).pow 2)) v
    have hprod : v.abv (1 - zeta0 D x) * v.abv (1 - zeta0 D x ^ 2) = 1 := by
      rw [← map_mul, hmul, h3]
    nlinarith [v.abv.nonneg (1 - zeta0 D x), v.abv.nonneg (1 - zeta0 D x ^ 2)]
  have h1z2 : v.abv (1 - zeta0 D x ^ 2) = 1 := by
    have hmul : (1 - zeta0 D x) * (1 - zeta0 D x ^ 2) = 3 := by
      linear_combination -zeta0_sq_add D x + zeta0_cube D x
    have hprod : v.abv (1 - zeta0 D x) * v.abv (1 - zeta0 D x ^ 2) = 1 := by
      rw [← map_mul, hmul, h3]
    rwa [h1z, one_mul] at hprod
  have hzz2 : v.abv (zeta0 D x - zeta0 D x ^ 2) = 1 := by
    have heq : zeta0 D x - zeta0 D x ^ 2 = zeta0 D x * (1 - zeta0 D x) := by ring
    rw [heq, map_mul, hζ, h1z, one_mul]
  fin_cases j
  · simp [crossCoeff6]
  · simpa [crossCoeff6] using hζ
  · simp [crossCoeff6, hζ]
  · simpa [crossCoeff6] using hzz2
  · simpa [crossCoeff6] using h1z2
  · simp only [crossCoeff6]
    rw [show zeta0 D x - 1 = -(1 - zeta0 D x) by ring, v.abv.map_neg, h1z]

lemma abv_pivotConst6_eq_one {D : ℕ} (hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)} (hp3 : 3 < v.resPrime.val) (j : Fin 6) :
    v.abv (pivotConst6 D x j) = 1 := by
  have hζ := abv_zeta0_eq_one hD x v
  fin_cases j
  · simpa [pivotConst6, crossCoeff6] using abv_crossCoeff6_eq_one hD x hp3 ⟨3, by decide⟩
  · have h5 := abv_crossCoeff6_eq_one hD x hp3 ⟨5, by decide⟩
    simp only [pivotConst6, crossCoeff6] at h5 ⊢
    rw [show (1 : E0 D x) - zeta0 D x = -(zeta0 D x - 1) by ring, v.abv.map_neg, h5]
  · simpa [pivotConst6, crossCoeff6] using abv_crossCoeff6_eq_one hD x hp3 ⟨4, by decide⟩
  · simp [pivotConst6]
  · simp [pivotConst6, hζ]
  · simp [pivotConst6, hζ]

lemma abv_mu6_sub_eq_one {D : ℕ} (hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)} (hp3 : 3 < v.resPrime.val)
    {j₁ j₂ : Fin 6} (hne : j₁ ≠ j₂) :
    v.abv (mu6 D x j₁ - mu6 D x j₂) = 1 := by
  have hζ := abv_zeta0_eq_one hD x v
  have h2 := abv_two_unit_of_gt_three hD x hp3
  have h1z : v.abv (1 - zeta0 D x) = 1 := by
    have h := abv_crossCoeff6_eq_one hD x hp3 ⟨5, by decide⟩
    simp only [crossCoeff6] at h
    rw [show (1 : E0 D x) - zeta0 D x = -(zeta0 D x - 1) by ring, v.abv.map_neg, h]
  have h1z2 : v.abv (1 - zeta0 D x ^ 2) = 1 := by
    simpa [crossCoeff6] using abv_crossCoeff6_eq_one hD x hp3 ⟨4, by decide⟩
  have hzz2 : v.abv (zeta0 D x - zeta0 D x ^ 2) = 1 := by
    simpa [crossCoeff6] using abv_crossCoeff6_eq_one hD x hp3 ⟨3, by decide⟩
  have hmu1 : ∀ j : Fin 6, v.abv (mu6 D x j) = 1 := fun j => by
    fin_cases j <;> simp [mu6, hζ]
  have hz1 := zeta0_sq_add D x
  have h1pz : v.abv (1 + zeta0 D x) = 1 := by
    rw [show (1 : E0 D x) + zeta0 D x = -(zeta0 D x ^ 2) by linear_combination hz1,
      v.abv.map_neg, map_pow, hζ, one_pow]
  have h1pz2 : v.abv (1 + zeta0 D x ^ 2) = 1 := by
    rw [show (1 : E0 D x) + zeta0 D x ^ 2 = -zeta0 D x by linear_combination hz1,
      v.abv.map_neg, hζ]
  have hzpz2 : v.abv (zeta0 D x + zeta0 D x ^ 2) = 1 := by
    rw [show zeta0 D x + zeta0 D x ^ 2 = -(1 : E0 D x) by linear_combination hz1,
      v.abv.map_neg, map_one]
  fin_cases j₁ <;> fin_cases j₂
  all_goals first
    | exact absurd rfl hne
    | (simp only [mu6]
       first
         | exact h1z
         | exact h1z2
         | exact hzz2
         | (rw [show (1 : E0 D x) - -1 = 2 by ring]; exact h2)
         | (rw [show (1 : E0 D x) - -zeta0 D x = 1 + zeta0 D x by ring]; exact h1pz)
         | (rw [show (1 : E0 D x) - -(zeta0 D x ^ 2) = 1 + zeta0 D x ^ 2 by ring]; exact h1pz2)
         | (rw [show zeta0 D x - 1 = -(1 - zeta0 D x) by ring, v.abv.map_neg]; exact h1z)
         | (rw [show zeta0 D x - -1 = 1 + zeta0 D x by ring]; exact h1pz)
         | (rw [show zeta0 D x - -zeta0 D x = 2 * zeta0 D x by ring, map_mul, h2, hζ, one_mul])
         | (rw [show zeta0 D x - -(zeta0 D x ^ 2) = zeta0 D x + zeta0 D x ^ 2 by ring]; exact hzpz2)
         | (rw [show zeta0 D x ^ 2 - 1 = -(1 - zeta0 D x ^ 2) by ring, v.abv.map_neg]; exact h1z2)
         | (rw [show zeta0 D x ^ 2 - zeta0 D x = -(zeta0 D x - zeta0 D x ^ 2) by ring, v.abv.map_neg]; exact hzz2)
         | (rw [show zeta0 D x ^ 2 - -1 = 1 + zeta0 D x ^ 2 by ring]; exact h1pz2)
         | (rw [show zeta0 D x ^ 2 - -zeta0 D x = zeta0 D x + zeta0 D x ^ 2 by ring]; exact hzpz2)
         | (rw [show zeta0 D x ^ 2 - -(zeta0 D x ^ 2) = 2 * zeta0 D x ^ 2 by ring, map_mul, map_pow, h2, hζ, one_pow, mul_one])
         | (rw [show (-1 : E0 D x) - 1 = -2 by ring, v.abv.map_neg]; exact h2)
         | (rw [show (-1 : E0 D x) - zeta0 D x = -(1 + zeta0 D x) by ring, v.abv.map_neg]; exact h1pz)
         | (rw [show (-1 : E0 D x) - zeta0 D x ^ 2 = -(1 + zeta0 D x ^ 2) by ring, v.abv.map_neg]; exact h1pz2)
         | (rw [show (-1 : E0 D x) - -zeta0 D x = -(1 - zeta0 D x) by ring, v.abv.map_neg]; exact h1z)
         | (rw [show (-1 : E0 D x) - -(zeta0 D x ^ 2) = -(1 - zeta0 D x ^ 2) by ring, v.abv.map_neg]; exact h1z2)
         | (rw [show -zeta0 D x - 1 = -(1 + zeta0 D x) by ring, v.abv.map_neg]; exact h1pz)
         | (rw [show -zeta0 D x - zeta0 D x = -(2 * zeta0 D x) by ring, v.abv.map_neg, map_mul, h2, hζ, one_mul])
         | (rw [show -zeta0 D x - zeta0 D x ^ 2 = -(zeta0 D x + zeta0 D x ^ 2) by ring, v.abv.map_neg]; exact hzpz2)
         | (rw [show -zeta0 D x - -1 = 1 - zeta0 D x by ring]; exact h1z)
         | (rw [show -zeta0 D x - -(zeta0 D x ^ 2) = -(zeta0 D x - zeta0 D x ^ 2) by ring, v.abv.map_neg]; exact hzz2)
         | (rw [show -(zeta0 D x ^ 2) - 1 = -(1 + zeta0 D x ^ 2) by ring, v.abv.map_neg]; exact h1pz2)
         | (rw [show -(zeta0 D x ^ 2) - zeta0 D x = -(zeta0 D x + zeta0 D x ^ 2) by ring, v.abv.map_neg]; exact hzpz2)
         | (rw [show -(zeta0 D x ^ 2) - zeta0 D x ^ 2 = -(2 * zeta0 D x ^ 2) by ring, v.abv.map_neg, map_mul, map_pow, h2, hζ, one_pow, mul_one])
         | (rw [show -(zeta0 D x ^ 2) - -1 = 1 - zeta0 D x ^ 2 by ring]; exact h1z2)
         | (rw [show -(zeta0 D x ^ 2) - -zeta0 D x = zeta0 D x - zeta0 D x ^ 2 by ring]; exact hzz2))

/-- At every good place (`q ∤ 6 * D, q ∣ M`), there is a unique 6th root of unity `mu6 D x j`
with `v.abv (U0 - mu6 D x j) < 1`. -/
theorem exists_unique_mu6_contact {D : ℕ} (hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)}
    (hgood : goodPrimeCond D x v.resPrime.val) :
    ∃! j : Fin 6, v.abv (U0 D x - mu6 D x j) < 1 := by
  obtain ⟨hp3, hndD⟩ := gt_three_and_not_dvd_D_of_not_dvd_6D v.resPrime.property hgood.1
  have hprod_lt : v.abv (∏ j : Fin 6, (U0 D x - mu6 D x j)) < 1 := by
    rw [← U0_six_sub_one_eq_prod, U0_six_sub_one hD x, map_div₀, map_mul, map_mul,
      v.abv.map_neg, abv_two_unit_of_gt_three hD x hp3, one_mul,
      abv_delta0_eq_one_of_not_dvd hD x hndD, mul_one,
      abv_sD0_eq_one_of_not_dvd hD x hndD, div_one, abv_sM0 hD]
    have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
    have hpos_val : 0 < padicValNat v.resPrime.val (M_val D x) :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_padicValNat_of_dvd (M_val_ne_zero hD x) hgood.2)
    have hp1 : (1 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.one_lt
    have hexp_neg : -((padicValNat v.resPrime.val (M_val D x) : ℝ) / 2) < 0 := by
      have : (0 : ℝ) < (padicValNat v.resPrime.val (M_val D x) : ℝ) := by exact_mod_cast hpos_val
      linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hexp_neg
  have hex : ∃ j : Fin 6, v.abv (U0 D x - mu6 D x j) < 1 := by
    by_contra hall; push Not at hall
    have hge : 1 ≤ ∏ j : Fin 6, v.abv (U0 D x - mu6 D x j) := by
      rw [Fin.prod_univ_six]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (hall 0) (hall 1)) (hall 2)) (hall 3)) (hall 4)) (hall 5)
    rw [map_prod] at hprod_lt; linarith
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨j₀, hj₀, fun j hj => ?_⟩
  by_contra hne
  have hdiff : mu6 D x j - mu6 D x j₀ = (U0 D x - mu6 D x j₀) - (U0 D x - mu6 D x j) := by ring
  have h1 := abv_mu6_sub_eq_one hD x hp3 hne
  rw [hdiff, sub_eq_add_neg] at h1
  have hlt : v.abv ((U0 D x - mu6 D x j₀) + -(U0 D x - mu6 D x j)) < 1 :=
    (v.isNonarchimedean _ _).trans_lt (max_lt hj₀ (by rwa [v.abv.map_neg]))
  linarith

lemma abv_U0_sub_mu6_eq_sM0 {D : ℕ} (hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)}
    (hnd6D : ¬ v.resPrime.val ∣ 6 * D) {j : Fin 6} (hj : v.abv (U0 D x - mu6 D x j) < 1) :
    v.abv (U0 D x - mu6 D x j) = v.abv (sM0 D x) := by
  obtain ⟨hp3, hndD⟩ := gt_three_and_not_dvd_D_of_not_dvd_6D v.resPrime.property hnd6D
  have hU1 : v.abv (U0 D x) = 1 := abv_U0_eq_one_of_not_dvd hD x hndD
  have hother : ∀ j' : Fin 6, j' ≠ j → v.abv (U0 D x - mu6 D x j') = 1 := fun j' hne => by
    have hle : v.abv (U0 D x - mu6 D x j') ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (v.isNonarchimedean _ _).trans (max_le hU1.le ?_)
      rw [v.abv.map_neg]
      exact (FinPlace.isIntegral_iff _).mp (isIntegral_mu6 D x j') v
    have hge : 1 ≤ v.abv (U0 D x - mu6 D x j') := by
      have hdiff : mu6 D x j - mu6 D x j' = (U0 D x - mu6 D x j') - (U0 D x - mu6 D x j) := by ring
      have h1 := abv_mu6_sub_eq_one hD x hp3 hne.symm
      rw [hdiff, sub_eq_add_neg] at h1
      have htri := v.isNonarchimedean (U0 D x - mu6 D x j') (-(U0 D x - mu6 D x j))
      rw [v.abv.map_neg, h1] at htri
      rcases le_max_iff.mp htri with hok | hbad
      · exact hok
      · linarith
    exact le_antisymm hle hge
  have hprod : v.abv (∏ j' : Fin 6, (U0 D x - mu6 D x j')) = v.abv (U0 D x - mu6 D x j) := by
    rw [map_prod, Finset.prod_eq_single j (fun j' _ hne => hother j' hne) (by simp)]
  rw [← U0_six_sub_one_eq_prod, U0_six_sub_one hD x, map_div₀, map_mul, map_mul,
    v.abv.map_neg, abv_two_unit_of_gt_three hD x hp3, one_mul,
    abv_delta0_eq_one_of_not_dvd hD x hndD, mul_one,
    abv_sD0_eq_one_of_not_dvd hD x hndD, div_one] at hprod
  exact hprod.symm

lemma flagSix_contact_at_place {D : ℕ} (hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)}
    (hnd6D : ¬ v.resPrime.val ∣ 6 * D) {j : Fin 6} (hj : v.abv (U0 D x - mu6 D x j) < 1) :
    v.abv ((flagSix j).pivot (markP D x)) = 1 ∧
    v.abv ((flagSix j).cross (markP D x)) = v.abv (sM0 D x) ∧
    v.abv ((flagSix j).slope (markP D x)) = v.abv (sM0 D x) := by
  obtain ⟨hp3, _⟩ := gt_three_and_not_dvd_D_of_not_dvd_6D v.resPrime.property hnd6D
  have hU := abv_U0_sub_mu6_eq_sM0 hD x hnd6D hj
  have hcross : v.abv ((flagSix j).cross (markP D x)) = v.abv (sM0 D x) := by
    rw [flagSix_cross_markP, map_mul, abv_crossCoeff6_eq_one hD x hp3 j, one_mul, hU]
  have hpivot : v.abv ((flagSix j).pivot (markP D x)) = 1 := by
    rw [flagSix_pivot_markP]
    have hconst := abv_pivotConst6_eq_one hD x hp3 j
    have hlin_le : v.abv (pivotLin6 D x j) ≤ 1 :=
      (FinPlace.isIntegral_iff _).mp (isIntegral_pivotLin6 D x j) v
    have hlt : v.abv (pivotLin6 D x j * (U0 D x - mu6 D x j)) < 1 := by
      rw [map_mul]
      calc v.abv (pivotLin6 D x j) * v.abv (U0 D x - mu6 D x j)
          ≤ 1 * v.abv (U0 D x - mu6 D x j) := mul_le_mul_of_nonneg_right hlin_le (v.abv.nonneg _)
        _ < 1 := by simpa using hj
    apply le_antisymm
    · exact (v.isNonarchimedean _ _).trans (max_le hconst.le hlt.le)
    · have hback : pivotConst6 D x j = (pivotConst6 D x j + pivotLin6 D x j * (U0 D x - mu6 D x j)) -
          pivotLin6 D x j * (U0 D x - mu6 D x j) := by ring
      have htri := v.isNonarchimedean (pivotConst6 D x j + pivotLin6 D x j * (U0 D x - mu6 D x j))
        (-(pivotLin6 D x j * (U0 D x - mu6 D x j)))
      rw [← sub_eq_add_neg, ← hback, hconst, v.abv.map_neg] at htri
      rcases le_max_iff.mp htri with hok | hbad
      · exact hok
      · linarith
  refine ⟨hpivot, hcross, ?_⟩
  rw [UnimodFlag.slope, map_div₀, hcross, hpivot, div_one]

/-- Class characterization at `v ∣ q` (`q ∤ 6 * D, q ∣ M`):
`j.val < 3 ↔ v.abv (i0 * sD0 + x) < 1` and `3 ≤ j.val ↔ v.abv (i0 * sD0 - x) < 1`. -/
lemma mu6_class_iff {D : ℕ} (hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)}
    (hnd6D : ¬ v.resPrime.val ∣ 6 * D) {j : Fin 6} (hj : v.abv (U0 D x - mu6 D x j) < 1) :
    (j.val < 3 ↔ v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1) ∧
    (3 ≤ j.val ↔ v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1) := by
  obtain ⟨hp3, hndD⟩ := gt_three_and_not_dvd_D_of_not_dvd_6D v.resPrime.property hnd6D
  have hi_abv := abv_i0_eq_one hD x v
  have hsD_abv := abv_sD0_eq_one_of_not_dvd hD x hndD
  have hU_abv := abv_U0_eq_one_of_not_dvd hD x hndD
  have hsM_lt : v.abv (sM0 D x) < 1 := by rw [← abv_U0_sub_mu6_eq_sM0 hD x hnd6D hj]; exact hj
  have hU3_lt : v.abv (U0 D x ^ 3 - mu6 D x j ^ 3) < 1 := by
    have hfac : U0 D x ^ 3 - mu6 D x j ^ 3 = (U0 D x - mu6 D x j) *
        (U0 D x ^ 2 + U0 D x * mu6 D x j + mu6 D x j ^ 2) := by ring
    have hmu_le : v.abv (mu6 D x j) ≤ 1 := (FinPlace.isIntegral_iff _).mp (isIntegral_mu6 D x j) v
    have hq_le : v.abv (U0 D x ^ 2 + U0 D x * mu6 D x j + mu6 D x j ^ 2) ≤ 1 := by
      refine (v.isNonarchimedean _ _).trans (max_le ?_ (by rw [map_pow]; exact pow_le_one₀ (v.abv.nonneg _) hmu_le))
      refine (v.isNonarchimedean _ _).trans (max_le (by rw [map_pow, hU_abv, one_pow]) ?_)
      rw [map_mul, hU_abv, one_mul]; exact hmu_le
    rw [hfac, map_mul]
    calc v.abv (U0 D x - mu6 D x j) * v.abv (U0 D x ^ 2 + U0 D x * mu6 D x j + mu6 D x j ^ 2)
        ≤ v.abv (U0 D x - mu6 D x j) * 1 := mul_le_mul_of_nonneg_left hq_le (v.abv.nonneg _)
      _ < 1 := by simpa using hj
  have hnot_both : ¬ (v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1 ∧
      v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1) := by
    rintro ⟨h1, h2⟩
    have hsum : (i0 D x * sD0 D x + (x : E0 D x)) + (i0 D x * sD0 D x - (x : E0 D x)) =
        2 * i0 D x * sD0 D x := by ring
    have hlt := (v.isNonarchimedean _ _).trans_lt (max_lt h1 h2)
    rw [hsum, map_mul, map_mul, abv_two_unit_of_gt_three hD x hp3, hi_abv, hsD_abv, one_mul,
      one_mul] at hlt
    exact lt_irrefl 1 hlt
  have hix_lt : v.abv (i0 D x * (x : E0 D x) - sD0 D x * mu6 D x j ^ 3) < 1 := by
    have hsD_ne := sD0_ne_zero hD x
    have heq : i0 D x * (x : E0 D x) - sD0 D x * mu6 D x j ^ 3 =
        sD0 D x * (U0 D x ^ 3 - mu6 D x j ^ 3) - i0 D x * sM0 D x := by
      rw [U0_cube hD x, delta0]; field_simp [hsD_ne]; ring
    rw [heq, sub_eq_add_neg]
    refine (v.isNonarchimedean _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, hsD_abv, one_mul]; exact hU3_lt
    · rw [v.abv.map_neg, map_mul, hi_abv, one_mul]; exact hsM_lt
  have hshort_imp : j.val < 3 → v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1 := fun hlt => by
    rw [mu6_cube_short D x hlt, mul_one] at hix_lt
    have hmul : i0 D x * (i0 D x * sD0 D x + (x : E0 D x)) =
        i0 D x * (x : E0 D x) - sD0 D x := by linear_combination sD0 D x * i0_sq D x
    have h := congrArg v.abv hmul
    rw [map_mul, hi_abv, one_mul] at h
    rwa [h]
  have hlong_imp : 3 ≤ j.val → v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1 := fun hge => by
    rw [mu6_cube_long D x hge, mul_neg_one] at hix_lt
    have hmul : -i0 D x * (i0 D x * sD0 D x - (x : E0 D x)) =
        i0 D x * (x : E0 D x) - -(sD0 D x) := by linear_combination -sD0 D x * i0_sq D x
    have h := congrArg v.abv hmul
    rw [map_mul, v.abv.map_neg, hi_abv, one_mul] at h
    rwa [h]
  constructor
  · refine ⟨hshort_imp, fun hadd => ?_⟩
    by_contra hnot; exact hnot_both ⟨hadd, hlong_imp (by omega)⟩
  · refine ⟨hlong_imp, fun hsub => ?_⟩
    by_contra hnot; exact hnot_both ⟨hshort_imp (by omega), hsub⟩

/-- At every good prime `q ∤ 6 * D` dividing `M_val D x`, the two `ℚ(i√D)`-classes
`v.abv (i0 * sD0 + x) < 1` and `v.abv (i0 * sD0 - x) < 1` each carry total weight `1 / 2`. -/
theorem sum_weight_classes_eq_half {D : ℕ} (hD : 0 < D) (x q : ℕ) [Fact q.Prime]
    (hgood : goodPrimeCond D x q) :
      (∑ v ∈ (pPlaces (E0 D x) q).filter (fun v => v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1),
        v.place.weight) = 1 / 2 ∧
    (∑ v ∈ (pPlaces (E0 D x) q).filter (fun v => v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1),
        v.place.weight) = 1 / 2 := by
  obtain ⟨hq3, hndD⟩ := gt_three_and_not_dvd_D_of_not_dvd_6D (Fact.out : q.Prime) hgood.1
  let Splus := (pPlaces (E0 D x) q).filter (fun v => v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1)
  let Sminus := (pPlaces (E0 D x) q).filter (fun v => v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1)
  have hdisj : Disjoint Splus Sminus := by
    rw [Finset.disjoint_filter]
    intro v hv h1 h2
    have hv3 : 3 < v.resPrime.val := by rw [mem_pPlaces.mp hv]; exact hq3
    have hvndD : ¬ v.resPrime.val ∣ D := by rw [mem_pPlaces.mp hv]; exact hndD
    have hsum : (i0 D x * sD0 D x + (x : E0 D x)) + (i0 D x * sD0 D x - (x : E0 D x)) =
        2 * i0 D x * sD0 D x := by ring
    have hlt := (v.isNonarchimedean _ _).trans_lt (max_lt h1 h2)
    rw [hsum, map_mul, map_mul, abv_two_unit_of_gt_three hD x hv3, abv_i0_eq_one hD x v,
      abv_sD0_eq_one_of_not_dvd hD x hvndD, one_mul, one_mul] at hlt
    exact lt_irrefl 1 hlt
  have hunion : Splus ∪ Sminus = pPlaces (E0 D x) q := by
    ext v
    simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have hvq : v.resPrime.val = q := mem_pPlaces.mp hv
      have hmul : (i0 D x * sD0 D x + (x : E0 D x)) * (i0 D x * sD0 D x - (x : E0 D x)) =
          -(M_val D x : E0 D x) := by
        unfold M_val; push_cast
        linear_combination (sD0 D x ^ 2) * i0_sq D x - sD0_sq D x
      have hprod_lt : v.abv (i0 D x * sD0 D x + (x : E0 D x)) *
          v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1 := by
        rw [← map_mul, hmul, v.abv.map_neg, abv_natCast_eq_padicVal v (M_val_ne_zero hD x), hvq]
        have hpos : 0 < padicValNat q (M_val D x) :=
          Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_padicValNat_of_dvd (M_val_ne_zero hD x) hgood.2)
        have hq1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
        rw [zpow_neg, zpow_natCast]
        exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 hpos.ne')
      by_cases h1 : v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1
      · exact Or.inl ⟨hv, h1⟩
      · push Not at h1
        refine Or.inr ⟨hv, ?_⟩
        by_contra h2; push Not at h2
        have := one_le_mul_of_one_le_of_one_le h1 h2
        linarith
  have hsum_eq1 : (∑ v ∈ Splus, v.place.weight) + (∑ v ∈ Sminus, v.place.weight) = 1 := by
    rw [← Finset.sum_union hdisj, hunion, sum_weight_pPlaces]
  have htau_eq : (∑ v ∈ Splus, v.place.weight) = ∑ v ∈ Sminus, v.place.weight := by
    let τ := conjAut D x
    have habv_comap : ∀ (v : FinPlace (E0 D x)) (y : E0 D x),
        (v.comap τ.toRingHom).abv y = v.abv (τ y) := fun v y =>
      Place.abv_comap τ.toRingHom v.place y
    have hcomap_invol : ∀ v : FinPlace (E0 D x),
        (v.comap τ.toRingHom).comap τ.toRingHom = v := fun v => by
      apply Place.fin_injective; apply Place.ext; intro y
      change ((v.comap τ.toRingHom).comap τ.toRingHom).abv y = v.abv y
      rw [habv_comap, habv_comap]
      change v.abv ((τ * τ) y) = v.abv y
      rw [conjAut_invol]; rfl
    refine Finset.sum_nbij (fun v => v.comap τ.toRingHom) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Splus, Sminus, Finset.mem_filter, mem_pPlaces] at hv ⊢
      refine ⟨by simpa using hv.1, ?_⟩
      rw [habv_comap, map_sub, map_mul, conjAut_i0, conjAut_sD0, map_natCast,
        show -i0 D x * sD0 D x - (x : E0 D x) = -(i0 D x * sD0 D x + (x : E0 D x)) by ring,
        v.abv.map_neg]
      exact hv.2
    · intro v₁ _ v₂ _ heq
      have h := congrArg (fun u : FinPlace (E0 D x) => u.comap τ.toRingHom) heq
      rwa [hcomap_invol, hcomap_invol] at h
    · intro w hw
      refine ⟨w.comap τ.toRingHom, ?_, hcomap_invol w⟩
      simp only [Finset.mem_coe, Splus, Sminus, Finset.mem_filter, mem_pPlaces] at hw ⊢
      refine ⟨by simpa using hw.1, ?_⟩
      rw [habv_comap, map_add, map_mul, conjAut_i0, conjAut_sD0, map_natCast,
        show -i0 D x * sD0 D x + (x : E0 D x) = -(i0 D x * sD0 D x - (x : E0 D x)) by ring,
        w.abv.map_neg]
      exact hw.2
    · intro v _
      exact (weight_comap_aut τ v).symm
  exact ⟨by linarith, by linarith⟩

/-! ### Complete Local Assignment (`placeFlag`, `placeC`, `placeWeight`, `placeD`) -/

def placeMuIdx {D : ℕ} (hD : 0 < D) (x : ℕ) {v : FinPlace (E0 D x)}
    (hgood : goodPrimeCond D x v.resPrime.val) : Fin 6 :=
  (exists_unique_mu6_contact hD x hgood).choose

lemma placeMuIdx_spec {D : ℕ} (hD : 0 < D) (x : ℕ) {v : FinPlace (E0 D x)}
    (hgood : goodPrimeCond D x v.resPrime.val) :
    v.abv (U0 D x - mu6 D x (placeMuIdx hD x hgood)) < 1 :=
  (exists_unique_mu6_contact hD x hgood).choose_spec.1

def placeFlag {D : ℕ} (hD : 0 < D) (x : ℕ) (v : FinPlace (E0 D x)) :
    UnimodFlag :=
  if h : goodPrimeCond D x v.resPrime.val then
    flagSix (placeMuIdx hD x h)
  else if v.abv (markP D x 1) ≤ v.abv (markP D x 0) then
    coordFlag0
  else
    coordFlag1

def placeC {D : ℕ} (_hD : 0 < D) (x : ℕ) (v : FinPlace (E0 D x)) : ℝ :=
  if goodPrimeCond D x v.resPrime.val then
    ((padicValNat v.resPrime.val (M_val D x) : ℝ) / 2) * Real.log v.resPrime.val
  else 0

def placeWeight {D : ℕ} (_hD : 0 < D) (x p₀ : ℕ)
    (v : FinPlace (E0 D x)) : ℝ :=
  if goodPrimeCond D x v.resPrime.val then
    let c := ((padicValNat v.resPrime.val (M_val D x) : ℝ) / 2) * Real.log v.resPrime.val
    if v.resPrime.val = p₀ then
      if v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1 then c else (3 / 4 : ℝ) * c
    else
      if v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1 then (3 / 2 : ℝ) * c else 0
  else 0

/-- Local Fontaine derivative lower bound `d_v`:
- good prime `q = p₀`: `c_{p₀} - log p₀`;
- good prime `q ≠ p₀`: `-c_q`;
- bad prime `q ∣ 6 * D`: `-(4 + ord_q(D) / 3 + ord_q(M) / 2) * log q`;
- unramified (`q ∤ 6 * D`, `q ∤ M`): `0`. -/
def placeD {D : ℕ} (_hD : 0 < D) (x p₀ : ℕ)
    (v : FinPlace (E0 D x)) : ℝ :=
  if goodPrimeCond D x v.resPrime.val then
    let c := ((padicValNat v.resPrime.val (M_val D x) : ℝ) / 2) * Real.log v.resPrime.val
    if v.resPrime.val = p₀ then c - Real.log (p₀ : ℝ) else -c
  else if v.resPrime.val ∣ 6 * D then
    -(4 + (padicValNat v.resPrime.val D : ℝ) / 3 +
      (padicValNat v.resPrime.val (M_val D x) : ℝ) / 2) * Real.log v.resPrime.val
  else 0

lemma placeC_nonneg {D : ℕ} (hD : 0 < D) (x : ℕ) (v : FinPlace (E0 D x)) :
    0 ≤ placeC hD x v := by
  unfold placeC
  split_ifs
  · have hlog : 0 ≤ Real.log v.resPrime.val :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
    positivity
  · exact le_rfl

lemma placeWeight_nonneg {D : ℕ} (hD : 0 < D) (x p₀ : ℕ)
    (v : FinPlace (E0 D x)) : 0 ≤ placeWeight hD x p₀ v := by
  unfold placeWeight
  split_ifs
  all_goals
    have hlog : 0 ≤ Real.log v.resPrime.val :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
    positivity

lemma placeWeight_le_three_halves_placeC {D : ℕ} (hD : 0 < D) (x p₀ : ℕ)
    (v : FinPlace (E0 D x)) :
    placeWeight hD x p₀ v ≤ (3 / 2 : ℝ) * placeC hD x v := by
  unfold placeWeight placeC
  have hc : 0 ≤ ((padicValNat v.resPrime.val (M_val D x) : ℝ) / 2) * Real.log v.resPrime.val := by
    have hlog : 0 ≤ Real.log v.resPrime.val :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
    positivity
  split_ifs <;> linarith

theorem placeSlope_integral_and_contact {D : ℕ} (hD : 0 < D) (x : ℕ)
    (v : FinPlace (E0 D x)) :
    (placeFlag hD x v).pivot (markP D x) ≠ 0 ∧
    v.abv ((placeFlag hD x v).slope (markP D x)) ≤ 1 ∧
    ((placeFlag hD x v).slope (markP D x) = 0 ∨
      placeC hD x v ≤ -Real.log (v.abv ((placeFlag hD x v).slope (markP D x)))) := by
  unfold placeFlag placeC
  by_cases h : goodPrimeCond D x v.resPrime.val
  · rw [dite_eq_left h, ite_eq_left h]
    have hspec := placeMuIdx_spec hD x h
    obtain ⟨hpiv, _, hslope⟩ := flagSix_contact_at_place hD x h.1 hspec
    have hpiv_ne : (flagSix (placeMuIdx hD x h)).pivot (markP D x) ≠ 0 :=
      fun h0 => by rw [h0, map_zero] at hpiv; norm_num at hpiv
    have hslope_le : v.abv ((flagSix (placeMuIdx hD x h)).slope (markP D x)) ≤ 1 := by
      rw [hslope, ← abv_U0_sub_mu6_eq_sM0 hD x h.1 hspec]; exact hspec.le
    refine ⟨hpiv_ne, hslope_le, Or.inr ?_⟩
    rw [hslope, abv_sM0 hD, Real.log_rpow (by exact_mod_cast v.resPrime.property.pos)]
    linarith
  · rw [dite_eq_right h, ite_eq_right h]
    have hmax_pos : 0 < max (v.abv (markP D x 0)) (v.abv (markP D x 1)) :=
      max_abv_pos_of_ne_zero v (markP_ne_zero D x)
    by_cases hle : v.abv (markP D x 1) ≤ v.abv (markP D x 0)
    · rw [ite_eq_left hle]
      have h0pos : 0 < v.abv (markP D x 0) := by rwa [max_eq_left hle] at hmax_pos
      have h0ne : markP D x 0 ≠ 0 := fun h0 => by rw [h0, map_zero] at h0pos; exact lt_irrefl 0 h0pos
      have hpiv : coordFlag0.pivot (markP D x) = markP D x 0 := by simp [coordFlag0, UnimodFlag.pivot]
      have hcross : coordFlag0.cross (markP D x) = markP D x 1 := by simp [coordFlag0, UnimodFlag.cross]
      have hsl : v.abv (coordFlag0.slope (markP D x)) ≤ 1 := by
        rw [UnimodFlag.slope, hcross, hpiv, map_div₀, div_le_one h0pos]; exact hle
      refine ⟨hpiv ▸ h0ne, hsl, ?_⟩
      by_cases hs0 : coordFlag0.slope (markP D x) = 0
      · exact Or.inl hs0
      · exact Or.inr (neg_nonneg.mpr (Real.log_nonpos (v.abv.pos hs0).le hsl))
    · rw [ite_eq_right hle]
      have hlt : v.abv (markP D x 0) < v.abv (markP D x 1) := not_le.mp hle
      have h1pos : 0 < v.abv (markP D x 1) := by rwa [max_eq_right hlt.le] at hmax_pos
      have h1ne : markP D x 1 ≠ 0 := fun h1 => by rw [h1, map_zero] at h1pos; exact lt_irrefl 0 h1pos
      have hpiv : coordFlag1.pivot (markP D x) = markP D x 1 := by simp [coordFlag1, UnimodFlag.pivot]
      have hcross : coordFlag1.cross (markP D x) = -markP D x 0 := by simp [coordFlag1, UnimodFlag.cross]
      have hsl : v.abv (coordFlag1.slope (markP D x)) ≤ 1 := by
        rw [UnimodFlag.slope, hcross, hpiv, map_div₀, v.abv.map_neg, div_le_one h1pos]; exact hlt.le
      refine ⟨hpiv ▸ h1ne, hsl, ?_⟩
      by_cases hs0 : coordFlag1.slope (markP D x) = 0
      · exact Or.inl hs0
      · exact Or.inr (neg_nonneg.mpr (Real.log_nonpos (v.abv.pos hs0).le hsl))

/-! ## Section 4 · Local Fontaine Derivative Bounds (`placeD_le_val_D`) at ALL Primes -/

section LocalDerivativeBounds

open OAI.NumberTheory.Transcendence.Arith.Local

variable {p : Nat.Primes} (F : Fontaine p)

private lemma norm_D_sum_sub_le_of_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ_[p])
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) :
    ‖F.D (∑ i ∈ s, f i) - ∑ i ∈ s, F.D (f i)‖ ≤ R := by
  induction s using Finset.induction_on with
  | empty => simp [hR]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum_le : ‖∑ i ∈ s', f i‖ ≤ R :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
    have hadd := F.D_add (f a) (∑ i ∈ s', f i)
    have hsplit : F.D (f a + ∑ i ∈ s', f i) - (F.D (f a) + ∑ i ∈ s', F.D (f i)) =
        (F.D (f a + ∑ i ∈ s', f i) - F.D (f a) - F.D (∑ i ∈ s', f i)) +
        (F.D (∑ i ∈ s', f i) - ∑ i ∈ s', F.D (f i)) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hadd.trans (max_le (hf a (Finset.mem_insert_self a s')) hsum_le)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private lemma norm_D_add_le {a b : ℂ_[p]} {B : ℝ}
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hDa : ‖F.D a‖ ≤ B) (hDb : ‖F.D b‖ ≤ B) :
    ‖F.D (a + b)‖ ≤ B := by
  have h1 := F.D_add a b
  have hrew : F.D (a + b) = (F.D (a + b) - F.D a - F.D b) + (F.D a + F.D b) := by ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact h1.trans (max_le ha hb)
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDa hDb)

private lemma norm_D_neg_le {a : ℂ_[p]} {B : ℝ} (ha : ‖a‖ ≤ B) (hDa : ‖F.D a‖ ≤ B) :
    ‖F.D (-a)‖ ≤ B := by
  have h1 := TwoBand.Height.norm_D_neg_add_le F a
  have hrew : F.D (-a) = (F.D (-a) + F.D a) + (-F.D a) := by ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans ha) ?_)
  rwa [norm_neg]

private lemma norm_D_sub_le_bound {a b : ℂ_[p]} {B : ℝ}
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hDa : ‖F.D a‖ ≤ B) (hDb : ‖F.D b‖ ≤ B) :
    ‖F.D (a - b)‖ ≤ B := by
  rw [sub_eq_add_neg]
  exact norm_D_add_le F ha (by rwa [norm_neg]) hDa (norm_D_neg_le F hb hDb)

private lemma norm_D_mul_le_bound {a b : ℂ_[p]} {B : ℝ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hB : 1 ≤ B) (hDa : ‖F.D a‖ ≤ B) (hDb : ‖F.D b‖ ≤ B) :
    ‖F.D (a * b)‖ ≤ B := by
  have h1 := F.D_mul a b
  have hrew : F.D (a * b) = (F.D (a * b) - a * F.D b - b * F.D a) + (a * F.D b + b * F.D a) := by
    ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact h1.trans (((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb).trans hB)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hDb
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hDa

private lemma norm_D_mul_sharp {a b : ℂ_[p]} {C : ℝ}
    (ha : ‖a‖ ≤ 1) (hDa : ‖F.D a‖ ≤ 1) (hb : ‖b‖ ≤ C) (hDb : ‖F.D b‖ ≤ C) :
    ‖F.D (a * b)‖ ≤ C := by
  have h1 := F.D_mul a b
  have hrew : F.D (a * b) = (F.D (a * b) - a * F.D b - b * F.D a) + (a * F.D b + b * F.D a) := by
    ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hDb
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hDa).trans hb

include F in
private lemma norm_intCast_le_one (z : ℤ) : ‖(z : ℂ_[p])‖ ≤ 1 := by
  cases z with
  | ofNat n => simpa using TwoBand.Height.norm_natCast_le_one F n
  | negSucc n =>
    rw [Int.cast_negSucc, norm_neg]
    simpa [Nat.cast_add, Nat.cast_one] using TwoBand.Height.norm_natCast_le_one F (n + 1)

private lemma norm_D_prime_pow_le {j : ℕ} (hj : 1 ≤ j) :
    ‖F.D ((p.val : ℂ_[p]) ^ j)‖ ≤ (p.val : ℝ) * ‖(p.val : ℂ_[p]) ^ j‖ := by
  have hpow := TwoBand.Height.norm_D_pow_sub_le F j (p.val : ℂ_[p])
  rw [TwoBand.Height.D_p_eq_one F, mul_one] at hpow
  have hrew : F.D ((p.val : ℂ_[p]) ^ j) =
      (F.D ((p.val : ℂ_[p]) ^ j) - (j : ℂ_[p]) * (p.val : ℂ_[p]) ^ (j - 1)) +
      (j : ℂ_[p]) * (p.val : ℂ_[p]) ^ (j - 1) := by ring
  rw [hrew]
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
    OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
  have hshift : ‖(p.val : ℂ_[p])‖ ^ (j - 1) = (p.val : ℝ) * ‖(p.val : ℂ_[p]) ^ j‖ := by
    rw [norm_pow, hnorm_p]
    have hj_eq : j = (j - 1) + 1 := by omega
    conv_rhs => rw [hj_eq, pow_succ]
    field_simp [hp_pos.ne']
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine hpow.trans ?_; rw [norm_pow]
    nlinarith [pow_nonneg (norm_nonneg (p.val : ℂ_[p])) j]
  · rw [norm_mul, norm_pow, hshift]
    exact mul_le_of_le_one_left (by positivity) (TwoBand.Height.norm_natCast_le_one F j)

private lemma norm_D_natCast_dvd_le {m : ℕ} (hm0 : m ≠ 0) (hdvd : p.val ∣ m) :
    ‖F.D (m : ℂ_[p])‖ ≤ (p.val : ℝ) * ‖(m : ℂ_[p])‖ := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  set j := padicValNat p.val m
  have hj1 : 1 ≤ j := one_le_padicValNat_of_dvd hm0 hdvd
  set m₀ := m / p.val ^ j
  have hfac : p.val ^ j * m₀ = m := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hm₀_ndvd : ¬ p.val ∣ m₀ := by
    intro ⟨t, ht⟩
    have hpow : p.val ^ (j + 1) ∣ m := ⟨t, by
      calc m = p.val ^ j * m₀ := hfac.symm
        _ = p.val ^ j * (p.val * t) := by rw [ht]
        _ = p.val ^ (j + 1) * t := by rw [pow_succ]; ring⟩
    have hle := (padicValNat_dvd_iff_le hm0).mp hpow
    omega
  have hm₀_norm : ‖(m₀ : ℂ_[p])‖ = 1 := by
    apply le_antisymm (TwoBand.Height.norm_natCast_le_one F m₀)
    have hcop : Nat.Coprime p.val m₀ := p.prop.coprime_iff_not_dvd.mpr hm₀_ndvd
    have hbez : (1 : ℤ) = (p.val : ℤ) * Nat.gcdA p.val m₀ + (m₀ : ℤ) * Nat.gcdB p.val m₀ := by
      simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab p.val m₀
    have hbezC : (1 : ℂ_[p]) = (p.val : ℂ_[p]) * (Nat.gcdA p.val m₀ : ℂ_[p]) +
        (m₀ : ℂ_[p]) * (Nat.gcdB p.val m₀ : ℂ_[p]) := by exact_mod_cast hbez
    have h1_le : (1 : ℝ) ≤ max ‖(p.val : ℂ_[p]) * (Nat.gcdA p.val m₀ : ℂ_[p])‖
        ‖(m₀ : ℂ_[p]) * (Nat.gcdB p.val m₀ : ℂ_[p])‖ := by
      have htri := IsUltrametricDist.norm_add_le_max
        ((p.val : ℂ_[p]) * (Nat.gcdA p.val m₀ : ℂ_[p]))
        ((m₀ : ℂ_[p]) * (Nat.gcdB p.val m₀ : ℂ_[p]))
      rwa [← hbezC, norm_one] at htri
    have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
      OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
    have hp_lt1 : ‖(p.val : ℂ_[p]) * (Nat.gcdA p.val m₀ : ℂ_[p])‖ < 1 := by
      rw [norm_mul, hnorm_p]
      have hinv_lt : (p.val : ℝ)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; exact_mod_cast p.prop.one_lt
      calc (p.val : ℝ)⁻¹ * ‖(Nat.gcdA p.val m₀ : ℂ_[p])‖
          ≤ (p.val : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (norm_intCast_le_one F _) (by positivity)
        _ < 1 := by linarith
    have hm₀_mul : (1 : ℝ) ≤ ‖(m₀ : ℂ_[p]) * (Nat.gcdB p.val m₀ : ℂ_[p])‖ := by
      rcases le_max_iff.mp h1_le with hbad | hok
      · exfalso; linarith
      · exact hok
    rw [norm_mul] at hm₀_mul
    calc (1 : ℝ) ≤ ‖(m₀ : ℂ_[p])‖ * ‖(Nat.gcdB p.val m₀ : ℂ_[p])‖ := hm₀_mul
      _ ≤ ‖(m₀ : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (norm_intCast_le_one F _) (norm_nonneg _)
      _ = ‖(m₀ : ℂ_[p])‖ := mul_one _
  have hcast : (m : ℂ_[p]) = (m₀ : ℂ_[p]) * (p.val : ℂ_[p]) ^ j := by
    rw [← hfac]; push_cast; ring
  rw [hcast]
  have hnorm_eq : ‖(m₀ : ℂ_[p]) * (p.val : ℂ_[p]) ^ j‖ = ‖(p.val : ℂ_[p]) ^ j‖ := by
    rw [norm_mul, hm₀_norm, one_mul]
  rw [hnorm_eq]
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  exact norm_D_mul_sharp F hm₀_norm.le (TwoBand.Height.norm_D_natCast_le_one F m₀)
    (by nlinarith [norm_nonneg ((p.val : ℂ_[p]) ^ j)]) (norm_D_prime_pow_le F hj1)

private lemma norm_two_mul_D_i0_le_one {D x : ℕ} (σ : E0 D x →+* ℂ_[p]) (hi : ‖σ (i0 D x)‖ = 1) :
    ‖(2 : ℂ_[p]) * F.D (σ (i0 D x))‖ ≤ 1 := by
  let Pi : ℤ[X] := Polynomial.X ^ 2 + 1
  have hroot : (Pi.map (Int.castRingHom ℂ_[p])).eval (σ (i0 D x)) = 0 := by
    simp [Pi, ← map_pow, i0_sq]
  have hderiv : (Pi.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (i0 D x)) = 2 * σ (i0 D x) := by
    have hd : Pi.derivative = 2 * Polynomial.X := by dsimp [Pi]; simp [Polynomial.derivative_pow]
    rw [hd]; simp
  have h := TwoBand.Height.norm_deriv_mul_D_le_one_of_int_poly F Pi hi.le hroot
  rw [hderiv, show 2 * σ (i0 D x) * F.D (σ (i0 D x)) = σ (i0 D x) * (2 * F.D (σ (i0 D x))) by ring,
    norm_mul, hi, one_mul] at h
  exact h

private lemma norm_D_zeta0_of_ne_three {D x : ℕ} (σ : E0 D x →+* ℂ_[p])
    (h3 : ‖(3 : ℂ_[p])‖ = 1) (hζ : ‖σ (zeta0 D x)‖ ≤ 1) :
    ‖F.D (σ (zeta0 D x))‖ ≤ 1 := by
  let Pζ : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hroot : (Pζ.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 D x)) = 0 := by
    simp only [Pζ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have := congrArg σ (zeta0_sq_add D x); simpa using this
  have hderiv : (Pζ.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 D x)) =
      2 * σ (zeta0 D x) + 1 := by
    have hd : Pζ.derivative = 2 * Polynomial.X + 1 := by dsimp [Pζ]; simp [Polynomial.derivative_pow]
    rw [hd]; simp
  have hunram : ‖(Pζ.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 D x))‖ = 1 := by
    rw [hderiv]
    have hsq : (2 * σ (zeta0 D x) + 1) ^ 2 = -(3 : ℂ_[p]) := by
      have hz := congrArg σ (zeta0_sq_add D x)
      simp only [map_add, map_pow, map_one, map_zero] at hz
      linear_combination 4 * hz
    have hnsq : ‖2 * σ (zeta0 D x) + 1‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_neg, h3]
    nlinarith [norm_nonneg (2 * σ (zeta0 D x) + 1)]
  exact TwoBand.Height.norm_D_le_one_of_unram_int_root F Pζ hζ hroot hunram

private lemma norm_D_zeta0_le_p {D x : ℕ} (σ : E0 D x →+* ℂ_[p]) (hζ : ‖σ (zeta0 D x)‖ = 1) :
    ‖F.D (σ (zeta0 D x))‖ ≤ (p.val : ℝ) := by
  let Pζ : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hroot : (Pζ.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 D x)) = 0 := by
    simp only [Pζ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have := congrArg σ (zeta0_sq_add D x); simpa using this
  have hderiv : (Pζ.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 D x)) =
      2 * σ (zeta0 D x) + 1 := by
    have hd : Pζ.derivative = 2 * Polynomial.X + 1 := by dsimp [Pζ]; simp [Polynomial.derivative_pow]
    rw [hd]; simp
  have h := TwoBand.Height.norm_deriv_mul_D_le_one_of_int_poly F Pζ hζ.le hroot
  rw [hderiv, norm_mul] at h
  have hsq : ‖2 * σ (zeta0 D x) + 1‖ ^ 2 = ‖(3 : ℂ_[p])‖ := by
    have heq : (2 * σ (zeta0 D x) + 1) ^ 2 = -(3 : ℂ_[p]) := by
      have hz := congrArg σ (zeta0_sq_add D x)
      simp only [map_add, map_pow, map_one, map_zero] at hz
      linear_combination 4 * hz
    rw [← norm_pow, heq, norm_neg]
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have h3_ge : (p.val : ℝ)⁻¹ ≤ ‖(3 : ℂ_[p])‖ := by
    by_cases hp3 : p.val = 3
    · have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
        OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
      have h3_eq : (3 : ℂ_[p]) = (p.val : ℂ_[p]) := by exact_mod_cast hp3.symm
      rw [h3_eq, hnorm_p]
    · have hcop : Nat.Coprime p.val 3 := p.prop.coprime_iff_not_dvd.mpr fun hd =>
        hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p.val hd).resolve_left p.prop.ne_one)
      have h31 : ‖(3 : ℂ_[p])‖ = 1 := by
        apply le_antisymm (TwoBand.Height.norm_natCast_le_one F 3)
        have hbez : (1 : ℤ) = (p.val : ℤ) * Nat.gcdA p.val 3 + (3 : ℤ) * Nat.gcdB p.val 3 := by
          simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab p.val 3
        have hbezC : (1 : ℂ_[p]) = (p.val : ℂ_[p]) * (Nat.gcdA p.val 3 : ℂ_[p]) +
            (3 : ℂ_[p]) * (Nat.gcdB p.val 3 : ℂ_[p]) := by exact_mod_cast hbez
        have htri := IsUltrametricDist.norm_add_le_max
          ((p.val : ℂ_[p]) * (Nat.gcdA p.val 3 : ℂ_[p]))
          ((3 : ℂ_[p]) * (Nat.gcdB p.val 3 : ℂ_[p]))
        rw [← hbezC, norm_one] at htri
        have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
          OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
        have hplt : ‖(p.val : ℂ_[p]) * (Nat.gcdA p.val 3 : ℂ_[p])‖ < 1 := by
          rw [norm_mul, hnorm_p]
          have hinv : (p.val : ℝ)⁻¹ < 1 := by
            rw [inv_lt_one_iff₀]; right; exact_mod_cast p.prop.one_lt
          calc (p.val : ℝ)⁻¹ * ‖(Nat.gcdA p.val 3 : ℂ_[p])‖
              ≤ (p.val : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (norm_intCast_le_one F _) (by positivity)
            _ < 1 := by linarith
        rcases le_max_iff.mp htri with hbad | hok
        · exfalso; linarith
        · rw [norm_mul] at hok
          calc (1 : ℝ) ≤ ‖(3 : ℂ_[p])‖ * ‖(Nat.gcdB p.val 3 : ℂ_[p])‖ := hok
            _ ≤ ‖(3 : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (norm_intCast_le_one F _) (norm_nonneg _)
            _ = ‖(3 : ℂ_[p])‖ := mul_one _
      rw [h31]; exact inv_le_one_of_one_le₀ hp1
  have hge : (p.val : ℝ)⁻¹ ≤ ‖2 * σ (zeta0 D x) + 1‖ := by
    have hinv_le : ((p.val : ℝ)⁻¹) ^ 2 ≤ (p.val : ℝ)⁻¹ := by
      rw [sq]; exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hp1)
    nlinarith [norm_nonneg (2 * σ (zeta0 D x) + 1)]
  have hmul : (p.val : ℝ)⁻¹ * ‖F.D (σ (zeta0 D x))‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans h
  have := mul_le_mul_of_nonneg_left hmul hp_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, mul_one] at this

private lemma norm_D_sD0_le_one {D x : ℕ} (σ : E0 D x →+* ℂ_[p])
    (h2 : ‖(2 : ℂ_[p])‖ = 1) (hsD : ‖σ (sD0 D x)‖ = 1) :
    ‖F.D (σ (sD0 D x))‖ ≤ 1 := by
  let PD : ℤ[X] := Polynomial.X ^ 2 - Polynomial.C (D : ℤ)
  have hroot : (PD.map (Int.castRingHom ℂ_[p])).eval (σ (sD0 D x)) = 0 := by
    simp [PD, ← map_pow, sD0_sq]
  have hderiv : (PD.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (sD0 D x)) = 2 * σ (sD0 D x) := by
    have hd : PD.derivative = 2 * Polynomial.X := by dsimp [PD]; simp [Polynomial.derivative_pow]
    rw [hd]; simp
  have hunram : ‖(PD.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (sD0 D x))‖ = 1 := by
    rw [hderiv, norm_mul, h2, hsD, one_mul]
  exact TwoBand.Height.norm_D_le_one_of_unram_int_root F PD hsD.le hroot hunram

private lemma norm_D_sD0_inv_le_one {D x : ℕ} (σ : E0 D x →+* ℂ_[p])
    (hsD : ‖σ (sD0 D x)‖ = 1) (hDsD : ‖F.D (σ (sD0 D x))‖ ≤ 1) :
    ‖F.D (σ (sD0 D x)⁻¹)‖ ≤ 1 := by
  have hsD_ne : σ (sD0 D x) ≠ 0 := fun h => by rw [h, norm_zero] at hsD; norm_num at hsD
  have hinv_norm : ‖σ (sD0 D x)⁻¹‖ = 1 := by rw [map_inv₀, norm_inv, hsD, inv_one]
  have hmul : σ (sD0 D x) * σ (sD0 D x)⁻¹ = 1 := by rw [map_inv₀, mul_inv_cancel₀ hsD_ne]
  have hq := TwoBand.Height.norm_mul_D_quotient_le F hsD.le hinv_norm.le hmul
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ 1 := by simpa using TwoBand.Height.norm_D_natCast_le_one F 1
  have hrew : σ (sD0 D x) * F.D (σ (sD0 D x)⁻¹) =
      (σ (sD0 D x) * F.D (σ (sD0 D x)⁻¹) - (F.D (1 : ℂ_[p]) - σ (sD0 D x)⁻¹ * F.D (σ (sD0 D x)))) +
      (F.D (1 : ℂ_[p]) - σ (sD0 D x)⁻¹ * F.D (σ (sD0 D x))) := by ring
  have hle : ‖σ (sD0 D x) * F.D (σ (sD0 D x)⁻¹)‖ ≤ 1 := by
    rw [hrew]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq ?_)
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hD1 ?_)
    rw [norm_neg, norm_mul, hinv_norm, one_mul]; exact hDsD
  rwa [norm_mul, hsD, one_mul] at hle

private lemma norm_D_sD0_le_p_sq {D : ℕ} (hD : 0 < D) (x : ℕ)
    (σ : E0 D x →+* ℂ_[p]) (hsD_le : ‖σ (sD0 D x)‖ ≤ 1) :
    ‖F.D (σ (sD0 D x))‖ ≤ (p.val : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have h2_ge : (p.val : ℝ)⁻¹ ≤ ‖(2 : ℂ_[p])‖ := by
    by_cases hp2 : p.val = 2
    · have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
        OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
      have h2_eq : (2 : ℂ_[p]) = (p.val : ℂ_[p]) := by exact_mod_cast hp2.symm
      rw [h2_eq, hnorm_p]
    · have hcop : Nat.Coprime p.val 2 := p.prop.coprime_iff_not_dvd.mpr fun hd =>
        hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p.val hd).resolve_left p.prop.ne_one)
      have h21 : ‖(2 : ℂ_[p])‖ = 1 := by
        apply le_antisymm (TwoBand.Height.norm_natCast_le_one F 2)
        have hbez : (1 : ℤ) = (p.val : ℤ) * Nat.gcdA p.val 2 + (2 : ℤ) * Nat.gcdB p.val 2 := by
          simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab p.val 2
        have hbezC : (1 : ℂ_[p]) = (p.val : ℂ_[p]) * (Nat.gcdA p.val 2 : ℂ_[p]) +
            (2 : ℂ_[p]) * (Nat.gcdB p.val 2 : ℂ_[p]) := by exact_mod_cast hbez
        have htri := IsUltrametricDist.norm_add_le_max
          ((p.val : ℂ_[p]) * (Nat.gcdA p.val 2 : ℂ_[p]))
          ((2 : ℂ_[p]) * (Nat.gcdB p.val 2 : ℂ_[p]))
        rw [← hbezC, norm_one] at htri
        have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
          OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
        have hplt : ‖(p.val : ℂ_[p]) * (Nat.gcdA p.val 2 : ℂ_[p])‖ < 1 := by
          rw [norm_mul, hnorm_p]
          have hinv : (p.val : ℝ)⁻¹ < 1 := by
            rw [inv_lt_one_iff₀]; right; exact_mod_cast p.prop.one_lt
          calc (p.val : ℝ)⁻¹ * ‖(Nat.gcdA p.val 2 : ℂ_[p])‖
              ≤ (p.val : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (norm_intCast_le_one F _) (by positivity)
            _ < 1 := by linarith
        rcases le_max_iff.mp htri with hbad | hok
        · exfalso; linarith
        · rw [norm_mul] at hok
          calc (1 : ℝ) ≤ ‖(2 : ℂ_[p])‖ * ‖(Nat.gcdB p.val 2 : ℂ_[p])‖ := hok
            _ ≤ ‖(2 : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (norm_intCast_le_one F _) (norm_nonneg _)
            _ = ‖(2 : ℂ_[p])‖ := mul_one _
      rw [h21]; exact inv_le_one_of_one_le₀ hp1
  have hsD_pos : 0 < ‖σ (sD0 D x)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (sD0_ne_zero hD x))
  have hsq : σ (sD0 D x) ^ 2 = (D : ℂ_[p]) := by rw [← map_pow, sD0_sq, map_natCast]
  have hDnorm : ‖(D : ℂ_[p])‖ = ‖σ (sD0 D x)‖ ^ 2 := by rw [← hsq, norm_pow]
  have hpow2 := TwoBand.Height.norm_D_pow_sub_le F 2 (σ (sD0 D x))
  rw [hsq, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hpow2
  have hDD : ‖F.D (D : ℂ_[p])‖ ≤ (p.val : ℝ) * ‖σ (sD0 D x)‖ ^ 2 := by
    by_cases hdiv : p.val ∣ D
    · rw [← hDnorm]; exact norm_D_natCast_dvd_le F hD.ne' hdiv
    · have hD1 : ‖(D : ℂ_[p])‖ = 1 := by
        apply le_antisymm (TwoBand.Height.norm_natCast_le_one F D)
        have hcop : Nat.Coprime p.val D := p.prop.coprime_iff_not_dvd.mpr hdiv
        have hbez : (1 : ℤ) = (p.val : ℤ) * Nat.gcdA p.val D + (D : ℤ) * Nat.gcdB p.val D := by
          simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab p.val D
        have hbezC : (1 : ℂ_[p]) = (p.val : ℂ_[p]) * (Nat.gcdA p.val D : ℂ_[p]) +
            (D : ℂ_[p]) * (Nat.gcdB p.val D : ℂ_[p]) := by exact_mod_cast hbez
        have htri := IsUltrametricDist.norm_add_le_max
          ((p.val : ℂ_[p]) * (Nat.gcdA p.val D : ℂ_[p]))
          ((D : ℂ_[p]) * (Nat.gcdB p.val D : ℂ_[p]))
        rw [← hbezC, norm_one] at htri
        have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
          OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
        have hplt : ‖(p.val : ℂ_[p]) * (Nat.gcdA p.val D : ℂ_[p])‖ < 1 := by
          rw [norm_mul, hnorm_p]
          have hinv : (p.val : ℝ)⁻¹ < 1 := by
            rw [inv_lt_one_iff₀]; right; exact_mod_cast p.prop.one_lt
          calc (p.val : ℝ)⁻¹ * ‖(Nat.gcdA p.val D : ℂ_[p])‖
              ≤ (p.val : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (norm_intCast_le_one F _) (by positivity)
            _ < 1 := by linarith
        rcases le_max_iff.mp htri with hbad | hok
        · exfalso; linarith
        · rw [norm_mul] at hok
          calc (1 : ℝ) ≤ ‖(D : ℂ_[p])‖ * ‖(Nat.gcdB p.val D : ℂ_[p])‖ := hok
            _ ≤ ‖(D : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (norm_intCast_le_one F _) (norm_nonneg _)
            _ = ‖(D : ℂ_[p])‖ := mul_one _
      rw [← hDnorm, hD1, mul_one]
      exact (TwoBand.Height.norm_D_natCast_le_one F D).trans hp1
  have h2sD : ‖(2 : ℂ_[p]) * σ (sD0 D x) * F.D (σ (sD0 D x))‖ ≤ (p.val : ℝ) * ‖σ (sD0 D x)‖ ^ 2 := by
    have hrew : (2 : ℂ_[p]) * σ (sD0 D x) * F.D (σ (sD0 D x)) =
        F.D (D : ℂ_[p]) - (F.D (D : ℂ_[p]) - (2 : ℂ_[p]) * σ (sD0 D x) * F.D (σ (sD0 D x))) := by ring
    rw [hrew, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDD ?_)
    rw [norm_neg]; exact hpow2.trans (le_mul_of_one_le_left (sq_nonneg _) hp1)
  rw [norm_mul, norm_mul] at h2sD
  have hstep : ‖(2 : ℂ_[p])‖ * ‖F.D (σ (sD0 D x))‖ ≤ (p.val : ℝ) * ‖σ (sD0 D x)‖ := by
    nlinarith [show ‖(2 : ℂ_[p])‖ * ‖σ (sD0 D x)‖ * ‖F.D (σ (sD0 D x))‖ =
      ‖σ (sD0 D x)‖ * (‖(2 : ℂ_[p])‖ * ‖F.D (σ (sD0 D x))‖) by ring,
      show (p.val : ℝ) * ‖σ (sD0 D x)‖ ^ 2 = ‖σ (sD0 D x)‖ * ((p.val : ℝ) * ‖σ (sD0 D x)‖) by ring]
  have hstep2 : (p.val : ℝ)⁻¹ * ‖F.D (σ (sD0 D x))‖ ≤ (p.val : ℝ) :=
    (mul_le_mul_of_nonneg_right h2_ge (norm_nonneg _)).trans
      (hstep.trans (mul_le_of_le_one_right hp_pos.le hsD_le))
  have := mul_le_mul_of_nonneg_left hstep2 hp_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, ← sq] at this
  exact this

/-- Derivative bound from `sD0 * W^6 - 2 * i0 * x * W^3 + sD0 = 0` for `W = σ U0` or `σ U0⁻¹`
with `‖W‖ ≤ 1`. -/
private lemma norm_D_of_poly_W {D : ℕ} (hD : 0 < D) (x : ℕ) (σ : E0 D x →+* ℂ_[p])
    {W : ℂ_[p]} (hW_choice : W = σ (U0 D x) ∨ W = σ (U0 D x)⁻¹) (hW_le : ‖W‖ ≤ 1)
    (hi : ‖σ (i0 D x)‖ = 1) (hsD_le : ‖σ (sD0 D x)‖ ≤ 1)
    {B : ℝ} (hB1 : 1 ≤ B) (hDsD : ‖F.D (σ (sD0 D x))‖ ≤ B) :
    ‖(6 : ℂ_[p])‖ * ‖W‖ ^ 2 * ‖σ (sM0 D x)‖ * ‖F.D W‖ ≤ B := by
  let c3 : ℂ_[p] := -(2 * (x : ℂ_[p]) * σ (i0 D x))
  let f : (ℂ_[p])[X] := Polynomial.C (σ (sD0 D x)) * Polynomial.X ^ 6 +
    Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C (σ (sD0 D x))
  have h2Di : ‖(2 : ℂ_[p]) * F.D (σ (i0 D x))‖ ≤ 1 := norm_two_mul_D_i0_le_one F σ hi
  have hc3_norm : ‖c3‖ ≤ 1 := by
    dsimp [c3]
    rw [norm_neg, norm_mul, norm_mul, hi, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (TwoBand.Height.norm_natCast_le_one F 2)).trans
      (TwoBand.Height.norm_natCast_le_one F x)
  have hc3_D : ‖F.D c3‖ ≤ 1 := by
    have hmul_D : ‖F.D (2 * (x : ℂ_[p]) * σ (i0 D x))‖ ≤ 1 := by
      have h2x : ‖((2 * x : ℕ) : ℂ_[p])‖ ≤ 1 := TwoBand.Height.norm_natCast_le_one F (2 * x)
      have h2x_D : ‖F.D ((2 * x : ℕ) : ℂ_[p])‖ ≤ 1 := TwoBand.Height.norm_D_natCast_le_one F (2 * x)
      have h1 := F.D_mul ((2 * x : ℕ) : ℂ_[p]) (σ (i0 D x))
      have hrew : ((2 * x : ℕ) : ℂ_[p]) * σ (i0 D x) = 2 * (x : ℂ_[p]) * σ (i0 D x) := by
        push_cast; ring
      rw [← hrew]
      have hsplit : F.D (((2 * x : ℕ) : ℂ_[p]) * σ (i0 D x)) =
          (F.D (((2 * x : ℕ) : ℂ_[p]) * σ (i0 D x)) - ((2 * x : ℕ) : ℂ_[p]) * F.D (σ (i0 D x)) -
            σ (i0 D x) * F.D ((2 * x : ℕ) : ℂ_[p])) +
          (((2 * x : ℕ) : ℂ_[p]) * F.D (σ (i0 D x)) + σ (i0 D x) * F.D ((2 * x : ℕ) : ℂ_[p])) := by
        ring
      rw [hsplit]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) h2x).trans hi.le)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · have hterm : ((2 * x : ℕ) : ℂ_[p]) * F.D (σ (i0 D x)) =
              (x : ℂ_[p]) * ((2 : ℂ_[p]) * F.D (σ (i0 D x))) := by push_cast; ring
          rw [hterm, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (TwoBand.Height.norm_natCast_le_one F x)).trans h2Di
        · rw [norm_mul, hi, one_mul]; exact h2x_D
    exact norm_D_neg_le F (by simpa [c3] using hc3_norm) hmul_D
  have hf_int : ∀ i, ‖f.coeff i‖ ≤ 1 := fun i => by
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    by_cases h0 : i = 0
    · subst h0; simp [hsD_le]
    · by_cases h3 : i = 3
      · subst h3; simp [hc3_norm]
      · by_cases h6 : i = 6
        · subst h6; simp [hsD_le]
        · simp [h0, h3, h6]
  have hf_D : ∀ i, ‖F.D (f.coeff i)‖ ≤ B := fun i => by
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    by_cases h0 : i = 0
    · subst h0; simpa using hDsD
    · by_cases h3 : i = 3
      · subst h3; simpa using hc3_D.trans hB1
      · by_cases h6 : i = 6
        · subst h6; simpa using hDsD
        · simp [h0, h3, h6]; linarith
  have hroot : f.eval W = 0 := by
    simp only [f, c3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    rcases hW_choice with rfl | rfl
    · have hp := congrArg σ (U0_poly_i hD x)
      simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_zero] at hp
      linear_combination hp
    · have hp := congrArg σ (U0_inv_poly_i hD x)
      simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_zero] at hp
      linear_combination hp
  have hderiv_norm : ‖f.derivative.eval W‖ = ‖(6 : ℂ_[p])‖ * ‖W‖ ^ 2 * ‖σ (sM0 D x)‖ := by
    have hd : f.derivative = Polynomial.C (6 * σ (sD0 D x)) * Polynomial.X ^ 5 +
        Polynomial.C (3 * c3) * Polynomial.X ^ 2 := by
      dsimp [f]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
        Polynomial.derivative_C, Polynomial.derivative_X, mul_one, add_zero]
      simp only [Nat.cast_ofNat, map_mul, map_ofNat]; ring
    rw [hd]
    simp only [c3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    have hsD_ne := sD0_ne_zero hD x
    rcases hW_choice with rfl | rfl
    · have hcube : σ (sD0 D x) * σ (U0 D x) ^ 3 = σ (i0 D x) * ((x : ℂ_[p]) + σ (sM0 D x)) := by
        have h1 : sD0 D x * U0 D x ^ 3 = i0 D x * ((x : E0 D x) + sM0 D x) := by
          rw [U0_cube hD x, delta0]; field_simp [hsD_ne]
        have h2 := congrArg σ h1
        simpa [map_mul, map_add, map_pow, map_natCast] using h2
      have heq : 6 * σ (sD0 D x) * σ (U0 D x) ^ 5 + 3 * -(2 * (x : ℂ_[p]) * σ (i0 D x)) * σ (U0 D x) ^ 2 =
          6 * σ (U0 D x) ^ 2 * σ (i0 D x) * σ (sM0 D x) := by
        linear_combination 6 * σ (U0 D x) ^ 2 * hcube
      rw [heq, norm_mul, norm_mul, norm_mul, norm_pow, hi, mul_one]
    · have hcube : σ (sD0 D x) * σ (U0 D x)⁻¹ ^ 3 = σ (i0 D x) * ((x : ℂ_[p]) - σ (sM0 D x)) := by
        have h1 : sD0 D x * (U0 D x)⁻¹ ^ 3 = i0 D x * ((x : E0 D x) - sM0 D x) := by
          rw [U0_inv_cube hD x]; field_simp [hsD_ne]
        have h2 := congrArg σ h1
        simpa [map_mul, map_sub, map_pow, map_natCast] using h2
      have heq : 6 * σ (sD0 D x) * σ (U0 D x)⁻¹ ^ 5 + 3 * -(2 * (x : ℂ_[p]) * σ (i0 D x)) * σ (U0 D x)⁻¹ ^ 2 =
          -(6 * σ (U0 D x)⁻¹ ^ 2 * σ (i0 D x) * σ (sM0 D x)) := by
        linear_combination 6 * σ (U0 D x)⁻¹ ^ 2 * hcube
      rw [heq, norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, hi, mul_one]
  have hbound := TwoBand.Height.norm_deriv_mul_D_le_of_poly F f hf_int hB1 hf_D hW_le hroot
  rwa [norm_mul, hderiv_norm] at hbound

private lemma norm_D_mu6_le_one {D x : ℕ} (σ : E0 D x →+* ℂ_[p])
    (hζ : ‖σ (zeta0 D x)‖ = 1) (hDζ : ‖F.D (σ (zeta0 D x))‖ ≤ 1) (j : Fin 6) :
    ‖F.D (σ (mu6 D x j))‖ ≤ 1 := by
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ 1 := by simpa using TwoBand.Height.norm_D_natCast_le_one F 1
  have hDζ2 : ‖F.D (σ (zeta0 D x) ^ 2)‖ ≤ 1 := by
    rw [sq]; exact norm_D_mul_le_bound F hζ.le hζ.le le_rfl hDζ hDζ
  have hζ2 : ‖σ (zeta0 D x) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  fin_cases j
  · simpa [mu6] using hD1
  · simpa [mu6] using hDζ
  · simpa [mu6] using hDζ2
  · simpa [mu6] using norm_D_neg_le F (by simp) hD1
  · simpa [mu6] using norm_D_neg_le F hζ.le hDζ
  · simpa [mu6] using norm_D_neg_le F hζ2 hDζ2

private lemma norm_D_crossCoeff6_le_one {D x : ℕ} (σ : E0 D x →+* ℂ_[p])
    (hζ : ‖σ (zeta0 D x)‖ = 1) (hDζ : ‖F.D (σ (zeta0 D x))‖ ≤ 1) (j : Fin 6) :
    ‖F.D (σ (crossCoeff6 D x j))‖ ≤ 1 := by
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ 1 := by simpa using TwoBand.Height.norm_D_natCast_le_one F 1
  have hDζ2 : ‖F.D (σ (zeta0 D x) ^ 2)‖ ≤ 1 := by
    rw [sq]; exact norm_D_mul_le_bound F hζ.le hζ.le le_rfl hDζ hDζ
  have hζ2 : ‖σ (zeta0 D x) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  fin_cases j
  · simpa [crossCoeff6] using hD1
  · simpa [crossCoeff6] using hDζ
  · simpa [crossCoeff6] using norm_D_neg_le F hζ2 hDζ2
  · simpa [crossCoeff6] using norm_D_sub_le_bound F hζ.le hζ2 hDζ hDζ2
  · simpa [crossCoeff6] using norm_D_sub_le_bound F (by simp) hζ2 hD1 hDζ2
  · simpa [crossCoeff6] using norm_D_sub_le_bound F hζ.le (by simp) hDζ hD1

private lemma norm_D_pivotConst6_le_one {D x : ℕ} (σ : E0 D x →+* ℂ_[p])
    (hζ : ‖σ (zeta0 D x)‖ = 1) (hDζ : ‖F.D (σ (zeta0 D x))‖ ≤ 1) (j : Fin 6) :
    ‖F.D (σ (pivotConst6 D x j))‖ ≤ 1 := by
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ 1 := by simpa using TwoBand.Height.norm_D_natCast_le_one F 1
  have hDζ2 : ‖F.D (σ (zeta0 D x) ^ 2)‖ ≤ 1 := by
    rw [sq]; exact norm_D_mul_le_bound F hζ.le hζ.le le_rfl hDζ hDζ
  have hζ2 : ‖σ (zeta0 D x) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  fin_cases j
  · simpa [pivotConst6] using norm_D_sub_le_bound F hζ.le hζ2 hDζ hDζ2
  · simpa [pivotConst6] using norm_D_sub_le_bound F (by simp) hζ.le hD1 hDζ
  · simpa [pivotConst6] using norm_D_sub_le_bound F (by simp) hζ2 hD1 hDζ2
  · simpa [pivotConst6] using hD1
  · simpa [pivotConst6] using norm_D_neg_le F hζ2 hDζ2
  · simpa [pivotConst6] using norm_D_neg_le F hζ.le hDζ

private lemma norm_D_pivotLin6_le_one {D x : ℕ} (σ : E0 D x →+* ℂ_[p])
    (hζ : ‖σ (zeta0 D x)‖ = 1) (hDζ : ‖F.D (σ (zeta0 D x))‖ ≤ 1) (j : Fin 6) :
    ‖F.D (σ (pivotLin6 D x j))‖ ≤ 1 := by
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ 1 := by simpa using TwoBand.Height.norm_D_natCast_le_one F 1
  have hDζ2 : ‖F.D (σ (zeta0 D x) ^ 2)‖ ≤ 1 := by
    rw [sq]; exact norm_D_mul_le_bound F hζ.le hζ.le le_rfl hDζ hDζ
  have hζ2 : ‖σ (zeta0 D x) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  fin_cases j
  · simpa [pivotLin6] using norm_D_neg_le F hζ2 hDζ2
  · simpa [pivotLin6] using norm_D_neg_le F (by simp) hD1
  · simpa [pivotLin6] using norm_D_neg_le F (by simp) hD1
  · simpa [pivotLin6] using hDζ
  · simpa [pivotLin6] using norm_D_neg_le F (by simp) hD1
  · simpa [pivotLin6] using norm_D_neg_le F (by simp) hD1

private lemma to_νR_of_norm_D_le {a : ℂ_[p]} {B d : ℝ}
    (hle : ‖F.D a‖ ≤ B) (hd : d ≤ -Real.log B) :
    F.D a = 0 ∨ d ≤ TwoBand.Height.νR (F.D a) := by
  by_cases h0 : F.D a = 0
  · exact Or.inl h0
  · refine Or.inr (hd.trans ?_)
    unfold TwoBand.Height.νR
    exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr h0) hle)

/-- Case 1 (`q ∤ 6 * D, q ∣ M`): `‖F.D (σ (U0 - mu6 j0))‖ ≤ q * ‖σ (U0 - mu6 j0)‖`. -/
private lemma norm_D_U0_sub_mu6_le {D : ℕ} (hD : 0 < D) (x : ℕ)
    (v : FinPlace (E0 D x)) (hv : v.resPrime = p)
    (hgood : goodPrimeCond D x v.resPrime.val)
    (σ : E0 D x →+* ℂ_[p]) (hσ : ∀ y, ‖σ y‖ = v.abv y)
    (hζ_norm : ‖σ (zeta0 D x)‖ = 1) (hU_norm : ‖σ (U0 D x)‖ = 1)
    (hδ_norm : ‖σ (delta0 D x)‖ = 1) (hsD_norm : ‖σ (sD0 D x)‖ = 1)
    (hsM_le : ‖σ (sM0 D x)‖ ≤ 1)
    (h2_norm : ‖(2 : ℂ_[p])‖ = 1) (h6_norm : ‖(6 : ℂ_[p])‖ = 1)
    (hDζ : ‖F.D (σ (zeta0 D x))‖ ≤ 1) (hDsD_inv : ‖F.D (σ (sD0 D x)⁻¹)‖ ≤ 1)
    (j0 : Fin 6) (hspec : v.abv (U0 D x - mu6 D x j0) < 1) :
    ‖F.D (σ (U0 D x - mu6 D x j0))‖ ≤ (p.val : ℝ) * ‖σ (U0 D x - mu6 D x j0)‖ := by
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have hsD_inv_norm : ‖σ (sD0 D x)⁻¹‖ = 1 := by rw [map_inv₀, norm_inv, hsD_norm, inv_one]
  -- Step 1: `‖F.D (σ sM0)‖ ≤ p * ‖σ sM0‖`
  have hDM : ‖F.D (M_val D x : ℂ_[p])‖ ≤ (p.val : ℝ) * ‖(M_val D x : ℂ_[p])‖ :=
    norm_D_natCast_dvd_le F (M_val_ne_zero hD x) (hv ▸ hgood.2)
  have hDsM : ‖F.D (σ (sM0 D x))‖ ≤ (p.val : ℝ) * ‖σ (sM0 D x)‖ := by
    have hpow2 := TwoBand.Height.norm_D_pow_sub_le F 2 (σ (sM0 D x))
    have hsq : σ (sM0 D x) ^ 2 = (M_val D x : ℂ_[p]) := by rw [← map_pow, sM0_sq, map_natCast]
    have hMnorm : ‖(M_val D x : ℂ_[p])‖ = ‖σ (sM0 D x)‖ ^ 2 := by rw [← hsq, norm_pow]
    rw [hsq, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hpow2
    rw [hMnorm] at hDM
    have h2sM : ‖(2 : ℂ_[p]) * σ (sM0 D x) * F.D (σ (sM0 D x))‖ ≤
        (p.val : ℝ) * ‖σ (sM0 D x)‖ ^ 2 := by
      have hrew : (2 : ℂ_[p]) * σ (sM0 D x) * F.D (σ (sM0 D x)) =
          F.D (M_val D x : ℂ_[p]) - (F.D (M_val D x : ℂ_[p]) -
            (2 : ℂ_[p]) * σ (sM0 D x) * F.D (σ (sM0 D x))) := by ring
      rw [hrew, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDM ?_)
      rw [norm_neg]; exact hpow2.trans (le_mul_of_one_le_left (sq_nonneg _) hp1)
    rw [norm_mul, norm_mul, h2_norm, one_mul] at h2sM
    have hsM_pos : 0 < ‖σ (sM0 D x)‖ :=
      norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (sM0_ne_zero hD x))
    nlinarith [show (p.val : ℝ) * ‖σ (sM0 D x)‖ ^ 2 =
      ‖σ (sM0 D x)‖ * ((p.val : ℝ) * ‖σ (sM0 D x)‖) by ring]
  -- Step 2: `‖F.D (σ ((-2 * sM0 * delta0) / sD0))‖ ≤ p * ‖σ sM0‖`
  have hDnum : ‖F.D ((x : ℂ_[p]) + σ (sM0 D x))‖ ≤ max 1 ((p.val : ℝ) * ‖σ (sM0 D x)‖) :=
    norm_D_add_le F
      ((TwoBand.Height.norm_natCast_le_one F x).trans (le_max_left _ _))
      (hsM_le.trans (le_max_left _ _))
      ((TwoBand.Height.norm_D_natCast_le_one F x).trans (le_max_left _ _))
      (hDsM.trans (le_max_right _ _))
  have hnum_le : ‖(x : ℂ_[p]) + σ (sM0 D x)‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (TwoBand.Height.norm_natCast_le_one F x) hsM_le)
  have hDδ : ‖F.D (σ (delta0 D x))‖ ≤ max 1 ((p.val : ℝ) * ‖σ (sM0 D x)‖) := by
    have hcast : σ (delta0 D x) = ((x : ℂ_[p]) + σ (sM0 D x)) * σ (sD0 D x)⁻¹ := by
      simp [delta0, div_eq_mul_inv]
    rw [hcast]
    exact norm_D_mul_le_bound F hnum_le hsD_inv_norm.le (le_max_left _ _) hDnum
      (hDsD_inv.trans (le_max_left _ _))
  have hDfac : ‖F.D (-(2 : ℂ_[p]) * σ (delta0 D x) * σ (sD0 D x)⁻¹)‖ ≤
      max 1 ((p.val : ℝ) * ‖σ (sM0 D x)‖) := by
    have hDneg2δ : ‖F.D (-(2 : ℂ_[p]) * σ (delta0 D x))‖ ≤ max 1 ((p.val : ℝ) * ‖σ (sM0 D x)‖) :=
      norm_D_mul_le_bound F (by rw [norm_neg, h2_norm]) hδ_norm.le (le_max_left _ _)
        ((norm_D_neg_le F h2_norm.le (TwoBand.Height.norm_D_natCast_le_one F 2)).trans (le_max_left _ _))
        hDδ
    refine norm_D_mul_le_bound F (by rw [norm_mul, norm_neg, h2_norm, hδ_norm, mul_one])
      hsD_inv_norm.le (le_max_left _ _) hDneg2δ (hDsD_inv.trans (le_max_left _ _))
  have hDrhs : ‖F.D (σ ((-2 * sM0 D x * delta0 D x) / sD0 D x))‖ ≤ (p.val : ℝ) * ‖σ (sM0 D x)‖ := by
    set a : ℂ_[p] := -(2 : ℂ_[p]) * σ (delta0 D x) * σ (sD0 D x)⁻¹
    have hrew : σ ((-2 * sM0 D x * delta0 D x) / sD0 D x) = a * σ (sM0 D x) := by
      dsimp [a]; simp only [div_eq_mul_inv, map_mul, map_neg, map_ofNat, map_inv₀]; ring
    rw [hrew]
    have ha_norm : ‖a‖ = 1 := by
      dsimp [a]; rw [norm_mul, norm_mul, norm_neg, h2_norm, hδ_norm, hsD_inv_norm]; norm_num
    have hmul := F.D_mul a (σ (sM0 D x))
    have hsplit : F.D (a * σ (sM0 D x)) =
        (F.D (a * σ (sM0 D x)) - a * F.D (σ (sM0 D x)) - σ (sM0 D x) * F.D a) +
        (a * F.D (σ (sM0 D x)) + σ (sM0 D x) * F.D a) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [ha_norm, one_mul] at hmul; exact hmul.trans (le_mul_of_one_le_left (norm_nonneg _) hp1)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, ha_norm, one_mul]; exact hDsM
      · rw [norm_mul]
        have hle_prod : ‖σ (sM0 D x)‖ * ‖F.D a‖ ≤
            ‖σ (sM0 D x)‖ * max 1 ((p.val : ℝ) * ‖σ (sM0 D x)‖) :=
          mul_le_mul_of_nonneg_left hDfac (norm_nonneg _)
        refine hle_prod.trans ?_
        rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
        refine max_le (by rw [mul_one]; exact le_mul_of_one_le_left (norm_nonneg _) hp1) ?_
        rw [show ‖σ (sM0 D x)‖ * ((p.val : ℝ) * ‖σ (sM0 D x)‖) =
          ((p.val : ℝ) * ‖σ (sM0 D x)‖) * ‖σ (sM0 D x)‖ by ring]
        exact mul_le_of_le_one_right (by positivity) hsM_le
  -- Step 3: Taylor expansion of `(y + ω)^6 - 1 = σ ((-2 * sM0 * delta0) / sD0)`.
  set ω : ℂ_[p] := σ (mu6 D x j0)
  set y : ℂ_[p] := σ (U0 D x - mu6 D x j0)
  have hy_norm : ‖y‖ = ‖σ (sM0 D x)‖ := by
    rw [hσ, hσ]; exact abv_U0_sub_mu6_eq_sM0 hD x hgood.1 hspec
  have hy_le : ‖y‖ ≤ 1 := hy_norm.le.trans hsM_le
  have hω_norm : ‖ω‖ = 1 := by
    have h6 : ‖ω‖ ^ 6 = 1 := by rw [← norm_pow, ← map_pow, mu6_pow_six, map_one, norm_one]
    have hn := norm_nonneg ω
    have hfac : (‖ω‖ - 1) * (‖ω‖ ^ 5 + ‖ω‖ ^ 4 + ‖ω‖ ^ 3 + ‖ω‖ ^ 2 + ‖ω‖ + 1) = 0 := by
      linear_combination h6
    rcases mul_eq_zero.mp hfac with h0 | hpos
    · exact sub_eq_zero.mp h0
    · exfalso; nlinarith [pow_nonneg hn 5, pow_nonneg hn 4, pow_nonneg hn 3, pow_nonneg hn 2]
  have hDω := norm_D_mu6_le_one F σ hζ_norm hDζ j0
  have hDω_pow : ∀ m : ℕ, ‖F.D (ω ^ m)‖ ≤ 1 := fun m => by
    induction m with
    | zero => simpa using TwoBand.Height.norm_D_natCast_le_one F 1
    | succ n ih =>
      rw [pow_succ]
      exact norm_D_mul_le_bound F (by rw [norm_pow, hω_norm, one_pow]) hω_norm.le le_rfl ih hDω
  let coeffQ : ℕ → ℂ_[p] := fun m => ((Nat.choose 6 m : ℕ) : ℂ_[p]) * ω ^ (6 - m)
  have hcoeffQ_norm : ∀ m, ‖coeffQ m‖ ≤ 1 := fun m => by
    dsimp [coeffQ]; rw [norm_mul, norm_pow, hω_norm, one_pow, mul_one]
    exact TwoBand.Height.norm_natCast_le_one F _
  have hcoeffQ_D : ∀ m, ‖F.D (coeffQ m)‖ ≤ 1 := fun m => by
    dsimp [coeffQ]
    exact norm_D_mul_le_bound F (TwoBand.Height.norm_natCast_le_one F _)
      (by rw [norm_pow, hω_norm, one_pow]) le_rfl
      (TwoBand.Height.norm_D_natCast_le_one F _) (hDω_pow _)
  have hQ_eq : ∑ m ∈ Finset.Icc 1 6, coeffQ m * y ^ m =
      σ ((-2 * sM0 D x * delta0 D x) / sD0 D x) := by
    have hUω : σ (U0 D x) = y + ω := by dsimp [y, ω]; rw [map_sub]; ring
    have h6 : (y + ω) ^ 6 - 1 = σ ((-2 * sM0 D x * delta0 D x) / sD0 D x) := by
      rw [← hUω, ← map_one σ, ← map_pow, ← map_sub, U0_six_sub_one hD x]
    have hω6 : ω ^ 6 = 1 := by dsimp [ω]; rw [← map_pow, mu6_pow_six, map_one]
    rw [← h6, add_pow, Finset.sum_range_succ']
    have h0 : y ^ 0 * ω ^ (6 - 0) * (Nat.choose 6 0 : ℂ_[p]) = 1 := by simp [hω6]
    rw [h0, add_sub_cancel_right]
    have hset : Finset.Icc 1 6 = (Finset.range 6).map ⟨Nat.succ, Nat.succ_injective⟩ := by decide
    rw [hset, Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ => by dsimp [coeffQ]; ring
  have hQ_deriv : ∑ m ∈ Finset.Icc 1 6, coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y) =
      6 * σ (U0 D x) ^ 5 * F.D y := by
    have hUω : σ (U0 D x) = y + ω := by dsimp [y, ω]; rw [map_sub]; ring
    have hset : Finset.Icc 1 6 = (Finset.range 6).map ⟨Nat.succ, Nat.succ_injective⟩ := by decide
    rw [hset, Finset.sum_map, hUω, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm5 : m ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    dsimp [coeffQ]
    have hbin : (Nat.choose 6 (m + 1) * (m + 1) : ℕ) = 6 * Nat.choose 5 m := by
      have := Nat.add_one_mul_choose_eq 5 m; linarith
    have hbinC : ((Nat.choose 6 (m + 1) : ℂ_[p]) * ((m + 1 : ℕ) : ℂ_[p])) =
        6 * (Nat.choose 5 m : ℂ_[p]) := by exact_mod_cast hbin
    rw [show 6 - (m + 1) = 5 - m by omega]
    linear_combination (ω ^ (5 - m) * y ^ m * F.D y) * hbinC
  have hQ_err : ‖F.D (σ ((-2 * sM0 D x * delta0 D x) / sD0 D x)) - 6 * σ (U0 D x) ^ 5 * F.D y‖ ≤ ‖y‖ := by
    rw [← hQ_eq, ← hQ_deriv]
    have hsum_err := norm_D_sum_sub_le_of_le F (Finset.Icc 1 6) (fun m => coeffQ m * y ^ m)
      (norm_nonneg y) (fun m hm => by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [norm_mul, norm_pow]
        calc ‖coeffQ m‖ * ‖y‖ ^ m ≤ 1 * ‖y‖ ^ 1 :=
              mul_le_mul (hcoeffQ_norm m) (pow_le_pow_of_le_one (norm_nonneg y) hy_le hm1)
                (pow_nonneg (norm_nonneg y) m) zero_le_one
          _ = ‖y‖ := by simp)
    have hterm_err : ∀ m ∈ Finset.Icc 1 6,
        ‖F.D (coeffQ m * y ^ m) - coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y)‖ ≤ ‖y‖ := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hpow_le : ‖y‖ ^ m ≤ ‖y‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg y) hy_le hm1
      have hrew : F.D (coeffQ m * y ^ m) - coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y) =
          ((F.D (coeffQ m * y ^ m) - coeffQ m * F.D (y ^ m) - y ^ m * F.D (coeffQ m)) +
           coeffQ m * (F.D (y ^ m) - (m : ℂ_[p]) * y ^ (m - 1) * F.D y)) +
          y ^ m * F.D (coeffQ m) := by ring
      rw [hrew]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · exact (F.D_mul (coeffQ m) (y ^ m)).trans (by
            rw [norm_pow]; exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg y) m) (hcoeffQ_norm m)).trans hpow_le)
        · rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hcoeffQ_norm m)).trans
            ((TwoBand.Height.norm_D_pow_sub_le F m y).trans hpow_le)
      · rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg y) m) (hcoeffQ_D m)).trans hpow_le
    have hsplit :
        F.D (∑ m ∈ Finset.Icc 1 6, coeffQ m * y ^ m) -
          ∑ m ∈ Finset.Icc 1 6, coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y) =
        (F.D (∑ m ∈ Finset.Icc 1 6, coeffQ m * y ^ m) -
          ∑ m ∈ Finset.Icc 1 6, F.D (coeffQ m * y ^ m)) +
        ∑ m ∈ Finset.Icc 1 6, (F.D (coeffQ m * y ^ m) -
          coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsum_err
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg y) hterm_err))
  have h6U5 : ‖(6 : ℂ_[p]) * σ (U0 D x) ^ 5‖ = 1 := by
    rw [norm_mul, h6_norm, norm_pow, hU_norm, one_pow, one_mul]
  have hrew : (6 : ℂ_[p]) * σ (U0 D x) ^ 5 * F.D y =
      F.D (σ ((-2 * sM0 D x * delta0 D x) / sD0 D x)) -
        (F.D (σ ((-2 * sM0 D x * delta0 D x) / sD0 D x)) - 6 * σ (U0 D x) ^ 5 * F.D y) := by ring
  have hle : ‖(6 : ℂ_[p]) * σ (U0 D x) ^ 5 * F.D y‖ ≤ (p.val : ℝ) * ‖y‖ := by
    rw [hrew, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy_norm ▸ hDrhs) ?_)
    rw [norm_neg]; exact hQ_err.trans (le_mul_of_one_le_left (norm_nonneg y) hp1)
  rwa [norm_mul, h6U5, one_mul] at hle

/-- Helper for coordinate-basis slope bound given a scaled vector `(P0, P1)` of `σ ∘ markP` with
`‖P0‖ ≤ 1`, `‖P1‖ ≤ 1`, `m ≤ max ‖P0‖ ‖P1‖` (`0 < m`), and `‖F.D P0‖, ‖F.D P1‖ ≤ B` (`1 ≤ B`). -/
private lemma norm_D_coordFlag_slope_scaled {D : ℕ} (hD : 0 < D) (x : ℕ)
    {v : FinPlace (E0 D x)} {σ : E0 D x →+* ℂ_[p]}
    (hσ : ∀ y, ‖σ y‖ = v.abv y) (hngood : ¬ goodPrimeCond D x v.resPrime.val)
    {c P0 P1 : ℂ_[p]} (hc_ne : c ≠ 0)
    (hP0_eq : P0 = c * σ (markP D x 0)) (hP1_eq : P1 = c * σ (markP D x 1))
    (hP0_le : ‖P0‖ ≤ 1) (hP1_le : ‖P1‖ ≤ 1)
    {m B : ℝ} (hm_pos : 0 < m) (hm_le : m ≤ max ‖P0‖ ‖P1‖)
    (hB1 : 1 ≤ B) (hDP0 : ‖F.D P0‖ ≤ B) (hDP1 : ‖F.D P1‖ ≤ B) :
    ‖F.D (σ ((placeFlag hD x v).slope (markP D x)))‖ ≤ B / m := by
  unfold placeFlag; rw [dite_eq_right hngood]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  by_cases hle : v.abv (markP D x 1) ≤ v.abv (markP D x 0)
  · rw [ite_eq_left hle]
    have hP_le : ‖P1‖ ≤ ‖P0‖ := by
      rw [hP0_eq, hP1_eq, norm_mul, norm_mul, hσ, hσ]
      exact mul_le_mul_of_nonneg_left hle hc_pos.le
    have hm_P0 : m ≤ ‖P0‖ := by rwa [max_eq_left hP_le] at hm_le
    have hP0_pos : 0 < ‖P0‖ := lt_of_lt_of_le hm_pos hm_P0
    have hP0_ne : P0 ≠ 0 := norm_pos_iff.mp hP0_pos
    have h0_ne : σ (markP D x 0) ≠ 0 := fun h0 => hP0_ne (by rw [hP0_eq, h0, mul_zero])
    have ht_eq : σ (coordFlag0.slope (markP D x)) = P1 / P0 := by
      have h0 : coordFlag0.pivot (markP D x) = markP D x 0 := by simp [coordFlag0, UnimodFlag.pivot]
      have h1 : coordFlag0.cross (markP D x) = markP D x 1 := by simp [coordFlag0, UnimodFlag.cross]
      rw [UnimodFlag.slope, h0, h1, map_div₀, hP0_eq, hP1_eq, mul_div_mul_left _ _ hc_ne]
    have ht_le : ‖σ (coordFlag0.slope (markP D x))‖ ≤ 1 := by
      rw [ht_eq, norm_div, div_le_one hP0_pos]; exact hP_le
    have heq : P0 * σ (coordFlag0.slope (markP D x)) = P1 := by
      rw [ht_eq, mul_div_cancel₀ _ hP0_ne]
    have hq := TwoBand.Height.norm_mul_D_quotient_le F hP0_le ht_le heq
    have hrew : P0 * F.D (σ (coordFlag0.slope (markP D x))) =
        (P0 * F.D (σ (coordFlag0.slope (markP D x))) -
          (F.D P1 - σ (coordFlag0.slope (markP D x)) * F.D P0)) +
        (F.D P1 - σ (coordFlag0.slope (markP D x)) * F.D P0) := by ring
    have hle_mul : ‖P0 * F.D (σ (coordFlag0.slope (markP D x)))‖ ≤ B := by
      rw [hrew]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hq.trans hB1) ?_)
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDP1 ?_)
      rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht_le).trans hDP0
    rw [norm_mul] at hle_mul
    rw [le_div_iff₀ hm_pos]
    calc ‖F.D (σ (coordFlag0.slope (markP D x)))‖ * m
        ≤ ‖F.D (σ (coordFlag0.slope (markP D x)))‖ * ‖P0‖ :=
          mul_le_mul_of_nonneg_left hm_P0 (norm_nonneg _)
      _ = ‖P0‖ * ‖F.D (σ (coordFlag0.slope (markP D x)))‖ := mul_comm _ _
      _ ≤ B := hle_mul
  · rw [ite_eq_right hle]
    have hlt : v.abv (markP D x 0) < v.abv (markP D x 1) := not_le.mp hle
    have hP_lt : ‖P0‖ < ‖P1‖ := by
      rw [hP0_eq, hP1_eq, norm_mul, norm_mul, hσ, hσ]
      exact mul_lt_mul_of_pos_left hlt hc_pos
    have hm_P1 : m ≤ ‖P1‖ := by rwa [max_eq_right hP_lt.le] at hm_le
    have hP1_pos : 0 < ‖P1‖ := lt_of_lt_of_le hm_pos hm_P1
    have hP1_ne : P1 ≠ 0 := norm_pos_iff.mp hP1_pos
    have ht_eq : σ (coordFlag1.slope (markP D x)) = -P0 / P1 := by
      have h0 : coordFlag1.pivot (markP D x) = markP D x 1 := by simp [coordFlag1, UnimodFlag.pivot]
      have h1 : coordFlag1.cross (markP D x) = -markP D x 0 := by simp [coordFlag1, UnimodFlag.cross]
      rw [UnimodFlag.slope, h0, h1, map_div₀, map_neg, hP0_eq, hP1_eq,
        show -(c * σ (markP D x 0)) = c * -σ (markP D x 0) by ring, mul_div_mul_left _ _ hc_ne]
    have ht_le : ‖σ (coordFlag1.slope (markP D x))‖ ≤ 1 := by
      rw [ht_eq, norm_div, norm_neg, div_le_one hP1_pos]; exact hP_lt.le
    have heq : P1 * σ (coordFlag1.slope (markP D x)) = -P0 := by
      rw [ht_eq, mul_div_cancel₀ _ hP1_ne]
    have hq := TwoBand.Height.norm_mul_D_quotient_le F hP1_le ht_le heq
    have hDneg0 : ‖F.D (-P0)‖ ≤ B := norm_D_neg_le F (hP0_le.trans hB1) hDP0
    have hrew : P1 * F.D (σ (coordFlag1.slope (markP D x))) =
        (P1 * F.D (σ (coordFlag1.slope (markP D x))) -
          (F.D (-P0) - σ (coordFlag1.slope (markP D x)) * F.D P1)) +
        (F.D (-P0) - σ (coordFlag1.slope (markP D x)) * F.D P1) := by ring
    have hle_mul : ‖P1 * F.D (σ (coordFlag1.slope (markP D x)))‖ ≤ B := by
      rw [hrew]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hq.trans hB1) ?_)
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDneg0 ?_)
      rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht_le).trans hDP1
    rw [norm_mul] at hle_mul
    rw [le_div_iff₀ hm_pos]
    calc ‖F.D (σ (coordFlag1.slope (markP D x)))‖ * m
        ≤ ‖F.D (σ (coordFlag1.slope (markP D x)))‖ * ‖P1‖ :=
          mul_le_mul_of_nonneg_left hm_P1 (norm_nonneg _)
      _ = ‖P1‖ * ‖F.D (σ (coordFlag1.slope (markP D x)))‖ := mul_comm _ _
      _ ≤ B := hle_mul

/-- **Unified local Fontaine derivative lower bound at ALL finite places `v` of `E0 D x`**
for EVERY `D > 0`, EVERY `x : ℕ`, and EVERY `p₀ : ℕ`. -/
theorem placeD_le_val_D {D : ℕ} (hD : 0 < D) (x p₀ : ℕ)
    (v : FinPlace (E0 D x)) (hv : v.resPrime = p)
    (σ : E0 D x →+* ℂ_[p]) (hσ : ∀ y, ‖σ y‖ = v.abv y) :
    F.D (σ ((placeFlag hD x v).slope (markP D x))) = 0 ∨
      placeD hD x p₀ v ≤ TwoBand.Height.νR (F.D (σ ((placeFlag hD x v).slope (markP D x)))) := by
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have hi_norm : ‖σ (i0 D x)‖ = 1 := by rw [hσ]; exact abv_i0_eq_one hD x v
  have hζ_norm : ‖σ (zeta0 D x)‖ = 1 := by rw [hσ]; exact abv_zeta0_eq_one hD x v
  have hsD_le : ‖σ (sD0 D x)‖ ≤ 1 := by
    rw [hσ]; exact (FinPlace.isIntegral_iff _).mp (isIntegral_sD0 D x) v
  have hsM_le : ‖σ (sM0 D x)‖ ≤ 1 := by
    rw [hσ]; exact (FinPlace.isIntegral_iff _).mp (isIntegral_sM0 D x) v
  by_cases hbad : v.resPrime.val ∣ 6 * D
  · -- Case C: Bad prime `q ∣ 6 * D` (unified bound `‖F.D (σ t_v)‖ ≤ q ^ (4 + e/3 + m/2)`).
    have hngood : ¬ goodPrimeCond D x v.resPrime.val := fun h => h.1 hbad
    set e : ℝ := (padicValNat v.resPrime.val D : ℝ)
    set m : ℝ := (padicValNat v.resPrime.val (M_val D x) : ℝ)
    have h6_ge : (p.val : ℝ)⁻¹ ≤ ‖(6 : ℂ_[p])‖ := by
      have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
        OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
      by_cases h2 : p.val = 2
      · have h3_1 : ‖(3 : ℂ_[p])‖ = 1 := by
          have : v.abv (3 : E0 D x) = 1 := abv_natCast_eq_one_of_not_dvd v (by
            rw [show v.resPrime.val = 2 by rw [hv, h2]]; decide)
          simpa [← hσ, map_ofNat] using this
        have h6_eq : (6 : ℂ_[p]) = (p.val : ℂ_[p]) * 3 := by
          exact_mod_cast (show 6 = p.val * 3 by omega)
        rw [h6_eq, norm_mul, hnorm_p, h3_1, mul_one]
      · by_cases h3 : p.val = 3
        · have h2_1 : ‖(2 : ℂ_[p])‖ = 1 := by
            have : v.abv (2 : E0 D x) = 1 := abv_natCast_eq_one_of_not_dvd v (by
              rw [show v.resPrime.val = 3 by rw [hv, h3]]; decide)
            simpa [← hσ, map_ofNat] using this
          have h6_eq : (6 : ℂ_[p]) = 2 * (p.val : ℂ_[p]) := by
            exact_mod_cast (show 6 = 2 * p.val by omega)
          rw [h6_eq, norm_mul, h2_1, hnorm_p, one_mul]
        · have h6_1 : ‖(6 : ℂ_[p])‖ = 1 := by
            have hv3 : 3 < v.resPrime.val := by
              have hv2 := v.resPrime.property.two_le
              have hv_eq : v.resPrime.val = p.val := congrArg Subtype.val hv
              omega
            have h2v := abv_two_unit_of_gt_three hD x hv3
            have h3v := abv_three_unit_of_gt_three hD x hv3
            rw [show (6 : ℂ_[p]) = 2 * 3 by norm_num, norm_mul]
            have h2c : ‖(2 : ℂ_[p])‖ = 1 := by simpa [← hσ, map_ofNat] using h2v
            have h3c : ‖(3 : ℂ_[p])‖ = 1 := by simpa [← hσ, map_ofNat] using h3v
            rw [h2c, h3c, one_mul]
          rw [h6_1]; exact inv_le_one_of_one_le₀ hp1
    have hzz2_ge : (p.val : ℝ)⁻¹ ≤ ‖σ (zeta0 D x ^ 2 - zeta0 D x)‖ := by
      have hsq : ‖σ (zeta0 D x ^ 2 - zeta0 D x)‖ ^ 2 = ‖(3 : ℂ_[p])‖ := by
        have heq : (zeta0 D x ^ 2 - zeta0 D x) ^ 2 = -3 := by
          linear_combination zeta0_sq_add D x + (zeta0 D x - 2) * zeta0_cube D x
        rw [← norm_pow, ← map_pow, heq, map_neg, map_ofNat, norm_neg]
      have h3_ge : (p.val : ℝ)⁻¹ ≤ ‖(3 : ℂ_[p])‖ := by
        have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
          OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
        by_cases h3 : p.val = 3
        · have h3_eq : (3 : ℂ_[p]) = (p.val : ℂ_[p]) := by exact_mod_cast h3.symm
          rw [h3_eq, hnorm_p]
        · have h3_1 : ‖(3 : ℂ_[p])‖ = 1 := by
            have : v.abv (3 : E0 D x) = 1 := abv_natCast_eq_one_of_not_dvd v (fun hd =>
              h3 ((Nat.prime_three.eq_one_or_self_of_dvd p.val (hv ▸ hd)).resolve_left p.prop.ne_one))
            simpa [← hσ, map_ofNat] using this
          rw [h3_1]; exact inv_le_one_of_one_le₀ hp1
      have hinv_le : ((p.val : ℝ)⁻¹) ^ 2 ≤ (p.val : ℝ)⁻¹ := by
        rw [sq]; exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hp1)
      nlinarith [norm_nonneg (σ (zeta0 D x ^ 2 - zeta0 D x))]
    have hsM_eq : ‖σ (sM0 D x)‖ = (p.val : ℝ) ^ (-(m / 2)) := by
      dsimp [m]; rw [hσ, abv_sM0 hD, hv]
    have hDsD : ‖F.D (σ (sD0 D x))‖ ≤ (p.val : ℝ) ^ 2 := norm_D_sD0_le_p_sq F hD x σ hsD_le
    have hDζ : ‖F.D (σ (zeta0 D x))‖ ≤ (p.val : ℝ) := norm_D_zeta0_le_p F σ hζ_norm
    -- Pick `W ∈ {σ U0, σ U0⁻¹}` with `‖W‖ ≤ 1`, and get `p^{-e/6} ≤ ‖W‖ ≤ 1`.
    let W : ℂ_[p] := if ‖σ (U0 D x)‖ ≤ 1 then σ (U0 D x) else σ (U0 D x)⁻¹
    have hW_choice : W = σ (U0 D x) ∨ W = σ (U0 D x)⁻¹ := by
      dsimp [W]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hW_le : ‖W‖ ≤ 1 := by
      dsimp [W]; split_ifs with h1
      · exact h1
      · push Not at h1
        rw [map_inv₀, norm_inv]
        exact (inv_lt_one_of_one_lt₀ h1).le
    have hW_ge : (p.val : ℝ) ^ (-(e / 6)) ≤ ‖W‖ := by
      obtain ⟨hU_le, hUinv_le⟩ := abv_U0_and_inv_le hD x v
      have hU_ne : σ (U0 D x) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (U0_ne_zero hD x)
      have hU_pos : 0 < ‖σ (U0 D x)‖ := norm_pos_iff.mpr hU_ne
      have hr_pos : 0 < (p.val : ℝ) ^ (e / 6) := Real.rpow_pos_of_pos hp_pos _
      rw [Real.rpow_neg hp_pos.le]
      dsimp [W]; split_ifs
      · have h1 : ‖σ (U0 D x)⁻¹‖ ≤ (p.val : ℝ) ^ (e / 6) := by
          dsimp [e]; rw [hσ, ← hv]; exact hUinv_le
        rw [map_inv₀, norm_inv] at h1
        exact (inv_le_comm₀ hU_pos hr_pos).mp h1
      · have h1 : ‖σ (U0 D x)‖ ≤ (p.val : ℝ) ^ (e / 6) := by
          dsimp [e]; rw [hσ, ← hv]; exact hU_le
        rw [map_inv₀, norm_inv]
        exact (inv_le_inv₀ hr_pos hU_pos).mpr h1
    have hpoly := norm_D_of_poly_W F hD x σ hW_choice hW_le hi_norm hsD_le
      (by nlinarith : (1 : ℝ) ≤ (p.val : ℝ) ^ 2) hDsD
    set B_W : ℝ := (p.val : ℝ) ^ (3 + e / 3 + m / 2)
    have hBW_ge_p : (p.val : ℝ) ≤ B_W := by
      dsimp [B_W]
      have hem_nn : 0 ≤ e / 3 + m / 2 := by positivity
      calc (p.val : ℝ) = (p.val : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p.val : ℝ) ^ (3 + e / 3 + m / 2) :=
            Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hBW_ge1 : 1 ≤ B_W := hp1.trans hBW_ge_p
    have hDW : ‖F.D W‖ ≤ B_W := by
      have hW2_ge : (p.val : ℝ) ^ (-(e / 3)) ≤ ‖W‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _) hW_ge 2
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le] at h1
        convert h1 using 2; push_cast; ring
      have hcoeff_ge : (p.val : ℝ) ^ (-(1 + e / 3 + m / 2)) ≤
          ‖(6 : ℂ_[p])‖ * ‖W‖ ^ 2 * ‖σ (sM0 D x)‖ := by
        rw [hsM_eq]
        have hprod : (p.val : ℝ)⁻¹ * (p.val : ℝ) ^ (-(e / 3)) * (p.val : ℝ) ^ (-(m / 2)) =
            (p.val : ℝ) ^ (-(1 + e / 3 + m / 2)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
          congr 1; ring
        rw [← hprod]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h6_ge hW2_ge (Real.rpow_nonneg hp_pos.le _) (norm_nonneg _))
          (Real.rpow_nonneg hp_pos.le _)
      have hstep : (p.val : ℝ) ^ (-(1 + e / 3 + m / 2)) * ‖F.D W‖ ≤ (p.val : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_right hcoeff_ge (norm_nonneg _)).trans hpoly
      have hfac_pos : 0 < (p.val : ℝ) ^ (1 + e / 3 + m / 2) := Real.rpow_pos_of_pos hp_pos _
      have hmul := mul_le_mul_of_nonneg_left hstep hfac_pos.le
      rw [← mul_assoc, ← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      refine hmul.trans (le_of_eq ?_)
      dsimp [B_W]
      rw [← Real.rpow_natCast (p.val : ℝ) 2, ← Real.rpow_add hp_pos]
      congr 1; push_cast; ring
    have hDζ_B : ‖F.D (σ (zeta0 D x))‖ ≤ B_W := hDζ.trans hBW_ge_p
    have hDζ2_B : ‖F.D (σ (zeta0 D x) ^ 2)‖ ≤ B_W := by
      rw [sq]; exact norm_D_mul_le_bound F hζ_norm.le hζ_norm.le hBW_ge1 hDζ_B hDζ_B
    have hD1_B : ‖F.D (1 : ℂ_[p])‖ ≤ B_W :=
      (by simpa using TwoBand.Height.norm_D_natCast_le_one F 1 : ‖F.D (1 : ℂ_[p])‖ ≤ 1).trans hBW_ge1
    have hDt : ‖F.D (σ ((placeFlag hD x v).slope (markP D x)))‖ ≤
        (p.val : ℝ) ^ (4 + e / 3 + m / 2) := by
      have hBdiv : B_W / (p.val : ℝ)⁻¹ = (p.val : ℝ) ^ (4 + e / 3 + m / 2) := by
        dsimp [B_W]
        rw [div_inv_eq_mul, ← Real.rpow_add_one hp_pos.ne']
        congr 1; ring
      rw [← hBdiv]
      by_cases hU1 : ‖σ (U0 D x)‖ ≤ 1
      · have hW_eq : W = σ (U0 D x) := by dsimp [W]; rw [ite_eq_left hU1]
        set P0 : ℂ_[p] := 1 - W
        set P1 : ℂ_[p] := σ (zeta0 D x) - σ (zeta0 D x) ^ 2 * W
        have hP0_eq : P0 = 1 * σ (markP D x 0) := by dsimp [P0]; rw [hW_eq]; simp [markP]
        have hP1_eq : P1 = 1 * σ (markP D x 1) := by dsimp [P1]; rw [hW_eq]; simp [markP]
        have hP0_le : ‖P0‖ ≤ 1 := by
          dsimp [P0]; rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (by rwa [norm_neg]))
        have hP1_le : ‖P1‖ ≤ 1 := by
          dsimp [P1]; rw [sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hζ_norm.le ?_)
          rw [norm_neg, norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact hW_le
        have hmax_ge : (p.val : ℝ)⁻¹ ≤ max ‖P0‖ ‖P1‖ := by
          have hrel : σ (zeta0 D x) ^ 2 * P0 - P1 = σ (zeta0 D x ^ 2 - zeta0 D x) := by
            dsimp [P0, P1]; simp only [map_sub, map_pow]; ring
          refine hzz2_ge.trans ?_
          rw [← hrel, sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact le_max_left _ _
          · rw [norm_neg]; exact le_max_right _ _
        have hDP0 : ‖F.D P0‖ ≤ B_W :=
          norm_D_sub_le_bound F (by rw [norm_one]; exact hBW_ge1) (hW_le.trans hBW_ge1) hD1_B hDW
        have hDP1 : ‖F.D P1‖ ≤ B_W := by
          have hDprod : ‖F.D (σ (zeta0 D x) ^ 2 * W)‖ ≤ B_W :=
            norm_D_mul_le_bound F (by rw [norm_pow, hζ_norm, one_pow]) hW_le hBW_ge1 hDζ2_B hDW
          have hprod_le1 : ‖σ (zeta0 D x) ^ 2 * W‖ ≤ 1 := by
            rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact hW_le
          exact norm_D_sub_le_bound F (hζ_norm.le.trans hBW_ge1) (hprod_le1.trans hBW_ge1)
            hDζ_B hDprod
        exact norm_D_coordFlag_slope_scaled F hD x hσ hngood one_ne_zero hP0_eq hP1_eq
          hP0_le hP1_le (inv_pos.mpr hp_pos) hmax_ge hBW_ge1 hDP0 hDP1
      · have hW_eq : W = σ (U0 D x)⁻¹ := by dsimp [W]; rw [ite_eq_right hU1]
        push Not at hU1
        have hW_lt1 : ‖W‖ < 1 := by rw [hW_eq, map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ hU1
        have hU_ne : σ (U0 D x) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (U0_ne_zero hD x)
        have hW_ne : W ≠ 0 := by rw [hW_eq, map_inv₀]; exact inv_ne_zero hU_ne
        set P0 : ℂ_[p] := W - 1
        set P1 : ℂ_[p] := σ (zeta0 D x) * W - σ (zeta0 D x) ^ 2
        have hP0_eq : P0 = W * σ (markP D x 0) := by
          dsimp [P0]; simp only [markP, Matrix.cons_val_zero, map_sub, map_one]
          rw [mul_sub, mul_one, hW_eq, map_inv₀, inv_mul_cancel₀ hU_ne]
        have hP1_eq : P1 = W * σ (markP D x 1) := by
          dsimp [P1]; simp only [markP, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul, map_pow]
          rw [mul_sub, show W * (σ (zeta0 D x) ^ 2 * σ (U0 D x)) =
            σ (zeta0 D x) ^ 2 * (W * σ (U0 D x)) by ring, hW_eq, map_inv₀,
            inv_mul_cancel₀ hU_ne, mul_one, mul_comm]
        have hP0_eq1 : ‖P0‖ = 1 := by
          apply le_antisymm
          · dsimp [P0]; rw [sub_eq_add_neg]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hW_le (by simp))
          · have h1 : (1 : ℂ_[p]) = W - P0 := by dsimp [P0]; ring
            have htri := IsUltrametricDist.norm_add_le_max W (-P0)
            rw [← sub_eq_add_neg, ← h1, norm_one, norm_neg] at htri
            rcases le_max_iff.mp htri with hbad | hok
            · linarith
            · exact hok
        have hP1_le : ‖P1‖ ≤ 1 := by
          dsimp [P1]; rw [sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_mul, hζ_norm, one_mul]; exact hW_le
          · rw [norm_neg, norm_pow, hζ_norm, one_pow]
        have hmax_ge : (p.val : ℝ)⁻¹ ≤ max ‖P0‖ ‖P1‖ :=
          (inv_le_one_of_one_le₀ hp1).trans (hP0_eq1 ▸ le_max_left _ _)
        have hDP0 : ‖F.D P0‖ ≤ B_W :=
          norm_D_sub_le_bound F (hW_le.trans hBW_ge1) (by rw [norm_one]; exact hBW_ge1) hDW hD1_B
        have hDP1 : ‖F.D P1‖ ≤ B_W := by
          have hDprod : ‖F.D (σ (zeta0 D x) * W)‖ ≤ B_W :=
            norm_D_mul_le_bound F hζ_norm.le hW_le hBW_ge1 hDζ_B hDW
          have hprod_le1 : ‖σ (zeta0 D x) * W‖ ≤ 1 := by
            rw [norm_mul, hζ_norm, one_mul]; exact hW_le
          have hζ2_le1 : ‖σ (zeta0 D x) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ_norm, one_pow]
          exact norm_D_sub_le_bound F (hprod_le1.trans hBW_ge1) (hζ2_le1.trans hBW_ge1)
            hDprod hDζ2_B
        exact norm_D_coordFlag_slope_scaled F hD x hσ hngood hW_ne hP0_eq hP1_eq
          hP0_eq1.le hP1_le (inv_pos.mpr hp_pos) hmax_ge hBW_ge1 hDP0 hDP1
    refine to_νR_of_norm_D_le F hDt ?_
    rw [Real.log_rpow hp_pos]
    unfold placeD
    rw [ite_eq_right hngood, ite_eq_left hbad]
    dsimp [e, m]; rw [hv]; linarith
  · -- Cases A & B: `¬ v.resPrime.val ∣ 6 * D`.
    obtain ⟨hp3, hndD⟩ := gt_three_and_not_dvd_D_of_not_dvd_6D v.resPrime.property hbad
    have h2_norm : ‖(2 : ℂ_[p])‖ = 1 := by
      simpa [← hσ, map_ofNat] using abv_two_unit_of_gt_three hD x hp3
    have h3_norm : ‖(3 : ℂ_[p])‖ = 1 := by
      simpa [← hσ, map_ofNat] using abv_three_unit_of_gt_three hD x hp3
    have h6_norm : ‖(6 : ℂ_[p])‖ = 1 := by
      rw [show (6 : ℂ_[p]) = 2 * 3 by norm_num, norm_mul, h2_norm, h3_norm, one_mul]
    have hsD_norm : ‖σ (sD0 D x)‖ = 1 := by rw [hσ]; exact abv_sD0_eq_one_of_not_dvd hD x hndD
    have hδ_norm : ‖σ (delta0 D x)‖ = 1 := by rw [hσ]; exact abv_delta0_eq_one_of_not_dvd hD x hndD
    have hU_norm : ‖σ (U0 D x)‖ = 1 := by rw [hσ]; exact abv_U0_eq_one_of_not_dvd hD x hndD
    have hDζ : ‖F.D (σ (zeta0 D x))‖ ≤ 1 := norm_D_zeta0_of_ne_three F σ h3_norm hζ_norm.le
    have hDsD : ‖F.D (σ (sD0 D x))‖ ≤ 1 := norm_D_sD0_le_one F σ h2_norm hsD_norm
    have hDsD_inv : ‖F.D (σ (sD0 D x)⁻¹)‖ ≤ 1 := norm_D_sD0_inv_le_one F σ hsD_norm hDsD
    by_cases hdiv : v.resPrime.val ∣ M_val D x
    · -- Case A: Good prime `q ∤ 6 * D, q ∣ M`!
      have hgood : goodPrimeCond D x v.resPrime.val := ⟨hbad, hdiv⟩
      set j0 := placeMuIdx hD x hgood
      have hspec := placeMuIdx_spec hD x hgood
      have hfl : placeFlag hD x v = flagSix j0 := by unfold placeFlag; rw [dite_eq_left hgood]
      set y : ℂ_[p] := σ (U0 D x - mu6 D x j0)
      have hy_norm : ‖y‖ = ‖σ (sM0 D x)‖ := by
        rw [hσ, hσ]; exact abv_U0_sub_mu6_eq_sM0 hD x hbad hspec
      have hy_le : ‖y‖ ≤ 1 := hy_norm.le.trans hsM_le
      have hDy : ‖F.D y‖ ≤ (p.val : ℝ) * ‖y‖ :=
        norm_D_U0_sub_mu6_le F hD x v hv hgood σ hσ hζ_norm hU_norm hδ_norm hsD_norm hsM_le
          h2_norm h6_norm hDζ hDsD_inv j0 hspec
      have hDc := norm_D_crossCoeff6_le_one F σ hζ_norm hDζ j0
      have hDu := norm_D_pivotConst6_le_one F σ hζ_norm hDζ j0
      have hDv := norm_D_pivotLin6_le_one F σ hζ_norm hDζ j0
      have hlin_norm : ‖σ (pivotLin6 D x j0)‖ ≤ 1 := by
        rw [hσ]; exact (FinPlace.isIntegral_iff _).mp (isIntegral_pivotLin6 D x j0) v
      have hc_norm : ‖σ (crossCoeff6 D x j0)‖ = 1 := by
        rw [hσ]; exact abv_crossCoeff6_eq_one hD x hp3 j0
      have hu_norm : ‖σ (pivotConst6 D x j0)‖ = 1 := by
        rw [hσ]; exact abv_pivotConst6_eq_one hD x hp3 j0
      set A : ℂ_[p] := σ ((flagSix j0).cross (markP D x))
      set B : ℂ_[p] := σ ((flagSix j0).pivot (markP D x))
      set t : ℂ_[p] := σ ((flagSix j0).slope (markP D x))
      obtain ⟨hpiv_v, _, hsl_v⟩ := flagSix_contact_at_place hD x hbad hspec
      have hB_norm : ‖B‖ = 1 := by rw [hσ]; exact hpiv_v
      have ht_norm : ‖t‖ = ‖y‖ := by rw [hσ, hsl_v, hy_norm, hσ]
      have hy_le_py : ‖y‖ ≤ (p.val : ℝ) * ‖y‖ := le_mul_of_one_le_left (norm_nonneg y) hp1
      have hDA : ‖F.D A‖ ≤ (p.val : ℝ) * ‖y‖ := by
        have hAeq : A = σ (crossCoeff6 D x j0) * y := by
          dsimp [A, y]; rw [flagSix_cross_markP, map_mul]
        rw [hAeq]; exact norm_D_mul_sharp F hc_norm.le hDc hy_le_py hDy
      have hDB : ‖F.D B‖ ≤ max 1 ((p.val : ℝ) * ‖y‖) := by
        have hBeq : B = σ (pivotConst6 D x j0) + σ (pivotLin6 D x j0) * y := by
          dsimp [B, y]; rw [flagSix_pivot_markP, map_add, map_mul]
        rw [hBeq]
        have hDlin_y := norm_D_mul_sharp F hlin_norm hDv hy_le_py hDy
        have hprod_le : ‖σ (pivotLin6 D x j0) * y‖ ≤ 1 := by
          rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg y) hlin_norm).trans hy_le
        exact norm_D_add_le F (hu_norm.le.trans (le_max_left _ _))
          (hprod_le.trans (le_max_left _ _))
          (hDu.trans (le_max_left _ _)) (hDlin_y.trans (le_max_right _ _))
      have hBtA : B * t = A := by
        dsimp [A, B, t]
        rw [← map_mul, UnimodFlag.slope, mul_div_cancel₀ _ (by
          intro h0; rw [h0, map_zero] at hpiv_v; norm_num at hpiv_v)]
      have hDt : ‖F.D t‖ ≤ (p.val : ℝ) * ‖y‖ := by
        have hmul := F.D_mul B t
        rw [hBtA, hB_norm, ht_norm, one_mul] at hmul
        have hrew : B * F.D t = (F.D A - t * F.D B) - (F.D A - B * F.D t - t * F.D B) := by ring
        have hle : ‖B * F.D t‖ ≤ (p.val : ℝ) * ‖y‖ := by
          rw [hrew, sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [sub_eq_add_neg]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDA ?_)
            rw [norm_neg, norm_mul, ht_norm]
            have hle_p : ‖y‖ * ‖F.D B‖ ≤ ‖y‖ * max 1 ((p.val : ℝ) * ‖y‖) :=
              mul_le_mul_of_nonneg_left hDB (norm_nonneg _)
            refine hle_p.trans ?_
            rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
            refine max_le (by rw [mul_one]; exact hy_le_py) ?_
            rw [show ‖y‖ * ((p.val : ℝ) * ‖y‖) = ((p.val : ℝ) * ‖y‖) * ‖y‖ by ring]
            exact mul_le_of_le_one_right (by positivity) hy_le
          · rw [norm_neg]; exact hmul.trans hy_le_py
        rwa [norm_mul, hB_norm, one_mul] at hle
      rw [hfl]
      have hy_pos : 0 < ‖y‖ := by
        rw [hy_norm]; exact norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (sM0_ne_zero hD x))
      have hlog_py : -Real.log ((p.val : ℝ) * ‖y‖) =
          ((padicValNat v.resPrime.val (M_val D x) : ℝ) / 2) * Real.log v.resPrime.val -
            Real.log v.resPrime.val := by
        rw [Real.log_mul hp_pos.ne' hy_pos.ne', hy_norm, hσ, abv_sM0 hD,
          Real.log_rpow (by exact_mod_cast v.resPrime.property.pos), hv]
        ring
      refine to_νR_of_norm_D_le F hDt ?_
      rw [hlog_py]
      unfold placeD; rw [ite_eq_left hgood]
      by_cases hp0_eq : v.resPrime.val = p₀
      · rw [ite_eq_left hp0_eq, hp0_eq]
      · rw [ite_eq_right hp0_eq]
        have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
        have hord : (1 : ℝ) ≤ (padicValNat v.resPrime.val (M_val D x) : ℝ) := by
          exact_mod_cast one_le_padicValNat_of_dvd (M_val_ne_zero hD x) hdiv
        have hlogp : 0 ≤ Real.log v.resPrime.val :=
          Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
        nlinarith
    · -- Case B: Unramified (`q ∤ 6 * D, q ∤ M`), `placeD = 0`!
      have hngood : ¬ goodPrimeCond D x v.resPrime.val := fun h => hdiv h.2
      have hsM_norm : ‖σ (sM0 D x)‖ = 1 := by
        rw [hσ, abv_sM0 hD]
        have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
        rw [padicValNat.eq_zero_of_not_dvd hdiv]; simp
      have hDU : ‖F.D (σ (U0 D x))‖ ≤ 1 := by
        have h := norm_D_of_poly_W F hD x σ (Or.inl rfl) hU_norm.le hi_norm hsD_norm.le le_rfl hDsD
        rwa [h6_norm, hU_norm, one_pow, hsM_norm, one_mul, one_mul, one_mul] at h
      have hP0_eq : σ (markP D x 0) = 1 - σ (U0 D x) := by simp [markP]
      have hP1_eq : σ (markP D x 1) = σ (zeta0 D x) - σ (zeta0 D x) ^ 2 * σ (U0 D x) := by
        simp [markP]
      have hP0_le : ‖σ (markP D x 0)‖ ≤ 1 := by
        rw [hP0_eq, sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (by rw [norm_neg]; exact hU_norm.le))
      have hP1_le : ‖σ (markP D x 1)‖ ≤ 1 := by
        rw [hP1_eq, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hζ_norm.le ?_)
        rw [norm_neg, norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact hU_norm.le
      have hDP0 : ‖F.D (σ (markP D x 0))‖ ≤ 1 := by
        rw [hP0_eq]
        exact norm_D_sub_le_bound F (by simp) hU_norm.le
          (by simpa using TwoBand.Height.norm_D_natCast_le_one F 1) hDU
      have hDP1 : ‖F.D (σ (markP D x 1))‖ ≤ 1 := by
        rw [hP1_eq]
        have hDζ2 : ‖F.D (σ (zeta0 D x) ^ 2)‖ ≤ 1 := by
          rw [sq]; exact norm_D_mul_le_bound F hζ_norm.le hζ_norm.le le_rfl hDζ hDζ
        have hDprod : ‖F.D (σ (zeta0 D x) ^ 2 * σ (U0 D x))‖ ≤ 1 :=
          norm_D_mul_le_bound F (by rw [norm_pow, hζ_norm, one_pow]) hU_norm.le le_rfl hDζ2 hDU
        exact norm_D_sub_le_bound F hζ_norm.le
          (by rw [norm_mul, norm_pow, hζ_norm, hU_norm]; norm_num) hDζ hDprod
      have hmax_ge : (1 : ℝ) ≤ max ‖σ (markP D x 0)‖ ‖σ (markP D x 1)‖ := by
        have hrel : σ (zeta0 D x) ^ 2 * σ (markP D x 0) - σ (markP D x 1) =
            σ (zeta0 D x ^ 2 - zeta0 D x) := by
          rw [hP0_eq, hP1_eq, map_sub, map_pow]; ring
        have hzz1 : ‖σ (zeta0 D x ^ 2 - zeta0 D x)‖ = 1 := by
          have hsq : ‖σ (zeta0 D x ^ 2 - zeta0 D x)‖ ^ 2 = 1 := by
            have heq : (zeta0 D x ^ 2 - zeta0 D x) ^ 2 = -3 := by
              linear_combination zeta0_sq_add D x + (zeta0 D x - 2) * zeta0_cube D x
            rw [← norm_pow, ← map_pow, heq, map_neg, map_ofNat, norm_neg, h3_norm]
          nlinarith [norm_nonneg (σ (zeta0 D x ^ 2 - zeta0 D x))]
        rw [← hzz1, ← hrel, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact le_max_left _ _
        · rw [norm_neg]; exact le_max_right _ _
      have hDt := norm_D_coordFlag_slope_scaled F hD x hσ hngood one_ne_zero
        (one_mul _).symm (one_mul _).symm hP0_le hP1_le zero_lt_one hmax_ge le_rfl hDP0 hDP1
      rw [div_one] at hDt
      refine to_νR_of_norm_D_le F hDt ?_
      unfold placeD; rw [ite_eq_right hngood, ite_eq_right hbad, Real.log_one, neg_zero]

end LocalDerivativeBounds

/-! ## Section 5 · Total Flag Mass at `p₀` and Half-Mass Stability -/

/-- Finite set of bad/active primes `{q ∣ 6 * D} ∪ {q ∣ M_val D x}` for `(D, x)`. -/
def badPrimesQuad {D : ℕ} (_hD : 0 < D) (x : ℕ) : Finset Nat.Primes :=
  let P : Finset ℕ := (6 * D).primeFactors ∪ (M_val D x).primeFactors
  (P.filter Nat.Prime).attach.image fun q => ⟨q.1, (Finset.mem_filter.mp q.2).2⟩

lemma not_mem_badPrimesQuad_iff {D : ℕ} (hD : 0 < D) (x : ℕ) {q : Nat.Primes}
    (hq : q ∉ badPrimesQuad hD x) :
    ¬ q.val ∣ 6 * D ∧ ¬ q.val ∣ M_val D x := by
  have hmem : ∀ h : q.val ∣ 6 * D ∨ q.val ∣ M_val D x, q ∈ badPrimesQuad hD x := fun h => by
    refine Finset.mem_image.mpr ⟨⟨q.val, Finset.mem_filter.mpr ⟨?_, q.property⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩
    rcases h with h1 | h2
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨q.property, h1, by positivity⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨q.property, h2, M_val_ne_zero hD x⟩)
  exact ⟨fun h1 => hq (hmem (Or.inl h1)), fun h2 => hq (hmem (Or.inr h2))⟩

lemma hasFiniteSupport_placeWeight {D : ℕ} (hD : 0 < D) (x p₀ : ℕ) :
    Function.HasFiniteSupport (fun v : FinPlace (E0 D x) =>
      v.place.weight * placeWeight hD x p₀ v) := by
  let V : Finset (FinPlace (E0 D x)) :=
    (badPrimesQuad hD x).biUnion fun q => pPlaces (E0 D x) q.val
  refine V.finite_toSet.subset fun v hv => ?_
  simp only [Function.mem_support, ne_eq] at hv
  have hmem : v.resPrime ∈ badPrimesQuad hD x := by
    by_contra hnot
    obtain ⟨_, hndM⟩ := not_mem_badPrimesQuad_iff hD x hnot
    have hw0 : placeWeight hD x p₀ v = 0 := by
      unfold placeWeight; exact ite_eq_right fun h => hndM h.2
    exact hv (by rw [hw0, mul_zero])
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v.resPrime, hmem, mem_pPlaces.mpr rfl⟩)

/-- Exact total flag weight above the target prime `p₀` (`p₀ ∤ 6 * D`, `p₀ ∣ M_val D x`):
`∑_{v ∣ p₀} n_v w_v = (7 / 16) * (ord_{p₀}(M) * log p₀)`. -/
theorem total_weight_at_p0 {D x p₀ : ℕ} (hD : 0 < D)
    (hp₀ : p₀.Prime) (hp₀_good : ¬ p₀ ∣ 6 * D) (hp₀_dvd : p₀ ∣ M_val D x) :
    ∑ v ∈ pPlaces (E0 D x) p₀, v.place.weight * placeWeight hD x p₀ v =
      (7 / 16 : ℝ) * ((padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ)) := by
  have : Fact p₀.Prime := ⟨hp₀⟩
  obtain ⟨hplus, hminus⟩ := sum_weight_classes_eq_half hD x p₀ ⟨hp₀_good, hp₀_dvd⟩
  set c0 : ℝ := ((padicValNat p₀ (M_val D x) : ℝ) / 2) * Real.log (p₀ : ℝ)
  have hval : ∀ v ∈ pPlaces (E0 D x) p₀,
      v.place.weight * placeWeight hD x p₀ v =
      (if v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1 then v.place.weight * c0 else 0) +
      (if v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1 then
        v.place.weight * ((3 / 4 : ℝ) * c0) else 0) := by
    intro v hv
    have hv0 : v.resPrime.val = p₀ := mem_pPlaces.mp hv
    have hgood : goodPrimeCond D x v.resPrime.val := ⟨hv0 ▸ hp₀_good, hv0 ▸ hp₀_dvd⟩
    have hspec := placeMuIdx_spec hD x hgood
    obtain ⟨hshort, hlong⟩ := mu6_class_iff hD x hgood.1 hspec
    unfold placeWeight
    rw [ite_eq_left hgood, ite_eq_left hv0, hv0]
    by_cases h1 : v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1
    · have hj : (placeMuIdx hD x hgood).val < 3 := hshort.mpr h1
      have h2 : ¬ v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1 :=
        fun hm => absurd (hlong.mpr hm) (by omega)
      simp [h1, h2, c0]
    · have hj : 3 ≤ (placeMuIdx hD x hgood).val := by
        by_contra hlt; exact h1 (hshort.mp (by omega))
      have h2 : v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1 := hlong.mp hj
      simp [h1, h2, c0]
  rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_mul, ← Finset.sum_mul, hplus, hminus]
  dsimp [c0]; ring

theorem total_flag_mass_ge {D x p₀ : ℕ} (hD : 0 < D)
    (hp₀ : p₀.Prime) (hp₀_good : ¬ p₀ ∣ 6 * D) (hp₀_dvd : p₀ ∣ M_val D x) :
    (7 / 16 : ℝ) * ((padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ)) ≤
      ∑ᶠ v : FinPlace (E0 D x), v.place.weight * placeWeight hD x p₀ v := by
  have : Fact p₀.Prime := ⟨hp₀⟩
  rw [← total_weight_at_p0 hD hp₀ hp₀_good hp₀_dvd]
  let S := (hasFiniteSupport_placeWeight hD x p₀).toFinset ∪ pPlaces (E0 D x) p₀
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun v hv =>
    Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hv))]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun v _ _ =>
    mul_nonneg v.place.weight_pos.le (placeWeight_nonneg hD x p₀ v)

/-- **Half-mass stability for `M = x² + D`** under the simple threshold
`4 * log M + 4 * log D + 240 ≤ 7 * (ord_{p₀}(M) * log p₀)`. -/
theorem half_mass_stability {D x p₀ : ℕ} (hD : 0 < D) (hx : D ≤ 2 * x)
    (hp₀ : p₀.Prime) (hp₀_good : ¬ p₀ ∣ 6 * D) (hp₀_dvd : p₀ ∣ M_val D x)
    (hstab : 4 * Real.log (M_val D x : ℝ) + 4 * Real.log (D : ℝ) + 240 ≤
      7 * ((padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ)))
    (z : Fin 2 → (E0 D x)) (hz : z ≠ 0) :
    (∑ᶠ v : FinPlace (E0 D x),
      if (placeFlag hD x v).cross z = 0 then v.place.weight * placeWeight hD x p₀ v else 0) +
      (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) ≤
      (∑ᶠ v : FinPlace (E0 D x), v.place.weight * placeWeight hD x p₀ v) / 2 := by
  have hx1 : 1 ≤ x := by omega
  have htot := total_flag_mass_ge hD hp₀ hp₀_good hp₀_dvd
  have hR : TwoBand.Height.intervalMass (2 / 5) (9 / 5) +
      TwoBand.Height.intervalMass (4 / 5) (3 / 2) = 91 / 36 := TwoBand.Height.R_total_val
  have haligned_le :
      (∑ᶠ v : FinPlace (E0 D x),
        if (placeFlag hD x v).cross z = 0 then v.place.weight * placeWeight hD x p₀ v else 0) ≤
      (1 / 8 : ℝ) * Real.log (M_val D x : ℝ) + (1 / 8 : ℝ) * Real.log (D : ℝ) + 9 / 2 := by
    by_cases hex : ∃ j : Fin 6, (flagSix j).cross z = 0
    · obtain ⟨j₀, hj₀⟩ := hex
      have hz_prop : ∃ lam : E0 D x, lam ≠ 0 ∧ z = lam • (flagSix j₀).alphaK (E0 D x) := by
        refine ⟨(flagSix j₀).pivot z, ?_, ?_⟩
        · intro hp0; apply hz; funext i
          rw [(flagSix j₀).coords z i, hp0, hj₀, zero_mul, zero_mul, add_zero]; rfl
        · funext i; rw [(flagSix j₀).coords z i, hj₀, zero_mul, add_zero]; rfl
      obtain ⟨lam, hlam_ne, hzeq⟩ := hz_prop
      have hdet_ne : markP D x 0 * (flagSix j₀).alphaK (E0 D x) 1 -
          markP D x 1 * (flagSix j₀).alphaK (E0 D x) 0 ≠ 0 := by
        have hrew : markP D x 0 * (flagSix j₀).alphaK (E0 D x) 1 -
            markP D x 1 * (flagSix j₀).alphaK (E0 D x) 0 = -((flagSix j₀).cross (markP D x)) := by
          unfold UnimodFlag.alphaK UnimodFlag.cross; ring
        rw [hrew, neg_ne_zero]; exact markP_cross_flagSix_ne_zero hD hx1 j₀ 1
      have hterm_le : ∀ v : FinPlace (E0 D x),
          (if (placeFlag hD x v).cross z = 0 then v.place.weight * placeWeight hD x p₀ v else 0) ≤
          (3 / 2 : ℝ) * (v.place.weight * localContact v (markP D x) ((flagSix j₀).alphaK (E0 D x))) := by
        intro v
        have hlc_nn := localContact_nonneg v hdet_ne
        by_cases hcz : (placeFlag hD x v).cross z = 0
        · rw [ite_eq_left hcz]
          by_cases hgood : goodPrimeCond D x v.resPrime.val
          · have hfl : placeFlag hD x v = flagSix (placeMuIdx hD x hgood) := by
              unfold placeFlag; rw [dite_eq_left hgood]
            have hcross_eq0 : (flagSix (placeMuIdx hD x hgood)).cross
                ((flagSix j₀).alphaK (E0 D x)) = 0 := by
              rw [hfl, hzeq] at hcz
              have hsmul : (flagSix (placeMuIdx hD x hgood)).cross
                  (lam • (flagSix j₀).alphaK (E0 D x)) =
                  lam * (flagSix (placeMuIdx hD x hgood)).cross ((flagSix j₀).alphaK (E0 D x)) := by
                unfold UnimodFlag.cross; simp; ring
              rw [hsmul] at hcz
              exact (mul_eq_zero.mp hcz).resolve_left hlam_ne
            have hidx_eq : placeMuIdx hD x hgood = j₀ := by
              by_contra hne
              have hint_det : ((flagSix (placeMuIdx hD x hgood)).α 0 * (flagSix j₀).α 1 -
                  (flagSix (placeMuIdx hD x hgood)).α 1 * (flagSix j₀).α 0 : ℤ) ≠ 0 := by
                generalize placeMuIdx hD x hgood = a at hne ⊢
                fin_cases a <;> fin_cases j₀ <;> first | exact absurd rfl hne | decide
              have hcast0 : (((flagSix (placeMuIdx hD x hgood)).α 0 * (flagSix j₀).α 1 -
                  (flagSix (placeMuIdx hD x hgood)).α 1 * (flagSix j₀).α 0 : ℤ) : E0 D x) = 0 := by
                simpa [UnimodFlag.cross, UnimodFlag.alphaK] using hcross_eq0
              exact hint_det (Int.cast_eq_zero.mp hcast0)
            have hlc_eq : localContact v (markP D x) ((flagSix j₀).alphaK (E0 D x)) =
                placeC hD x v := by
              have hspec := placeMuIdx_spec hD x hgood
              obtain ⟨hpiv_v, _, hslope⟩ := flagSix_contact_at_place hD x hgood.1 hspec
              have hpiv_ne : (flagSix j₀).pivot (markP D x) ≠ 0 := fun h0 => by
                rw [← hidx_eq] at h0; rw [h0, map_zero] at hpiv_v; norm_num at hpiv_v
              have hcross_ne : (flagSix j₀).cross (markP D x) ≠ 0 := by
                have h := markP_cross_flagSix_ne_zero hD hx1 j₀ 1
                simpa using h
              have hsl_le : v.abv ((flagSix j₀).slope (markP D x)) ≤ 1 := by
                rw [← hidx_eq, hslope, ← abv_U0_sub_mu6_eq_sM0 hD x hgood.1 hspec]; exact hspec.le
              have hlc_u := localContact_unimodFlag v (flagSix j₀) hpiv_ne hcross_ne hsl_le
              rw [hlc_u, ← hidx_eq, hslope, abv_sM0 hD,
                Real.log_rpow (by exact_mod_cast v.resPrime.property.pos)]
              unfold placeC; rw [ite_eq_left hgood]; ring
            rw [hlc_eq]
            have hw_le := placeWeight_le_three_halves_placeC hD x p₀ v
            have hwn : 0 ≤ v.place.weight := v.place.weight_pos.le
            nlinarith
          · have hw0 : placeWeight hD x p₀ v = 0 := by unfold placeWeight; rw [ite_eq_right hgood]
            rw [hw0, mul_zero]
            exact mul_nonneg (by norm_num) (mul_nonneg v.place.weight_pos.le hlc_nn)
        · rw [ite_eq_right hcz]
          exact mul_nonneg (by norm_num) (mul_nonneg v.place.weight_pos.le hlc_nn)
      have hsupp_lhs : Function.HasFiniteSupport (fun v : FinPlace (E0 D x) =>
          if (placeFlag hD x v).cross z = 0 then v.place.weight * placeWeight hD x p₀ v else 0) :=
        (hasFiniteSupport_placeWeight hD x p₀).subset fun v hv => by
          simp only [Function.mem_support, ne_eq] at hv ⊢
          intro h0; apply hv; split_ifs <;> simp [h0]
      have hsupp_rhs : Function.HasFiniteSupport (fun v : FinPlace (E0 D x) =>
          v.place.weight * localContact v (markP D x) ((flagSix j₀).alphaK (E0 D x))) := by
        have hX := hasFiniteSupport_fin_log_max (markP_ne_zero D x)
        have hA_ne : (flagSix j₀).alphaK (E0 D x) ≠ 0 := fun h => hdet_ne (by simp [h])
        have hA := hasFiniteSupport_fin_log_max hA_ne
        have hDsupp : Function.HasFiniteSupport (fun v : FinPlace (E0 D x) =>
            v.place.weight * Real.log (v.abv (markP D x 0 * (flagSix j₀).alphaK (E0 D x) 1 -
              markP D x 1 * (flagSix j₀).alphaK (E0 D x) 0))) := by
          refine ((Place.hasFiniteMulSupport hdet_ne).preimage Place.fin_injective.injOn).subset fun v hv => ?_
          simp only [Function.mem_support, ne_eq] at hv
          intro h1; change v.abv _ = 1 at h1; exact hv (by rw [h1, Real.log_one, mul_zero])
        refine ((hX.union hA).union hDsupp).subset fun v hv => ?_
        simp only [Function.mem_support, ne_eq] at hv
        by_contra hnot
        simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hnot
        exact hv (by unfold localContact; linarith [hnot.1.1, hnot.1.2, hnot.2])
      have hsupp_rhs3 : Function.HasFiniteSupport (fun v : FinPlace (E0 D x) =>
          (3 / 2 : ℝ) * (v.place.weight * localContact v (markP D x) ((flagSix j₀).alphaK (E0 D x)))) :=
        hsupp_rhs.subset fun v hv => by
          simp only [Function.mem_support, ne_eq] at hv ⊢
          intro h0; exact hv (by rw [h0, mul_zero])
      have hsum_le :
          (∑ᶠ v : FinPlace (E0 D x),
            if (placeFlag hD x v).cross z = 0 then v.place.weight * placeWeight hD x p₀ v else 0) ≤
          (3 / 2 : ℝ) * (hHex (markP D x) + hHex ((flagSix j₀).alphaK (E0 D x))) := by
        have h1 := finsum_le_finsum hsupp_lhs hsupp_rhs3 hterm_le
        rw [← mul_finsum] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (sum_localContact_le_hHex_add hdet_ne) (by norm_num))
      have hmark_lt := hHex_markP_lt hD hx
      have hflag_lt := hHex_flagSix_lt_one (E0 D x) j₀
      change _ ≤ (1 / 8 : ℝ) * Real.log (M_val D x : ℝ) + (1 / 8 : ℝ) * Real.log (D : ℝ) + 9 / 2
      unfold hHex at hsum_le hflag_lt
      linarith
    · have hall0 : ∀ v : FinPlace (E0 D x),
          (if (placeFlag hD x v).cross z = 0 then v.place.weight * placeWeight hD x p₀ v else 0) = 0 := by
        intro v
        by_cases hgood : goodPrimeCond D x v.resPrime.val
        · have hne : (placeFlag hD x v).cross z ≠ 0 := by
            unfold placeFlag; rw [dite_eq_left hgood]
            exact fun h0 => hex ⟨placeMuIdx hD x hgood, h0⟩
          rw [ite_eq_right hne]
        · have hw0 : placeWeight hD x p₀ v = 0 := by unfold placeWeight; rw [ite_eq_right hgood]
          split_ifs <;> simp [hw0]
      simp only [hall0, finsum_zero]
      have hM_nn : 0 ≤ Real.log (M_val D x : ℝ) :=
        Real.log_nonneg (by exact_mod_cast M_val_pos hD x)
      have hD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
      linarith
  rw [hR]; linarith

end TwoBand.Quadratic
