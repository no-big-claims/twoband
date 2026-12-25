import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Archimedean Reciprocal Kernel, Two-Order Pivots, and Contact-Uniform Bound

Formalizes Section 5.1 (`spectral-main.tex`, lines 3237–3297) and Section 5.6
(`spectral-main.tex`, lines 5330–5903):

1. **The function `g(s) = s * log s` and endpoint double-integral formulas**
   (`endpointDiff`, `doubleIntegral_inv_sub`, `doubleIntegral_inv_add`, `g_modulus`).
2. **Labelled reciprocal band lists** (`BandPiece`, `DisjointInteriors`, `R`, `A_c`, `A_avg`),
   zero-width invariance, permutation invariance, subdivision invariance, linear scaling under
   dilation, and the endpoint continuity modulus `O(δ log(2/δ))`.
3. **Separated-band two-order pivots (`lem:A6`)**: explicit positive definite metric `P`
   solving `P * B = Bᵀ * P` and `P *ᵥ 1 = m`, uniqueness, forward/backward Cholesky factors
   `R`, `R'`, sign-block decomposition `(G, K, U, L)`, quadratic identity `eq:A7-quad`,
   exact pivot log-sum `P(L, U) = P₀`, and trace bound `Tr G ≤ 2 ∑_{i<k-1} F_i + F_{k-1}`.
4. **Contact-uniform spacing bound (`lem:A7-spacing`)**: auxiliary spacings `d`, kernel loss
   via `g_t(s) = s log(s + t)` and `spacingMass` `T(u, s)`, telescoping pivot bound,
   global Banach contraction solving `d_i B_i(d) = δ` on `ℝ^h` (replacing Brouwer with an
   elementary global contraction in log-coordinates), yielding `eq:A7-spacing`.
5. **Balanced partition into `M` sublists, variance averaging, `eq:A-adjustable`, and
   `eq:A-fee`** with `C_* = √((11 + 3√17)/2) * exp((√17 - 3)/4)`.
-/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Real Topology Matrix
open Filter MeasureTheory Set Metric

namespace TwoBand.Archimedean

/-! ## Section 1 · The Function `g(s) = s log s` and Endpoint Double-Integral Formulas -/

/-- The entropy-like kernel generator `g(s) = s log s`, with `g(0) = 0`. -/
def g (s : ℝ) : ℝ := s * Real.log s

@[simp] lemma g_zero : g 0 = 0 := by simp [g]

@[simp] lemma g_one : g 1 = 0 := by simp [g]

lemma g_mul {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    g (t * s) = t * g s + (t * Real.log t) * s := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp [g]
  · simp only [g, Real.log_mul ht.ne' hs'.ne']
    ring

lemma continuous_g : Continuous g := Real.continuous_mul_log

lemma hasDerivAt_g {s : ℝ} (hs : 0 < s) : HasDerivAt g (Real.log s + 1) s := by
  have h : HasDerivAt (fun x => x * Real.log x) (Real.log s + 1) s :=
    Real.hasDerivAt_mul_log hs.ne'
  exact h

/-- For `x ≥ 0` and `η ≥ 0`, `g(x + η) - g(x) ≥ g(η)`. -/
lemma g_add_sub_ge {x η : ℝ} (hx : 0 ≤ x) (hη : 0 ≤ η) :
    g η ≤ g (x + η) - g x := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp [g]
  rcases eq_or_lt_of_le hη with rfl | hη'
  · simp [g]
  have h1 : Real.log x ≤ Real.log (x + η) := Real.log_le_log hx' (by linarith)
  have h2 : Real.log η ≤ Real.log (x + η) := Real.log_le_log hη' (by linarith)
  have hx1 : x * Real.log x ≤ x * Real.log (x + η) := mul_le_mul_of_nonneg_left h1 hx
  have hη1 : η * Real.log η ≤ η * Real.log (x + η) := mul_le_mul_of_nonneg_left h2 hη
  unfold g
  linarith

/-- For `0 ≤ x ≤ y ≤ M` with `0 < M`, `g(y) - g(x) ≤ (y - x) * (Real.log M + 1)`. -/
lemma g_sub_le_mul_log_add_one {x y M : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyM : y ≤ M) :
    g y - g x ≤ (y - x) * (Real.log M + 1) := by
  rcases eq_or_lt_of_le hxy with rfl | hxy'
  · simp
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => Real.log t + 1) hxy'
    continuous_g.continuousOn (fun t ht => hasDerivAt_g (lt_of_le_of_lt hx ht.1))
  have hξ_pos : 0 < ξ := lt_of_le_of_lt hx hξ.1
  have hξ_le : ξ ≤ M := hξ.2.le.trans hyM
  have hlog : Real.log ξ ≤ Real.log M := Real.log_le_log hξ_pos hξ_le
  have hdiff : g y - g x = (Real.log ξ + 1) * (y - x) := by
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy'.ne'
    field_simp [hne] at hslope
    linarith
  rw [hdiff]
  nlinarith

/-- Helper: `1 < Real.log 4` (equivalently `Real.exp 1 < 4`). -/
lemma one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)]
  linarith [Real.exp_one_lt_d9]

/-- Helper: `1 < 2 * Real.log 2`. -/
lemma one_lt_two_mul_log_two : (1 : ℝ) < 2 * Real.log 2 := by
  have h : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  linarith [one_lt_log_four]

/-- Monotonicity of `u ↦ u * log(2/u)` on `[0, 1/2]`. -/
lemma mul_log_two_div_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1 / 2) :
    u * Real.log (2 / u) ≤ v * Real.log (2 / v) := by
  rcases eq_or_lt_of_le huv with rfl | huv'
  · exact le_rfl
  let f : ℝ → ℝ := fun t => t * Real.log 2 - g t
  have hf_eq : ∀ t > 0, f t = t * Real.log (2 / t) := fun t ht => by
    simp only [f, g, Real.log_div (by norm_num : (2 : ℝ) ≠ 0) ht.ne']
    ring
  rw [← hf_eq u hu, ← hf_eq v (lt_of_lt_of_le hu huv)]
  have hderiv : ∀ t ∈ Ioo u v, HasDerivAt f (Real.log 2 - (Real.log t + 1)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hu ht.1
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log 2) (Real.log 2) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.log 2)
    exact h1.sub (hasDerivAt_g ht_pos)
  have hcont : ContinuousOn f (Icc u v) :=
    (continuous_id.mul continuous_const |>.sub continuous_g).continuousOn
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ huv' hcont hderiv
  have hξ_pos : 0 < ξ := lt_trans hu hξ.1
  have hξ_le : ξ ≤ 1 / 2 := hξ.2.le.trans hv
  have hlog : Real.log ξ ≤ Real.log (1 / 2) := Real.log_le_log hξ_pos hξ_le
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hpos_deriv : 0 ≤ Real.log 2 - (Real.log ξ + 1) := by
    linarith [one_lt_two_mul_log_two]
  have hne : v - u ≠ 0 := sub_ne_zero.mpr huv'.ne'
  have hdiff : f v - f u = (Real.log 2 - (Real.log ξ + 1)) * (v - u) := by
    field_simp [hne] at hslope
    linarith
  nlinarith

/-- Modulus of continuity of `g` on `[0, M]` (`M ≥ 1`) for step `0 < η ≤ 1/2`. -/
lemma abs_g_sub_le_of_le_half {s t M η : ℝ} (hM : 1 ≤ M)
    (hs0 : 0 ≤ s) (hsM : s ≤ M) (ht0 : 0 ≤ t) (htM : t ≤ M)
    (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hdist : |s - t| ≤ η) :
    |g s - g t| ≤ (1 + Real.log M) * (η * Real.log (2 / η)) := by
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM
  have hlog_ge_one : 1 ≤ Real.log (2 / η) := by
    have h4 : (4 : ℝ) ≤ 2 / η := by
      rw [le_div_iff₀ hη0]
      linarith
    exact le_trans one_lt_log_four.le (Real.log_le_log (by norm_num) h4)
  have hηlog_nn : 0 ≤ η * Real.log (2 / η) := mul_nonneg hη0.le (by linarith)
  suffices key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ M → y - x ≤ η →
      |g y - g x| ≤ (1 + Real.log M) * (η * Real.log (2 / η)) by
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm]
      exact key s t hs0 hst htM (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hdist)
    · exact key t s ht0 hts hsM (by rwa [abs_of_nonneg (sub_nonneg.mpr hts)] at hdist)
  intro x y hx hxy hyM hyx
  rw [abs_le]
  constructor
  · have hlb : g (y - x) ≤ g y - g x := by
      have := g_add_sub_ge hx (sub_nonneg.mpr hxy)
      rwa [add_sub_cancel] at this
    have hneg : -(η * Real.log (2 / η)) ≤ g (y - x) := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr hxy) with h0 | hpos
      · rw [← h0, g_zero]
        linarith
      · have h1 : (y - x) * Real.log (1 / (y - x)) ≤ (y - x) * Real.log (2 / (y - x)) := by
          apply mul_le_mul_of_nonneg_left _ hpos.le
          exact Real.log_le_log (by positivity) (by gcongr; norm_num)
        have h2 : (y - x) * Real.log (2 / (y - x)) ≤ η * Real.log (2 / η) :=
          mul_log_two_div_mono hpos hyx hη
        have h3 : g (y - x) = -((y - x) * Real.log (1 / (y - x))) := by
          simp only [g, one_div, Real.log_inv]
          ring
        linarith
    nlinarith
  · have hub : g y - g x ≤ (y - x) * (Real.log M + 1) := g_sub_le_mul_log_add_one hx hxy hyM
    have hstep : (y - x) * (Real.log M + 1) ≤ η * (1 + Real.log M) := by nlinarith
    have hstep2 : η * (1 + Real.log M) ≤ (1 + Real.log M) * (η * Real.log (2 / η)) := by
      have h1 : η ≤ η * Real.log (2 / η) := by nlinarith
      nlinarith
    linarith

/-- Modulus of continuity of `g` for perturbation at most `2 * δ` with `0 < δ < 1/2`. -/
lemma abs_g_sub_le_of_two_mul {s t M δ : ℝ} (hM : 1 ≤ M)
    (hs0 : 0 ≤ s) (hsM : s ≤ M) (ht0 : 0 ≤ t) (htM : t ≤ M)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hdist : |s - t| ≤ 2 * δ) :
    |g s - g t| ≤ 2 * (1 + Real.log M) * (δ * Real.log (2 / δ)) := by
  let u := (s + t) / 2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have huM : u ≤ M := by dsimp [u]; linarith
  have hsu : |s - u| ≤ δ := by
    have : s - u = (s - t) / 2 := by dsimp [u]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hut : |u - t| ≤ δ := by
    have : u - t = (s - t) / 2 := by dsimp [u]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc |g s - g t| = |(g s - g u) + (g u - g t)| := by ring_nf
    _ ≤ |g s - g u| + |g u - g t| := abs_add_le _ _
    _ ≤ (1 + Real.log M) * (δ * Real.log (2 / δ)) +
        (1 + Real.log M) * (δ * Real.log (2 / δ)) :=
        add_le_add (abs_g_sub_le_of_le_half hM hs0 hsM hu0 huM hδ0 hδ hsu)
                   (abs_g_sub_le_of_le_half hM hu0 huM ht0 htM hδ0 hδ hut)
    _ = 2 * (1 + Real.log M) * (δ * Real.log (2 / δ)) := by ring

/-- The endpoint mixed difference `g(d-a) - g(d-b) - g(c'-a) + g(c'-b)`. -/
def endpointDiff (a b c' d : ℝ) : ℝ :=
  g (d - a) - g (d - b) - g (c' - a) + g (c' - b)

lemma endpointDiff_adjacent (q r p : ℝ) :
    endpointDiff q r r p = g (p - q) - g (p - r) - g (r - q) := by
  simp [endpointDiff]

lemma endpointDiff_scale {t a b c' d : ℝ} (ht : 0 < t)
    (hab : a ≤ b) (hbc : b ≤ c') (hcd : c' ≤ d) :
    endpointDiff (t * a) (t * b) (t * c') (t * d) = t * endpointDiff a b c' d := by
  simp only [endpointDiff, ← mul_sub]
  rw [g_mul ht (by linarith), g_mul ht (by linarith),
      g_mul ht (by linarith), g_mul ht (by linarith)]
  ring

/-- Inner integral `∫_{c'}^d 1/(t - s) dt = log(d - s) - log(c' - s)` for `s < c' ≤ d`. -/
lemma inner_integral_inv_sub {s c' d : ℝ} (hsc : s < c') (hcd : c' ≤ d) :
    ∫ t in c'..d, (t - s)⁻¹ = Real.log (d - s) - Real.log (c' - s) := by
  have hderiv : ∀ t ∈ uIcc c' d, HasDerivAt (fun x => Real.log (x - s)) (t - s)⁻¹ t := by
    intro t ht
    rw [uIcc_of_le hcd] at ht
    have hpos : 0 < t - s := by linarith [ht.1]
    simpa using ((hasDerivAt_id t).sub_const s).log hpos.ne'
  have hint : IntervalIntegrable (fun t => (t - s)⁻¹) volume c' d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcd]
    intro t ht
    have hne : t - s ≠ 0 := by linarith [ht.1]
    exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Endpoint double-integral formula for `∫_a^b ∫_{c'}^d 1/(t - s) dt ds` for `a ≤ b ≤ c' ≤ d`,
including contact `b = c'`. -/
theorem doubleIntegral_inv_sub {a b c' d : ℝ} (hab : a ≤ b) (hbc : b ≤ c') (hcd : c' ≤ d) :
    ∫ s in a..b, (∫ t in c'..d, (t - s)⁻¹) = endpointDiff a b c' d := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp [endpointDiff]
  have hcongr : ∫ s in a..b, (∫ t in c'..d, (t - s)⁻¹) =
      ∫ s in a..b, (Real.log (d - s) - Real.log (c' - s)) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ s ∂volume, s ≠ b := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with s hsb hs_mem
    rw [uIoc_of_le hab] at hs_mem
    have hsb_lt : s < b := lt_of_le_of_ne hs_mem.2 hsb
    exact inner_integral_inv_sub (lt_of_lt_of_le hsb_lt hbc) hcd
  rw [hcongr]
  let F : ℝ → ℝ := fun s => g (c' - s) - g (d - s)
  have hcont : ContinuousOn F (Icc a b) :=
    ((continuous_g.comp (continuous_const.sub continuous_id)).sub
      (continuous_g.comp (continuous_const.sub continuous_id))).continuousOn
  have hderiv : ∀ s ∈ Ioo a b, HasDerivAt F (Real.log (d - s) - Real.log (c' - s)) s := by
    intro s hs
    have h1 : 0 < c' - s := by linarith [hs.2, hbc]
    have h2 : 0 < d - s := by linarith [hs.2, hbc, hcd]
    have hd1 : HasDerivAt (fun x => g (c' - x)) (-(Real.log (c' - s) + 1)) s := by
      have hc := (hasDerivAt_g h1).comp s ((hasDerivAt_const s c').sub (hasDerivAt_id s))
      change HasDerivAt (fun x => g (c' - x)) ((Real.log (c' - s) + 1) * (0 - 1)) s at hc
      convert hc using 1; ring
    have hd2 : HasDerivAt (fun x => g (d - x)) (-(Real.log (d - s) + 1)) s := by
      have hd := (hasDerivAt_g h2).comp s ((hasDerivAt_const s d).sub (hasDerivAt_id s))
      change HasDerivAt (fun x => g (d - x)) ((Real.log (d - s) + 1) * (0 - 1)) s at hd
      convert hd using 1; ring
    convert hd1.sub hd2 using 1
    ring
  have hint : IntervalIntegrable (fun s => Real.log (d - s) - Real.log (c' - s)) volume a b := by
    have hI1 : IntervalIntegrable (fun s => Real.log (d - s)) volume a b := by
      have h := (intervalIntegral.intervalIntegrable_log' (a := d - b) (b := d - a)).comp_sub_left d
      simpa [sub_sub_cancel] using h.symm
    have hI2 : IntervalIntegrable (fun s => Real.log (c' - s)) volume a b := by
      have h := (intervalIntegral.intervalIntegrable_log' (a := c' - b) (b := c' - a)).comp_sub_left c'
      simpa [sub_sub_cancel] using h.symm
    exact hI1.sub hI2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint]
  simp only [F, endpointDiff]
  ring

/-- Endpoint double-integral formula for `1/(s + t)` on `[a, b] × [c', d]` with `0 ≤ a ≤ b`
and `0 ≤ c' ≤ d`, obtained by reflecting `[a, b]` to `[-b, -a]`. -/
theorem doubleIntegral_inv_add {a b c' d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 ≤ c') (hcd : c' ≤ d) :
    ∫ s in a..b, (∫ t in c'..d, (s + t)⁻¹) = endpointDiff (-b) (-a) c' d := by
  have hcomp : ∫ s in a..b, (∫ t in c'..d, (s + t)⁻¹) =
      ∫ s in (-b)..(-a), (∫ t in c'..d, (t - s)⁻¹) := by
    have h := intervalIntegral.integral_comp_neg (a := a) (b := b)
      (f := fun s => ∫ t in c'..d, (t - s)⁻¹)
    simp only [sub_neg_eq_add] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro s _
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [add_comm]
  rw [hcomp]
  exact doubleIntegral_inv_sub (by linarith) (by linarith) hcd

/-! ## Section 2 · Labelled Reciprocal Band Lists, `R(J)`, `A_c(J)`, `A(J)`, and Continuity -/

/-- A single reciprocal band piece `[q, p]` (`0 < q ≤ p`) carrying a Galois label `label : G`. -/
structure BandPiece (G : Type*) where
  q : ℝ
  p : ℝ
  label : G
  hq_pos : 0 < q
  hle : q ≤ p

namespace BandPiece

variable {G : Type*}

/-- Reciprocal width `m_i = p_i - q_i ≥ 0`. -/
def width (b : BandPiece G) : ℝ := b.p - b.q

lemma width_nonneg (b : BandPiece G) : 0 ≤ b.width := sub_nonneg.mpr b.hle

lemma hp_pos (b : BandPiece G) : 0 < b.p := lt_of_lt_of_le b.hq_pos b.hle

/-- Dilation of a band piece in reciprocal coordinates by `t > 0`. -/
def scale {t : ℝ} (ht : 0 < t) (b : BandPiece G) : BandPiece G where
  q := t * b.q
  p := t * b.p
  label := b.label
  hq_pos := mul_pos ht b.hq_pos
  hle := mul_le_mul_of_nonneg_left b.hle ht.le

@[simp] lemma scale_width {t : ℝ} (ht : 0 < t) (b : BandPiece G) :
    (b.scale ht).width = t * b.width := by
  simp [scale, width, mul_sub]

end BandPiece

/-- Pairwise disjointness of interiors for pieces sharing the same label. -/
def DisjointInteriors {G : Type*} (J : List (BandPiece G)) : Prop :=
  ∀ (i j : Fin J.length), i ≠ j → (J.get i).label = (J.get j).label →
    (J.get i).p ≤ (J.get j).q ∨ (J.get j).p ≤ (J.get i).q

/-- Total reciprocal width `R(J) = ∑_i m_i`. -/
def R {G : Type*} (J : List (BandPiece G)) : ℝ :=
  ∑ i : Fin J.length, (J.get i).width

/-- Same-label interaction kernel `∬ 1/|s - t|` evaluated by absolute endpoint distances. -/
def sameKernel {G : Type*} (b₁ b₂ : BandPiece G) : ℝ :=
  g |b₂.p - b₁.q| - g |b₂.p - b₁.p| - g |b₂.q - b₁.q| + g |b₂.q - b₁.p|

/-- Conjugate-label interaction kernel `∬ 1/(s + t)`. -/
def conjKernel {G : Type*} (b₁ b₂ : BandPiece G) : ℝ :=
  g (b₂.p + b₁.p) - g (b₂.p + b₁.q) - g (b₂.q + b₁.p) + g (b₂.q + b₁.q)

lemma sameKernel_comm {G : Type*} (b₁ b₂ : BandPiece G) :
    sameKernel b₁ b₂ = sameKernel b₂ b₁ := by
  simp only [sameKernel]
  rw [abs_sub_comm b₂.p b₁.q, abs_sub_comm b₂.p b₁.p,
      abs_sub_comm b₂.q b₁.q, abs_sub_comm b₂.q b₁.p]
  ring

lemma conjKernel_comm {G : Type*} (b₁ b₂ : BandPiece G) :
    conjKernel b₁ b₂ = conjKernel b₂ b₁ := by
  simp only [conjKernel]
  rw [add_comm b₂.p b₁.p, add_comm b₂.p b₁.q, add_comm b₂.q b₁.p, add_comm b₂.q b₁.q]
  ring

lemma sameKernel_eq_endpointDiff_of_le {G : Type*} {b₁ b₂ : BandPiece G} (h : b₁.p ≤ b₂.q) :
    sameKernel b₁ b₂ = endpointDiff b₁.q b₁.p b₂.q b₂.p := by
  simp only [sameKernel, endpointDiff]
  rw [abs_of_nonneg (by linarith [b₁.hle, b₂.hle]),
      abs_of_nonneg (by linarith [b₂.hle]),
      abs_of_nonneg (by linarith [b₁.hle]),
      abs_of_nonneg (by linarith)]

lemma sameKernel_eq_doubleIntegral_of_le {G : Type*} {b₁ b₂ : BandPiece G} (h : b₁.p ≤ b₂.q) :
    sameKernel b₁ b₂ = ∫ s in b₁.q..b₁.p, (∫ t in b₂.q..b₂.p, (|s - t|)⁻¹) := by
  rw [sameKernel_eq_endpointDiff_of_le h, ← doubleIntegral_inv_sub b₁.hle h b₂.hle]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s ∂volume, s ≠ b₁.p := by rw [ae_iff]; simp
  filter_upwards [hne] with s hsp hs
  rw [uIoc_of_le b₁.hle] at hs
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le b₂.hle] at ht
  dsimp only
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2, ht.1])]

lemma sameKernel_eq_doubleIntegral {G : Type*} {b₁ b₂ : BandPiece G}
    (h : b₁.p ≤ b₂.q ∨ b₂.p ≤ b₁.q) :
    sameKernel b₁ b₂ =
      if b₁.p ≤ b₂.q then ∫ s in b₁.q..b₁.p, (∫ t in b₂.q..b₂.p, (|s - t|)⁻¹)
      else ∫ s in b₂.q..b₂.p, (∫ t in b₁.q..b₁.p, (|s - t|)⁻¹) := by
  split_ifs with h1
  · exact sameKernel_eq_doubleIntegral_of_le h1
  · have h2 : b₂.p ≤ b₁.q := h.resolve_left h1
    rw [sameKernel_comm, sameKernel_eq_doubleIntegral_of_le h2]

lemma conjKernel_eq_doubleIntegral {G : Type*} (b₁ b₂ : BandPiece G) :
    conjKernel b₁ b₂ = ∫ s in b₁.q..b₁.p, (∫ t in b₂.q..b₂.p, (s + t)⁻¹) := by
  rw [doubleIntegral_inv_add b₁.hq_pos.le b₁.hle b₂.hq_pos.le b₂.hle]
  simp only [conjKernel, endpointDiff, sub_neg_eq_add]

lemma sameKernel_zero_left {G : Type*} {b₁ b₂ : BandPiece G} (h : b₁.q = b₁.p) :
    sameKernel b₁ b₂ = 0 := by
  simp [sameKernel, h]

lemma sameKernel_zero_right {G : Type*} {b₁ b₂ : BandPiece G} (h : b₂.q = b₂.p) :
    sameKernel b₁ b₂ = 0 := by
  rw [sameKernel_comm, sameKernel_zero_left h]

lemma conjKernel_zero_left {G : Type*} {b₁ b₂ : BandPiece G} (h : b₁.q = b₁.p) :
    conjKernel b₁ b₂ = 0 := by
  simp [conjKernel, h]

lemma conjKernel_zero_right {G : Type*} {b₁ b₂ : BandPiece G} (h : b₂.q = b₂.p) :
    conjKernel b₁ b₂ = 0 := by
  rw [conjKernel_comm, conjKernel_zero_left h]

lemma sameKernel_scale {G : Type*} {t : ℝ} (ht : 0 < t) {b₁ b₂ : BandPiece G}
    (h : b₁.p ≤ b₂.q ∨ b₂.p ≤ b₁.q) :
    sameKernel (b₁.scale ht) (b₂.scale ht) = t * sameKernel b₁ b₂ := by
  rcases h with h1 | h2
  · rw [sameKernel_eq_endpointDiff_of_le (mul_le_mul_of_nonneg_left h1 ht.le),
        sameKernel_eq_endpointDiff_of_le h1]
    exact endpointDiff_scale ht b₁.hle h1 b₂.hle
  · rw [sameKernel_comm, sameKernel_comm b₁ b₂,
        sameKernel_eq_endpointDiff_of_le (mul_le_mul_of_nonneg_left h2 ht.le),
        sameKernel_eq_endpointDiff_of_le h2]
    exact endpointDiff_scale ht b₂.hle h2 b₁.hle

lemma conjKernel_scale {G : Type*} {t : ℝ} (ht : 0 < t) (b₁ b₂ : BandPiece G) :
    conjKernel (b₁.scale ht) (b₂.scale ht) = t * conjKernel b₁ b₂ := by
  simp only [conjKernel, BandPiece.scale, ← mul_add]
  have h1 : 0 ≤ b₂.p + b₁.p := by linarith [b₁.hp_pos, b₂.hp_pos]
  have h2 : 0 ≤ b₂.p + b₁.q := by linarith [b₁.hq_pos, b₂.hp_pos]
  have h3 : 0 ≤ b₂.q + b₁.p := by linarith [b₁.hp_pos, b₂.hq_pos]
  have h4 : 0 ≤ b₂.q + b₁.q := by linarith [b₁.hq_pos, b₂.hq_pos]
  rw [g_mul ht h1, g_mul ht h2, g_mul ht h3, g_mul ht h4]
  ring

/-- Single-piece contribution to `2 A_c(J)` in `eq:A-kernel`. -/
def singleTerm {G : Type*} (b : BandPiece G) : ℝ :=
  (1 - Real.eulerMascheroniConstant) * b.width + g b.p - g b.q - g b.width

lemma singleTerm_zero {G : Type*} {b : BandPiece G} (h : b.q = b.p) :
    singleTerm b = 0 := by
  simp [singleTerm, BandPiece.width, h]

lemma singleTerm_scale {G : Type*} {t : ℝ} (ht : 0 < t) (b : BandPiece G) :
    singleTerm (b.scale ht) = t * singleTerm b := by
  unfold singleTerm
  rw [BandPiece.scale_width ht b]
  simp only [BandPiece.scale]
  rw [g_mul ht b.hp_pos.le, g_mul ht b.hq_pos.le, g_mul ht b.width_nonneg]
  simp only [BandPiece.width]
  ring

/-- `2 A_c(J)` from Equation `(eq:A-kernel)`. Here `c : G → G` represents left multiplication by
the complex conjugation involution of an embedding `ι`. -/
def twoA_c {G : Type*} [DecidableEq G] (c : G → G) (J : List (BandPiece G)) : ℝ :=
  (∑ i : Fin J.length, singleTerm (J.get i))
  - (∑ i : Fin J.length, ∑ j : Fin J.length,
      if i < j ∧ (J.get i).label = (J.get j).label then sameKernel (J.get i) (J.get j) else 0)
  - (∑ i : Fin J.length, ∑ j : Fin J.length,
      if i < j ∧ (J.get i).label = c (J.get j).label then conjKernel (J.get i) (J.get j) else 0)

/-- The archimedean kernel `A_c(J)` at an embedding with complex conjugation `c`. -/
def A_c {G : Type*} [DecidableEq G] (c : G → G) (J : List (BandPiece G)) : ℝ :=
  (1 / 2) * twoA_c c J

/-- The averaged archimedean kernel `A(J)` over a finite nonempty index type of embeddings. -/
def A_avg {G ι : Type*} [DecidableEq G] [Fintype ι]
    (conjOf : ι → G → G) (J : List (BandPiece G)) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ e : ι, A_c (conjOf e) J

/-- Symmetric off-diagonal form of `twoA_c` when `c` is an involution (`c (c σ) = σ`). -/
lemma twoA_c_eq_half_symm {G : Type*} [DecidableEq G] {c : G → G}
    (hc : ∀ σ, c (c σ) = σ) (J : List (BandPiece G)) :
    twoA_c c J =
      (∑ i : Fin J.length, singleTerm (J.get i))
      - (1 / 2) * (∑ i : Fin J.length, ∑ j : Fin J.length,
          if i ≠ j ∧ (J.get i).label = (J.get j).label then sameKernel (J.get i) (J.get j) else 0)
      - (1 / 2) * (∑ i : Fin J.length, ∑ j : Fin J.length,
          if i ≠ j ∧ (J.get i).label = c (J.get j).label then conjKernel (J.get i) (J.get j) else 0) := by
  have symm_sum : ∀ (f : Fin J.length → Fin J.length → ℝ),
      (∀ i j, f i j = f j i) →
      (∑ i : Fin J.length, ∑ j : Fin J.length, if i < j then f i j else 0) =
      (1 / 2) * (∑ i : Fin J.length, ∑ j : Fin J.length, if i ≠ j then f i j else 0) := by
    intro f hsym
    have hsplit : (∑ i : Fin J.length, ∑ j : Fin J.length, if i ≠ j then f i j else 0) =
        (∑ i : Fin J.length, ∑ j : Fin J.length, if i < j then f i j else 0) +
        (∑ i : Fin J.length, ∑ j : Fin J.length, if j < i then f i j else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      congr 1; ext i; congr 1; ext j
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
      · simp
      · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
    have hswap : (∑ i : Fin J.length, ∑ j : Fin J.length, if j < i then f i j else 0) =
        ∑ i : Fin J.length, ∑ j : Fin J.length, if i < j then f i j else 0 := by
      rw [Finset.sum_comm]
      congr 1; ext i; congr 1; ext j
      split_ifs <;> simp [hsym]
    linarith
  have h1 : (∑ i : Fin J.length, ∑ j : Fin J.length,
      if i < j ∧ (J.get i).label = (J.get j).label then sameKernel (J.get i) (J.get j) else 0) =
      (1 / 2) * (∑ i : Fin J.length, ∑ j : Fin J.length,
      if i ≠ j ∧ (J.get i).label = (J.get j).label then sameKernel (J.get i) (J.get j) else 0) := by
    let f : Fin J.length → Fin J.length → ℝ := fun i j =>
      if (J.get i).label = (J.get j).label then sameKernel (J.get i) (J.get j) else 0
    have hf : ∀ i j, f i j = f j i := fun i j => by
      dsimp only [f]
      by_cases h : (J.get i).label = (J.get j).label
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
            ite_eq_left_iff.mpr (fun hn => absurd h.symm hn), sameKernel_comm]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h),
            ite_eq_right_iff.mpr (fun hp => absurd hp.symm h)]
    have := symm_sum f hf
    convert this using 1
    · congr 1; ext i; congr 1; ext j; simp only [f]; split_ifs <;> tauto
    · congr 1; congr 1; ext i; congr 1; ext j; simp only [f]; split_ifs <;> tauto
  have h2 : (∑ i : Fin J.length, ∑ j : Fin J.length,
      if i < j ∧ (J.get i).label = c (J.get j).label then conjKernel (J.get i) (J.get j) else 0) =
      (1 / 2) * (∑ i : Fin J.length, ∑ j : Fin J.length,
      if i ≠ j ∧ (J.get i).label = c (J.get j).label then conjKernel (J.get i) (J.get j) else 0) := by
    let f : Fin J.length → Fin J.length → ℝ := fun i j =>
      if (J.get i).label = c (J.get j).label then conjKernel (J.get i) (J.get j) else 0
    have hf : ∀ i j, f i j = f j i := fun i j => by
      dsimp only [f]
      have heq : (J.get i).label = c (J.get j).label ↔ (J.get j).label = c (J.get i).label := by
        constructor <;> intro h <;> rw [h, hc]
      by_cases h : (J.get i).label = c (J.get j).label
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
            ite_eq_left_iff.mpr (fun hn => absurd (heq.mp h) hn), conjKernel_comm]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h),
            ite_eq_right_iff.mpr (fun hp => absurd (heq.mpr hp) h)]
    have := symm_sum f hf
    convert this using 1
    · congr 1; ext i; congr 1; ext j; simp only [f]; split_ifs <;> tauto
    · congr 1; congr 1; ext i; congr 1; ext j; simp only [f]; split_ifs <;> tauto
  simp only [twoA_c, h1, h2]

/-- Linear scaling of `R` under dilation in reciprocal coordinates. -/
theorem R_scale {G : Type*} {t : ℝ} (ht : 0 < t) (J : List (BandPiece G)) :
    R (J.map (BandPiece.scale ht)) = t * R J := by
  simp only [R, Finset.mul_sum]
  refine Finset.sum_equiv (finCongr (by simp)) (by simp) ?_
  intro i _
  simp

/-- Linear scaling of `A_c` under dilation in reciprocal coordinates. -/
theorem A_c_scale {G : Type*} [DecidableEq G] {c : G → G} {t : ℝ} (ht : 0 < t)
    {J : List (BandPiece G)} (hdisj : DisjointInteriors J) :
    A_c c (J.map (BandPiece.scale ht)) = t * A_c c J := by
  simp only [A_c, twoA_c]
  let e : Fin (J.map (BandPiece.scale ht)).length ≃ Fin J.length := finCongr (by simp)
  have hlt_e : ∀ i j : Fin (J.map (BandPiece.scale ht)).length, i < j ↔ e i < e j :=
    fun _ _ => Iff.rfl
  have hget : ∀ i : Fin (J.map (BandPiece.scale ht)).length,
      (J.map (BandPiece.scale ht)).get i = (J.get (e i)).scale ht := fun i => by
    simp [e]
  have h1 : (∑ i : Fin (J.map (BandPiece.scale ht)).length,
      singleTerm ((J.map (BandPiece.scale ht)).get i)) =
      t * ∑ i : Fin J.length, singleTerm (J.get i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_equiv e (by simp) ?_
    intro i _
    rw [hget i, singleTerm_scale ht]
  have h2 : (∑ i : Fin (J.map (BandPiece.scale ht)).length,
      ∑ j : Fin (J.map (BandPiece.scale ht)).length,
        if i < j ∧ ((J.map (BandPiece.scale ht)).get i).label =
            ((J.map (BandPiece.scale ht)).get j).label
        then sameKernel ((J.map (BandPiece.scale ht)).get i) ((J.map (BandPiece.scale ht)).get j)
        else 0) =
      t * (∑ i : Fin J.length, ∑ j : Fin J.length,
        if i < j ∧ (J.get i).label = (J.get j).label
        then sameKernel (J.get i) (J.get j) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_equiv e (by simp) ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_equiv e (by simp) ?_
    intro j _
    simp only [hget, hlt_e]
    change (if e i < e j ∧ (J.get (e i)).label = (J.get (e j)).label
      then sameKernel ((J.get (e i)).scale ht) ((J.get (e j)).scale ht) else 0) =
      t * if e i < e j ∧ (J.get (e i)).label = (J.get (e j)).label
        then sameKernel (J.get (e i)) (J.get (e j)) else 0
    split_ifs with h
    · exact sameKernel_scale ht (hdisj (e i) (e j) (ne_of_lt h.1) h.2)
    · ring
  have h3 : (∑ i : Fin (J.map (BandPiece.scale ht)).length,
      ∑ j : Fin (J.map (BandPiece.scale ht)).length,
        if i < j ∧ ((J.map (BandPiece.scale ht)).get i).label =
            c ((J.map (BandPiece.scale ht)).get j).label
        then conjKernel ((J.map (BandPiece.scale ht)).get i) ((J.map (BandPiece.scale ht)).get j)
        else 0) =
      t * (∑ i : Fin J.length, ∑ j : Fin J.length,
        if i < j ∧ (J.get i).label = c (J.get j).label
        then conjKernel (J.get i) (J.get j) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_equiv e (by simp) ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_equiv e (by simp) ?_
    intro j _
    simp only [hget, hlt_e]
    change (if e i < e j ∧ (J.get (e i)).label = c (J.get (e j)).label
      then conjKernel ((J.get (e i)).scale ht) ((J.get (e j)).scale ht) else 0) =
      t * if e i < e j ∧ (J.get (e i)).label = c (J.get (e j)).label
        then conjKernel (J.get (e i)) (J.get (e j)) else 0
    split_ifs with h
    · exact conjKernel_scale ht (J.get (e i)) (J.get (e j))
    · ring
  rw [h1, h2, h3]
  ring

/-- Dropping a zero-width head piece leaves `R` unchanged. -/
theorem R_cons_zero {G : Type*} {b : BandPiece G} (hb : b.q = b.p) (J : List (BandPiece G)) :
    R (b :: J) = R J := by
  simp only [R, List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
    Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
  have : b.width = 0 := by simp [BandPiece.width, hb]
  rw [this, zero_add]

/-- Dropping a zero-width head piece leaves `A_c` unchanged. -/
theorem A_c_cons_zero {G : Type*} [DecidableEq G] (c : G → G)
    {b : BandPiece G} (hb : b.q = b.p) (J : List (BandPiece G)) :
    A_c c (b :: J) = A_c c J := by
  simp only [A_c, twoA_c, List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
    Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
    singleTerm_zero hb, zero_add, Fin.lt_def, Nat.not_lt_zero, false_and, ↓reduceIte,
    Nat.zero_lt_succ, true_and, Nat.succ_lt_succ_iff]
  have h1 : (∑ j : Fin J.length,
      if b.label = J[j.val].label then sameKernel b J[j.val] else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j _; split_ifs <;> simp [sameKernel_zero_left hb]
  have h2 : (∑ j : Fin J.length,
      if b.label = c J[j.val].label then conjKernel b J[j.val] else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j _; split_ifs <;> simp [conjKernel_zero_left hb]
  rw [h1, h2]
  simp only [zero_add]

/-- Auxiliary index bijection induced by `List.Perm`. -/
private lemma exists_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₁.get i = l₂.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    let e₁ : Fin (x :: l₁).length ≃ Fin (l₁.length + 1) := finCongr List.length_cons
    let e₂ : Fin (x :: l₂).length ≃ Fin (l₂.length + 1) := finCongr List.length_cons
    let e' : Fin (l₁.length + 1) ≃ Fin (l₂.length + 1) :=
      (finSuccEquiv l₁.length).trans ((Equiv.optionCongr e).trans (finSuccEquiv l₂.length).symm)
    refine ⟨e₁.trans (e'.trans e₂.symm), fun i => ?_⟩
    obtain ⟨v, hv⟩ := i
    rcases v with _ | v
    · simp [e₁, e₂, e', List.get_eq_getElem]
    · have hv' : v < l₁.length := Nat.lt_of_succ_lt_succ hv
      have hsucc : e₁ ⟨v + 1, hv⟩ = (⟨v, hv'⟩ : Fin l₁.length).succ := by ext; simp [e₁]
      simp only [Equiv.trans_apply, hsucc, e', finSuccEquiv_succ, Equiv.optionCongr_apply,
        Option.map_some, finSuccEquiv_symm_some, List.get_eq_getElem]
      have hval : (e₂.symm (e ⟨v, hv'⟩).succ).val = (e ⟨v, hv'⟩).val + 1 := by simp [e₂]
      simp only [hval, List.getElem_cons_succ]
      simpa [List.get_eq_getElem] using he ⟨v, hv'⟩
  | @swap x y l =>
    let e₁ : Fin (y :: x :: l).length ≃ Fin (l.length + 2) := finCongr (by simp)
    let e₂ : Fin (x :: y :: l).length ≃ Fin (l.length + 2) := finCongr (by simp)
    let sw : Equiv.Perm (Fin (l.length + 2)) := Equiv.swap 0 1
    refine ⟨e₁.trans (sw.trans e₂.symm), fun i => ?_⟩
    obtain ⟨v, hv⟩ := i
    rcases v with _ | _ | v
    · simp [e₁, e₂, sw, List.get_eq_getElem]
    · simp [e₁, e₂, sw, List.get_eq_getElem]
    · have hne0 : (⟨v + 2, by simpa using hv⟩ : Fin (l.length + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have hne1 : (⟨v + 2, by simpa using hv⟩ : Fin (l.length + 2)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [e₁, e₂, sw, Equiv.swap_apply_of_ne_of_ne hne0 hne1, List.get_eq_getElem]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩

/-- Permutation invariance of `R`. -/
theorem R_perm {G : Type*} {J₁ J₂ : List (BandPiece G)} (hperm : J₁.Perm J₂) :
    R J₁ = R J₂ := by
  obtain ⟨e, he⟩ := exists_equiv_of_perm hperm
  exact Finset.sum_equiv e (by simp) (fun i _ => by rw [he i])

/-- Permutation invariance of `A_c` when `c` is an involution. -/
theorem A_c_perm {G : Type*} [DecidableEq G] {c : G → G} (hc : ∀ σ, c (c σ) = σ)
    {J₁ J₂ : List (BandPiece G)} (hperm : J₁.Perm J₂) :
    A_c c J₁ = A_c c J₂ := by
  simp only [A_c, twoA_c_eq_half_symm hc]
  obtain ⟨e, he⟩ := exists_equiv_of_perm hperm
  have h1 : (∑ i : Fin J₁.length, singleTerm (J₁.get i)) =
      ∑ i : Fin J₂.length, singleTerm (J₂.get i) :=
    Finset.sum_equiv e (by simp) (fun i _ => by rw [he i])
  have h2 : (∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
      if i ≠ j ∧ (J₁.get i).label = (J₁.get j).label
      then sameKernel (J₁.get i) (J₁.get j) else 0) =
      ∑ i : Fin J₂.length, ∑ j : Fin J₂.length,
      if i ≠ j ∧ (J₂.get i).label = (J₂.get j).label
      then sameKernel (J₂.get i) (J₂.get j) else 0 := by
    refine Finset.sum_equiv e (by simp) fun i _ =>
      Finset.sum_equiv e (by simp) fun j _ => ?_
    rw [he i, he j]
    simp [e.injective.ne_iff]
  have h3 : (∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
      if i ≠ j ∧ (J₁.get i).label = c (J₁.get j).label
      then conjKernel (J₁.get i) (J₁.get j) else 0) =
      ∑ i : Fin J₂.length, ∑ j : Fin J₂.length,
      if i ≠ j ∧ (J₂.get i).label = c (J₂.get j).label
      then conjKernel (J₂.get i) (J₂.get j) else 0 := by
    refine Finset.sum_equiv e (by simp) fun i _ =>
      Finset.sum_equiv e (by simp) fun j _ => ?_
    rw [he i, he j]
    simp [e.injective.ne_iff]
  rw [h1, h2, h3]

/-- Subdivision invariance of `R`: splitting the head piece `[q, p]` at `r ∈ [q, p]`
preserves `R`. -/
theorem R_subdivide {G : Type*} {q r p : ℝ} {σ : G}
    (hq : 0 < q) (hqr : q ≤ r) (hrp : r ≤ p) (J : List (BandPiece G)) :
    let b₁ : BandPiece G := ⟨q, r, σ, hq, hqr⟩
    let b₂ : BandPiece G := ⟨r, p, σ, lt_of_lt_of_le hq hqr, hrp⟩
    let b  : BandPiece G := ⟨q, p, σ, hq, le_trans hqr hrp⟩
    R (b₁ :: b₂ :: J) = R (b :: J) := by
  intro b₁ b₂ b
  simp only [R, List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
    Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
    BandPiece.width, b₁, b₂, b]
  ring

/-- Subdivision invariance of `A_c`: splitting a piece `[q, p]` at `r ∈ [q, p]` (with same label
and disjoint interior from other pieces of label `σ`) leaves `A_c` invariant. -/
theorem A_c_subdivide {G : Type*} [DecidableEq G] {c : G → G} (hc_free : ∀ σ, c σ ≠ σ)
    {q r p : ℝ} {σ : G} (hq : 0 < q) (hqr : q ≤ r) (hrp : r ≤ p)
    {J : List (BandPiece G)}
    (hdisj : ∀ j : Fin J.length, (J.get j).label = σ → p ≤ (J.get j).q ∨ (J.get j).p ≤ q) :
    let b₁ : BandPiece G := ⟨q, r, σ, hq, hqr⟩
    let b₂ : BandPiece G := ⟨r, p, σ, lt_of_lt_of_le hq hqr, hrp⟩
    let b  : BandPiece G := ⟨q, p, σ, hq, le_trans hqr hrp⟩
    A_c c (b₁ :: b₂ :: J) = A_c c (b :: J) := by
  intro b₁ b₂ b
  -- Same-kernel additivity against any piece disjoint from `[q, p]`.
  have hsame_add : ∀ x : BandPiece G, (p ≤ x.q ∨ x.p ≤ q) →
      sameKernel b₁ x + sameKernel b₂ x = sameKernel b x := by
    intro x hx
    rcases hx with hpx | hxq
    · rw [sameKernel_eq_endpointDiff_of_le (le_trans hrp hpx),
          sameKernel_eq_endpointDiff_of_le hpx,
          sameKernel_eq_endpointDiff_of_le hpx]
      simp only [endpointDiff, b₁, b₂, b]
      ring
    · rw [sameKernel_comm b₁ x, sameKernel_comm b₂ x, sameKernel_comm b x,
          sameKernel_eq_endpointDiff_of_le hxq,
          sameKernel_eq_endpointDiff_of_le (le_trans hxq hqr),
          sameKernel_eq_endpointDiff_of_le hxq]
      simp only [endpointDiff, b₁, b₂, b]
      ring
  -- Conjugate-kernel additivity against any piece.
  have hconj_add : ∀ x : BandPiece G,
      conjKernel b₁ x + conjKernel b₂ x = conjKernel b x := fun x => by
    simp only [conjKernel, b₁, b₂, b]
    ring
  -- Single-term + adjacent pair cancellation.
  have hsingle : singleTerm b₁ + singleTerm b₂ - sameKernel b₁ b₂ = singleTerm b := by
    rw [sameKernel_eq_endpointDiff_of_le le_rfl, endpointDiff_adjacent]
    simp only [singleTerm, BandPiece.width, b₁, b₂, b]
    ring
  simp only [A_c, twoA_c]
  congr 1
  -- Expand the outer sums over `b₁ :: b₂ :: J` vs `b :: J` via `Fin.sum_univ_succ`.
  simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
    Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.lt_def, false_and, ↓reduceIte, Nat.zero_lt_succ, true_and, Nat.not_lt_zero,
    Nat.succ_lt_succ_iff, zero_add]
  have hne_c : b₁.label ≠ c b₂.label := fun h => hc_free σ h.symm
  simp only [hne_c, ↓reduceIte, zero_add]
  have hs_tail : (∑ j : Fin J.length,
        if b₁.label = J[j.val].label then sameKernel b₁ J[j.val] else 0) +
      (∑ j : Fin J.length,
        if b₂.label = J[j.val].label then sameKernel b₂ J[j.val] else 0) =
      ∑ j : Fin J.length,
        if b.label = J[j.val].label then sameKernel b J[j.val] else 0 := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext j
    by_cases hlbl : σ = J[j.val].label
    · simp only [b₁, b₂, b, hlbl, ↓reduceIte]
      exact hsame_add J[j.val] (hdisj j hlbl.symm)
    · simp only [b₁, b₂, b, hlbl, ↓reduceIte, add_zero]
  have hc_tail : (∑ j : Fin J.length,
        if b₁.label = c J[j.val].label then conjKernel b₁ J[j.val] else 0) +
      (∑ j : Fin J.length,
        if b₂.label = c J[j.val].label then conjKernel b₂ J[j.val] else 0) =
      ∑ j : Fin J.length,
        if b.label = c J[j.val].label then conjKernel b J[j.val] else 0 := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext j
    by_cases hlbl : σ = c J[j.val].label
    · simp only [b₁, b₂, b, hlbl, ↓reduceIte]
      exact hconj_add J[j.val]
    · simp only [b₁, b₂, b, hlbl, ↓reduceIte, add_zero]
  have hb12 : b₁.label = b₂.label := rfl
  simp only [hb12, ↓reduceIte]
  linarith

/-- Continuity modulus `O(δ log(2/δ))` for `A_c` when moving endpoints of `N` pieces in `[0, M]`
by at most `0 < δ ≤ 1/2` while preserving labels (including band contact or collapse). -/
theorem A_c_continuity_modulus {G : Type*} [DecidableEq G] (c : G → G)
    {J₁ J₂ : List (BandPiece G)} {M δ : ℝ}
    (hlen : J₁.length = J₂.length) (hM : 1 ≤ M)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hlbl : ∀ i : Fin J₁.length, (J₁.get i).label = (J₂.get (i.cast hlen)).label)
    (hbd₁ : ∀ i : Fin J₁.length, (J₁.get i).p ≤ M)
    (hbd₂ : ∀ i : Fin J₂.length, (J₂.get i).p ≤ M)
    (hq_dist : ∀ i : Fin J₁.length, |(J₁.get i).q - (J₂.get (i.cast hlen)).q| ≤ δ)
    (hp_dist : ∀ i : Fin J₁.length, |(J₁.get i).p - (J₂.get (i.cast hlen)).p| ≤ δ) :
    |A_c c J₁ - A_c c J₂| ≤
      (J₁.length : ℝ) * (|1 - Real.eulerMascheroniConstant| + 2 * (1 + Real.log M)) *
        (δ * Real.log (2 / δ))
      + (J₁.length : ℝ) ^ 2 * (4 * (1 + Real.log (2 * M))) * (δ * Real.log (2 / δ)) := by
  have hlog_ge_one : 1 ≤ Real.log (2 / δ) := by
    have h4 : (4 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    exact le_trans one_lt_log_four.le (Real.log_le_log (by norm_num) h4)
  have hδlog_nn : 0 ≤ δ * Real.log (2 / δ) := mul_nonneg hδ0.le (by linarith)
  have h2M : 1 ≤ 2 * M := by linarith
  -- Single-term perturbation bound
  have hsingle_bd : ∀ i : Fin J₁.length,
      |singleTerm (J₁.get i) - singleTerm (J₂.get (i.cast hlen))| ≤
        (2 * |1 - Real.eulerMascheroniConstant| + 4 * (1 + Real.log M)) * (δ * Real.log (2 / δ)) := by
    intro i
    set a₁ := J₁.get i
    set a₂ := J₂.get (i.cast hlen)
    have hq₁ : 0 ≤ a₁.q ∧ a₁.q ≤ M := ⟨a₁.hq_pos.le, a₁.hle.trans (hbd₁ i)⟩
    have hq₂ : 0 ≤ a₂.q ∧ a₂.q ≤ M := ⟨a₂.hq_pos.le, a₂.hle.trans (hbd₂ _)⟩
    have hp₁ : 0 ≤ a₁.p ∧ a₁.p ≤ M := ⟨a₁.hp_pos.le, hbd₁ i⟩
    have hp₂ : 0 ≤ a₂.p ∧ a₂.p ≤ M := ⟨a₂.hp_pos.le, hbd₂ _⟩
    have hm₁ : 0 ≤ a₁.width ∧ a₁.width ≤ M :=
      ⟨a₁.width_nonneg, by dsimp [BandPiece.width]; linarith [a₁.hq_pos, hbd₁ i]⟩
    have hm₂ : 0 ≤ a₂.width ∧ a₂.width ≤ M :=
      ⟨a₂.width_nonneg, by dsimp [BandPiece.width]; linarith [a₂.hq_pos, hbd₂ (i.cast hlen)]⟩
    have hm_dist : |a₁.width - a₂.width| ≤ 2 * δ := by
      have : a₁.width - a₂.width = (a₁.p - a₂.p) - (a₁.q - a₂.q) := by
        simp only [BandPiece.width]; ring
      rw [this]
      calc |(a₁.p - a₂.p) - (a₁.q - a₂.q)| ≤ |a₁.p - a₂.p| + |a₁.q - a₂.q| := abs_sub _ _
        _ ≤ δ + δ := add_le_add (hp_dist i) (hq_dist i)
        _ = 2 * δ := by ring
    have hgp := abs_g_sub_le_of_le_half hM hp₁.1 hp₁.2 hp₂.1 hp₂.2 hδ0 hδ (hp_dist i)
    have hgq := abs_g_sub_le_of_le_half hM hq₁.1 hq₁.2 hq₂.1 hq₂.2 hδ0 hδ (hq_dist i)
    have hgm := abs_g_sub_le_of_two_mul hM hm₁.1 hm₁.2 hm₂.1 hm₂.2 hδ0 hδ hm_dist
    have hlin : |(1 - Real.eulerMascheroniConstant) * (a₁.width - a₂.width)| ≤
        2 * |1 - Real.eulerMascheroniConstant| * (δ * Real.log (2 / δ)) := by
      rw [abs_mul]
      have h1 : |a₁.width - a₂.width| ≤ 2 * (δ * Real.log (2 / δ)) := by nlinarith
      calc |1 - Real.eulerMascheroniConstant| * |a₁.width - a₂.width|
          ≤ |1 - Real.eulerMascheroniConstant| * (2 * (δ * Real.log (2 / δ))) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = 2 * |1 - Real.eulerMascheroniConstant| * (δ * Real.log (2 / δ)) := by ring
    have hrew : singleTerm a₁ - singleTerm a₂ =
        (1 - Real.eulerMascheroniConstant) * (a₁.width - a₂.width)
        + (g a₁.p - g a₂.p) - (g a₁.q - g a₂.q) - (g a₁.width - g a₂.width) := by
      simp only [singleTerm]; ring
    rw [hrew]
    calc |((1 - Real.eulerMascheroniConstant) * (a₁.width - a₂.width)
            + (g a₁.p - g a₂.p) - (g a₁.q - g a₂.q)) - (g a₁.width - g a₂.width)|
        ≤ |(1 - Real.eulerMascheroniConstant) * (a₁.width - a₂.width)
            + (g a₁.p - g a₂.p) - (g a₁.q - g a₂.q)| + |g a₁.width - g a₂.width| := abs_sub _ _
      _ ≤ (|(1 - Real.eulerMascheroniConstant) * (a₁.width - a₂.width) + (g a₁.p - g a₂.p)|
            + |g a₁.q - g a₂.q|) + |g a₁.width - g a₂.width| := by
            gcongr; exact abs_sub _ _
      _ ≤ ((|(1 - Real.eulerMascheroniConstant) * (a₁.width - a₂.width)| + |g a₁.p - g a₂.p|)
            + |g a₁.q - g a₂.q|) + |g a₁.width - g a₂.width| := by
            gcongr; exact abs_add_le _ _
      _ ≤ (2 * |1 - Real.eulerMascheroniConstant| + 4 * (1 + Real.log M)) *
            (δ * Real.log (2 / δ)) := by linarith
  -- Pairwise kernel perturbation bound (works for both `sameKernel` and `conjKernel`)
  have hpair_abs_g : ∀ x₁ y₁ x₂ y₂ : ℝ,
      0 ≤ x₁ → x₁ ≤ M → 0 ≤ y₁ → y₁ ≤ M →
      0 ≤ x₂ → x₂ ≤ M → 0 ≤ y₂ → y₂ ≤ M →
      |x₁ - x₂| ≤ δ → |y₁ - y₂| ≤ δ →
      abs (g |y₁ - x₁| - g |y₂ - x₂|) ≤ 2 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ)) ∧
      abs (g (y₁ + x₁) - g (y₂ + x₂)) ≤ 2 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ)) := by
    intro x₁ y₁ x₂ y₂ hx₁ hx₁M hy₁ hy₁M hx₂ hx₂M hy₂ hy₂M hdx hdy
    constructor
    · apply abs_g_sub_le_of_two_mul h2M (abs_nonneg _) _ (abs_nonneg _) _ hδ0 hδ
      · calc abs (|y₁ - x₁| - |y₂ - x₂|) ≤ |(y₁ - x₁) - (y₂ - x₂)| := abs_abs_sub_abs_le _ _
          _ = |(y₁ - y₂) - (x₁ - x₂)| := by ring_nf
          _ ≤ |y₁ - y₂| + |x₁ - x₂| := abs_sub _ _
          _ ≤ 2 * δ := by linarith
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    · apply abs_g_sub_le_of_two_mul h2M (by linarith) (by linarith) (by linarith) (by linarith)
        hδ0 hδ
      calc |(y₁ + x₁) - (y₂ + x₂)| = |(y₁ - y₂) + (x₁ - x₂)| := by ring_nf
        _ ≤ |y₁ - y₂| + |x₁ - x₂| := abs_add_le _ _
        _ ≤ 2 * δ := by linarith
  have hsame_bd : ∀ i j : Fin J₁.length,
      |sameKernel (J₁.get i) (J₁.get j) -
        sameKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen))| ≤
      8 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ)) := by
    intro i j
    set a₁ := J₁.get i; set b₁ := J₁.get j
    set a₂ := J₂.get (i.cast hlen); set b₂ := J₂.get (j.cast hlen)
    have h1 := (hpair_abs_g a₁.q b₁.p a₂.q b₂.p a₁.hq_pos.le (a₁.hle.trans (hbd₁ i))
      b₁.hp_pos.le (hbd₁ j) a₂.hq_pos.le (a₂.hle.trans (hbd₂ _)) b₂.hp_pos.le (hbd₂ _)
      (hq_dist i) (hp_dist j)).1
    have h2 := (hpair_abs_g a₁.p b₁.p a₂.p b₂.p a₁.hp_pos.le (hbd₁ i)
      b₁.hp_pos.le (hbd₁ j) a₂.hp_pos.le (hbd₂ _) b₂.hp_pos.le (hbd₂ _)
      (hp_dist i) (hp_dist j)).1
    have h3 := (hpair_abs_g a₁.q b₁.q a₂.q b₂.q a₁.hq_pos.le (a₁.hle.trans (hbd₁ i))
      b₁.hq_pos.le (b₁.hle.trans (hbd₁ j)) a₂.hq_pos.le (a₂.hle.trans (hbd₂ _))
      b₂.hq_pos.le (b₂.hle.trans (hbd₂ _)) (hq_dist i) (hq_dist j)).1
    have h4 := (hpair_abs_g a₁.p b₁.q a₂.p b₂.q a₁.hp_pos.le (hbd₁ i)
      b₁.hq_pos.le (b₁.hle.trans (hbd₁ j)) a₂.hp_pos.le (hbd₂ _)
      b₂.hq_pos.le (b₂.hle.trans (hbd₂ _)) (hp_dist i) (hq_dist j)).1
    have hrew : sameKernel a₁ b₁ - sameKernel a₂ b₂ =
        (g |b₁.p - a₁.q| - g |b₂.p - a₂.q|) - (g |b₁.p - a₁.p| - g |b₂.p - a₂.p|)
        - (g |b₁.q - a₁.q| - g |b₂.q - a₂.q|) + (g |b₁.q - a₁.p| - g |b₂.q - a₂.p|) := by
      simp only [sameKernel]; ring
    rw [hrew]
    calc abs (((g |b₁.p - a₁.q| - g |b₂.p - a₂.q|) - (g |b₁.p - a₁.p| - g |b₂.p - a₂.p|)
            - (g |b₁.q - a₁.q| - g |b₂.q - a₂.q|)) + (g |b₁.q - a₁.p| - g |b₂.q - a₂.p|))
        ≤ abs ((g |b₁.p - a₁.q| - g |b₂.p - a₂.q|) - (g |b₁.p - a₁.p| - g |b₂.p - a₂.p|)
            - (g |b₁.q - a₁.q| - g |b₂.q - a₂.q|)) + abs (g |b₁.q - a₁.p| - g |b₂.q - a₂.p|) :=
            abs_add_le _ _
      _ ≤ (abs ((g |b₁.p - a₁.q| - g |b₂.p - a₂.q|) - (g |b₁.p - a₁.p| - g |b₂.p - a₂.p|))
            + abs (g |b₁.q - a₁.q| - g |b₂.q - a₂.q|)) + abs (g |b₁.q - a₁.p| - g |b₂.q - a₂.p|) := by
            gcongr; exact abs_sub _ _
      _ ≤ ((abs (g |b₁.p - a₁.q| - g |b₂.p - a₂.q|) + abs (g |b₁.p - a₁.p| - g |b₂.p - a₂.p|))
            + abs (g |b₁.q - a₁.q| - g |b₂.q - a₂.q|)) + abs (g |b₁.q - a₁.p| - g |b₂.q - a₂.p|) := by
            gcongr; exact abs_sub _ _
      _ ≤ 8 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ)) := by linarith
  have hconj_bd : ∀ i j : Fin J₁.length,
      |conjKernel (J₁.get i) (J₁.get j) -
        conjKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen))| ≤
      8 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ)) := by
    intro i j
    set a₁ := J₁.get i; set b₁ := J₁.get j
    set a₂ := J₂.get (i.cast hlen); set b₂ := J₂.get (j.cast hlen)
    have h1 := (hpair_abs_g a₁.p b₁.p a₂.p b₂.p a₁.hp_pos.le (hbd₁ i)
      b₁.hp_pos.le (hbd₁ j) a₂.hp_pos.le (hbd₂ _) b₂.hp_pos.le (hbd₂ _)
      (hp_dist i) (hp_dist j)).2
    have h2 := (hpair_abs_g a₁.q b₁.p a₂.q b₂.p a₁.hq_pos.le (a₁.hle.trans (hbd₁ i))
      b₁.hp_pos.le (hbd₁ j) a₂.hq_pos.le (a₂.hle.trans (hbd₂ _)) b₂.hp_pos.le (hbd₂ _)
      (hq_dist i) (hp_dist j)).2
    have h3 := (hpair_abs_g a₁.p b₁.q a₂.p b₂.q a₁.hp_pos.le (hbd₁ i)
      b₁.hq_pos.le (b₁.hle.trans (hbd₁ j)) a₂.hp_pos.le (hbd₂ _)
      b₂.hq_pos.le (b₂.hle.trans (hbd₂ _)) (hp_dist i) (hq_dist j)).2
    have h4 := (hpair_abs_g a₁.q b₁.q a₂.q b₂.q a₁.hq_pos.le (a₁.hle.trans (hbd₁ i))
      b₁.hq_pos.le (b₁.hle.trans (hbd₁ j)) a₂.hq_pos.le (a₂.hle.trans (hbd₂ _))
      b₂.hq_pos.le (b₂.hle.trans (hbd₂ _)) (hq_dist i) (hq_dist j)).2
    have hrew : conjKernel a₁ b₁ - conjKernel a₂ b₂ =
        (g (b₁.p + a₁.p) - g (b₂.p + a₂.p)) - (g (b₁.p + a₁.q) - g (b₂.p + a₂.q))
        - (g (b₁.q + a₁.p) - g (b₂.q + a₂.p)) + (g (b₁.q + a₁.q) - g (b₂.q + a₂.q)) := by
      simp only [conjKernel]; ring
    rw [hrew]
    calc |((g (b₁.p + a₁.p) - g (b₂.p + a₂.p)) - (g (b₁.p + a₁.q) - g (b₂.p + a₂.q))
            - (g (b₁.q + a₁.p) - g (b₂.q + a₂.p))) + (g (b₁.q + a₁.q) - g (b₂.q + a₂.q))|
        ≤ |(g (b₁.p + a₁.p) - g (b₂.p + a₂.p)) - (g (b₁.p + a₁.q) - g (b₂.p + a₂.q))
            - (g (b₁.q + a₁.p) - g (b₂.q + a₂.p))| + |g (b₁.q + a₁.q) - g (b₂.q + a₂.q)| :=
            abs_add_le _ _
      _ ≤ (|(g (b₁.p + a₁.p) - g (b₂.p + a₂.p)) - (g (b₁.p + a₁.q) - g (b₂.p + a₂.q))|
            + |g (b₁.q + a₁.p) - g (b₂.q + a₂.p)|) + |g (b₁.q + a₁.q) - g (b₂.q + a₂.q)| := by
            gcongr; exact abs_sub _ _
      _ ≤ ((|g (b₁.p + a₁.p) - g (b₂.p + a₂.p)| + |g (b₁.p + a₁.q) - g (b₂.p + a₂.q)|)
            + |g (b₁.q + a₁.p) - g (b₂.q + a₂.p)|) + |g (b₁.q + a₁.q) - g (b₂.q + a₂.q)| := by
            gcongr; exact abs_sub _ _
      _ ≤ 8 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ)) := by linarith
  -- Reindex `twoA_c c J₂` to `Fin J₁.length` and combine.
  let e : Fin J₁.length ≃ Fin J₂.length := finCongr hlen
  have htwo : twoA_c c J₁ - twoA_c c J₂ =
      (∑ i : Fin J₁.length, (singleTerm (J₁.get i) - singleTerm (J₂.get (i.cast hlen))))
      - (∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
          if i < j ∧ (J₁.get i).label = (J₁.get j).label
          then sameKernel (J₁.get i) (J₁.get j) -
               sameKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen))
          else 0)
      - (∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
          if i < j ∧ (J₁.get i).label = c (J₁.get j).label
          then conjKernel (J₁.get i) (J₁.get j) -
               conjKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen))
          else 0) := by
    simp only [twoA_c]
    have hs2 : (∑ i : Fin J₂.length, singleTerm (J₂.get i)) =
        ∑ i : Fin J₁.length, singleTerm (J₂.get (i.cast hlen)) :=
      (Finset.sum_equiv e (by simp) (fun i _ => rfl)).symm
    have hsm2 : (∑ i : Fin J₂.length, ∑ j : Fin J₂.length,
        if i < j ∧ (J₂.get i).label = (J₂.get j).label
        then sameKernel (J₂.get i) (J₂.get j) else 0) =
        ∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
        if i < j ∧ (J₁.get i).label = (J₁.get j).label
        then sameKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen)) else 0 := by
      symm
      refine Finset.sum_equiv e (by simp) fun i _ =>
        Finset.sum_equiv e (by simp) fun j _ => ?_
      have hlt : i < j ↔ e i < e j := Iff.rfl
      simp only [hlt, hlbl i, hlbl j, e, finCongr_apply]
    have hcj2 : (∑ i : Fin J₂.length, ∑ j : Fin J₂.length,
        if i < j ∧ (J₂.get i).label = c (J₂.get j).label
        then conjKernel (J₂.get i) (J₂.get j) else 0) =
        ∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
        if i < j ∧ (J₁.get i).label = c (J₁.get j).label
        then conjKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen)) else 0 := by
      symm
      refine Finset.sum_equiv e (by simp) fun i _ =>
        Finset.sum_equiv e (by simp) fun j _ => ?_
      have hlt : i < j ↔ e i < e j := Iff.rfl
      simp only [hlt, hlbl i, hlbl j, e, finCongr_apply]
    rw [hs2, hsm2, hcj2]
    have hsub1 : (∑ i : Fin J₁.length, singleTerm (J₁.get i)) -
        (∑ i : Fin J₁.length, singleTerm (J₂.get (i.cast hlen))) =
        ∑ i : Fin J₁.length, (singleTerm (J₁.get i) - singleTerm (J₂.get (i.cast hlen))) := by
      rw [← Finset.sum_sub_distrib]
    have hsub2 : (∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
          if i < j ∧ (J₁.get i).label = (J₁.get j).label
          then sameKernel (J₁.get i) (J₁.get j) else 0) -
        (∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
          if i < j ∧ (J₁.get i).label = (J₁.get j).label
          then sameKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen)) else 0) =
        ∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
          if i < j ∧ (J₁.get i).label = (J₁.get j).label
          then sameKernel (J₁.get i) (J₁.get j) -
               sameKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen))
          else 0 := by
      simp_rw [← Finset.sum_sub_distrib]
      congr 1; ext i; congr 1; ext j; split_ifs <;> ring
    have hsub3 : (∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
          if i < j ∧ (J₁.get i).label = c (J₁.get j).label
          then conjKernel (J₁.get i) (J₁.get j) else 0) -
        (∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
          if i < j ∧ (J₁.get i).label = c (J₁.get j).label
          then conjKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen)) else 0) =
        ∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
          if i < j ∧ (J₁.get i).label = c (J₁.get j).label
          then conjKernel (J₁.get i) (J₁.get j) -
               conjKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen))
          else 0 := by
      simp_rw [← Finset.sum_sub_distrib]
      congr 1; ext i; congr 1; ext j; split_ifs <;> ring
    linarith
  -- Bound the sum of absolute values of pairs: note `(i < j)` has at most `N^2 / 2` terms,
  -- and even bounding each of the two double sums over `(i, j)` with `i < j` gives at most
  -- `N^2` terms total across both sums if we count `i < j` cleanly!
  -- Actually for `i < j`, `|same_diff| + |conj_diff|` on the `N(N-1)/2 ≤ N^2/2` strictly
  -- ordered pairs gives `≤ (N^2 / 2) * 16 = 8 N^2`, and dividing by `2` gives `4 N^2`.
  have hS1 : |∑ i : Fin J₁.length, (singleTerm (J₁.get i) - singleTerm (J₂.get (i.cast hlen)))| ≤
      (J₁.length : ℝ) * (2 * |1 - Real.eulerMascheroniConstant| + 4 * (1 + Real.log M)) *
        (δ * Real.log (2 / δ)) := by
    calc |∑ i : Fin J₁.length, (singleTerm (J₁.get i) - singleTerm (J₂.get (i.cast hlen)))|
        ≤ ∑ i : Fin J₁.length, |singleTerm (J₁.get i) - singleTerm (J₂.get (i.cast hlen))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin J₁.length,
          (2 * |1 - Real.eulerMascheroniConstant| + 4 * (1 + Real.log M)) *
            (δ * Real.log (2 / δ)) :=
          Finset.sum_le_sum (fun i _ => hsingle_bd i)
      _ = (J₁.length : ℝ) * (2 * |1 - Real.eulerMascheroniConstant| + 4 * (1 + Real.log M)) *
            (δ * Real.log (2 / δ)) := by
          simp [mul_assoc]
  -- Count ordered pairs `i < j`: `∑ i, ∑ j, (if i < j then 1 else 0) ≤ N^2 / 2`.
  have hcard_lt : (∑ i : Fin J₁.length, ∑ j : Fin J₁.length, if i < j then (1 : ℝ) else 0) ≤
      (J₁.length : ℝ) ^ 2 / 2 := by
    have hsym : (∑ i : Fin J₁.length, ∑ j : Fin J₁.length, if i < j then (1 : ℝ) else 0) +
        (∑ i : Fin J₁.length, ∑ j : Fin J₁.length, if j < i then (1 : ℝ) else 0) ≤
        (J₁.length : ℝ) ^ 2 := by
      simp_rw [← Finset.sum_add_distrib]
      calc (∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
            ((if i < j then (1 : ℝ) else 0) + (if j < i then (1 : ℝ) else 0)))
          ≤ ∑ _i : Fin J₁.length, ∑ _j : Fin J₁.length, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
            rcases lt_trichotomy i j with h | rfl | h
            · simp [h, not_lt.mpr h.le]
            · simp
            · simp [h, not_lt.mpr h.le]
        _ = (J₁.length : ℝ) ^ 2 := by simp [sq]
    have hswap : (∑ i : Fin J₁.length, ∑ j : Fin J₁.length, if j < i then (1 : ℝ) else 0) =
        ∑ i : Fin J₁.length, ∑ j : Fin J₁.length, if i < j then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
    linarith
  have hC2_nn : 0 ≤ 8 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ)) := by
    have : 0 ≤ Real.log (2 * M) := Real.log_nonneg h2M
    positivity
  have hS2 : |∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
        if i < j ∧ (J₁.get i).label = (J₁.get j).label
        then sameKernel (J₁.get i) (J₁.get j) -
             sameKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen))
        else 0| ≤
      (J₁.length : ℝ) ^ 2 * (4 * (1 + Real.log (2 * M))) * (δ * Real.log (2 / δ)) := by
    calc |∑ i : Fin J₁.length, ∑ j : Fin J₁.length, _|
        ≤ ∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
          |if i < j ∧ (J₁.get i).label = (J₁.get j).label
           then sameKernel (J₁.get i) (J₁.get j) -
                sameKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen))
           else 0| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
          (if i < j then (1 : ℝ) else 0) *
            (8 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ))) := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          split_ifs with h1 h2
          · simpa using hsame_bd i j
          · exact absurd h1.1 h2
          · simp [hC2_nn]
          · simp
      _ = (∑ i : Fin J₁.length, ∑ j : Fin J₁.length, if i < j then (1 : ℝ) else 0) *
            (8 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ))) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ ((J₁.length : ℝ) ^ 2 / 2) *
            (8 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ))) :=
          mul_le_mul_of_nonneg_right hcard_lt hC2_nn
      _ = (J₁.length : ℝ) ^ 2 * (4 * (1 + Real.log (2 * M))) * (δ * Real.log (2 / δ)) := by ring
  have hS3 : |∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
        if i < j ∧ (J₁.get i).label = c (J₁.get j).label
        then conjKernel (J₁.get i) (J₁.get j) -
             conjKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen))
        else 0| ≤
      (J₁.length : ℝ) ^ 2 * (4 * (1 + Real.log (2 * M))) * (δ * Real.log (2 / δ)) := by
    calc |∑ i : Fin J₁.length, ∑ j : Fin J₁.length, _|
        ≤ ∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
          |if i < j ∧ (J₁.get i).label = c (J₁.get j).label
           then conjKernel (J₁.get i) (J₁.get j) -
                conjKernel (J₂.get (i.cast hlen)) (J₂.get (j.cast hlen))
           else 0| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin J₁.length, ∑ j : Fin J₁.length,
          (if i < j then (1 : ℝ) else 0) *
            (8 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ))) := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          split_ifs with h1 h2
          · simpa using hconj_bd i j
          · exact absurd h1.1 h2
          · simp [hC2_nn]
          · simp
      _ = (∑ i : Fin J₁.length, ∑ j : Fin J₁.length, if i < j then (1 : ℝ) else 0) *
            (8 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ))) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ ((J₁.length : ℝ) ^ 2 / 2) *
            (8 * (1 + Real.log (2 * M)) * (δ * Real.log (2 / δ))) :=
          mul_le_mul_of_nonneg_right hcard_lt hC2_nn
      _ = (J₁.length : ℝ) ^ 2 * (4 * (1 + Real.log (2 * M))) * (δ * Real.log (2 / δ)) := by ring
  have hA : A_c c J₁ - A_c c J₂ = (1 / 2) * (twoA_c c J₁ - twoA_c c J₂) := by
    simp only [A_c]; ring
  rw [hA, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), htwo]
  have htri : ∀ x y z : ℝ, |(x - y) - z| ≤ |x| + |y| + |z| := fun x y z => by
    calc |(x - y) - z| ≤ |x - y| + |z| := abs_sub _ _
      _ ≤ (|x| + |y|) + |z| := by gcongr; exact abs_sub _ _
  refine (mul_le_mul_of_nonneg_left (htri _ _ _) (by norm_num)).trans ?_
  linarith

/-! ## Section 3 · Separated-Band Two-Order Pivots (`lem:A6`, Lines 5330–5550) -/

/-- General triangular inverse lemma for any strict partial order on a finite type:
if `M` is supported on `{i = j} ∪ {lt i j}` with nonzero diagonal, then `M` is invertible,
`M⁻¹` has the same support, and `(M⁻¹) i i = (M i i)⁻¹`. -/
lemma tri_inv_props {α : Type*} [Fintype α] [DecidableEq α]
    (lt : α → α → Prop)
    (hlt_irrefl : ∀ a, ¬ lt a a)
    (hlt_trans : ∀ a b c, lt a b → lt b c → lt a c)
    (M : Matrix α α ℝ)
    (hsupp : ∀ i j, M i j ≠ 0 → i = j ∨ lt i j)
    (hdiag : ∀ i, M i i ≠ 0) :
    IsUnit M.det ∧
    (∀ i j, M⁻¹ i j ≠ 0 → i = j ∨ lt i j) ∧
    (∀ i, M⁻¹ i i = (M i i)⁻¹) := by
  have hwf : WellFounded (fun a b : α => lt b a) := by
    have : Std.Irrefl (fun a b : α => lt b a) := ⟨hlt_irrefl⟩
    have : IsTrans α (fun a b => lt b a) := ⟨fun a b c h1 h2 => hlt_trans c b a h2 h1⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  have hM_inj : Function.Injective M.mulVec := by
    intro x y hxy
    have hsub : M *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    ext i
    induction i using hwf.induction with
    | h i ih =>
      have hrow : (M *ᵥ (x - y)) i = 0 := congrFun hsub i
      have hsum : (M *ᵥ (x - y)) i = M i i * (x - y) i := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          by_cases hMij : M i j = 0
          · simp [hMij]
          · have hlt_ij : lt i j := (hsupp i j hMij).resolve_left hji.symm
            rw [ih j hlt_ij, Pi.zero_apply, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (hdiag i)
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (hM_inj (by rw [hMv, Matrix.mulVec_zero]))
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hsupp_inv : ∀ i j, M⁻¹ i j ≠ 0 → i = j ∨ lt i j := by
    intro i j
    contrapose!
    rintro ⟨hne, hnlt⟩
    induction i using hwf.induction with
    | h i ih =>
      have hrow : (M * M⁻¹) i j = 0 := by
        rw [hMN, Matrix.one_apply_ne hne]
      have hsum : (M * M⁻¹) i j = M i i * M⁻¹ i j := by
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          by_cases hMik : M i k = 0
          · simp [hMik]
          · have hlt_ik : lt i k := (hsupp i k hMik).resolve_left hki.symm
            have hkj : k ≠ j := fun h => hnlt (h ▸ hlt_ik)
            have hnlt_kj : ¬ lt k j := fun h => hnlt (hlt_trans i k j hlt_ik h)
            rw [ih k hlt_ik hkj hnlt_kj, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (hdiag i)
  have hdiag_inv : ∀ i, M⁻¹ i i = (M i i)⁻¹ := by
    intro j
    have hrow : (M * M⁻¹) j j = 1 := by rw [hMN, Matrix.one_apply_eq]
    have hsum : (M * M⁻¹) j j = M j j * M⁻¹ j j := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · intro k _ hkj
        by_cases hMjk : M j k = 0
        · simp [hMjk]
        · have hlt_jk : lt j k := (hsupp j k hMjk).resolve_left hkj.symm
          have hNkj : M⁻¹ k j = 0 := by
            by_contra hne
            rcases hsupp_inv k j hne with rfl | hlt_kj
            · exact hlt_irrefl k hlt_jk
            · exact hlt_irrefl j (hlt_trans j k j hlt_jk hlt_kj)
          rw [hNkj, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ j) hi
    rw [hsum] at hrow
    exact eq_inv_of_mul_eq_one_right hrow
  exact ⟨hdet, hsupp_inv, hdiag_inv⟩

/-- Any real matrix `Mᵀ * M` with `IsUnit M.det` is positive definite. -/
lemma posDef_transpose_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hdet : IsUnit M.det) : (Mᵀ * M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian], fun x hx => ?_⟩
  have hMx_ne : M *ᵥ x ≠ 0 := by
    intro h0
    have hmul := Matrix.nonsing_inv_mul M hdet
    have : x = 0 := by
      have := congrArg M⁻¹.mulVec h0
      simpa [Matrix.mulVec_mulVec, hmul] using this
    exact hx this
  have hdot : star x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = ∑ i : α, ((M *ᵥ x) i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [hdot]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : α, (M *ᵥ x) i₀ ≠ 0 := Function.ne_iff.mp hMx_ne
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩

section SeparatedPivots

variable {k : ℕ}

/-- Widths `m_i = b_i - a_i` of signed-axis intervals `[a_i, b_i]`. -/
def intervalWidth (a b : Fin k → ℝ) (i : Fin k) : ℝ := b i - a i

/-- Strict separation condition `a_i < b_i` and `b_i < a_j` for `i < j`. -/
structure SeparatedBands (k : ℕ) where
  a : Fin k → ℝ
  b : Fin k → ℝ
  hab : ∀ i, a i < b i
  hsep : ∀ i j : Fin k, i < j → b i < a j

namespace SeparatedBands

variable (S : SeparatedBands k)

lemma width_pos (i : Fin k) : 0 < intervalWidth S.a S.b i := sub_pos.mpr (S.hab i)

lemma a_lt_b_of_le {i j : Fin k} (hij : i ≤ j) : S.a i < S.b j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact S.hab i
  · exact lt_trans (S.hab i) (lt_trans (S.hsep i j hlt) (S.hab j))

lemma b_strictMono : StrictMono S.b := fun i j hij =>
  lt_trans (S.hsep i j hij) (S.hab j)

lemma a_strictMono : StrictMono S.a := fun i j hij =>
  lt_trans (S.hab i) (S.hsep i j hij)

lemma b_sub_b_ne_zero {i j : Fin k} (hij : i ≠ j) : S.b i - S.b j ≠ 0 :=
  sub_ne_zero.mpr (S.b_strictMono.injective.ne hij)

lemma b_sub_a_ne_zero (i j : Fin k) : S.b i - S.a j ≠ 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact (sub_neg.mpr (S.hsep i j h)).ne
  · exact (sub_pos.mpr (S.hab i)).ne'
  · exact (sub_pos.mpr (lt_trans (S.hab j) (lt_trans (S.hsep j i h) (S.hab i)))).ne'

/-- Upper-triangular operator `B` from `lem:A6`. -/
def Bmat : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if i = j then S.b i
    else if i < j then intervalWidth S.a S.b j
    else 0

/-- Lower-triangular rank-one perturbation `A = B - 1 mᵀ`. -/
def Amat : Matrix (Fin k) (Fin k) ℝ :=
  S.Bmat - Matrix.of fun _ j => intervalWidth S.a S.b j

lemma Amat_apply (i j : Fin k) :
    S.Amat i j = if i < j then 0 else if i = j then S.a i else -intervalWidth S.a S.b j := by
  simp only [Amat, Bmat, Matrix.sub_apply, Matrix.of_apply, intervalWidth]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne]
  · simp
  · simp [h.ne', not_lt.mpr h.le]

/-- Residue weight `r_i = m_i ∏_{j ≠ i} (b_i - a_j)/(b_i - b_j) > 0`. -/
def resWeight (i : Fin k) : ℝ :=
  intervalWidth S.a S.b i *
    ∏ j ∈ Finset.univ.erase i, (S.b i - S.a j) / (S.b i - S.b j)

lemma resWeight_pos (i : Fin k) : 0 < S.resWeight i := by
  apply mul_pos (S.width_pos i)
  apply Finset.prod_pos
  intro j hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  rcases lt_or_gt_of_ne hne with hji | hij
  · exact div_pos (sub_pos.mpr (lt_trans (S.hab j) (lt_trans (S.hsep j i hji) (S.hab i))))
      (sub_pos.mpr (S.b_strictMono hji))
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (S.hsep i j hij))
      (sub_neg.mpr (S.b_strictMono hij))

/-- Leading entry `α_i = m_i ∏_{ℓ < i} (b_i - a_ℓ)/(b_i - b_ℓ) > 0` of row `w_i`. -/
def alphaDiag (i : Fin k) : ℝ :=
  intervalWidth S.a S.b i *
    ∏ ℓ ∈ Finset.univ.filter (· < i), (S.b i - S.a ℓ) / (S.b i - S.b ℓ)

lemma alphaDiag_pos (i : Fin k) : 0 < S.alphaDiag i := by
  apply mul_pos (S.width_pos i)
  apply Finset.prod_pos
  intro ℓ hℓ
  have hlt : ℓ < i := (Finset.mem_filter.mp hℓ).2
  exact div_pos (sub_pos.mpr (lt_trans (S.hab ℓ) (lt_trans (S.hsep ℓ i hlt) (S.hab i))))
    (sub_pos.mpr (S.b_strictMono hlt))

/-- Explicit residue row `w_i` from `lem:A6` (lines 5476–5484). -/
def resRow (i j : Fin k) : ℝ :=
  if j < i then 0
  else if j = i then S.alphaDiag i
  else S.alphaDiag i * (intervalWidth S.a S.b j / (S.b i - S.b j)) *
    ∏ ℓ ∈ Finset.univ.filter (fun ℓ => i < ℓ ∧ ℓ < j), (S.b i - S.a ℓ) / (S.b i - S.b ℓ)

lemma resRow_of_lt {i j : Fin k} (h : j < i) : S.resRow i j = 0 := by
  simp [resRow, h]

lemma resRow_diag (i : Fin k) : S.resRow i i = S.alphaDiag i := by
  simp [resRow]

lemma resRow_neg_of_gt {i j : Fin k} (h : i < j) : S.resRow i j < 0 := by
  simp only [resRow, not_lt.mpr h.le, ↓reduceIte, h.ne']
  have hprod : 0 < ∏ ℓ ∈ Finset.univ.filter (fun ℓ => i < ℓ ∧ ℓ < j),
      (S.b i - S.a ℓ) / (S.b i - S.b ℓ) := by
    apply Finset.prod_pos
    intro ℓ hℓ
    have h1 : i < ℓ := (Finset.mem_filter.mp hℓ).2.1
    exact div_pos_of_neg_of_neg (sub_neg.mpr (S.hsep i ℓ h1)) (sub_neg.mpr (S.b_strictMono h1))
  have hfac : intervalWidth S.a S.b j / (S.b i - S.b j) < 0 :=
    div_neg_of_pos_of_neg (S.width_pos j) (sub_neg.mpr (S.b_strictMono h))
  have h1 : S.alphaDiag i * (intervalWidth S.a S.b j / (S.b i - S.b j)) < 0 :=
    mul_neg_of_pos_of_neg (S.alphaDiag_pos i) hfac
  exact mul_neg_of_neg_of_pos h1 hprod

/-- Key partial-sum identity: for `i ≤ j`,
`∑_{ℓ ≤ j} (w_i)_ℓ = α_i ∏_{i < ℓ ≤ j} (b_i - a_ℓ)/(b_i - b_ℓ)`. -/
lemma resRow_partial_sum (i j : Fin k) (hij : i ≤ j) :
    (∑ ℓ ∈ Finset.univ.filter (· ≤ j), S.resRow i ℓ) =
      S.alphaDiag i *
        ∏ ℓ ∈ Finset.univ.filter (fun ℓ => i < ℓ ∧ ℓ ≤ j), (S.b i - S.a ℓ) / (S.b i - S.b ℓ) := by
  obtain ⟨jv, hjv⟩ := j
  induction jv with
  | zero =>
    have hi0 : i = ⟨0, hjv⟩ := Fin.ext (Nat.eq_zero_of_le_zero hij)
    subst hi0
    have hf1 : Finset.univ.filter (· ≤ (⟨0, hjv⟩ : Fin k)) = {⟨0, hjv⟩} := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]
      exact ⟨fun h => Nat.eq_zero_of_le_zero h, fun h => by change ℓ.val ≤ 0; omega⟩
    have hf2 : Finset.univ.filter (fun ℓ : Fin k => ⟨0, hjv⟩ < ℓ ∧ ℓ ≤ ⟨0, hjv⟩) = ∅ := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro h1 h2; exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
    rw [hf1, hf2]
    simp [resRow_diag]
  | succ n ih =>
    let j' : Fin k := ⟨n + 1, hjv⟩
    rcases eq_or_lt_of_le (show i ≤ j' from hij) with heq | hlt
    · have hsum : (∑ ℓ ∈ Finset.univ.filter (· ≤ j'), S.resRow i ℓ) = S.resRow i i := by
        rw [← heq, Finset.sum_eq_single i]
        · intro ℓ hℓ hne
          exact S.resRow_of_lt (lt_of_le_of_ne (Finset.mem_filter.mp hℓ).2 hne)
        · intro hi; simp at hi
      have hf2 : Finset.univ.filter (fun ℓ : Fin k => i < ℓ ∧ ℓ ≤ j') = ∅ := by
        rw [← heq]
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2; exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
      rw [hsum, hf2, resRow_diag]
      simp
    · let prev : Fin k := ⟨n, Nat.lt_of_succ_lt hjv⟩
      have hip : i ≤ prev := Nat.le_of_lt_succ hlt
      have hsplit_sum : Finset.univ.filter (· ≤ j') =
          insert j' (Finset.univ.filter (· ≤ prev)) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j', prev]
        change ℓ.val ≤ n + 1 ↔ ℓ.val = n + 1 ∨ ℓ.val ≤ n
        omega
      have hnotmem : j' ∉ Finset.univ.filter (· ≤ prev) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, j', prev]
        change ¬ n + 1 ≤ n; omega
      rw [hsplit_sum, Finset.sum_insert hnotmem, ih (Nat.lt_of_succ_lt hjv) hip]
      have hflt : Finset.univ.filter (fun ℓ : Fin k => i < ℓ ∧ ℓ < j') =
          Finset.univ.filter (fun ℓ : Fin k => i < ℓ ∧ ℓ ≤ prev) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, j', prev]
        change (i.val < ℓ.val ∧ ℓ.val < n + 1) ↔ (i.val < ℓ.val ∧ ℓ.val ≤ n)
        omega
      have hsplit_prod : Finset.univ.filter (fun ℓ : Fin k => i < ℓ ∧ ℓ ≤ j') =
          insert j' (Finset.univ.filter (fun ℓ : Fin k => i < ℓ ∧ ℓ ≤ prev)) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j', prev]
        change (i.val < ℓ.val ∧ ℓ.val ≤ n + 1) ↔ (ℓ.val = n + 1 ∨ (i.val < ℓ.val ∧ ℓ.val ≤ n))
        have hlt_val : i.val < n + 1 := hlt
        omega
      have hnotmem2 : j' ∉ Finset.univ.filter (fun ℓ : Fin k => i < ℓ ∧ ℓ ≤ prev) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, j', prev]
        intro h; exact absurd h.2 (by change ¬ n + 1 ≤ n; omega)
      rw [hsplit_prod, Finset.prod_insert hnotmem2]
      have hw : S.resRow i j' =
          S.alphaDiag i * (intervalWidth S.a S.b j' / (S.b i - S.b j')) *
            ∏ ℓ ∈ Finset.univ.filter (fun ℓ => i < ℓ ∧ ℓ ≤ prev),
              (S.b i - S.a ℓ) / (S.b i - S.b ℓ) := by
        simp only [resRow, not_lt.mpr hlt.le, ↓reduceIte, hlt.ne', hflt]
      rw [hw]
      have hne : S.b i - S.b j' ≠ 0 := S.b_sub_b_ne_zero hlt.ne
      have hfac : 1 + intervalWidth S.a S.b j' / (S.b i - S.b j') =
          (S.b i - S.a j') / (S.b i - S.b j') := by
        simp only [intervalWidth]
        field_simp [hne]
        ring
      calc S.alphaDiag i * (intervalWidth S.a S.b j' / (S.b i - S.b j')) *
              ∏ ℓ ∈ Finset.univ.filter (fun ℓ => i < ℓ ∧ ℓ ≤ prev),
                (S.b i - S.a ℓ) / (S.b i - S.b ℓ) +
            S.alphaDiag i *
              ∏ ℓ ∈ Finset.univ.filter (fun ℓ => i < ℓ ∧ ℓ ≤ prev),
                (S.b i - S.a ℓ) / (S.b i - S.b ℓ)
          = S.alphaDiag i * (1 + intervalWidth S.a S.b j' / (S.b i - S.b j')) *
              ∏ ℓ ∈ Finset.univ.filter (fun ℓ => i < ℓ ∧ ℓ ≤ prev),
                (S.b i - S.a ℓ) / (S.b i - S.b ℓ) := by ring
        _ = S.alphaDiag i * ((S.b i - S.a j') / (S.b i - S.b j') *
              ∏ ℓ ∈ Finset.univ.filter (fun ℓ => i < ℓ ∧ ℓ ≤ prev),
                (S.b i - S.a ℓ) / (S.b i - S.b ℓ)) := by rw [hfac]; ring

/-- Row sum of `w_i` equals `r_i`: `∑_j (w_i)_j = r_i`. -/
lemma resRow_sum_eq_resWeight (i : Fin k) :
    (∑ j : Fin k, S.resRow i j) = S.resWeight i := by
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  have hle : i ≤ last := Nat.le_sub_one_of_lt i.isLt
  have hall : Finset.univ.filter (· ≤ last) = Finset.univ := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, last]
    exact Nat.le_sub_one_of_lt ℓ.isLt
  rw [← hall, S.resRow_partial_sum i last hle]
  simp only [alphaDiag, resWeight, mul_assoc]
  congr 1
  rw [← Finset.prod_union]
  · congr 1
    ext ℓ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, last]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact h.ne
      · exact h.ne'
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · left; exact h
      · right; exact ⟨h, Nat.le_sub_one_of_lt ℓ.isLt⟩
  · rw [Finset.disjoint_left]
    intro ℓ h1 h2
    exact absurd (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1) (lt_irrefl _)

/-- Left eigenvector identity: `w_iᵀ B = b_i w_iᵀ`, i.e., `Bᵀ *ᵥ w_i = b_i • w_i`. -/
lemma Bmat_transpose_mulVec_resRow (i : Fin k) :
    S.Bmatᵀ *ᵥ (S.resRow i) = S.b i • (S.resRow i) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
  have hrow : (∑ ℓ : Fin k, S.Bmat ℓ j * S.resRow i ℓ) =
      S.b j * S.resRow i j + intervalWidth S.a S.b j * ∑ ℓ ∈ Finset.univ.filter (· < j), S.resRow i ℓ := by
    have hsplit : ∑ ℓ : Fin k, S.Bmat ℓ j * S.resRow i ℓ =
        S.Bmat j j * S.resRow i j +
          ∑ ℓ ∈ Finset.univ.erase j, S.Bmat ℓ j * S.resRow i ℓ :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    rw [hsplit]
    have hdiag : S.Bmat j j = S.b j := by simp [Bmat]
    rw [hdiag]
    congr 1
    rw [Finset.mul_sum]
    have hsub : Finset.univ.filter (· < j) ⊆ Finset.univ.erase j := fun ℓ hℓ =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hℓ).2.ne, Finset.mem_univ _⟩
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro ℓ hℓ
      have hlt : ℓ < j := (Finset.mem_filter.mp hℓ).2
      simp [Bmat, hlt, hlt.ne]
    · intro ℓ hℓ hnot
      have hne : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
      have hnlt : ¬ ℓ < j := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [Bmat, hne, hnlt]
  rw [hrow]
  rcases lt_trichotomy j i with hji | rfl | hij
  · have h0 : ∑ ℓ ∈ Finset.univ.filter (· < j), S.resRow i ℓ = 0 := by
      apply Finset.sum_eq_zero; intro ℓ hℓ
      exact S.resRow_of_lt (lt_trans (Finset.mem_filter.mp hℓ).2 hji)
    rw [S.resRow_of_lt hji, h0]; ring
  · have h0 : ∑ ℓ ∈ Finset.univ.filter (· < j), S.resRow j ℓ = 0 := by
      apply Finset.sum_eq_zero; intro ℓ hℓ
      exact S.resRow_of_lt (Finset.mem_filter.mp hℓ).2
    rw [h0]; ring
  · obtain ⟨jv, hjv⟩ := j
    have hjv_pos : 0 < jv := lt_of_le_of_lt (Nat.zero_le _) hij
    let prev : Fin k := ⟨jv - 1, by omega⟩
    have hip : i ≤ prev := by
      change i.val ≤ jv - 1
      have : i.val < jv := hij
      omega
    have hflt : Finset.univ.filter (· < (⟨jv, hjv⟩ : Fin k)) =
        Finset.univ.filter (· ≤ prev) := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, prev]
      change ℓ.val < jv ↔ ℓ.val ≤ jv - 1; omega
    rw [hflt, S.resRow_partial_sum i prev hip]
    have hflt2 : Finset.univ.filter (fun ℓ : Fin k => i < ℓ ∧ ℓ < ⟨jv, hjv⟩) =
        Finset.univ.filter (fun ℓ : Fin k => i < ℓ ∧ ℓ ≤ prev) := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, prev]
      change (i.val < ℓ.val ∧ ℓ.val < jv) ↔ (i.val < ℓ.val ∧ ℓ.val ≤ jv - 1); omega
    have hw : S.resRow i ⟨jv, hjv⟩ =
        S.alphaDiag i * (intervalWidth S.a S.b ⟨jv, hjv⟩ / (S.b i - S.b ⟨jv, hjv⟩)) *
          ∏ ℓ ∈ Finset.univ.filter (fun ℓ => i < ℓ ∧ ℓ ≤ prev),
            (S.b i - S.a ℓ) / (S.b i - S.b ℓ) := by
      simp only [resRow, not_lt.mpr hij.le, ↓reduceIte, hij.ne', hflt2]
    have hne : S.b i - S.b ⟨jv, hjv⟩ ≠ 0 := S.b_sub_b_ne_zero hij.ne
    rw [hw]
    field_simp [hne]
    ring

/-- Column sum identity via Lagrange interpolation: `∑_i (w_i)_j = m_j`. -/
lemma resRow_col_sum (j : Fin k) :
    (∑ i : Fin k, S.resRow i j) = intervalWidth S.a S.b j := by
  let s : Finset (Fin k) := Finset.univ.filter (· ≤ j)
  let s_lt : Finset (Fin k) := Finset.univ.filter (· < j)
  have hsum_restrict : (∑ i : Fin k, S.resRow i j) = ∑ i ∈ s, S.resRow i j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hnot
    have hlt : j < i := not_le.mp (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    exact S.resRow_of_lt hlt
  rw [hsum_restrict]
  let P : Polynomial ℝ := ∏ ℓ ∈ s_lt, (Polynomial.X - Polynomial.C (S.a ℓ))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun ℓ _ => Polynomial.monic_X_sub_C _)
  have hP_deg : P.degree = (s_lt.card : WithBot ℕ) := by
    rw [Polynomial.degree_prod_of_monic _ _ (fun ℓ _ => Polynomial.monic_X_sub_C _)]
    simp [Polynomial.degree_X_sub_C]
  have hs_card : s.card = s_lt.card + 1 := by
    have h : s = insert j s_lt := by
      ext i; simp only [s, s_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hnot : j ∉ s_lt := by simp [s_lt]
    rw [h, Finset.card_insert_of_notMem hnot]
  have hinj : Set.InjOn S.b s := S.b_strictMono.injective.injOn
  have hlag := Lagrange.leadingCoeff_eq_sum hinj (P := P) (by rw [hP_deg, hs_card]; norm_cast)
  rw [hP_monic.leadingCoeff] at hlag
  have hterm : ∀ i ∈ s, S.resRow i j =
      intervalWidth S.a S.b j * (P.eval (S.b i) / ∏ ℓ ∈ s.erase i, (S.b i - S.b ℓ)) := by
    intro i hi
    have hij : i ≤ j := (Finset.mem_filter.mp hi).2
    have hPeval : P.eval (S.b i) = ∏ ℓ ∈ s_lt, (S.b i - S.a ℓ) := by
      simp [P, Polynomial.eval_prod]
    rw [hPeval]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [S.resRow_diag, alphaDiag]
      have herase : s.erase i = s_lt := by
        ext ℓ; simp only [s, s_lt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hne, hle⟩ => lt_of_le_of_ne hle hne, fun h => ⟨h.ne, h.le⟩⟩
      rw [herase, Finset.prod_div_distrib]
    · simp only [resRow, not_lt.mpr hlt.le, ↓reduceIte, hlt.ne', alphaDiag]
      -- Split `s_lt` into `{ℓ < i} ∪ {i} ∪ {i < ℓ < j}` and `s.erase i` into `{ℓ < i} ∪ {i < ℓ < j} ∪ {j}`.
      let A := Finset.univ.filter (· < i)
      let B := Finset.univ.filter (fun ℓ : Fin k => i < ℓ ∧ ℓ < j)
      have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun ℓ h1 h2 =>
        absurd (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1) (lt_irrefl _)
      have hiA : i ∉ A := by simp [A]
      have hiB : i ∉ B := by simp [B]
      have hjA : j ∉ A := by simp [A, not_lt.mpr hlt.le]
      have hjB : j ∉ B := by simp [B]
      have hs_lt_eq : s_lt = insert i (A ∪ B) := by
        ext ℓ
        simp only [s_lt, A, B, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_union]
        constructor
        · intro hℓj
          rcases lt_trichotomy ℓ i with h | rfl | h
          · right; left; exact h
          · left; rfl
          · right; right; exact ⟨h, hℓj⟩
        · rintro (rfl | h | ⟨_, h2⟩)
          · exact hlt
          · exact lt_trans h hlt
          · exact h2
      have hserase_eq : s.erase i = insert j (A ∪ B) := by
        ext ℓ
        simp only [s, A, B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_union]
        constructor
        · intro ⟨hne, hle⟩
          rcases eq_or_lt_of_le hle with rfl | hℓj
          · left; rfl
          · rcases lt_or_gt_of_ne hne with h | h
            · right; left; exact h
            · right; right; exact ⟨h, hℓj⟩
        · rintro (rfl | h | ⟨h1, h2⟩)
          · exact ⟨hlt.ne', le_rfl⟩
          · exact ⟨h.ne, le_trans h.le hlt.le⟩
          · exact ⟨h1.ne', h2.le⟩
      rw [hs_lt_eq, hserase_eq,
          Finset.prod_insert (by simp [hiA, hiB]),
          Finset.prod_insert (by simp [hjA, hjB]),
          Finset.prod_union hdisjAB, Finset.prod_union hdisjAB,
          Finset.prod_div_distrib, Finset.prod_div_distrib]
      have hne_ij : S.b i - S.b j ≠ 0 := S.b_sub_b_ne_zero hlt.ne
      have hneA : ∏ ℓ ∈ A, (S.b i - S.b ℓ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun ℓ hℓ => S.b_sub_b_ne_zero (Finset.mem_filter.mp hℓ).2.ne'
      have hneB : ∏ ℓ ∈ B, (S.b i - S.b ℓ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun ℓ hℓ => S.b_sub_b_ne_zero (Finset.mem_filter.mp hℓ).2.1.ne
      simp only [intervalWidth, A, B] at hneA hneB ⊢
      field_simp [hne_ij, hneA, hneB]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hlag, mul_one]

/-- Forward pivot `F_i` from `lem:A6` (`eq:A7-trace`). -/
def fwdPivot (i : Fin k) : ℝ :=
  intervalWidth S.a S.b i *
    (∏ j ∈ Finset.univ.filter (· < i), (S.b i - S.a j) / (S.b i - S.b j)) *
    (∏ j ∈ Finset.univ.filter (i < ·), (S.b j - S.b i) / (S.a j - S.b i))

/-- Backward pivot `F'_i` from `lem:A6` (line 5500). -/
def bwdPivot (i : Fin k) : ℝ :=
  intervalWidth S.a S.b i *
    (∏ j ∈ Finset.univ.filter (· < i), (S.a i - S.a j) / (S.a i - S.b j)) *
    (∏ j ∈ Finset.univ.filter (i < ·), (S.b j - S.a i) / (S.a j - S.a i))

lemma fwdPivot_pos (i : Fin k) : 0 < S.fwdPivot i := by
  apply mul_pos
  · apply mul_pos (S.width_pos i)
    apply Finset.prod_pos
    intro j hj
    have hlt : j < i := (Finset.mem_filter.mp hj).2
    exact div_pos (sub_pos.mpr (lt_trans (S.hab j) (lt_trans (S.hsep j i hlt) (S.hab i))))
      (sub_pos.mpr (S.b_strictMono hlt))
  · apply Finset.prod_pos
    intro j hj
    have hlt : i < j := (Finset.mem_filter.mp hj).2
    exact div_pos (sub_pos.mpr (S.b_strictMono hlt)) (sub_pos.mpr (S.hsep i j hlt))

lemma bwdPivot_pos (i : Fin k) : 0 < S.bwdPivot i := by
  apply mul_pos
  · apply mul_pos (S.width_pos i)
    apply Finset.prod_pos
    intro j hj
    have hlt : j < i := (Finset.mem_filter.mp hj).2
    exact div_pos (sub_pos.mpr (S.a_strictMono hlt)) (sub_pos.mpr (S.hsep j i hlt))
  · apply Finset.prod_pos
    intro j hj
    have hlt : i < j := (Finset.mem_filter.mp hj).2
    exact div_pos (sub_pos.mpr (lt_trans (S.hab i) (lt_trans (S.hsep i j hlt) (S.hab j))))
      (sub_pos.mpr (S.a_strictMono hlt))

lemma alphaDiag_sq_div_resWeight (i : Fin k) :
    (S.alphaDiag i) ^ 2 / S.resWeight i = S.fwdPivot i := by
  simp only [alphaDiag, resWeight, fwdPivot]
  have herase : Finset.univ.erase i =
      Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
      Finset.mem_filter]
    exact ne_iff_lt_or_gt (a := j) (b := i)
  have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) :=
    Finset.disjoint_left.mpr fun j h1 h2 =>
      absurd (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2) (lt_irrefl _)
  rw [herase, Finset.prod_union hdisj]
  have hgt_inv : (∏ j ∈ Finset.univ.filter (i < ·), (S.b i - S.a j) / (S.b i - S.b j))⁻¹ =
      ∏ j ∈ Finset.univ.filter (i < ·), (S.b j - S.b i) / (S.a j - S.b i) := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [inv_div]
    have h1 : S.b i - S.b j = -(S.b j - S.b i) := by ring
    have h2 : S.b i - S.a j = -(S.a j - S.b i) := by ring
    rw [h1, h2, neg_div_neg_eq]
  have hm : intervalWidth S.a S.b i ≠ 0 := (S.width_pos i).ne'
  have hP1 : (∏ j ∈ Finset.univ.filter (· < i), (S.b i - S.a j) / (S.b i - S.b j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      div_ne_zero (S.b_sub_a_ne_zero i j) (S.b_sub_b_ne_zero (Finset.mem_filter.mp hj).2.ne')
  have hP2 : (∏ j ∈ Finset.univ.filter (i < ·), (S.b i - S.a j) / (S.b i - S.b j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      div_ne_zero (S.b_sub_a_ne_zero i j) (S.b_sub_b_ne_zero (Finset.mem_filter.mp hj).2.ne)
  rw [← hgt_inv]
  field_simp [hm, hP1, hP2]

/-- Upper-triangular forward Cholesky factor `R_{ij} = (w_i)_j / √r_i` of `P`. -/
def fwdChol : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => S.resRow i j / Real.sqrt (S.resWeight i)

lemma fwdChol_upperTri {i j : Fin k} (h : j < i) : S.fwdChol i j = 0 := by
  simp [fwdChol, S.resRow_of_lt h]

lemma fwdChol_diag (i : Fin k) : S.fwdChol i i = Real.sqrt (S.fwdPivot i) := by
  simp only [fwdChol, Matrix.of_apply, S.resRow_diag]
  rw [← S.alphaDiag_sq_div_resWeight, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (S.alphaDiag_pos i).le]

lemma fwdChol_diag_pos (i : Fin k) : 0 < S.fwdChol i i := by
  rw [S.fwdChol_diag]
  exact Real.sqrt_pos.mpr (S.fwdPivot_pos i)

/-- The common positive definite metric `P = Rᵀ R = ∑_i w_i w_iᵀ / r_i`. -/
def metricP : Matrix (Fin k) (Fin k) ℝ := S.fwdCholᵀ * S.fwdChol

lemma metricP_apply (i j : Fin k) :
    S.metricP i j = ∑ ℓ : Fin k, S.resRow ℓ i * S.resRow ℓ j / S.resWeight ℓ := by
  simp only [metricP, Matrix.mul_apply, Matrix.transpose_apply, fwdChol, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [div_mul_div_comm, Real.mul_self_sqrt (S.resWeight_pos ℓ).le]

lemma metricP_symm : S.metricPᵀ = S.metricP := by
  simp [metricP]

lemma metricP_posDef : S.metricP.PosDef := by
  have htri := tri_inv_props (α := Fin k) (· < ·) (fun a => lt_irrefl a)
    (fun _ _ _ => lt_trans) S.fwdChol
    (fun i j hne => by
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inr h
      · exact Or.inl rfl
      · exact absurd (S.fwdChol_upperTri h) hne)
    (fun i => (S.fwdChol_diag_pos i).ne')
  exact posDef_transpose_mul_self htri.1

/-- `P B = Bᵀ P`. -/
lemma metricP_mul_Bmat : S.metricP * S.Bmat = S.Bmatᵀ * S.metricP := by
  ext i j
  simp only [Matrix.mul_apply, S.metricP_apply]
  have hLHS : ∑ t : Fin k, (∑ ℓ : Fin k, S.resRow ℓ i * S.resRow ℓ t / S.resWeight ℓ) * S.Bmat t j =
      ∑ ℓ : Fin k, (S.resRow ℓ i / S.resWeight ℓ) * ((S.Bmatᵀ *ᵥ S.resRow ℓ) j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ℓ _
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _; ring
  have hRHS : ∑ t : Fin k, S.Bmatᵀ i t * (∑ ℓ : Fin k, S.resRow ℓ t * S.resRow ℓ j / S.resWeight ℓ) =
      ∑ ℓ : Fin k, ((S.Bmatᵀ *ᵥ S.resRow ℓ) i) * (S.resRow ℓ j / S.resWeight ℓ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ℓ _
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro t _; ring
  rw [hLHS, hRHS]
  apply Finset.sum_congr rfl; intro ℓ _
  rw [S.Bmat_transpose_mulVec_resRow ℓ]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `P 1 = m`. -/
lemma metricP_mulVec_one : S.metricP *ᵥ (fun _ => 1) = intervalWidth S.a S.b := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, S.metricP_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ ℓ : Fin k, (∑ j : Fin k, S.resRow ℓ i * S.resRow ℓ j / S.resWeight ℓ) =
      S.resRow ℓ i := by
    intro ℓ
    have h1 : (∑ j : Fin k, S.resRow ℓ i * S.resRow ℓ j / S.resWeight ℓ) =
        (S.resRow ℓ i / S.resWeight ℓ) * ∑ j : Fin k, S.resRow ℓ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, S.resRow_sum_eq_resWeight ℓ, div_mul_cancel₀ _ (S.resWeight_pos ℓ).ne']
  simp_rw [hinner]
  exact S.resRow_col_sum i

/-- Uniqueness of the symmetric metric solving `Q B = Bᵀ Q` and `Q 1 = m`. -/
lemma metricP_unique (Q : Matrix (Fin k) (Fin k) ℝ)
    (hQsym : Qᵀ = Q) (hQB : Q * S.Bmat = S.Bmatᵀ * Q)
    (hQ1 : Q *ᵥ (fun _ => 1) = intervalWidth S.a S.b) :
    Q = S.metricP := by
  let Δ := Q - S.metricP
  suffices hΔ : Δ = 0 from sub_eq_zero.mp hΔ
  have hΔsym : Δᵀ = Δ := by simp [Δ, hQsym, S.metricP_symm]
  have hΔB : Δ * S.Bmat = S.Bmatᵀ * Δ := by
    simp only [Δ, Matrix.sub_mul, Matrix.mul_sub, hQB, S.metricP_mul_Bmat]
  have hΔ1 : Δ *ᵥ (fun _ => 1) = 0 := by
    simp only [Δ, Matrix.sub_mulVec, hQ1, S.metricP_mulVec_one, sub_self]
  have hPdet : IsUnit S.metricP.det := by
    have htri := tri_inv_props (α := Fin k) (· < ·) (fun a => lt_irrefl a)
      (fun _ _ _ => lt_trans) S.fwdChol
      (fun i j hne => by
        rcases lt_trichotomy i j with h | rfl | h
        · exact Or.inr h
        · exact Or.inl rfl
        · exact absurd (S.fwdChol_upperTri h) hne)
      (fun i => (S.fwdChol_diag_pos i).ne')
    simp only [metricP, Matrix.det_mul, Matrix.det_transpose]
    exact htri.1.mul htri.1
  have hPPinv : S.metricP * S.metricP⁻¹ = 1 := Matrix.mul_nonsing_inv _ hPdet
  have hPinvP : S.metricP⁻¹ * S.metricP = 1 := Matrix.nonsing_inv_mul _ hPdet
  -- Right eigenvectors `v_i = P⁻¹ w_i` of `B`.
  let v : Fin k → Fin k → ℝ := fun i => S.metricP⁻¹ *ᵥ (S.resRow i)
  have hBv : ∀ i, S.Bmat *ᵥ (v i) = S.b i • (v i) := by
    intro i
    have hPv : S.metricP *ᵥ (v i) = S.resRow i := by
      dsimp only [v]; rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
    have h1 : S.metricP *ᵥ (S.Bmat *ᵥ v i) = S.metricP *ᵥ (S.b i • v i) := by
      calc S.metricP *ᵥ (S.Bmat *ᵥ v i)
          = (S.metricP * S.Bmat) *ᵥ v i := Matrix.mulVec_mulVec _ _ _
        _ = (S.Bmatᵀ * S.metricP) *ᵥ v i := by rw [S.metricP_mul_Bmat]
        _ = S.Bmatᵀ *ᵥ (S.metricP *ᵥ v i) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = S.Bmatᵀ *ᵥ S.resRow i := by rw [hPv]
        _ = S.b i • S.resRow i := S.Bmat_transpose_mulVec_resRow i
        _ = S.b i • (S.metricP *ᵥ v i) := by rw [hPv]
        _ = S.metricP *ᵥ (S.b i • v i) := (Matrix.mulVec_smul _ _ _).symm
    calc S.Bmat *ᵥ v i
        = (S.metricP⁻¹ * S.metricP) *ᵥ (S.Bmat *ᵥ v i) := by rw [hPinvP, Matrix.one_mulVec]
      _ = S.metricP⁻¹ *ᵥ (S.metricP *ᵥ (S.Bmat *ᵥ v i)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = S.metricP⁻¹ *ᵥ (S.metricP *ᵥ (S.b i • v i)) := by rw [h1]
      _ = (S.metricP⁻¹ * S.metricP) *ᵥ (S.b i • v i) := Matrix.mulVec_mulVec _ _ _
      _ = S.b i • v i := by rw [hPinvP, Matrix.one_mulVec]
  have hv_sum : (∑ i : Fin k, v i) = fun _ => 1 := by
    have h1 : S.metricP *ᵥ (∑ i : Fin k, v i) = S.metricP *ᵥ (fun _ => 1) := by
      rw [Matrix.mulVec_sum, S.metricP_mulVec_one]
      have hterm : ∀ i, S.metricP *ᵥ v i = S.resRow i := fun i => by
        dsimp only [v]; rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
      simp_rw [hterm]
      ext j; simp only [Finset.sum_apply]; exact S.resRow_col_sum j
    have := congrArg S.metricP⁻¹.mulVec h1
    simpa [Matrix.mulVec_mulVec, hPinvP] using this
  -- Orthogonality: `v_i ⬝ᵥ (Δ *ᵥ v_j) = 0` for all `i, j`.
  have hpair_ne : ∀ i j : Fin k, i ≠ j → v i ⬝ᵥ (Δ *ᵥ v j) = 0 := by
    intro i j hij
    have h1 : S.b j * (v i ⬝ᵥ (Δ *ᵥ v j)) = S.b i * (v i ⬝ᵥ (Δ *ᵥ v j)) := by
      calc S.b j * (v i ⬝ᵥ (Δ *ᵥ v j))
          = v i ⬝ᵥ (Δ *ᵥ (S.b j • v j)) := by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        _ = v i ⬝ᵥ ((Δ * S.Bmat) *ᵥ v j) := by rw [← hBv j, Matrix.mulVec_mulVec]
        _ = v i ⬝ᵥ ((S.Bmatᵀ * Δ) *ᵥ v j) := by rw [hΔB]
        _ = (S.Bmat *ᵥ v i) ⬝ᵥ (Δ *ᵥ v j) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = (S.b i • v i) ⬝ᵥ (Δ *ᵥ v j) := by rw [hBv i]
        _ = S.b i * (v i ⬝ᵥ (Δ *ᵥ v j)) := by rw [smul_dotProduct, smul_eq_mul]
    have hne : S.b j - S.b i ≠ 0 := S.b_sub_b_ne_zero hij.symm
    have h2 : (S.b j - S.b i) * (v i ⬝ᵥ (Δ *ᵥ v j)) = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hne
  have hpair_all : ∀ i j : Fin k, v i ⬝ᵥ (Δ *ᵥ v j) = 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h0 : v i ⬝ᵥ (Δ *ᵥ (∑ l : Fin k, v l)) = 0 := by
        rw [hv_sum, hΔ1, dotProduct_zero]
      rw [Matrix.mulVec_sum, dotProduct_sum] at h0
      rw [Finset.sum_eq_single i] at h0
      · exact h0
      · intro l _ hli; exact hpair_ne i l hli.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · exact hpair_ne i j hij
  -- Form the invertible matrix `V` with columns `v_i`: `P * V = Wᵀ` where `W_{ij} = (w_i)_j`.
  let V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r c => v c r
  let W : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => S.resRow i j
  have hPV : S.metricP * V = Wᵀ := by
    ext r c
    have hcol : (S.metricP *ᵥ v c) r = S.resRow c r := by
      dsimp only [v]; rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, V, W] using hcol
  have hWdet : IsUnit W.det := (tri_inv_props (α := Fin k) (· < ·) (fun a => lt_irrefl a)
    (fun _ _ _ => lt_trans) W
    (fun i j hne => by
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inr h
      · exact Or.inl rfl
      · exact absurd (S.resRow_of_lt h) hne)
    (fun i => by rw [show W i i = S.alphaDiag i from S.resRow_diag i]; exact (S.alphaDiag_pos i).ne')).1
  have hVdet : IsUnit V.det := by
    have hdet_eq : S.metricP.det * V.det = W.det := by
      rw [← Matrix.det_mul, hPV, Matrix.det_transpose]
    exact isUnit_of_mul_isUnit_right (hdet_eq.symm ▸ hWdet)
  have hVΔV : Vᵀ * Δ * V = 0 := by
    ext i j
    have h1 : (Vᵀ * Δ * V) i j = v i ⬝ᵥ (Δ *ᵥ v j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, V,
        Matrix.of_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro t _; ring
    rw [h1, hpair_all i j, Matrix.zero_apply]
  have hVinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hVdet
  have hVtinv : (Vᵀ)⁻¹ * Vᵀ = 1 := Matrix.nonsing_inv_mul Vᵀ (by rwa [Matrix.det_transpose])
  calc Δ = ((Vᵀ)⁻¹ * Vᵀ) * Δ * (V * V⁻¹) := by rw [hVtinv, hVinv, Matrix.one_mul, Matrix.mul_one]
    _ = (Vᵀ)⁻¹ * (Vᵀ * Δ * V) * V⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hVΔV, Matrix.mul_zero, Matrix.zero_mul]

/-- Trace bound for `P`: `Tr P ≤ 2 ∑_{i < k-1} F_i + F_{k-1}` (lines 5489–5493). -/
lemma metricP_trace_le (hk : 0 < k) :
    S.metricP.trace ≤
      2 * (∑ i : Fin k, if i.val + 1 < k then S.fwdPivot i else 0) +
      S.fwdPivot ⟨k - 1, Nat.sub_lt hk one_pos⟩ := by
  have htr : S.metricP.trace = ∑ i : Fin k, (∑ j : Fin k, (S.resRow i j) ^ 2) / S.resWeight i := by
    simp only [Matrix.trace, Matrix.diag, S.metricP_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [htr]
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  have hrow_last : (∑ j : Fin k, (S.resRow last j) ^ 2) / S.resWeight last = S.fwdPivot last := by
    rw [Finset.sum_eq_single last]
    · rw [S.resRow_diag, S.alphaDiag_sq_div_resWeight]
    · intro j _ hne
      have hlt : j < last := lt_of_le_of_ne (Nat.le_sub_one_of_lt j.isLt) hne
      rw [S.resRow_of_lt hlt, zero_pow two_ne_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrow_lt : ∀ i : Fin k, i ≠ last →
      (∑ j : Fin k, (S.resRow i j) ^ 2) / S.resWeight i ≤ 2 * S.fwdPivot i := by
    intro i _
    rw [← S.alphaDiag_sq_div_resWeight]
    have hsplit : ∑ j : Fin k, (S.resRow i j) ^ 2 =
        (S.alphaDiag i) ^ 2 + ∑ j ∈ Finset.univ.filter (i < ·), (S.resRow i j) ^ 2 := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun j => (S.resRow i j) ^ 2)
        (Finset.mem_univ i)).symm
      rw [h1, S.resRow_diag]
      congr 1
      symm
      apply Finset.sum_subset (fun j hj => Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hj).2.ne', Finset.mem_univ _⟩)
      intro j hj hnot
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hlt : j < i := lt_of_le_of_ne (not_lt.mp fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hne
      rw [S.resRow_of_lt hlt, zero_pow two_ne_zero]
    have hsum_neg : ∑ j ∈ Finset.univ.filter (i < ·), (-S.resRow i j) =
        S.alphaDiag i - S.resWeight i := by
      have hall := S.resRow_sum_eq_resWeight i
      have h2 := (Finset.add_sum_erase Finset.univ (fun j => S.resRow i j)
        (Finset.mem_univ i)).symm
      rw [h2, S.resRow_diag] at hall
      have hgt : ∑ j ∈ Finset.univ.erase i, S.resRow i j =
          ∑ j ∈ Finset.univ.filter (i < ·), S.resRow i j := by
        symm
        apply Finset.sum_subset (fun j hj => Finset.mem_erase.mpr
          ⟨(Finset.mem_filter.mp hj).2.ne', Finset.mem_univ _⟩)
        intro j hj hnot
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        have hlt : j < i := lt_of_le_of_ne (not_lt.mp fun h =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hne
        exact S.resRow_of_lt hlt
      rw [hgt] at hall
      rw [Finset.sum_neg_distrib]
      linarith
    have hsq_le : ∑ j ∈ Finset.univ.filter (i < ·), (S.resRow i j) ^ 2 ≤ (S.alphaDiag i) ^ 2 := by
      have hnonneg : ∀ j ∈ Finset.univ.filter (i < ·), 0 ≤ -S.resRow i j := fun j hj =>
        neg_nonneg.mpr (S.resRow_neg_of_gt (Finset.mem_filter.mp hj).2).le
      have hsq_eq : ∑ j ∈ Finset.univ.filter (i < ·), (S.resRow i j) ^ 2 =
          ∑ j ∈ Finset.univ.filter (i < ·), (-S.resRow i j) ^ 2 := by
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hsq_eq]
      have hle1 : ∑ j ∈ Finset.univ.filter (i < ·), (-S.resRow i j) ^ 2 ≤
          (∑ j ∈ Finset.univ.filter (i < ·), (-S.resRow i j)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg hnonneg
      have hle2 : ∑ j ∈ Finset.univ.filter (i < ·), (-S.resRow i j) ≤ S.alphaDiag i := by
        linarith [S.resWeight_pos i]
      have hnn_sum : 0 ≤ ∑ j ∈ Finset.univ.filter (i < ·), (-S.resRow i j) :=
        Finset.sum_nonneg hnonneg
      exact hle1.trans (sq_le_sq' (by linarith [S.alphaDiag_pos i]) hle2)
    rw [hsplit]
    have hr := S.resWeight_pos i
    rw [div_le_iff₀ hr]
    have : 2 * ((S.alphaDiag i) ^ 2 / S.resWeight i) * S.resWeight i = 2 * (S.alphaDiag i) ^ 2 := by
      field_simp [hr.ne']
    linarith
  have hsplit_all : ∑ i : Fin k, (∑ j : Fin k, (S.resRow i j) ^ 2) / S.resWeight i =
      (∑ j : Fin k, (S.resRow last j) ^ 2) / S.resWeight last +
        ∑ i ∈ Finset.univ.erase last, (∑ j : Fin k, (S.resRow i j) ^ 2) / S.resWeight i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ last)).symm
  rw [hsplit_all, hrow_last]
  have hsum_er : ∑ i ∈ Finset.univ.erase last, (∑ j : Fin k, (S.resRow i j) ^ 2) / S.resWeight i ≤
      2 * ∑ i : Fin k, if i.val + 1 < k then S.fwdPivot i else 0 := by
    calc ∑ i ∈ Finset.univ.erase last, (∑ j : Fin k, (S.resRow i j) ^ 2) / S.resWeight i
        ≤ ∑ i ∈ Finset.univ.erase last, 2 * S.fwdPivot i :=
          Finset.sum_le_sum fun i hi => hrow_lt i (Finset.mem_erase.mp hi).1
      _ = 2 * ∑ i ∈ Finset.univ.erase last, S.fwdPivot i := by rw [← Finset.mul_sum]
      _ = 2 * ∑ i : Fin k, if i.val + 1 < k then S.fwdPivot i else 0 := by
          congr 1
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter,
            ne_eq, Fin.ext_iff, last]
          have := i.isLt
          omega
  linarith

/-- Reflected and reversed separated bands `[-b_{rev i}, -a_{rev i}]`. -/
def reflectRev : SeparatedBands k where
  a := fun i => -S.b i.rev
  b := fun i => -S.a i.rev
  hab := fun i => neg_lt_neg (S.hab i.rev)
  hsep := fun i j hij => neg_lt_neg (S.hsep j.rev i.rev (Fin.rev_lt_rev.mpr hij))

/-- Backward lower-triangular Cholesky factor `R'` obtained by reversing `reflectRev.fwdChol`. -/
def bwdChol : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => S.reflectRev.fwdChol i.rev j.rev

lemma bwdChol_lowerTri {i j : Fin k} (h : i < j) : S.bwdChol i j = 0 := by
  simp only [bwdChol, Matrix.of_apply]
  exact S.reflectRev.fwdChol_upperTri (Fin.rev_lt_rev.mpr h)

lemma reflectRev_fwdPivot (i : Fin k) :
    S.reflectRev.fwdPivot i.rev = S.bwdPivot i := by
  simp only [fwdPivot, bwdPivot, reflectRev, intervalWidth]
  have hm : -S.a i.rev.rev - -S.b i.rev.rev = S.b i - S.a i := by simp; ring
  rw [hm]
  have h1 : (∏ j ∈ Finset.univ.filter (· < i.rev),
      (-S.a i.rev.rev - -S.b j.rev) / (-S.a i.rev.rev - -S.a j.rev)) =
      ∏ j ∈ Finset.univ.filter (i < ·), (S.b j - S.a i) / (S.a j - S.a i) := by
    refine Finset.prod_equiv Fin.revPerm (fun j => ?_) (fun j _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply]
      exact ⟨fun h => by simpa using Fin.rev_lt_rev.mpr h,
        fun h => by simpa using Fin.rev_lt_rev.mpr h⟩
    · simp only [Fin.rev_rev, Fin.revPerm_apply]; ring
  have h2 : (∏ j ∈ Finset.univ.filter (i.rev < ·),
      (-S.a j.rev - -S.a i.rev.rev) / (-S.b j.rev - -S.a i.rev.rev)) =
      ∏ j ∈ Finset.univ.filter (· < i), (S.a i - S.a j) / (S.a i - S.b j) := by
    refine Finset.prod_equiv Fin.revPerm (fun j => ?_) (fun j _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply]
      exact ⟨fun h => by simpa using Fin.rev_lt_rev.mpr h,
        fun h => by simpa using Fin.rev_lt_rev.mpr h⟩
    · simp only [Fin.rev_rev, Fin.revPerm_apply]; ring
  rw [h1, h2]
  ring

lemma bwdChol_diag (i : Fin k) : S.bwdChol i i = Real.sqrt (S.bwdPivot i) := by
  simp only [bwdChol, Matrix.of_apply, S.reflectRev.fwdChol_diag, S.reflectRev_fwdPivot]

lemma bwdChol_diag_pos (i : Fin k) : 0 < S.bwdChol i i := by
  rw [S.bwdChol_diag]
  exact Real.sqrt_pos.mpr (S.bwdPivot_pos i)

/-- Reversal symmetry: `P = (R')ᵀ R'`, giving the backward Cholesky factorization of `P`. -/
lemma metricP_eq_bwdChol : S.metricP = S.bwdCholᵀ * S.bwdChol := by
  let Q : Matrix (Fin k) (Fin k) ℝ := S.bwdCholᵀ * S.bwdChol
  symm
  apply S.metricP_unique Q
  · simp [Q]
  · -- First show `Q i j = S.reflectRev.metricP i.rev j.rev`
    have hQ_eq : ∀ i j : Fin k, Q i j = S.reflectRev.metricP i.rev j.rev := by
      intro i j
      simp only [Q, metricP, bwdChol, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_equiv Fin.revPerm (by simp) (fun _ _ => rfl)
    -- Show `S.reflectRev.Bmat i.rev j.rev = -S.Amat i j`
    have hB_rev : ∀ i j : Fin k, S.reflectRev.Bmat i.rev j.rev = -S.Amat i j := by
      intro i j
      simp only [Bmat, S.Amat_apply, reflectRev, intervalWidth, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
        simp [hij, hrev.ne', not_lt.mpr hrev.le]
      · simp
      · have hrev : i.rev < j.rev := Fin.rev_lt_rev.mpr hji
        simp [hji.ne', not_lt.mpr hji.le, hrev, hrev.ne]; ring
    -- Show `Q *ᵥ 1 = m` first (needed for `Q * B = Bᵀ * Q`)
    have hQ1 : Q *ᵥ (fun _ => 1) = intervalWidth S.a S.b := by
      ext i
      simp only [Matrix.mulVec, dotProduct, mul_one, hQ_eq]
      have h1 := congrFun S.reflectRev.metricP_mulVec_one i.rev
      simp only [Matrix.mulVec, dotProduct, mul_one] at h1
      have hsum : (∑ j : Fin k, S.reflectRev.metricP i.rev j.rev) =
          ∑ j : Fin k, S.reflectRev.metricP i.rev j :=
        Finset.sum_equiv Fin.revPerm (by simp) (fun _ _ => rfl)
      rw [hsum, h1]
      simp only [reflectRev, intervalWidth, Fin.rev_rev]; ring
    -- Show `Q * (-A) = (-A)ᵀ * Q`
    have hQA : Q * S.Amat = S.Amatᵀ * Q := by
      ext i j
      have h1 := congrFun (congrFun S.reflectRev.metricP_mul_Bmat i.rev) j.rev
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h1 ⊢
      have hL : (∑ t : Fin k, Q i t * S.Amat t j) =
          -(∑ t : Fin k, S.reflectRev.metricP i.rev t * S.reflectRev.Bmat t j.rev) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_equiv Fin.revPerm (by simp) fun t _ => ?_
        simp only [Fin.revPerm_apply, hQ_eq, hB_rev]; ring
      have hR : (∑ t : Fin k, S.Amat t i * Q t j) =
          -(∑ t : Fin k, S.reflectRev.Bmat t i.rev * S.reflectRev.metricP t j.rev) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_equiv Fin.revPerm (by simp) fun t _ => ?_
        simp only [Fin.revPerm_apply, hQ_eq, hB_rev]; ring
      rw [hL, hR, h1]
    -- Deduce `Q * B = Bᵀ * Q` from `B = A + 1 mᵀ` and `Q *ᵥ 1 = m`.
    have hBA : S.Bmat = S.Amat + Matrix.of fun _ j => intervalWidth S.a S.b j := by
      simp [Amat]
    have hQsym : Qᵀ = Q := by simp [Q]
    rw [hBA, Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul, hQA]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hL : ∑ t : Fin k, Q i t * intervalWidth S.a S.b j =
        (Q *ᵥ (fun _ => 1)) i * intervalWidth S.a S.b j := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_mul]
    have hR : ∑ t : Fin k, intervalWidth S.a S.b i * Q t j =
        intervalWidth S.a S.b i * (Q *ᵥ (fun _ => 1)) j := by
      rw [← Finset.mul_sum]
      congr 1
      have hQt : ∀ t, Q t j = Q j t := fun t => by
        have := congrFun (congrFun hQsym j) t
        simpa [Matrix.transpose_apply] using this
      simp only [Matrix.mulVec, dotProduct, mul_one, hQt]
    rw [hL, hR, hQ1]
  · ext i
    have hQ_eq : ∀ r c : Fin k, Q r c = S.reflectRev.metricP r.rev c.rev := by
      intro r c
      simp only [Q, metricP, bwdChol, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_equiv Fin.revPerm (by simp) (fun _ _ => rfl)
    simp only [Matrix.mulVec, dotProduct, mul_one, hQ_eq]
    have h1 := congrFun S.reflectRev.metricP_mulVec_one i.rev
    simp only [Matrix.mulVec, dotProduct, mul_one] at h1
    have hsum : (∑ j : Fin k, S.reflectRev.metricP i.rev j.rev) =
        ∑ j : Fin k, S.reflectRev.metricP i.rev j :=
      Finset.sum_equiv Fin.revPerm (by simp) (fun _ _ => rfl)
    rw [hsum, h1]
    simp only [reflectRev, intervalWidth, Fin.rev_rev]; ring

/-! ### Sign-Block Decomposition `(G, K, U, L)` and Lemma `lem:A6` -/

/-- Sign diagonal matrix `D = diag(ε_i)` with `ε_i = -1` for `i < s` and `+1` for `s ≤ i`. -/
def signDiag (s : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i => if i.val < s then (-1 : ℝ) else 1

/-- Real symmetric matrix `G = (P + D P D) / 2` (block diagonal in the sign split). -/
def matG (s : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  (1 / 2 : ℝ) • (S.metricP + signDiag s * S.metricP * signDiag s)

/-- Real symmetric matrix `K = (D P D - P) / 2` (negated off-diagonal blocks of `P`). -/
def matK (s : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  (1 / 2 : ℝ) • (signDiag s * S.metricP * signDiag s - S.metricP)

lemma matG_apply (s : ℕ) (i j : Fin k) :
    S.matG s i j = if (i.val < s ↔ j.val < s) then S.metricP i j else 0 := by
  simp only [matG, signDiag, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  by_cases hi : i.val < s <;> by_cases hj : j.val < s <;> simp [hi, hj] <;> ring

lemma matK_apply (s : ℕ) (i j : Fin k) :
    S.matK s i j = if (i.val < s ↔ j.val < s) then 0 else -S.metricP i j := by
  simp only [matK, signDiag, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  by_cases hi : i.val < s <;> by_cases hj : j.val < s <;> simp [hi, hj] <;> ring

lemma matG_symm (s : ℕ) : (S.matG s)ᵀ = S.matG s := by
  ext i j
  simp only [Matrix.transpose_apply, S.matG_apply]
  have hP := congrFun (congrFun S.metricP_symm i) j
  simp only [Matrix.transpose_apply] at hP
  by_cases hi : i.val < s <;> by_cases hj : j.val < s <;> simp [hi, hj, hP]

lemma matK_symm (s : ℕ) : (S.matK s)ᵀ = S.matK s := by
  ext i j
  simp only [Matrix.transpose_apply, S.matK_apply]
  have hP := congrFun (congrFun S.metricP_symm i) j
  simp only [Matrix.transpose_apply] at hP
  by_cases hi : i.val < s <;> by_cases hj : j.val < s <;> simp [hi, hj, hP]

lemma matG_trace (s : ℕ) : (S.matG s).trace = S.metricP.trace := by
  simp only [Matrix.trace, Matrix.diag, S.matG_apply, iff_self, ↓reduceIte]

/-- Complex signal vector `x(z)` with entries `conj z` for `i < s` and `z` for `s ≤ i`. -/
def signedVec (s : ℕ) (z : ℂ) (i : Fin k) : ℂ :=
  if i.val < s then starRingEnd ℂ z else z

/-- Quadratic form identity `eq:A7-quad`:
`x(z)* G x(z) - Re(x(z)ᵀ K x(z)) = r |z|²`. -/
lemma quad_identity (s : ℕ) (z : ℂ) :
    (∑ i : Fin k, ∑ j : Fin k,
        (starRingEnd ℂ (signedVec s z i) * (S.matG s i j : ℂ) * signedVec s z j
         - signedVec s z i * (S.matK s i j : ℂ) * signedVec s z j)).re =
      (∑ i : Fin k, intervalWidth S.a S.b i) * Complex.normSq z := by
  have hterm : ∀ i j : Fin k,
      (starRingEnd ℂ (signedVec s z i) * (S.matG s i j : ℂ) * signedVec s z j
        - signedVec s z i * (S.matK s i j : ℂ) * signedVec s z j).re =
      S.metricP i j * Complex.normSq z := by
    intro i j
    by_cases hi : i.val < s <;> by_cases hj : j.val < s <;>
      simp [signedVec, S.matG_apply, S.matK_apply, hi, hj, Complex.mul_re, Complex.mul_im,
        Complex.normSq_apply] <;> ring
  rw [Complex.re_sum]
  simp_rw [Complex.re_sum, hterm, ← Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  have := congrFun S.metricP_mulVec_one i
  simpa [Matrix.mulVec, dotProduct, mul_one] using this

/-- Inverse of the upper-triangular factor `U`: block diagonal with `R` on `< s` and `R'` on `≥ s`. -/
def matUinv (s : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if i.val < s ∧ j.val < s then S.fwdChol i j
    else if s ≤ i.val ∧ s ≤ j.val then S.bwdChol i j
    else 0

/-- Upper-triangular factor `U = (Uinv)⁻¹`. -/
def matU (s : ℕ) : Matrix (Fin k) (Fin k) ℝ := (S.matUinv s)⁻¹

/-- Lower-triangular factor `L`: block diagonal with `R'` on `< s` and `R` on `≥ s`. -/
def matL (s : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if i.val < s ∧ j.val < s then S.bwdChol i j
    else if s ≤ i.val ∧ s ≤ j.val then S.fwdChol i j
    else 0

/-- Strict partial order corresponding to decreasing `q_i` order within each sign block:
`i < j` in the negative block (`< s`), and `j < i` in the positive block (`≥ s`). -/
def blockOrderU (s : ℕ) (i j : Fin k) : Prop :=
  (i.val < s ∧ j.val < s ∧ i < j) ∨ (s ≤ i.val ∧ s ≤ j.val ∧ j < i)

/-- Strict partial order corresponding to decreasing `p_i` order (transposed for lower triangular):
`j < i` in the negative block (`< s`), and `i < j` in the positive block (`≥ s`). -/
def blockOrderL (s : ℕ) (i j : Fin k) : Prop :=
  (i.val < s ∧ j.val < s ∧ j < i) ∨ (s ≤ i.val ∧ s ≤ j.val ∧ i < j)

lemma matUinv_props (s : ℕ) :
    IsUnit (S.matUinv s).det ∧
    (∀ i j, S.matU s i j ≠ 0 → i = j ∨ blockOrderU s i j) ∧
    (∀ i, S.matU s i i =
      if i.val < s then (Real.sqrt (S.fwdPivot i))⁻¹ else (Real.sqrt (S.bwdPivot i))⁻¹) := by
  have hirr : ∀ a : Fin k, ¬ blockOrderU s a a := fun a h => by
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact lt_irrefl a h
  have htr : ∀ a b c : Fin k, blockOrderU s a b → blockOrderU s b c → blockOrderU s a c := by
    intro a b c h1 h2
    rcases h1 with ⟨ha, hb, hab⟩ | ⟨ha, hb, hba⟩ <;>
    rcases h2 with ⟨hb', hc, hbc⟩ | ⟨hb', hc, hcb⟩
    · exact Or.inl ⟨ha, hc, lt_trans hab hbc⟩
    · omega
    · omega
    · exact Or.inr ⟨ha, hc, lt_trans hcb hba⟩
  have hsupp : ∀ i j : Fin k, S.matUinv s i j ≠ 0 → i = j ∨ blockOrderU s i j := by
    intro i j hne
    simp only [matUinv, Matrix.of_apply] at hne
    by_cases h1 : i.val < s ∧ j.val < s
    · simp only [h1] at hne
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inr (Or.inl ⟨h1.1, h1.2, h⟩)
      · exact Or.inl rfl
      · exact absurd (S.fwdChol_upperTri h) hne
    · simp only [h1, ↓reduceIte] at hne
      by_cases h2 : s ≤ i.val ∧ s ≤ j.val
      · simp only [h2] at hne
        rcases lt_trichotomy i j with h | rfl | h
        · exact absurd (S.bwdChol_lowerTri h) hne
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨h2.1, h2.2, h⟩)
      · simp only [h2, ↓reduceIte] at hne; exact absurd rfl hne
  have hdiag : ∀ i : Fin k, S.matUinv s i i ≠ 0 := by
    intro i
    simp only [matUinv, Matrix.of_apply]
    by_cases h : i.val < s
    · simp [h, (S.fwdChol_diag_pos i).ne']
    · have h' : s ≤ i.val := not_lt.mp h
      simp [h, h', (S.bwdChol_diag_pos i).ne']
  obtain ⟨hdet, hsuppU, hdiagU⟩ := tri_inv_props (blockOrderU s) hirr htr (S.matUinv s) hsupp hdiag
  refine ⟨hdet, hsuppU, fun i => ?_⟩
  rw [matU, hdiagU i]
  simp only [matUinv, Matrix.of_apply]
  by_cases h : i.val < s
  · simp [h, S.fwdChol_diag]
  · have h' : s ≤ i.val := not_lt.mp h
    simp [h, h', S.bwdChol_diag]

lemma matL_supp (s : ℕ) (i j : Fin k) (hne : S.matL s i j ≠ 0) :
    i = j ∨ blockOrderL s i j := by
  simp only [matL, Matrix.of_apply] at hne
  by_cases h1 : i.val < s ∧ j.val < s
  · simp only [h1] at hne
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd (S.bwdChol_lowerTri h) hne
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h1.1, h1.2, h⟩)
  · simp only [h1, ↓reduceIte] at hne
    by_cases h2 : s ≤ i.val ∧ s ≤ j.val
    · simp only [h2] at hne
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inr (Or.inr ⟨h2.1, h2.2, h⟩)
      · exact Or.inl rfl
      · exact absurd (S.fwdChol_upperTri h) hne
    · simp only [h2, ↓reduceIte] at hne; exact absurd rfl hne

lemma matL_diag (s : ℕ) (i : Fin k) :
    S.matL s i i = if i.val < s then Real.sqrt (S.bwdPivot i) else Real.sqrt (S.fwdPivot i) := by
  simp only [matL, Matrix.of_apply]
  by_cases h : i.val < s
  · simp [h, S.bwdChol_diag]
  · have h' : s ≤ i.val := not_lt.mp h
    simp [h, h', S.fwdChol_diag]

lemma matL_det_isUnit (s : ℕ) : IsUnit (S.matL s).det := by
  have hirr : ∀ a : Fin k, ¬ blockOrderL s a a := fun a h => by
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact lt_irrefl a h
  have htr : ∀ a b c : Fin k, blockOrderL s a b → blockOrderL s b c → blockOrderL s a c := by
    intro a b c h1 h2
    rcases h1 with ⟨ha, hb, hba⟩ | ⟨ha, hb, hab⟩ <;>
    rcases h2 with ⟨hb', hc, hcb⟩ | ⟨hb', hc, hbc⟩
    · exact Or.inl ⟨ha, hc, lt_trans hcb hba⟩
    · omega
    · omega
    · exact Or.inr ⟨ha, hc, lt_trans hab hbc⟩
  have hdiag : ∀ i : Fin k, S.matL s i i ≠ 0 := fun i => by
    rw [S.matL_diag]
    split_ifs
    · exact (Real.sqrt_pos.mpr (S.bwdPivot_pos i)).ne'
    · exact (Real.sqrt_pos.mpr (S.fwdPivot_pos i)).ne'
  exact (tri_inv_props (blockOrderL s) hirr htr (S.matL s) (S.matL_supp s) hdiag).1

/-- Factorization `G = (U⁻¹)ᵀ U⁻¹` and `G > 0`. -/
lemma matG_eq_Uinv_mul (s : ℕ) :
    S.matG s = (S.matUinv s)ᵀ * S.matUinv s := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, matUinv, Matrix.of_apply, S.matG_apply]
  by_cases hi : i.val < s <;> by_cases hj : j.val < s
  · simp only [hi, hj, iff_self, ↓reduceIte, and_true, not_le.mpr hi]
    have hP : S.metricP i j = ∑ ℓ : Fin k, S.fwdChol ℓ i * S.fwdChol ℓ j := by
      simp [metricP, Matrix.mul_apply]
    rw [hP]
    apply Finset.sum_congr rfl; intro ℓ _
    by_cases hℓ : ℓ.val < s
    · simp [hℓ]
    · have hgt : i < ℓ := Fin.lt_def.mpr (lt_of_lt_of_le hi (not_lt.mp hℓ))
      simp [hℓ, S.fwdChol_upperTri hgt]
  · simp only [hi, hj, iff_false, not_true_eq_false, ↓reduceIte]
    symm; apply Finset.sum_eq_zero; intro ℓ _
    by_cases hℓ : ℓ.val < s
    · simp [hℓ, not_le.mpr hℓ]
    · simp [hℓ, not_le.mpr hi]
  · simp only [hi, hj, false_iff, not_true_eq_false, ↓reduceIte]
    symm; apply Finset.sum_eq_zero; intro ℓ _
    by_cases hℓ : ℓ.val < s
    · simp [hℓ, not_le.mpr hℓ]
    · simp [hℓ, not_le.mpr hj]
  · have hi' : s ≤ i.val := not_lt.mp hi
    have hj' : s ≤ j.val := not_lt.mp hj
    simp only [hi, hj, iff_self, ↓reduceIte, hi', hj', and_false, and_true]
    have hP : S.metricP i j = ∑ ℓ : Fin k, S.bwdChol ℓ i * S.bwdChol ℓ j := by
      rw [S.metricP_eq_bwdChol]; simp [Matrix.mul_apply]
    rw [hP]
    apply Finset.sum_congr rfl; intro ℓ _
    by_cases hℓ : s ≤ ℓ.val
    · simp [hℓ]
    · have hlt : ℓ < i := Fin.lt_def.mpr (lt_of_lt_of_le (not_le.mp hℓ) hi')
      simp [hℓ, S.bwdChol_lowerTri hlt]

lemma matG_posDef (s : ℕ) : (S.matG s).PosDef := by
  rw [S.matG_eq_Uinv_mul s]
  exact posDef_transpose_mul_self (S.matUinv_props s).1

/-- Schur-complement factorization `G - K G⁻¹ K = Lᵀ L` and `G - K G⁻¹ K > 0`. -/
lemma schur_eq_L_mul (s : ℕ) :
    S.matG s - S.matK s * (S.matG s)⁻¹ * S.matK s = (S.matL s)ᵀ * S.matL s := by
  let Moff : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    if i.val < s ∧ s ≤ j.val then -S.fwdChol i j
    else if s ≤ i.val ∧ j.val < s then -S.bwdChol i j
    else 0
  have hK : S.matK s = (S.matUinv s)ᵀ * Moff := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, matUinv, Moff, Matrix.of_apply,
      S.matK_apply]
    by_cases hi : i.val < s <;> by_cases hj : j.val < s
    · simp only [hi, hj, iff_self, ↓reduceIte]
      symm; apply Finset.sum_eq_zero; intro ℓ _
      by_cases hℓ : ℓ.val < s
      · simp [hℓ, not_le.mpr hj, not_le.mpr hℓ]
      · simp [hℓ, not_le.mpr hi]
    · have hj' : s ≤ j.val := not_lt.mp hj
      simp only [hi, hj, iff_false, not_true_eq_false, ↓reduceIte, hj', and_true, not_le.mpr hi]
      have hP : S.metricP i j = ∑ ℓ : Fin k, S.fwdChol ℓ i * S.fwdChol ℓ j := by
        simp [metricP, Matrix.mul_apply]
      rw [hP, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro ℓ _
      by_cases hℓ : ℓ.val < s
      · simp [hℓ]
      · have hgt : i < ℓ := Fin.lt_def.mpr (lt_of_lt_of_le hi (not_lt.mp hℓ))
        simp [hℓ, S.fwdChol_upperTri hgt]
    · have hi' : s ≤ i.val := not_lt.mp hi
      simp only [hi, hj, false_iff, not_true_eq_false, ↓reduceIte, hi', and_true,
        and_false, not_le.mpr hj]
      have hP : S.metricP i j = ∑ ℓ : Fin k, S.bwdChol ℓ i * S.bwdChol ℓ j := by
        rw [S.metricP_eq_bwdChol]; simp [Matrix.mul_apply]
      rw [hP, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro ℓ _
      by_cases hℓ : s ≤ ℓ.val
      · simp [hℓ]
      · have hlt : ℓ < i := Fin.lt_def.mpr (lt_of_lt_of_le (not_le.mp hℓ) hi')
        simp [hℓ, S.bwdChol_lowerTri hlt]
    · simp only [hi, hj, iff_self, ↓reduceIte]
      symm; apply Finset.sum_eq_zero; intro ℓ _
      by_cases hℓ : s ≤ ℓ.val
      · simp [hℓ, not_lt.mpr hℓ]
      · simp [hℓ]
  have hK_t : S.matK s = Moffᵀ * S.matUinv s := by
    rw [← S.matK_symm s, hK, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hdetU := (S.matUinv_props s).1
  have hGinv : (S.matG s)⁻¹ = S.matU s * (S.matU s)ᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [S.matG_eq_Uinv_mul s, matU]
    have h1 := Matrix.mul_nonsing_inv (S.matUinv s) hdetU
    have h2 : (S.matUinv s)ᵀ * ((S.matUinv s)⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdetU, Matrix.transpose_one]
    calc (S.matUinv s)ᵀ * S.matUinv s * ((S.matUinv s)⁻¹ * ((S.matUinv s)⁻¹)ᵀ)
        = (S.matUinv s)ᵀ * (S.matUinv s * (S.matUinv s)⁻¹) * ((S.matUinv s)⁻¹)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (S.matUinv s)ᵀ * ((S.matUinv s)⁻¹)ᵀ := by rw [h1, Matrix.mul_one]
      _ = 1 := h2
  have hKGK : S.matK s * (S.matG s)⁻¹ * S.matK s = Moffᵀ * Moff := by
    nth_rewrite 1 [hK_t]
    rw [hK, hGinv, matU]
    have h1 := Matrix.mul_nonsing_inv (S.matUinv s) hdetU
    have h2 : ((S.matUinv s)⁻¹)ᵀ * (S.matUinv s)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc Moffᵀ * S.matUinv s * ((S.matUinv s)⁻¹ * ((S.matUinv s)⁻¹)ᵀ) * ((S.matUinv s)ᵀ * Moff)
        = Moffᵀ * (S.matUinv s * (S.matUinv s)⁻¹) * (((S.matUinv s)⁻¹)ᵀ * (S.matUinv s)ᵀ) * Moff := by
          simp only [Matrix.mul_assoc]
      _ = Moffᵀ * Moff := by rw [h1, h2, Matrix.mul_one, Matrix.mul_one]
  rw [hKGK, sub_eq_iff_eq_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, matL, Moff,
    Matrix.of_apply, S.matG_apply]
  by_cases hi : i.val < s <;> by_cases hj : j.val < s
  · simp only [hi, hj, iff_self, ↓reduceIte, and_true, not_le.mpr hi, not_le.mpr hj, and_false]
    rw [← Finset.sum_add_distrib]
    have hP : S.metricP i j = ∑ ℓ : Fin k, S.bwdChol ℓ i * S.bwdChol ℓ j := by
      rw [S.metricP_eq_bwdChol]; simp [Matrix.mul_apply]
    rw [hP]
    apply Finset.sum_congr rfl; intro ℓ _
    by_cases hℓ : ℓ.val < s
    · simp [hℓ, not_le.mpr hℓ]
    · have hℓ' : s ≤ ℓ.val := not_lt.mp hℓ
      simp [hℓ, hℓ']
  · simp only [hi, hj, iff_false, not_true_eq_false, ↓reduceIte]
    symm; rw [← Finset.sum_add_distrib]; apply Finset.sum_eq_zero; intro ℓ _
    have hj' : s ≤ j.val := not_lt.mp hj
    by_cases hℓ : ℓ.val < s
    · simp [hℓ, not_le.mpr hi, not_le.mpr hℓ]
    · simp [hℓ, hj', not_le.mpr hi]
  · simp only [hi, hj, false_iff, not_true_eq_false, ↓reduceIte]
    symm; rw [← Finset.sum_add_distrib]; apply Finset.sum_eq_zero; intro ℓ _
    have hi' : s ≤ i.val := not_lt.mp hi
    by_cases hℓ : ℓ.val < s
    · simp [hℓ, not_le.mpr hj, not_le.mpr hℓ]
    · simp [hℓ, hi', not_le.mpr hj]
  · have hi' : s ≤ i.val := not_lt.mp hi
    have hj' : s ≤ j.val := not_lt.mp hj
    simp only [hi, hj, iff_self, ↓reduceIte, hi', hj', and_true, and_false]
    rw [← Finset.sum_add_distrib]
    have hP : S.metricP i j = ∑ ℓ : Fin k, S.fwdChol ℓ i * S.fwdChol ℓ j := by
      simp [metricP, Matrix.mul_apply]
    rw [hP]
    apply Finset.sum_congr rfl; intro ℓ _
    by_cases hℓ : ℓ.val < s
    · simp [hℓ, not_le.mpr hℓ]
    · have hℓ' : s ≤ ℓ.val := not_lt.mp hℓ
      simp [hℓ, hℓ']

lemma schur_posDef (s : ℕ) : (S.matG s - S.matK s * (S.matG s)⁻¹ * S.matK s).PosDef := by
  rw [S.schur_eq_L_mul s]
  exact posDef_transpose_mul_self (S.matL_det_isUnit s)

/-- Target logarithmic sum `P₀ = (1/2) ∑_i g(m_i) + (1/2) ∑_{i<j} endpointDiff a_i b_i a_j b_j`. -/
def targetP0 (a b : Fin k → ℝ) : ℝ :=
  (1 / 2) * ∑ i : Fin k, g (intervalWidth a b i) +
  (1 / 2) * ∑ i : Fin k, ∑ j : Fin k, if i < j then endpointDiff (a i) (b i) (a j) (b j) else 0

/-- Factor logarithmic sum `P(L, U) = ∑_i (p_i log L_{ii} + q_i log U_{ii})` expressed with
signed endpoints `a_i, b_i` and split index `s`:
for `i < s`, `p_i = -a_i, q_i = -b_i`; for `i ≥ s`, `p_i = b_i, q_i = a_i`. -/
def factorLogSum (s : ℕ) (a b : Fin k → ℝ) (L U : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin k,
    if i.val < s then (-a i) * Real.log (L i i) + (-b i) * Real.log (U i i)
    else b i * Real.log (L i i) + a i * Real.log (U i i)

/-- Two times `factorLogSum` in terms of `fwdPivot` and `bwdPivot`, valid for ANY weights `a₀, b₀`
(used both in `lem:A6` with `a₀ = S.a, b₀ = S.b` and in `lem:A7` with original weights!). -/
lemma two_mul_factorLogSum_eq (s : ℕ) (a₀ b₀ : Fin k → ℝ) :
    2 * factorLogSum s a₀ b₀ (S.matL s) (S.matU s) =
      ∑ i : Fin k, (b₀ i * Real.log (S.fwdPivot i) - a₀ i * Real.log (S.bwdPivot i)) := by
  simp only [factorLogSum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have hU := (S.matUinv_props s).2.2 i
  have hL := S.matL_diag s i
  have hF := S.fwdPivot_pos i
  have hF' := S.bwdPivot_pos i
  by_cases h : i.val < s
  · simp only [h, ↓reduceIte] at hU hL ⊢
    rw [hU, hL, Real.log_inv, Real.log_sqrt hF.le, Real.log_sqrt hF'.le]
    ring
  · simp only [h, ↓reduceIte] at hU hL ⊢
    rw [hU, hL, Real.log_inv, Real.log_sqrt hF.le, Real.log_sqrt hF'.le]
    ring

/-- General pivot log-sum identity with arbitrary endpoint weights `a₀, b₀` paired with
the pivots of `S`:
`∑_i (b₀_i log F_i - a₀_i log F'_i) = ∑_i (b₀_i - a₀_i) log m_i + ∑_{i<j} (...)`. -/
lemma pivot_log_sum_general (a₀ b₀ : Fin k → ℝ) :
    (∑ i : Fin k, (b₀ i * Real.log (S.fwdPivot i) - a₀ i * Real.log (S.bwdPivot i))) =
      (∑ i : Fin k, (b₀ i - a₀ i) * Real.log (intervalWidth S.a S.b i)) +
      (∑ i : Fin k, ∑ j : Fin k, if i < j then
        (b₀ j - a₀ i) * Real.log (S.b j - S.a i)
        - (b₀ j - b₀ i) * Real.log (S.b j - S.b i)
        - (a₀ j - a₀ i) * Real.log (S.a j - S.a i)
        + (a₀ j - b₀ i) * Real.log (S.a j - S.b i)
      else 0) := by
  have hlogF : ∀ i : Fin k, Real.log (S.fwdPivot i) =
      Real.log (intervalWidth S.a S.b i)
      + (∑ j ∈ Finset.univ.filter (· < i), (Real.log (S.b i - S.a j) - Real.log (S.b i - S.b j)))
      + (∑ j ∈ Finset.univ.filter (i < ·), (Real.log (S.b j - S.b i) - Real.log (S.a j - S.b i))) := by
    intro i
    simp only [fwdPivot]
    have hp1 : 0 < ∏ j ∈ Finset.univ.filter (· < i), (S.b i - S.a j) / (S.b i - S.b j) :=
      Finset.prod_pos fun j hj =>
        div_pos (sub_pos.mpr (lt_trans (S.hab j) (lt_trans (S.hsep j i (Finset.mem_filter.mp hj).2)
          (S.hab i)))) (sub_pos.mpr (S.b_strictMono (Finset.mem_filter.mp hj).2))
    have hp2 : 0 < ∏ j ∈ Finset.univ.filter (i < ·), (S.b j - S.b i) / (S.a j - S.b i) :=
      Finset.prod_pos fun j hj =>
        div_pos (sub_pos.mpr (S.b_strictMono (Finset.mem_filter.mp hj).2))
          (sub_pos.mpr (S.hsep i j (Finset.mem_filter.mp hj).2))
    rw [Real.log_mul (mul_pos (S.width_pos i) hp1).ne' hp2.ne',
        Real.log_mul (S.width_pos i).ne' hp1.ne',
        Real.log_prod (fun j hj => (div_pos
          (sub_pos.mpr (lt_trans (S.hab j) (lt_trans (S.hsep j i (Finset.mem_filter.mp hj).2)
            (S.hab i)))) (sub_pos.mpr (S.b_strictMono (Finset.mem_filter.mp hj).2))).ne'),
        Real.log_prod (fun j hj => (div_pos
          (sub_pos.mpr (S.b_strictMono (Finset.mem_filter.mp hj).2))
          (sub_pos.mpr (S.hsep i j (Finset.mem_filter.mp hj).2))).ne')]
    congr 1; congr 1
    · apply Finset.sum_congr rfl; intro j hj
      exact Real.log_div (S.b_sub_a_ne_zero i j) (S.b_sub_b_ne_zero (Finset.mem_filter.mp hj).2.ne')
    · apply Finset.sum_congr rfl; intro j hj
      exact Real.log_div (S.b_sub_b_ne_zero (Finset.mem_filter.mp hj).2.ne')
        (sub_ne_zero.mpr (S.hsep i j (Finset.mem_filter.mp hj).2).ne')
  have hlogF' : ∀ i : Fin k, Real.log (S.bwdPivot i) =
      Real.log (intervalWidth S.a S.b i)
      + (∑ j ∈ Finset.univ.filter (· < i), (Real.log (S.a i - S.a j) - Real.log (S.a i - S.b j)))
      + (∑ j ∈ Finset.univ.filter (i < ·), (Real.log (S.b j - S.a i) - Real.log (S.a j - S.a i))) := by
    intro i
    simp only [bwdPivot]
    have hp1 : 0 < ∏ j ∈ Finset.univ.filter (· < i), (S.a i - S.a j) / (S.a i - S.b j) :=
      Finset.prod_pos fun j hj =>
        div_pos (sub_pos.mpr (S.a_strictMono (Finset.mem_filter.mp hj).2))
          (sub_pos.mpr (S.hsep j i (Finset.mem_filter.mp hj).2))
    have hp2 : 0 < ∏ j ∈ Finset.univ.filter (i < ·), (S.b j - S.a i) / (S.a j - S.a i) :=
      Finset.prod_pos fun j hj =>
        div_pos (sub_pos.mpr (lt_trans (S.hab i) (lt_trans (S.hsep i j (Finset.mem_filter.mp hj).2)
          (S.hab j)))) (sub_pos.mpr (S.a_strictMono (Finset.mem_filter.mp hj).2))
    rw [Real.log_mul (mul_pos (S.width_pos i) hp1).ne' hp2.ne',
        Real.log_mul (S.width_pos i).ne' hp1.ne',
        Real.log_prod (fun j hj => (div_pos
          (sub_pos.mpr (S.a_strictMono (Finset.mem_filter.mp hj).2))
          (sub_pos.mpr (S.hsep j i (Finset.mem_filter.mp hj).2))).ne'),
        Real.log_prod (fun j hj => (div_pos
          (sub_pos.mpr (lt_trans (S.hab i) (lt_trans (S.hsep i j (Finset.mem_filter.mp hj).2)
            (S.hab j)))) (sub_pos.mpr (S.a_strictMono (Finset.mem_filter.mp hj).2))).ne')]
    congr 1; congr 1
    · apply Finset.sum_congr rfl; intro j hj
      exact Real.log_div (sub_ne_zero.mpr (S.a_strictMono (Finset.mem_filter.mp hj).2).ne')
        (sub_ne_zero.mpr (S.hsep j i (Finset.mem_filter.mp hj).2).ne')
    · apply Finset.sum_congr rfl; intro j hj
      exact Real.log_div (S.b_sub_a_ne_zero j i)
        (sub_ne_zero.mpr (S.a_strictMono (Finset.mem_filter.mp hj).2).ne')
  -- Swap `j < i` sums to `i < j` sums.
  have swap_lt : ∀ (f : Fin k → Fin k → ℝ),
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· < i), f i j) =
      ∑ i : Fin k, ∑ j : Fin k, if i < j then f j i else 0 := by
    intro f
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  have keep_gt : ∀ (f : Fin k → Fin k → ℝ),
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), f i j) =
      ∑ i : Fin k, ∑ j : Fin k, if i < j then f i j else 0 := by
    intro f
    simp_rw [Finset.sum_filter]
  simp_rw [hlogF, hlogF', mul_add, Finset.mul_sum]
  have h1 : (∑ i : Fin k,
      ((b₀ i * Real.log (intervalWidth S.a S.b i) +
        ∑ j ∈ Finset.univ.filter (· < i), b₀ i * (Real.log (S.b i - S.a j) - Real.log (S.b i - S.b j)) +
        ∑ j ∈ Finset.univ.filter (i < ·), b₀ i * (Real.log (S.b j - S.b i) - Real.log (S.a j - S.b i))) -
       (a₀ i * Real.log (intervalWidth S.a S.b i) +
        ∑ j ∈ Finset.univ.filter (· < i), a₀ i * (Real.log (S.a i - S.a j) - Real.log (S.a i - S.b j)) +
        ∑ j ∈ Finset.univ.filter (i < ·), a₀ i * (Real.log (S.b j - S.a i) - Real.log (S.a j - S.a i))))) =
      (∑ i : Fin k, (b₀ i - a₀ i) * Real.log (intervalWidth S.a S.b i))
      + (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· < i),
          b₀ i * (Real.log (S.b i - S.a j) - Real.log (S.b i - S.b j)))
      + (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·),
          b₀ i * (Real.log (S.b j - S.b i) - Real.log (S.a j - S.b i)))
      - (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (· < i),
          a₀ i * (Real.log (S.a i - S.a j) - Real.log (S.a i - S.b j)))
      - (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·),
          a₀ i * (Real.log (S.b j - S.a i) - Real.log (S.a j - S.a i))) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_mul]
    ring
  rw [h1, swap_lt, keep_gt, swap_lt, keep_gt]
  have hcombine : ∀ A B C D E : ℝ, A + B + C - D - E = A + (B + C - D - E) := fun _ _ _ _ _ => by
    ring
  rw [hcombine]
  congr 1
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> ring

/-- Exact pivot identity `eq:A7-pivots` from `lem:A6`: `P(L, U) = P₀`. -/
theorem lem_A6_pivots (s : ℕ) :
    factorLogSum s S.a S.b (S.matL s) (S.matU s) = targetP0 S.a S.b := by
  have h := S.two_mul_factorLogSum_eq s S.a S.b
  rw [S.pivot_log_sum_general S.a S.b] at h
  simp only [targetP0, endpointDiff, g, intervalWidth] at h ⊢
  linarith

/-- Full statement of Lemma `lem:A6` (Pivots for separated bands, lines 5402–5414). -/
theorem lem_A6 (hk : 0 < k) (s : ℕ) :
    (S.matG s).PosDef ∧
    (S.matG s - S.matK s * (S.matG s)⁻¹ * S.matK s).PosDef ∧
    S.matG s = (S.matUinv s)ᵀ * S.matUinv s ∧
    S.matU s * S.matUinv s = 1 ∧
    S.matG s - S.matK s * (S.matG s)⁻¹ * S.matK s = (S.matL s)ᵀ * S.matL s ∧
    (∀ z : ℂ,
      (∑ i : Fin k, ∑ j : Fin k,
          (starRingEnd ℂ (signedVec s z i) * (S.matG s i j : ℂ) * signedVec s z j
           - signedVec s z i * (S.matK s i j : ℂ) * signedVec s z j)).re =
        (∑ i : Fin k, intervalWidth S.a S.b i) * Complex.normSq z) ∧
    factorLogSum s S.a S.b (S.matL s) (S.matU s) = targetP0 S.a S.b ∧
    (S.matG s).trace ≤
      2 * (∑ i : Fin k, if i.val + 1 < k then S.fwdPivot i else 0) +
      S.fwdPivot ⟨k - 1, Nat.sub_lt hk one_pos⟩ :=
  ⟨S.matG_posDef s,
   S.schur_posDef s,
   S.matG_eq_Uinv_mul s,
   Matrix.nonsing_inv_mul _ (S.matUinv_props s).1,
   S.schur_eq_L_mul s,
   S.quad_identity s,
   S.lem_A6_pivots s,
   by rw [S.matG_trace]; exact S.metricP_trace_le hk⟩

end SeparatedBands

end SeparatedPivots

/-! ## Section 4 · Contact-Uniform Spacing Bound (`lem:A7-spacing`, Lines 5595–5767) -/

section SpacingFixedPoint

/-- Inclusive spacing sum `D_{ij} = ∑_{min(i,j) ≤ ℓ ≤ max(i,j)} d_ℓ`. -/
def intervalMass {h : ℕ} (d : Fin h → ℝ) (i j : Fin h) : ℝ :=
  ∑ ℓ : Fin h, if min i j ≤ ℓ ∧ ℓ ≤ max i j then d ℓ else 0

/-- Denominator `|x_i - x_j| + D_{ij}` in the balance factors `B_i`. -/
def spacingDenom {h : ℕ} (x d : Fin h → ℝ) (i j : Fin h) : ℝ :=
  |x i - x j| + intervalMass d i j

/-- Balance factor `B_i(d) = ∑_j d_j / (|x_i - x_j| + D_{ij})`. -/
def balFactor {h : ℕ} (x d : Fin h → ℝ) (i : Fin h) : ℝ :=
  ∑ j : Fin h, d j / spacingDenom x d i j

lemma intervalMass_ge_right {h : ℕ} {d : Fin h → ℝ} (hd : ∀ ℓ, 0 < d ℓ) (i j : Fin h) :
    d j ≤ intervalMass d i j := by
  unfold intervalMass
  have hj : (if min i j ≤ j ∧ j ≤ max i j then d j else 0) = d j := by simp
  rw [← hj]
  exact Finset.single_le_sum (f := fun ℓ => if min i j ≤ ℓ ∧ ℓ ≤ max i j then d ℓ else 0)
    (fun ℓ _ => by split_ifs; exact (hd ℓ).le; exact le_rfl) (Finset.mem_univ j)

lemma intervalMass_self {h : ℕ} (d : Fin h → ℝ) (i : Fin h) :
    intervalMass d i i = d i := by
  unfold intervalMass
  rw [Finset.sum_eq_single i]
  · simp
  · intro ℓ _ hne
    have hnot : ¬ (min i i ≤ ℓ ∧ ℓ ≤ max i i) := by
      simp only [min_self, max_self, not_and]
      intro h1 h2; exact hne (le_antisymm h2 h1)
    exact ite_eq_right_iff.mpr fun h => absurd h hnot
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma spacingDenom_pos {h : ℕ} (x : Fin h → ℝ) {d : Fin h → ℝ} (hd : ∀ ℓ, 0 < d ℓ) (i j : Fin h) :
    0 < spacingDenom x d i j := by
  unfold spacingDenom
  have := intervalMass_ge_right hd i j
  linarith [abs_nonneg (x i - x j), hd j]

lemma balFactor_ge_one {h : ℕ} (x : Fin h → ℝ) {d : Fin h → ℝ} (hd : ∀ ℓ, 0 < d ℓ) (i : Fin h) :
    1 ≤ balFactor x d i := by
  unfold balFactor
  have hdiag : d i / spacingDenom x d i i = 1 := by
    simp [spacingDenom, intervalMass_self, div_self (hd i).ne']
  rw [← hdiag]
  exact Finset.single_le_sum (f := fun j => d j / spacingDenom x d i j)
    (fun j _ => div_nonneg (hd j).le (spacingDenom_pos x hd i j).le) (Finset.mem_univ i)

lemma balFactor_le_card {h : ℕ} (x : Fin h → ℝ) {d : Fin h → ℝ} (hd : ∀ ℓ, 0 < d ℓ) (i : Fin h) :
    balFactor x d i ≤ (h : ℝ) := by
  unfold balFactor
  calc ∑ j : Fin h, d j / spacingDenom x d i j
      ≤ ∑ _j : Fin h, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro j _
        rw [div_le_one (spacingDenom_pos x hd i j)]
        unfold spacingDenom
        linarith [abs_nonneg (x i - x j), intervalMass_ge_right hd i j]
    _ = (h : ℝ) := by simp

/-- Concave antiderivative `F(u) = 2 - 2/(1 + u) - log(1 + u)` whose derivative is
`(1 - u)/(1 + u)^2` on `[0, 1]`. -/
private def contrPot (u : ℝ) : ℝ := 2 - 2 / (1 + u) - Real.log (1 + u)

private lemma hasDerivAt_contrPot {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt contrPot ((1 - u) / (1 + u) ^ 2) u := by
  have hpos : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
  have h2 : HasDerivAt (fun x : ℝ => 2 / (1 + x)) (-2 / (1 + u) ^ 2) u := by
    have := (hasDerivAt_const u (2 : ℝ)).div h1 hpos.ne'
    convert this using 1; ring
  have h3 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
    simpa using h1.log hpos.ne'
  have h4 : HasDerivAt (fun x : ℝ => 2 - 2 / (1 + x) - Real.log (1 + x))
      (0 - -2 / (1 + u) ^ 2 - 1 / (1 + u)) u :=
    ((hasDerivAt_const u (2 : ℝ)).sub h2).sub h3
  have hval : (0 : ℝ) - -2 / (1 + u) ^ 2 - 1 / (1 + u) = (1 - u) / (1 + u) ^ 2 := by
    field_simp [hpos.ne']; ring
  rw [hval] at h4
  exact h4

private lemma contrPot_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    contrPot u ≤ contrPot v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  have hcont : ContinuousOn contrPot (Icc u v) := fun w hw =>
    (hasDerivAt_contrPot (le_trans hu hw.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ w ∈ Ioo u v, HasDerivAt contrPot ((1 - w) / (1 + w) ^ 2) w := fun w hw =>
    hasDerivAt_contrPot (le_trans hu hw.1.le)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope contrPot _ hlt hcont hderiv
  have hnn : 0 ≤ (1 - ξ) / (1 + ξ) ^ 2 := div_nonneg (by linarith [hξ.2, hv]) (sq_nonneg _)
  have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hdiff : contrPot v - contrPot u = ((1 - ξ) / (1 + ξ) ^ 2) * (v - u) := by
    rw [hslope, div_mul_cancel₀ _ hne]
  nlinarith

private lemma contrPot_sub_ge {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (v - u) * ((1 - v) / (1 + v) ^ 2) ≤ contrPot v - contrPot u := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  have hcont : ContinuousOn contrPot (Icc u v) := fun w hw =>
    (hasDerivAt_contrPot (le_trans hu hw.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ w ∈ Ioo u v, HasDerivAt contrPot ((1 - w) / (1 + w) ^ 2) w := fun w hw =>
    hasDerivAt_contrPot (le_trans hu hw.1.le)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope contrPot _ hlt hcont hderiv
  have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hdiff : contrPot v - contrPot u = ((1 - ξ) / (1 + ξ) ^ 2) * (v - u) := by
    rw [hslope, div_mul_cancel₀ _ hne]
  have hanti : (1 - v) / (1 + v) ^ 2 ≤ (1 - ξ) / (1 + ξ) ^ 2 := by
    apply div_le_div₀ (by linarith [hξ.2, hv]) (by linarith [hξ.2])
      (sq_pos_of_pos (by linarith [hu, hξ.1]))
    nlinarith [hu, hξ.1, hξ.2]
  rw [hdiff]
  nlinarith

/-- One-sided Jacobian `ℓ¹` bound for the balance-factor map:
given `d₀ > 0`, `d_1, ..., d_m > 0`, and gaps `g_1, ..., g_m ≥ 0`, with cumulative sums
`s_j = d₀ + ∑_{ℓ ≤ j} (d_ℓ + g_ℓ)`, `t_j = d_j / s_j^2`, `a_k = d_k / s_k`,
`b_k = d_k ∑_{j ≥ k} t_j`, and `b₀ = d₀ ∑_j t_j`, we have
`b₀ + ∑_k |a_k - b_k| ≤ (1 - log 2) + ∑_k a_k`. -/
private lemma one_sided_deriv_bound {m : ℕ} (d₀ : ℝ) (hd₀ : 0 < d₀)
    (d : Fin m → ℝ) (hd : ∀ k, 0 < d k)
    (gap : Fin m → ℝ) (hgap : ∀ k, 0 ≤ gap k) :
    let s : Fin m → ℝ := fun j =>
      d₀ + (∑ ℓ ∈ Finset.univ.filter (· ≤ j), (d ℓ + gap ℓ))
    let t : Fin m → ℝ := fun j => d j / (s j) ^ 2
    let a : Fin m → ℝ := fun k => d k / s k
    let b : Fin m → ℝ := fun k => d k * ∑ j ∈ Finset.univ.filter (k ≤ ·), t j
    let b₀ : ℝ := d₀ * ∑ j : Fin m, t j
    b₀ + ∑ k : Fin m, |a k - b k| ≤ (1 - Real.log 2) + ∑ k : Fin m, a k := by
  intro s t a b b₀
  have hs_pos : ∀ j : Fin m, 0 < s j := fun j => by
    have hnn : 0 ≤ ∑ ℓ ∈ Finset.univ.filter (· ≤ j), (d ℓ + gap ℓ) :=
      Finset.sum_nonneg fun ℓ _ => by linarith [hd ℓ, hgap ℓ]
    dsimp only [s]; linarith
  have hs_ge_d0 : ∀ j : Fin m, d₀ + d j ≤ s j := fun j => by
    have h1 : d j + gap j ≤ ∑ ℓ ∈ Finset.univ.filter (· ≤ j), (d ℓ + gap ℓ) :=
      Finset.single_le_sum (f := fun ℓ => d ℓ + gap ℓ)
        (fun ℓ _ => by linarith [hd ℓ, hgap ℓ]) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    dsimp only [s]; linarith [hgap j]
  have ht_pos : ∀ j : Fin m, 0 < t j := fun j => div_pos (hd j) (sq_pos_of_pos (hs_pos j))
  -- Step 1: telescoping upper bound `∑_{j > k} t j ≤ 1 / s k`.
  have htail_le : ∀ k : Fin m, (∑ j ∈ Finset.univ.filter (k < ·), t j) ≤ (s k)⁻¹ := by
    intro k
    -- Rewrite using `Finset.Ico (k.val + 1) m` on `ℕ` and telescope `1 / s_{j-1} - 1 / s_j`.
    let S : ℕ → ℝ := fun n =>
      d₀ + ∑ ℓ : Fin m, if ℓ.val < n then d ℓ + gap ℓ else 0
    have hS_pos : ∀ n, 0 < S n := fun n => by
      have hnn : 0 ≤ ∑ ℓ : Fin m, if ℓ.val < n then d ℓ + gap ℓ else 0 :=
        Finset.sum_nonneg fun ℓ _ => by split_ifs; linarith [hd ℓ, hgap ℓ]; exact le_rfl
      dsimp only [S]; linarith
    have hS_eq : ∀ j : Fin m, S (j.val + 1) = s j := fun j => by
      simp only [S, s, ← Finset.sum_filter]
      congr 2; ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change ℓ.val < j.val + 1 ↔ ℓ.val ≤ j.val; omega
    have hS_step : ∀ j : Fin m, S (j.val + 1) = S j.val + (d j + gap j) := fun j => by
      simp only [S]
      have hsplit : (∑ ℓ : Fin m, if ℓ.val < j.val + 1 then d ℓ + gap ℓ else 0) =
          (∑ ℓ : Fin m, if ℓ.val < j.val then d ℓ + gap ℓ else 0) + (d j + gap j) := by
        have h1 : (∑ ℓ : Fin m, if ℓ.val < j.val + 1 then d ℓ + gap ℓ else 0) -
            (∑ ℓ : Fin m, if ℓ.val < j.val then d ℓ + gap ℓ else 0) = d j + gap j := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · simp
          · intro ℓ _ hne
            have hne' : ℓ.val ≠ j.val := fun h => hne (Fin.ext h)
            by_cases h1 : ℓ.val < j.val
            · have h2 : ℓ.val < j.val + 1 := by omega
              simp [h1, h2]
            · have h2 : ¬ ℓ.val < j.val + 1 := by omega
              simp [h1, h2]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        linarith
      linarith
    have hterm_le : ∀ j : Fin m, t j ≤ (S j.val)⁻¹ - (S (j.val + 1))⁻¹ := by
      intro j
      have h1 : 0 < S j.val := hS_pos j.val
      have h2 : 0 < S (j.val + 1) := hS_pos (j.val + 1)
      have hstep : S (j.val + 1) - S j.val = d j + gap j := by linarith [hS_step j]
      have hle : S j.val ≤ S (j.val + 1) := by linarith [hd j, hgap j]
      rw [show t j = d j / (S (j.val + 1)) ^ 2 by simp [t, hS_eq]]
      rw [inv_sub_inv h1.ne' h2.ne', hstep, div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
      have hsq : S j.val * S (j.val + 1) ≤ S (j.val + 1) ^ 2 := by nlinarith
      nlinarith [hd j, hgap j, hsq]
    -- Convert sum over `{j : Fin m | k < j}` to `Finset.Ico (k.val + 1) m`
    have hsum_ico : (∑ j ∈ Finset.univ.filter (k < ·), ((S j.val)⁻¹ - (S (j.val + 1))⁻¹)) =
        ∑ n ∈ Finset.Ico (k.val + 1) m, ((S n)⁻¹ - (S (n + 1))⁻¹) := by
      refine Finset.sum_nbij (fun j : Fin m => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt : k.val < j.val := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Ico.mpr ⟨hlt, j.isLt⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro n hn
        rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
        exact ⟨⟨n, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      · intro _ _; rfl
    have htele : (∑ n ∈ Finset.Ico (k.val + 1) m, ((S n)⁻¹ - (S (n + 1))⁻¹)) =
        (S (k.val + 1))⁻¹ - (S m)⁻¹ := by
      have hk_le : k.val + 1 ≤ m := k.isLt
      have h := Finset.sum_Ico_sub (f := fun n => -(S n)⁻¹) hk_le
      have hrew : (∑ n ∈ Finset.Ico (k.val + 1) m, ((S n)⁻¹ - (S (n + 1))⁻¹)) =
          ∑ n ∈ Finset.Ico (k.val + 1) m, (-(S (n + 1))⁻¹ - -(S n)⁻¹) := by
        apply Finset.sum_congr rfl; intro _ _; ring
      rw [hrew, h]
      ring
    calc ∑ j ∈ Finset.univ.filter (k < ·), t j
        ≤ ∑ j ∈ Finset.univ.filter (k < ·), ((S j.val)⁻¹ - (S (j.val + 1))⁻¹) :=
          Finset.sum_le_sum fun j _ => hterm_le j
      _ = (S (k.val + 1))⁻¹ - (S m)⁻¹ := by rw [hsum_ico, htele]
      _ ≤ (S (k.val + 1))⁻¹ := by linarith [inv_pos.mpr (hS_pos m)]
      _ = (s k)⁻¹ := by rw [hS_eq k]
  -- Step 2: `2 a k - b k ≥ d₀ * t k` for every `k`.
  have h2a_sub_b : ∀ k : Fin m, d₀ * t k ≤ 2 * a k - b k := by
    intro k
    have hsplit : Finset.univ.filter (k ≤ ·) = insert k (Finset.univ.filter (k < ·)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h => (eq_or_lt_of_le h).imp Eq.symm id, fun h => h.elim (fun e => e ▸ le_rfl) le_of_lt⟩
    have hnot : k ∉ Finset.univ.filter (k < ·) := by simp
    have hb_le : b k ≤ d k * (t k + (s k)⁻¹) := by
      dsimp only [b]
      rw [hsplit, Finset.sum_insert hnot]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (htail_le k) _) (hd k).le
    have hsk := hs_pos k
    have halg : 2 * a k - d k * (t k + (s k)⁻¹) = d k * (s k - d k) / (s k) ^ 2 := by
      dsimp only [a, t]
      field_simp [hsk.ne']
      ring
    have hnum : d₀ * d k ≤ d k * (s k - d k) := by nlinarith [hd k, hs_ge_d0 k]
    have hdiv : d₀ * t k ≤ d k * (s k - d k) / (s k) ^ 2 := by
      dsimp only [t]
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (sq_pos_of_pos hsk)]
      exact hnum
    linarith
  -- Step 3: Split into `P = {k | b k ≤ a k}` and `N = {k | a k < b k}`.
  let P : Finset (Fin m) := Finset.univ.filter (fun k => b k ≤ a k)
  let N : Finset (Fin m) := Finset.univ.filter (fun k => a k < b k)
  have hPN_disj : Disjoint P N := Finset.disjoint_left.mpr fun k h1 h2 =>
    not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hPN_union : P ∪ N = Finset.univ := by
    ext k; simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt (b k) (a k)
  have hred : b₀ + ∑ k : Fin m, (|a k - b k| - a k) ≤
      ∑ j ∈ P, t j * (d₀ - ∑ k ∈ P.filter (· ≤ j), d k) := by
    have hsum_split : ∑ k : Fin m, (|a k - b k| - a k) =
        (∑ k ∈ P, (-b k)) + ∑ k ∈ N, (b k - 2 * a k) := by
      rw [← hPN_union, Finset.sum_union hPN_disj]
      congr 1
      · apply Finset.sum_congr rfl; intro k hk
        have hba : b k ≤ a k := (Finset.mem_filter.mp hk).2
        rw [abs_of_nonneg (sub_nonneg.mpr hba)]; ring
      · apply Finset.sum_congr rfl; intro k hk
        have hab : a k < b k := (Finset.mem_filter.mp hk).2
        rw [abs_of_neg (sub_neg.mpr hab)]; ring
    have hb0_split : b₀ = (d₀ * ∑ j ∈ P, t j) + (d₀ * ∑ j ∈ N, t j) := by
      dsimp only [b₀]
      rw [← mul_add, ← Finset.sum_union hPN_disj, hPN_union]
    have hN_cancel : d₀ * ∑ j ∈ N, t j + ∑ k ∈ N, (b k - 2 * a k) ≤ 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_nonpos fun k _ => by linarith [h2a_sub_b k]
    have hP_drop : ∑ k ∈ P, (-b k) ≤ -(∑ k ∈ P, d k * ∑ j ∈ P.filter (k ≤ ·), t j) := by
      rw [Finset.sum_neg_distrib, neg_le_neg_iff]
      apply Finset.sum_le_sum; intro k _
      dsimp only [b]
      apply mul_le_mul_of_nonneg_left _ (hd k).le
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun j _ _ => (ht_pos j).le)
    have hP_swap : (∑ k ∈ P, d k * ∑ j ∈ P.filter (k ≤ ·), t j) =
        ∑ j ∈ P, t j * ∑ k ∈ P.filter (· ≤ j), d k := by
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      split_ifs <;> ring
    have hP_combine : d₀ * ∑ j ∈ P, t j - ∑ j ∈ P, t j * ∑ k ∈ P.filter (· ≤ j), d k =
        ∑ j ∈ P, t j * (d₀ - ∑ k ∈ P.filter (· ≤ j), d k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    linarith [hsum_split, hb0_split, hN_cancel, hP_drop, hP_swap, hP_combine]
  -- Step 4: Bound `∑_{j ∈ P} t j * (d₀ - E j) ≤ 1 - log 2` via `contrPot`.
  let E : Fin m → ℝ := fun j => ∑ k ∈ P.filter (· ≤ j), d k
  let P' : Finset (Fin m) := P.filter (fun j => E j < d₀)
  have hP'_sub : P' ⊆ P := Finset.filter_subset _ _
  have hdrop : (∑ j ∈ P, t j * (d₀ - E j)) ≤ ∑ j ∈ P', t j * (d₀ - E j) := by
    have hrew : ∑ j ∈ P, t j * (d₀ - E j) =
        (∑ j ∈ P', t j * (d₀ - E j)) + ∑ j ∈ P \ P', t j * (d₀ - E j) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hP'_sub]
    have hnonpos : ∑ j ∈ P \ P', t j * (d₀ - E j) ≤ 0 := by
      apply Finset.sum_nonpos; intro j hj
      have hjP : j ∈ P := (Finset.mem_sdiff.mp hj).1
      have hge : d₀ ≤ E j := not_lt.mp fun hlt =>
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hjP, hlt⟩)
      exact mul_nonpos_of_nonneg_of_nonpos (ht_pos j).le (by linarith)
    linarith
  -- Partial sums over `P'` indexed by `n : ℕ` (from `0` to `m`), telescoping via `contrPot`.
  let E' : ℕ → ℝ := fun n => ∑ k ∈ P', if k.val < n then d k else 0
  have hE'_nonneg : ∀ n, 0 ≤ E' n := fun n =>
    Finset.sum_nonneg fun k _ => by split_ifs; exact (hd k).le; exact le_rfl
  have hE'_le_d0 : ∀ n, E' n ≤ d₀ := by
    intro n
    by_cases hne : P'.Nonempty
    · let jmax := P'.max' hne
      have hjmax : jmax ∈ P' := Finset.max'_mem P' hne
      have hlt : E jmax < d₀ := (Finset.mem_filter.mp hjmax).2
      have hle : E' n ≤ E jmax := by
        calc E' n ≤ ∑ k ∈ P', d k :=
              Finset.sum_le_sum fun k _ => by split_ifs; exact le_rfl; exact (hd k).le
          _ ≤ ∑ k ∈ P.filter (· ≤ jmax), d k :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk => Finset.mem_filter.mpr ⟨hP'_sub hk, Finset.le_max' P' k hk⟩)
                (fun k _ _ => (hd k).le)
      linarith
    · dsimp only [E']
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [hd₀.le]
  have hE'_eq : ∀ j ∈ P', E' (j.val + 1) = E j := by
    intro j hj
    dsimp only [E', E]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hkP', hlt⟩
      exact ⟨hP'_sub hkP', Nat.le_of_lt_succ hlt⟩
    · rintro ⟨hkP, hkj⟩
      have hEk_le : E k ≤ E j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun ℓ hℓ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hℓ).1,
            le_trans (Finset.mem_filter.mp hℓ).2 hkj⟩)
          (fun ℓ _ _ => (hd ℓ).le)
      have hEj_lt : E j < d₀ := (Finset.mem_filter.mp hj).2
      exact ⟨Finset.mem_filter.mpr ⟨hkP, lt_of_le_of_lt hEk_le hEj_lt⟩, Nat.lt_succ_of_le hkj⟩
  have hE'_step : ∀ j : Fin m, E' (j.val + 1) - E' j.val = if j ∈ P' then d j else 0 := by
    intro j
    dsimp only [E']
    rw [← Finset.sum_sub_distrib]
    by_cases hj : j ∈ P'
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hne
        have hne' : k.val ≠ j.val := fun h => hne (Fin.ext h)
        by_cases h1 : k.val < j.val
        · have h2 : k.val < j.val + 1 := by omega
          simp [h1, h2]
        · have h2 : ¬ k.val < j.val + 1 := by omega
          simp [h1, h2]
      · intro h; exact absurd hj h
    · simp only [hj, ↓reduceIte]
      apply Finset.sum_eq_zero; intro k hk
      have hne' : k.val ≠ j.val := fun h => hj (Fin.ext h ▸ hk)
      by_cases h1 : k.val < j.val
      · have h2 : k.val < j.val + 1 := by omega
        simp [h1, h2]
      · have h2 : ¬ k.val < j.val + 1 := by omega
        simp [h1, h2]
  have hpot_step : ∀ j : Fin m,
      (if j ∈ P' then t j * (d₀ - E j) else 0) ≤
        contrPot (E' (j.val + 1) / d₀) - contrPot (E' j.val / d₀) := by
    intro j
    by_cases hj : j ∈ P'
    · simp only [hj, ↓reduceIte]
      have hstep : E' (j.val + 1) - E' j.val = d j := by simpa [hj] using hE'_step j
      have hEq : E' (j.val + 1) = E j := hE'_eq j hj
      have hu : 0 ≤ E' j.val / d₀ := div_nonneg (hE'_nonneg _) hd₀.le
      have huv : E' j.val / d₀ ≤ E' (j.val + 1) / d₀ :=
        div_le_div_of_nonneg_right (by linarith [hd j]) hd₀.le
      have hv : E' (j.val + 1) / d₀ ≤ 1 := (div_le_one hd₀).mpr (hE'_le_d0 _)
      have hcp := contrPot_sub_ge hu huv hv
      have hs_ge_E : d₀ + E j ≤ s j := by
        dsimp only [s, E]
        have hsub : P.filter (· ≤ j) ⊆ Finset.univ.filter (· ≤ j) := fun k hk =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
        have hsum : ∑ k ∈ P.filter (· ≤ j), d k ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), (d k + gap k) :=
          (Finset.sum_le_sum fun k _ => by linarith [hgap k]).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by linarith [hd k, hgap k])
        linarith
      have hEj_nn : 0 ≤ E j := Finset.sum_nonneg fun k _ => (hd k).le
      have hEj_lt : E j < d₀ := (Finset.mem_filter.mp hj).2
      have hLHS : t j * (d₀ - E j) ≤ d j * (d₀ - E j) / (d₀ + E j) ^ 2 := by
        dsimp only [t]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (mul_nonneg (hd j).le (by linarith))
          (sq_pos_of_pos (by linarith)) (by nlinarith)
      have hRHS_eq : (E' (j.val + 1) / d₀ - E' j.val / d₀) *
          ((1 - E' (j.val + 1) / d₀) / (1 + E' (j.val + 1) / d₀) ^ 2) =
          d j * (d₀ - E j) / (d₀ + E j) ^ 2 := by
        rw [← sub_div, hstep, hEq]
        have hd0E : d₀ + E j ≠ 0 := by linarith
        field_simp [hd₀.ne', hd0E]
      linarith
    · simp only [hj, ↓reduceIte]
      have h0 : E' (j.val + 1) - E' j.val = 0 := by simpa [hj] using hE'_step j
      have hstep : E' (j.val + 1) = E' j.val := sub_eq_zero.mp h0
      rw [hstep, sub_self]
  have hsum_P' : ∑ j ∈ P', t j * (d₀ - E j) ≤ 1 - Real.log 2 := by
    have h1 : ∑ j ∈ P', t j * (d₀ - E j) =
        ∑ j : Fin m, if j ∈ P' then t j * (d₀ - E j) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∑ j : Fin m, (contrPot (E' (j.val + 1) / d₀) - contrPot (E' j.val / d₀)) =
        contrPot (E' m / d₀) - contrPot (E' 0 / d₀) := by
      rw [Fin.sum_univ_eq_sum_range (fun n => contrPot (E' (n + 1) / d₀) - contrPot (E' n / d₀))]
      exact Finset.sum_range_sub (fun n => contrPot (E' n / d₀)) m
    have hE'0 : E' 0 = 0 := by simp [E']
    have hcp0 : contrPot 0 = 0 := by simp [contrPot]
    have hcp1 : contrPot 1 = 1 - Real.log 2 := by
      simp only [contrPot]; norm_num
    have hmono : contrPot (E' m / d₀) ≤ contrPot 1 :=
      contrPot_mono (div_nonneg (hE'_nonneg m) hd₀.le) ((div_le_one hd₀).mpr (hE'_le_d0 m)) le_rfl
    calc ∑ j ∈ P', t j * (d₀ - E j)
        = ∑ j : Fin m, if j ∈ P' then t j * (d₀ - E j) else 0 := h1
      _ ≤ ∑ j : Fin m, (contrPot (E' (j.val + 1) / d₀) - contrPot (E' j.val / d₀)) :=
          Finset.sum_le_sum fun j _ => hpot_step j
      _ = contrPot (E' m / d₀) - contrPot 0 := by rw [h2, hE'0, zero_div]
      _ ≤ 1 - Real.log 2 := by linarith [hcp0, hcp1, hmono]
  have hfinal : b₀ + ∑ k : Fin m, |a k - b k| - ∑ k : Fin m, a k ≤ 1 - Real.log 2 := by
    have : b₀ + ∑ k : Fin m, |a k - b k| - ∑ k : Fin m, a k =
        b₀ + ∑ k : Fin m, (|a k - b k| - a k) := by
      rw [Finset.sum_sub_distrib]; ring
    linarith
  linarith

/-- Log-space fixed-point map `Φ_i(y) = log δ - log B_i(exp y)`. -/
def logBalMap {h : ℕ} (x : Fin h → ℝ) (δ : ℝ) (y : Fin h → ℝ) : Fin h → ℝ :=
  fun i => Real.log δ - Real.log (balFactor x (fun k => Real.exp (y k)) i)

/-- Contraction constant `1 - (2 log 2 - 1) / h ∈ [0, 1)` for `h ≥ 1`. -/
def balContractionConst (h : ℕ) : ℝ :=
  1 - (2 * Real.log 2 - 1) / (h : ℝ)

lemma balContractionConst_nonneg {h : ℕ} (hh : 0 < h) : 0 ≤ balContractionConst h := by
  unfold balContractionConst
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hh_ge : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.exp_one_gt_d9]
  have hnum : 2 * Real.log 2 - 1 ≤ (h : ℝ) := by linarith
  have hdiv : (2 * Real.log 2 - 1) / (h : ℝ) ≤ 1 := (div_le_one hh_pos).mpr hnum
  linarith

lemma balContractionConst_lt_one {h : ℕ} (hh : 0 < h) : balContractionConst h < 1 := by
  unfold balContractionConst
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hpos : 0 < (2 * Real.log 2 - 1) / (h : ℝ) :=
    div_pos (by linarith [one_lt_two_mul_log_two]) hh_pos
  linarith

/-- Global Banach contraction of `logBalMap` on `Fin h → ℝ` (with the `ℓ^∞` metric). -/
theorem logBalMap_contracting {h : ℕ} (hh : 0 < h)
    (x : Fin h → ℝ) (hx : Monotone x) (δ : ℝ) :
    ContractingWith (⟨balContractionConst h, balContractionConst_nonneg hh⟩ : NNReal)
      (logBalMap x δ) := by
  refine ⟨by exact_mod_cast balContractionConst_lt_one hh, ?_⟩
  refine LipschitzWith.of_dist_le_mul (fun y y' => ?_)
  change dist (logBalMap x δ y) (logBalMap x δ y') ≤ balContractionConst h * dist y y'
  rw [dist_eq_norm, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (balContractionConst_nonneg hh) (norm_nonneg _))]
  intro i
  rw [Real.norm_eq_abs]
  -- Apply 1D MVT along the segment `t ↦ y + t • (y' - y)` on `[0, 1]`.
  let v : Fin h → ℝ := fun k => y' k - y k
  let dPath : ℝ → Fin h → ℝ := fun τ k => Real.exp (y k + τ * v k)
  let γ : ℝ → ℝ := fun τ => logBalMap x δ (fun k => y k + τ * v k) i
  have hγ0 : γ 0 = logBalMap x δ y i := by simp [γ, logBalMap]
  have hγ1 : γ 1 = logBalMap x δ y' i := by simp [γ, logBalMap, v]
  have hderiv : ∀ τ : ℝ, ∃ L : ℝ, HasDerivAt γ L τ ∧
      |L| ≤ balContractionConst h * ‖y - y'‖ := by
    intro τ
    let d : Fin h → ℝ := dPath τ
    have hd : ∀ k, 0 < d k := fun k => Real.exp_pos _
    have hBpos : 0 < balFactor x d i := lt_of_lt_of_le zero_lt_one (balFactor_ge_one x hd i)
    -- Derivative of `dPath τ k` w.r.t. `τ` is `v k * d k`.
    have hd_deriv : ∀ k : Fin h, HasDerivAt (fun t => dPath t k) (v k * d k) τ := fun k => by
      have hlin : HasDerivAt (fun t : ℝ => y k + t * v k) (v k) τ := by
        simpa using ((hasDerivAt_id τ).mul_const (v k)).const_add (y k)
      simpa [dPath, d, mul_comm] using hlin.exp
    -- Derivative of `spacingDenom x (dPath ·) i j` is `∑ ℓ ∈ [min i j, max i j], v ℓ * d ℓ`.
    have hD_deriv : ∀ j : Fin h,
        HasDerivAt (fun t => spacingDenom x (dPath t) i j)
          (∑ ℓ : Fin h, if min i j ≤ ℓ ∧ ℓ ≤ max i j then v ℓ * d ℓ else 0) τ := fun j => by
      have hsum : HasDerivAt
          (fun t => ∑ ℓ : Fin h, if min i j ≤ ℓ ∧ ℓ ≤ max i j then dPath t ℓ else 0)
          (∑ ℓ : Fin h, if min i j ≤ ℓ ∧ ℓ ≤ max i j then v ℓ * d ℓ else 0) τ := by
        simpa using HasDerivAt.fun_sum (u := Finset.univ)
          (A := fun ℓ t => if min i j ≤ ℓ ∧ ℓ ≤ max i j then dPath t ℓ else 0)
          (A' := fun ℓ => if min i j ≤ ℓ ∧ ℓ ≤ max i j then v ℓ * d ℓ else 0)
          fun ℓ _ => by
            by_cases hcond : min i j ≤ ℓ ∧ ℓ ≤ max i j
            · simp only [hcond]; exact hd_deriv ℓ
            · simp only [hcond]; exact hasDerivAt_const τ 0
      simpa [spacingDenom, intervalMass] using hsum.const_add |x i - x j|
    -- Derivative of `balFactor x (dPath ·) i`.
    let B' : ℝ := ∑ j : Fin h,
      ((v j * d j) * spacingDenom x d i j -
        d j * ∑ ℓ : Fin h, if min i j ≤ ℓ ∧ ℓ ≤ max i j then v ℓ * d ℓ else 0) /
        (spacingDenom x d i j) ^ 2
    have hB_deriv : HasDerivAt (fun t => balFactor x (dPath t) i) B' τ := by
      have hterm : ∀ j ∈ Finset.univ,
          HasDerivAt (fun t => dPath t j / spacingDenom x (dPath t) i j)
            (((v j * d j) * spacingDenom x d i j -
              d j * ∑ ℓ : Fin h, if min i j ≤ ℓ ∧ ℓ ≤ max i j then v ℓ * d ℓ else 0) /
              (spacingDenom x d i j) ^ 2) τ := fun j _ =>
        (hd_deriv j).div (hD_deriv j) (spacingDenom_pos x hd i j).ne'
      simpa [balFactor, B'] using HasDerivAt.fun_sum hterm
    have hγ_deriv : HasDerivAt γ (-(B' / balFactor x d i)) τ := by
      simpa [γ, logBalMap, dPath, d] using (hB_deriv.log hBpos.ne').const_sub (Real.log δ)
    refine ⟨-(B' / balFactor x d i), hγ_deriv, ?_⟩
    -- Collect the coefficient of `v k` in `B'`.
    let c : Fin h → ℝ := fun k =>
      (if k = i then 0 else d k / spacingDenom x d i k) -
      ∑ j : Fin h, if j ≠ i ∧ min i j ≤ k ∧ k ≤ max i j
        then d k * d j / (spacingDenom x d i j) ^ 2 else 0
    have hB'_eq : B' = ∑ k : Fin h, c k * v k := by
      -- Notice the `j = i` summand in `B'` vanishes identically!
      have hB'_ne : B' = ∑ j : Fin h, if j ≠ i then
          v j * (d j / spacingDenom x d i j) -
          ∑ k : Fin h, if min i j ≤ k ∧ k ≤ max i j
            then (d k * d j / (spacingDenom x d i j) ^ 2) * v k else 0
        else 0 := by
        dsimp only [B']
        apply Finset.sum_congr rfl; intro j _
        by_cases hji : j = i
        · subst hji
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          have hsum_self : (∑ ℓ : Fin h, if min j j ≤ ℓ ∧ ℓ ≤ max j j then v ℓ * d ℓ else 0) =
              v j * d j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro ℓ _ hne
              have : ¬ (min j j ≤ ℓ ∧ ℓ ≤ max j j) := by
                simp only [min_self, max_self, not_and]; intro h1 h2; exact hne (le_antisymm h2 h1)
              simp only [this, ↓reduceIte]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          rw [hsum_self]
          simp only [spacingDenom, intervalMass_self, sub_self, abs_zero, zero_add]
          ring
        · simp only [ne_eq, hji, not_false_eq_true, ↓reduceIte]
          have hs_ne : spacingDenom x d i j ≠ 0 := (spacingDenom_pos x hd i j).ne'
          rw [sub_div, Finset.mul_sum, Finset.sum_div]
          congr 1
          · field_simp [hs_ne]
          · apply Finset.sum_congr rfl; intro k _
            split_ifs <;> ring
      rw [hB'_ne]
      have hsplit_ite : ∀ j : Fin h,
          (if j ≠ i then
              v j * (d j / spacingDenom x d i j) -
              ∑ k : Fin h, if min i j ≤ k ∧ k ≤ max i j
                then (d k * d j / (spacingDenom x d i j) ^ 2) * v k else 0
            else 0) =
          (if j ≠ i then v j * (d j / spacingDenom x d i j) else 0) -
          (if j ≠ i then
              ∑ k : Fin h, if min i j ≤ k ∧ k ≤ max i j
                then (d k * d j / (spacingDenom x d i j) ^ 2) * v k else 0
            else 0) := fun j => by split_ifs <;> ring
      simp_rw [hsplit_ite]
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ j : Fin h, if j ≠ i then v j * (d j / spacingDenom x d i j) else 0) =
          ∑ k : Fin h, (if k = i then 0 else d k / spacingDenom x d i k) * v k := by
        apply Finset.sum_congr rfl; intro k _
        by_cases hki : k = i <;> simp [hki, mul_comm]
      have h2 : (∑ j : Fin h, if j ≠ i then
            ∑ k : Fin h, if min i j ≤ k ∧ k ≤ max i j
              then (d k * d j / (spacingDenom x d i j) ^ 2) * v k else 0
          else 0) =
          ∑ k : Fin h, (∑ j : Fin h, if j ≠ i ∧ min i j ≤ k ∧ k ≤ max i j
            then d k * d j / (spacingDenom x d i j) ^ 2 else 0) * v k := by
        have hpush : ∀ j : Fin h, (if j ≠ i then
              ∑ k : Fin h, if min i j ≤ k ∧ k ≤ max i j
                then (d k * d j / (spacingDenom x d i j) ^ 2) * v k else 0
            else 0) =
            ∑ k : Fin h, if j ≠ i ∧ min i j ≤ k ∧ k ≤ max i j
              then (d k * d j / (spacingDenom x d i j) ^ 2) * v k else 0 := fun j => by
          by_cases hji : j = i
          · simp [hji]
          · simp [hji]
        simp_rw [hpush]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; dsimp only [c]; ring
    -- Apply `one_sided_deriv_bound` to the right (`k > i`) and left (`k < i`) sides!
    let mR : ℕ := h - 1 - i.val
    let idxR : Fin mR → Fin h := fun r => ⟨i.val + 1 + r.val, by omega⟩
    let dR : Fin mR → ℝ := fun r => d (idxR r)
    let gapR : Fin mR → ℝ := fun r =>
      x (idxR r) - x ⟨i.val + r.val, by omega⟩
    have hgapR : ∀ r : Fin mR, 0 ≤ gapR r := fun r =>
      sub_nonneg.mpr (hx (by change i.val + r.val ≤ i.val + 1 + r.val; omega))
    have hsR_eq : ∀ r : Fin mR,
        d i + (∑ ℓ ∈ Finset.univ.filter (· ≤ r), (dR ℓ + gapR ℓ)) =
        spacingDenom x d i (idxR r) := by
      intro r
      -- Sum of gaps telescopes to `x (idxR r) - x i = |x i - x (idxR r)|`.
      have hgap_sum : ∑ ℓ ∈ Finset.univ.filter (· ≤ r), gapR ℓ = x (idxR r) - x i := by
        let xR : ℕ → ℝ := fun n => if hn : i.val + n < h then x ⟨i.val + n, hn⟩ else 0
        have h1 : ∑ ℓ ∈ Finset.univ.filter (· ≤ r), gapR ℓ =
            ∑ n ∈ Finset.range (r.val + 1), (xR (n + 1) - xR n) := by
          refine Finset.sum_nbij (fun ℓ : Fin mR => ℓ.val) ?_ ?_ ?_ ?_
          · intro ℓ hℓ; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hℓ).2)
          · intro ℓ₁ _ ℓ₂ _ heq; exact Fin.ext heq
          · intro n hn
            have hn' : n ≤ r.val := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
            exact ⟨⟨n, lt_of_le_of_lt hn' r.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
          · intro ℓ _
            have hℓ1 : i.val + (ℓ.val + 1) < h := by omega
            have hℓ0 : i.val + ℓ.val < h := by omega
            simp only [gapR, idxR, xR, hℓ1, hℓ0, ↓reduceDIte]
            congr 2; ext; dsimp only; omega
        rw [h1]
        have htele : ∀ N, (∑ n ∈ Finset.range N, (xR (n + 1) - xR n)) = xR N - xR 0 := by
          intro N
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih]; ring
        rw [htele (r.val + 1)]
        have hr1 : i.val + (r.val + 1) < h := by omega
        have hi0 : i.val + 0 < h := by omega
        simp only [xR, hr1, hi0, ↓reduceDIte, idxR]
        congr 1
        congr 1; ext; dsimp only; omega
      have hd_sum : d i + ∑ ℓ ∈ Finset.univ.filter (· ≤ r), dR ℓ =
          intervalMass d i (idxR r) := by
        have hmin : min i (idxR r) = i := min_eq_left (by change i.val ≤ i.val + 1 + r.val; omega)
        have hmax : max i (idxR r) = idxR r := max_eq_right (by change i.val ≤ i.val + 1 + r.val; omega)
        dsimp only [intervalMass]
        rw [hmin, hmax, ← Finset.sum_filter]
        have hsplit : Finset.univ.filter (fun ℓ : Fin h => i ≤ ℓ ∧ ℓ ≤ idxR r) =
            insert i (Finset.univ.filter (fun ℓ : Fin h => i < ℓ ∧ ℓ ≤ idxR r)) := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hlt
            · left; rfl
            · right; exact ⟨hlt, h2⟩
          · rintro (h | ⟨h1, h2⟩)
            · rw [h]; exact ⟨le_rfl, by change i.val ≤ i.val + 1 + r.val; omega⟩
            · exact ⟨h1.le, h2⟩
        have hnot : i ∉ Finset.univ.filter (fun ℓ : Fin h => i < ℓ ∧ ℓ ≤ idxR r) := by simp
        rw [hsplit, Finset.sum_insert hnot]
        congr 1
        refine Finset.sum_nbij idxR ?_ ?_ ?_ (fun _ _ => rfl)
        · intro ℓ hℓ
          have hℓr : ℓ.val ≤ r.val := (Finset.mem_filter.mp hℓ).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by change i.val < i.val + 1 + ℓ.val; omega,
            by change i.val + 1 + ℓ.val ≤ i.val + 1 + r.val; omega⟩
        · intro ℓ₁ _ ℓ₂ _ heq
          ext; have := congrArg Fin.val heq; simp only [idxR] at this; omega
        · intro ℓ hℓ
          rcases (Finset.mem_filter.mp hℓ).2 with ⟨h1, h2⟩
          have h1' : i.val < ℓ.val := h1
          have h2' : ℓ.val ≤ i.val + 1 + r.val := h2
          refine ⟨⟨ℓ.val - i.val - 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ℓ.val - i.val - 1 ≤ r.val; omega⟩, ?_⟩
          ext; simp only [idxR]; omega
      have habs : |x i - x (idxR r)| = x (idxR r) - x i := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hx (by change i.val ≤ i.val + 1 + r.val; omega)))]
      rw [Finset.sum_add_distrib]
      dsimp only [spacingDenom]
      linarith
    have hR_bound := one_sided_deriv_bound (d i) (hd i) dR (fun r => hd _) gapR hgapR
    -- Same for the left side (`k < i`), indexed from `i - 1` down to `0`.
    let mL : ℕ := i.val
    let idxL : Fin mL → Fin h := fun r => ⟨i.val - 1 - r.val, by omega⟩
    let dL : Fin mL → ℝ := fun r => d (idxL r)
    let gapL : Fin mL → ℝ := fun r =>
      x ⟨i.val - r.val, by omega⟩ - x (idxL r)
    have hgapL : ∀ r : Fin mL, 0 ≤ gapL r := fun r =>
      sub_nonneg.mpr (hx (by change i.val - 1 - r.val ≤ i.val - r.val; omega))
    have hsL_eq : ∀ r : Fin mL,
        d i + (∑ ℓ ∈ Finset.univ.filter (· ≤ r), (dL ℓ + gapL ℓ)) =
        spacingDenom x d i (idxL r) := by
      intro r
      have hgap_sum : ∑ ℓ ∈ Finset.univ.filter (· ≤ r), gapL ℓ = x i - x (idxL r) := by
        have h1 : ∑ ℓ ∈ Finset.univ.filter (· ≤ r), gapL ℓ =
            ∑ n ∈ Finset.range (r.val + 1),
              (x ⟨i.val - n, by omega⟩ - x ⟨i.val - (n + 1), by omega⟩) := by
          refine Finset.sum_nbij (fun ℓ : Fin mL => ℓ.val) ?_ ?_ ?_ ?_
          · intro ℓ hℓ; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hℓ).2)
          · intro ℓ₁ _ ℓ₂ _ heq; exact Fin.ext heq
          · intro n hn
            have hn' : n ≤ r.val := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
            exact ⟨⟨n, lt_of_le_of_lt hn' r.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
          · intro ℓ _
            have heq : (⟨i.val - 1 - ℓ.val, by omega⟩ : Fin h) = ⟨i.val - (ℓ.val + 1), by omega⟩ := by
              ext; dsimp only; omega
            simp only [gapL, idxL, heq]
        rw [h1]
        have htele : ∀ N (hN : N ≤ i.val),
            (∑ n ∈ Finset.range N, (x ⟨i.val - n, by omega⟩ - x ⟨i.val - (n + 1), by omega⟩)) =
            x i - x ⟨i.val - N, by omega⟩ := by
          intro N
          induction N with
          | zero => intro _; simp
          | succ N ih =>
            intro hN
            rw [Finset.sum_range_succ, ih (by omega)]
            ring
        have heq : (⟨i.val - (r.val + 1), by omega⟩ : Fin h) = idxL r := by
          ext; simp only [idxL]; omega
        simpa [heq] using htele (r.val + 1) (by omega)
      have hd_sum : d i + ∑ ℓ ∈ Finset.univ.filter (· ≤ r), dL ℓ =
          intervalMass d i (idxL r) := by
        have hmin : min i (idxL r) = idxL r := min_eq_right (by change i.val - 1 - r.val ≤ i.val; omega)
        have hmax : max i (idxL r) = i := max_eq_left (by change i.val - 1 - r.val ≤ i.val; omega)
        dsimp only [intervalMass]
        rw [hmin, hmax, ← Finset.sum_filter]
        have hsplit : Finset.univ.filter (fun ℓ : Fin h => idxL r ≤ ℓ ∧ ℓ ≤ i) =
            insert i (Finset.univ.filter (fun ℓ : Fin h => idxL r ≤ ℓ ∧ ℓ < i)) := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h2 with rfl | hlt
            · left; rfl
            · right; exact ⟨h1, hlt⟩
          · rintro (h | ⟨h1, h2⟩)
            · rw [h]; exact ⟨by change i.val - 1 - r.val ≤ i.val; omega, le_rfl⟩
            · exact ⟨h1, h2.le⟩
        have hnot : i ∉ Finset.univ.filter (fun ℓ : Fin h => idxL r ≤ ℓ ∧ ℓ < i) := by simp
        rw [hsplit, Finset.sum_insert hnot]
        congr 1
        refine Finset.sum_nbij idxL ?_ ?_ ?_ (fun _ _ => rfl)
        · intro ℓ hℓ
          have hℓr : ℓ.val ≤ r.val := (Finset.mem_filter.mp hℓ).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by change i.val - 1 - r.val ≤ i.val - 1 - ℓ.val; omega,
            by change i.val - 1 - ℓ.val < i.val; omega⟩
        · intro ℓ₁ _ ℓ₂ _ heq
          ext; have := congrArg Fin.val heq; simp only [idxL] at this; omega
        · intro ℓ hℓ
          rcases (Finset.mem_filter.mp hℓ).2 with ⟨h1, h2⟩
          have h1' : i.val - 1 - r.val ≤ ℓ.val := h1
          have h2' : ℓ.val < i.val := h2
          refine ⟨⟨i.val - 1 - ℓ.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.val - 1 - ℓ.val ≤ r.val; omega⟩, ?_⟩
          ext; simp only [idxL]; omega
      have habs : |x i - x (idxL r)| = x i - x (idxL r) :=
        abs_of_nonneg (sub_nonneg.mpr (hx (by change i.val - 1 - r.val ≤ i.val; omega)))
      rw [Finset.sum_add_distrib]
      dsimp only [spacingDenom]
      linarith
    have hL_bound := one_sided_deriv_bound (d i) (hd i) dL (fun r => hd _) gapL hgapL
    -- Identify the sums of `|c k|` over `k < i`, `k = i`, `k > i` with the left & right bounds!
    have hc_sum_le : ∑ k : Fin h, |c k| ≤ balFactor x d i - (2 * Real.log 2 - 1) := by
      -- Partition `Fin h` into `{i}`, `{k > i}` (bijected with `Fin mR`), `{k < i}` (`Fin mL`).
      have hpart : ∀ f : Fin h → ℝ,
          ∑ k : Fin h, f k = f i + (∑ r : Fin mR, f (idxR r)) + (∑ r : Fin mL, f (idxL r)) := by
        intro f
        have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
        rw [h1]
        have herase : Finset.univ.erase i =
            Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
          ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and,
            Finset.mem_union, Finset.mem_filter]
          exact ne_iff_lt_or_gt.trans or_comm
        have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) :=
          Finset.disjoint_left.mpr fun k h1 h2 =>
            absurd (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2) (lt_irrefl _)
        rw [herase, Finset.sum_union hdisj, ← add_assoc]
        congr 1
        · congr 1
          symm; refine Finset.sum_nbij idxR ?_ ?_ ?_ (fun _ _ => rfl)
          · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.val < i.val + 1 + r.val; omega⟩
          · intro r₁ _ r₂ _ heq; ext; have := congrArg Fin.val heq; simp only [idxR] at this; omega
          · intro k hk
            have hk' : i.val < k.val := (Finset.mem_filter.mp hk).2
            refine ⟨⟨k.val - i.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            ext; simp only [idxR]; omega
        · symm; refine Finset.sum_nbij idxL ?_ ?_ ?_ (fun _ _ => rfl)
          · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.val - 1 - r.val < i.val; omega⟩
          · intro r₁ _ r₂ _ heq; ext; have := congrArg Fin.val heq; simp only [idxL] at this; omega
          · intro k hk
            have hk' : k.val < i.val := (Finset.mem_filter.mp hk).2
            refine ⟨⟨i.val - 1 - k.val, by omega⟩, Finset.mem_univ _, ?_⟩
            ext; simp only [idxL]; omega
      -- Compute `|c i|` as `b₀R + b₀L`
      have hci : |c i| =
          (d i * ∑ r : Fin mR, dR r / (spacingDenom x d i (idxR r)) ^ 2) +
          (d i * ∑ r : Fin mL, dL r / (spacingDenom x d i (idxL r)) ^ 2) := by
        have hci_eq : c i = -(∑ j : Fin h, if j ≠ i then d i * d j / (spacingDenom x d i j) ^ 2 else 0) := by
          simp only [c, ↓reduceIte, zero_sub]
          congr 1; apply Finset.sum_congr rfl; intro j _
          by_cases hji : j = i
          · simp [hji]
          · simp [hji]
        rw [hci_eq, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun j _ => by
          split_ifs; exact div_nonneg (mul_nonneg (hd i).le (hd j).le) (sq_nonneg _); exact le_rfl)]
        rw [hpart (fun j => if j ≠ i then d i * d j / (spacingDenom x d i j) ^ 2 else 0)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro r _
          have hne : idxR r ≠ i := by intro heq; have := congrArg Fin.val heq; simp [idxR] at this; omega
          simp [hne, dR, mul_div_assoc]
        · apply Finset.sum_congr rfl; intro r _
          have hne : idxL r ≠ i := by intro heq; have := congrArg Fin.val heq; simp [idxL] at this; omega
          simp [hne, dL, mul_div_assoc]
      -- Compute `c (idxR r)` and `c (idxL r)`
      have hcR : ∀ r : Fin mR, c (idxR r) =
          dR r / spacingDenom x d i (idxR r) -
          dR r * ∑ q ∈ Finset.univ.filter (r ≤ ·), dR q / (spacingDenom x d i (idxR q)) ^ 2 := by
        intro r
        have hne : idxR r ≠ i := by intro heq; have := congrArg Fin.val heq; simp [idxR] at this; omega
        simp only [c, hne, ↓reduceIte, dR]
        congr 1
        rw [Finset.mul_sum]
        rw [hpart (fun j => if j ≠ i ∧ min i j ≤ idxR r ∧ idxR r ≤ max i j
          then d (idxR r) * d j / (spacingDenom x d i j) ^ 2 else 0)]
        have h0 : (if i ≠ i ∧ min i i ≤ idxR r ∧ idxR r ≤ max i i
          then d (idxR r) * d i / (spacingDenom x d i i) ^ 2 else 0) = 0 := by simp
        have hL0 : ∑ q : Fin mL, (if idxL q ≠ i ∧ min i (idxL q) ≤ idxR r ∧ idxR r ≤ max i (idxL q)
          then d (idxR r) * d (idxL q) / (spacingDenom x d i (idxL q)) ^ 2 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro q _
          have hmax : max i (idxL q) = i := max_eq_left (by change i.val - 1 - q.val ≤ i.val; omega)
          have hnot : ¬ idxR r ≤ i := by change ¬ (i.val + 1 + r.val ≤ i.val); omega
          simp [hmax, hnot]
        rw [h0, hL0, zero_add, add_zero, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun q _ => by ring)
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hqne : idxR q ≠ i := by intro heq; have := congrArg Fin.val heq; simp [idxR] at this; omega
        have hmin : min i (idxR q) = i := min_eq_left (by change i.val ≤ i.val + 1 + q.val; omega)
        have hmax : max i (idxR q) = idxR q := max_eq_right (by change i.val ≤ i.val + 1 + q.val; omega)
        rw [hmin, hmax]
        simp only [ne_eq, hqne, not_false_eq_true, true_and]
        change (i.val ≤ i.val + 1 + r.val ∧ i.val + 1 + r.val ≤ i.val + 1 + q.val) ↔ r.val ≤ q.val
        omega
      have hcL : ∀ r : Fin mL, c (idxL r) =
          dL r / spacingDenom x d i (idxL r) -
          dL r * ∑ q ∈ Finset.univ.filter (r ≤ ·), dL q / (spacingDenom x d i (idxL q)) ^ 2 := by
        intro r
        have hne : idxL r ≠ i := by intro heq; have := congrArg Fin.val heq; simp [idxL] at this; omega
        simp only [c, hne, ↓reduceIte, dL]
        congr 1
        rw [Finset.mul_sum]
        rw [hpart (fun j => if j ≠ i ∧ min i j ≤ idxL r ∧ idxL r ≤ max i j
          then d (idxL r) * d j / (spacingDenom x d i j) ^ 2 else 0)]
        have h0 : (if i ≠ i ∧ min i i ≤ idxL r ∧ idxL r ≤ max i i
          then d (idxL r) * d i / (spacingDenom x d i i) ^ 2 else 0) = 0 := by simp
        have hR0 : ∑ q : Fin mR, (if idxR q ≠ i ∧ min i (idxR q) ≤ idxL r ∧ idxL r ≤ max i (idxR q)
          then d (idxL r) * d (idxR q) / (spacingDenom x d i (idxR q)) ^ 2 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro q _
          have hmin : min i (idxR q) = i := min_eq_left (by change i.val ≤ i.val + 1 + q.val; omega)
          have hnot : ¬ i ≤ idxL r := by change ¬ (i.val ≤ i.val - 1 - r.val); omega
          simp [hmin, hnot]
        rw [h0, hR0, zero_add, zero_add, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun q _ => by ring)
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hqne : idxL q ≠ i := by intro heq; have := congrArg Fin.val heq; simp [idxL] at this; omega
        have hmin : min i (idxL q) = idxL q := min_eq_right (by change i.val - 1 - q.val ≤ i.val; omega)
        have hmax : max i (idxL q) = i := max_eq_left (by change i.val - 1 - q.val ≤ i.val; omega)
        rw [hmin, hmax]
        simp only [ne_eq, hqne, not_false_eq_true, true_and]
        change (i.val - 1 - q.val ≤ i.val - 1 - r.val ∧ i.val - 1 - r.val ≤ i.val) ↔ r.val ≤ q.val
        omega
      -- Also split `balFactor x d i = 1 + ∑ dR / sR + ∑ dL / sL`.
      have hB_split : balFactor x d i =
          1 + (∑ r : Fin mR, dR r / spacingDenom x d i (idxR r)) +
          (∑ r : Fin mL, dL r / spacingDenom x d i (idxL r)) := by
        dsimp only [balFactor]
        rw [hpart (fun j => d j / spacingDenom x d i j)]
        have hdiag : d i / spacingDenom x d i i = 1 := by
          simp [spacingDenom, intervalMass_self, div_self (hd i).ne']
        rw [hdiag]
      simp_rw [hsR_eq] at hR_bound
      simp_rw [hsL_eq] at hL_bound
      rw [hpart (fun k => |c k|), hci]
      simp_rw [hcR, hcL]
      linarith
    -- Now bound `|-(B' / B_i)| ≤ balContractionConst h * ‖y - y'‖`.
    rw [abs_neg, abs_div, abs_of_pos hBpos, hB'_eq]
    have hB'_bd : |∑ k : Fin h, c k * v k| ≤ (∑ k : Fin h, |c k|) * ‖y - y'‖ := by
      calc |∑ k : Fin h, c k * v k|
          ≤ ∑ k : Fin h, |c k * v k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin h, |c k| * |v k| := by
            apply Finset.sum_congr rfl; intro k _; exact abs_mul _ _
        _ ≤ ∑ k : Fin h, |c k| * ‖y - y'‖ := by
            apply Finset.sum_le_sum; intro k _
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have hv_le : |v k| ≤ ‖y - y'‖ := by
              have := norm_le_pi_norm (y - y') k
              simpa [v, Real.norm_eq_abs, abs_sub_comm] using this
            exact hv_le
        _ = (∑ k : Fin h, |c k|) * ‖y - y'‖ := by rw [← Finset.sum_mul]
    have hratio : (∑ k : Fin h, |c k|) / balFactor x d i ≤ balContractionConst h := by
      have hB_le : balFactor x d i ≤ (h : ℝ) := balFactor_le_card x hd i
      have h2log : 0 < 2 * Real.log 2 - 1 := by linarith [one_lt_two_mul_log_two]
      have hinv : (2 * Real.log 2 - 1) / (h : ℝ) ≤ (2 * Real.log 2 - 1) / balFactor x d i :=
        div_le_div_of_nonneg_left h2log.le hBpos hB_le
      calc (∑ k : Fin h, |c k|) / balFactor x d i
          ≤ (balFactor x d i - (2 * Real.log 2 - 1)) / balFactor x d i :=
            div_le_div_of_nonneg_right hc_sum_le hBpos.le
        _ = 1 - (2 * Real.log 2 - 1) / balFactor x d i := by
            rw [sub_div, div_self hBpos.ne']
        _ ≤ 1 - (2 * Real.log 2 - 1) / (h : ℝ) := by linarith
    calc |∑ k : Fin h, c k * v k| / balFactor x d i
        ≤ ((∑ k : Fin h, |c k|) * ‖y - y'‖) / balFactor x d i :=
          div_le_div_of_nonneg_right hB'_bd hBpos.le
      _ = ((∑ k : Fin h, |c k|) / balFactor x d i) * ‖y - y'‖ := by ring
      _ ≤ balContractionConst h * ‖y - y'‖ :=
          mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
  -- Conclude via 1D MVT on `[0, 1]`.
  have hcont : ContinuousOn γ (Icc 0 1) := fun τ _ =>
    let ⟨_, hL, _⟩ := hderiv τ; hL.continuousAt.continuousWithinAt
  have hdiff : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (deriv γ τ) τ := fun τ _ =>
    let ⟨_, hL, _⟩ := hderiv τ; hL.deriv ▸ hL
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope γ (deriv γ) zero_lt_one hcont hdiff
  obtain ⟨L, hL, hLbd⟩ := hderiv ξ
  have hderiv_eq : deriv γ ξ = L := hL.deriv
  have hdiff_eq : γ 1 - γ 0 = L := by
    rw [hderiv_eq, sub_zero, div_one] at hslope
    exact hslope.symm
  rw [Pi.sub_apply, abs_sub_comm, ← hγ0, ← hγ1, hdiff_eq]
  exact hLbd

/-- Existence (and uniqueness) of positive spacings `d` solving `d_i B_i(d) = δ` in `[δ/h, δ]^h`. -/
theorem exists_balanced_spacings {h : ℕ} (hh : 0 < h)
    (x : Fin h → ℝ) (hx : Monotone x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : Fin h → ℝ,
      (∀ i, 0 < d i) ∧
      (∀ i, d i * balFactor x d i = δ) ∧
      (∀ i, δ / (h : ℝ) ≤ d i ∧ d i ≤ δ) := by
  have hcontr := logBalMap_contracting hh x hx δ
  let yStar : Fin h → ℝ := hcontr.fixedPoint (logBalMap x δ)
  have hfix : logBalMap x δ yStar = yStar := hcontr.fixedPoint_isFixedPt
  let d : Fin h → ℝ := fun i => Real.exp (yStar i)
  have hd : ∀ i, 0 < d i := fun i => Real.exp_pos _
  have hbal : ∀ i, d i * balFactor x d i = δ := by
    intro i
    have hi := congrFun hfix i
    simp only [logBalMap] at hi
    have hBpos : 0 < balFactor x d i := lt_of_lt_of_le zero_lt_one (balFactor_ge_one x hd i)
    have h1 : Real.exp (yStar i) = Real.exp (Real.log δ - Real.log (balFactor x d i)) := by
      rw [hi]
    rw [Real.exp_sub, Real.exp_log hδ, Real.exp_log hBpos] at h1
    dsimp only [d]
    rw [h1, div_mul_cancel₀ _ hBpos.ne']
  refine ⟨d, hd, hbal, fun i => ?_⟩
  have hB1 : 1 ≤ balFactor x d i := balFactor_ge_one x hd i
  have hBh : balFactor x d i ≤ (h : ℝ) := balFactor_le_card x hd i
  have hBpos : 0 < balFactor x d i := lt_of_lt_of_le zero_lt_one hB1
  have hdi_eq : d i = δ / balFactor x d i := eq_div_of_mul_eq hBpos.ne' (hbal i)
  rw [hdi_eq]
  exact ⟨div_le_div_of_nonneg_left hδ.le hBpos hBh, (div_le_iff₀ hBpos).mpr (by nlinarith)⟩

end SpacingFixedPoint

section ContactSpacingLemma

open SeparatedBands

private lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hft (le_trans hfa hga)

variable {k : ℕ}

/-- Touching / weakly separated bands `a_i < b_i ≤ a_{i+1}` (allowing contact `b_i = a_{i+1}`). -/
structure WeakBands (k : ℕ) where
  a : Fin k → ℝ
  b : Fin k → ℝ
  hab : ∀ i, a i < b i
  hweak : ∀ i j : Fin k, i < j → b i ≤ a j

namespace WeakBands

variable (W : WeakBands k)

lemma width_pos (i : Fin k) : 0 < intervalWidth W.a W.b i := sub_pos.mpr (W.hab i)

/-- Total width `r = ∑_i m_i`. -/
def totalWidth : ℝ := ∑ i : Fin k, intervalWidth W.a W.b i

lemma totalWidth_pos (hk : 0 < k) : 0 < W.totalWidth :=
  Finset.sum_pos (fun i _ => W.width_pos i)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩

/-- Contiguous left endpoint `L_i = ∑_{ℓ < i} m_ℓ`. -/
def contLeft (i : Fin k) : ℝ :=
  ∑ ℓ ∈ Finset.univ.filter (· < i), intervalWidth W.a W.b ℓ

/-- Contiguous right endpoint `R_i = ∑_{ℓ ≤ i} m_ℓ`. -/
def contRight (i : Fin k) : ℝ :=
  ∑ ℓ ∈ Finset.univ.filter (· ≤ i), intervalWidth W.a W.b ℓ

lemma contRight_eq_contLeft_add (i : Fin k) :
    W.contRight i = W.contLeft i + intervalWidth W.a W.b i := by
  dsimp only [contRight, contLeft]
  have hsplit : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  rw [hsplit, Finset.sum_insert hnot, add_comm]

lemma contLeft_succ_eq_contRight {n : ℕ} (hn : n + 1 < k) :
    W.contLeft ⟨n + 1, hn⟩ = W.contRight ⟨n, Nat.lt_of_succ_lt hn⟩ := by
  dsimp only [contLeft, contRight]
  congr 1; ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change ℓ.val < n + 1 ↔ ℓ.val ≤ n; omega

lemma contLeft_zero (hk : 0 < k) : W.contLeft ⟨0, hk⟩ = 0 := by
  dsimp only [contLeft]
  have : Finset.univ.filter (· < (⟨0, hk⟩ : Fin k)) = ∅ := by
    ext ℓ; simp [Fin.lt_def]
  rw [this, Finset.sum_empty]

lemma contRight_last (hk : 0 < k) :
    W.contRight ⟨k - 1, Nat.sub_lt hk one_pos⟩ = W.totalWidth := by
  dsimp only [contRight, totalWidth]
  have : Finset.univ.filter (· ≤ (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k)) = Finset.univ := by
    ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.le_sub_one_of_lt ℓ.isLt
  rw [this]

lemma contRight_mono : Monotone W.contRight := fun _ _ hij =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hℓ).2 hij⟩)
    (fun ℓ _ _ => (W.width_pos ℓ).le)

/-- Closing gaps never increases distances between intervals:
for `i ≤ j`, `W.contRight j - W.contRight i ≤ W.b j - W.b i` and
`W.contLeft j - W.contRight i ≤ W.a j - W.b i`. -/
lemma cont_gap_le {i j : Fin k} (hij : i < j) :
    W.contLeft j - W.contRight i ≤ W.a j - W.b i := by
  -- Proof by induction on `j.val`!
  obtain ⟨jv, hjv⟩ := j
  induction jv with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ n ih =>
    have hle : i.val ≤ n := Nat.le_of_lt_succ hij
    let prev : Fin k := ⟨n, Nat.lt_of_succ_lt hjv⟩
    rw [W.contLeft_succ_eq_contRight hjv]
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hip : i = prev := Fin.ext heq
      rw [hip, sub_self]
      exact sub_nonneg.mpr (W.hweak prev ⟨n + 1, hjv⟩ (by change n < n + 1; omega))
    · have ih' := ih (Nat.lt_of_succ_lt hjv) hlt
      have h1 := W.contRight_eq_contLeft_add prev
      have h2 : W.b prev ≤ W.a ⟨n + 1, hjv⟩ := W.hweak prev ⟨n + 1, hjv⟩ (by change n < n + 1; omega)
      simp only [intervalWidth] at h1
      linarith

/-- Boundary points `x_p = R_p` (`p : Fin (k - 1)`) of the contiguous array on `[0, r]`. -/
def boundaryPts : Fin (k - 1) → ℝ :=
  fun p => W.contRight ⟨p.val, by omega⟩

lemma boundaryPts_mono : Monotone W.boundaryPts := fun p q hpq =>
  W.contRight_mono (by exact hpq)

/-- Cumulative auxiliary shift `∑_{ℓ < i} d_ℓ`. -/
def shiftSum (d : Fin (k - 1) → ℝ) (i : Fin k) : ℝ :=
  ∑ p : Fin (k - 1), if p.val < i.val then d p else 0

lemma shiftSum_sub {d : Fin (k - 1) → ℝ} {i j : Fin k} (hij : i ≤ j) :
    shiftSum d j - shiftSum d i =
      ∑ p : Fin (k - 1), if i.val ≤ p.val ∧ p.val < j.val then d p else 0 := by
  dsimp only [shiftSum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro p _
  have hij' : i.val ≤ j.val := hij
  by_cases h1 : p.val < i.val
  · have h2 : p.val < j.val := lt_of_lt_of_le h1 hij'
    have h3 : ¬ (i.val ≤ p.val ∧ p.val < j.val) := by omega
    simp [h1, h2]
  · by_cases h2 : p.val < j.val
    · have h3 : i.val ≤ p.val ∧ p.val < j.val := ⟨not_lt.mp h1, h2⟩
      simp [h1, h2, h3]
    · simp [h1, h2]

/-- Spaced separated bands built from `W` by inserting positive auxiliary gaps `d_0, ..., d_{h-1}`. -/
def spaced (d : Fin (k - 1) → ℝ) (hd : ∀ p, 0 < d p) : SeparatedBands k where
  a := fun i => W.a i + shiftSum d i
  b := fun i => W.b i + shiftSum d i
  hab := fun i => by linarith [W.hab i]
  hsep := fun i j hij => by
    have hdiff : (W.a j + shiftSum d j) - (W.b i + shiftSum d i) =
        (W.a j - W.b i) + (shiftSum d j - shiftSum d i) := by ring
    have hsh : shiftSum d j - shiftSum d i ≥ d ⟨i.val, by have := j.isLt; have : i.val < j.val := hij; omega⟩ := by
      rw [shiftSum_sub hij.le]
      let pi : Fin (k - 1) := ⟨i.val, by have := j.isLt; have : i.val < j.val := hij; omega⟩
      have hterm : (if i.val ≤ pi.val ∧ pi.val < j.val then d pi else 0) = d pi := by
        have : i.val < j.val := hij
        simp [pi, this]
      rw [← hterm]
      exact Finset.single_le_sum
        (f := fun p : Fin (k - 1) => if i.val ≤ p.val ∧ p.val < j.val then d p else 0)
        (fun p _ => by split_ifs; exact (hd p).le; exact le_rfl) (Finset.mem_univ pi)
    have hw : 0 ≤ W.a j - W.b i := sub_nonneg.mpr (W.hweak i j hij)
    linarith [hd ⟨i.val, by have := j.isLt; have : i.val < j.val := hij; omega⟩]

/-- Contiguous array on `[0, r]` with the same auxiliary spacings `d`. -/
def contSpaced (d : Fin (k - 1) → ℝ) (hd : ∀ p, 0 < d p) : SeparatedBands k where
  a := fun i => W.contLeft i + shiftSum d i
  b := fun i => W.contRight i + shiftSum d i
  hab := fun i => by rw [W.contRight_eq_contLeft_add]; linarith [W.width_pos i]
  hsep := fun i j hij => by
    have hdiff : (W.contLeft j + shiftSum d j) - (W.contRight i + shiftSum d i) =
        (W.contLeft j - W.contRight i) + (shiftSum d j - shiftSum d i) := by ring
    have hcont : 0 ≤ W.contLeft j - W.contRight i := by
      -- Since `i < j`, `i.val + 1 ≤ j.val`, so `contRight i ≤ contLeft j`!
      have hi_lt : i.val + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.isLt
      have h1 := W.contLeft_succ_eq_contRight hi_lt
      have h2 : W.contLeft ⟨i.val + 1, hi_lt⟩ ≤ W.contLeft j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun ℓ hℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_lt_of_le (Finset.mem_filter.mp hℓ).2 (Nat.succ_le_of_lt hij)⟩)
          (fun ℓ _ _ => (W.width_pos ℓ).le)
      linarith
    have hsh : shiftSum d j - shiftSum d i ≥
        d ⟨i.val, by have := j.isLt; have : i.val < j.val := hij; omega⟩ := by
      rw [shiftSum_sub hij.le]
      let pi : Fin (k - 1) := ⟨i.val, by have := j.isLt; have : i.val < j.val := hij; omega⟩
      have hterm : (if i.val ≤ pi.val ∧ pi.val < j.val then d pi else 0) = d pi := by
        have : i.val < j.val := hij; simp [pi, this]
      rw [← hterm]
      exact Finset.single_le_sum
        (f := fun p : Fin (k - 1) => if i.val ≤ p.val ∧ p.val < j.val then d p else 0)
        (fun p _ => by split_ifs; exact (hd p).le; exact le_rfl) (Finset.mem_univ pi)
    linarith [hd ⟨i.val, by have := j.isLt; have : i.val < j.val := hij; omega⟩]

end WeakBands

/-! ### Shifted Kernel `g_t`, Loss Integral, and Atomic Mass `T(u, s)` -/

/-- Shifted kernel generator `g_t(s) = s log(s + t)`. -/
def gShift (t s : ℝ) : ℝ := s * Real.log (s + t)

/-- Kernel loss generator `h_t(s) = g(s) - g_t(s) = s log(s / (s + t))`, with `h_t(0) = 0`. -/
def lossFn (t s : ℝ) : ℝ := g s - gShift t s

/-- Mixed difference of `lossFn t` on `[a, b] × [c', d]`. -/
def lossDiff (t a b c' d : ℝ) : ℝ :=
  lossFn t (d - a) - lossFn t (d - b) - lossFn t (c' - a) + lossFn t (c' - b)

/-- Atomic spacing mass `T(u, s) = ∑_{x_p ∈ (u, u+s)} d_p` (lines 5652–5663). -/
def spacingMass {h : ℕ} (x d : Fin h → ℝ) (u s : ℝ) : ℝ :=
  ∑ p : Fin h, if u < x p ∧ x p < u + s then d p else 0

lemma lossFn_bounds {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    -t ≤ lossFn t s ∧ lossFn t s ≤ -(s * t / (s + t)) := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp [lossFn, gShift]; linarith
  have hst : 0 < s + t := by linarith
  have hrew : lossFn t s = s * Real.log (s / (s + t)) := by
    simp only [lossFn, g, gShift, Real.log_div hs'.ne' hst.ne']; ring
  constructor
  · have hlog : Real.log ((s + t) / s) ≤ (s + t) / s - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hst hs')
    have hinv : Real.log (s / (s + t)) = -Real.log ((s + t) / s) := by
      rw [← Real.log_inv, inv_div]
    rw [hrew, hinv]
    have hmul : s * Real.log ((s + t) / s) ≤ s * ((s + t) / s - 1) :=
      mul_le_mul_of_nonneg_left hlog hs'.le
    have hsimp : s * ((s + t) / s - 1) = t := by field_simp [hs'.ne']; ring
    linarith
  · have hlog : Real.log (s / (s + t)) ≤ s / (s + t) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hs' hst)
    rw [hrew]
    have hmul : s * Real.log (s / (s + t)) ≤ s * (s / (s + t) - 1) :=
      mul_le_mul_of_nonneg_left hlog hs'.le
    have hsimp : s * (s / (s + t) - 1) = -(s * t / (s + t)) := by
      field_simp [hst.ne']; ring
    linarith

lemma hasDerivAt_lossFn {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (lossFn t) (Real.log s - Real.log (s + t) + t / (s + t)) s := by
  have hst : 0 < s + t := by linarith
  have hg' := hasDerivAt_g hs
  have hlin : HasDerivAt (fun x : ℝ => x + t) 1 s := (hasDerivAt_id s).add_const t
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x + t)) (1 / (s + t)) s := by
    simpa using hlin.log hst.ne'
  have hgs : HasDerivAt (fun x : ℝ => x * Real.log (x + t))
      (1 * Real.log (s + t) + s * (1 / (s + t))) s :=
    (hasDerivAt_id s).mul hlog
  have hsub := hg'.sub hgs
  have hval : Real.log s + 1 - (1 * Real.log (s + t) + s * (1 / (s + t))) =
      Real.log s - Real.log (s + t) + t / (s + t) := by
    field_simp [hst.ne']; ring
  rw [hval] at hsub
  exact hsub

lemma hasDerivAt_lossFn_deriv {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (fun x => Real.log x - Real.log (x + t) + t / (x + t))
      (t ^ 2 / (s * (s + t) ^ 2)) s := by
  have hst : 0 < s + t := by linarith
  have h1 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs.ne'
  have hlin : HasDerivAt (fun x : ℝ => x + t) 1 s := (hasDerivAt_id s).add_const t
  have h2 : HasDerivAt (fun x : ℝ => Real.log (x + t)) (s + t)⁻¹ s := by
    simpa using hlin.log hst.ne'
  have h3 : HasDerivAt (fun x : ℝ => t / (x + t)) (-t / (s + t) ^ 2) s := by
    have := (hasDerivAt_const s t).div hlin hst.ne'
    convert this using 1; ring
  have hcomb := (h1.sub h2).add h3
  have hval : s⁻¹ - (s + t)⁻¹ + -t / (s + t) ^ 2 = t ^ 2 / (s * (s + t) ^ 2) := by
    field_simp [hs.ne', hst.ne']; ring
  rw [hval] at hcomb
  exact hcomb

lemma lossFn_antitone {t : ℝ} (ht : 0 < t) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    lossFn t v ≤ lossFn t u := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  have hcont : ContinuousOn (lossFn t) (Icc u v) := by
    apply continuous_g.continuousOn.sub
    apply continuousOn_id.mul
    intro x hx
    have hne : x + t ≠ 0 := by linarith [hu, hx.1]
    exact ((continuousAt_id.add continuousAt_const).log hne).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo u v,
      HasDerivAt (lossFn t) (Real.log x - Real.log (x + t) + t / (x + t)) x := fun x hx =>
    hasDerivAt_lossFn ht (lt_of_le_of_lt hu hx.1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (lossFn t) _ hlt hcont hderiv
  have hξ_pos : 0 < ξ := lt_of_le_of_lt hu hξ.1
  have hξt : 0 < ξ + t := by linarith
  have hneg : Real.log ξ - Real.log (ξ + t) + t / (ξ + t) ≤ 0 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hξ_pos hξt)
    rw [Real.log_div hξ_pos.ne' hξt.ne'] at hlog
    have hsimp : ξ / (ξ + t) - 1 = -(t / (ξ + t)) := by field_simp [hξt.ne']; ring
    linarith
  have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hdiff : lossFn t v - lossFn t u = (Real.log ξ - Real.log (ξ + t) + t / (ξ + t)) * (v - u) := by
    rw [hslope, div_mul_cancel₀ _ hne]
  nlinarith

/-- Key algebraic bound on `lossDiff t 0 a' b' r`: for `0 < t` and `0 ≤ a' ≤ b' ≤ r`,
`lossDiff t 0 a' b' r ≤ t^2 / (b' - a' + t)`. -/
lemma lossDiff_le_sq_div {t a' b' r : ℝ} (ht : 0 < t)
    (ha' : 0 ≤ a') (hab' : a' ≤ b') (hbr : b' ≤ r) :
    lossDiff t 0 a' b' r ≤ t ^ 2 / (b' - a' + t) := by
  simp only [lossDiff, sub_zero]
  have h1 : lossFn t r - lossFn t (r - a') ≤ 0 :=
    sub_nonpos.mpr (lossFn_antitone ht (by linarith) (by linarith))
  have h2 : -t ≤ lossFn t b' := (lossFn_bounds ht (by linarith)).1
  have h3 : lossFn t (b' - a') ≤ -((b' - a') * t / ((b' - a') + t)) :=
    (lossFn_bounds ht (by linarith)).2
  have hden : 0 < b' - a' + t := by linarith
  have halg : t - (b' - a') * t / (b' - a' + t) = t ^ 2 / (b' - a' + t) := by
    field_simp [hden.ne']; ring
  linarith

/-- Double-integral identity for the kernel loss `eq:A7-loss`, including contact `b = c'`:
`∫_a^b ∫_{c'}^d t^2 / ((v - u)(v - u + t)^2) dv du = lossDiff t a b c' d`. -/
theorem doubleIntegral_lossFn {t a b c' d : ℝ} (ht : 0 < t)
    (hab : a ≤ b) (hbc : b ≤ c') (hcd : c' ≤ d) :
    ∫ u in a..b, (∫ v in c'..d, t ^ 2 / ((v - u) * (v - u + t) ^ 2)) = lossDiff t a b c' d := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp [lossDiff]
  let f' : ℝ → ℝ := fun x => Real.log x - Real.log (x + t) + t / (x + t)
  have hinner : ∀ u : ℝ, u < b →
      ∫ v in c'..d, t ^ 2 / ((v - u) * (v - u + t) ^ 2) = f' (d - u) - f' (c' - u) := by
    intro u hub
    have hderiv : ∀ v ∈ uIcc c' d,
        HasDerivAt (fun x => f' (x - u)) (t ^ 2 / ((v - u) * (v - u + t) ^ 2)) v := by
      intro v hv
      rw [uIcc_of_le hcd] at hv
      have hpos : 0 < v - u := by linarith [hv.1, hbc]
      have hd := (hasDerivAt_lossFn_deriv ht hpos).comp v ((hasDerivAt_id v).sub_const u)
      change HasDerivAt (fun x => f' (x - u)) (t ^ 2 / ((v - u) * (v - u + t) ^ 2) * 1) v at hd
      simpa using hd
    have hint : IntervalIntegrable (fun v => t ^ 2 / ((v - u) * (v - u + t) ^ 2)) volume c' d := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hcd]
      intro v hv
      have hpos : 0 < v - u := by linarith [hv.1, hbc]
      have hne : (v - u) * (v - u + t) ^ 2 ≠ 0 :=
        mul_ne_zero hpos.ne' (pow_ne_zero 2 (by linarith))
      exact (continuousAt_const.div
        ((continuousAt_id.sub continuousAt_const).mul
          (((continuousAt_id.sub continuousAt_const).add continuousAt_const).pow 2))
        hne).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hcongr : ∫ u in a..b, (∫ v in c'..d, t ^ 2 / ((v - u) * (v - u + t) ^ 2)) =
      ∫ u in a..b, (f' (d - u) - f' (c' - u)) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ u ∂volume, u ≠ b := by rw [ae_iff]; simp
    filter_upwards [hne] with u hub hu_mem
    rw [uIoc_of_le hab] at hu_mem
    exact hinner u (lt_of_le_of_ne hu_mem.2 hub)
  rw [hcongr]
  let F : ℝ → ℝ := fun u => lossFn t (c' - u) - lossFn t (d - u)
  have hcont_loss : ∀ y : ℝ, b ≤ y → ContinuousOn (fun u => lossFn t (y - u)) (Icc a b) := by
    intro y hy
    apply (continuous_g.comp (continuous_const.sub continuous_id)).continuousOn.sub
    apply (continuous_const.sub continuous_id).continuousOn.mul
    intro u hu
    have hpos : 0 < y - u + t := by linarith [hu.2, hy]
    exact (((continuousAt_const.sub continuousAt_id).add continuousAt_const).log hpos.ne').continuousWithinAt
  have hcont : ContinuousOn F (Icc a b) :=
    (hcont_loss c' hbc).sub (hcont_loss d (le_trans hbc hcd))
  have hderiv : ∀ u ∈ Ioo a b, HasDerivAt F (f' (d - u) - f' (c' - u)) u := by
    intro u hu
    have h1 : 0 < c' - u := by linarith [hu.2, hbc]
    have h2 : 0 < d - u := by linarith [hu.2, hbc, hcd]
    have hd1 : HasDerivAt (fun x => lossFn t (c' - x)) (-f' (c' - u)) u := by
      have hc := (hasDerivAt_lossFn ht h1).comp u ((hasDerivAt_const u c').sub (hasDerivAt_id u))
      change HasDerivAt (fun x => lossFn t (c' - x)) (f' (c' - u) * (0 - 1)) u at hc
      convert hc using 1; ring
    have hd2 : HasDerivAt (fun x => lossFn t (d - x)) (-f' (d - u)) u := by
      have hd := (hasDerivAt_lossFn ht h2).comp u ((hasDerivAt_const u d).sub (hasDerivAt_id u))
      change HasDerivAt (fun x => lossFn t (d - x)) (f' (d - u) * (0 - 1)) u at hd
      convert hd using 1; ring
    convert hd1.sub hd2 using 1; ring
  have hint_f' : ∀ y : ℝ, b ≤ y → IntervalIntegrable (fun u => f' (y - u)) volume a b := by
    intro y hy
    have h1 : IntervalIntegrable (fun u => Real.log (y - u)) volume a b := by
      have h := (intervalIntegral.intervalIntegrable_log' (a := y - b) (b := y - a)).comp_sub_left y
      simpa [sub_sub_cancel] using h.symm
    have h2 : IntervalIntegrable (fun u => Real.log (y - u + t)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      intro u hu
      have hne : y - u + t ≠ 0 := by linarith [hu.2, hy]
      exact (((continuousAt_const.sub continuousAt_id).add continuousAt_const).log hne).continuousWithinAt
    have h3 : IntervalIntegrable (fun u => t / (y - u + t)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      intro u hu
      exact (continuousAt_const.div
        ((continuousAt_const.sub continuousAt_id).add continuousAt_const)
        (by linarith [hu.2, hy] : y - u + t ≠ 0)).continuousWithinAt
    exact (h1.sub h2).add h3
  have hint : IntervalIntegrable (fun u => f' (d - u) - f' (c' - u)) volume a b :=
    (hint_f' d (le_trans hbc hcd)).sub (hint_f' c' hbc)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint]
  simp only [F, lossDiff]
  ring

/-- Closing a gap increases `lossDiff`: if `0 ≤ Δ`, `a ≤ b ≤ c' ≤ d`, and `t > 0`, then
`lossDiff t a b (c' + Δ) (d + Δ) ≤ lossDiff t a b c' d`. -/
lemma lossDiff_gap_mono {t a b c' d Δ : ℝ} (ht : 0 < t)
    (hab : a ≤ b) (hbc : b ≤ c') (hcd : c' ≤ d) (hΔ : 0 ≤ Δ) :
    lossDiff t a b (c' + Δ) (d + Δ) ≤ lossDiff t a b c' d := by
  rw [← doubleIntegral_lossFn ht hab (by linarith) (by linarith),
      ← doubleIntegral_lossFn ht hab hbc hcd]
  -- Shift the inner integral `v ↦ v + Δ` back to `[c', d]`.
  have hshift : ∀ u : ℝ,
      ∫ v in (c' + Δ)..(d + Δ), t ^ 2 / ((v - u) * (v - u + t) ^ 2) =
      ∫ v in c'..d, t ^ 2 / ((v + Δ - u) * (v + Δ - u + t) ^ 2) := fun u =>
    (intervalIntegral.integral_comp_add_right
      (f := fun v => t ^ 2 / ((v - u) * (v - u + t) ^ 2)) Δ (a := c') (b := d)).symm
  simp_rw [hshift]
  have hint_fn : ∀ (u : ℝ), u < b → ∀ δ ≥ 0,
      IntervalIntegrable (fun v => t ^ 2 / ((v + δ - u) * (v + δ - u + t) ^ 2)) volume c' d := by
    intro u hub δ hδ
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcd]
    intro v hv
    have hpos : 0 < v + δ - u := by linarith [hv.1, hbc]
    have hne : (v + δ - u) * (v + δ - u + t) ^ 2 ≠ 0 :=
      mul_ne_zero hpos.ne' (pow_ne_zero 2 (by linarith))
    exact (continuousAt_const.div
      (((continuousAt_id.add continuousAt_const).sub continuousAt_const).mul
        ((((continuousAt_id.add continuousAt_const).sub continuousAt_const).add continuousAt_const).pow 2))
      hne).continuousWithinAt
  have houter_int : ∀ δ ≥ 0,
      IntervalIntegrable (fun u => ∫ v in c'..d, t ^ 2 / ((v + δ - u) * (v + δ - u + t) ^ 2))
        volume a b := by
    intro δ hδ
    let f' : ℝ → ℝ := fun x => Real.log x - Real.log (x + t) + t / (x + t)
    have hcongr : EqOn (fun u => ∫ v in c'..d, t ^ 2 / ((v + δ - u) * (v + δ - u + t) ^ 2))
        (fun u => f' (d + δ - u) - f' (c' + δ - u)) (Ioo a b) := by
      intro u hu
      dsimp only
      rw [intervalIntegral.integral_comp_add_right
        (f := fun v => t ^ 2 / ((v - u) * (v - u + t) ^ 2)) δ (a := c') (b := d)]
      have hderiv : ∀ v ∈ uIcc (c' + δ) (d + δ),
          HasDerivAt (fun x => f' (x - u)) (t ^ 2 / ((v - u) * (v - u + t) ^ 2)) v := by
        intro v hv
        rw [uIcc_of_le (by linarith)] at hv
        have hpos : 0 < v - u := by linarith [hv.1, hu.2, hbc]
        have hd := (hasDerivAt_lossFn_deriv ht hpos).comp v ((hasDerivAt_id v).sub_const u)
        change HasDerivAt (fun x => f' (x - u)) (t ^ 2 / ((v - u) * (v - u + t) ^ 2) * 1) v at hd
        simpa using hd
      have hint : IntervalIntegrable (fun v => t ^ 2 / ((v - u) * (v - u + t) ^ 2))
          volume (c' + δ) (d + δ) := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (by linarith)]
        intro v hv
        have hpos : 0 < v - u := by linarith [hv.1, hu.2, hbc]
        exact (continuousAt_const.div
          ((continuousAt_id.sub continuousAt_const).mul
            (((continuousAt_id.sub continuousAt_const).add continuousAt_const).pow 2))
          (mul_ne_zero hpos.ne' (pow_ne_zero 2 (by change v - u + t ≠ 0; linarith)))).continuousWithinAt
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hint_f' : ∀ y : ℝ, b ≤ y → IntervalIntegrable (fun u => f' (y - u)) volume a b := by
      intro y hy
      have h1 : IntervalIntegrable (fun u => Real.log (y - u)) volume a b := by
        have h := (intervalIntegral.intervalIntegrable_log' (a := y - b) (b := y - a)).comp_sub_left y
        simpa [sub_sub_cancel] using h.symm
      have h2 : IntervalIntegrable (fun u => Real.log (y - u + t)) volume a b := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; intro u hu
        have hne : y - u + t ≠ 0 := by linarith [hu.2, hy]
        exact (((continuousAt_const.sub continuousAt_id).add continuousAt_const).log hne).continuousWithinAt
      have h3 : IntervalIntegrable (fun u => t / (y - u + t)) volume a b := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; intro u hu
        exact (continuousAt_const.div
          ((continuousAt_const.sub continuousAt_id).add continuousAt_const)
          (by linarith [hu.2, hy] : y - u + t ≠ 0)).continuousWithinAt
      exact (h1.sub h2).add h3
    refine ((hint_f' (d + δ) (by linarith)).sub (hint_f' (c' + δ) (by linarith))).congr_ae ?_
    have hne : ∀ᵐ u ∂volume.restrict (uIoc a b), u ≠ b := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬ u ≠ b} = 0)] with u hu _; exact hu
    filter_upwards [hne, ae_restrict_mem measurableSet_uIoc] with u hub hu_mem
    rw [uIoc_of_le hab] at hu_mem
    exact (hcongr ⟨hu_mem.1, lt_of_le_of_ne hu_mem.2 hub⟩).symm
  apply intervalIntegral.integral_mono_ae_restrict hab (houter_int Δ hΔ)
    (by simpa using houter_int 0 le_rfl)
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  have hne : ∀ᵐ u ∂volume, u ≠ b := by rw [ae_iff]; simp
  filter_upwards [hne] with u hub hu_mem
  have hub_lt : u < b := lt_of_le_of_ne hu_mem.2 hub
  apply intervalIntegral.integral_mono_on hcd (hint_fn u hub_lt Δ hΔ)
    (by simpa using hint_fn u hub_lt 0 le_rfl)
  intro v hv
  have hpos : 0 < v - u := by linarith [hv.1, hbc]
  apply div_le_div_of_nonneg_left (sq_nonneg t)
    (mul_pos hpos (sq_pos_of_pos (by linarith)))
  have h1 : v - u ≤ v + Δ - u := by linarith
  have h2 : (v - u + t) ^ 2 ≤ (v + Δ - u + t) ^ 2 := by nlinarith
  nlinarith

/-- Monotonicity of `lossDiff` in the shift parameter: `0 < D ≤ t` implies
`lossDiff t a b c' d / t^2 ≤ lossDiff D a b c' d / D^2`. -/
lemma lossDiff_div_sq_antitone {D t a b c' d : ℝ} (hD : 0 < D) (hDt : D ≤ t)
    (hab : a ≤ b) (hbc : b ≤ c') (hcd : c' ≤ d) :
    lossDiff t a b c' d / t ^ 2 ≤ lossDiff D a b c' d / D ^ 2 := by
  have ht : 0 < t := lt_of_lt_of_le hD hDt
  rw [← doubleIntegral_lossFn ht hab hbc hcd, ← doubleIntegral_lossFn hD hab hbc hcd]
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_div]
  simp_rw [← intervalIntegral.integral_div]
  have hsimp : ∀ r > 0, ∀ u v : ℝ,
      r ^ 2 / ((v - u) * (v - u + r) ^ 2) / r ^ 2 = ((v - u) * (v - u + r) ^ 2)⁻¹ :=
    fun r hr u v => by
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
      field_simp [hr2]
  simp_rw [hsimp t ht, hsimp D hD]
  have hint_r : ∀ r > 0, IntervalIntegrable
      (fun u => ∫ v in c'..d, ((v - u) * (v - u + r) ^ 2)⁻¹) volume a b := by
    intro r hr
    have hmul : (fun u => ∫ v in c'..d, ((v - u) * (v - u + r) ^ 2)⁻¹) =
        fun u => (r ^ 2)⁻¹ * ∫ v in c'..d, r ^ 2 / ((v - u) * (v - u + r) ^ 2) := by
      ext u; rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro v _
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
      field_simp [hr2]
    rw [hmul]
    apply IntervalIntegrable.const_mul
    let f' : ℝ → ℝ := fun x => Real.log x - Real.log (x + r) + r / (x + r)
    have hint_f' : ∀ y : ℝ, b ≤ y → IntervalIntegrable (fun u => f' (y - u)) volume a b := by
      intro y hy
      have h1 : IntervalIntegrable (fun u => Real.log (y - u)) volume a b := by
        have h := (intervalIntegral.intervalIntegrable_log' (a := y - b) (b := y - a)).comp_sub_left y
        simpa [sub_sub_cancel] using h.symm
      have h2 : IntervalIntegrable (fun u => Real.log (y - u + r)) volume a b := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; intro u hu
        have hne : y - u + r ≠ 0 := by linarith [hu.2, hy]
        exact (((continuousAt_const.sub continuousAt_id).add continuousAt_const).log hne).continuousWithinAt
      have h3 : IntervalIntegrable (fun u => r / (y - u + r)) volume a b := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; intro u hu
        exact (continuousAt_const.div
          ((continuousAt_const.sub continuousAt_id).add continuousAt_const)
          (by linarith [hu.2, hy] : y - u + r ≠ 0)).continuousWithinAt
      exact (h1.sub h2).add h3
    refine ((hint_f' d (le_trans hbc hcd)).sub (hint_f' c' hbc)).congr_ae ?_
    have hne : ∀ᵐ u ∂volume.restrict (uIoc a b), u ≠ b := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬ u ≠ b} = 0)] with u hu _; exact hu
    filter_upwards [hne, ae_restrict_mem measurableSet_uIoc] with u hub hu_mem
    rw [uIoc_of_le hab] at hu_mem
    have hub_lt : u < b := lt_of_le_of_ne hu_mem.2 hub
    symm
    have hderiv : ∀ v ∈ uIcc c' d,
        HasDerivAt (fun x => f' (x - u)) (r ^ 2 / ((v - u) * (v - u + r) ^ 2)) v := by
      intro v hv; rw [uIcc_of_le hcd] at hv
      have hd := (hasDerivAt_lossFn_deriv hr (by change 0 < v - u; linarith [hv.1, hbc])).comp v
        ((hasDerivAt_id v).sub_const u)
      change HasDerivAt (fun x => f' (x - u)) (r ^ 2 / ((v - u) * (v - u + r) ^ 2) * 1) v at hd
      simpa using hd
    have hint : IntervalIntegrable (fun v => r ^ 2 / ((v - u) * (v - u + r) ^ 2)) volume c' d := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hcd]; intro v hv
      have hpos : 0 < v - u := by linarith [hv.1, hbc]
      exact (continuousAt_const.div
        ((continuousAt_id.sub continuousAt_const).mul
          (((continuousAt_id.sub continuousAt_const).add continuousAt_const).pow 2))
        (mul_ne_zero hpos.ne' (pow_ne_zero 2 (by change v - u + r ≠ 0; linarith)))).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  apply intervalIntegral.integral_mono_ae_restrict hab (hint_r t ht) (hint_r D hD)
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  have hne : ∀ᵐ u ∂volume, u ≠ b := by rw [ae_iff]; simp
  filter_upwards [hne] with u hub hu_mem
  have hub_lt : u < b := lt_of_le_of_ne hu_mem.2 hub
  have hint_v : ∀ r > 0, IntervalIntegrable (fun v => ((v - u) * (v - u + r) ^ 2)⁻¹) volume c' d := by
    intro r hr; apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hcd]; intro v hv
    have hpos : 0 < v - u := by linarith [hv.1, hbc]
    exact ((continuousAt_id.sub continuousAt_const).mul
      (((continuousAt_id.sub continuousAt_const).add continuousAt_const).pow 2)
      |>.inv₀ (mul_ne_zero hpos.ne' (pow_ne_zero 2 (by change v - u + r ≠ 0; linarith)))).continuousWithinAt
  apply intervalIntegral.integral_mono_on hcd (hint_v t ht) (hint_v D hD)
  intro v hv
  have hpos : 0 < v - u := by linarith [hv.1, hbc]
  apply inv_anti₀ (mul_pos hpos (sq_pos_of_pos (by linarith)))
  have hsq : (v - u + D) ^ 2 ≤ (v - u + t) ^ 2 := by nlinarith
  nlinarith

/-- On contiguous intervals `[L_i, R_i]` and `[L_j, R_j]` (`i < j`), the atomic spacing mass
`T(u, v - u)` equals `∑_{i ≤ p < j} d_p` for all `u ∈ (L_i, R_i)` and `v ∈ (L_j, R_j)`. -/
lemma spacingMass_eq_shift_sub (W : WeakBands k) (d : Fin (k - 1) → ℝ)
    {i j : Fin k} (hij : i < j) {u v : ℝ}
    (hu : W.contLeft i < u ∧ u < W.contRight i)
    (hv : W.contLeft j < v ∧ v < W.contRight j) :
    spacingMass W.boundaryPts d u (v - u) = WeakBands.shiftSum d j - WeakBands.shiftSum d i := by
  rw [WeakBands.shiftSum_sub hij.le]
  dsimp only [spacingMass]
  apply Finset.sum_congr rfl; intro p _
  have hiff : (u < W.boundaryPts p ∧ W.boundaryPts p < u + (v - u)) ↔ (i.val ≤ p.val ∧ p.val < j.val) := by
    rw [add_sub_cancel]
    dsimp only [WeakBands.boundaryPts]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra hlt; push Not at hlt
        have hle : W.contRight ⟨p.val, by omega⟩ ≤ W.contLeft i := by
          have hp1 : p.val + 1 < k := by omega
          rw [← W.contLeft_succ_eq_contRight hp1]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun ℓ hℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_lt_of_le (Finset.mem_filter.mp hℓ).2 (Nat.succ_le_of_lt hlt)⟩)
            (fun ℓ _ _ => (W.width_pos ℓ).le)
        linarith
      · by_contra hge; push Not at hge
        have hle : W.contRight j ≤ W.contRight ⟨p.val, by omega⟩ := W.contRight_mono hge
        linarith
    · rintro ⟨h1, h2⟩
      constructor
      · have hle : W.contRight i ≤ W.contRight ⟨p.val, by omega⟩ := W.contRight_mono h1
        linarith
      · have hp1 : p.val + 1 < k := by omega
        have hle : W.contRight ⟨p.val, by omega⟩ ≤ W.contLeft j := by
          rw [← W.contLeft_succ_eq_contRight hp1]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun ℓ hℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_lt_of_le (Finset.mem_filter.mp hℓ).2 (Nat.succ_le_of_lt h2)⟩)
            (fun ℓ _ _ => (W.width_pos ℓ).le)
        linarith
  simp only [hiff]

/-- Total logarithmic loss bound (lines 5651–5718):
`2 (P₀ - P(L, U)) ≤ ∑_{p : Fin (k-1)} d_p B_p(d)`. -/
lemma total_log_loss_le (W : WeakBands k) (s : ℕ)
    (d : Fin (k - 1) → ℝ) (hd : ∀ p, 0 < d p) :
    2 * (targetP0 W.a W.b -
      factorLogSum s W.a W.b ((W.spaced d hd).matL s) ((W.spaced d hd).matU s)) ≤
      ∑ p : Fin (k - 1), d p * balFactor W.boundaryPts d p := by
  rcases Nat.eq_zero_or_pos (k - 1) with hk1 | hk1
  · -- `k ≤ 1`: no pairs `i < j`, both sides are `0`!
    have hdiff : 2 * (targetP0 W.a W.b -
        factorLogSum s W.a W.b ((W.spaced d hd).matL s) ((W.spaced d hd).matU s)) = 0 := by
      rw [mul_sub, (W.spaced d hd).two_mul_factorLogSum_eq s W.a W.b,
          (W.spaced d hd).pivot_log_sum_general W.a W.b]
      simp only [targetP0, WeakBands.spaced, intervalWidth, g]
      have hno_pair : ∀ i j : Fin k, ¬ i < j := fun i j hij => by
        have := i.isLt; have := j.isLt; have : i.val < j.val := hij; omega
      have h0a : (∑ i : Fin k, ∑ j : Fin k, if i < j then endpointDiff (W.a i) (W.b i) (W.a j) (W.b j) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _; simp [hno_pair i j]
      have h0b : (∑ i : Fin k, ∑ j : Fin k, if i < j then
          (W.b j - W.a i) * Real.log (W.b j + WeakBands.shiftSum d j - (W.a i + WeakBands.shiftSum d i)) -
          (W.b j - W.b i) * Real.log (W.b j + WeakBands.shiftSum d j - (W.b i + WeakBands.shiftSum d i)) -
          (W.a j - W.a i) * Real.log (W.a j + WeakBands.shiftSum d j - (W.a i + WeakBands.shiftSum d i)) +
          (W.a j - W.b i) * Real.log (W.a j + WeakBands.shiftSum d j - (W.b i + WeakBands.shiftSum d i)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _; simp [hno_pair i j]
      rw [h0a, h0b]
      have hw : ∀ i : Fin k, W.b i + WeakBands.shiftSum d i - (W.a i + WeakBands.shiftSum d i) = W.b i - W.a i :=
        fun i => by ring
      simp_rw [hw]; ring
    rw [hdiff]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hd p).le (by linarith [balFactor_ge_one W.boundaryPts hd p])
  have hk_pos : 0 < k := by omega
  -- Step 1: Express `2(P₀ - P(L, U))` as `∑_{i < j} lossDiff t_{ij} (W.a i) (W.b i) (W.a j) (W.b j)`.
  have hloss_eq : 2 * (targetP0 W.a W.b -
      factorLogSum s W.a W.b ((W.spaced d hd).matL s) ((W.spaced d hd).matU s)) =
      ∑ i : Fin k, ∑ j : Fin k,
        if i < j then lossDiff (WeakBands.shiftSum d j - WeakBands.shiftSum d i) (W.a i) (W.b i) (W.a j) (W.b j)
        else 0 := by
    rw [mul_sub, (W.spaced d hd).two_mul_factorLogSum_eq s W.a W.b,
        (W.spaced d hd).pivot_log_sum_general W.a W.b]
    simp only [targetP0, WeakBands.spaced, intervalWidth]
    have hw : ∀ i : Fin k, W.b i + WeakBands.shiftSum d i - (W.a i + WeakBands.shiftSum d i) = W.b i - W.a i :=
      fun i => by ring
    simp_rw [hw]
    have hcancel : ∀ X Y Z : ℝ, 2 * ((1 / 2) * X + (1 / 2) * Y) - (X + Z) = Y - Z :=
      fun _ _ _ => by ring
    rw [show (∑ i : Fin k, (W.b i - W.a i) * Real.log (W.b i - W.a i)) =
        ∑ i : Fin k, g (W.b i - W.a i) by rfl]
    rw [hcancel, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    split_ifs
    · simp only [endpointDiff, lossDiff, lossFn, gShift]
      have h1 : W.b j + WeakBands.shiftSum d j - (W.a i + WeakBands.shiftSum d i) =
          W.b j - W.a i + (WeakBands.shiftSum d j - WeakBands.shiftSum d i) := by ring
      have h2 : W.b j + WeakBands.shiftSum d j - (W.b i + WeakBands.shiftSum d i) =
          W.b j - W.b i + (WeakBands.shiftSum d j - WeakBands.shiftSum d i) := by ring
      have h3 : W.a j + WeakBands.shiftSum d j - (W.a i + WeakBands.shiftSum d i) =
          W.a j - W.a i + (WeakBands.shiftSum d j - WeakBands.shiftSum d i) := by ring
      have h4 : W.a j + WeakBands.shiftSum d j - (W.b i + WeakBands.shiftSum d i) =
          W.a j - W.b i + (WeakBands.shiftSum d j - WeakBands.shiftSum d i) := by ring
      rw [h1, h2, h3, h4]; ring
    · ring
  rw [hloss_eq]
  -- Step 2: Close original gaps: `lossDiff t (W.a i) (W.b i) (W.a j) (W.b j) ≤ lossDiff t L_i R_i L_j R_j`.
  have hclose : ∀ i j : Fin k, i < j →
      let t := WeakBands.shiftSum d j - WeakBands.shiftSum d i
      lossDiff t (W.a i) (W.b i) (W.a j) (W.b j) ≤
        lossDiff t (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) := by
    intro i j hij t
    have ht : 0 < t := by
      dsimp only [t]; rw [WeakBands.shiftSum_sub hij.le]
      let pi : Fin (k - 1) := ⟨i.val, by have := j.isLt; have : i.val < j.val := hij; omega⟩
      have hpos : (if i.val ≤ pi.val ∧ pi.val < j.val then d pi else 0) = d pi := by
        have : i.val < j.val := hij; simp [pi, this]
      exact lt_of_lt_of_le (hd pi) (hpos ▸ Finset.single_le_sum
        (f := fun p : Fin (k - 1) => if i.val ≤ p.val ∧ p.val < j.val then d p else 0)
        (fun p _ => by split_ifs; exact (hd p).le; exact le_rfl) (Finset.mem_univ pi))
    -- Translation invariance: shift `[W.a i, W.b i]` to `[L_i, R_i]` by subtracting `W.a i - L_i`.
    let Δ : ℝ := (W.a j - W.b i) - (W.contLeft j - W.contRight i)
    have hΔ : 0 ≤ Δ := sub_nonneg.mpr (W.cont_gap_le hij)
    have htrans : lossDiff t (W.a i) (W.b i) (W.a j) (W.b j) =
        lossDiff t (W.contLeft i) (W.contRight i) (W.contLeft j + Δ) (W.contRight j + Δ) := by
      have hi_w : W.contRight i - W.contLeft i = W.b i - W.a i := by
        rw [W.contRight_eq_contLeft_add]; simp [intervalWidth]
      have hj_w : W.contRight j - W.contLeft j = W.b j - W.a j := by
        rw [W.contRight_eq_contLeft_add]; simp [intervalWidth]
      simp only [lossDiff, Δ]
      have h1 : W.contRight j + (W.a j - W.b i - (W.contLeft j - W.contRight i)) - W.contLeft i =
          W.b j - W.a i := by linarith
      have h2 : W.contRight j + (W.a j - W.b i - (W.contLeft j - W.contRight i)) - W.contRight i =
          W.b j - W.b i := by linarith
      have h3 : W.contLeft j + (W.a j - W.b i - (W.contLeft j - W.contRight i)) - W.contLeft i =
          W.a j - W.a i := by linarith
      have h4 : W.contLeft j + (W.a j - W.b i - (W.contLeft j - W.contRight i)) - W.contRight i =
          W.a j - W.b i := by linarith
      rw [h1, h2, h3, h4]
    rw [htrans]
    have hLiRi : W.contLeft i ≤ W.contRight i := by
      rw [W.contRight_eq_contLeft_add]; linarith [W.width_pos i]
    have hRiLj : W.contRight i ≤ W.contLeft j := by
      have hi1 : i.val + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.isLt
      rw [← W.contLeft_succ_eq_contRight hi1]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun ℓ hℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (Finset.mem_filter.mp hℓ).2 (Nat.succ_le_of_lt hij)⟩)
        (fun ℓ _ _ => (W.width_pos ℓ).le)
    have hLjRj : W.contLeft j ≤ W.contRight j := by
      rw [W.contRight_eq_contLeft_add]; linarith [W.width_pos j]
    exact lossDiff_gap_mono ht hLiRi hRiLj hLjRj hΔ
  -- Step 3: Expand `t_{ij}^2 = (∑_{i ≤ p < j} d_p)^2` and bound each `(p, q)` term using `D_{pq} ≤ t_{ij}`!
  have hexpand : ∀ i j : Fin k, i < j →
      lossDiff (WeakBands.shiftSum d j - WeakBands.shiftSum d i)
        (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) ≤
      ∑ p : Fin (k - 1), ∑ q : Fin (k - 1),
        if (i.val ≤ p.val ∧ p.val < j.val) ∧ (i.val ≤ q.val ∧ q.val < j.val) then
          d p * d q * (lossDiff (intervalMass d p q)
            (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) /
            (intervalMass d p q) ^ 2)
        else 0 := by
    intro i j hij
    set t := WeakBands.shiftSum d j - WeakBands.shiftSum d i
    have ht_eq : t = ∑ p : Fin (k - 1), if i.val ≤ p.val ∧ p.val < j.val then d p else 0 :=
      WeakBands.shiftSum_sub hij.le
    have ht_pos : 0 < t := by
      rw [ht_eq]
      let pi : Fin (k - 1) := ⟨i.val, by have := j.isLt; have : i.val < j.val := hij; omega⟩
      have hpos : (if i.val ≤ pi.val ∧ pi.val < j.val then d pi else 0) = d pi := by
        have : i.val < j.val := hij; simp [pi, this]
      exact lt_of_lt_of_le (hd pi) (hpos ▸ Finset.single_le_sum
        (f := fun p : Fin (k - 1) => if i.val ≤ p.val ∧ p.val < j.val then d p else 0)
        (fun p _ => by split_ifs; exact (hd p).le; exact le_rfl) (Finset.mem_univ pi))
    have ht_sq : t ^ 2 = ∑ p : Fin (k - 1), ∑ q : Fin (k - 1),
        if (i.val ≤ p.val ∧ p.val < j.val) ∧ (i.val ≤ q.val ∧ q.val < j.val) then d p * d q else 0 := by
      rw [sq, ht_eq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      by_cases hp : i.val ≤ p.val ∧ p.val < j.val <;>
        by_cases hq : i.val ≤ q.val ∧ q.val < j.val <;>
        simp [hp, hq]
    have hLiRi : W.contLeft i ≤ W.contRight i := by
      rw [W.contRight_eq_contLeft_add]; linarith [W.width_pos i]
    have hRiLj : W.contRight i ≤ W.contLeft j := by
      have hi1 : i.val + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.isLt
      rw [← W.contLeft_succ_eq_contRight hi1]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun ℓ hℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (Finset.mem_filter.mp hℓ).2 (Nat.succ_le_of_lt hij)⟩)
        (fun ℓ _ _ => (W.width_pos ℓ).le)
    have hLjRj : W.contLeft j ≤ W.contRight j := by
      rw [W.contRight_eq_contLeft_add]; linarith [W.width_pos j]
    have hlhs : lossDiff t (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) =
        ∑ p : Fin (k - 1), ∑ q : Fin (k - 1),
          if (i.val ≤ p.val ∧ p.val < j.val) ∧ (i.val ≤ q.val ∧ q.val < j.val) then
            d p * d q * (lossDiff t (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) / t ^ 2)
          else 0 := by
      calc lossDiff t (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j)
          = t ^ 2 * (lossDiff t (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) / t ^ 2) := by
            field_simp [ht_pos.ne']
        _ = (∑ p : Fin (k - 1), ∑ q : Fin (k - 1),
              if (i.val ≤ p.val ∧ p.val < j.val) ∧ (i.val ≤ q.val ∧ q.val < j.val) then d p * d q else 0) *
              (lossDiff t (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) / t ^ 2) := by
            rw [ht_sq]
        _ = ∑ p : Fin (k - 1), ∑ q : Fin (k - 1),
              if (i.val ≤ p.val ∧ p.val < j.val) ∧ (i.val ≤ q.val ∧ q.val < j.val) then
                d p * d q * (lossDiff t (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) / t ^ 2)
              else 0 := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro q _
            split_ifs <;> ring
    rw [hlhs]
    apply Finset.sum_le_sum; intro p _
    apply Finset.sum_le_sum; intro q _
    split_ifs with hcond
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hd p).le (hd q).le)
      have hD_pos : 0 < intervalMass d p q := lt_of_lt_of_le (hd q) (intervalMass_ge_right hd p q)
      have hD_le_t : intervalMass d p q ≤ t := by
        rw [ht_eq]
        apply Finset.sum_le_sum; intro ℓ _
        by_cases hℓ : min p q ≤ ℓ ∧ ℓ ≤ max p q
        · have hℓ' : i.val ≤ ℓ.val ∧ ℓ.val < j.val := by
            rcases le_total p q with hpq | hqp
            · have h1 : p.val ≤ ℓ.val := by simpa [min_eq_left hpq] using hℓ.1
              have h2 : ℓ.val ≤ q.val := by simpa [max_eq_right hpq] using hℓ.2
              omega
            · have h1 : q.val ≤ ℓ.val := by simpa [min_eq_right hqp] using hℓ.1
              have h2 : ℓ.val ≤ p.val := by simpa [max_eq_left hqp] using hℓ.2
              omega
          simp [hℓ, hℓ']
        · simp only [hℓ, ↓reduceIte]
          split_ifs; exact (hd ℓ).le; exact le_rfl
      exact lossDiff_div_sq_antitone hD_pos hD_le_t hLiRi hRiLj hLjRj
    · exact le_rfl
  -- Step 4: Swap sums `(i, j)` with `(p, q)` and telescope `lossDiff` on `[0, x_{min}] × [x_{max}, r]`!
  have htele_pq : ∀ p q : Fin (k - 1),
      (∑ i : Fin k, ∑ j : Fin k,
        if i < j ∧ (i.val ≤ p.val ∧ p.val < j.val) ∧ (i.val ≤ q.val ∧ q.val < j.val) then
          lossDiff (intervalMass d p q) (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j)
        else 0) =
      lossDiff (intervalMass d p q) 0 (W.boundaryPts (min p q)) (W.boundaryPts (max p q)) W.totalWidth := by
    intro p q
    set D := intervalMass d p q
    let aIdx : ℕ := (min p q).val
    let bIdx : ℕ := (max p q).val
    have haIdx : aIdx < k := by have := (min p q).isLt; omega
    have hbIdx : bIdx + 1 < k := by have := (max p q).isLt; omega
    -- Simplify the condition: `i.val ≤ aIdx ∧ bIdx + 1 ≤ j.val` (automatically implies `i < j`!).
    have hcond_eq : ∀ i j : Fin k,
        (i < j ∧ (i.val ≤ p.val ∧ p.val < j.val) ∧ (i.val ≤ q.val ∧ q.val < j.val)) ↔
        (i.val ≤ aIdx ∧ bIdx + 1 ≤ j.val) := fun i j => by
      change (i.val < j.val ∧ (i.val ≤ p.val ∧ p.val < j.val) ∧ (i.val ≤ q.val ∧ q.val < j.val)) ↔
        (i.val ≤ (min p q).val ∧ (max p q).val + 1 ≤ j.val)
      rcases le_total p q with hpq | hqp
      · have hmin : (min p q).val = p.val := congrArg Fin.val (min_eq_left hpq)
        have hmax : (max p q).val = q.val := congrArg Fin.val (max_eq_right hpq)
        have : p.val ≤ q.val := hpq
        omega
      · have hmin : (min p q).val = q.val := congrArg Fin.val (min_eq_right hqp)
        have hmax : (max p q).val = p.val := congrArg Fin.val (max_eq_left hqp)
        have : q.val ≤ p.val := hqp
        omega
    simp_rw [hcond_eq]
    -- Use a clean total function `E_R : ℕ → ℝ` so we don't need dependent proofs inside `Ico`.
    let E_R : ℕ → ℝ := fun n =>
      if hn : n < k then W.contLeft ⟨n, hn⟩ else W.totalWidth
    have hE_zero : E_R 0 = 0 := by simp [E_R, hk_pos, W.contLeft_zero hk_pos]
    have hE_k : E_R k = W.totalWidth := by simp [E_R]
    have hE_left : ∀ j : Fin k, E_R j.val = W.contLeft j := fun j => by simp [E_R, j.isLt]
    have hE_right : ∀ j : Fin k, E_R (j.val + 1) = W.contRight j := fun j => by
      by_cases h : j.val + 1 < k
      · simp only [E_R, h, ↓reduceDIte]
        exact W.contLeft_succ_eq_contRight h
      · have hjlast : j = ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩ := by
          ext; dsimp only; have := j.isLt; omega
        rw [show E_R (j.val + 1) = W.totalWidth by simp [E_R, h], hjlast, W.contRight_last hk_pos]
    have hE_bdr : ∀ r : Fin (k - 1), E_R (r.val + 1) = W.boundaryPts r := fun r => by
      have hr : r.val < k := by omega
      simpa [WeakBands.boundaryPts] using hE_right ⟨r.val, hr⟩
    -- Telescope inner sum over `j` (`bIdx + 1 ≤ j.val < k`) first!
    have hinner_j : ∀ (u w : ℝ),
        (∑ j : Fin k, if bIdx + 1 ≤ j.val then lossDiff D u w (W.contLeft j) (W.contRight j) else 0) =
        lossDiff D u w (W.boundaryPts (max p q)) W.totalWidth := by
      intro u w
      rw [← Finset.sum_filter]
      have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin k => bIdx + 1 ≤ j.val),
            lossDiff D u w (W.contLeft j) (W.contRight j)) =
          ∑ n ∈ Finset.Ico (bIdx + 1) k,
            ((lossFn D (E_R (n + 1) - u) - lossFn D (E_R (n + 1) - w)) -
             (lossFn D (E_R n - u) - lossFn D (E_R n - w))) := by
        refine Finset.sum_nbij (fun j : Fin k => j.val) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
        · intro j₁ _ j₂ _ heq; exact Fin.ext heq
        · intro n hn
          rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
          exact ⟨⟨n, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
        · intro j _
          rw [← hE_left j, ← hE_right j]
          simp only [lossDiff]; ring
      rw [h1, Finset.sum_Ico_sub (f := fun n => lossFn D (E_R n - u) - lossFn D (E_R n - w)) hbIdx.le,
          hE_k, hE_bdr (max p q)]
      simp only [lossDiff]; ring
    -- Simplify the double sum using `hinner_j`, then telescope outer sum over `i` (`i.val ≤ aIdx`)!
    have hsplit_i : (∑ i : Fin k, ∑ j : Fin k,
          if i.val ≤ aIdx ∧ bIdx + 1 ≤ j.val then
            lossDiff D (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val ≤ aIdx),
          lossDiff D (W.contLeft i) (W.contRight i) (W.boundaryPts (max p q)) W.totalWidth := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i.val ≤ aIdx
      · simp only [hi, true_and, ↓reduceIte]
        exact hinner_j (W.contLeft i) (W.contRight i)
      · simp only [hi, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hsplit_i]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val ≤ aIdx),
          lossDiff D (W.contLeft i) (W.contRight i) (W.boundaryPts (max p q)) W.totalWidth) =
        ∑ n ∈ Finset.Ico 0 (aIdx + 1),
          ((lossFn D (W.boundaryPts (max p q) - E_R (n + 1)) - lossFn D (W.totalWidth - E_R (n + 1))) -
           (lossFn D (W.boundaryPts (max p q) - E_R n) - lossFn D (W.totalWidth - E_R n))) := by
      refine Finset.sum_nbij (fun i : Fin k => i.val) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ heq; exact Fin.ext heq
      · intro n hn
        rcases Finset.mem_Ico.mp hn with ⟨_, h2⟩
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ h2⟩, rfl⟩
      · intro i _
        rw [← hE_left i, ← hE_right i]
        simp only [lossDiff]; ring
    rw [h2, Finset.sum_Ico_sub
        (f := fun n => lossFn D (W.boundaryPts (max p q) - E_R n) - lossFn D (W.totalWidth - E_R n))
        (Nat.zero_le _),
        hE_zero, hE_bdr (min p q)]
    simp only [lossDiff]; ring
  -- Combine Steps 1–4 and apply `lossDiff_le_sq_div`!
  calc ∑ i : Fin k, ∑ j : Fin k,
        (if i < j then lossDiff (WeakBands.shiftSum d j - WeakBands.shiftSum d i) (W.a i) (W.b i) (W.a j) (W.b j)
         else 0)
      ≤ ∑ i : Fin k, ∑ j : Fin k,
        (if i < j then lossDiff (WeakBands.shiftSum d j - WeakBands.shiftSum d i)
          (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) else 0) := by
        apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
        split_ifs with h; exact hclose i j h; exact le_rfl
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, (if i < j then
          ∑ p : Fin (k - 1), ∑ q : Fin (k - 1),
            if (i.val ≤ p.val ∧ p.val < j.val) ∧ (i.val ≤ q.val ∧ q.val < j.val) then
              d p * d q * (lossDiff (intervalMass d p q)
                (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) /
                (intervalMass d p q) ^ 2)
            else 0
        else 0) := by
        apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
        split_ifs with h; exact hexpand i j h; exact le_rfl
    _ = ∑ p : Fin (k - 1), ∑ q : Fin (k - 1),
          d p * d q * (lossDiff (intervalMass d p q) 0 (W.boundaryPts (min p q))
            (W.boundaryPts (max p q)) W.totalWidth / (intervalMass d p q) ^ 2) := by
        let F : Fin k → Fin k → Fin (k - 1) → Fin (k - 1) → ℝ := fun i j p q =>
          if i < j ∧ (i.val ≤ p.val ∧ p.val < j.val) ∧ (i.val ≤ q.val ∧ q.val < j.val) then
            d p * d q * (lossDiff (intervalMass d p q)
              (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) /
              (intervalMass d p q) ^ 2)
          else 0
        have hstep1 : (∑ i : Fin k, ∑ j : Fin k, if i < j then
              ∑ p : Fin (k - 1), ∑ q : Fin (k - 1),
                if (i.val ≤ p.val ∧ p.val < j.val) ∧ (i.val ≤ q.val ∧ q.val < j.val) then
                  d p * d q * (lossDiff (intervalMass d p q)
                    (W.contLeft i) (W.contRight i) (W.contLeft j) (W.contRight j) /
                    (intervalMass d p q) ^ 2)
                else 0 else 0) =
            ∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin (k - 1), ∑ q : Fin (k - 1), F i j p q := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          by_cases h : i < j <;> simp [F, h]
        have hswap4 : (∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin (k - 1), ∑ q : Fin (k - 1), F i j p q) =
            ∑ p : Fin (k - 1), ∑ q : Fin (k - 1), ∑ i : Fin k, ∑ j : Fin k, F i j p q := by
          calc ∑ i : Fin k, ∑ j : Fin k, ∑ p : Fin (k - 1), ∑ q : Fin (k - 1), F i j p q
              = ∑ i : Fin k, ∑ p : Fin (k - 1), ∑ j : Fin k, ∑ q : Fin (k - 1), F i j p q := by
                apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
            _ = ∑ p : Fin (k - 1), ∑ i : Fin k, ∑ j : Fin k, ∑ q : Fin (k - 1), F i j p q :=
                Finset.sum_comm
            _ = ∑ p : Fin (k - 1), ∑ i : Fin k, ∑ q : Fin (k - 1), ∑ j : Fin k, F i j p q := by
                apply Finset.sum_congr rfl; intro p _
                apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
            _ = ∑ p : Fin (k - 1), ∑ q : Fin (k - 1), ∑ i : Fin k, ∑ j : Fin k, F i j p q := by
                apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
        rw [hstep1, hswap4]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        rw [← htele_pq p q, Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        dsimp only [F]
        split_ifs <;> ring
    _ ≤ ∑ p : Fin (k - 1), d p * balFactor W.boundaryPts d p := by
        simp_rw [balFactor, Finset.mul_sum]
        apply Finset.sum_le_sum; intro p _
        apply Finset.sum_le_sum; intro q _
        have hD_pos : 0 < intervalMass d p q := lt_of_lt_of_le (hd q) (intervalMass_ge_right hd p q)
        have ha' : 0 ≤ W.boundaryPts (min p q) := by
          dsimp only [WeakBands.boundaryPts, WeakBands.contRight]
          exact Finset.sum_nonneg fun ℓ _ => (W.width_pos ℓ).le
        have hab' : W.boundaryPts (min p q) ≤ W.boundaryPts (max p q) :=
          W.boundaryPts_mono (min_le_max)
        have hbr : W.boundaryPts (max p q) ≤ W.totalWidth := by
          dsimp only [WeakBands.boundaryPts, WeakBands.contRight, WeakBands.totalWidth]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ℓ _ _ => (W.width_pos ℓ).le)
        have hbd := lossDiff_le_sq_div hD_pos ha' hab' hbr
        have habs : W.boundaryPts (max p q) - W.boundaryPts (min p q) =
            |W.boundaryPts p - W.boundaryPts q| := by
          rcases le_total p q with hpq | hqp
          · rw [min_eq_left hpq, max_eq_right hpq, abs_sub_comm,
                abs_of_nonneg (sub_nonneg.mpr (W.boundaryPts_mono hpq))]
          · rw [min_eq_right hqp, max_eq_left hqp,
                abs_of_nonneg (sub_nonneg.mpr (W.boundaryPts_mono hqp))]
        rw [habs] at hbd
        have hdiv : lossDiff (intervalMass d p q) 0 (W.boundaryPts (min p q))
              (W.boundaryPts (max p q)) W.totalWidth / (intervalMass d p q) ^ 2 ≤
            (spacingDenom W.boundaryPts d p q)⁻¹ := by
          rw [div_le_iff₀ (sq_pos_of_pos hD_pos)]
          simpa [spacingDenom, div_eq_mul_inv, mul_comm] using hbd
        calc d p * d q * (lossDiff (intervalMass d p q) 0 (W.boundaryPts (min p q))
              (W.boundaryPts (max p q)) W.totalWidth / (intervalMass d p q) ^ 2)
            ≤ d p * d q * (spacingDenom W.boundaryPts d p q)⁻¹ :=
              mul_le_mul_of_nonneg_left hdiv (mul_nonneg (hd p).le (hd q).le)
          _ = d p * (d q / spacingDenom W.boundaryPts d p q) := by ring

/-! ### Telescoping Pivots and Lemma `lem:A7-spacing` (Lines 5720–5767) -/

/-- Closing original gaps increases each forward pivot:
`(W.spaced d hd).fwdPivot i ≤ (W.contSpaced d hd).fwdPivot i`. -/
lemma spaced_fwdPivot_le_cont (W : WeakBands k)
    (d : Fin (k - 1) → ℝ) (hd : ∀ p, 0 < d p) (i : Fin k) :
    (W.spaced d hd).fwdPivot i ≤ (W.contSpaced d hd).fwdPivot i := by
  set S := W.spaced d hd
  set C := W.contSpaced d hd
  have hm_eq : ∀ j : Fin k, intervalWidth S.a S.b j = intervalWidth C.a C.b j := fun j => by
    simp only [S, C, WeakBands.spaced, WeakBands.contSpaced, intervalWidth,
      W.contRight_eq_contLeft_add]
    ring
  have h1 : (∏ j ∈ Finset.univ.filter (· < i), (S.b i - S.a j) / (S.b i - S.b j)) ≤
      ∏ j ∈ Finset.univ.filter (· < i), (C.b i - C.a j) / (C.b i - C.b j) := by
    apply prod_le_prod_of_nonneg
    · intro j hj
      have hlt : j < i := (Finset.mem_filter.mp hj).2
      exact div_nonneg (sub_pos.mpr (S.a_lt_b_of_le hlt.le)).le
        (sub_pos.mpr (S.b_strictMono hlt)).le
    · intro j hj
      have hlt : j < i := (Finset.mem_filter.mp hj).2
      have hSb : 0 < S.b i - S.b j := sub_pos.mpr (S.b_strictMono hlt)
      have hCb : 0 < C.b i - C.b j := sub_pos.mpr (C.b_strictMono hlt)
      have hgap : C.b i - C.b j ≤ S.b i - S.b j := by
        have hcg := W.cont_gap_le hlt
        have hwi := W.contRight_eq_contLeft_add i
        simp only [S, C, WeakBands.spaced, WeakBands.contSpaced, intervalWidth] at hwi ⊢
        linarith
      have hrewS : (S.b i - S.a j) / (S.b i - S.b j) = 1 + intervalWidth S.a S.b j / (S.b i - S.b j) := by
        simp only [intervalWidth]; field_simp [hSb.ne']; ring
      have hrewC : (C.b i - C.a j) / (C.b i - C.b j) = 1 + intervalWidth C.a C.b j / (C.b i - C.b j) := by
        simp only [intervalWidth]; field_simp [hCb.ne']; ring
      rw [hrewS, hrewC, hm_eq j]
      have hnn : 0 ≤ intervalWidth C.a C.b j := (C.width_pos j).le
      linarith [div_le_div_of_nonneg_left hnn hCb hgap]
  have h2 : (∏ j ∈ Finset.univ.filter (i < ·), (S.b j - S.b i) / (S.a j - S.b i)) ≤
      ∏ j ∈ Finset.univ.filter (i < ·), (C.b j - C.b i) / (C.a j - C.b i) := by
    apply prod_le_prod_of_nonneg
    · intro j hj
      have hlt : i < j := (Finset.mem_filter.mp hj).2
      exact div_nonneg (sub_pos.mpr (S.b_strictMono hlt)).le
        (sub_pos.mpr (S.hsep i j hlt)).le
    · intro j hj
      have hlt : i < j := (Finset.mem_filter.mp hj).2
      have hSa : 0 < S.a j - S.b i := sub_pos.mpr (S.hsep i j hlt)
      have hCa : 0 < C.a j - C.b i := sub_pos.mpr (C.hsep i j hlt)
      have hgap : C.a j - C.b i ≤ S.a j - S.b i := by
        have hcg := W.cont_gap_le hlt
        simp only [S, C, WeakBands.spaced, WeakBands.contSpaced]
        linarith
      have hrewS : (S.b j - S.b i) / (S.a j - S.b i) = 1 + intervalWidth S.a S.b j / (S.a j - S.b i) := by
        simp only [intervalWidth]; field_simp [hSa.ne']; ring
      have hrewC : (C.b j - C.b i) / (C.a j - C.b i) = 1 + intervalWidth C.a C.b j / (C.a j - C.b i) := by
        simp only [intervalWidth]; field_simp [hCa.ne']; ring
      rw [hrewS, hrewC, hm_eq j]
      have hnn : 0 ≤ intervalWidth C.a C.b j := (C.width_pos j).le
      linarith [div_le_div_of_nonneg_left hnn hCa hgap]
  have hp1_nn : 0 ≤ ∏ j ∈ Finset.univ.filter (· < i), (S.b i - S.a j) / (S.b i - S.b j) :=
    Finset.prod_nonneg fun j hj =>
      div_nonneg (sub_pos.mpr (S.a_lt_b_of_le (Finset.mem_filter.mp hj).2.le)).le
        (sub_pos.mpr (S.b_strictMono (Finset.mem_filter.mp hj).2)).le
  have hp2_nn : 0 ≤ ∏ j ∈ Finset.univ.filter (i < ·), (C.b j - C.b i) / (C.a j - C.b i) :=
    Finset.prod_nonneg fun j hj =>
      div_nonneg (sub_pos.mpr (C.b_strictMono (Finset.mem_filter.mp hj).2)).le
        (sub_pos.mpr (C.hsep i j (Finset.mem_filter.mp hj).2)).le
  simp only [SeparatedBands.fwdPivot, hm_eq i]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (C.width_pos i).le) h2
    (Finset.prod_nonneg fun j hj =>
      div_nonneg (sub_pos.mpr (S.b_strictMono (Finset.mem_filter.mp hj).2)).le
        (sub_pos.mpr (S.hsep i j (Finset.mem_filter.mp hj).2)).le)
    (mul_nonneg (C.width_pos i).le (le_trans hp1_nn h1))

/-- Telescoping bound for non-final pivots `i < k - 1` in the contiguous spaced array
(lines 5721–5738):
`F_i ≤ (z_{k-1}^2 / (4 d_i)) * exp(1 - B_i(d))`. -/
lemma contSpaced_fwdPivot_le (W : WeakBands k) (d : Fin (k - 1) → ℝ) (hd : ∀ p, 0 < d p)
    (i : Fin k) (hi : i.val + 1 < k) :
    let C := W.contSpaced d hd
    let zLast := C.b ⟨k - 1, by omega⟩
    let i' : Fin (k - 1) := ⟨i.val, by omega⟩
    C.fwdPivot i ≤ (zLast ^ 2 / (4 * d i')) * Real.exp (1 - balFactor W.boundaryPts d i') := by
  intro C zLast i'
  have hk_pos : 0 < k := by omega
  let dNat : ℕ → ℝ := fun n => if hn : n < k - 1 then d ⟨n, hn⟩ else 0
  have hdNat_eq : ∀ (n : ℕ) (hn : n < k - 1), dNat n = d ⟨n, hn⟩ := fun n hn => by
    simp [dNat, hn]
  -- Helper: `C.a (n + 1) = C.b n + d n` and `C.a 0 = 0`.
  have hCa_zero : C.a ⟨0, hk_pos⟩ = 0 := by
    simp [C, WeakBands.contSpaced, W.contLeft_zero hk_pos, WeakBands.shiftSum]
  have hCa_succ : ∀ (n : ℕ) (hn : n + 1 < k),
      C.a ⟨n + 1, hn⟩ = C.b ⟨n, Nat.lt_of_succ_lt hn⟩ + d ⟨n, by omega⟩ := by
    intro n hn
    simp only [C, WeakBands.contSpaced, W.contLeft_succ_eq_contRight hn]
    have hsh : WeakBands.shiftSum d ⟨n + 1, hn⟩ - WeakBands.shiftSum d ⟨n, Nat.lt_of_succ_lt hn⟩ =
        d ⟨n, by omega⟩ := by
      rw [WeakBands.shiftSum_sub (show (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k) ≤ ⟨n + 1, hn⟩ by
        change n ≤ n + 1; omega)]
      rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin (k - 1))]
      · simp
      · intro p _ hne
        have hne' : p.val ≠ n := fun h => hne (Fin.ext h)
        have hnot : ¬ (n ≤ p.val ∧ p.val < n + 1) := by omega
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  -- Step 1: First product telescopes:
  have hprod1 : intervalWidth C.a C.b i *
      (∏ j ∈ Finset.univ.filter (· < i), (C.b i - C.a j) / (C.b i - C.b j)) =
      C.b i * ∏ j ∈ Finset.univ.filter (· < i),
        (1 - dNat j.val / (C.b i - C.b j)) := by
    let num : ℕ → ℝ := fun n => if hn : n < k then C.b i - C.a ⟨n, hn⟩ else 1
    let den : ℕ → ℝ := fun n => if hn : n < k then C.b i - C.b ⟨n, hn⟩ else 1
    have hnum_shift : num i.val * (∏ n ∈ Finset.range i.val, num n) =
        num 0 * (∏ n ∈ Finset.range i.val, num (n + 1)) := by
      rw [mul_comm (num i.val), ← Finset.prod_range_succ, Finset.prod_range_succ']
      ring
    have hnum_i : num i.val = intervalWidth C.a C.b i := by
      simp [num, i.isLt, intervalWidth]
    have hnum_0 : num 0 = C.b i := by
      simp [num, hk_pos, hCa_zero]
    have hL_range : (∏ j ∈ Finset.univ.filter (· < i), (C.b i - C.a j) / (C.b i - C.b j)) =
        (∏ n ∈ Finset.range i.val, num n) / (∏ n ∈ Finset.range i.val, den n) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_nbij (fun j : Fin k => j.val) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ heq; exact Fin.ext heq
      · intro n hn
        have hn' : n < i.val := Finset.mem_range.mp hn
        exact ⟨⟨n, lt_trans hn' i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
      · intro j _; simp [num, den, j.isLt]
    have hR_range : (∏ j ∈ Finset.univ.filter (· < i), (1 - dNat j.val / (C.b i - C.b j))) =
        (∏ n ∈ Finset.range i.val, num (n + 1)) / (∏ n ∈ Finset.range i.val, den n) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_nbij (fun j : Fin k => j.val) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ heq; exact Fin.ext heq
      · intro n hn
        have hn' : n < i.val := Finset.mem_range.mp hn
        exact ⟨⟨n, lt_trans hn' i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
      · intro j hj
        have hjlt : j < i := (Finset.mem_filter.mp hj).2
        have hj1 : j.val + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hjlt) i.isLt
        have hjk1 : j.val < k - 1 := by omega
        have hne : C.b i - C.b j ≠ 0 := (sub_pos.mpr (C.b_strictMono hjlt)).ne'
        simp only [num, den, hj1, j.isLt, ↓reduceDIte, hCa_succ j.val hj1, hdNat_eq j.val hjk1]
        field_simp [hne]; ring
    rw [hL_range, hR_range, ← hnum_i, ← hnum_0, mul_div_assoc', mul_div_assoc', hnum_shift]
  -- Step 2: Second product telescopes:
  have hprod2 : (∏ j ∈ Finset.univ.filter (i < ·), (C.b j - C.b i) / (C.a j - C.b i)) =
      ((zLast - C.b i) / d i') *
        ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j ∧ j.val + 1 < k),
          (1 - dNat j.val / (C.b j - C.b i + dNat j.val)) := by
    let num : ℕ → ℝ := fun n => if hn : n < k then C.b ⟨n, hn⟩ - C.b i else 1
    let den : ℕ → ℝ := fun n => if hn : n < k then C.a ⟨n, hn⟩ - C.b i else 1
    have hL_ico : (∏ j ∈ Finset.univ.filter (i < ·), (C.b j - C.b i) / (C.a j - C.b i)) =
        (∏ n ∈ Finset.Ico (i.val + 1) k, num n) / (∏ n ∈ Finset.Ico (i.val + 1) k, den n) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_nbij (fun j : Fin k => j.val) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
      · intro j₁ _ j₂ _ heq; exact Fin.ext heq
      · intro n hn
        rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
        exact ⟨⟨n, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      · intro j _; simp [num, den, j.isLt]
    have hnum_split : (∏ n ∈ Finset.Ico (i.val + 1) k, num n) =
        (zLast - C.b i) * ∏ n ∈ Finset.Ico (i.val + 1) (k - 1), num n := by
      have hle : i.val + 1 ≤ k - 1 := by omega
      have h1 := Finset.prod_Ico_succ_top hle num
      have hk_eq : k - 1 + 1 = k := by omega
      rw [hk_eq] at h1
      rw [h1]
      have htop : num (k - 1) = zLast - C.b i := by simp [num, zLast, show k - 1 < k by omega]
      rw [htop, mul_comm]
    have hden_split : (∏ n ∈ Finset.Ico (i.val + 1) k, den n) =
        d i' * ∏ n ∈ Finset.Ico (i.val + 1) (k - 1), den (n + 1) := by
      rw [Finset.prod_eq_prod_Ico_succ_bot hi]
      congr 1
      · simp only [den, hi, ↓reduceDIte, hCa_succ i.val hi]
        have : C.b ⟨i.val, Nat.lt_of_succ_lt hi⟩ = C.b i := rfl
        rw [this]; ring
      · refine Finset.prod_nbij (fun n => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          dsimp only at heq
          have := (Finset.mem_Ico.mp hn₁).1; have := (Finset.mem_Ico.mp hn₂).1; omega
        · intro m hm; rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
          exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro n hn; have := (Finset.mem_Ico.mp hn).1; congr 1; omega
    have hR_ico : (∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j ∧ j.val + 1 < k),
          (1 - dNat j.val / (C.b j - C.b i + dNat j.val))) =
        (∏ n ∈ Finset.Ico (i.val + 1) (k - 1), num n) /
        (∏ n ∈ Finset.Ico (i.val + 1) (k - 1), den (n + 1)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_nbij (fun j : Fin k => j.val) ?_ ?_ ?_ ?_
      · intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
      · intro j₁ _ j₂ _ heq; exact Fin.ext heq
      · intro n hn; rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
        refine ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · change i.val < n; omega
        · dsimp only; omega
      · intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
        have hjk1 : j.val < k - 1 := by omega
        have hpos : 0 < C.b j - C.b i + d ⟨j.val, hjk1⟩ :=
          add_pos (sub_pos.mpr (C.b_strictMono h1)) (hd _)
        simp only [num, den, j.isLt, h2, ↓reduceDIte, hCa_succ j.val h2, hdNat_eq j.val hjk1]
        have hne : C.b j - C.b i + d ⟨j.val, hjk1⟩ ≠ 0 := hpos.ne'
        have hden_eq : C.b j + d ⟨j.val, hjk1⟩ - C.b i = C.b j - C.b i + d ⟨j.val, hjk1⟩ := by ring
        rw [hden_eq]
        field_simp [hne]; ring
    rw [hL_ico, hnum_split, hden_split, hR_ico, mul_div_mul_comm]
  -- Step 3: Bound each `1 - u ≤ exp (-u)` and relate denominators to `spacingDenom`!
  have hexp1 : (∏ j ∈ Finset.univ.filter (· < i), (1 - dNat j.val / (C.b i - C.b j))) ≤
      Real.exp (-(∑ p ∈ Finset.univ.filter (· < i'), d p / spacingDenom W.boundaryPts d i' p)) := by
    rw [← Finset.sum_neg_distrib]
    have hreidx : (∏ j ∈ Finset.univ.filter (· < i), (1 - dNat j.val / (C.b i - C.b j))) =
        ∏ p ∈ Finset.univ.filter (· < i'),
          (1 - d p / (C.b i - C.b ⟨p.val, by omega⟩)) := by
      symm
      refine Finset.prod_nbij (fun p : Fin (k - 1) => (⟨p.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ heq; ext; exact congrArg (Fin.val : Fin k → ℕ) heq
      · intro j hj
        have hj' : j.val < i.val := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, by ext; rfl⟩
      · intro p _; rw [hdNat_eq p.val p.isLt]
    rw [hreidx]
    calc ∏ p ∈ Finset.univ.filter (· < i'), (1 - d p / (C.b i - C.b ⟨p.val, by omega⟩))
        ≤ ∏ p ∈ Finset.univ.filter (· < i'), Real.exp (-(d p / spacingDenom W.boundaryPts d i' p)) := by
          apply prod_le_prod_of_nonneg
          · intro p hp
            have hlt : p < i' := (Finset.mem_filter.mp hp).2
            have hp1 : p.val + 1 < k := by omega
            have hge : d p ≤ C.b i - C.b ⟨p.val, by omega⟩ := by
              have h1 : C.a ⟨p.val + 1, hp1⟩ ≤ C.b i := by
                rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hgt
                · have : (⟨p.val + 1, hp1⟩ : Fin k) = i := Fin.ext heq
                  rw [this]; exact (C.hab i).le
                · exact (C.a_lt_b_of_le hgt.le).le
              rw [hCa_succ p.val hp1] at h1; linarith
            have hpos : 0 < C.b i - C.b ⟨p.val, by omega⟩ := lt_of_lt_of_le (hd p) hge
            rw [sub_nonneg, div_le_one hpos]; exact hge
          · intro p hp
            have hlt : p < i' := (Finset.mem_filter.mp hp).2
            have hpos : 0 < C.b i - C.b ⟨p.val, by omega⟩ :=
              sub_pos.mpr (C.b_strictMono (show (⟨p.val, by omega⟩ : Fin k) < i from hlt))
            have hden_le : C.b i - C.b ⟨p.val, by omega⟩ ≤ spacingDenom W.boundaryPts d i' p := by
              dsimp only [C, WeakBands.contSpaced, spacingDenom, WeakBands.boundaryPts]
              have hdiff : (W.contRight i + WeakBands.shiftSum d i) -
                  (W.contRight ⟨p.val, by omega⟩ + WeakBands.shiftSum d ⟨p.val, by omega⟩) =
                  (W.contRight i - W.contRight ⟨p.val, by omega⟩) +
                  (WeakBands.shiftSum d i - WeakBands.shiftSum d ⟨p.val, by omega⟩) := by ring
              rw [hdiff, WeakBands.shiftSum_sub (show (⟨p.val, by omega⟩ : Fin k) ≤ i from hlt.le)]
              have habs : W.contRight i - W.contRight ⟨p.val, by omega⟩ =
                  |W.contRight ⟨i'.val, by omega⟩ - W.contRight ⟨p.val, by omega⟩| := by
                rw [abs_of_nonneg (sub_nonneg.mpr (W.contRight_mono hlt.le))]
              have hmass : (∑ q : Fin (k - 1), if p.val ≤ q.val ∧ q.val < i.val then d q else 0) ≤
                  intervalMass d i' p := by
                dsimp only [intervalMass]
                rw [min_eq_right hlt.le, max_eq_left hlt.le]
                apply Finset.sum_le_sum; intro q _
                by_cases hq : p.val ≤ q.val ∧ q.val < i.val
                · have hq' : p ≤ q ∧ q ≤ i' := ⟨hq.1, le_of_lt hq.2⟩
                  simp [hq, hq']
                · simp only [hq, ↓reduceIte]; split_ifs; exact (hd q).le; exact le_rfl
              dsimp only
              linarith
            have hfrac : d p / spacingDenom W.boundaryPts d i' p ≤ d p / (C.b i - C.b ⟨p.val, by omega⟩) :=
              div_le_div_of_nonneg_left (hd p).le hpos hden_le
            calc 1 - d p / (C.b i - C.b ⟨p.val, by omega⟩)
                ≤ 1 - d p / spacingDenom W.boundaryPts d i' p := by linarith
              _ ≤ Real.exp (-(d p / spacingDenom W.boundaryPts d i' p)) := by
                  linarith [Real.add_one_le_exp (-(d p / spacingDenom W.boundaryPts d i' p))]
      _ = Real.exp (∑ p ∈ Finset.univ.filter (· < i'), -(d p / spacingDenom W.boundaryPts d i' p)) :=
          (Real.exp_sum _ _).symm
  have hexp2 : (∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j ∧ j.val + 1 < k),
        (1 - dNat j.val / (C.b j - C.b i + dNat j.val))) ≤
      Real.exp (-(∑ p ∈ Finset.univ.filter (i' < ·), d p / spacingDenom W.boundaryPts d i' p)) := by
    rw [← Finset.sum_neg_distrib]
    have hreidx : (∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j ∧ j.val + 1 < k),
          (1 - dNat j.val / (C.b j - C.b i + dNat j.val))) =
        ∏ p ∈ Finset.univ.filter (i' < ·),
          (1 - d p / (C.b ⟨p.val, by omega⟩ - C.b i + d p)) := by
      symm
      refine Finset.prod_nbij (fun p : Fin (k - 1) => (⟨p.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2, by dsimp only; omega⟩
      · intro p₁ _ p₂ _ heq; ext; exact congrArg (Fin.val : Fin k → ℕ) heq
      · intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
        exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, by ext; rfl⟩
      · intro p _; rw [hdNat_eq p.val p.isLt]
    rw [hreidx]
    calc ∏ p ∈ Finset.univ.filter (i' < ·), (1 - d p / (C.b ⟨p.val, by omega⟩ - C.b i + d p))
        ≤ ∏ p ∈ Finset.univ.filter (i' < ·), Real.exp (-(d p / spacingDenom W.boundaryPts d i' p)) := by
          apply prod_le_prod_of_nonneg
          · intro p hp
            have hlt : i' < p := (Finset.mem_filter.mp hp).2
            have hpos1 : 0 < C.b ⟨p.val, by omega⟩ - C.b i :=
              sub_pos.mpr (C.b_strictMono (show i < ⟨p.val, by omega⟩ from hlt))
            have hpos2 : 0 < C.b ⟨p.val, by omega⟩ - C.b i + d p := by linarith [hd p]
            rw [sub_nonneg, div_le_one hpos2]; linarith
          · intro p hp
            have hlt : i' < p := (Finset.mem_filter.mp hp).2
            have hden_eq : C.b ⟨p.val, by omega⟩ - C.b i + d p = spacingDenom W.boundaryPts d i' p := by
              dsimp only [C, WeakBands.contSpaced, spacingDenom, WeakBands.boundaryPts]
              have hdiff : (W.contRight ⟨p.val, by omega⟩ + WeakBands.shiftSum d ⟨p.val, by omega⟩) -
                  (W.contRight i + WeakBands.shiftSum d i) =
                  (W.contRight ⟨p.val, by omega⟩ - W.contRight i) +
                  (WeakBands.shiftSum d ⟨p.val, by omega⟩ - WeakBands.shiftSum d i) := by ring
              rw [hdiff, WeakBands.shiftSum_sub (show i ≤ ⟨p.val, by omega⟩ from hlt.le)]
              have habs : W.contRight ⟨p.val, by omega⟩ - W.contRight i =
                  |W.contRight ⟨i'.val, by omega⟩ - W.contRight ⟨p.val, by omega⟩| := by
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (W.contRight_mono hlt.le))]
              have hmass : (∑ q : Fin (k - 1), if i.val ≤ q.val ∧ q.val < p.val then d q else 0) + d p =
                  intervalMass d i' p := by
                dsimp only [intervalMass]
                rw [min_eq_left hlt.le, max_eq_right hlt.le]
                have hsplit : (∑ q : Fin (k - 1), if i' ≤ q ∧ q ≤ p then d q else 0) -
                    (∑ q : Fin (k - 1), if i.val ≤ q.val ∧ q.val < p.val then d q else 0) = d p := by
                  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
                  · simp [hlt.le]
                  · intro q _ hne
                    have hne' : q.val ≠ p.val := fun h => hne (Fin.ext h)
                    have hiff : (i' ≤ q ∧ q ≤ p) ↔ (i.val ≤ q.val ∧ q.val < p.val) := by
                      change (i.val ≤ q.val ∧ q.val ≤ p.val) ↔ (i.val ≤ q.val ∧ q.val < p.val); omega
                    simp [hiff]
                  · intro h; exact absurd (Finset.mem_univ p) h
                linarith
              linarith
            rw [hden_eq]
            linarith [Real.add_one_le_exp (-(d p / spacingDenom W.boundaryPts d i' p))]
      _ = Real.exp (∑ p ∈ Finset.univ.filter (i' < ·), -(d p / spacingDenom W.boundaryPts d i' p)) :=
          (Real.exp_sum _ _).symm
  -- Combine `hprod1`, `hprod2`, `hexp1`, `hexp2`, and AM-GM `z_i * (zLast - z_i) ≤ zLast^2 / 4`!
  have hB_split : balFactor W.boundaryPts d i' - 1 =
      (∑ p ∈ Finset.univ.filter (· < i'), d p / spacingDenom W.boundaryPts d i' p) +
      (∑ p ∈ Finset.univ.filter (i' < ·), d p / spacingDenom W.boundaryPts d i' p) := by
    dsimp only [balFactor]
    have h1 := (Finset.add_sum_erase Finset.univ (fun p => d p / spacingDenom W.boundaryPts d i' p)
      (Finset.mem_univ i')).symm
    have hdiag : d i' / spacingDenom W.boundaryPts d i' i' = 1 := by
      simp [spacingDenom, intervalMass_self, div_self (hd i').ne']
    have herase : Finset.univ.erase i' =
        Finset.univ.filter (· < i') ∪ Finset.univ.filter (i' < ·) := by
      ext p; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and,
        Finset.mem_union, Finset.mem_filter]
      exact ne_iff_lt_or_gt (a := p) (b := i')
    have hdisj : Disjoint (Finset.univ.filter (· < i')) (Finset.univ.filter (i' < ·)) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        absurd (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2) (lt_irrefl _)
    rw [h1, hdiag, herase, Finset.sum_union hdisj]
    ring
  have hzi_pos : 0 < C.b i := by
    have h1 : 0 ≤ C.a i := by
      dsimp only [C, WeakBands.contSpaced]
      exact add_nonneg (Finset.sum_nonneg fun ℓ _ => (W.width_pos ℓ).le)
        (Finset.sum_nonneg fun p _ => by split_ifs; exact (hd p).le; exact le_rfl)
    linarith [C.hab i]
  have hzdiff_pos : 0 < zLast - C.b i := by
    apply sub_pos.mpr
    exact C.b_strictMono (show i < ⟨k - 1, by omega⟩ by change i.val < k - 1; omega)
  have hamgm : C.b i * (zLast - C.b i) ≤ zLast ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * C.b i - zLast)]
  have hp1_nn : 0 ≤ ∏ j ∈ Finset.univ.filter (· < i), (1 - dNat j.val / (C.b i - C.b j)) := by
    apply Finset.prod_nonneg; intro j hj
    have hlt : j < i := (Finset.mem_filter.mp hj).2
    have hj1 : j.val + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) i.isLt
    have hjk1 : j.val < k - 1 := by omega
    rw [hdNat_eq j.val hjk1]
    have hge : d ⟨j.val, hjk1⟩ ≤ C.b i - C.b j := by
      have h1 : C.a ⟨j.val + 1, hj1⟩ ≤ C.b i := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hgt
        · rw [show (⟨j.val + 1, hj1⟩ : Fin k) = i from Fin.ext heq]; exact (C.hab i).le
        · exact (C.a_lt_b_of_le hgt.le).le
      rw [hCa_succ j.val hj1] at h1; linarith
    rw [sub_nonneg, div_le_one (lt_of_lt_of_le (hd _) hge)]; exact hge
  have hp2_nn : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j ∧ j.val + 1 < k),
      (1 - dNat j.val / (C.b j - C.b i + dNat j.val)) := by
    apply Finset.prod_nonneg; intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
    have hjk1 : j.val < k - 1 := by omega
    rw [hdNat_eq j.val hjk1]
    have hpos1 : 0 < C.b j - C.b i := sub_pos.mpr (C.b_strictMono h1)
    rw [sub_nonneg, div_le_one (by linarith [hd ⟨j.val, hjk1⟩])]; linarith
  have hexp_eq : Real.exp (-(∑ p ∈ Finset.univ.filter (· < i'), d p / spacingDenom W.boundaryPts d i' p)) *
      Real.exp (-(∑ p ∈ Finset.univ.filter (i' < ·), d p / spacingDenom W.boundaryPts d i' p)) =
      Real.exp (1 - balFactor W.boundaryPts d i') := by
    rw [← Real.exp_add]
    congr 1; linarith
  calc C.fwdPivot i
      = (C.b i * ∏ j ∈ Finset.univ.filter (· < i), (1 - dNat j.val / (C.b i - C.b j))) *
        (((zLast - C.b i) / d i') *
          ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j ∧ j.val + 1 < k),
            (1 - dNat j.val / (C.b j - C.b i + dNat j.val))) := by
        simp only [SeparatedBands.fwdPivot]; rw [hprod1, hprod2]
    _ = (C.b i * (zLast - C.b i) / d i') *
        ((∏ j ∈ Finset.univ.filter (· < i), (1 - dNat j.val / (C.b i - C.b j))) *
         (∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j ∧ j.val + 1 < k),
            (1 - dNat j.val / (C.b j - C.b i + dNat j.val)))) := by ring
    _ ≤ (zLast ^ 2 / (4 * d i')) *
        (Real.exp (-(∑ p ∈ Finset.univ.filter (· < i'), d p / spacingDenom W.boundaryPts d i' p)) *
         Real.exp (-(∑ p ∈ Finset.univ.filter (i' < ·), d p / spacingDenom W.boundaryPts d i' p))) := by
        apply mul_le_mul
        · rw [show zLast ^ 2 / (4 * d i') = (zLast ^ 2 / 4) / d i' by ring]
          exact div_le_div_of_nonneg_right hamgm (hd i').le
        · exact mul_le_mul hexp1 hexp2 hp2_nn (Real.exp_pos _).le
        · exact mul_nonneg hp1_nn hp2_nn
        · exact div_nonneg (sq_nonneg _) (by linarith [hd i'])
    _ = (zLast ^ 2 / (4 * d i')) * Real.exp (1 - balFactor W.boundaryPts d i') := by rw [hexp_eq]

/-- Final pivot bound `F_{k-1} ≤ r` (lines 5739–5743). -/
lemma contSpaced_last_fwdPivot_le (W : WeakBands k) (hk : 0 < k)
    (d : Fin (k - 1) → ℝ) (hd : ∀ p, 0 < d p) :
    (W.contSpaced d hd).fwdPivot ⟨k - 1, Nat.sub_lt hk one_pos⟩ ≤ W.totalWidth := by
  set C := W.contSpaced d hd
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  have hgt_empty : Finset.univ.filter (last < ·) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    change ¬ (k - 1 < j.val); have := j.isLt; omega
  have hle_prod : (∏ j ∈ Finset.univ.filter (· < last), (C.b last - C.a j) / (C.b last - C.b j)) ≤
      ∏ j ∈ Finset.univ.filter (· < last), (W.totalWidth - W.contLeft j) / (W.totalWidth - W.contRight j) := by
    apply prod_le_prod_of_nonneg
    · intro j hj
      have hlt : j < last := (Finset.mem_filter.mp hj).2
      exact div_nonneg (sub_pos.mpr (C.a_lt_b_of_le hlt.le)).le (sub_pos.mpr (C.b_strictMono hlt)).le
    · intro j hj
      have hlt : j < last := (Finset.mem_filter.mp hj).2
      have hCb : 0 < C.b last - C.b j := sub_pos.mpr (C.b_strictMono hlt)
      have hrR : 0 < W.totalWidth - W.contRight j := by
        rw [← W.contRight_last hk]
        have h1 : W.contRight j + intervalWidth W.a W.b last ≤ W.contRight last := by
          rw [W.contRight_eq_contLeft_add last]
          have hj1 : j.val + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) last.isLt
          have hle : W.contRight j ≤ W.contLeft last := by
            rw [← W.contLeft_succ_eq_contRight hj1]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun ℓ hℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le (Finset.mem_filter.mp hℓ).2 (Nat.succ_le_of_lt hlt)⟩)
              (fun ℓ _ _ => (W.width_pos ℓ).le)
          linarith
        linarith [W.width_pos last]
      have hgap : W.totalWidth - W.contRight j ≤ C.b last - C.b j := by
        dsimp only [C, WeakBands.contSpaced]
        rw [W.contRight_last hk]
        have hsh : 0 ≤ WeakBands.shiftSum d last - WeakBands.shiftSum d j := by
          rw [WeakBands.shiftSum_sub hlt.le]
          exact Finset.sum_nonneg fun p _ => by split_ifs; exact (hd p).le; exact le_rfl
        linarith
      have hm_eq : intervalWidth C.a C.b j = intervalWidth W.a W.b j := by
        simp [C, WeakBands.contSpaced, intervalWidth, W.contRight_eq_contLeft_add]
      have hrewC : (C.b last - C.a j) / (C.b last - C.b j) =
          1 + intervalWidth W.a W.b j / (C.b last - C.b j) := by
        rw [← hm_eq]; simp only [intervalWidth]; field_simp [hCb.ne']; ring
      have hrewW : (W.totalWidth - W.contLeft j) / (W.totalWidth - W.contRight j) =
          1 + intervalWidth W.a W.b j / (W.totalWidth - W.contRight j) := by
        have hne : W.totalWidth - (W.contLeft j + intervalWidth W.a W.b j) ≠ 0 := by
          linarith [hrR, W.contRight_eq_contLeft_add j]
        rw [W.contRight_eq_contLeft_add j]; field_simp [hne]; ring
      rw [hrewC, hrewW]
      linarith [div_le_div_of_nonneg_left (W.width_pos j).le hrR hgap]
  -- Telescope `m_last * ∏_{j < last} (r - L_j) / (r - R_j) = r`.
  have htele : intervalWidth W.a W.b last *
      (∏ j ∈ Finset.univ.filter (· < last), (W.totalWidth - W.contLeft j) / (W.totalWidth - W.contRight j)) =
      W.totalWidth := by
    let num : ℕ → ℝ := fun n => if hn : n < k then W.totalWidth - W.contLeft ⟨n, hn⟩ else 1
    have hnum_shift : num (k - 1) * (∏ n ∈ Finset.range (k - 1), num n) =
        num 0 * (∏ n ∈ Finset.range (k - 1), num (n + 1)) := by
      rw [mul_comm (num (k - 1)), ← Finset.prod_range_succ, Finset.prod_range_succ']; ring
    have hnum_last : num (k - 1) = intervalWidth W.a W.b last := by
      simp only [num, show k - 1 < k by omega, ↓reduceDIte]
      have := W.contRight_eq_contLeft_add last
      rw [W.contRight_last hk] at this
      linarith
    have hnum_0 : num 0 = W.totalWidth := by
      simp [num, hk, W.contLeft_zero hk]
    have hden_ne : (∏ n ∈ Finset.range (k - 1), num (n + 1)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr; intro n hn
      have hn1 : n + 1 < k := by have := Finset.mem_range.mp hn; omega
      simp only [num, hn1, ↓reduceDIte, W.contLeft_succ_eq_contRight hn1]
      rw [← W.contRight_last hk]
      have h1 : W.contRight ⟨n, Nat.lt_of_succ_lt hn1⟩ + intervalWidth W.a W.b last ≤ W.contRight last := by
        rw [W.contRight_eq_contLeft_add last]
        have hle : W.contRight ⟨n, Nat.lt_of_succ_lt hn1⟩ ≤ W.contLeft last := by
          rw [← W.contLeft_succ_eq_contRight hn1]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun ℓ hℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_lt_of_le (Finset.mem_filter.mp hℓ).2 (by change n + 1 ≤ k - 1; omega)⟩)
            (fun ℓ _ _ => (W.width_pos ℓ).le)
        linarith
      linarith [W.width_pos last]
    have hprod_eq : (∏ j ∈ Finset.univ.filter (· < last),
          (W.totalWidth - W.contLeft j) / (W.totalWidth - W.contRight j)) =
        (∏ n ∈ Finset.range (k - 1), num n) / (∏ n ∈ Finset.range (k - 1), num (n + 1)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_nbij (fun j : Fin k => j.val) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ heq; exact Fin.ext heq
      · intro n hn
        have hn' : n < k - 1 := Finset.mem_range.mp hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
      · intro j hj
        have hj1 : j.val + 1 < k := by have : j.val < k - 1 := (Finset.mem_filter.mp hj).2; omega
        simp [num, j.isLt, hj1, W.contLeft_succ_eq_contRight hj1]
    rw [hprod_eq, ← hnum_last, mul_div_assoc', hnum_shift, mul_div_cancel_right₀ _ hden_ne, hnum_0]
  have hm_last : intervalWidth C.a C.b last = intervalWidth W.a W.b last := by
    simp [C, WeakBands.contSpaced, intervalWidth, W.contRight_eq_contLeft_add]
  calc C.fwdPivot last
      = intervalWidth W.a W.b last *
          ∏ j ∈ Finset.univ.filter (· < last), (C.b last - C.a j) / (C.b last - C.b j) := by
        simp only [SeparatedBands.fwdPivot, hgt_empty, Finset.prod_empty, mul_one, hm_last]
    _ ≤ intervalWidth W.a W.b last *
          ∏ j ∈ Finset.univ.filter (· < last),
            (W.totalWidth - W.contLeft j) / (W.totalWidth - W.contRight j) :=
        mul_le_mul_of_nonneg_left hle_prod (W.width_pos last).le
    _ = W.totalWidth := htele

/-- Lemma `lem:A7-spacing` (Spacing the intervals, `eq:A7-spacing`, lines 5595–5603):
for any `k ≥ 1` weakly separated bands `W` (allowing contact `b_i = a_{i+1}`), split index `s`,
and scale `Z > 0`, there exist admissible real matrices `G, K` with triangular factors `U, L`
satisfying `eq:A7-quad` and
`P₀ - P(L, U) + Tr G / (2 Z²) ≤ (r / (2 Z²)) * (1 + h (√(2 Z² + h²) + h))` where `h = k - 1`. -/
theorem lem_A7_spacing (W : WeakBands k) (hk : 0 < k) (s : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    ∃ (G K U Uinv L : Matrix (Fin k) (Fin k) ℝ),
      G.PosDef ∧
      (G - K * G⁻¹ * K).PosDef ∧
      G = Uinvᵀ * Uinv ∧
      U * Uinv = 1 ∧
      G - K * G⁻¹ * K = Lᵀ * L ∧
      (∀ i j, U i j ≠ 0 → i = j ∨ blockOrderU s i j) ∧
      (∀ i j, L i j ≠ 0 → i = j ∨ blockOrderL s i j) ∧
      (∀ z : ℂ,
        (∑ i : Fin k, ∑ j : Fin k,
            (starRingEnd ℂ (signedVec s z i) * (G i j : ℂ) * signedVec s z j
             - signedVec s z i * (K i j : ℂ) * signedVec s z j)).re =
          W.totalWidth * Complex.normSq z) ∧
      targetP0 W.a W.b - factorLogSum s W.a W.b L U + G.trace / (2 * Z ^ 2) ≤
        (W.totalWidth / (2 * Z ^ 2)) *
          (1 + ((k - 1 : ℕ) : ℝ) *
            (Real.sqrt (2 * Z ^ 2 + ((k - 1 : ℕ) : ℝ) ^ 2) + ((k - 1 : ℕ) : ℝ))) := by
  let h : ℕ := k - 1
  rcases Nat.eq_zero_or_pos h with hh0 | hh_pos
  · -- Case `k = 1` (`h = 0`): no auxiliary spacing needed, `W` is already strictly separated!
    let hW_sep : SeparatedBands k :=
      { a := W.a
        b := W.b
        hab := W.hab
        hsep := fun i j hij => by
          have := i.isLt; have := j.isLt; have : i.val < j.val := hij; omega }
    have hA6 := hW_sep.lem_A6 hk s
    refine ⟨hW_sep.matG s, hW_sep.matK s, hW_sep.matU s, hW_sep.matUinv s, hW_sep.matL s,
      hA6.1, hA6.2.1, hA6.2.2.1, hA6.2.2.2.1, hA6.2.2.2.2.1,
      (hW_sep.matUinv_props s).2.1, hW_sep.matL_supp s,
      by simpa [WeakBands.totalWidth] using hA6.2.2.2.2.2.1, ?_⟩
    rw [hA6.2.2.2.2.2.2.1, sub_self, zero_add]
    have htr_le := hA6.2.2.2.2.2.2.2
    have hno_lt : (∑ i : Fin k, if i.val + 1 < k then hW_sep.fwdPivot i else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _; split_ifs with hlt; omega; rfl
    have hlast_eq : hW_sep.fwdPivot ⟨k - 1, Nat.sub_lt hk one_pos⟩ = W.totalWidth := by
      have hk1 : k = 1 := by omega
      have hflt1 : Finset.univ.filter (· < (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k)) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        change ¬ j.val < k - 1; omega
      have hflt2 : Finset.univ.filter ((⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k) < ·) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        change ¬ k - 1 < j.val; have := j.isLt; omega
      simp only [SeparatedBands.fwdPivot, hflt1, hflt2, Finset.prod_empty, mul_one, WeakBands.totalWidth]
      symm
      rw [Finset.sum_eq_single (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k)]
      · intro j _ hne; exfalso; apply hne; ext; have := j.isLt; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hno_lt, mul_zero, zero_add, hlast_eq] at htr_le
    simp only [show k - 1 = 0 from hh0, Nat.cast_zero, zero_mul, add_zero, mul_one]
    exact div_le_div_of_nonneg_right htr_le (by positivity)
  · -- Case `k ≥ 2` (`h ≥ 1`): choose `δ = r / √(2 Z² + h²)` and solve `d_i B_i(d) = δ`!
    set r : ℝ := W.totalWidth
    have hr_pos : 0 < r := W.totalWidth_pos hk
    set S_rad : ℝ := Real.sqrt (2 * Z ^ 2 + (h : ℝ) ^ 2)
    have hS_pos : 0 < S_rad := Real.sqrt_pos.mpr (by positivity)
    set δ : ℝ := r / S_rad
    have hδ_pos : 0 < δ := div_pos hr_pos hS_pos
    obtain ⟨d, hd_pos, hd_bal, hd_box⟩ :=
      exists_balanced_spacings hh_pos W.boundaryPts W.boundaryPts_mono hδ_pos
    set Sp := W.spaced d hd_pos
    have hA6 := Sp.lem_A6 hk s
    have hquad : ∀ z : ℂ,
        (∑ i : Fin k, ∑ j : Fin k,
            (starRingEnd ℂ (signedVec s z i) * (Sp.matG s i j : ℂ) * signedVec s z j
             - signedVec s z i * (Sp.matK s i j : ℂ) * signedVec s z j)).re =
          r * Complex.normSq z := by
      intro z
      have hq := hA6.2.2.2.2.2.1 z
      have hw : ∑ i : Fin k, intervalWidth Sp.a Sp.b i = r := by
        simp only [r, WeakBands.totalWidth, Sp, WeakBands.spaced, intervalWidth]
        apply Finset.sum_congr rfl; intro i _; ring
      rwa [hw] at hq
    refine ⟨Sp.matG s, Sp.matK s, Sp.matU s, Sp.matUinv s, Sp.matL s,
      hA6.1, hA6.2.1, hA6.2.2.1, hA6.2.2.2.1, hA6.2.2.2.2.1,
      (Sp.matUinv_props s).2.1, Sp.matL_supp s, hquad, ?_⟩
    -- Bound 1: `P₀ - P(L, U) ≤ h * δ / 2`.
    have hloss : targetP0 W.a W.b - factorLogSum s W.a W.b (Sp.matL s) (Sp.matU s) ≤
        (h : ℝ) * δ / 2 := by
      have h1 := total_log_loss_le W s d hd_pos
      have hsum : ∑ p : Fin (k - 1), d p * balFactor W.boundaryPts d p = (h : ℝ) * δ := by
        simp_rw [hd_bal]
        simp [h]
      linarith
    -- Bound 2: `zLast ≤ r + h * δ`.
    set C := W.contSpaced d hd_pos
    let last : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
    have hzLast_le : C.b last ≤ r + (h : ℝ) * δ := by
      dsimp only [C, WeakBands.contSpaced, last]
      rw [W.contRight_last hk]
      have hsh : WeakBands.shiftSum d ⟨k - 1, Nat.sub_lt hk one_pos⟩ ≤ (h : ℝ) * δ := by
        dsimp only [WeakBands.shiftSum]
        calc ∑ p : Fin (k - 1), (if p.val < k - 1 then d p else 0)
            ≤ ∑ _p : Fin (k - 1), δ := by
              apply Finset.sum_le_sum; intro p _; split_ifs
              · exact (hd_box p).2
              · exact hδ_pos.le
          _ = (h : ℝ) * δ := by simp [h]
      linarith
    have hzLast_nn : 0 ≤ C.b last := by
      dsimp only [C, WeakBands.contSpaced, last]
      rw [W.contRight_last hk]
      have hsh : 0 ≤ WeakBands.shiftSum d ⟨k - 1, Nat.sub_lt hk one_pos⟩ :=
        Finset.sum_nonneg fun p _ => by split_ifs; exact (hd_pos p).le; exact le_rfl
      linarith
    -- Bound 3: Each non-final pivot `Sp.fwdPivot i ≤ (r + h δ)^2 / (4 δ)`.
    have hpivot_i : ∀ i : Fin k, i.val + 1 < k →
        Sp.fwdPivot i ≤ (r + (h : ℝ) * δ) ^ 2 / (4 * δ) := by
      intro i hi
      let i' : Fin (k - 1) := ⟨i.val, by omega⟩
      have h1 := spaced_fwdPivot_le_cont W d hd_pos i
      have h2 := contSpaced_fwdPivot_le W d hd_pos i hi
      have hBe : balFactor W.boundaryPts d i' * Real.exp (1 - balFactor W.boundaryPts d i') ≤ 1 := by
        have hBpos : 0 < balFactor W.boundaryPts d i' :=
          lt_of_lt_of_le zero_lt_one (balFactor_ge_one W.boundaryPts hd_pos i')
        have hle := Real.add_one_le_exp (balFactor W.boundaryPts d i' - 1)
        have hrew : Real.exp (1 - balFactor W.boundaryPts d i') =
            (Real.exp (balFactor W.boundaryPts d i' - 1))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hrew]
        exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
      have hinv_exp : Real.exp (1 - balFactor W.boundaryPts d i') / d i' ≤ 1 / δ := by
        have hBpos : 0 < balFactor W.boundaryPts d i' :=
          lt_of_lt_of_le zero_lt_one (balFactor_ge_one W.boundaryPts hd_pos i')
        have hrewrite : Real.exp (1 - balFactor W.boundaryPts d i') / d i' =
            (balFactor W.boundaryPts d i' * Real.exp (1 - balFactor W.boundaryPts d i')) /
              (d i' * balFactor W.boundaryPts d i') := by
          field_simp [(hd_pos i').ne', hBpos.ne']
        rw [hrewrite, hd_bal i']
        exact div_le_div_of_nonneg_right hBe hδ_pos.le
      have hsq : (C.b last) ^ 2 ≤ (r + (h : ℝ) * δ) ^ 2 :=
        sq_le_sq' (by linarith) hzLast_le
      calc Sp.fwdPivot i
          ≤ (C.b last ^ 2 / (4 * d i')) * Real.exp (1 - balFactor W.boundaryPts d i') :=
            h1.trans h2
        _ = (C.b last ^ 2 / 4) * (Real.exp (1 - balFactor W.boundaryPts d i') / d i') := by ring
        _ ≤ ((r + (h : ℝ) * δ) ^ 2 / 4) * (1 / δ) :=
            mul_le_mul (div_le_div_of_nonneg_right hsq (by norm_num)) hinv_exp
              (div_nonneg (Real.exp_pos _).le (hd_pos i').le) (by positivity)
        _ = (r + (h : ℝ) * δ) ^ 2 / (4 * δ) := by ring
    -- Bound 4: Trace bound `Tr G ≤ r + h (r + h δ)^2 / (2 δ)`.
    have htr : (Sp.matG s).trace ≤ r + (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (2 * δ) := by
      have hA6_tr := hA6.2.2.2.2.2.2.2
      have hlast_bd : Sp.fwdPivot last ≤ r :=
        (spaced_fwdPivot_le_cont W d hd_pos last).trans (contSpaced_last_fwdPivot_le W hk d hd_pos)
      have hsum_bd : ∑ i : Fin k, (if i.val + 1 < k then Sp.fwdPivot i else 0) ≤
          (h : ℝ) * ((r + (h : ℝ) * δ) ^ 2 / (4 * δ)) := by
        rw [← Finset.sum_filter]
        have hcard : (Finset.univ.filter (fun i : Fin k => i.val + 1 < k)).card = h := by
          have heq : Finset.univ.filter (fun i : Fin k => i.val + 1 < k) = Finset.univ.erase last := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              and_true, ne_eq, Fin.ext_iff, last]; have := i.isLt; omega
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val + 1 < k), Sp.fwdPivot i
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin k => i.val + 1 < k),
                ((r + (h : ℝ) * δ) ^ 2 / (4 * δ)) :=
              Finset.sum_le_sum fun i hi => hpivot_i i (Finset.mem_filter.mp hi).2
          _ = (h : ℝ) * ((r + (h : ℝ) * δ) ^ 2 / (4 * δ)) := by rw [Finset.sum_const, hcard]; simp
      have h2 : 2 * ((h : ℝ) * ((r + (h : ℝ) * δ) ^ 2 / (4 * δ))) =
          (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (2 * δ) := by ring
      dsimp only [last] at hlast_bd
      linarith
    -- Combine and simplify at `δ = r / S_rad` (`S_rad^2 = 2 Z^2 + h^2`)!
    have hcomb : targetP0 W.a W.b - factorLogSum s W.a W.b (Sp.matL s) (Sp.matU s) +
        (Sp.matG s).trace / (2 * Z ^ 2) ≤
        (h : ℝ) * δ / 2 + r / (2 * Z ^ 2) + (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (4 * δ * Z ^ 2) := by
      have htr_div : (Sp.matG s).trace / (2 * Z ^ 2) ≤
          r / (2 * Z ^ 2) + (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (4 * δ * Z ^ 2) := by
        have h1 := div_le_div_of_nonneg_right htr (show 0 ≤ 2 * Z ^ 2 by positivity)
        have h2 : (r + (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (2 * δ)) / (2 * Z ^ 2) =
            r / (2 * Z ^ 2) + (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (4 * δ * Z ^ 2) := by
          field_simp [hδ_pos.ne', hZ.ne']; ring
        linarith
      linarith
    have hS_sq : S_rad ^ 2 = 2 * Z ^ 2 + (h : ℝ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hopt_eq : (h : ℝ) * δ / 2 + r / (2 * Z ^ 2) +
        (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (4 * δ * Z ^ 2) =
        (r / (2 * Z ^ 2)) * (1 + (h : ℝ) * (S_rad + (h : ℝ))) := by
      dsimp only [δ]
      field_simp [hS_pos.ne', hr_pos.ne', hZ.ne']
      nlinarith [hS_sq]
    linarith

end ContactSpacingLemma

/-! ## Section 5 · Balanced Partition, Direct-Sum Bound, Variance Averaging, `eq:A-adjustable`, and `eq:A-fee` -/

section BalancedPartitionAndFee

open SeparatedBands

/-! ### Balanced Partition of `k` Intervals into `m = min M k` Consecutive Sublists -/

/-- Start index of block `j` when partitioning `k` items into `m` consecutive blocks
whose sizes differ by at most one: `blockStart k m j = ⌊j * k / m⌋`. -/
def blockStart (k m j : ℕ) : ℕ := j * k / m

/-- Size of block `j` in the balanced partition of `k` items into `m` blocks. -/
def blockLen (k m j : ℕ) : ℕ := blockStart k m (j + 1) - blockStart k m j

lemma blockStart_zero (k m : ℕ) : blockStart k m 0 = 0 := by
  simp [blockStart]

lemma blockStart_self (k : ℕ) {m : ℕ} (hm : 0 < m) : blockStart k m m = k := by
  simp [blockStart, Nat.mul_div_cancel_left k hm]

lemma blockStart_step_lt {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k) (j : ℕ) :
    blockStart k m j < blockStart k m (j + 1) := by
  unfold blockStart
  have h1 : j * k + m ≤ (j + 1) * k := by
    rw [Nat.add_mul, one_mul]; omega
  have h2 : j * k / m + 1 = (j * k + m) / m := (Nat.add_div_right (j * k) hm).symm
  have h3 : (j * k + m) / m ≤ (j + 1) * k / m := Nat.div_le_div_right h1
  omega

lemma blockStart_strictMono {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k) :
    StrictMono (blockStart k m) :=
  strictMono_nat_of_lt_succ (blockStart_step_lt hm hmk)

lemma blockLen_pos {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k) (j : ℕ) :
    0 < blockLen k m j := by
  unfold blockLen
  have := blockStart_step_lt hm hmk j
  omega

lemma blockStart_add_blockLen {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k) (j : ℕ) :
    blockStart k m j + blockLen k m j = blockStart k m (j + 1) := by
  unfold blockLen
  have := (blockStart_step_lt hm hmk j).le
  omega

lemma blockStart_le_k {k m : ℕ} (hm : 0 < m) {j : ℕ} (hj : j ≤ m) :
    blockStart k m j ≤ k := by
  calc blockStart k m j = j * k / m := rfl
    _ ≤ m * k / m := Nat.div_le_div_right (Nat.mul_le_mul_right k hj)
    _ = k := Nat.mul_div_cancel_left k hm

/-- Each block in the balanced partition into `min M k` sublists needs at most `⌊(k - 1) / M⌋`
auxiliary spacings (lines 5790–5795). -/
lemma blockLen_sub_one_le {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (j : ℕ) :
    blockLen k (min M k) j - 1 ≤ (k - 1) / M := by
  rcases le_or_gt k M with hkM | hMk
  · rw [min_eq_right hkM]
    have hlen : blockLen k k j = 1 := by
      simp [blockLen, blockStart, Nat.mul_div_cancel _ hk]
    rw [hlen]; simp
  · rw [min_eq_left hMk.le]
    set q := (k - 1) / M
    have hmod : (k - 1) % M < M := Nat.mod_lt (k - 1) hM
    have hdiv : M * q + (k - 1) % M = k - 1 := Nat.div_add_mod (k - 1) M
    have hk_le : k ≤ (q + 1) * M := by
      have : (q + 1) * M = M * q + M := by ring
      omega
    have hstep : blockStart k M (j + 1) ≤ blockStart k M j + (q + 1) := by
      unfold blockStart
      have h1 : (j + 1) * k ≤ j * k + (q + 1) * M := by
        rw [Nat.add_mul, one_mul]; omega
      calc (j + 1) * k / M
          ≤ (j * k + (q + 1) * M) / M := Nat.div_le_div_right h1
        _ = j * k / M + (q + 1) := Nat.add_mul_div_right (j * k) (q + 1) hM
    unfold blockLen
    have hle1 : blockStart k M (j + 1) - blockStart k M j ≤ q + 1 :=
      Nat.sub_le_of_le_add (by rw [Nat.add_comm (q + 1)]; exact hstep)
    exact Nat.sub_le_of_le_add hle1

/-- Block index `j ∈ Fin m` owning global index `i ∈ Fin k`. -/
def blockIdx {k m : ℕ} (_hk : 0 < k) (hm : 0 < m) (i : Fin k) : Fin m :=
  ⟨((i.val + 1) * m - 1) / k, by
    apply Nat.div_lt_of_lt_mul
    have h1 : (i.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m i.isLt
    have h2 : 0 < (i.val + 1) * m := Nat.mul_pos (Nat.succ_pos _) hm
    have h3 : k * m = m * k := Nat.mul_comm k m
    omega⟩

lemma blockStart_blockIdx_le {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (i : Fin k) :
    blockStart k m (blockIdx hk hm i).val ≤ i.val := by
  unfold blockStart blockIdx
  dsimp only
  have h1 : (((i.val + 1) * m - 1) / k) * k ≤ (i.val + 1) * m - 1 :=
    Nat.div_mul_le_self _ k
  have h2 : 0 < (i.val + 1) * m := Nat.mul_pos (Nat.succ_pos _) hm
  have h3 : (((i.val + 1) * m - 1) / k) * k < (i.val + 1) * m := by omega
  have h4 : (((i.val + 1) * m - 1) / k) * k / m < i.val + 1 := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm m (i.val + 1)]
    exact h3
  omega

lemma lt_blockStart_blockIdx_succ {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (i : Fin k) :
    i.val < blockStart k m ((blockIdx hk hm i).val + 1) := by
  unfold blockStart blockIdx
  dsimp only
  have h1 : (i.val + 1) * m - 1 < k * ((((i.val + 1) * m - 1) / k) + 1) :=
    Nat.lt_mul_div_succ _ hk
  have h2 : (i.val + 1) * m ≤ ((((i.val + 1) * m - 1) / k) + 1) * k := by
    rw [Nat.mul_comm k] at h1; omega
  have h3 : i.val + 1 ≤ ((((i.val + 1) * m - 1) / k) + 1) * k / m :=
    (Nat.le_div_iff_mul_le hm).mpr h2
  omega

/-- Local index of `i ∈ Fin k` inside its block `blockIdx hk hm i`. -/
def localIdx {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (i : Fin k) :
    Fin (blockLen k m (blockIdx hk hm i).val) :=
  ⟨i.val - blockStart k m (blockIdx hk hm i).val, by
    unfold blockLen
    have h1 := blockStart_blockIdx_le hk hm i
    have h2 := lt_blockStart_blockIdx_succ hk hm i
    omega⟩

/-- Global index in `Fin k` corresponding to block `j : Fin m` and local index `t`. -/
def globalIdx {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k) (j : Fin m)
    (t : Fin (blockLen k m j.val)) : Fin k :=
  ⟨blockStart k m j.val + t.val, by
    have h1 : blockStart k m j.val + t.val < blockStart k m j.val + blockLen k m j.val :=
      Nat.add_lt_add_left t.isLt _
    rw [blockStart_add_blockLen hm hmk j.val] at h1
    exact lt_of_lt_of_le h1 (blockStart_le_k hm j.isLt)⟩

lemma globalIdx_blockIdx_localIdx {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k) (i : Fin k) :
    globalIdx hm hmk (blockIdx hk hm i) (localIdx hk hm i) = i := by
  ext
  simp only [globalIdx, localIdx]
  have := blockStart_blockIdx_le hk hm i
  omega

lemma blockIdx_globalIdx {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    (j : Fin m) (t : Fin (blockLen k m j.val)) :
    blockIdx hk hm (globalIdx hm hmk j t) = j := by
  set i := globalIdx hm hmk j t
  set j' := blockIdx hk hm i
  have h1 : blockStart k m j'.val ≤ i.val := blockStart_blockIdx_le hk hm i
  have h2 : i.val < blockStart k m (j'.val + 1) := lt_blockStart_blockIdx_succ hk hm i
  have h3 : blockStart k m j.val ≤ i.val := by
    simp only [i, globalIdx]; omega
  have h4 : i.val < blockStart k m (j.val + 1) := by
    have ht : blockStart k m j.val + t.val < blockStart k m j.val + blockLen k m j.val :=
      Nat.add_lt_add_left t.isLt _
    rwa [blockStart_add_blockLen hm hmk j.val] at ht
  ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : blockStart k m (j'.val + 1) ≤ blockStart k m j.val :=
      (blockStart_strictMono hm hmk).monotone (Nat.succ_le_of_lt hlt)
    omega
  · have hle : blockStart k m (j.val + 1) ≤ blockStart k m j'.val :=
      (blockStart_strictMono hm hmk).monotone (Nat.succ_le_of_lt hgt)
    omega

lemma localIdx_globalIdx_val {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    (j : Fin m) (t : Fin (blockLen k m j.val)) :
    (localIdx hk hm (globalIdx hm hmk j t)).val = t.val := by
  unfold localIdx
  dsimp only
  rw [blockIdx_globalIdx hk hm hmk j t]
  simp only [globalIdx]
  omega

lemma blockIdx_lt_imp_lt {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    {i₁ i₂ : Fin k} (h : blockIdx hk hm i₁ < blockIdx hk hm i₂) : i₁ < i₂ := by
  have h1 : i₁.val < blockStart k m ((blockIdx hk hm i₁).val + 1) :=
    lt_blockStart_blockIdx_succ hk hm i₁
  have h2 : blockStart k m ((blockIdx hk hm i₁).val + 1) ≤ blockStart k m (blockIdx hk hm i₂).val :=
    (blockStart_strictMono hm hmk).monotone (Nat.succ_le_of_lt h)
  have h3 : blockStart k m (blockIdx hk hm i₂).val ≤ i₂.val :=
    blockStart_blockIdx_le hk hm i₂
  change i₁.val < i₂.val
  omega

lemma blockIdx_mono {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    {i₁ i₂ : Fin k} (h : i₁ ≤ i₂) : blockIdx hk hm i₁ ≤ blockIdx hk hm i₂ := by
  by_contra hlt
  push Not at hlt
  have := blockIdx_lt_imp_lt hk hm hmk hlt
  exact not_lt_of_ge h this

lemma globalIdx_lt_iff {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k)
    (j₁ j₂ : Fin m) (t₁ : Fin (blockLen k m j₁.val)) (t₂ : Fin (blockLen k m j₂.val)) :
    globalIdx hm hmk j₁ t₁ < globalIdx hm hmk j₂ t₂ ↔
      j₁ < j₂ ∨ (j₁ = j₂ ∧ t₁.val < t₂.val) := by
  constructor
  · intro hlt
    rcases lt_trichotomy j₁ j₂ with h | rfl | h
    · exact Or.inl h
    · right; refine ⟨rfl, ?_⟩
      have : blockStart k m j₁.val + t₁.val < blockStart k m j₁.val + t₂.val := hlt
      omega
    · exfalso
      have h1 : blockStart k m j₂.val + t₂.val < blockStart k m (j₂.val + 1) := by
        rw [← blockStart_add_blockLen hm hmk j₂.val]; exact Nat.add_lt_add_left t₂.isLt _
      have h2 : blockStart k m (j₂.val + 1) ≤ blockStart k m j₁.val :=
        (blockStart_strictMono hm hmk).monotone (Nat.succ_le_of_lt h)
      have : blockStart k m j₁.val + t₁.val < blockStart k m j₂.val + t₂.val := hlt
      omega
  · rintro (h | ⟨rfl, ht⟩)
    · have h1 : blockStart k m j₁.val + t₁.val < blockStart k m (j₁.val + 1) := by
        rw [← blockStart_add_blockLen hm hmk j₁.val]; exact Nat.add_lt_add_left t₁.isLt _
      have h2 : blockStart k m (j₁.val + 1) ≤ blockStart k m j₂.val :=
        (blockStart_strictMono hm hmk).monotone (Nat.succ_le_of_lt h)
      change blockStart k m j₁.val + t₁.val < blockStart k m j₂.val + t₂.val
      omega
    · change blockStart k m j₁.val + t₁.val < blockStart k m j₁.val + t₂.val
      omega

/-- Sum over `Fin k` decomposes cleanly into a double sum over blocks `j : Fin m` and
local indices `t : Fin (blockLen k m j.val)`. -/
lemma sum_fin_eq_sum_blocks {α : Type*} [AddCommMonoid α]
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k) (f : Fin k → α) :
    ∑ i : Fin k, f i =
      ∑ j : Fin m, ∑ t : Fin (blockLen k m j.val), f (globalIdx hm hmk j t) := by
  rw [← Fintype.sum_sigma (fun p : Σ j : Fin m, Fin (blockLen k m j.val) =>
    f (globalIdx hm hmk p.1 p.2))]
  refine Finset.sum_nbij (fun i : Fin k => (⟨blockIdx hk hm i, localIdx hk hm i⟩ :
      Σ j : Fin m, Fin (blockLen k m j.val))) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro i₁ _ i₂ _ heq
    have h1 := globalIdx_blockIdx_localIdx hk hm hmk i₁
    have h2 := globalIdx_blockIdx_localIdx hk hm hmk i₂
    rw [← h1, ← h2]
    exact congrArg (fun p : Σ j : Fin m, Fin (blockLen k m j.val) => globalIdx hm hmk p.1 p.2) heq
  · intro p _
    refine ⟨globalIdx hm hmk p.1 p.2, Finset.mem_univ _, ?_⟩
    rcases p with ⟨j, t⟩
    exact Sigma.ext (blockIdx_globalIdx hk hm hmk j t)
      ((Fin.heq_ext_iff (congrArg (fun x : Fin m => blockLen k m x.val)
        (blockIdx_globalIdx hk hm hmk j t))).mpr (localIdx_globalIdx_val hk hm hmk j t))
  · intro i _; rw [globalIdx_blockIdx_localIdx]

/-! ### Block-Diagonal Direct-Sum Matrix Operations -/

/-- Block-diagonal matrix on `Fin k` assembled from block matrices `A j` on each sublist
`Fin (blockLen k m j.val)`. -/
def blockDiagMat {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (A : ∀ j : Fin m, Matrix (Fin (blockLen k m j.val)) (Fin (blockLen k m j.val)) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i₁ i₂ =>
    if h : blockIdx hk hm i₁ = blockIdx hk hm i₂ then
      A (blockIdx hk hm i₁) (localIdx hk hm i₁)
        (Fin.cast (congrArg (fun j : Fin m => blockLen k m j.val) h.symm) (localIdx hk hm i₂))
    else 0

lemma blockDiagMat_apply_globalIdx {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    (A : ∀ j : Fin m, Matrix (Fin (blockLen k m j.val)) (Fin (blockLen k m j.val)) ℝ)
    (j₁ j₂ : Fin m) (t₁ : Fin (blockLen k m j₁.val)) (t₂ : Fin (blockLen k m j₂.val)) :
    blockDiagMat hk hm A (globalIdx hm hmk j₁ t₁) (globalIdx hm hmk j₂ t₂) =
      if h : j₁ = j₂ then
        A j₁ t₁ (Fin.cast (congrArg (fun j : Fin m => blockLen k m j.val) h.symm) t₂)
      else 0 := by
  simp only [blockDiagMat, Matrix.of_apply]
  have hb1 : blockIdx hk hm (globalIdx hm hmk j₁ t₁) = j₁ := blockIdx_globalIdx hk hm hmk j₁ t₁
  have hb2 : blockIdx hk hm (globalIdx hm hmk j₂ t₂) = j₂ := blockIdx_globalIdx hk hm hmk j₂ t₂
  by_cases hj : j₁ = j₂
  · subst hj
    have hcond : blockIdx hk hm (globalIdx hm hmk j₁ t₁) = blockIdx hk hm (globalIdx hm hmk j₁ t₂) := by
      rw [hb1, hb2]
    simp only [hcond, ↓reduceDIte]
    have hEqA : ∀ (j' : Fin m) (hj' : j' = j₁)
        (u₁ u₂ : Fin (blockLen k m j'.val)) (hu1 : u₁.val = t₁.val) (hu2 : u₂.val = t₂.val),
        A j' u₁ u₂ = A j₁ t₁ t₂ := by
      rintro _ rfl u₁ u₂ hu1 hu2
      have h1 : u₁ = t₁ := Fin.ext hu1
      have h2 : u₂ = t₂ := Fin.ext hu2
      rw [h1, h2]
    exact hEqA _ hb1 _ _ (localIdx_globalIdx_val hk hm hmk j₁ t₁)
      (by simp [localIdx_globalIdx_val hk hm hmk j₁ t₂])
  · have hcond : blockIdx hk hm (globalIdx hm hmk j₁ t₁) ≠ blockIdx hk hm (globalIdx hm hmk j₂ t₂) := by
      rw [hb1, hb2]; exact hj
    simp only [hcond, hj, ↓reduceDIte]

lemma blockDiagMat_apply_globalIdx_same {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    (A : ∀ j : Fin m, Matrix (Fin (blockLen k m j.val)) (Fin (blockLen k m j.val)) ℝ)
    (j : Fin m) (t₁ t₂ : Fin (blockLen k m j.val)) :
    blockDiagMat hk hm A (globalIdx hm hmk j t₁) (globalIdx hm hmk j t₂) = A j t₁ t₂ := by
  rw [blockDiagMat_apply_globalIdx hk hm hmk A j j t₁ t₂]
  simp

lemma matrix_ext_globalIdx {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    {X Y : Matrix (Fin k) (Fin k) ℝ}
    (h : ∀ (j₁ j₂ : Fin m) (t₁ : Fin (blockLen k m j₁.val)) (t₂ : Fin (blockLen k m j₂.val)),
      X (globalIdx hm hmk j₁ t₁) (globalIdx hm hmk j₂ t₂) =
      Y (globalIdx hm hmk j₁ t₁) (globalIdx hm hmk j₂ t₂)) : X = Y := by
  ext i₁ i₂
  rw [← globalIdx_blockIdx_localIdx hk hm hmk i₁, ← globalIdx_blockIdx_localIdx hk hm hmk i₂]
  exact h _ _ _ _

lemma blockDiagMat_transpose {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    (A : ∀ j : Fin m, Matrix (Fin (blockLen k m j.val)) (Fin (blockLen k m j.val)) ℝ) :
    (blockDiagMat hk hm A)ᵀ = blockDiagMat hk hm (fun j => (A j)ᵀ) := by
  apply matrix_ext_globalIdx hk hm hmk
  intro j₁ j₂ t₁ t₂
  simp only [Matrix.transpose_apply]
  rw [blockDiagMat_apply_globalIdx hk hm hmk A j₂ j₁ t₂ t₁,
      blockDiagMat_apply_globalIdx hk hm hmk (fun j => (A j)ᵀ) j₁ j₂ t₁ t₂]
  by_cases hj : j₁ = j₂
  · subst hj; simp
  · have hj' : j₂ ≠ j₁ := Ne.symm hj
    simp [hj, hj']

lemma blockDiagMat_mul {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    (A B : ∀ j : Fin m, Matrix (Fin (blockLen k m j.val)) (Fin (blockLen k m j.val)) ℝ) :
    blockDiagMat hk hm A * blockDiagMat hk hm B = blockDiagMat hk hm (fun j => A j * B j) := by
  apply matrix_ext_globalIdx hk hm hmk
  intro j₁ j₂ t₁ t₂
  rw [Matrix.mul_apply, sum_fin_eq_sum_blocks hk hm hmk]
  rw [blockDiagMat_apply_globalIdx hk hm hmk (fun j => A j * B j) j₁ j₂ t₁ t₂]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceDIte, Fin.cast_refl]
    rw [Finset.sum_eq_single j₁]
    · simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro t _
      rw [blockDiagMat_apply_globalIdx_same, blockDiagMat_apply_globalIdx_same]
      rfl
    · intro j _ hne
      apply Finset.sum_eq_zero; intro t _
      rw [blockDiagMat_apply_globalIdx hk hm hmk A j₁ j t₁ t]
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ j₁) h
  · simp only [hj, ↓reduceDIte]
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro t _
    rw [blockDiagMat_apply_globalIdx hk hm hmk A j₁ j t₁ t,
        blockDiagMat_apply_globalIdx hk hm hmk B j j₂ t t₂]
    by_cases h1 : j₁ = j
    · subst h1; simp [hj]
    · simp [h1]

lemma blockDiagMat_one {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k) :
    blockDiagMat hk hm (fun _ => (1 : Matrix _ _ ℝ)) = 1 := by
  apply matrix_ext_globalIdx hk hm hmk
  intro j₁ j₂ t₁ t₂
  rw [blockDiagMat_apply_globalIdx hk hm hmk _ j₁ j₂ t₁ t₂]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceDIte, Fin.cast_refl, Matrix.one_apply]
    have hiff : t₁ = t₂ ↔ globalIdx hm hmk j₁ t₁ = globalIdx hm hmk j₁ t₂ := by
      constructor
      · intro h; rw [h]
      · intro h; ext; have := congrArg Fin.val h; simp only [globalIdx] at this; omega
    by_cases ht : t₁ = t₂
    · simp [ht]
    · simp [ht, mt hiff.mpr ht]
  · simp only [hj, ↓reduceDIte, Matrix.one_apply]
    have hne : globalIdx hm hmk j₁ t₁ ≠ globalIdx hm hmk j₂ t₂ := fun h => by
      have := congrArg (blockIdx hk hm) h
      rw [blockIdx_globalIdx, blockIdx_globalIdx] at this
      exact hj this
    simp [hne]

lemma blockDiagMat_sub {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    (A B : ∀ j : Fin m, Matrix (Fin (blockLen k m j.val)) (Fin (blockLen k m j.val)) ℝ) :
    blockDiagMat hk hm A - blockDiagMat hk hm B = blockDiagMat hk hm (fun j => A j - B j) := by
  apply matrix_ext_globalIdx hk hm hmk
  intro j₁ j₂ t₁ t₂
  simp only [Matrix.sub_apply]
  rw [blockDiagMat_apply_globalIdx hk hm hmk A j₁ j₂ t₁ t₂,
      blockDiagMat_apply_globalIdx hk hm hmk B j₁ j₂ t₁ t₂,
      blockDiagMat_apply_globalIdx hk hm hmk (fun j => A j - B j) j₁ j₂ t₁ t₂]
  by_cases hj : j₁ = j₂
  · subst hj; simp
  · simp [hj]

lemma blockDiagMat_inv {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    (A : ∀ j : Fin m, Matrix (Fin (blockLen k m j.val)) (Fin (blockLen k m j.val)) ℝ)
    (hdet : ∀ j : Fin m, IsUnit (A j).det) :
    (blockDiagMat hk hm A)⁻¹ = blockDiagMat hk hm (fun j => (A j)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [blockDiagMat_mul hk hm hmk]
  have h1 : (fun j : Fin m => A j * (A j)⁻¹) = (fun _ => (1 : Matrix _ _ ℝ)) := by
    funext j; exact Matrix.mul_nonsing_inv (A j) (hdet j)
  rw [h1, blockDiagMat_one hk hm hmk]

lemma blockDiagMat_posDef {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    (A : ∀ j : Fin m, Matrix (Fin (blockLen k m j.val)) (Fin (blockLen k m j.val)) ℝ)
    (hA : ∀ j : Fin m, (A j).PosDef) :
    (blockDiagMat hk hm A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · change (blockDiagMat hk hm A)ᵀ = blockDiagMat hk hm A
    rw [blockDiagMat_transpose hk hm hmk]
    congr 1; funext j; exact (hA j).isHermitian
  · intro v hv
    have hquad : star v ⬝ᵥ (blockDiagMat hk hm A).mulVec v =
        ∑ j : Fin m,
          let vj : Fin (blockLen k m j.val) → ℝ := fun t => v (globalIdx hm hmk j t)
          star vj ⬝ᵥ (A j).mulVec vj := by
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      rw [sum_fin_eq_sum_blocks hk hm hmk]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro t₁ _
      congr 1
      rw [sum_fin_eq_sum_blocks hk hm hmk, Finset.sum_eq_single j]
      · apply Finset.sum_congr rfl; intro t₂ _
        rw [blockDiagMat_apply_globalIdx_same]
      · intro j' _ hne
        apply Finset.sum_eq_zero; intro t₂ _
        rw [blockDiagMat_apply_globalIdx hk hm hmk A j j' t₁ t₂]
        simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hquad]
    have hnn : ∀ j : Fin m,
        0 ≤ (let vj : Fin (blockLen k m j.val) → ℝ := fun t => v (globalIdx hm hmk j t)
             star vj ⬝ᵥ (A j).mulVec vj) := by
      intro j
      set vj : Fin (blockLen k m j.val) → ℝ := fun t => v (globalIdx hm hmk j t)
      by_cases hvj : vj = 0
      · simp [hvj]
      · exact ((Matrix.posDef_iff_dotProduct_mulVec.mp (hA j)).2 hvj).le
    have hex : ∃ i : Fin k, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    let j₀ := blockIdx hk hm i₀
    let vj₀ : Fin (blockLen k m j₀.val) → ℝ := fun t => v (globalIdx hm hmk j₀ t)
    have hvj₀ : vj₀ ≠ 0 := fun h => by
      have h0 := congrFun h (localIdx hk hm i₀)
      simp only [vj₀, j₀, globalIdx_blockIdx_localIdx, Pi.zero_apply] at h0
      exact hi₀ h0
    have hpos₀ : 0 < star vj₀ ⬝ᵥ (A j₀).mulVec vj₀ :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp (hA j₀)).2 hvj₀
    exact lt_of_lt_of_le hpos₀ (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j₀))

lemma blockDiagMat_trace {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k)
    (A : ∀ j : Fin m, Matrix (Fin (blockLen k m j.val)) (Fin (blockLen k m j.val)) ℝ) :
    (blockDiagMat hk hm A).trace = ∑ j : Fin m, (A j).trace := by
  simp only [Matrix.trace, Matrix.diag]
  rw [sum_fin_eq_sum_blocks hk hm hmk]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro t _
  exact blockDiagMat_apply_globalIdx_same hk hm hmk A j t t

/-! ### Sublist Restriction and Inter-Sublist Kernel Loss Bound -/

/-- Restriction of a `WeakBands k` list to block `j : Fin m` of the balanced partition. -/
def WeakBands.subBlock {k m : ℕ} (W : WeakBands k) (hm : 0 < m) (hmk : m ≤ k) (j : Fin m) :
    WeakBands (blockLen k m j.val) where
  a t := W.a (globalIdx hm hmk j t)
  b t := W.b (globalIdx hm hmk j t)
  hab _ := W.hab _
  hweak t₁ t₂ h := W.hweak _ _ ((globalIdx_lt_iff hm hmk j j t₁ t₂).mpr (Or.inr ⟨rfl, h⟩))

/-- Increasing the gap between two disjoint intervals decreases `endpointDiff` (since
`endpointDiff a b c' d = ∫_a^b ∫_{c'}^d 1/(t - s)`). -/
lemma endpointDiff_shift_antitone {a b c' d Δ : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c') (hcd : c' ≤ d) (hΔ : 0 ≤ Δ) :
    endpointDiff a b (c' + Δ) (d + Δ) ≤ endpointDiff a b c' d := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · simp
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [endpointDiff]
  rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · simp [endpointDiff]
  let φ : ℝ → ℝ := fun x => endpointDiff a b (c' + x) (d + x)
  have hcont : ContinuousOn φ (Icc 0 Δ) := by
    apply Continuous.continuousOn
    unfold φ endpointDiff g
    fun_prop
  have hg_deriv : ∀ u : ℝ, 0 < u → HasDerivAt g (Real.log u + 1) u := fun u hu => by
    have h1 := (hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')
    simp only [id_eq] at h1
    have h2 : 1 * Real.log u + u * u⁻¹ = Real.log u + 1 := by
      rw [one_mul, mul_inv_cancel₀ hu.ne']
    rw [h2] at h1
    exact h1
  have hderiv : ∀ x ∈ Ioo 0 Δ, HasDerivAt φ
      (Real.log (d + x - a) - Real.log (d + x - b) -
       Real.log (c' + x - a) + Real.log (c' + x - b)) x := fun x hx => by
    have h1 : 0 < d + x - a := by linarith [hx.1]
    have h2 : 0 < d + x - b := by linarith [hx.1]
    have h3 : 0 < c' + x - a := by linarith [hx.1]
    have h4 : 0 < c' + x - b := by linarith [hx.1]
    have hlin : ∀ r s : ℝ, HasDerivAt (fun t : ℝ => r + t - s) 1 x := fun r s => by
      simpa using ((hasDerivAt_id x).const_add r).sub_const s
    have hd1 : HasDerivAt (fun t => g (d + t - a)) (Real.log (d + x - a) + 1) x := by
      have h := (hg_deriv (d + x - a) h1).comp x (hlin d a)
      rw [mul_one] at h; exact h
    have hd2 : HasDerivAt (fun t => g (d + t - b)) (Real.log (d + x - b) + 1) x := by
      have h := (hg_deriv (d + x - b) h2).comp x (hlin d b)
      rw [mul_one] at h; exact h
    have hd3 : HasDerivAt (fun t => g (c' + t - a)) (Real.log (c' + x - a) + 1) x := by
      have h := (hg_deriv (c' + x - a) h3).comp x (hlin c' a)
      rw [mul_one] at h; exact h
    have hd4 : HasDerivAt (fun t => g (c' + t - b)) (Real.log (c' + x - b) + 1) x := by
      have h := (hg_deriv (c' + x - b) h4).comp x (hlin c' b)
      rw [mul_one] at h; exact h
    have hcomb : HasDerivAt (fun t => g (d + t - a) - g (d + t - b) - g (c' + t - a) + g (c' + t - b))
        ((Real.log (d + x - a) + 1) - (Real.log (d + x - b) + 1) -
         (Real.log (c' + x - a) + 1) + (Real.log (c' + x - b) + 1)) x :=
      ((hd1.sub hd2).sub hd3).add hd4
    have hval : (Real.log (d + x - a) + 1) - (Real.log (d + x - b) + 1) -
        (Real.log (c' + x - a) + 1) + (Real.log (c' + x - b) + 1) =
        Real.log (d + x - a) - Real.log (d + x - b) -
        Real.log (c' + x - a) + Real.log (c' + x - b) := by ring
    rw [hval] at hcomb
    exact hcomb
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hΔ_pos hcont hderiv
  have h1 : 0 < d + ξ - a := by linarith [hξ.1]
  have h2 : 0 < d + ξ - b := by linarith [hξ.1]
  have h3 : 0 < c' + ξ - a := by linarith [hξ.1]
  have h4 : 0 < c' + ξ - b := by linarith [hξ.1]
  have hprod : (d + ξ - a) * (c' + ξ - b) ≤ (d + ξ - b) * (c' + ξ - a) := by
    nlinarith [hab_lt, hcd_lt]
  have hlog : Real.log ((d + ξ - a) * (c' + ξ - b)) ≤ Real.log ((d + ξ - b) * (c' + ξ - a)) :=
    Real.log_le_log (mul_pos h1 h4) hprod
  rw [Real.log_mul h1.ne' h4.ne', Real.log_mul h2.ne' h3.ne'] at hlog
  have hneg : Real.log (d + ξ - a) - Real.log (d + ξ - b) -
      Real.log (c' + ξ - a) + Real.log (c' + ξ - b) ≤ 0 := by linarith
  have hdiff : φ Δ - φ 0 =
      (Real.log (d + ξ - a) - Real.log (d + ξ - b) -
       Real.log (c' + ξ - a) + Real.log (c' + ξ - b)) * Δ := by
    rw [hslope, sub_zero, div_mul_cancel₀ _ hΔ_pos.ne']
  have hφle : φ Δ ≤ φ 0 := by nlinarith
  simpa [φ] using hφle

/-- Inter-sublist kernel loss bound (lines 5798–5808):
closing gaps and telescoping contiguous blocks yields
`∑_{blockIdx i₁ < blockIdx i₂} endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) ≤ r * log m`. -/
lemma cross_sublist_loss_le {k m : ℕ} (W : WeakBands k) (hk : 0 < k) (hm : 0 < m) (hmk : m ≤ k) :
    (∑ i₁ : Fin k, ∑ i₂ : Fin k,
      if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
        endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂)
      else 0) ≤ W.totalWidth * Real.log (m : ℝ) := by
  -- Step 1: Close gaps: for `i₁ < i₂`, `endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) ≤
  --   endpointDiff (W.contLeft i₁) (W.contRight i₁) (W.contLeft i₂) (W.contRight i₂)`.
  have hclose : ∀ i₁ i₂ : Fin k, i₁ < i₂ →
      endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) ≤
        endpointDiff (W.contLeft i₁) (W.contRight i₁) (W.contLeft i₂) (W.contRight i₂) := by
    intro i₁ i₂ hlt
    have hgap_ge : W.contLeft i₂ - W.contRight i₁ ≤ W.a i₂ - W.b i₁ := by
      have h1 : W.contLeft i₂ - W.contRight i₁ =
          ∑ ℓ : Fin k, if i₁.val < ℓ.val ∧ ℓ.val < i₂.val then intervalWidth W.a W.b ℓ else 0 := by
        dsimp only [WeakBands.contLeft, WeakBands.contRight]
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro ℓ _
        by_cases h1 : ℓ < i₂ <;> by_cases h2 : ℓ ≤ i₁
        · have hnot : ¬ (i₁.val < ℓ.val ∧ ℓ.val < i₂.val) := by
            have : ℓ.val ≤ i₁.val := h2; omega
          simp only [h1, h2, hnot, ↓reduceIte, sub_self]
        · have hyes : i₁.val < ℓ.val ∧ ℓ.val < i₂.val := by
            have : ℓ.val < i₂.val := h1
            have : ¬ ℓ.val ≤ i₁.val := h2
            omega
          simp only [h1, h2, hyes, and_self, ↓reduceIte, sub_zero]
        · exfalso; exact h1 (lt_of_le_of_lt h2 hlt)
        · have hnot : ¬ (i₁.val < ℓ.val ∧ ℓ.val < i₂.val) := by
            have : ¬ ℓ.val < i₂.val := h1; omega
          simp only [h1, h2, hnot, ↓reduceIte, sub_self]
      rw [h1]
      -- Telescope `W.a i₂ - W.b i₁ ≥ ∑_{i₁ < ℓ < i₂} (W.b ℓ - W.a ℓ)` by induction on `i₂.val - i₁.val`.
      let aN : ℕ → ℝ := fun n => if hn : n < k then W.a ⟨n, hn⟩ else 0
      let bN : ℕ → ℝ := fun n => if hn : n < k then W.b ⟨n, hn⟩ else 0
      have hind : ∀ n (hn : n < k), i₁.val < n →
          (∑ ℓ ∈ Finset.Ioo i₁.val n, (bN ℓ - aN ℓ)) ≤ aN n - bN i₁.val := by
        intro n
        induction n with
        | zero => intro _ h; omega
        | succ n ih =>
          intro hn hlt'
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt') with heq | hgt
          · have hempty : Finset.Ioo i₁.val (n + 1) = ∅ := by
              ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
            rw [hempty, Finset.sum_empty]
            simp only [aN, bN, hn, i₁.isLt, ↓reduceDIte]
            have hstep : W.b i₁ ≤ W.a ⟨n + 1, hn⟩ :=
              W.hweak i₁ ⟨n + 1, hn⟩ (by change i₁.val < n + 1; omega)
            linarith
          · have hsplit : Finset.Ioo i₁.val (n + 1) = insert n (Finset.Ioo i₁.val n) := by
              ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
            have hnot : n ∉ Finset.Ioo i₁.val n := by simp
            rw [hsplit, Finset.sum_insert hnot]
            have hn' : n < k := by omega
            have hprev := ih hn' hgt
            have hstep : bN n ≤ aN (n + 1) := by
              simp only [aN, bN, hn, hn', ↓reduceDIte]
              exact W.hweak ⟨n, hn'⟩ ⟨n + 1, hn⟩ (by change n < n + 1; omega)
            linarith
      have hsum_eq : (∑ ℓ : Fin k, if i₁.val < ℓ.val ∧ ℓ.val < i₂.val then intervalWidth W.a W.b ℓ else 0) =
          ∑ ℓ ∈ Finset.Ioo i₁.val i₂.val, (bN ℓ - aN ℓ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun ℓ : Fin k => ℓ.val) ?_ ?_ ?_ ?_
        · intro ℓ hℓ; rcases (Finset.mem_filter.mp hℓ).2 with ⟨h1, h2⟩; exact Finset.mem_Ioo.mpr ⟨h1, h2⟩
        · intro ℓ₁ _ ℓ₂ _ heq; exact Fin.ext heq
        · intro n hn; rcases Finset.mem_Ioo.mp hn with ⟨h1, h2⟩
          exact ⟨⟨n, lt_trans h2 i₂.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
        · intro ℓ _; simp [aN, bN, ℓ.isLt, intervalWidth]
      rw [hsum_eq]
      have hbd := hind i₂.val i₂.isLt hlt
      simpa [aN, bN, i₁.isLt, i₂.isLt] using hbd
    set Δ : ℝ := (W.a i₂ - W.b i₁) - (W.contLeft i₂ - W.contRight i₁)
    have hΔ : 0 ≤ Δ := sub_nonneg.mpr hgap_ge
    have htrans : endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) =
        endpointDiff (W.contLeft i₁) (W.contRight i₁) (W.contLeft i₂ + Δ) (W.contRight i₂ + Δ) := by
      have hw1 : W.contRight i₁ - W.contLeft i₁ = W.b i₁ - W.a i₁ := by
        rw [W.contRight_eq_contLeft_add]; simp [intervalWidth]
      have hw2 : W.contRight i₂ - W.contLeft i₂ = W.b i₂ - W.a i₂ := by
        rw [W.contRight_eq_contLeft_add]; simp [intervalWidth]
      have hΔdef : Δ = (W.a i₂ - W.b i₁) - (W.contLeft i₂ - W.contRight i₁) := rfl
      have e1 : W.b i₂ - W.a i₁ = W.contRight i₂ + Δ - W.contLeft i₁ := by linarith
      have e2 : W.b i₂ - W.b i₁ = W.contRight i₂ + Δ - W.contRight i₁ := by linarith
      have e3 : W.a i₂ - W.a i₁ = W.contLeft i₂ + Δ - W.contLeft i₁ := by linarith
      have e4 : W.a i₂ - W.b i₁ = W.contLeft i₂ + Δ - W.contRight i₁ := by linarith
      dsimp only [endpointDiff]
      rw [e1, e2, e3, e4]
    rw [htrans]
    have h1 : W.contLeft i₁ ≤ W.contRight i₁ := by
      rw [W.contRight_eq_contLeft_add]; linarith [W.width_pos i₁]
    have h2 : W.contRight i₁ ≤ W.contLeft i₂ := by
      have hi1 : i₁.val + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) i₂.isLt
      rw [← W.contLeft_succ_eq_contRight hi1]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun ℓ hℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (Finset.mem_filter.mp hℓ).2 (Nat.succ_le_of_lt hlt)⟩)
        (fun ℓ _ _ => (W.width_pos ℓ).le)
    have h3 : W.contLeft i₂ ≤ W.contRight i₂ := by
      rw [W.contRight_eq_contLeft_add]; linarith [W.width_pos i₂]
    exact endpointDiff_shift_antitone h1 h2 h3 hΔ
  -- Step 2: Telescope contiguous block endpoints `B_E j` to `g(r) - ∑ j, g(r_j)`.
  let E_R : ℕ → ℝ := fun n => if hn : n < k then W.contLeft ⟨n, hn⟩ else W.totalWidth
  have hE_zero : E_R 0 = 0 := by simp [E_R, hk, W.contLeft_zero hk]
  have hE_k : E_R k = W.totalWidth := by simp [E_R]
  have hE_left : ∀ i : Fin k, E_R i.val = W.contLeft i := fun i => by simp [E_R, i.isLt]
  have hE_right : ∀ i : Fin k, E_R (i.val + 1) = W.contRight i := fun i => by
    by_cases h : i.val + 1 < k
    · simp only [E_R, h, ↓reduceDIte]; exact W.contLeft_succ_eq_contRight h
    · have hilast : i = ⟨k - 1, Nat.sub_lt hk one_pos⟩ := by
        ext; dsimp only; have := i.isLt; omega
      rw [show E_R (i.val + 1) = W.totalWidth by simp [E_R, h], hilast, W.contRight_last hk]
  let B_E : ℕ → ℝ := fun j => E_R (blockStart k m j)
  have hB_zero : B_E 0 = 0 := by simp [B_E, blockStart_zero, hE_zero]
  have hB_m : B_E m = W.totalWidth := by simp [B_E, blockStart_self k hm, hE_k]
  have hB_diff : ∀ j : Fin m, B_E (j.val + 1) - B_E j.val = (W.subBlock hm hmk j).totalWidth := by
    intro j
    have htele : ∑ n ∈ Finset.Ico (blockStart k m j.val) (blockStart k m (j.val + 1)),
        (E_R (n + 1) - E_R n) = B_E (j.val + 1) - B_E j.val :=
      Finset.sum_Ico_sub E_R (blockStart_step_lt hm hmk j.val).le
    rw [← htele]
    dsimp only [WeakBands.totalWidth, WeakBands.subBlock]
    symm
    refine Finset.sum_nbij (fun t : Fin (blockLen k m j.val) => blockStart k m j.val + t.val) ?_ ?_ ?_ ?_
    · intro t _
      exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
        rw [← blockStart_add_blockLen hm hmk j.val]; exact Nat.add_lt_add_left t.isLt _⟩
    · intro t₁ _ t₂ _ heq; ext; dsimp only at heq; omega
    · intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
      have hlen : n - blockStart k m j.val < blockLen k m j.val := by
        unfold blockLen; omega
      exact ⟨⟨n - blockStart k m j.val, hlen⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro t _
      let i := globalIdx hm hmk j t
      have hi : i.val = blockStart k m j.val + t.val := rfl
      rw [← hi, hE_left i, hE_right i, W.contRight_eq_contLeft_add i]
      have hw : intervalWidth (fun t => W.a (globalIdx hm hmk j t))
          (fun t => W.b (globalIdx hm hmk j t)) t = intervalWidth W.a W.b i := rfl
      rw [hw]; ring
  have hblock_tele : ∀ j₁ j₂ : Fin m,
      (∑ t₁ : Fin (blockLen k m j₁.val), ∑ t₂ : Fin (blockLen k m j₂.val),
        endpointDiff (W.contLeft (globalIdx hm hmk j₁ t₁)) (W.contRight (globalIdx hm hmk j₁ t₁))
          (W.contLeft (globalIdx hm hmk j₂ t₂)) (W.contRight (globalIdx hm hmk j₂ t₂))) =
      endpointDiff (B_E j₁.val) (B_E (j₁.val + 1)) (B_E j₂.val) (B_E (j₂.val + 1)) := by
    intro j₁ j₂
    have hinner : ∀ u w : ℝ,
        (∑ t₂ : Fin (blockLen k m j₂.val),
          endpointDiff u w (W.contLeft (globalIdx hm hmk j₂ t₂)) (W.contRight (globalIdx hm hmk j₂ t₂))) =
        endpointDiff u w (B_E j₂.val) (B_E (j₂.val + 1)) := by
      intro u w
      have h1 : (∑ t₂ : Fin (blockLen k m j₂.val),
            endpointDiff u w (W.contLeft (globalIdx hm hmk j₂ t₂)) (W.contRight (globalIdx hm hmk j₂ t₂))) =
          ∑ n ∈ Finset.Ico (blockStart k m j₂.val) (blockStart k m (j₂.val + 1)),
            ((g (E_R (n + 1) - u) - g (E_R (n + 1) - w)) - (g (E_R n - u) - g (E_R n - w))) := by
        refine Finset.sum_nbij (fun t₂ : Fin (blockLen k m j₂.val) => blockStart k m j₂.val + t₂.val)
          ?_ ?_ ?_ ?_
        · intro t₂ _
          exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
            rw [← blockStart_add_blockLen hm hmk j₂.val]; exact Nat.add_lt_add_left t₂.isLt _⟩
        · intro t₁ _ t₂ _ heq; ext; dsimp only at heq; omega
        · intro n hn; rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
          exact ⟨⟨n - blockStart k m j₂.val, by unfold blockLen; omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        · intro t₂ _
          let i := globalIdx hm hmk j₂ t₂
          have hi : i.val = blockStart k m j₂.val + t₂.val := rfl
          rw [← hi, hE_left i, hE_right i]; simp only [endpointDiff]; ring
      rw [h1, Finset.sum_Ico_sub (f := fun n => g (E_R n - u) - g (E_R n - w))
          (blockStart_step_lt hm hmk j₂.val).le]
      simp only [endpointDiff, B_E]; ring
    simp_rw [hinner]
    have h2 : (∑ t₁ : Fin (blockLen k m j₁.val),
          endpointDiff (W.contLeft (globalIdx hm hmk j₁ t₁)) (W.contRight (globalIdx hm hmk j₁ t₁))
            (B_E j₂.val) (B_E (j₂.val + 1))) =
        ∑ n ∈ Finset.Ico (blockStart k m j₁.val) (blockStart k m (j₁.val + 1)),
          ((g (B_E j₂.val - E_R (n + 1)) - g (B_E (j₂.val + 1) - E_R (n + 1))) -
           (g (B_E j₂.val - E_R n) - g (B_E (j₂.val + 1) - E_R n))) := by
      refine Finset.sum_nbij (fun t₁ : Fin (blockLen k m j₁.val) => blockStart k m j₁.val + t₁.val)
        ?_ ?_ ?_ ?_
      · intro t₁ _
        exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
          rw [← blockStart_add_blockLen hm hmk j₁.val]; exact Nat.add_lt_add_left t₁.isLt _⟩
      · intro t₁ _ t₂ _ heq; ext; dsimp only at heq; omega
      · intro n hn; rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
        exact ⟨⟨n - blockStart k m j₁.val, by unfold blockLen; omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro t₁ _
        let i := globalIdx hm hmk j₁ t₁
        have hi : i.val = blockStart k m j₁.val + t₁.val := rfl
        rw [← hi, hE_left i, hE_right i]; simp only [endpointDiff]; ring
    rw [h2, Finset.sum_Ico_sub
        (f := fun n => g (B_E j₂.val - E_R n) - g (B_E (j₂.val + 1) - E_R n))
        (blockStart_step_lt hm hmk j₁.val).le]
    simp only [endpointDiff, B_E]; ring
  have hsum_blocks : (∑ i₁ : Fin k, ∑ i₂ : Fin k,
        if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
          endpointDiff (W.contLeft i₁) (W.contRight i₁) (W.contLeft i₂) (W.contRight i₂)
        else 0) =
      g W.totalWidth - ∑ j : Fin m, g (W.subBlock hm hmk j).totalWidth := by
    rw [sum_fin_eq_sum_blocks hk hm hmk]
    simp_rw [sum_fin_eq_sum_blocks hk hm hmk]
    have hcollapse : (∑ j₁ : Fin m, ∑ t₁ : Fin (blockLen k m j₁.val),
          ∑ j₂ : Fin m, ∑ t₂ : Fin (blockLen k m j₂.val),
            if blockIdx hk hm (globalIdx hm hmk j₁ t₁) < blockIdx hk hm (globalIdx hm hmk j₂ t₂) then
              endpointDiff (W.contLeft (globalIdx hm hmk j₁ t₁)) (W.contRight (globalIdx hm hmk j₁ t₁))
                (W.contLeft (globalIdx hm hmk j₂ t₂)) (W.contRight (globalIdx hm hmk j₂ t₂))
            else 0) =
        ∑ j₁ : Fin m, ∑ j₂ : Fin m,
          if j₁ < j₂ then
            endpointDiff (B_E j₁.val) (B_E (j₁.val + 1)) (B_E j₂.val) (B_E (j₂.val + 1))
          else 0 := by
      apply Finset.sum_congr rfl; intro j₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j₂ _
      simp_rw [blockIdx_globalIdx hk hm hmk]
      by_cases hj : j₁ < j₂
      · simp only [hj, ↓reduceIte]; exact hblock_tele j₁ j₂
      · simp only [hj, ↓reduceIte, Finset.sum_const_zero]
    rw [hcollapse, Finset.sum_comm]
    have hinner_m : ∀ j₂ : Fin m,
        (∑ j₁ : Fin m, if j₁ < j₂ then
          endpointDiff (B_E j₁.val) (B_E (j₁.val + 1)) (B_E j₂.val) (B_E (j₂.val + 1)) else 0) =
        g (B_E (j₂.val + 1)) - g (B_E j₂.val) - g (W.subBlock hm hmk j₂).totalWidth := by
      intro j₂
      rw [← Finset.sum_filter]
      have h1 : (∑ j₁ ∈ Finset.univ.filter (· < j₂),
            endpointDiff (B_E j₁.val) (B_E (j₁.val + 1)) (B_E j₂.val) (B_E (j₂.val + 1))) =
          ∑ n ∈ Finset.Ico 0 j₂.val,
            ((g (B_E j₂.val - B_E (n + 1)) - g (B_E (j₂.val + 1) - B_E (n + 1))) -
             (g (B_E j₂.val - B_E n) - g (B_E (j₂.val + 1) - B_E n))) := by
        refine Finset.sum_nbij (fun j₁ : Fin m => j₁.val) ?_ ?_ ?_ ?_
        · intro j₁ hj₁; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hj₁).2⟩
        · intro j₁ _ j₂' _ heq; exact Fin.ext heq
        · intro n hn; rcases Finset.mem_Ico.mp hn with ⟨_, h2⟩
          exact ⟨⟨n, lt_trans h2 j₂.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
        · intro j₁ _; simp only [endpointDiff]; ring
      rw [h1, Finset.sum_Ico_sub
          (f := fun n => g (B_E j₂.val - B_E n) - g (B_E (j₂.val + 1) - B_E n))
          (Nat.zero_le _), hB_zero, sub_self, g_zero, sub_zero, sub_zero, ← hB_diff j₂]
      ring
    simp_rw [hinner_m, Finset.sum_sub_distrib]
    congr 1
    have htele_m : (∑ j : Fin m, (g (B_E (j.val + 1)) - g (B_E j.val))) =
        g (B_E m) - g (B_E 0) := by
      have h1 : (∑ j : Fin m, (g (B_E (j.val + 1)) - g (B_E j.val))) =
          ∑ n ∈ Finset.Ico 0 m, (g (B_E (n + 1)) - g (B_E n)) := by
        refine Finset.sum_nbij (fun j : Fin m => j.val) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, j.isLt⟩
        · intro j₁ _ j₂ _ heq; exact Fin.ext heq
        · intro n hn; exact ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1, Finset.sum_Ico_sub (fun n => g (B_E n)) (Nat.zero_le m)]
    rw [← Finset.sum_sub_distrib, htele_m, hB_m, hB_zero, g_zero, sub_zero]
  -- Step 3: Concavity / Gibbs inequality `g(r) - ∑ g(r_j) ≤ r * log m`.
  have hr_sum : ∑ j : Fin m, (W.subBlock hm hmk j).totalWidth = W.totalWidth := by
    dsimp only [WeakBands.totalWidth, WeakBands.subBlock]
    exact (sum_fin_eq_sum_blocks hk hm hmk (intervalWidth W.a W.b)).symm
  have hgibbs : g W.totalWidth - ∑ j : Fin m, g (W.subBlock hm hmk j).totalWidth ≤
      W.totalWidth * Real.log (m : ℝ) := by
    have hr_pos : 0 < W.totalWidth := W.totalWidth_pos hk
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hdiff : g W.totalWidth - ∑ j : Fin m, g (W.subBlock hm hmk j).totalWidth -
        W.totalWidth * Real.log (m : ℝ) =
        ∑ j : Fin m, (W.subBlock hm hmk j).totalWidth *
          Real.log (W.totalWidth / ((m : ℝ) * (W.subBlock hm hmk j).totalWidth)) := by
      have h1 : g W.totalWidth = ∑ j : Fin m, (W.subBlock hm hmk j).totalWidth * Real.log W.totalWidth := by
        rw [← Finset.sum_mul, hr_sum]; rfl
      have h2 : W.totalWidth * Real.log (m : ℝ) =
          ∑ j : Fin m, (W.subBlock hm hmk j).totalWidth * Real.log (m : ℝ) := by
        rw [← Finset.sum_mul, hr_sum]
      rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      have hrj : 0 < (W.subBlock hm hmk j).totalWidth :=
        (W.subBlock hm hmk j).totalWidth_pos (blockLen_pos hm hmk j.val)
      rw [Real.log_div hr_pos.ne' (mul_pos hm_pos hrj).ne', Real.log_mul hm_pos.ne' hrj.ne']
      simp only [g]; ring
    have hle0 : ∑ j : Fin m, (W.subBlock hm hmk j).totalWidth *
          Real.log (W.totalWidth / ((m : ℝ) * (W.subBlock hm hmk j).totalWidth)) ≤ 0 := by
      calc ∑ j : Fin m, (W.subBlock hm hmk j).totalWidth *
            Real.log (W.totalWidth / ((m : ℝ) * (W.subBlock hm hmk j).totalWidth))
          ≤ ∑ j : Fin m, (W.subBlock hm hmk j).totalWidth *
            (W.totalWidth / ((m : ℝ) * (W.subBlock hm hmk j).totalWidth) - 1) := by
            apply Finset.sum_le_sum; intro j _
            have hrj : 0 < (W.subBlock hm hmk j).totalWidth :=
              (W.subBlock hm hmk j).totalWidth_pos (blockLen_pos hm hmk j.val)
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos hr_pos (mul_pos hm_pos hrj))) hrj.le
        _ = ∑ j : Fin m, (W.totalWidth / (m : ℝ) - (W.subBlock hm hmk j).totalWidth) := by
            apply Finset.sum_congr rfl; intro j _
            have hrj : 0 < (W.subBlock hm hmk j).totalWidth :=
              (W.subBlock hm hmk j).totalWidth_pos (blockLen_pos hm hmk j.val)
            field_simp [hm_pos.ne', hrj.ne']
        _ = (m : ℝ) * (W.totalWidth / (m : ℝ)) - W.totalWidth := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hr_sum]
        _ = 0 := by field_simp [hm_pos.ne']; ring
    linarith
  calc (∑ i₁ : Fin k, ∑ i₂ : Fin k,
        if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
          endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂)
        else 0)
      ≤ ∑ i₁ : Fin k, ∑ i₂ : Fin k,
        if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
          endpointDiff (W.contLeft i₁) (W.contRight i₁) (W.contLeft i₂) (W.contRight i₂)
        else 0 := by
        apply Finset.sum_le_sum; intro i₁ _
        apply Finset.sum_le_sum; intro i₂ _
        split_ifs with h
        · exact hclose i₁ i₂ (blockIdx_lt_imp_lt hk hm hmk h)
        · exact le_rfl
    _ = g W.totalWidth - ∑ j : Fin m, g (W.subBlock hm hmk j).totalWidth := hsum_blocks
    _ ≤ W.totalWidth * Real.log (m : ℝ) := hgibbs

/-- Dividing a long list into `min M k` balanced sublists (lines 5782–5816):
for any `k ≥ 1`, `M ≥ 1`, `N ≥ k`, split index `s`, and scale `Z > 0`, with `h_M = ⌊(N - 1) / M⌋`,
direct sums of `lem_A7_spacing` matrices on the sublists produce admissible `(G, K, U, Uinv, L)`
satisfying `eq:A7-quad` and
`P₀ - P(L, U) + Tr G / (2 Z²) ≤ (r / 2) * (log M + (1 + h_M (√(2 Z² + h_M²) + h_M)) / Z²)`. -/
theorem lem_A7_divided {k : ℕ} (W : WeakBands k) (hk : 0 < k) (s : ℕ)
    {M N : ℕ} (hM : 1 ≤ M) (hkN : k ≤ N) {Z : ℝ} (hZ : 0 < Z) :
    let hM_val : ℕ := (N - 1) / M
    ∃ (G K U Uinv L : Matrix (Fin k) (Fin k) ℝ),
      G.PosDef ∧
      (G - K * G⁻¹ * K).PosDef ∧
      G = Uinvᵀ * Uinv ∧
      U * Uinv = 1 ∧
      G - K * G⁻¹ * K = Lᵀ * L ∧
      (∀ i j, U i j ≠ 0 → i = j ∨ blockOrderU s i j) ∧
      (∀ i j, L i j ≠ 0 → i = j ∨ blockOrderL s i j) ∧
      (∀ z : ℂ,
        (∑ i : Fin k, ∑ j : Fin k,
            (starRingEnd ℂ (signedVec s z i) * (G i j : ℂ) * signedVec s z j
             - signedVec s z i * (K i j : ℂ) * signedVec s z j)).re =
          W.totalWidth * Complex.normSq z) ∧
      targetP0 W.a W.b - factorLogSum s W.a W.b L U + G.trace / (2 * Z ^ 2) ≤
        (W.totalWidth / 2) *
          (Real.log (M : ℝ) +
            (1 + (hM_val : ℝ) *
              (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) / Z ^ 2) := by
  intro hM_val
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM
  let m : ℕ := min M k
  have hm : 0 < m := lt_min hM_pos hk
  have hmk : m ≤ k := min_le_right M k
  have hmM : m ≤ M := min_le_left M k
  -- Apply `lem_A7_spacing` on each sublist `j : Fin m` with induced split index `s - blockStart k m j`.
  have hsub : ∀ j : Fin m,
      ∃ (Gj Kj Uj Uinvj Lj : Matrix (Fin (blockLen k m j.val)) (Fin (blockLen k m j.val)) ℝ),
        Gj.PosDef ∧
        (Gj - Kj * Gj⁻¹ * Kj).PosDef ∧
        Gj = Uinvjᵀ * Uinvj ∧
        Uj * Uinvj = 1 ∧
        Gj - Kj * Gj⁻¹ * Kj = Ljᵀ * Lj ∧
        (∀ t₁ t₂, Uj t₁ t₂ ≠ 0 → t₁ = t₂ ∨ blockOrderU (s - blockStart k m j.val) t₁ t₂) ∧
        (∀ t₁ t₂, Lj t₁ t₂ ≠ 0 → t₁ = t₂ ∨ blockOrderL (s - blockStart k m j.val) t₁ t₂) ∧
        (∀ z : ℂ,
          (∑ t₁, ∑ t₂,
              (starRingEnd ℂ (signedVec (s - blockStart k m j.val) z t₁) * (Gj t₁ t₂ : ℂ) *
                signedVec (s - blockStart k m j.val) z t₂
               - signedVec (s - blockStart k m j.val) z t₁ * (Kj t₁ t₂ : ℂ) *
                signedVec (s - blockStart k m j.val) z t₂)).re =
            (W.subBlock hm hmk j).totalWidth * Complex.normSq z) ∧
        targetP0 (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b -
            factorLogSum (s - blockStart k m j.val) (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b Lj Uj +
            Gj.trace / (2 * Z ^ 2) ≤
          ((W.subBlock hm hmk j).totalWidth / (2 * Z ^ 2)) *
            (1 + ((blockLen k m j.val - 1 : ℕ) : ℝ) *
              (Real.sqrt (2 * Z ^ 2 + ((blockLen k m j.val - 1 : ℕ) : ℝ) ^ 2) +
               ((blockLen k m j.val - 1 : ℕ) : ℝ))) := fun j =>
    lem_A7_spacing (W.subBlock hm hmk j) (blockLen_pos hm hmk j.val) (s - blockStart k m j.val) hZ
  choose Gblk Kblk Ublk Uinvblk Lblk hGpos hSchurpos hGU hUinv hSchurL hUsupp hLsupp hquad_blk hbd_blk using hsub
  let G := blockDiagMat hk hm Gblk
  let K := blockDiagMat hk hm Kblk
  let U := blockDiagMat hk hm Ublk
  let Uinv := blockDiagMat hk hm Uinvblk
  let L := blockDiagMat hk hm Lblk
  have hGdet : ∀ j : Fin m, IsUnit (Gblk j).det := fun j =>
    isUnit_iff_ne_zero.mpr (hGpos j).det_pos.ne'
  have hGinv : G⁻¹ = blockDiagMat hk hm (fun j => (Gblk j)⁻¹) :=
    blockDiagMat_inv hk hm hmk Gblk hGdet
  have hSchur_eq : G - K * G⁻¹ * K = blockDiagMat hk hm (fun j => Gblk j - Kblk j * (Gblk j)⁻¹ * Kblk j) := by
    dsimp only [G, K]
    rw [hGinv, blockDiagMat_mul hk hm hmk, blockDiagMat_mul hk hm hmk, blockDiagMat_sub hk hm hmk]
  -- Helper: induced sign-split predicate matches global split predicate.
  have hsplit_iff : ∀ (j : Fin m) (t : Fin (blockLen k m j.val)),
      t.val < s - blockStart k m j.val ↔ (globalIdx hm hmk j t).val < s := fun j t => by
    simp only [globalIdx]; omega
  refine ⟨G, K, U, Uinv, L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact blockDiagMat_posDef hk hm hmk Gblk hGpos
  · rw [hSchur_eq]; exact blockDiagMat_posDef hk hm hmk _ hSchurpos
  · dsimp only [G, Uinv]; rw [blockDiagMat_transpose hk hm hmk, blockDiagMat_mul hk hm hmk]
    congr 1; funext j; exact hGU j
  · dsimp only [U, Uinv]; rw [blockDiagMat_mul hk hm hmk]
    have h1 : (fun j : Fin m => Ublk j * Uinvblk j) = fun _ => (1 : Matrix _ _ ℝ) := funext hUinv
    rw [h1, blockDiagMat_one hk hm hmk]
  · rw [hSchur_eq]; dsimp only [L]
    rw [blockDiagMat_transpose hk hm hmk, blockDiagMat_mul hk hm hmk]
    congr 1; funext j; exact hSchurL j
  · -- Triangular support of `U` in `blockOrderU s`.
    intro i₁ i₂ hne
    have hU : ∀ (j₁ j₂ : Fin m) (t₁ : Fin (blockLen k m j₁.val)) (t₂ : Fin (blockLen k m j₂.val)),
        U (globalIdx hm hmk j₁ t₁) (globalIdx hm hmk j₂ t₂) ≠ 0 →
        globalIdx hm hmk j₁ t₁ = globalIdx hm hmk j₂ t₂ ∨
        blockOrderU s (globalIdx hm hmk j₁ t₁) (globalIdx hm hmk j₂ t₂) := by
      intro j₁ j₂ t₁ t₂ hne'
      dsimp only [U] at hne'
      rw [blockDiagMat_apply_globalIdx hk hm hmk Ublk j₁ j₂ t₁ t₂] at hne'
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceDIte, Fin.cast_refl] at hne'
        rcases hUsupp j₁ t₁ t₂ hne' with rfl | hord
        · exact Or.inl rfl
        · right
          rcases hord with ⟨h1, h2, hlt⟩ | ⟨h1, h2, hlt⟩
          · exact Or.inl ⟨(hsplit_iff j₁ t₁).mp h1, (hsplit_iff j₁ t₂).mp h2,
              (globalIdx_lt_iff hm hmk j₁ j₁ t₁ t₂).mpr (Or.inr ⟨rfl, hlt⟩)⟩
          · exact Or.inr ⟨not_lt.mp (mt (hsplit_iff j₁ t₁).mpr (not_lt.mpr h1)),
              not_lt.mp (mt (hsplit_iff j₁ t₂).mpr (not_lt.mpr h2)),
              (globalIdx_lt_iff hm hmk j₁ j₁ t₂ t₁).mpr (Or.inr ⟨rfl, hlt⟩)⟩
      · simp [hj] at hne'
    rw [← globalIdx_blockIdx_localIdx hk hm hmk i₁, ← globalIdx_blockIdx_localIdx hk hm hmk i₂] at hne ⊢
    exact hU _ _ _ _ hne
  · -- Triangular support of `L` in `blockOrderL s`.
    intro i₁ i₂ hne
    have hL : ∀ (j₁ j₂ : Fin m) (t₁ : Fin (blockLen k m j₁.val)) (t₂ : Fin (blockLen k m j₂.val)),
        L (globalIdx hm hmk j₁ t₁) (globalIdx hm hmk j₂ t₂) ≠ 0 →
        globalIdx hm hmk j₁ t₁ = globalIdx hm hmk j₂ t₂ ∨
        blockOrderL s (globalIdx hm hmk j₁ t₁) (globalIdx hm hmk j₂ t₂) := by
      intro j₁ j₂ t₁ t₂ hne'
      dsimp only [L] at hne'
      rw [blockDiagMat_apply_globalIdx hk hm hmk Lblk j₁ j₂ t₁ t₂] at hne'
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceDIte, Fin.cast_refl] at hne'
        rcases hLsupp j₁ t₁ t₂ hne' with rfl | hord
        · exact Or.inl rfl
        · right
          rcases hord with ⟨h1, h2, hlt⟩ | ⟨h1, h2, hlt⟩
          · exact Or.inl ⟨(hsplit_iff j₁ t₁).mp h1, (hsplit_iff j₁ t₂).mp h2,
              (globalIdx_lt_iff hm hmk j₁ j₁ t₂ t₁).mpr (Or.inr ⟨rfl, hlt⟩)⟩
          · exact Or.inr ⟨not_lt.mp (mt (hsplit_iff j₁ t₁).mpr (not_lt.mpr h1)),
              not_lt.mp (mt (hsplit_iff j₁ t₂).mpr (not_lt.mpr h2)),
              (globalIdx_lt_iff hm hmk j₁ j₁ t₁ t₂).mpr (Or.inr ⟨rfl, hlt⟩)⟩
      · simp [hj] at hne'
    rw [← globalIdx_blockIdx_localIdx hk hm hmk i₁, ← globalIdx_blockIdx_localIdx hk hm hmk i₂] at hne ⊢
    exact hL _ _ _ _ hne
  · -- Quadratic identity adds over blocks!
    intro z
    rw [sum_fin_eq_sum_blocks hk hm hmk]
    simp_rw [sum_fin_eq_sum_blocks hk hm hmk]
    rw [Complex.re_sum]
    have hblk_quad : ∀ j : Fin m,
        (∑ t₁ : Fin (blockLen k m j.val), ∑ j₂ : Fin m, ∑ t₂ : Fin (blockLen k m j₂.val),
            (starRingEnd ℂ (signedVec s z (globalIdx hm hmk j t₁)) *
                (G (globalIdx hm hmk j t₁) (globalIdx hm hmk j₂ t₂) : ℂ) *
                signedVec s z (globalIdx hm hmk j₂ t₂)
             - signedVec s z (globalIdx hm hmk j t₁) *
                (K (globalIdx hm hmk j t₁) (globalIdx hm hmk j₂ t₂) : ℂ) *
                signedVec s z (globalIdx hm hmk j₂ t₂))).re =
        (W.subBlock hm hmk j).totalWidth * Complex.normSq z := by
      intro j
      have heq_in : ∀ t₁ : Fin (blockLen k m j.val),
          (∑ j₂ : Fin m, ∑ t₂ : Fin (blockLen k m j₂.val),
              (starRingEnd ℂ (signedVec s z (globalIdx hm hmk j t₁)) *
                  (G (globalIdx hm hmk j t₁) (globalIdx hm hmk j₂ t₂) : ℂ) *
                  signedVec s z (globalIdx hm hmk j₂ t₂)
               - signedVec s z (globalIdx hm hmk j t₁) *
                  (K (globalIdx hm hmk j t₁) (globalIdx hm hmk j₂ t₂) : ℂ) *
                  signedVec s z (globalIdx hm hmk j₂ t₂))) =
          ∑ t₂ : Fin (blockLen k m j.val),
              (starRingEnd ℂ (signedVec (s - blockStart k m j.val) z t₁) * (Gblk j t₁ t₂ : ℂ) *
                  signedVec (s - blockStart k m j.val) z t₂
               - signedVec (s - blockStart k m j.val) z t₁ * (Kblk j t₁ t₂ : ℂ) *
                  signedVec (s - blockStart k m j.val) z t₂) := by
        intro t₁
        rw [Finset.sum_eq_single j]
        · apply Finset.sum_congr rfl; intro t₂ _
          have hs1 : signedVec s z (globalIdx hm hmk j t₁) = signedVec (s - blockStart k m j.val) z t₁ := by
            simp only [signedVec, hsplit_iff]
          have hs2 : signedVec s z (globalIdx hm hmk j t₂) = signedVec (s - blockStart k m j.val) z t₂ := by
            simp only [signedVec, hsplit_iff]
          dsimp only [G, K]
          rw [hs1, hs2, blockDiagMat_apply_globalIdx_same, blockDiagMat_apply_globalIdx_same]
        · intro j₂ _ hne
          apply Finset.sum_eq_zero; intro t₂ _
          dsimp only [G, K]
          rw [blockDiagMat_apply_globalIdx hk hm hmk Gblk j j₂ t₁ t₂,
              blockDiagMat_apply_globalIdx hk hm hmk Kblk j j₂ t₁ t₂]
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [heq_in]
      exact hquad_blk j z
    simp_rw [hblk_quad, ← Finset.sum_mul]
    congr 1
    dsimp only [WeakBands.totalWidth, WeakBands.subBlock]
    exact (sum_fin_eq_sum_blocks hk hm hmk (intervalWidth W.a W.b)).symm
  · -- Combine per-block spacing bounds with the cross-sublist kernel loss!
    have hP0_split : targetP0 W.a W.b =
        (∑ j : Fin m, targetP0 (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b) +
        (1 / 2) * ∑ i₁ : Fin k, ∑ i₂ : Fin k,
          if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
            endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0 := by
      simp only [targetP0, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hg_sum : ∑ i : Fin k, g (intervalWidth W.a W.b i) =
          ∑ j : Fin m, ∑ t : Fin (blockLen k m j.val),
            g (intervalWidth (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b t) :=
        sum_fin_eq_sum_blocks hk hm hmk (fun i => g (intervalWidth W.a W.b i))
      have hpair_split : (∑ i₁ : Fin k, ∑ i₂ : Fin k,
            if i₁ < i₂ then endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) =
          (∑ j : Fin m, ∑ t₁ : Fin (blockLen k m j.val), ∑ t₂ : Fin (blockLen k m j.val),
            if t₁ < t₂ then
              endpointDiff ((W.subBlock hm hmk j).a t₁) ((W.subBlock hm hmk j).b t₁)
                ((W.subBlock hm hmk j).a t₂) ((W.subBlock hm hmk j).b t₂)
            else 0) +
          (∑ i₁ : Fin k, ∑ i₂ : Fin k,
            if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
              endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) := by
        -- Split `i₁ < i₂` into `blockIdx i₁ = blockIdx i₂ ∧ i₁ < i₂` and `blockIdx i₁ < blockIdx i₂`.
        have hpart : (∑ i₁ : Fin k, ∑ i₂ : Fin k,
              if i₁ < i₂ then endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) =
            (∑ i₁ : Fin k, ∑ i₂ : Fin k,
              if blockIdx hk hm i₁ = blockIdx hk hm i₂ ∧ i₁ < i₂ then
                endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) +
            (∑ i₁ : Fin k, ∑ i₂ : Fin k,
              if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
                endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i₁ _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i₂ _
          rcases lt_trichotomy (blockIdx hk hm i₁) (blockIdx hk hm i₂) with hlt | heq | hgt
          · have hlt' : i₁ < i₂ := blockIdx_lt_imp_lt hk hm hmk hlt
            simp [hlt, hlt', hlt.ne]
          · simp [heq]
          · have hnot : ¬ i₁ < i₂ := fun h => not_lt_of_ge (blockIdx_mono hk hm hmk h.le) hgt
            simp [hnot, hgt.ne', not_lt_of_ge hgt.le]
        rw [hpart]
        congr 1
        rw [sum_fin_eq_sum_blocks hk hm hmk]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro t₁ _
        rw [sum_fin_eq_sum_blocks hk hm hmk, Finset.sum_eq_single j]
        · apply Finset.sum_congr rfl; intro t₂ _
          rw [blockIdx_globalIdx, blockIdx_globalIdx]
          have hlt_iff : globalIdx hm hmk j t₁ < globalIdx hm hmk j t₂ ↔ t₁ < t₂ := by
            rw [globalIdx_lt_iff hm hmk j j t₁ t₂]; simp
          simp only [true_and, hlt_iff, WeakBands.subBlock]
        · intro j₂ _ hne
          apply Finset.sum_eq_zero; intro t₂ _
          rw [blockIdx_globalIdx, blockIdx_globalIdx]
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hg_sum, hpair_split]; ring
    have hP_split : factorLogSum s W.a W.b L U =
        ∑ j : Fin m, factorLogSum (s - blockStart k m j.val)
          (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b (Lblk j) (Ublk j) := by
      dsimp only [factorLogSum]
      rw [sum_fin_eq_sum_blocks hk hm hmk]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro t _
      dsimp only [L, U, WeakBands.subBlock]
      rw [blockDiagMat_apply_globalIdx_same, blockDiagMat_apply_globalIdx_same]
      simp only [hsplit_iff]
    have htr_split : G.trace = ∑ j : Fin m, (Gblk j).trace :=
      blockDiagMat_trace hk hm hmk Gblk
    have hsum_blk : ∑ j : Fin m,
          (targetP0 (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b -
           factorLogSum (s - blockStart k m j.val) (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b
             (Lblk j) (Ublk j) + (Gblk j).trace / (2 * Z ^ 2)) ≤
        (W.totalWidth / (2 * Z ^ 2)) *
          (1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) := by
      have hr_sum : ∑ j : Fin m, (W.subBlock hm hmk j).totalWidth = W.totalWidth := by
        dsimp only [WeakBands.totalWidth, WeakBands.subBlock]
        exact (sum_fin_eq_sum_blocks hk hm hmk (intervalWidth W.a W.b)).symm
      calc ∑ j : Fin m,
            (targetP0 (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b -
             factorLogSum (s - blockStart k m j.val) (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b
               (Lblk j) (Ublk j) + (Gblk j).trace / (2 * Z ^ 2))
          ≤ ∑ j : Fin m, ((W.subBlock hm hmk j).totalWidth / (2 * Z ^ 2)) *
              (1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) := by
            apply Finset.sum_le_sum; intro j _
            have hj_le : blockLen k m j.val - 1 ≤ hM_val :=
              (blockLen_sub_one_le hk hM_pos j.val).trans (Nat.div_le_div_right (by omega))
            have hj_leR : ((blockLen k m j.val - 1 : ℕ) : ℝ) ≤ (hM_val : ℝ) :=
              Nat.cast_le.mpr hj_le
            have hsqrt_le : Real.sqrt (2 * Z ^ 2 + ((blockLen k m j.val - 1 : ℕ) : ℝ) ^ 2) ≤
                Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) := by
              apply Real.sqrt_le_sqrt
              have : ((blockLen k m j.val - 1 : ℕ) : ℝ) ^ 2 ≤ (hM_val : ℝ) ^ 2 := by nlinarith
              linarith
            have hfac_le : 1 + ((blockLen k m j.val - 1 : ℕ) : ℝ) *
                  (Real.sqrt (2 * Z ^ 2 + ((blockLen k m j.val - 1 : ℕ) : ℝ) ^ 2) +
                   ((blockLen k m j.val - 1 : ℕ) : ℝ)) ≤
                1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ)) := by
              have hprod : ((blockLen k m j.val - 1 : ℕ) : ℝ) *
                    (Real.sqrt (2 * Z ^ 2 + ((blockLen k m j.val - 1 : ℕ) : ℝ) ^ 2) +
                     ((blockLen k m j.val - 1 : ℕ) : ℝ)) ≤
                  (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ)) :=
                mul_le_mul hj_leR (add_le_add hsqrt_le hj_leR) (by positivity) (Nat.cast_nonneg _)
              linarith
            have hrj_nn : 0 ≤ (W.subBlock hm hmk j).totalWidth / (2 * Z ^ 2) :=
              div_nonneg ((W.subBlock hm hmk j).totalWidth_pos (blockLen_pos hm hmk j.val)).le (by positivity)
            exact (hbd_blk j).trans (mul_le_mul_of_nonneg_left hfac_le hrj_nn)
        _ = (W.totalWidth / (2 * Z ^ 2)) *
              (1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) := by
            rw [← Finset.sum_mul, ← Finset.sum_div, hr_sum]
    have hcross := cross_sublist_loss_le W hk hm hmk
    have hlog_m : Real.log (m : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmM)
    have hcross_M : (1 / 2) * (∑ i₁ : Fin k, ∑ i₂ : Fin k,
          if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
            endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) ≤
        (W.totalWidth / 2) * Real.log (M : ℝ) := by
      have hr_nn : 0 ≤ W.totalWidth := (W.totalWidth_pos hk).le
      have h1 : W.totalWidth * Real.log (m : ℝ) ≤ W.totalWidth * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_m hr_nn
      linarith
    rw [hP0_split, hP_split, htr_split, Finset.sum_div]
    have hlhs_rearr : ((∑ j : Fin m, targetP0 (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b) +
          (1 / 2) * ∑ i₁ : Fin k, ∑ i₂ : Fin k,
            if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
              endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) -
          (∑ j : Fin m, factorLogSum (s - blockStart k m j.val)
            (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b (Lblk j) (Ublk j)) +
          (∑ j : Fin m, (Gblk j).trace / (2 * Z ^ 2)) =
        (∑ j : Fin m, (targetP0 (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b -
          factorLogSum (s - blockStart k m j.val) (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b
            (Lblk j) (Ublk j) + (Gblk j).trace / (2 * Z ^ 2))) +
        (1 / 2) * ∑ i₁ : Fin k, ∑ i₂ : Fin k,
          if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
            endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    have hrhs_rearr : (W.totalWidth / (2 * Z ^ 2)) *
          (1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) +
        (W.totalWidth / 2) * Real.log (M : ℝ) =
        (W.totalWidth / 2) * (Real.log (M : ℝ) +
          (1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) / Z ^ 2) := by
      ring
    linarith

/-- Local divided-list upper bound in the exact form of lines 5814–5815 of `spectral-main.tex`:
`A₀ + r (log Z + V / (2 Z²) - 1/2) + P₀ - P(L, U) + Tr G / (2 Z²) ≤
  A₀ + (r / 2) * (log(M Z²) + (1 + V + h_M (√(2 Z² + h_M²) + h_M)) / Z² - 1)`. -/
lemma lem_A7_divided_local_algebra {r A₀ V Z : ℝ} {M hM_val : ℕ}
    (hM : 1 ≤ M) (hZ : 0 < Z) {excess : ℝ}
    (hexcess : excess ≤ (r / 2) *
      (Real.log (M : ℝ) +
        (1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) / Z ^ 2)) :
    A₀ + r * (Real.log Z + V / (2 * Z ^ 2) - 1 / 2) + excess ≤
      A₀ + (r / 2) *
        (Real.log ((M : ℝ) * Z ^ 2) +
          (1 + V + (hM_val : ℝ) *
            (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) / Z ^ 2 - 1) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le one_pos hM)
  have hlog : Real.log ((M : ℝ) * Z ^ 2) = Real.log (M : ℝ) + 2 * Real.log Z := by
    rw [Real.log_mul hM_pos.ne' (pow_ne_zero 2 hZ.ne'), Real.log_pow]; ring
  rw [hlog]
  have hrhs : A₀ + r * (Real.log Z + V / (2 * Z ^ 2) - 1 / 2) +
      (r / 2) * (Real.log (M : ℝ) +
        (1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) / Z ^ 2) =
      A₀ + (r / 2) * (Real.log (M : ℝ) + 2 * Real.log Z +
        (1 + V + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) / Z ^ 2 - 1) := by
    field_simp [hZ.ne']; ring
  linarith

/-! ### Variance Averaging Across Embeddings and Signals (lines 5818–5842) -/

/-- Variance averaging identity (lines 5827–5842): when each label `σ : G` acts bijectively
on the finite nonempty set of embeddings `E`, the average over signals `α ∈ A` and embeddings
`ι ∈ E` of the width-weighted piece variances equals `R(J)` times the average variance. -/
theorem variance_averaging_eq {G A E : Type*} [Fintype A] [Fintype E]
    (act : G → E → E) (hbij : ∀ g : G, Function.Bijective (act g))
    (J : List (BandPiece G)) (var : A → E → ℝ) :
    (1 / ((Fintype.card A : ℝ) * (Fintype.card E : ℝ))) *
      (∑ α : A, ∑ ι : E, ∑ i : Fin J.length, (J.get i).width * var α (act (J.get i).label ι)) =
    R J * ((1 / ((Fintype.card A : ℝ) * (Fintype.card E : ℝ))) *
      ∑ α : A, ∑ ι : E, var α ι) := by
  have hswap : (∑ α : A, ∑ ι : E, ∑ i : Fin J.length, (J.get i).width * var α (act (J.get i).label ι)) =
      R J * (∑ α : A, ∑ ι : E, var α ι) := by
    have h1 : ∀ α : A,
        (∑ ι : E, ∑ i : Fin J.length, (J.get i).width * var α (act (J.get i).label ι)) =
        R J * (∑ ι : E, var α ι) := by
      intro α
      rw [Finset.sum_comm]
      dsimp only [R]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_bijective (act (J.get i).label) (hbij (J.get i).label) _ _ (fun _ => rfl)
    simp_rw [h1, ← Finset.mul_sum]
  rw [hswap]; ring

/-- Corollary: if the average variance over `(α, ι)` is `≤ Y^2`, then the averaged width-weighted
variance is `≤ R(J) * Y^2` (line 5840). -/
theorem variance_averaging_le {G A E : Type*} [Fintype A] [Fintype E]
    (act : G → E → E) (hbij : ∀ g : G, Function.Bijective (act g))
    (J : List (BandPiece G)) (var : A → E → ℝ) {Y : ℝ}
    (hvar : (1 / ((Fintype.card A : ℝ) * (Fintype.card E : ℝ))) *
        ∑ α : A, ∑ ι : E, var α ι ≤ Y ^ 2) :
    (1 / ((Fintype.card A : ℝ) * (Fintype.card E : ℝ))) *
      (∑ α : A, ∑ ι : E, ∑ i : Fin J.length, (J.get i).width * var α (act (J.get i).label ι)) ≤
    R J * Y ^ 2 := by
  rw [variance_averaging_eq act hbij J var]
  have hR_nn : 0 ≤ R J := Finset.sum_nonneg fun i _ => (J.get i).width_nonneg
  exact mul_le_mul_of_nonneg_left hvar hR_nn

/-! ### Adjustable Infimum `eq:A-adjustable`, Family Bound `eq:A7-family`, `C_*`, and `eq:A-fee` -/

/-- Number of auxiliary spacings per sublist: `h_M = ⌊(N - 1) / M⌋` (line 3335). -/
def hSublists (N M : ℕ) : ℕ := (N - 1) / M

/-- Bracket inside the adjustable infimum `eq:A-adjustable` (lines 3333–3335):
`log(M Z²) + (y² + h_M (√(2 Z² + h_M²) + h_M)) / Z² - 1`. -/
def adjustableBracket (N M : ℕ) (y Z : ℝ) : ℝ :=
  Real.log ((M : ℝ) * Z ^ 2) +
    (y ^ 2 + (hSublists N M : ℝ) *
      (Real.sqrt (2 * Z ^ 2 + (hSublists N M : ℝ) ^ 2) + (hSublists N M : ℝ))) / Z ^ 2 - 1

/-- Adjustable infimum `eq:A-adjustable` (lines 3331–3335):
`inf_{M ∈ ℤ_{≥1}, Z > 0} adjustableBracket N M y Z`. -/
def adjustableInf (N : ℕ) (y : ℝ) : ℝ :=
  sInf { t : ℝ | ∃ (M : ℕ) (Z : ℝ), 1 ≤ M ∧ 0 < Z ∧ t = adjustableBracket N M y Z }

/-- The universal constant `C_*` in `eq:A-fee` (lines 3326–3327):
`C_* = √((11 + 3 √17) / 2) * exp((√17 - 3) / 4)`. -/
def C_star : ℝ :=
  Real.sqrt ((11 + 3 * Real.sqrt 17) / 2) * Real.exp ((Real.sqrt 17 - 3) / 4)

lemma C_star_pos : 0 < C_star := by
  unfold C_star
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)

/-- Lower bound (lines 5848–5849): every expression in `eq:A-adjustable` is `≥ log(y²)`. -/
lemma adjustableBracket_ge_log_sq {N M : ℕ} (hM : 1 ≤ M) {y Z : ℝ} (hy : 0 < y) (hZ : 0 < Z) :
    Real.log (y ^ 2) ≤ adjustableBracket N M y Z := by
  unfold adjustableBracket
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM_ge1
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM_ge1
  have hlog_mul : Real.log ((M : ℝ) * Z ^ 2) = Real.log (M : ℝ) + Real.log (Z ^ 2) :=
    Real.log_mul hM_pos.ne' (sq_pos_of_pos hZ).ne'
  have hlog_ineq : Real.log (y ^ 2 / Z ^ 2) ≤ y ^ 2 / Z ^ 2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hy) (sq_pos_of_pos hZ))
  rw [Real.log_div (sq_pos_of_pos hy).ne' (sq_pos_of_pos hZ).ne'] at hlog_ineq
  have hnn : 0 ≤ ((hSublists N M : ℝ) *
      (Real.sqrt (2 * Z ^ 2 + (hSublists N M : ℝ) ^ 2) + (hSublists N M : ℝ))) / Z ^ 2 := by
    positivity
  have hsplit : (y ^ 2 + (hSublists N M : ℝ) *
        (Real.sqrt (2 * Z ^ 2 + (hSublists N M : ℝ) ^ 2) + (hSublists N M : ℝ))) / Z ^ 2 =
      y ^ 2 / Z ^ 2 + ((hSublists N M : ℝ) *
        (Real.sqrt (2 * Z ^ 2 + (hSublists N M : ℝ) ^ 2) + (hSublists N M : ℝ))) / Z ^ 2 :=
    add_div _ _ _
  rw [hlog_mul, hsplit]
  linarith

lemma adjustableInf_bddBelow (N : ℕ) {y : ℝ} (hy : 0 < y) :
    BddBelow { t : ℝ | ∃ (M : ℕ) (Z : ℝ), 1 ≤ M ∧ 0 < Z ∧ t = adjustableBracket N M y Z } := by
  refine ⟨Real.log (y ^ 2), ?_⟩
  rintro t ⟨M, Z, hM, hZ, rfl⟩
  exact adjustableBracket_ge_log_sq hM hy hZ

lemma adjustableInf_le {N M : ℕ} (hM : 1 ≤ M) {y Z : ℝ} (hy : 0 < y) (hZ : 0 < Z) :
    adjustableInf N y ≤ adjustableBracket N M y Z :=
  csInf_le (adjustableInf_bddBelow N hy) ⟨M, Z, hM, hZ, rfl⟩

lemma adjustableInf_ge_log_sq (N : ℕ) {y : ℝ} (hy : 0 < y) :
    Real.log (y ^ 2) ≤ adjustableInf N y := by
  have hne : Set.Nonempty
      { t : ℝ | ∃ (M : ℕ) (Z : ℝ), 1 ≤ M ∧ 0 < Z ∧ t = adjustableBracket N M y Z } :=
    ⟨adjustableBracket N 1 y 1, 1, 1, le_rfl, one_pos, rfl⟩
  apply le_csInf hne
  rintro t ⟨M, Z, hM, hZ, rfl⟩
  exact adjustableBracket_ge_log_sq hM hy hZ

/-- Family upper bound `eq:A7-family` (lines 5851–5857): for any `M ≥ 1` and `y > 0`,
`adjustableInf N y ≤ log(M * (y² + 2 h_M² + h_M √(2 y² + 4 h_M²)))`. -/
theorem adjustableInf_le_family {N M : ℕ} (hM : 1 ≤ M) {y : ℝ} (hy : 0 < y) :
    adjustableInf N y ≤
      Real.log ((M : ℝ) * (y ^ 2 + 2 * (hSublists N M : ℝ) ^ 2 +
        (hSublists N M : ℝ) * Real.sqrt (2 * y ^ 2 + 4 * (hSublists N M : ℝ) ^ 2))) := by
  set h : ℝ := (hSublists N M : ℝ)
  have hh_nn : 0 ≤ h := Nat.cast_nonneg _
  set R : ℝ := Real.sqrt (2 * y ^ 2 + 4 * h ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 2 * y ^ 2 + 4 * h ^ 2 := Real.sq_sqrt (by positivity)
  set Z2 : ℝ := y ^ 2 + 2 * h ^ 2 + h * R
  have hZ2_pos : 0 < Z2 := by positivity
  set Z : ℝ := Real.sqrt Z2
  have hZ_pos : 0 < Z := Real.sqrt_pos.mpr hZ2_pos
  have hZ_sq : Z ^ 2 = Z2 := Real.sq_sqrt hZ2_pos.le
  have hrad : Real.sqrt (2 * Z ^ 2 + h ^ 2) = R + h := by
    have hsq : 2 * Z ^ 2 + h ^ 2 = (R + h) ^ 2 := by
      rw [hZ_sq]; dsimp only [Z2]; nlinarith [hR_sq]
    rw [hsq, Real.sqrt_sq (by linarith)]
  have hbr : adjustableBracket N M y Z = Real.log ((M : ℝ) * Z2) := by
    unfold adjustableBracket
    change Real.log ((M : ℝ) * Z ^ 2) + (y ^ 2 + h * (Real.sqrt (2 * Z ^ 2 + h ^ 2) + h)) / Z ^ 2 - 1 =
      Real.log ((M : ℝ) * Z2)
    rw [hrad, hZ_sq]
    have hnum : y ^ 2 + h * (R + h + h) = Z2 := by dsimp only [Z2]; ring
    rw [hnum, div_self hZ2_pos.ne']
    ring
  rw [← hbr]
  exact adjustableInf_le hM hy hZ_pos

/-- Elementary convexity of `Real.exp` on `[0, 1]`:
`exp(λ θ) ≤ 1 - λ + λ exp θ` for all `λ ∈ [0, 1]` and `θ : ℝ`. -/
private lemma exp_mul_le_linear {lam θ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Real.exp (lam * θ) ≤ 1 - lam + lam * Real.exp θ := by
  have he1 : 1 - lam * θ ≤ Real.exp (-(lam * θ)) := by
    linarith [Real.add_one_le_exp (-(lam * θ))]
  have he2 : 1 + (1 - lam) * θ ≤ Real.exp ((1 - lam) * θ) := by
    linarith [Real.add_one_le_exp ((1 - lam) * θ)]
  have hcomb : 1 ≤ (1 - lam) * Real.exp (-(lam * θ)) + lam * Real.exp ((1 - lam) * θ) := by
    have h1' : (1 - lam) * (1 - lam * θ) ≤ (1 - lam) * Real.exp (-(lam * θ)) :=
      mul_le_mul_of_nonneg_left he1 (by linarith)
    have h2' : lam * (1 + (1 - lam) * θ) ≤ lam * Real.exp ((1 - lam) * θ) :=
      mul_le_mul_of_nonneg_left he2 h0
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (lam * θ)).le
  have hrew : ((1 - lam) * Real.exp (-(lam * θ)) + lam * Real.exp ((1 - lam) * θ)) *
        Real.exp (lam * θ) = 1 - lam + lam * Real.exp θ := by
    rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    have e1 : -(lam * θ) + lam * θ = 0 := by ring
    have e2 : (1 - lam) * θ + lam * θ = θ := by ring
    rw [e1, e2, Real.exp_zero, mul_one]
  linarith

/-- Exponent parameter `θ(a) = (√(4 + a⁻²) + a⁻¹ - a) / (2 a)` from line 5874. -/
def thetaParam (a : ℝ) : ℝ :=
  (Real.sqrt (4 + a⁻¹ ^ 2) + a⁻¹ - a) / (2 * a)

/-- One-parameter uniform bound `eq:A7-simple` (lines 5861–5883):
for any `N ≥ 1`, `y > 0`, and `a > 0`,
`adjustableInf N y ≤ log(y² + 2 a exp(θ(a)) (N - 1) y)`. -/
theorem adjustableInf_le_param {N : ℕ} (_hN : 1 ≤ N) {y a : ℝ} (hy : 0 < y) (ha : 0 < a) :
    adjustableInf N y ≤
      Real.log (y ^ 2 + 2 * a * Real.exp (thetaParam a) * ((N - 1 : ℕ) : ℝ) * y) := by
  set n : ℝ := ((N - 1 : ℕ) : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  let M : ℕ := max 1 ⌈a * n / y⌉₊
  have hM : 1 ≤ M := le_max_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le one_pos hM)
  have hM_ge : a * n / y ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hM_le : (M : ℝ) ≤ 1 + a * n / y := by
    rcases le_or_gt ⌈a * n / y⌉₊ 1 with hle | hgt
    · have hM1 : M = 1 := max_eq_left hle
      rw [hM1, Nat.cast_one]
      have : 0 ≤ a * n / y := by positivity
      linarith
    · have hMc : M = ⌈a * n / y⌉₊ := max_eq_right hgt.le
      rw [hMc]
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ a * n / y by positivity)
      linarith
  set b : ℝ := n / (M : ℝ)
  have hb_nn : 0 ≤ b := div_nonneg hn_nn hM_pos.le
  have hh_le_b : (hSublists N M : ℝ) ≤ b := by
    rw [le_div_iff₀ hM_pos]
    have hnat : hSublists N M * M ≤ N - 1 := Nat.div_mul_le_self (N - 1) M
    dsimp only [n]
    exact_mod_cast hnat
  have hb_le : b ≤ y / a := by
    have h1 : a * n ≤ (M : ℝ) * y := (div_le_iff₀ hy).mp hM_ge
    rw [div_le_div_iff₀ hM_pos ha]
    linarith
  have hab_le_y : a * b ≤ y := by
    have := mul_le_mul_of_nonneg_left hb_le ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  set Z2 : ℝ := y ^ 2 + a * b * y
  have hZ2_pos : 0 < Z2 := by positivity
  set Z : ℝ := Real.sqrt Z2
  have hZ_pos : 0 < Z := Real.sqrt_pos.mpr hZ2_pos
  have hZ_sq : Z ^ 2 = Z2 := Real.sq_sqrt hZ2_pos.le
  have hZ2_le : Z2 ≤ 2 * y ^ 2 := by nlinarith
  -- Step 1: Bound the algebraic fraction in `adjustableBracket` by `λ * θ(a)`.
  set lam : ℝ := 2 * a * b * y / Z2
  have hlam_nn : 0 ≤ lam := by positivity
  have hlam_le : lam ≤ 1 := by
    rw [div_le_one hZ2_pos]
    dsimp only [Z2]
    nlinarith
  have hsqrt_bd : Real.sqrt (2 * Z ^ 2 + (hSublists N M : ℝ) ^ 2) ≤
      y * Real.sqrt (4 + a⁻¹ ^ 2) := by
    have hh_le_ya : (hSublists N M : ℝ) ≤ y / a := hh_le_b.trans hb_le
    have hh_sq : (hSublists N M : ℝ) ^ 2 ≤ y ^ 2 * a⁻¹ ^ 2 := by
      have h1 : (hSublists N M : ℝ) ^ 2 ≤ (y / a) ^ 2 :=
        sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (hSublists N M)]) hh_le_ya
      simpa [div_eq_mul_inv, mul_pow] using h1
    have hrad_le : 2 * Z ^ 2 + (hSublists N M : ℝ) ^ 2 ≤ y ^ 2 * (4 + a⁻¹ ^ 2) := by
      rw [hZ_sq]; linarith
    calc Real.sqrt (2 * Z ^ 2 + (hSublists N M : ℝ) ^ 2)
        ≤ Real.sqrt (y ^ 2 * (4 + a⁻¹ ^ 2)) := Real.sqrt_le_sqrt hrad_le
      _ = Real.sqrt (y ^ 2) * Real.sqrt (4 + a⁻¹ ^ 2) := Real.sqrt_mul (sq_nonneg y) _
      _ = y * Real.sqrt (4 + a⁻¹ ^ 2) := by rw [Real.sqrt_sq hy.le]
  have hhh_le : (hSublists N M : ℝ) ≤ y * a⁻¹ := by
    simpa [div_eq_mul_inv] using hh_le_b.trans hb_le
  have hnum_bd : (hSublists N M : ℝ) *
        (Real.sqrt (2 * Z ^ 2 + (hSublists N M : ℝ) ^ 2) + (hSublists N M : ℝ)) ≤
      b * y * (Real.sqrt (4 + a⁻¹ ^ 2) + a⁻¹) := by
    have h1 := mul_le_mul hh_le_b (add_le_add hsqrt_bd hhh_le) (by positivity) hb_nn
    linarith
  have hfrac_le : (y ^ 2 + (hSublists N M : ℝ) *
        (Real.sqrt (2 * Z ^ 2 + (hSublists N M : ℝ) ^ 2) + (hSublists N M : ℝ))) / Z ^ 2 - 1 ≤
      lam * thetaParam a := by
    rw [hZ_sq] at hnum_bd ⊢
    have hrew1 : (y ^ 2 + (hSublists N M : ℝ) *
          (Real.sqrt (2 * Z2 + (hSublists N M : ℝ) ^ 2) + (hSublists N M : ℝ))) / Z2 - 1 =
        ((hSublists N M : ℝ) *
          (Real.sqrt (2 * Z2 + (hSublists N M : ℝ) ^ 2) + (hSublists N M : ℝ)) - a * b * y) / Z2 := by
      dsimp only [Z2]; field_simp [hZ2_pos.ne']; ring
    have hrew2 : lam * thetaParam a =
        (b * y * (Real.sqrt (4 + a⁻¹ ^ 2) + a⁻¹) - a * b * y) / Z2 := by
      dsimp only [lam, thetaParam]; field_simp [ha.ne', hZ2_pos.ne']
    rw [hrew1, hrew2]
    exact div_le_div_of_nonneg_right (by linarith) hZ2_pos.le
  -- Step 2: Apply convexity of `exp` to `M Z^2 exp(λ θ)` (`eq:A7-simple`).
  have hexp_bd : (M : ℝ) * Z2 * Real.exp (lam * thetaParam a) ≤
      y ^ 2 + 2 * a * Real.exp (thetaParam a) * n * y := by
    have h1 := mul_le_mul_of_nonneg_left (exp_mul_le_linear (θ := thetaParam a) hlam_nn hlam_le)
      (mul_pos hM_pos hZ2_pos).le
    have hMb : (M : ℝ) * b = n := mul_div_cancel₀ n hM_pos.ne'
    have h2 : (M : ℝ) * Z2 * (1 - lam + lam * Real.exp (thetaParam a)) =
        (M : ℝ) * y ^ 2 - a * n * y + 2 * a * Real.exp (thetaParam a) * n * y := by
      have hlamZ : Z2 * lam = 2 * a * b * y := mul_div_cancel₀ _ hZ2_pos.ne'
      calc (M : ℝ) * Z2 * (1 - lam + lam * Real.exp (thetaParam a))
          = (M : ℝ) * (Z2 - Z2 * lam + Z2 * lam * Real.exp (thetaParam a)) := by ring
        _ = (M : ℝ) * (y ^ 2 + a * b * y - 2 * a * b * y + 2 * a * b * y * Real.exp (thetaParam a)) := by
            rw [hlamZ]
        _ = (M : ℝ) * y ^ 2 - a * ((M : ℝ) * b) * y + 2 * a * Real.exp (thetaParam a) * ((M : ℝ) * b) * y := by
            ring
        _ = (M : ℝ) * y ^ 2 - a * n * y + 2 * a * Real.exp (thetaParam a) * n * y := by rw [hMb]
    have h3 : (M : ℝ) * y ^ 2 ≤ y ^ 2 + a * n * y := by
      have := mul_le_mul_of_nonneg_right hM_le (sq_nonneg y)
      have hdiv : (1 + a * n / y) * y ^ 2 = y ^ 2 + a * n * y := by
        field_simp [hy.ne']
      linarith
    linarith
  -- Step 3: Take logarithms and conclude!
  have hlog_step : adjustableBracket N M y Z ≤
      Real.log (y ^ 2 + 2 * a * Real.exp (thetaParam a) * n * y) := by
    have hpos_lhs : 0 < (M : ℝ) * Z2 * Real.exp (lam * thetaParam a) :=
      mul_pos (mul_pos hM_pos hZ2_pos) (Real.exp_pos _)
    calc adjustableBracket N M y Z
        ≤ Real.log ((M : ℝ) * Z ^ 2) + lam * thetaParam a := by
          unfold adjustableBracket; linarith
      _ = Real.log ((M : ℝ) * Z2 * Real.exp (lam * thetaParam a)) := by
          rw [hZ_sq, Real.log_mul (mul_pos hM_pos hZ2_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ Real.log (y ^ 2 + 2 * a * Real.exp (thetaParam a) * n * y) :=
          Real.log_le_log hpos_lhs hexp_bd
  exact (adjustableInf_le hM hy hZ_pos).trans hlog_step

/-- Exact evaluation of `2 a exp(θ(a))` at `a_* = √((11 + 3 √17) / 8)` yielding `C_*`
(lines 5884–5890). -/
lemma two_mul_aStar_exp_theta_eq_C_star :
    let aStar := Real.sqrt ((11 + 3 * Real.sqrt 17) / 8)
    0 < aStar ∧ 2 * aStar * Real.exp (thetaParam aStar) = C_star := by
  set s17 : ℝ := Real.sqrt 17
  have hs17_pos : 0 < s17 := Real.sqrt_pos.mpr (by norm_num)
  have hs17_sq : s17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  set aStar : ℝ := Real.sqrt ((11 + 3 * s17) / 8)
  have ha_pos : 0 < aStar := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : aStar ^ 2 = (11 + 3 * s17) / 8 := Real.sq_sqrt (by positivity)
  refine ⟨ha_pos, ?_⟩
  have h2a : 2 * aStar = Real.sqrt ((11 + 3 * s17) / 2) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * aStar by linarith)]
    congr 1; nlinarith [ha_sq]
  have hrad : Real.sqrt (4 * aStar ^ 2 + 1) = (3 + s17) / 2 := by
    have hsq : 4 * aStar ^ 2 + 1 = ((3 + s17) / 2) ^ 2 := by
      rw [ha_sq]; nlinarith [hs17_sq]
    rw [hsq, Real.sqrt_sq (by linarith)]
  have htheta : thetaParam aStar = (s17 - 3) / 4 := by
    unfold thetaParam
    have hscale : aStar * Real.sqrt (4 + aStar⁻¹ ^ 2) = Real.sqrt (4 * aStar ^ 2 + 1) := by
      nth_rw 1 [← Real.sqrt_sq ha_pos.le]
      rw [← Real.sqrt_mul (sq_nonneg aStar)]
      congr 1; field_simp [ha_pos.ne']
    have hrew : (Real.sqrt (4 + aStar⁻¹ ^ 2) + aStar⁻¹ - aStar) / (2 * aStar) =
        (Real.sqrt (4 * aStar ^ 2 + 1) + 1 - aStar ^ 2) / (2 * aStar ^ 2) := by
      have h1 : (Real.sqrt (4 + aStar⁻¹ ^ 2) + aStar⁻¹ - aStar) * aStar =
          Real.sqrt (4 * aStar ^ 2 + 1) + 1 - aStar ^ 2 := by
        have : aStar⁻¹ * aStar = 1 := inv_mul_cancel₀ ha_pos.ne'
        nlinarith [hscale, this]
      have hne1 : 2 * aStar ≠ 0 := by positivity
      have hne2 : 2 * aStar ^ 2 ≠ 0 := by positivity
      rw [div_eq_div_iff hne1 hne2]
      nlinarith [h1]
    rw [hrew, hrad, ha_sq]
    have hden_ne : 2 * ((11 + 3 * s17) / 8) ≠ 0 := by positivity
    rw [div_eq_iff hden_ne]
    nlinarith [hs17_sq]
  rw [h2a, htheta]; rfl

/-- Universal fee inequality `eq:A-fee` (lines 3323–3336 and 5889–5890):
for every `N ≥ 1` and `y > 0`,
`adjustableInf N y ≤ log(y² + C_* (N - 1) y)`. -/
theorem adjustableInf_le_fee {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 0 < y) :
    adjustableInf N y ≤ Real.log (y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y) := by
  obtain ⟨ha_pos, hC⟩ := two_mul_aStar_exp_theta_eq_C_star
  have h := adjustableInf_le_param hN hy ha_pos
  rwa [hC] at h

/-- Quantitative `O_N(1 / Y)` asymptotic for the fee logarithm (lines 3341–3349 & 5892–5901):
for `N ≥ 1`, `Y > 0`, and `y = √(1 + Y²)`:
`0 ≤ (1/2) log(y² + C_* (N - 1) y) - log Y ≤ (1 + C_* (N - 1) y) / (2 Y²)`. -/
theorem fee_log_asymptotic {N : ℕ} (_hN : 1 ≤ N) {Y : ℝ} (hY : 0 < Y) :
    let y := Real.sqrt (1 + Y ^ 2)
    0 ≤ (1 / 2) * Real.log (y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y) - Real.log Y ∧
    (1 / 2) * Real.log (y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y) - Real.log Y ≤
      (1 + C_star * ((N - 1 : ℕ) : ℝ) * y) / (2 * Y ^ 2) := by
  intro y
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by positivity)
  have hy_sq : y ^ 2 = 1 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have hY2_pos : 0 < Y ^ 2 := sq_pos_of_pos hY
  have harg_ge : Y ^ 2 ≤ y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y := by
    have hnn : 0 ≤ C_star * ((N - 1 : ℕ) : ℝ) * y :=
      mul_nonneg (mul_nonneg C_star_pos.le (Nat.cast_nonneg _)) hy_pos.le
    linarith
  have harg_pos : 0 < y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y := lt_of_lt_of_le hY2_pos harg_ge
  have hlogY : Real.log Y = (1 / 2) * Real.log (Y ^ 2) := by
    rw [Real.log_pow]; ring
  constructor
  · rw [hlogY]
    have := Real.log_le_log hY2_pos harg_ge
    linarith
  · rw [hlogY]
    have hdiff : (1 / 2) * Real.log (y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y) -
          (1 / 2) * Real.log (Y ^ 2) =
        (1 / 2) * Real.log ((y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y) / Y ^ 2) := by
      rw [Real.log_div harg_pos.ne' hY2_pos.ne']; ring
    rw [hdiff]
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos harg_pos hY2_pos)
    have hrew : (1 / 2) * ((y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y) / Y ^ 2 - 1) =
        (1 + C_star * ((N - 1 : ℕ) : ℝ) * y) / (2 * Y ^ 2) := by
      rw [hy_sq]; field_simp [hY.ne']; ring
    linarith

/-- Combined archimedean fee inequality and uniform `O_N(1 / Y)` error bound (Theorem `thm:A`,
Equations `eq:A-fee`, `eq:A-adjustable`, and lines 3341–3349) for `A_c` and `A_avg`. -/
theorem archimedean_fee_bound {G ι : Type*} [DecidableEq G] [Fintype ι]
    (conjOf : ι → G → G) (J : List (BandPiece G))
    {N : ℕ} (hN : 1 ≤ N) {Y : ℝ} (hY : 1 ≤ Y) :
    let y := Real.sqrt (1 + Y ^ 2)
    A_avg conjOf J + (R J / 2) * adjustableInf N y ≤
      A_avg conjOf J + (R J / 2) * Real.log (y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y) ∧
    0 ≤ (A_avg conjOf J + (R J / 2) * Real.log (y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y)) -
        (R J * Real.log Y + A_avg conjOf J) ∧
    (A_avg conjOf J + (R J / 2) * Real.log (y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y)) -
        (R J * Real.log Y + A_avg conjOf J) ≤
      R J * (1 / 2 + C_star * ((N - 1 : ℕ) : ℝ)) / Y := by
  intro y
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by positivity)
  have hR_nn : 0 ≤ R J := Finset.sum_nonneg fun i _ => (J.get i).width_nonneg
  have hfee := adjustableInf_le_fee hN hy_pos
  have hasym := fee_log_asymptotic hN hY_pos
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hfee (by linarith : 0 ≤ R J / 2)
    linarith
  · have hrew : (A_avg conjOf J + (R J / 2) * Real.log (y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y)) -
        (R J * Real.log Y + A_avg conjOf J) =
        R J * ((1 / 2) * Real.log (y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y) - Real.log Y) := by
      ring
    rw [hrew]
    exact mul_nonneg hR_nn hasym.1
  · have hy_le : y ≤ 2 * Y := by
      have hsq : 1 + Y ^ 2 ≤ (2 * Y) ^ 2 := by nlinarith
      calc y = Real.sqrt (1 + Y ^ 2) := rfl
        _ ≤ Real.sqrt ((2 * Y) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * Y := Real.sqrt_sq (by linarith)
    have hfrac : (1 + C_star * ((N - 1 : ℕ) : ℝ) * y) / (2 * Y ^ 2) ≤
        (1 / 2 + C_star * ((N - 1 : ℕ) : ℝ)) / Y := by
      have h1 : 1 + C_star * ((N - 1 : ℕ) : ℝ) * y ≤
          (1 + 2 * C_star * ((N - 1 : ℕ) : ℝ)) * Y := by
        have hCn_nn : 0 ≤ C_star * ((N - 1 : ℕ) : ℝ) :=
          mul_nonneg C_star_pos.le (Nat.cast_nonneg _)
        nlinarith
      have h2 : (1 + C_star * ((N - 1 : ℕ) : ℝ) * y) / (2 * Y ^ 2) ≤
          ((1 + 2 * C_star * ((N - 1 : ℕ) : ℝ)) * Y) / (2 * Y ^ 2) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have h3 : ((1 + 2 * C_star * ((N - 1 : ℕ) : ℝ)) * Y) / (2 * Y ^ 2) =
          (1 / 2 + C_star * ((N - 1 : ℕ) : ℝ)) / Y := by
        field_simp [hY_pos.ne']
      linarith
    have hrew : (A_avg conjOf J + (R J / 2) * Real.log (y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y)) -
        (R J * Real.log Y + A_avg conjOf J) =
        R J * ((1 / 2) * Real.log (y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y) - Real.log Y) := by
      ring
    rw [hrew]
    calc R J * ((1 / 2) * Real.log (y ^ 2 + C_star * ((N - 1 : ℕ) : ℝ) * y) - Real.log Y)
        ≤ R J * ((1 / 2 + C_star * ((N - 1 : ℕ) : ℝ)) / Y) :=
          mul_le_mul_of_nonneg_left (hasym.2.trans hfrac) hR_nn
      _ = R J * (1 / 2 + C_star * ((N - 1 : ℕ) : ℝ)) / Y := by ring

end BalancedPartitionAndFee

end TwoBand.Archimedean
