import TwoBand.Calibration.PeriodPackets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Error bounds for the intermediate period scale

A gap of size G in logarithmic coordinates allows an intermediate scale
with an exponential saving on both sides. The estimates are uniform in
both endpoints of the gap. A second exponential rate can be used for
the rounding error.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open Real Filter
open scoped Topology

/-- Intermediate scale at half of the guaranteed logarithmic gap. -/
def midScale (M' G : ℝ) : ℝ := M' * exp (G / 2)

theorem midScale_bounds {M' G M : ℝ} (hM' : 0 < M') (hsep : M' * exp G ≤ M) :
    0 < M ∧ 0 < midScale M' G ∧
    M' / midScale M' G = exp (-G / 2) ∧ midScale M' G / M ≤ exp (-G / 2) := by
  have hM : 0 < M := (mul_pos hM' (exp_pos G)).trans_le hsep
  refine ⟨hM, mul_pos hM' (exp_pos _), ?_, ?_⟩
  · rw [midScale, neg_div, exp_neg, div_mul_eq_div_div, div_self hM'.ne', one_div]
  · rw [div_le_iff₀ hM]
    calc
      midScale M' G = exp (-G / 2) * (M' * exp G) := by
        rw [midScale, mul_left_comm, ← exp_add, show -G / 2 + G = G / 2 by ring]
      _ ≤ exp (-G / 2) * M := mul_le_mul_of_nonneg_left hsep (exp_pos _).le

/-- The frequency cap on the entire lower band. -/
theorem midScale_span {M' G p T r : ℝ} (hM' : 0 < M')
    (hT : 0 ≤ T) (htop : T ≤ exp (G / 2) * log p) (hr : r ≤ M') :
    r * T ≤ midScale M' G * log p := by
  rw [midScale, mul_assoc]
  exact (mul_le_mul_of_nonneg_right hr hT).trans
    (mul_le_mul_of_nonneg_left htop hM'.le)

/-- Exponential decay wins against an arbitrary fixed real polynomial. -/
theorem polynomial_decay (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun G : ℝ => exp (-c * G) * P.eval G) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simpa only [Polynomial.eval_add, mul_add, add_zero] using hp.add hq
  | monomial n a =>
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) c hc
    have h : Tendsto (fun G : ℝ => a * (G ^ n * exp (-c * G))) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast, mul_zero] using ht.const_mul a
    refine h.congr fun G => ?_
    rw [Polynomial.eval_monomial]
    ring

theorem polynomial_decay_abs (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun G : ℝ => exp (-c * G) * |P.eval G|) atTop (𝓝 0) := by
  simpa only [abs_zero, abs_mul, abs_of_pos (exp_pos _)] using (polynomial_decay P hc).abs

/-- Uniform in the endpoints and the actual cost. No sign hypothesis on
the cost is needed for this one-sided bound. -/
theorem eventually_midScale_error (P : Polynomial ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ G : ℝ in atTop, ∀ {M' M A : ℝ}, 0 < M' → M' * exp G ≤ M →
      A ≤ P.eval G → midScale M' G / M * A < ε := by
  filter_upwards [(polynomial_decay_abs P (show (0:ℝ) < 1 / 2 by norm_num)).eventually
    (gt_mem_nhds hε)] with G hG
  intro M' M A hM' hsep hA
  obtain ⟨hM,hκ,_,hu⟩ := midScale_bounds hM' hsep
  rw [show -G / 2 = -(1 / 2 : ℝ) * G by ring] at hu
  exact ((mul_le_mul_of_nonneg_left (hA.trans (le_abs_self _)) (div_pos hκ hM).le).trans
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _))).trans_lt hG

theorem eventually_rounding_error (P : Polynomial ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ G : ℝ in atTop, ∀ {A : ℝ}, A ≤ P.eval G → exp (-c * G) * A < ε := by
  filter_upwards [(polynomial_decay P hc).eventually (gt_mem_nhds hε)] with G hG
  intro A hA
  exact (mul_le_mul_of_nonneg_left hA (exp_pos _).le).trans_lt hG

section Limits

variable {ι : Type*} {l : Filter ι} {G M' M A : ι → ℝ}

/-- The scale error tends to zero for moving endpoints and costs, provided
the gaps tend to infinity and a fixed polynomial bounds the absolute cost. -/
theorem tendsto_midScale_error (P : Polynomial ℝ) (hG : Tendsto G l atTop)
    (hM' : ∀ᶠ i in l, 0 < M' i) (hsep : ∀ᶠ i in l, M' i * exp (G i) ≤ M i)
    (hA : ∀ᶠ i in l, |A i| ≤ P.eval (G i)) :
    Tendsto (fun i => midScale (M' i) (G i) / M i * A i) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hG.eventually (eventually_midScale_error P hε), hM', hsep, hA]
    with i hi hm hs ha
  obtain ⟨hM,hκ,_,_⟩ := midScale_bounds hm hs
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (div_pos hκ hM)]
  exact hi hm hs ha

theorem tendsto_rounding_error (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c)
    (hG : Tendsto G l atTop) (hA : ∀ᶠ i in l, |A i| ≤ P.eval (G i)) :
    Tendsto (fun i => exp (-c * G i) * A i) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hG.eventually (eventually_rounding_error P hc hε), hA]
    with i hi ha
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (exp_pos _)]
  exact hi ha

end Limits

/-- Uniform error estimates with two arbitrary polynomial budgets. The gap
is chosen before the endpoints, height and actual errors. -/
theorem eventually_scale_and_rounding (P Q : Polynomial ℝ) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ G : ℝ in atTop, ∀ {M' M A D : ℝ}, 0 < M' → M' * exp G ≤ M →
      A ≤ P.eval G → D ≤ Q.eval G →
      midScale M' G / M * A + exp (-c * G) * D < ε := by
  filter_upwards [eventually_midScale_error P (half_pos hε),
    eventually_rounding_error Q hc (half_pos hε)] with _ hs hr
  intro _ _ _ _ hm hsep ha hd
  exact (add_lt_add (hs hm hsep ha) (hr hd)).trans_eq (add_halves ε)

/-- Convenient form with costs bounded by a constant times any fixed
power of one plus the logarithmic gap. -/
theorem eventually_midScale_pow (C : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ G : ℝ in atTop, ∀ {M' M A : ℝ}, 0 < M' → M' * exp G ≤ M →
      A ≤ C * (1 + G)^n → midScale M' G / M * A < ε := by
  filter_upwards [eventually_midScale_error (Polynomial.C C * (1 + Polynomial.X)^n) hε]
    with G hG
  intro M' M A hm hs ha
  exact hG hm hs (by simpa using ha)

theorem eventually_rounding_pow (C : ℝ) (n : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ G : ℝ in atTop, ∀ {A : ℝ}, A ≤ C * (1 + G)^n → exp (-c * G) * A < ε := by
  filter_upwards [eventually_rounding_error (Polynomial.C C * (1 + Polynomial.X)^n) hc hε]
    with G hG
  intro A ha
  exact hG (by simpa using ha)

end TwoBand.Calibration.Period
