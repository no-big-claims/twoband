import TwoBand.Calibration.PeriodScale

/-!
# Rapid decay of the period-transfer loss (§7.4)

We use natural-power limits for algebraic closure and prove equivalence with
the eventual inverse real-power estimate. This allows the number of transfers
to depend on the gap as long as a fixed polynomial bounds it.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open Real Filter
open scoped Topology

def Negligible (ρ : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, Tendsto (fun G : ℝ => ρ G * G ^ n) atTop (𝓝 0)

def loss (P Q : Polynomial ℝ) (ρ : ℝ → ℝ) (G : ℝ) :=
  exp (-G) + exp (-G / 2) * |P.eval G| + ρ G * |Q.eval G|

namespace Negligible

variable {ρ σ : ℝ → ℝ}

theorem tendsto_zero (h : Negligible ρ) : Tendsto ρ atTop (𝓝 0) := by
  simpa using h 0

theorem add (h : Negligible ρ) (k : Negligible σ) :
    Negligible (fun G => ρ G + σ G) := by
  intro n
  simpa only [add_mul, add_zero] using (h n).add (k n)

theorem of_eventually_le (h : Negligible ρ) (hs : ∀ᶠ G in atTop, |σ G| ≤ |ρ G|) :
    Negligible σ := by
  intro n
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp (h n))
  filter_upwards [hs] with G hG
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right hG (abs_nonneg _)

theorem mul_polynomial (h : Negligible ρ) (P : Polynomial ℝ) :
    Negligible (fun G => ρ G * P.eval G) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simpa only [Polynomial.eval_add, mul_add] using hp.add hq
  | monomial n a =>
    intro k
    have ht := (h (n+k)).const_mul a
    rw [mul_zero] at ht
    refine ht.congr fun G => ?_
    simp only [Polynomial.eval_monomial, pow_add]
    ring

theorem mul_abs_polynomial (h : Negligible ρ) (P : Polynomial ℝ) :
    Negligible (fun G => ρ G * |P.eval G|) :=
  (h.mul_polynomial P).of_eventually_le (.of_forall fun _ => by simp [abs_mul])

/-- An arbitrary multiplier is allowed, including an integer step count,
provided it is eventually polynomially bounded. -/
theorem mul_of_polynomial_bound (h : Negligible ρ) (P : Polynomial ℝ)
    (hs : ∀ᶠ G in atTop, |σ G| ≤ |P.eval G|) :
    Negligible (fun G => ρ G * σ G) := by
  apply (h.mul_polynomial P).of_eventually_le
  filter_upwards [hs] with G hG
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left hG (abs_nonneg _)

theorem mul_steps (h : Negligible ρ) (P : Polynomial ℝ) {steps : ℝ → ℕ}
    (hs : ∀ᶠ G in atTop, (steps G : ℝ) ≤ P.eval G) :
    Negligible (fun G => (steps G : ℝ) * ρ G) := by
  have hh : ∀ᶠ G in atTop, |(steps G : ℝ)| ≤ |P.eval G| := by
    filter_upwards [hs] with G hG
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hG.trans (le_abs_self _)
  simpa only [mul_comm] using h.mul_of_polynomial_bound P hh

theorem mul_rpow_tendsto (h : Negligible ρ) (a : ℝ) :
    Tendsto (fun G => ρ G * G ^ a) atTop (𝓝 0) := by
  obtain ⟨n,hn⟩ := exists_nat_gt a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp (h n))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with G hG
  have hg := zero_le_one.trans hG
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hg a), abs_of_nonneg (pow_nonneg hg n)]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hG hn.le).trans_eq (Real.rpow_natCast G n))
    (abs_nonneg _)

/-- The inverse-power estimate, valid even for nonpositive exponents. -/
theorem eventually_le_rpow (h : Negligible ρ) (a : ℝ) :
    ∀ᶠ G in atTop, |ρ G| ≤ G ^ (-a) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (h.mul_rpow_tendsto a).abs.eventually (gt_mem_nhds (by simp : |(0 : ℝ)| < 1))]
    with G hG he
  rw [Real.rpow_neg hG.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hG a)]
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hG a)] at he
  exact he.le

theorem exp_linear {c : ℝ} (hc : 0 < c) :
    Negligible (fun G => exp (-c * G)) := by
  intro n
  simpa using polynomial_decay (Polynomial.X ^ n) hc

end Negligible

theorem loss_negligible (P Q : Polynomial ℝ) {ρ : ℝ → ℝ} (h : Negligible ρ) :
    Negligible (loss P Q ρ) := by
  have h₁ : Negligible (fun G => exp (-G)) := by
    simpa only [neg_one_mul] using Negligible.exp_linear (c := 1) zero_lt_one
  have h₂ : Negligible (fun G => exp (-G / 2)) := by
    have he : ∀ x : ℝ, -(1 / 2 : ℝ) * x = -x / 2 := by intro x; ring
    simpa only [he] using Negligible.exp_linear (c := 1/2) (by norm_num)
  exact (h₁.add (h₂.mul_abs_polynomial P)).add (h.mul_abs_polynomial Q)

/-- Equivalence with the eventual inverse-power formulation in §7.4. -/
theorem negligible_iff {ρ : ℝ → ℝ} :
    Negligible ρ ↔ ∀ a : ℝ, 0 < a → ∀ᶠ G in atTop, |ρ G| ≤ G ^ (-a) := by
  refine ⟨fun h a _ => h.eventually_le_rpow a, ?_⟩
  intro h n
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℝ), h ((n + 1 : ℕ) : ℝ) (by positivity)]
    with G hG he
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hG n)]
  rw [Real.rpow_neg hG.le, Real.rpow_natCast] at he
  refine (mul_le_mul_of_nonneg_right he (pow_pos hG n).le).trans_eq ?_
  rw [pow_succ]
  field_simp

end TwoBand.Calibration.Period
