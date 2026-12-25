import TwoBand.Calibration.PeriodDecay

/-!
# Decay of the normalized additive term in the RMS estimate

At a fixed positive leaf share, the lower bound on the raw width
absorbs the accumulated digit error uniformly over the growing levels.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real Filter

theorem rms_decay {c : ℝ} (hc : 0 < c) (a b d : ℝ) :
    Negligible (fun G : ℝ => exp (G * a * (b + (d * (log G)^8 + 1)) - c * G^90)) := by
  apply (Negligible.exp_linear (c := 1) zero_lt_one).of_eventually_le
  let B := |b| + (|d| + 1)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((|a| * B + 1) / c)] with G hG hlarge
  have h0 := zero_le_one.trans hG
  have h8 : 1 ≤ G^8 := one_le_pow₀ hG
  have hlog := pow_le_pow_left₀ (log_nonneg hG) (log_le_self h0) 8
  have ht : |b + (d * (log G)^8 + 1)| ≤ B * G^8 := by
    refine (abs_add_le _ _).trans ?_
    unfold B
    rw [add_mul,add_mul,one_mul]
    refine add_le_add (le_mul_of_one_le_right (abs_nonneg _) h8)
      ((abs_add_le _ _).trans ?_)
    rw [abs_mul,abs_pow,abs_of_nonneg (log_nonneg hG),abs_one]
    exact add_le_add (mul_le_mul_of_nonneg_left hlog (abs_nonneg _)) h8
  have hg : G ≤ G^9 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hG (by decide : 1 ≤ (9 : ℕ)))
  have hb : G * a * (b + (d * (log G)^8 + 1)) + G ≤ c * G^90 := by
    calc
      _ ≤ G * |a| * (B * G^8) + G^9 := by
        refine add_le_add ((le_abs_self _).trans ?_) hg
        rw [abs_mul,abs_mul,abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left ht (mul_nonneg h0 (abs_nonneg _))
      _ = (|a| * B + 1) * G^9 := by ring
      _ ≤ G * c * G^9 :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hlarge) (pow_nonneg h0 _)
      _ = c * G^10 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (by decide)) hc.le
  rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp,neg_one_mul]
  linarith only [hb]

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
