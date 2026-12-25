import TwoBand.Calibration.ProjectedRms
import TwoBand.Calibration.DigitGrowth

/-!
# Explicit root mean square growth through a complete program

The digit bound and the multiplier estimate discharge the two inputs
of the projection inequality. When every coordinate belongs to one
leaf, the linear coefficient is the actual signed product in absolute
value and the additive term uses the remaining part of the bound.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField OAI.NumberTheory.Beal
open scoped Classical

variable {F K Y I : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    (rs : List (CorrectedRoute U Y))

/-- The mask determines the signed integer itself for every row of a leaf. -/
theorem signedProduct_eq_of_masks {y z : Y}
    (h : ∀ r ∈ rs, ∀ f, r.active f y ↔ r.active f z) :
    signedProduct rs y = signedProduct rs z := by
  unfold signedProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro r hr
  have he : (fun f => r.active f y) = (fun f => r.active f z) :=
    funext fun f => propext (h r hr f)
  exact congrArg (fun mask => ((U.ordered_level r.level r.symbol).choose_spec.2.2.2.2 mask).choose) he

variable [Fintype Y] (a : MarkerState K Y) [Finite I] (row : I → Y)

/-- The full program bound uses only schedule parameters and the
initial RMS, with no supplied digit or alphabet estimates. -/
theorem finishAt_rms_growth [Nonempty I] (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) :
    packetRms (finishAt rs a) row ≤
      exp (costSteps rs * (log 2 + C₀ + log (digitConstant K) + (W+1))) *
        (packetRms a row + 1) := by
  rw [mul_add,mul_one]
  exact finishAt_rms_le rs a row (fun i => signedProduct_le rs (row i) hε hC)
    (fun i ρ => finishBound_le rs (row i) ρ hε hC)

/-- On a fixed leaf the linear factor is independent of the coordinate.
The exact bound is also valid when the list of levels is empty. -/
theorem finishAt_rms_sharp (i₀ : I)
    (hmask : ∀ r ∈ rs, ∀ f i, r.active f (row i) ↔ r.active f (row i₀))
    (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) :
    let P := ((signedProduct rs (row i₀)).natAbs : ℝ)
    packetRms (finishAt rs a) row ≤ P * packetRms a row +
      (exp (costSteps rs * (log 2 + C₀ + log (digitConstant K) + (W+1))) - P) := by
  let _ : Nonempty I := ⟨i₀⟩
  have he (i : I) : signedProduct rs (row i) = signedProduct rs (row i₀) :=
    signedProduct_eq_of_masks rs (fun r hr f => hmask r hr f i)
  intro P
  apply finishAt_rms_le
  · intro i
    rw [he i]
  · intro i ρ
    have hl := finish_growth rs (row i) ρ hε hC
    rw [he i,add_comm] at hl
    exact le_sub_iff_add_le.mpr hl

/-- An additive log bound for the full program, also valid when every
initial signal vanishes. -/
theorem finishAt_log_rms_growth [Nonempty I] (hε : 2 * ε ≤ 1) (hC : 0 ≤ C₀) :
    log (max 1 (packetRms (finishAt rs a) row)) ≤
      costSteps rs * (log 2 + C₀ + log (digitConstant K) + (W+1)) +
        log (packetRms a row + 1) := by
  let S := (costSteps rs : ℝ) * (log 2 + C₀ + log (digitConstant K) + (W+1))
  have hw : 0 ≤ W+1 :=
    (U.Z.p (some 0)).toRawSplit.lp_pos.le.trans ((prime_limits U hε).2 0)
  have hs : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) (add_nonneg
    (add_nonneg (add_nonneg (log_nonneg (by norm_num)) hC) (log_nonneg (one_le_digitConstant K))) hw)
  have hr : 1 ≤ packetRms a row + 1 := le_add_of_nonneg_left (sqrt_nonneg _)
  have hb : 1 ≤ exp S * (packetRms a row + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr hs) hr
  have h := log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le hb (finishAt_rms_growth rs a row hε hC))
  rw [log_mul (exp_pos _).ne' (zero_lt_one.trans_le hr).ne',log_exp] at h
  exact h

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
