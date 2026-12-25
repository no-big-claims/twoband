import OAI.NumberTheory.Beal.Profile.Covers

/-!
# From a tiling in logarithms to an actual period cover (§7.4)

The copies of a disconnected pattern may move by different powers of
the prime. Each copy may also miss its intended phase by up to ε. A
common shift can then be applied to all frequencies on a leaf. The
enlargement is charged once per interval, irrespective of overlaps.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Profile

/-- A nominal log interval starting at x with length u, enlarged by ε
at each end. The fallback only matters for unused indices. -/
def logBand (x u ε : ℝ) : Band :=
  if h : 0 < u + 2 * ε then
    ⟨exp (x - ε), exp (x + u + ε), exp_pos _, exp_lt_exp.mpr (by linarith)⟩
  else default

variable {p u v ε G : ℝ}

theorem logBand_lo (x : ℝ) (hu : 0 < u) (hε : 0 ≤ ε) :
    (logBand x u ε).lo = exp (x - ε) := by
  rw [logBand, dite_eq_left (show 0 < u + 2 * ε by linarith)]

theorem logBand_hi (x : ℝ) (hu : 0 < u) (hε : 0 ≤ ε) :
    (logBand x u ε).hi = exp (x + u + ε) := by
  rw [logBand, dite_eq_left (show 0 < u + 2 * ε by linarith)]

theorem logBand_len (x : ℝ) (hu : 0 < u) (hε : 0 ≤ ε) :
    (logBand x u ε).len = u + 2 * ε := by
  rw [Band.len_eq, logBand_hi x hu hε, logBand_lo x hu hε, log_exp, log_exp]
  ring

theorem logBand_gap {x y : ℝ} (hu : 0 < u) (hv : 0 < v) (hε : 0 ≤ ε)
    (h : x + u + 2 * ε + G ≤ y) :
    (logBand x u ε).hi * exp G ≤ (logBand y v ε).lo := by
  rw [logBand_hi x hu hε, logBand_lo y hv hε, ← exp_add, exp_le_exp]
  linarith

/-- A single piece in a run covers its own period even when the period
exceeds the nominal length by up to the total enlargement. -/
theorem logBand_single (x : ℝ) (hp : 1 < p) (hε : 0 ≤ ε) (hu : 0 < u)
    (h : log p ≤ u + 2 * ε) : Covers p (logBand x u ε) := by
  apply Band.covers _ hp
  rw [logBand_lo x hu hε, logBand_hi x hu hε, ← exp_log (zero_lt_one.trans hp),
    ← exp_add, exp_le_exp]
  linarith

variable {ι : Type} {s : Finset ι} {actual ideal len : ι → ℝ}

theorem logBand_sum (actual : ι → ℝ) (c : ℝ) (hε : 0 ≤ ε) (hpos : ∀ i ∈ s, 0 < len i) :
    ∑ i ∈ s, (logBand (actual i + c) (len i) ε).len =
      (∑ i ∈ s, len i) + s.card * (2 * ε) := by
  calc
    _ = ∑ i ∈ s, (len i + 2 * ε) :=
      Finset.sum_congr rfl fun i hi => logBand_len _ (hpos i hi) hε
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Passing to the leaf adds the same logarithmic offset c to every
piece. Only the phase errors of the individual pieces need a bound. -/
theorem logBand_covers (c : ℝ) (hp : 1 < p) (hε : 0 ≤ ε)
    (hpos : ∀ i ∈ s, 0 < len i)
    (hcov : ∀ x : ℝ, 0 ≤ x → x < log p → ∃ i ∈ s, ideal i ≤ x ∧ x < ideal i + len i)
    (hphase : ∀ i ∈ s, ∃ z : ℤ, |actual i - ideal i - z * log p| ≤ ε) :
    Covers p (⋃ i ∈ s, (logBand (actual i + c) (len i) ε : Set ℝ)) := by
  intro r hr
  have hp0 := zero_lt_one.trans hp
  obtain ⟨k, hlo, hhi⟩ := covers_Ico hp (exp_pos c) r hr
  have hk := mul_pos (zpow_pos hp0 k) hr
  have low := log_le_log (exp_pos c) hlo
  have high := log_lt_log hk hhi
  rw [log_exp] at low
  rw [log_mul hp0.ne' (exp_pos c).ne', log_exp] at high
  obtain ⟨i, hi, hl, hh⟩ := hcov (log (p ^ k * r) - c) (sub_nonneg.mpr low)
    (sub_lt_iff_lt_add.mpr high)
  obtain ⟨z, hz⟩ := hphase i hi
  obtain ⟨hzl, hzh⟩ := abs_le.mp hz
  refine ⟨z + k, Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩⟩
  change p ^ (z + k) * r ∈ logBand (actual i + c) (len i) ε
  rw [Band.mem_iff, logBand_lo _ (hpos i hi) hε, logBand_hi _ (hpos i hi) hε,
    zpow_add₀ hp0.ne', mul_assoc]
  have hzk := mul_pos (zpow_pos hp0 z) hk
  rw [← log_le_log_iff (exp_pos _) hzk, ← log_lt_log_iff hzk (exp_pos _), log_exp, log_exp,
    log_mul (zpow_pos hp0 z).ne' hk.ne', log_zpow]
  constructor <;> linarith

end TwoBand.Calibration.Period
