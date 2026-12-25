import TwoBand.Core.Main
import TwoBand.Quadratic.FieldSetup

/-!
# Quadratic · General Effective Spectral Height Bound for `M = x² + D`

Instantiates the generic unconditional two-band spectral machine
(`TwoBand.Core.two_band_spectral_height_ineq_lim`) on the quadratic family
`M = x² + D` (`D > 0`, `D ≤ 2 * x`) with the standard two-band intervals
`I = [2/5, 9/5)`, `J = [4/5, 3/2)` and hexagonal metric `hexMat`.

Main exports:
- `nestedBandsQuad : NestedTwoBand` — the nested intervals `I = [2/5, 9/5)`, `J = [4/5, 3/2)`
  together with explicit bounds `2 * (C_P_diag + D_P_max) < 18` and `2 * ∑_p C_p⁰(a) < 10`.
- `specQuad` — packages `(D, x, p₀)` into a `TwoBand.Core.TwoBandSpec`.
- `quadratic_spectral_height_bound` — unconditional effective real-logarithm inequality for
  ANY `0 < D`, `D ≤ 2 * x`, prime `p₀ ∤ 6 * D` with `p₀ ∣ x² + D` satisfying half-mass stability.
- `quadratic_spectral_height_bound_three` — specialized clean corollary for `D = 3`
  (`M = x² + 3`, yielding `1880 * (ord_{p₀}(x² + 3) * log p₀) ≤ 1647 * log (x² + 3) + 1000 * ((7/3) log p₀ + 73)`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Quadratic

open scoped BigOperators Classical Real
open NumberField OAI.NumberTheory.Transcendence.Arith TwoBand.Core

/-! ## Section 1 · Nested Two-Band Profile `I = [2/5, 9/5)`, `J = [4/5, 3/2)` and Error Bounds -/

/-- The standard nested two-band intervals `I = [2/5, 9/5)` and `J = [4/5, 3/2)`. -/
def nestedBandsQuad : NestedTwoBand where
  a₁ := 2 / 5
  a₂ := 4 / 5
  b₂ := 3 / 2
  b₁ := 9 / 5
  ha₁ := by norm_num
  h12 := by norm_num
  h22 := by norm_num
  h21 := by norm_num

lemma log_two_lt : Real.log 2 < 3 / 4 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (2.718 : ℝ) ^ 3 < Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (by norm_num) (by decide)
  have h16 : (2 : ℝ) ^ 4 < Real.exp 3 := by
    linarith [show (2 : ℝ) ^ 4 < (2.718 : ℝ) ^ 3 by norm_num]
  have hlog := Real.log_lt_log (by positivity) h16
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog; linarith

lemma log_three_lt : Real.log 3 < 6 / 5 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he6 : (2.718 : ℝ) ^ 6 < Real.exp 6 := by
    rw [show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (by norm_num) (by decide)
  have h243 : (3 : ℝ) ^ 5 < Real.exp 6 := by
    linarith [show (3 : ℝ) ^ 5 < (2.718 : ℝ) ^ 6 by norm_num]
  have hlog := Real.log_lt_log (by positivity) h243
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog; linarith

lemma log_six_lt_two : Real.log 6 < 2 := by
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt, log_three_lt]

private lemma log_135_div_16_lt_three : Real.log (135 / 16 : ℝ) < 3 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (2.718 : ℝ) ^ 3 < Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (by norm_num) (by decide)
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [show (135 / 16 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]

private lemma H_arch_lt_three {u : ℝ} (hu : (6 / 5 : ℝ) ≤ u) : H_arch u < 3 := by
  unfold H_arch
  have hu_pos : 0 < u := by linarith
  have hu1_pos : 0 < u - 1 := by linarith
  have hfrac : u / (u - 1) ≤ 6 := (div_le_iff₀ hu1_pos).mpr (by linarith)
  have hlog1 : Real.log (u / (u - 1)) < 2 :=
    (Real.log_le_log (div_pos hu_pos hu1_pos) hfrac).trans_lt log_six_lt_two
  have hlog2 : Real.log u / (u - 1) ≤ 1 :=
    (div_le_iff₀ hu1_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hu_pos])
  linarith

private lemma C_P_diag_quad_lt_six : nestedBandsQuad.C_P_diag < 6 := by
  unfold NestedTwoBand.C_P_diag
  dsimp [nestedBandsQuad]
  have hR1 : TwoBand.Height.intervalMass (2 / 5) (4 / 5) = 5 / 4 := by
    rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
  have hR2 : TwoBand.Height.intervalMass (4 / 5) (3 / 2) = 7 / 12 := TwoBand.Height.R_J_val
  have hR3 : TwoBand.Height.intervalMass (3 / 2) (9 / 5) = 1 / 9 := by
    rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
  have hH1 : H_arch ((4 / 5 : ℝ) / (2 / 5)) < 3 := H_arch_lt_three (by norm_num)
  have hH2 : H_arch ((3 / 2 : ℝ) / (4 / 5)) < 3 := H_arch_lt_three (by norm_num)
  have hH3 : H_arch ((9 / 5 : ℝ) / (3 / 2)) < 3 := H_arch_lt_three (by norm_num)
  rw [hR1, hR2, hR3]
  linarith

private lemma intervalIntegrable_indicator_div_sq {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z ^ 2)
      MeasureTheory.volume a b := by
  have hcont : ContinuousOn (fun z : ℝ => (1 : ℝ) / z ^ 2) (Set.uIcc a b) := by
    refine continuousOn_const.div (continuousOn_pow 2) fun z hz => ?_
    rw [Set.uIcc_of_le hab] at hz
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hz.1).ne'
  have hint : IntervalIntegrable (fun z : ℝ => (1 : ℝ) / z ^ 2) MeasureTheory.volume a b :=
    hcont.intervalIntegrable
  have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z ^ 2) =
      Set.indicator (Set.Ico c d) (fun z : ℝ => (1 : ℝ) / z ^ 2) := by
    funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]
  rw [heq]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint ⊢
  exact hint.indicator measurableSet_Ico

private lemma intervalIntegrable_indicator4_div_sq {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (4 : ℝ)) z / z ^ 2)
      MeasureTheory.volume a b := by
  have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (4 : ℝ)) z / z ^ 2) =
      fun z : ℝ => (4 : ℝ) * (Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z ^ 2) := by
    funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]; ring
  rw [heq]
  exact (intervalIntegrable_indicator_div_sq ha hab).const_mul 4

private lemma intervalIntegrable_aProfile_mul_shift {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hq : 0 < q) :
    IntervalIntegrable (fun z : ℝ => nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile (z / q) / z ^ 2)
      MeasureTheory.volume a b := by
  have hind : ∀ c₁ d₁ c₂ d₂ : ℝ,
      IntervalIntegrable (fun z : ℝ =>
        Set.indicator (Set.Ico c₁ d₁) (fun _ => (1 : ℝ)) z *
        Set.indicator (Set.Ico c₂ d₂) (fun _ => (1 : ℝ)) (z / q) / z ^ 2)
        MeasureTheory.volume a b := fun c₁ d₁ c₂ d₂ => by
    have heq : (fun z : ℝ =>
        Set.indicator (Set.Ico c₁ d₁) (fun _ => (1 : ℝ)) z *
        Set.indicator (Set.Ico c₂ d₂) (fun _ => (1 : ℝ)) (z / q) / z ^ 2) =
      fun z : ℝ => Set.indicator (Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)))
        (fun _ => (1 : ℝ)) z / z ^ 2 := by
      funext z
      have hiff : z / q ∈ Set.Ico c₂ d₂ ↔ z ∈ Set.Ico (c₂ * q) (d₂ * q) := by
        simp only [Set.mem_Ico, le_div_iff₀ hq, div_lt_iff₀ hq]
      by_cases h1 : z ∈ Set.Ico c₁ d₁ <;> by_cases h2 : z / q ∈ Set.Ico c₂ d₂
      · have h2' := hiff.mp h2
        have h3 : z ∈ Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)) :=
          ⟨max_le h1.1 h2'.1, lt_min h1.2 h2'.2⟩
        simp [h1, h2, h3]
      · have h3 : z ∉ Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)) := fun h =>
          h2 (hiff.mpr ⟨(le_max_right _ _).trans h.1, h.2.trans_le (min_le_right _ _)⟩)
        simp [h1, h2, h3]
      · have h3 : z ∉ Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)) := fun h =>
          h1 ⟨(le_max_left _ _).trans h.1, h.2.trans_le (min_le_left _ _)⟩
        simp [h1, h2, h3]
      · have h3 : z ∉ Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)) := fun h =>
          h1 ⟨(le_max_left _ _).trans h.1, h.2.trans_le (min_le_left _ _)⟩
        simp [h1, h2, h3]
    rw [heq]
    exact intervalIntegrable_indicator_div_sq ha hab
  have hsum : (fun z : ℝ => nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile (z / q) / z ^ 2) =
      fun z : ℝ =>
        (Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z *
         Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) (z / q) / z ^ 2 +
         Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z *
         Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) (z / q) / z ^ 2) +
        (Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z *
         Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) (z / q) / z ^ 2 +
         Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z *
         Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) (z / q) / z ^ 2) := by
    funext z; unfold NestedTwoBand.aProfile; dsimp [nestedBandsQuad]; ring
  rw [hsum]
  exact ((hind _ _ _ _).add (hind _ _ _ _)).add ((hind _ _ _ _).add (hind _ _ _ _))

private lemma integral_indicator_Ico_div_sq {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ z in a..b, Set.indicator (Set.Ico c d) (fun _ => (4 : ℝ)) z / z ^ 2) =
      4 * TwoBand.Height.intervalMass c d := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (4 : ℝ)) z / z ^ 2) =
      Set.indicator (Set.Ico c d) (fun z : ℝ => (4 : ℝ) / z ^ 2) := by
    funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]
  rw [heq, intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_indicator measurableSet_Ico]
  have hIoo : (∫ z in Set.Ioo a b ∩ Set.Ico c d, (4 : ℝ) / z ^ 2) =
      ∫ z in Set.Ioo c d, (4 : ℝ) / z ^ 2 := by
    rcases eq_or_lt_of_le hac with rfl | hac'
    · have hinter : Set.Ioo a b ∩ Set.Ico a d = Set.Ioo a d := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico]
        exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hdb⟩, ⟨h.1.le, h.2⟩⟩⟩
      rw [hinter]
    · have hinter : Set.Ioo a b ∩ Set.Ico c d = Set.Ico c d := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico]
        exact ⟨fun h => h.2, fun h => ⟨⟨hac'.trans_le h.1, h.2.trans_le hdb⟩, h⟩⟩
      rw [hinter, MeasureTheory.integral_Ico_eq_integral_Ioo]
  rw [hIoo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd]
  have hrew : (fun z : ℝ => (4 : ℝ) / z ^ 2) = fun z : ℝ => (4 : ℝ) * (1 / z ^ 2) := by
    funext z; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  rfl

private lemma Cp0_quad_two_le :
    nestedBandsQuad.Cp0_a ⟨2, Nat.prime_two⟩ 2 ≤ 4 * (25 / 36 + 5 / 72) * Real.log 2 := by
  unfold NestedTwoBand.Cp0_a
  set a : ℝ := (2 : ℝ) ^ (-(2 : ℤ))
  set b : ℝ := (2 : ℝ) ^ ((2 : ℤ) + 1)
  have ha_pos : 0 < a := zpow_pos (by norm_num) _
  have ha_le : a ≤ 4 / 5 := by dsimp [a]; norm_num
  have hb_ge : (9 / 5 : ℝ) ≤ b := by dsimp [b]; norm_num
  have hab : a ≤ b := ha_le.trans (by linarith)
  have hterm : ∀ k ∈ Finset.Icc 1 (2 * 2),
      (∫ z in a..b, nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile (z / (2 : ℝ) ^ k) / z ^ 2) ≤
        (if k = 1 then (4 * (25 / 36) : ℝ) else 0) +
        (if k = 2 then (4 * (5 / 72) : ℝ) else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [ite_true, show (1 : ℕ) ≠ 2 by decide, ite_false, add_zero, pow_one]
      have hmono := intervalIntegral.integral_mono_on hab
        (intervalIntegrable_aProfile_mul_shift (q := 2) ha_pos hab (by norm_num))
        (intervalIntegrable_indicator4_div_sq ha_pos hab)
        (fun z _ => div_le_div_of_nonneg_right
          (by simpa [nestedBandsQuad, show (2 / 5 : ℝ) * 2 = 4 / 5 by norm_num] using
            nestedBandsQuad.aProfile_mul_shift_le (by norm_num : (1 : ℝ) ≤ 2) z) (sq_nonneg z))
      have hint := integral_indicator_Ico_div_sq ha_le (by norm_num : (4 / 5 : ℝ) ≤ 9 / 5) hb_ge
      have hR : TwoBand.Height.intervalMass (4 / 5) (9 / 5) = 25 / 36 := by
        rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
      linarith
    · by_cases hk_eq2 : k = 2
      · subst hk_eq2
        simp only [show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true, zero_add]
        have h22 : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
        rw [h22]
        have hmono := intervalIntegral.integral_mono_on hab
          (intervalIntegrable_aProfile_mul_shift (q := 4) ha_pos hab (by norm_num))
          (intervalIntegrable_indicator4_div_sq ha_pos hab)
          (fun z _ => div_le_div_of_nonneg_right
            (by simpa [nestedBandsQuad, show (2 / 5 : ℝ) * 4 = 8 / 5 by norm_num] using
              nestedBandsQuad.aProfile_mul_shift_le (by norm_num : (1 : ℝ) ≤ 4) z) (sq_nonneg z))
        have hint := integral_indicator_Ico_div_sq (ha_le.trans (by norm_num))
          (by norm_num : (8 / 5 : ℝ) ≤ 9 / 5) hb_ge
        have hR : TwoBand.Height.intervalMass (8 / 5) (9 / 5) = 5 / 72 := by
          rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
        linarith
      · simp only [hk_eq1, hk_eq2, ite_false, add_zero]
        have hk3 : 3 ≤ k := by omega
        have hq : nestedBandsQuad.b₁ / nestedBandsQuad.a₁ ≤ (2 : ℝ) ^ k := by
          have h1 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk3
          dsimp [nestedBandsQuad]; linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
        have hzero : ∀ z : ℝ,
            nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile (z / (2 : ℝ) ^ k) / z ^ 2 = 0 :=
          fun z => by rw [nestedBandsQuad.aProfile_mul_shift_eq_zero hq z, zero_div]
        simp_rw [hzero]
        rw [intervalIntegral.integral_zero]
  have hsum_le : (∑ k ∈ Finset.Icc 1 (2 * 2),
      ∫ z in a..b, nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile (z / (2 : ℝ) ^ k) / z ^ 2) ≤
      4 * (25 / 36 + 5 / 72) := by
    calc (∑ k ∈ Finset.Icc 1 (2 * 2),
            ∫ z in a..b, nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile (z / (2 : ℝ) ^ k) / z ^ 2)
        ≤ ∑ k ∈ Finset.Icc 1 (2 * 2),
            ((if k = 1 then (4 * (25 / 36) : ℝ) else 0) +
             (if k = 2 then (4 * (5 / 72) : ℝ) else 0)) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Icc 1 (2 * 2), if k = 1 then (4 * (25 / 36) : ℝ) else 0) +
          (∑ k ∈ Finset.Icc 1 (2 * 2), if k = 2 then (4 * (5 / 72) : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = 4 * (25 / 36) + 4 * (5 / 72) := by
          rw [Finset.sum_ite_eq', Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      _ = 4 * (25 / 36 + 5 / 72) := by ring
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsum_le hlog2_nn
  simpa [a, b, mul_comm] using hmul

private lemma Cp0_quad_three_le :
    nestedBandsQuad.Cp0_a ⟨3, Nat.prime_three⟩ 2 ≤ 4 * (5 / 18) * Real.log 3 := by
  unfold NestedTwoBand.Cp0_a
  set a : ℝ := (3 : ℝ) ^ (-(2 : ℤ))
  set b : ℝ := (3 : ℝ) ^ ((2 : ℤ) + 1)
  have ha_pos : 0 < a := zpow_pos (by norm_num) _
  have ha_le : a ≤ 6 / 5 := by dsimp [a]; norm_num
  have hb_ge : (9 / 5 : ℝ) ≤ b := by dsimp [b]; norm_num
  have hab : a ≤ b := ha_le.trans (by linarith)
  have hterm : ∀ k ∈ Finset.Icc 1 (2 * 2),
      (∫ z in a..b, nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile (z / (3 : ℝ) ^ k) / z ^ 2) ≤
        if k = 1 then (4 * (5 / 18) : ℝ) else 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [ite_true, pow_one]
      have hmono := intervalIntegral.integral_mono_on hab
        (intervalIntegrable_aProfile_mul_shift (q := 3) ha_pos hab (by norm_num))
        (intervalIntegrable_indicator4_div_sq ha_pos hab)
        (fun z _ => div_le_div_of_nonneg_right
          (by simpa [nestedBandsQuad, show (2 / 5 : ℝ) * 3 = 6 / 5 by norm_num] using
            nestedBandsQuad.aProfile_mul_shift_le (by norm_num : (1 : ℝ) ≤ 3) z) (sq_nonneg z))
      have hint := integral_indicator_Ico_div_sq ha_le (by norm_num : (6 / 5 : ℝ) ≤ 9 / 5) hb_ge
      have hR : TwoBand.Height.intervalMass (6 / 5) (9 / 5) = 5 / 18 := by
        rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
      linarith
    · simp only [hk_eq1, ite_false]
      have hk2 : 2 ≤ k := by omega
      have hq : nestedBandsQuad.b₁ / nestedBandsQuad.a₁ ≤ (3 : ℝ) ^ k := by
        have h1 : (3 : ℝ) ^ 2 ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk2
        dsimp [nestedBandsQuad]; linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
      have hzero : ∀ z : ℝ,
          nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile (z / (3 : ℝ) ^ k) / z ^ 2 = 0 :=
        fun z => by rw [nestedBandsQuad.aProfile_mul_shift_eq_zero hq z, zero_div]
      simp_rw [hzero]
      rw [intervalIntegral.integral_zero]
  have hsum_le : (∑ k ∈ Finset.Icc 1 (2 * 2),
      ∫ z in a..b, nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile (z / (3 : ℝ) ^ k) / z ^ 2) ≤
      4 * (5 / 18) := by
    calc (∑ k ∈ Finset.Icc 1 (2 * 2),
            ∫ z in a..b, nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile (z / (3 : ℝ) ^ k) / z ^ 2)
        ≤ ∑ k ∈ Finset.Icc 1 (2 * 2), if k = 1 then (4 * (5 / 18) : ℝ) else 0 :=
          Finset.sum_le_sum hterm
      _ = 4 * (5 / 18) := by
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsum_le hlog3_nn
  simpa [a, b, mul_comm] using hmul

private lemma two_mul_tsum_Cp0_quad_lt_ten :
    2 * (∑' p : ℕ, if p.Prime then TwoBand.Height.C_p0 p nestedBandsQuad.aProfile else 0) < 10 := by
  have htsum : (∑' p : ℕ, if p.Prime then TwoBand.Height.C_p0 p nestedBandsQuad.aProfile else 0) =
      nestedBandsQuad.Cp0_a ⟨2, Nat.prime_two⟩ 2 + nestedBandsQuad.Cp0_a ⟨3, Nat.prime_three⟩ 2 := by
    have hfin : (∑' p : ℕ, if p.Prime then TwoBand.Height.C_p0 p nestedBandsQuad.aProfile else 0) =
        ∑ p ∈ ({2, 3} : Finset ℕ),
          if p.Prime then TwoBand.Height.C_p0 p nestedBandsQuad.aProfile else 0 := by
      refine tsum_eq_sum fun p hp => ?_
      split_ifs with hpp
      · have hne2 : p ≠ 2 := fun h => hp (by simp [h])
        have hne3 : p ≠ 3 := fun h => hp (by simp [h])
        have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hpp (by decide)
        have hp2 := hpp.two_le
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 5 ≤ p by omega)
        exact nestedBandsQuad.C_p0_aProfile_eq_zero_of_ratio_le (p := ⟨p, hpp⟩)
          (by dsimp [nestedBandsQuad]; linarith)
      · rfl
    rw [hfin, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)]
    simp only [Nat.prime_two, Nat.prime_three, ↓reduceIte]
    have h2 : TwoBand.Height.C_p0 2 nestedBandsQuad.aProfile =
        nestedBandsQuad.Cp0_a ⟨2, Nat.prime_two⟩ 2 :=
      nestedBandsQuad.C_p0_aProfile_eq_Cp0_a ⟨2, Nat.prime_two⟩ (by dsimp [nestedBandsQuad]; norm_num)
        (by dsimp [nestedBandsQuad]; norm_num)
    have h3 : TwoBand.Height.C_p0 3 nestedBandsQuad.aProfile =
        nestedBandsQuad.Cp0_a ⟨3, Nat.prime_three⟩ 2 :=
      nestedBandsQuad.C_p0_aProfile_eq_Cp0_a ⟨3, Nat.prime_three⟩ (by dsimp [nestedBandsQuad]; norm_num)
        (by dsimp [nestedBandsQuad]; norm_num)
    rw [h2, h3]
  rw [htsum]
  linarith [Cp0_quad_two_le, Cp0_quad_three_le, log_two_lt, log_three_lt]

private lemma intervalIntegrable_aProfile_div_id {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun z : ℝ => nestedBandsQuad.aProfile z / z) MeasureTheory.volume a b := by
  have hind : ∀ c d : ℝ,
      IntervalIntegrable (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z)
        MeasureTheory.volume a b := fun c d => by
    have hcont : ContinuousOn (fun z : ℝ => (1 : ℝ) / z) (Set.uIcc a b) := by
      refine continuousOn_const.div continuousOn_id fun z hz => ?_
      rw [Set.uIcc_of_le hab] at hz
      exact (lt_of_lt_of_le ha hz.1).ne'
    have hint : IntervalIntegrable (fun z : ℝ => (1 : ℝ) / z) MeasureTheory.volume a b :=
      hcont.intervalIntegrable
    have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z) =
        Set.indicator (Set.Ico c d) (fun z : ℝ => (1 : ℝ) / z) := by
      funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]
    rw [heq]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint ⊢
    exact hint.indicator measurableSet_Ico
  have hrew : (fun z : ℝ => nestedBandsQuad.aProfile z / z) = fun z : ℝ =>
      Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z / z +
      Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z / z := by
    funext z; unfold NestedTwoBand.aProfile; dsimp [nestedBandsQuad]; ring
  rw [hrew]
  exact (hind _ _).add (hind _ _)

private lemma integral_aProfile_quad_dB :
    (∫ z in (2 / 5 : ℝ)..(9 / 5), nestedBandsQuad.aProfile z / z) = Real.log (135 / 16) := by
  have hrew : (fun z : ℝ => nestedBandsQuad.aProfile z / z) = fun z : ℝ =>
      Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z / z +
      Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z / z := by
    funext z; unfold NestedTwoBand.aProfile; dsimp [nestedBandsQuad]; ring
  have hind : ∀ c d : ℝ,
      IntervalIntegrable (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z)
        MeasureTheory.volume (2 / 5) (9 / 5) := fun c d => by
    have hcont : ContinuousOn (fun z : ℝ => (1 : ℝ) / z) (Set.uIcc (2 / 5 : ℝ) (9 / 5)) := by
      refine continuousOn_const.div continuousOn_id fun z hz => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz; linarith [hz.1]
    have hint : IntervalIntegrable (fun z : ℝ => (1 : ℝ) / z) MeasureTheory.volume (2 / 5) (9 / 5) :=
      hcont.intervalIntegrable
    have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z) =
        Set.indicator (Set.Ico c d) (fun z : ℝ => (1 : ℝ) / z) := by
      funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]
    rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hint
    exact hint.indicator measurableSet_Ico
  rw [hrew, intervalIntegral.integral_add (hind _ _) (hind _ _)]
  have hI : (∫ z in (2 / 5 : ℝ)..(9 / 5),
      Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z / z) =
      Real.log ((9 / 5 : ℝ) / (2 / 5)) := by
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : Set.EqOn
        (fun z : ℝ => Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z / z)
        (fun z : ℝ => (1 : ℝ) / z) (Set.Ioo (2 / 5 : ℝ) (9 / 5)) := fun z hz => by
      have hm : z ∈ Set.Ico (2 / 5 : ℝ) (9 / 5) := ⟨hz.1.le, hz.2⟩
      simp [hm]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    exact integral_one_div_of_pos (by norm_num) (by norm_num)
  have hJ : (∫ z in (2 / 5 : ℝ)..(9 / 5),
      Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z / z) =
      Real.log ((3 / 2 : ℝ) / (4 / 5)) := by
    have heq : (fun z : ℝ => Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z / z) =
        Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun z : ℝ => (1 : ℝ) / z) := by
      funext z; by_cases h : z ∈ Set.Ico (4 / 5 : ℝ) (3 / 2) <;> simp [h]
    rw [heq, intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.setIntegral_indicator measurableSet_Ico]
    have hinter : Set.Ioc (2 / 5 : ℝ) (9 / 5) ∩ Set.Ico (4 / 5 : ℝ) (3 / 2) =
        Set.Ico (4 / 5 : ℝ) (3 / 2) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico]
      exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩⟩
    rw [hinter, MeasureTheory.integral_Ico_eq_integral_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    exact integral_one_div_of_pos (by norm_num) (by norm_num)
  rw [hI, hJ, ← Real.log_mul (by norm_num) (by norm_num)]
  congr 1; norm_num

private lemma D_P_max_quad_lt : nestedBandsQuad.D_P_max < 45 / 16 := by
  unfold NestedTwoBand.D_P_max
  change (1 / 4 : ℝ) *
    ∫ z in (2 / 5 : ℝ)..(9 / 5),
      ∫ z' in (2 / 5 : ℝ)..(9 / 5),
        nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile z' / ((z + z') * z * z') < 45 / 16
  have hint_a : IntervalIntegrable (fun z : ℝ => nestedBandsQuad.aProfile z / z)
      MeasureTheory.volume (2 / 5) (9 / 5) :=
    intervalIntegrable_aProfile_div_id (by norm_num) (by norm_num)
  have ha_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_a
  have hint_phi : ∀ z ∈ Set.Icc (2 / 5 : ℝ) (9 / 5),
      IntervalIntegrable (fun z' : ℝ => nestedBandsQuad.aProfile z' / ((z + z') * z'))
        MeasureTheory.volume (2 / 5) (9 / 5) := fun z hz => by
    have hrew' : (fun z' : ℝ => nestedBandsQuad.aProfile z' / ((z + z') * z')) =
        fun z' : ℝ => (1 / (z + z')) * (nestedBandsQuad.aProfile z' / z') := by
      funext z'; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew', intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun z' : ℝ => (1 : ℝ) / (z + z'))
        (MeasureTheory.volume.restrict (Set.Ioc (2 / 5 : ℝ) (9 / 5))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun z' hz' => ?_
      linarith [hz.1, hz'.1]
    have hbd : ∀ z' ∈ Set.Ioc (2 / 5 : ℝ) (9 / 5), ‖(1 : ℝ) / (z + z')‖ ≤ 5 / 4 := fun z' hz' => by
      rw [Real.norm_of_nonneg (one_div_nonneg.mpr (by linarith [hz.1, hz'.1]))]
      exact (div_le_iff₀ (by linarith [hz.1, hz'.1])).mpr (by linarith [hz.1, hz'.1])
    exact ha_Ioc.bdd_mul (c := 5 / 4) hmeas
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hbd))
  have hinner_int : ∀ z ∈ Set.Icc (2 / 5 : ℝ) (9 / 5),
      IntervalIntegrable
        (fun z' : ℝ => nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile z' / ((z + z') * z * z'))
        MeasureTheory.volume (2 / 5) (9 / 5) := fun z hz => by
    have hrew : (fun z' : ℝ =>
        nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile z' / ((z + z') * z * z')) =
        fun z' : ℝ => (nestedBandsQuad.aProfile z / z) * (nestedBandsQuad.aProfile z' / ((z + z') * z')) := by
      funext z'; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew]
    exact (hint_phi z hz).const_mul (nestedBandsQuad.aProfile z / z)
  have hinner_le : ∀ z ∈ Set.Icc (2 / 5 : ℝ) (9 / 5),
      (∫ z' in (2 / 5 : ℝ)..(9 / 5),
        nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile z' / ((z + z') * z * z')) ≤
        (5 / 4 : ℝ) * (nestedBandsQuad.aProfile z / z) * Real.log (135 / 16) := fun z hz => by
    rw [← integral_aProfile_quad_dB, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) (hinner_int z hz)
      (hint_a.const_mul _) fun z' hz' => ?_
    have hz_pos : 0 < z := by linarith [hz.1]
    have hz'_pos : 0 < z' := by linarith [hz'.1]
    have hinv : (1 : ℝ) / (z + z') ≤ 5 / 4 :=
      (div_le_iff₀ (by linarith [hz.1, hz'.1])).mpr (by linarith [hz.1, hz'.1])
    have hfac_nn : 0 ≤ (nestedBandsQuad.aProfile z / z) * (nestedBandsQuad.aProfile z' / z') :=
      mul_nonneg (div_nonneg (nestedBandsQuad.aProfile_nonneg z) hz_pos.le)
        (div_nonneg (nestedBandsQuad.aProfile_nonneg z') hz'_pos.le)
    calc nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile z' / ((z + z') * z * z')
        = (1 / (z + z')) * ((nestedBandsQuad.aProfile z / z) * (nestedBandsQuad.aProfile z' / z')) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (5 / 4) * ((nestedBandsQuad.aProfile z / z) * (nestedBandsQuad.aProfile z' / z')) :=
          mul_le_mul_of_nonneg_right hinv hfac_nn
      _ = (5 / 4) * (nestedBandsQuad.aProfile z / z) * (nestedBandsQuad.aProfile z' / z') := by ring
  have houter_int : IntervalIntegrable
      (fun z : ℝ => ∫ z' in (2 / 5 : ℝ)..(9 / 5),
        nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile z' / ((z + z') * z * z'))
      MeasureTheory.volume (2 / 5) (9 / 5) := by
    have hrew : ∀ z : ℝ,
        (∫ z' in (2 / 5 : ℝ)..(9 / 5),
          nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile z' / ((z + z') * z * z')) =
        (nestedBandsQuad.aProfile z / z) *
          (∫ z' in (2 / 5 : ℝ)..(9 / 5), nestedBandsQuad.aProfile z' / ((z + z') * z')) := fun z => by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z' _ => ?_
      simp only [div_eq_mul_inv, mul_inv]; ring
    simp_rw [hrew]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hcont_phi : ContinuousOn
        (fun z : ℝ => ∫ z' in (2 / 5 : ℝ)..(9 / 5), nestedBandsQuad.aProfile z' / ((z + z') * z'))
        (Set.Icc (2 / 5 : ℝ) (9 / 5)) := by
      refine Metric.continuousOn_iff.mpr fun z hz ε hε => ?_
      set L : ℝ := (25 / 16 : ℝ) * Real.log (135 / 16)
      have hL_pos : 0 < L := by
        have : 0 < Real.log (135 / 16 : ℝ) := Real.log_pos (by norm_num)
        positivity
      refine ⟨ε / L, div_pos hε hL_pos, fun w hw hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hint_z := hint_phi z hz
      have hint_w := hint_phi w hw
      rw [← intervalIntegral.integral_sub hint_w hint_z]
      calc |∫ z' in (2 / 5 : ℝ)..(9 / 5),
            (nestedBandsQuad.aProfile z' / ((w + z') * z') - nestedBandsQuad.aProfile z' / ((z + z') * z'))|
          ≤ ∫ z' in (2 / 5 : ℝ)..(9 / 5),
            |nestedBandsQuad.aProfile z' / ((w + z') * z') - nestedBandsQuad.aProfile z' / ((z + z') * z')| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ z' in (2 / 5 : ℝ)..(9 / 5),
            ((25 / 16 : ℝ) * |w - z|) * (nestedBandsQuad.aProfile z' / z') := by
            refine intervalIntegral.integral_mono_on (by norm_num) (hint_w.sub hint_z).abs
              (hint_a.const_mul _) fun z' hz' => ?_
            have h1 : 0 < w + z' := by linarith [hw.1, hz'.1]
            have h2 : 0 < z + z' := by linarith [hz.1, hz'.1]
            have h3 : 0 < z' := by linarith [hz'.1]
            have hdiff : nestedBandsQuad.aProfile z' / ((w + z') * z') -
                nestedBandsQuad.aProfile z' / ((z + z') * z') =
                (-(w - z) / ((w + z') * (z + z'))) * (nestedBandsQuad.aProfile z' / z') := by
              field_simp [h1.ne', h2.ne', h3.ne']; ring
            rw [hdiff, abs_mul, abs_div, abs_neg,
              abs_of_nonneg (mul_nonneg h1.le h2.le),
              abs_of_nonneg (div_nonneg (nestedBandsQuad.aProfile_nonneg z') h3.le)]
            have hden : (16 / 25 : ℝ) ≤ (w + z') * (z + z') := by nlinarith [hw.1, hz.1, hz'.1]
            have hdiv : |w - z| / ((w + z') * (z + z')) ≤ (25 / 16 : ℝ) * |w - z| := by
              rw [div_le_iff₀ (mul_pos h1 h2)]
              nlinarith [abs_nonneg (w - z)]
            exact mul_le_mul_of_nonneg_right hdiv (div_nonneg (nestedBandsQuad.aProfile_nonneg z') h3.le)
        _ = ((25 / 16 : ℝ) * |w - z|) * Real.log (135 / 16) := by
            rw [intervalIntegral.integral_const_mul, integral_aProfile_quad_dB]
        _ = |w - z| * L := by dsimp [L]; ring
        _ < (ε / L) * L := mul_lt_mul_of_pos_right hdist hL_pos
        _ = ε := div_mul_cancel₀ ε hL_pos.ne'
    have hbd_phi : ∀ z ∈ Set.Ioc (2 / 5 : ℝ) (9 / 5),
        ‖∫ z' in (2 / 5 : ℝ)..(9 / 5), nestedBandsQuad.aProfile z' / ((z + z') * z')‖ ≤
          (5 / 4 : ℝ) * Real.log (135 / 16) := fun z hz => by
      have hz_Icc : z ∈ Set.Icc (2 / 5 : ℝ) (9 / 5) := Set.Ioc_subset_Icc_self hz
      have hnn : 0 ≤ ∫ z' in (2 / 5 : ℝ)..(9 / 5), nestedBandsQuad.aProfile z' / ((z + z') * z') := by
        refine intervalIntegral.integral_nonneg (by norm_num) fun z' hz' => ?_
        have : 0 < (z + z') * z' := by nlinarith [hz_Icc.1, hz'.1]
        exact div_nonneg (nestedBandsQuad.aProfile_nonneg z') this.le
      rw [Real.norm_of_nonneg hnn, ← integral_aProfile_quad_dB, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num) (hint_phi z hz_Icc)
        (hint_a.const_mul _) fun z' hz' => ?_
      have hsum : 0 < z + z' := by linarith [hz_Icc.1, hz'.1]
      have hinv : (1 : ℝ) / (z + z') ≤ 5 / 4 := (div_le_iff₀ hsum).mpr (by linarith [hz_Icc.1, hz'.1])
      calc nestedBandsQuad.aProfile z' / ((z + z') * z')
          = (1 / (z + z')) * (nestedBandsQuad.aProfile z' / z') := by
              simp only [div_eq_mul_inv, mul_inv]; ring
        _ ≤ (5 / 4) * (nestedBandsQuad.aProfile z' / z') :=
            mul_le_mul_of_nonneg_right hinv (div_nonneg (nestedBandsQuad.aProfile_nonneg z') (by linarith [hz'.1]))
    have hcomm : (fun z : ℝ => (nestedBandsQuad.aProfile z / z) *
        (∫ z' in (2 / 5 : ℝ)..(9 / 5), nestedBandsQuad.aProfile z' / ((z + z') * z'))) =
        fun z : ℝ => (∫ z' in (2 / 5 : ℝ)..(9 / 5), nestedBandsQuad.aProfile z' / ((z + z') * z')) *
          (nestedBandsQuad.aProfile z / z) := by
      funext z; ring
    rw [hcomm]
    exact ha_Ioc.bdd_mul
      ((hcont_phi.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hbd_phi))
  have houter_le :
      (∫ z in (2 / 5 : ℝ)..(9 / 5),
        ∫ z' in (2 / 5 : ℝ)..(9 / 5),
          nestedBandsQuad.aProfile z * nestedBandsQuad.aProfile z' / ((z + z') * z * z')) ≤
      (5 / 4 : ℝ) * (Real.log (135 / 16)) ^ 2 := by
    have hconst_int : IntervalIntegrable
        (fun z : ℝ => (5 / 4 : ℝ) * (nestedBandsQuad.aProfile z / z) * Real.log (135 / 16))
        MeasureTheory.volume (2 / 5) (9 / 5) :=
      (hint_a.const_mul (5 / 4 : ℝ)).mul_const _
    have hmono := intervalIntegral.integral_mono_on (by norm_num) houter_int hconst_int hinner_le
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_aProfile_quad_dB] at hmono
    linarith [show (5 / 4 : ℝ) * Real.log (135 / 16) * Real.log (135 / 16) =
      (5 / 4 : ℝ) * (Real.log (135 / 16)) ^ 2 by ring]
  have hlog_pos : 0 < Real.log (135 / 16 : ℝ) := Real.log_pos (by norm_num)
  have hsq_lt : (Real.log (135 / 16 : ℝ)) ^ 2 < 9 := by nlinarith [log_135_div_16_lt_three]
  nlinarith

private lemma two_mul_CP_add_DP_quad_lt_18 :
    2 * (nestedBandsQuad.C_P_diag + nestedBandsQuad.D_P_max) < 18 := by
  linarith [C_P_diag_quad_lt_six, D_P_max_quad_lt]

/-! ## Section 2 · `TwoBandSpec` Instance and Integrated Local Lower Bounds -/

/-- Complete `TwoBand.Core.TwoBandSpec` instance for `M = x² + D` at any prime `p₀ ∤ 6 * D`
dividing `x² + D` satisfying half-mass stability. -/
def specQuad {D x p₀ : ℕ} (hD : 0 < D) (hx : D ≤ 2 * x)
    (hp₀ : p₀.Prime) (hp₀_good : ¬ p₀ ∣ 6 * D) (hp₀_dvd : p₀ ∣ M_val D x)
    (hstab : 4 * Real.log (M_val D x : ℝ) + 4 * Real.log (D : ℝ) + 240 ≤
      7 * ((padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ))) :
    TwoBandSpec where
  base := rationalBaseField hD x
  bands := nestedBandsQuad
  L_mat := hexMat
  hL_det := hexMat_det
  markP := markP D x
  hmarkP_ne := markP_ne_zero D x
  placeFlag := placeFlag hD x
  placeWeight := placeWeight hD x p₀
  placeC := placeC hD x
  placeD := placeD hD x p₀
  badPrimes := badPrimesQuad hD x
  hplaceWeight_nonneg := placeWeight_nonneg hD x p₀
  hplaceC_nonneg := placeC_nonneg hD x
  hplaceSlope_pivot_ne := fun v => (placeSlope_integral_and_contact hD x v).1
  hplaceSlope_integral := fun v => (placeSlope_integral_and_contact hD x v).2.1
  hplaceSlope_contact := fun v => (placeSlope_integral_and_contact hD x v).2.2
  hplaceD_le_val_D := fun F v hv σ hσ => placeD_le_val_D F hD x p₀ v hv σ hσ
  hplaceWeight_outside := fun v hv => by
    obtain ⟨_, hndM⟩ := not_mem_badPrimesQuad_iff hD x hv
    unfold placeWeight
    exact ite_eq_right fun h => hndM h.2
  hplaceC_outside := fun v hv => by
    obtain ⟨_, hndM⟩ := not_mem_badPrimesQuad_iff hD x hv
    unfold placeC
    exact ite_eq_right fun h => hndM h.2
  hplaceD_outside := fun v hv => by
    obtain ⟨hnd6D, hndM⟩ := not_mem_badPrimesQuad_iff hD x hv
    unfold placeD
    rw [ite_eq_right (fun h => hndM h.2)]
    exact ite_eq_right hnd6D
  hplaceFlag_outside := fun v hv => by
    obtain ⟨_, hndM⟩ := not_mem_badPrimesQuad_iff hD x hv
    unfold placeFlag
    rw [dite_eq_right (fun h => hndM h.2)]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  halfMassStable := fun z hz => half_mass_stability hD hx hp₀ hp₀_good hp₀_dvd hstab z hz

private lemma B₁_split_IJ {c lam : ℝ} (hc : 0 ≤ c) :
    TwoBand.Height.B₁ c (lam * c) (2 / 5) (4 / 5) +
    TwoBand.Height.B₁ c (lam * c) (3 / 2) (9 / 5) =
      (c / 2) * (TwoBand.Height.D_int (2 / 5) (9 / 5) lam -
                 TwoBand.Height.D_int (4 / 5) (3 / 2) lam) := by
  rw [TwoBand.Height.B₁_eq_half_mul_D_int hc, TwoBand.Height.B₁_eq_half_mul_D_int hc]
  have hint_tri : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntervalIntegrable (fun z : ℝ => TwoBand.Height.tri lam z / z ^ 2)
        MeasureTheory.volume a b := fun ha hab => by
    have htri : Continuous (fun z : ℝ => TwoBand.Height.tri lam z) :=
      (continuous_const.mul continuous_id).min
        (continuous_const.sub (continuous_const.mul continuous_id))
    refine (htri.continuousOn.div (continuousOn_pow 2) fun z hz => ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab] at hz
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hz.1).ne'
  have h12 : TwoBand.Height.D_int (2 / 5) (4 / 5) lam + TwoBand.Height.D_int (4 / 5) (3 / 2) lam =
      TwoBand.Height.D_int (2 / 5) (3 / 2) lam :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_tri (by norm_num) (by norm_num)) (hint_tri (by norm_num) (by norm_num))
  have h123 : TwoBand.Height.D_int (2 / 5) (3 / 2) lam + TwoBand.Height.D_int (3 / 2) (9 / 5) lam =
      TwoBand.Height.D_int (2 / 5) (9 / 5) lam :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_tri (by norm_num) (by norm_num)) (hint_tri (by norm_num) (by norm_num))
  have hsum : TwoBand.Height.D_int (2 / 5) (4 / 5) lam + TwoBand.Height.D_int (3 / 2) (9 / 5) lam =
      TwoBand.Height.D_int (2 / 5) (9 / 5) lam - TwoBand.Height.D_int (4 / 5) (3 / 2) lam := by
    linarith
  rw [← mul_add, hsum]

/-- Integrated two-band local contribution `W_v` on `E0 D x`. -/
def placeWQuad {D : ℕ} (hD : 0 < D) (x p₀ : ℕ) (v : FinPlace (E0 D x)) : ℝ :=
  TwoBand.Height.B₁ (placeC hD x v) (placeWeight hD x p₀ v) (2 / 5) (4 / 5) +
  TwoBand.Height.B₂ (placeC hD x v) (placeD hD x p₀ v) (placeWeight hD x p₀ v) (4 / 5) (3 / 2) +
  TwoBand.Height.B₁ (placeC hD x v) (placeWeight hD x p₀ v) (3 / 2) (9 / 5)

/-- Net local spectral term `W_v - w_v * hHex(F_v)` on `E0 D x`. -/
def placeNetQuad {D : ℕ} (hD : 0 < D) (x p₀ : ℕ) (v : FinPlace (E0 D x)) : ℝ :=
  placeWQuad hD x p₀ v - placeWeight hD x p₀ v * hHex ((placeFlag hD x v).alphaK (E0 D x))

private lemma placeNetQuad_eq_zero_of_unram {D x p₀ : ℕ} (hD : 0 < D) {v : FinPlace (E0 D x)}
    (hnd6D : ¬ v.resPrime.val ∣ 6 * D) (hndM : ¬ v.resPrime.val ∣ M_val D x) :
    placeNetQuad hD x p₀ v = 0 := by
  have hngood : ¬ goodPrimeCond D x v.resPrime.val := fun h => hndM h.2
  have hc0 : placeC hD x v = 0 := by unfold placeC; rw [ite_eq_right hngood]
  have hw0 : placeWeight hD x p₀ v = 0 := by unfold placeWeight; rw [ite_eq_right hngood]
  have hd0 : placeD hD x p₀ v = 0 := by
    unfold placeD; rw [ite_eq_right hngood, ite_eq_right hnd6D]
  unfold placeNetQuad placeWQuad
  rw [hc0, hw0, hd0, TwoBand.Height.B₁_zero_weight le_rfl, TwoBand.Height.B₁_zero_weight le_rfl,
    TwoBand.Height.B₂_zero_weight le_rfl le_rfl]
  ring

private lemma sum_placeNetQuad_p0 {D x p₀ : ℕ} (hD : 0 < D)
    (hp₀ : p₀.Prime) (hp₀_good : ¬ p₀ ∣ 6 * D) (hp₀_dvd : p₀ ∣ M_val D x) :
    TwoBand.Height.P_const * ((padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ)) -
      4 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) * Real.log (p₀ : ℝ) ≤
    4 * ∑ v ∈ pPlaces (E0 D x) p₀, v.place.weight * placeNetQuad hD x p₀ v := by
  have : Fact p₀.Prime := ⟨hp₀⟩
  obtain ⟨hplus, hminus⟩ := sum_weight_classes_eq_half hD x p₀ ⟨hp₀_good, hp₀_dvd⟩
  set T : ℝ := (padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ)
  set c0 : ℝ := T / 2
  have hlogp0_nn : 0 ≤ Real.log (p₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hp₀.one_le)
  have hc0_nn : 0 ≤ c0 := by dsimp [c0, T]; positivity
  have hpt : ∀ v ∈ pPlaces (E0 D x) p₀,
      (if v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1 then
          v.place.weight * ((c0 / 2) * (TwoBand.Height.D_int (2 / 5) (9 / 5) 1 +
            TwoBand.Height.D_int (4 / 5) (3 / 2) 1 - TwoBand.Height.h0_const) -
            Real.log (p₀ : ℝ) * TwoBand.Height.intervalMass (4 / 5) (3 / 2))
        else 0) +
      (if v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1 then
          v.place.weight * ((c0 / 2) * (TwoBand.Height.D_int (2 / 5) (9 / 5) (3 / 4) +
            TwoBand.Height.D_int (4 / 5) (3 / 2) (3 / 4) - (3 / 4 : ℝ) * TwoBand.Height.h1_const) -
            Real.log (p₀ : ℝ) * TwoBand.Height.intervalMass (4 / 5) (3 / 2))
        else 0) ≤
      v.place.weight * placeNetQuad hD x p₀ v := by
    intro v hv
    have hv0 : v.resPrime.val = p₀ := mem_pPlaces.mp hv
    have hgood : goodPrimeCond D x v.resPrime.val := ⟨hv0 ▸ hp₀_good, hv0 ▸ hp₀_dvd⟩
    have hspec := placeMuIdx_spec hD x hgood
    obtain ⟨hshort, hlong⟩ := mu6_class_iff hD x hgood.1 hspec
    have hc_eq : placeC hD x v = c0 := by
      unfold placeC; rw [ite_eq_left hgood, hv0]; dsimp [c0, T]; ring
    have hd_eq : placeD hD x p₀ v = c0 - Real.log (p₀ : ℝ) := by
      unfold placeD; rw [ite_eq_left hgood, ite_eq_left hv0, hv0]; dsimp [c0, T]; ring
    have hfl : placeFlag hD x v = flagSix (placeMuIdx hD x hgood) := by
      unfold placeFlag; rw [dite_eq_left hgood]
    by_cases h1 : v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1
    · have hj : (placeMuIdx hD x hgood).val < 3 := hshort.mpr h1
      have h2 : ¬ v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1 :=
        fun hm => absurd (hlong.mpr hm) (by omega)
      rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
      have hw_eq : placeWeight hD x p₀ v = 1 * c0 := by
        unfold placeWeight; rw [ite_eq_left hgood, ite_eq_left hv0, ite_eq_left h1, hv0]
        dsimp [c0, T]; ring
      have hh_eq : hHex ((placeFlag hD x v).alphaK (E0 D x)) = (1 / 2 : ℝ) * TwoBand.Height.h0_const := by
        rw [hfl]; exact hHex_flagSix_short (E0 D x) hj
      unfold placeNetQuad placeWQuad
      rw [hc_eq, hd_eq, hw_eq, hh_eq]
      have hB1 := B₁_split_IJ (lam := 1) hc0_nn
      have hB2 := TwoBand.Height.B₂_ge_mul_D_int_sub (lam := 1) hc0_nn hlogp0_nn
        (a := (4 / 5 : ℝ)) (b := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
      linarith
    · have hj : 3 ≤ (placeMuIdx hD x hgood).val := by
        by_contra hlt; exact h1 (hshort.mp (by omega))
      have h2 : v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1 := hlong.mp hj
      rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
      have hw_eq : placeWeight hD x p₀ v = (3 / 4 : ℝ) * c0 := by
        unfold placeWeight; rw [ite_eq_left hgood, ite_eq_left hv0, ite_eq_right h1, hv0]
        dsimp [c0, T]; ring
      have hh_eq : hHex ((placeFlag hD x v).alphaK (E0 D x)) = (1 / 2 : ℝ) * TwoBand.Height.h1_const := by
        rw [hfl]; exact hHex_flagSix_long (E0 D x) hj
      unfold placeNetQuad placeWQuad
      rw [hc_eq, hd_eq, hw_eq, hh_eq]
      have hB1 := B₁_split_IJ (lam := (3 / 4 : ℝ)) hc0_nn
      have hB2 := TwoBand.Height.B₂_ge_mul_D_int_sub (lam := (3 / 4 : ℝ)) hc0_nn hlogp0_nn
        (a := (4 / 5 : ℝ)) (b := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
      linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_mul, ← Finset.sum_mul, hplus, hminus] at hsum
  unfold TwoBand.Height.P_const TwoBand.Height.G_int
  dsimp [c0, T] at hsum ⊢
  linarith

private lemma sum_placeNetQuad_other_good {D x p₀ q : ℕ} (hD : 0 < D) [Fact q.Prime]
    (hgood : goodPrimeCond D x q) (hq_ne : q ≠ p₀) :
    4 * ∑ v ∈ pPlaces (E0 D x) q, v.place.weight * placeNetQuad hD x p₀ v =
      -TwoBand.Height.Q_const * ((padicValNat q (M_val D x) : ℝ) * Real.log (q : ℝ)) := by
  obtain ⟨hplus, hminus⟩ := sum_weight_classes_eq_half hD x q hgood
  set Lq : ℝ := (padicValNat q (M_val D x) : ℝ) * Real.log (q : ℝ)
  set cq : ℝ := Lq / 2
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Fact.out : q.Prime).one_le)
  have hcq_nn : 0 ≤ cq := by dsimp [cq, Lq]; positivity
  have hpt : ∀ v ∈ pPlaces (E0 D x) q,
      v.place.weight * placeNetQuad hD x p₀ v =
      (if v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1 then
          v.place.weight * ((cq / 2) * (TwoBand.Height.D_int (2 / 5) (9 / 5) (3 / 2) -
            TwoBand.Height.D_int (4 / 5) (3 / 2) (3 / 2)) -
            cq * TwoBand.Height.intervalMass (4 / 5) (3 / 2) -
            (3 / 4 : ℝ) * cq * TwoBand.Height.h0_const)
        else 0) +
      (if v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1 then
          v.place.weight * (-cq * TwoBand.Height.intervalMass (4 / 5) (3 / 2))
        else 0) := by
    intro v hv
    have hvq : v.resPrime.val = q := mem_pPlaces.mp hv
    have hvgood : goodPrimeCond D x v.resPrime.val := hvq ▸ hgood
    have hvne : v.resPrime.val ≠ p₀ := hvq ▸ hq_ne
    have hspec := placeMuIdx_spec hD x hvgood
    obtain ⟨hshort, hlong⟩ := mu6_class_iff hD x hvgood.1 hspec
    have hc_eq : placeC hD x v = cq := by
      unfold placeC; rw [ite_eq_left hvgood, hvq]; dsimp [cq, Lq]; ring
    have hd_eq : placeD hD x p₀ v = -cq := by
      unfold placeD; rw [ite_eq_left hvgood, ite_eq_right hvne, hvq]; dsimp [cq, Lq]; ring
    have hfl : placeFlag hD x v = flagSix (placeMuIdx hD x hvgood) := by
      unfold placeFlag; rw [dite_eq_left hvgood]
    by_cases h1 : v.abv (i0 D x * sD0 D x + (x : E0 D x)) < 1
    · have hj : (placeMuIdx hD x hvgood).val < 3 := hshort.mpr h1
      have h2 : ¬ v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1 :=
        fun hm => absurd (hlong.mpr hm) (by omega)
      rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      congr 1
      have hw_eq : placeWeight hD x p₀ v = (3 / 2 : ℝ) * cq := by
        unfold placeWeight; rw [ite_eq_left hvgood, ite_eq_right hvne, ite_eq_left h1, hvq]
        dsimp [cq, Lq]; ring
      have hh_eq : hHex ((placeFlag hD x v).alphaK (E0 D x)) = (1 / 2 : ℝ) * TwoBand.Height.h0_const := by
        rw [hfl]; exact hHex_flagSix_short (E0 D x) hj
      unfold placeNetQuad placeWQuad
      rw [hc_eq, hd_eq, hw_eq, hh_eq]
      have hB1 := B₁_split_IJ (lam := (3 / 2 : ℝ)) hcq_nn
      have hB2 := TwoBand.Height.B₂_eq_neg_mul_R_int (lam := (3 / 2 : ℝ)) hcq_nn (by norm_num)
        (a := (4 / 5 : ℝ)) (b := (3 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have hj : 3 ≤ (placeMuIdx hD x hvgood).val := by
        by_contra hlt; exact h1 (hshort.mp (by omega))
      have h2 : v.abv (i0 D x * sD0 D x - (x : E0 D x)) < 1 := hlong.mp hj
      rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      congr 1
      have hw_eq : placeWeight hD x p₀ v = 0 := by
        unfold placeWeight; rw [ite_eq_left hvgood, ite_eq_right hvne, ite_eq_right h1]
      unfold placeNetQuad placeWQuad
      rw [hc_eq, hd_eq, hw_eq, TwoBand.Height.B₁_zero_weight hcq_nn,
        TwoBand.Height.B₁_zero_weight hcq_nn,
        TwoBand.Height.B₂_zero_weight hcq_nn (by linarith)]
      ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_mul, ← Finset.sum_mul, hplus, hminus]
  unfold TwoBand.Height.Q_const
  dsimp [cq, Lq]
  ring

private lemma sum_placeNetQuad_bad_prime {D x p₀ q : ℕ} (hD : 0 < D) [Fact q.Prime]
    (hbad : q ∣ 6 * D) :
    4 * ∑ v ∈ pPlaces (E0 D x) q, v.place.weight * placeNetQuad hD x p₀ v =
      -4 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) *
        ((4 + (padicValNat q D : ℝ) / 3 + (padicValNat q (M_val D x) : ℝ) / 2) *
          Real.log (q : ℝ)) := by
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Fact.out : q.Prime).one_le)
  have hcoeff_nn : 0 ≤ (4 + (padicValNat q D : ℝ) / 3 + (padicValNat q (M_val D x) : ℝ) / 2) *
      Real.log (q : ℝ) := by positivity
  have hpt : ∀ v ∈ pPlaces (E0 D x) q,
      v.place.weight * placeNetQuad hD x p₀ v =
        v.place.weight *
          ((-(4 + (padicValNat q D : ℝ) / 3 + (padicValNat q (M_val D x) : ℝ) / 2) *
            Real.log (q : ℝ)) * TwoBand.Height.intervalMass (4 / 5) (3 / 2)) := by
    intro v hv
    have hvq : v.resPrime.val = q := mem_pPlaces.mp hv
    have hvbad : v.resPrime.val ∣ 6 * D := hvq ▸ hbad
    have hngood : ¬ goodPrimeCond D x v.resPrime.val := fun h => h.1 hvbad
    have hc0 : placeC hD x v = 0 := by unfold placeC; rw [ite_eq_right hngood]
    have hw0 : placeWeight hD x p₀ v = 0 := by unfold placeWeight; rw [ite_eq_right hngood]
    have hd : placeD hD x p₀ v =
        -(4 + (padicValNat q D : ℝ) / 3 + (padicValNat q (M_val D x) : ℝ) / 2) *
          Real.log (q : ℝ) := by
      unfold placeD; rw [ite_eq_right hngood, ite_eq_left hvbad, hvq]
    unfold placeNetQuad placeWQuad
    rw [hc0, hw0, hd, TwoBand.Height.B₁_zero_weight le_rfl, TwoBand.Height.B₁_zero_weight le_rfl,
      TwoBand.Height.B₂_zero_weight le_rfl (by linarith)]
    ring
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, sum_weight_pPlaces]
  ring

/-- Global integrated LHS lower bound for `M = x² + D` over all finite places of `E0 D x`. -/
theorem four_mul_sum_placeNetQuad_ge {D x p₀ : ℕ} (hD : 0 < D)
    (hp₀ : p₀.Prime) (hp₀_good : ¬ p₀ ∣ 6 * D) (hp₀_dvd : p₀ ∣ M_val D x) :
    (TwoBand.Height.P_const + TwoBand.Height.Q_const) *
        ((padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ)) -
      TwoBand.Height.Q_const * Real.log (M_val D x : ℝ) -
      4 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) * Real.log (p₀ : ℝ) -
      4 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) *
        (∑ q ∈ (6 * D).primeFactors,
          (4 + (padicValNat q D : ℝ) / 3 + (padicValNat q (M_val D x) : ℝ) / 2) *
            Real.log (q : ℝ)) ≤
    4 * ∑ᶠ v : FinPlace (E0 D x), v.place.weight * placeNetQuad hD x p₀ v := by
  have hp0_mem : p₀ ∈ (M_val D x).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp₀, hp₀_dvd, M_val_ne_zero hD x⟩
  let P_bad : Finset ℕ := (6 * D).primeFactors
  let P_other : Finset ℕ := ((M_val D x).primeFactors \ P_bad).erase p₀
  let P_all : Finset ℕ := P_bad ∪ insert p₀ P_other
  have hp0_nmem_bad : p₀ ∉ P_bad := fun h => hp₀_good (Nat.dvd_of_mem_primeFactors h)
  have hp0_nmem_other : p₀ ∉ P_other := Finset.notMem_erase p₀ _
  have hdisj_bad_ins : Disjoint P_bad (insert p₀ P_other) := by
    rw [Finset.disjoint_left]
    intro q hq_bad hq_ins
    rcases Finset.mem_insert.mp hq_ins with rfl | hq_other
    · exact hp0_nmem_bad hq_bad
    · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq_other)).2 hq_bad
  let S_fin : Finset (FinPlace (E0 D x)) := P_all.biUnion (fun q => pPlaces (E0 D x) q)
  have hsupp_sub : Function.support (fun v : FinPlace (E0 D x) =>
      v.place.weight * placeNetQuad hD x p₀ v) ⊆ S_fin := by
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    have hnet_ne : placeNetQuad hD x p₀ v ≠ 0 := fun h0 => hv (by rw [h0, mul_zero])
    have hmemP : v.resPrime.val ∈ P_all := by
      by_cases hbad : v.resPrime.val ∣ 6 * D
      · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hbad, by positivity⟩)
      · have hdvd : v.resPrime.val ∣ M_val D x := by
          by_contra hndvd; exact hnet_ne (placeNetQuad_eq_zero_of_unram hD hbad hndvd)
        refine Finset.mem_union_right _ ?_
        by_cases heq : v.resPrime.val = p₀
        · rw [heq]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩)
          · exact Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hdvd, M_val_ne_zero hD x⟩
          · intro hm; exact hbad (Nat.dvd_of_mem_primeFactors hm)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v.resPrime.val, hmemP, mem_pPlaces.mpr rfl⟩)
  have hdisj_places : Set.PairwiseDisjoint (P_all : Set ℕ) (fun q => pPlaces (E0 D x) q) := by
    intro q₁ _ q₂ _ hne
    show Disjoint (pPlaces (E0 D x) q₁) (pPlaces (E0 D x) q₂)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2))
  have hfinsum_eq : (∑ᶠ v : FinPlace (E0 D x), v.place.weight * placeNetQuad hD x p₀ v) =
      (∑ q ∈ P_bad, ∑ v ∈ pPlaces (E0 D x) q, v.place.weight * placeNetQuad hD x p₀ v) +
      (∑ v ∈ pPlaces (E0 D x) p₀, v.place.weight * placeNetQuad hD x p₀ v) +
      (∑ q ∈ P_other, ∑ v ∈ pPlaces (E0 D x) q, v.place.weight * placeNetQuad hD x p₀ v) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp_sub, Finset.sum_biUnion hdisj_places]
    dsimp [P_all]
    rw [Finset.sum_union hdisj_bad_ins, Finset.sum_insert hp0_nmem_other]
    ring
  have hbad_eq :
      4 * ∑ q ∈ P_bad, ∑ v ∈ pPlaces (E0 D x) q, v.place.weight * placeNetQuad hD x p₀ v =
      -4 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) *
        ∑ q ∈ P_bad, (4 + (padicValNat q D : ℝ) / 3 + (padicValNat q (M_val D x) : ℝ) / 2) *
          Real.log (q : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    exact sum_placeNetQuad_bad_prime hD (Nat.dvd_of_mem_primeFactors hq)
  have hother_eq :
      4 * ∑ q ∈ P_other, ∑ v ∈ pPlaces (E0 D x) q, v.place.weight * placeNetQuad hD x p₀ v =
      -TwoBand.Height.Q_const *
        ∑ q ∈ P_other, (padicValNat q (M_val D x) : ℝ) * Real.log (q : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_ne : q ≠ p₀ := (Finset.mem_erase.mp hq).1
    have hq_sdiff := Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_sdiff.1
    have : Fact q.Prime := ⟨hq_prime⟩
    have hq_nd6D : ¬ q ∣ 6 * D := fun hd =>
      hq_sdiff.2 (Nat.mem_primeFactors.mpr ⟨hq_prime, hd, by positivity⟩)
    exact sum_placeNetQuad_other_good hD ⟨hq_nd6D, Nat.dvd_of_mem_primeFactors hq_sdiff.1⟩ hq_ne
  have hother_log_le :
      (∑ q ∈ P_other, (padicValNat q (M_val D x) : ℝ) * Real.log (q : ℝ)) ≤
        Real.log (M_val D x : ℝ) - (padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ) := by
    have hsub : P_other ⊆ (M_val D x).primeFactors.erase p₀ := fun q hq =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1,
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).1⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun q => (padicValNat q (M_val D x) : ℝ) * Real.log (q : ℝ)) hsub fun q hq _ => by
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
      have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_prime.one_le)
      positivity
    have hsplit : ∑ q ∈ (M_val D x).primeFactors, (padicValNat q (M_val D x) : ℝ) * Real.log (q : ℝ) =
        (padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ) +
        ∑ q ∈ (M_val D x).primeFactors.erase p₀, (padicValNat q (M_val D x) : ℝ) * Real.log (q : ℝ) := by
      rw [← Finset.add_sum_erase _ _ hp0_mem]
    rw [log_nat_eq_sum_primeFactors (M_val_ne_zero hD x), hsplit]
    linarith
  have hother_ge :
      -TwoBand.Height.Q_const *
        (Real.log (M_val D x : ℝ) - (padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ)) ≤
      4 * ∑ q ∈ P_other, ∑ v ∈ pPlaces (E0 D x) q, v.place.weight * placeNetQuad hD x p₀ v := by
    rw [hother_eq]
    have hQ := TwoBand.Height.Q_const_pos
    nlinarith
  have hp0_ge := sum_placeNetQuad_p0 hD hp₀ hp₀_good hp₀_dvd
  rw [hfinsum_eq]
  dsimp [P_bad] at hbad_eq
  linarith

/-! ## Section 3 · Unconditional General Quadratic Spectral Height Bound & `D = 3` Corollary -/

/-- **Unconditional General Quadratic Spectral Height Bound** for ANY `M = x² + D` (`0 < D`,
`D ≤ 2 * x`) and prime `p₀ ∤ 6 * D` with `p₀ ∣ x² + D` satisfying half-mass stability:
```
1880 * (ord_{p₀}(x² + D) * log p₀) ≤
  1647 * log (x² + D) +
  1000 * ((7 / 3) * log p₀ +
    (7 / 3) * ∑_{q ∣ 6D} (4 + ord_q(D)/3 + ord_q(x² + D)/2) * log q +
    (91 / 108) * log D + 49).
```
-/
theorem quadratic_spectral_height_bound {D x p₀ : ℕ}
    (hD : 0 < D) (hx : D ≤ 2 * x)
    (hp₀ : p₀.Prime) (hp₀_good : ¬ p₀ ∣ 6 * D) (hp₀_dvd : p₀ ∣ x ^ 2 + D)
    (hstab : 4 * Real.log ((x ^ 2 + D : ℕ) : ℝ) + 4 * Real.log (D : ℝ) + 240 ≤
      7 * ((padicValNat p₀ (x ^ 2 + D) : ℝ) * Real.log (p₀ : ℝ))) :
    1880 * ((padicValNat p₀ (x ^ 2 + D) : ℝ) * Real.log (p₀ : ℝ)) ≤
      1647 * Real.log ((x ^ 2 + D : ℕ) : ℝ) +
      1000 * ((7 / 3 : ℝ) * Real.log (p₀ : ℝ) +
        (7 / 3 : ℝ) * (∑ q ∈ (6 * D).primeFactors,
          (4 + (padicValNat q D : ℝ) / 3 + (padicValNat q (x ^ 2 + D) : ℝ) / 2) *
            Real.log (q : ℝ)) +
        (91 / 108 : ℝ) * Real.log (D : ℝ) + 49) := by
  have hmain := two_band_spectral_height_ineq_lim (specQuad hD hx hp₀ hp₀_good hp₀_dvd hstab)
  have hlhs := four_mul_sum_placeNetQuad_ge hD hp₀ hp₀_good hp₀_dvd
  have hmark := hHex_markP_lt hD hx
  have hCPDP := two_mul_CP_add_DP_quad_lt_18
  have hCp0 := two_mul_tsum_Cp0_quad_lt_ten
  have hR_val : nestedBandsQuad.markMass = 91 / 36 := TwoBand.Height.R_total_val
  have hRJ_val : TwoBand.Height.intervalMass (4 / 5) (3 / 2) = 7 / 12 := TwoBand.Height.R_J_val
  have hspec_eq :
      (∑ᶠ v : FinPlace (specQuad hD hx hp₀ hp₀_good hp₀_dvd hstab).base.K₀,
        v.place.weight * (specQuad hD hx hp₀ hp₀_good hp₀_dvd hstab).placeNet v) =
      ∑ᶠ v : FinPlace (E0 D x), v.place.weight * placeNetQuad hD x p₀ v := rfl
  rw [hspec_eq] at hmain
  dsimp only [specQuad] at hmain
  have h4main :
      4 * ∑ᶠ v : FinPlace (E0 D x), v.place.weight * placeNetQuad hD x p₀ v ≤
        (91 / 108 : ℝ) * Real.log (M_val D x : ℝ) +
        (91 / 108 : ℝ) * Real.log (D : ℝ) + 49 := by
    rw [hR_val] at hmain
    have hmain' : (∑ᶠ v : FinPlace (E0 D x), v.place.weight * placeNetQuad hD x p₀ v) ≤
        (91 / 36 : ℝ) * hHex (markP D x) +
        (1 / 2 : ℝ) * (nestedBandsQuad.C_P_diag + nestedBandsQuad.D_P_max) +
        (1 / 2 : ℝ) * (∑' p : ℕ, if p.Prime then TwoBand.Height.C_p0 p nestedBandsQuad.aProfile else 0) :=
      hmain
    have hmul : 4 * (91 / 36 : ℝ) * hHex (markP D x) ≤
        4 * (91 / 36 : ℝ) * ((1 / 12 : ℝ) * Real.log (M_val D x : ℝ) +
          (1 / 12 : ℝ) * Real.log (D : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hmark.le (by norm_num)
    linarith [hmain', hmul, hCPDP, hCp0]
  have hcomb :
      (TwoBand.Height.P_const + TwoBand.Height.Q_const) *
          ((padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ)) ≤
        (TwoBand.Height.Q_const +
          (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) / 3) *
          Real.log (M_val D x : ℝ) +
        (7 / 3 : ℝ) * Real.log (p₀ : ℝ) +
        (7 / 3 : ℝ) * (∑ q ∈ (6 * D).primeFactors,
          (4 + (padicValNat q D : ℝ) / 3 + (padicValNat q (M_val D x) : ℝ) / 2) *
            Real.log (q : ℝ)) +
        (91 / 108 : ℝ) * Real.log (D : ℝ) + 49 := by
    rw [hRJ_val] at hlhs
    rw [TwoBand.Height.R_total_val]
    linarith
  have hT_nn : 0 ≤ (padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp₀.one_le))
  have hH_nn : 0 ≤ Real.log (M_val D x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast M_val_pos hD x)
  have h1 : (1880 / 1000 : ℝ) * ((padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ)) ≤
      (TwoBand.Height.P_const + TwoBand.Height.Q_const) *
        ((padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ)) :=
    mul_le_mul_of_nonneg_right TwoBand.Height.P_const_add_Q_const_gt.le hT_nn
  have h2 : (TwoBand.Height.Q_const +
        (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) / 3) *
        Real.log (M_val D x : ℝ) ≤
      (1647 / 1000 : ℝ) * Real.log (M_val D x : ℝ) :=
    mul_le_mul_of_nonneg_right TwoBand.Height.Q_const_add_R_div_3_lt.le hH_nn
  change 1880 * ((padicValNat p₀ (M_val D x) : ℝ) * Real.log (p₀ : ℝ)) ≤
    1647 * Real.log (M_val D x : ℝ) +
    1000 * ((7 / 3 : ℝ) * Real.log (p₀ : ℝ) +
      (7 / 3 : ℝ) * (∑ q ∈ (6 * D).primeFactors,
        (4 + (padicValNat q D : ℝ) / 3 + (padicValNat q (M_val D x) : ℝ) / 2) *
          Real.log (q : ℝ)) +
      (91 / 108 : ℝ) * Real.log (D : ℝ) + 49)
  linarith

private lemma padicValNat_two_sq_add_three_le (x : ℕ) : padicValNat 2 (x ^ 2 + 3) ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hd8 : 2 ^ 3 ∣ x ^ 2 + 3 :=
    (Nat.pow_dvd_pow 2 hgt).trans pow_padicValNat_dvd
  have hmod : (x ^ 2 + 3) % 8 = 0 := Nat.mod_eq_zero_of_dvd hd8
  have hsq : (x ^ 2 + 3) % 8 = ((x % 8) ^ 2 + 3) % 8 := by
    rw [Nat.add_mod, Nat.pow_mod, ← Nat.add_mod]
  rw [hsq] at hmod
  have hlt : x % 8 < 8 := Nat.mod_lt x (by decide)
  interval_cases (x % 8) <;> norm_num at hmod

private lemma padicValNat_three_sq_add_three_le (x : ℕ) : padicValNat 3 (x ^ 2 + 3) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hd9 : 3 ^ 2 ∣ x ^ 2 + 3 :=
    (Nat.pow_dvd_pow 3 hgt).trans pow_padicValNat_dvd
  have hmod : (x ^ 2 + 3) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd9
  have hsq : (x ^ 2 + 3) % 9 = ((x % 9) ^ 2 + 3) % 9 := by
    rw [Nat.add_mod, Nat.pow_mod, ← Nat.add_mod]
  rw [hsq] at hmod
  have hlt : x % 9 < 9 := Nat.mod_lt x (by decide)
  interval_cases (x % 9) <;> norm_num at hmod

/-- **Unconditional Spectral Height Bound for `M = x² + 3`** (`D = 3`, matching
`A372457.DirectEndgame.contradiction_of_real_bound_3` verbatim). -/
theorem quadratic_spectral_height_bound_three {x p₀ : ℕ}
    (hx : 2 ≤ x)
    (hp₀ : p₀.Prime) (hp₀_ne2 : p₀ ≠ 2) (hp₀_ne3 : p₀ ≠ 3) (hp₀_dvd : p₀ ∣ x ^ 2 + 3)
    (hstab : 4 * Real.log ((x ^ 2 + 3 : ℕ) : ℝ) + 4 * Real.log (3 : ℝ) + 240 ≤
      7 * ((padicValNat p₀ (x ^ 2 + 3) : ℝ) * Real.log (p₀ : ℝ))) :
    1880 * ((padicValNat p₀ (x ^ 2 + 3) : ℝ) * Real.log (p₀ : ℝ)) ≤
      1647 * Real.log ((x ^ 2 + 3 : ℕ) : ℝ) +
      1000 * ((7 / 3 : ℝ) * Real.log (p₀ : ℝ) + 73) := by
  have hp₀_good : ¬ p₀ ∣ 6 * 3 := by
    intro hd
    have hd' : p₀ ∣ 2 * 9 := by simpa using hd
    rcases hp₀.dvd_mul.mp hd' with h2 | h9
    · exact hp₀_ne2 ((Nat.prime_dvd_prime_iff_eq hp₀ Nat.prime_two).mp h2)
    · have h3 : p₀ ∣ 3 := hp₀.dvd_of_dvd_pow (show p₀ ∣ 3 ^ 2 by simpa using h9)
      exact hp₀_ne3 ((Nat.prime_dvd_prime_iff_eq hp₀ Nat.prime_three).mp h3)
  have hgen := quadratic_spectral_height_bound (D := 3) (x := x) (p₀ := p₀)
    (by decide) (by omega) hp₀ hp₀_good hp₀_dvd hstab
  have hpf18 : (6 * 3 : ℕ).primeFactors = {2, 3} := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hd, _⟩
      have hle : q ≤ 18 := Nat.le_of_dvd (by decide) hd
      interval_cases q <;> first | (left; rfl) | (right; rfl) | (exfalso; revert hq hd; decide)
    · rintro (rfl | rfl) <;> refine ⟨by decide, by decide, by decide⟩
  have hv2_3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hv3_3 : padicValNat 3 3 = 1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact padicValNat.self (by decide)
  have hm2 : (padicValNat 2 (x ^ 2 + 3) : ℝ) ≤ 2 := by
    exact_mod_cast padicValNat_two_sq_add_three_le x
  have hm3 : (padicValNat 3 (x ^ 2 + 3) : ℝ) ≤ 1 := by
    exact_mod_cast padicValNat_three_sq_add_three_le x
  have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hbad_sum :
      (∑ q ∈ (6 * 3 : ℕ).primeFactors,
        (4 + (padicValNat q 3 : ℝ) / 3 + (padicValNat q (x ^ 2 + 3) : ℝ) / 2) *
          Real.log (q : ℝ)) ≤
      5 * Real.log (2 : ℝ) + (29 / 6 : ℝ) * Real.log (3 : ℝ) := by
    rw [hpf18, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), hv2_3, hv3_3]
    push_cast
    nlinarith
  have hconst_lt :
      (7 / 3 : ℝ) * (∑ q ∈ (6 * 3 : ℕ).primeFactors,
        (4 + (padicValNat q 3 : ℝ) / 3 + (padicValNat q (x ^ 2 + 3) : ℝ) / 2) *
          Real.log (q : ℝ)) +
      (91 / 108 : ℝ) * Real.log ((3 : ℕ) : ℝ) + 49 ≤ 73 := by
    push_cast
    linarith [hbad_sum, log_two_lt, log_three_lt]
  linarith

end TwoBand.Quadratic
