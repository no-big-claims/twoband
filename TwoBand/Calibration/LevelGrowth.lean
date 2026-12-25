import TwoBand.Calibration.WindowScales

/-!
# Uniform scale estimates for a growing level count

The slots include the full quadratic candidate list at every level.
The rounded grid uses an integer ceiling which is bounded by the sixth
power of the level count as soon as the base scale exceeds one.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real Filter Finset OAI.NumberTheory.Beal

private theorem slot_growth {F : Type} [Fintype F] (A : F → ℕ → Finset Band) (k e : ℕ) :
    ∀ᶠ l : ℕ in atTop, (slotsNeeded A k e l (l^2) : ℝ) ≤ (l : ℝ)^4 := by
  let D := ∑ f, ((1 + ∑ s ∈ range (k+1), (A f s).card) + k * e)
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop (2 : ℕ)] with l hd hl
  have h : slotsNeeded A k e l (l^2) ≤ l^4 := by
    calc
      _ = l * (l^2 + D) := rfl
      _ ≤ l * (l^2 + l^2) := Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (hd.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) l)) _)
      _ = 2 * l^3 := by ring
      _ ≤ l * l^3 := Nat.mul_le_mul_right _ hl
      _ = l^4 := by ring
  exact_mod_cast h

open Polynomial in
private theorem base_growth :
    ∀ᶠ l : ℕ in atTop, (log (l : ℝ))^8 ≤ (l : ℝ) := by
  have ht : Tendsto (fun l : ℕ => log (l : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (X^8 : ℝ[X]).tendsto_div_exp_atTop.eventually_le_const zero_lt_one
  filter_upwards [ht.eventually h, eventually_gt_atTop (0 : ℕ)] with l hl hp
  have hpos : 0 < (l : ℝ) := by exact_mod_cast hp
  simpa only [eval_pow,eval_X,exp_log hpos,one_mul] using
    (div_le_iff₀ (exp_pos (log (l : ℝ)))).mp hl

private theorem round_growth {k l : ℕ} (hfac : (k+1).factorial ≤ l)
    {u : ℝ} (hu : 1 ≤ u) (hpow : (l : ℝ)^7 ≤ exp ((log (l : ℝ))^2)) :
    excess k u ((l : ℝ)^6) (exp (-((log (l : ℝ))^2))/100) ≤ 1 := by
  have hceil : ⌈(l : ℝ)^6 / u⌉₊ ≤ l^6 := by
    rw [Nat.ceil_le, Nat.cast_pow]
    exact div_le_self (by positivity) hu
  have hc : (↑(⌈(l : ℝ)^6 / u⌉₊ * (k+1).factorial) : ℝ) ≤ exp ((log (l : ℝ))^2) := by
    refine le_trans ?_ hpow
    rw [pow_succ]
    exact_mod_cast Nat.mul_le_mul hceil hfac
  unfold excess
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
  rw [exp_neg, div_mul_eq_mul_div, inv_mul_cancel₀ (exp_pos _).ne']
  norm_num

set_option maxHeartbeats 850000 in
/-- Simultaneous growth bounds for the level schedule with l² candidates
per level. The constants for the pattern family are fixed as l grows. -/
theorem level_growth {F : Type} [Fintype F] (A : F → ℕ → Finset Band) (k e : ℕ) (C : ℝ) :
    ∀ᶠ l : ℕ in atTop,
      let G := (l : ℝ)
      let t := log G
      let u := t^8
      let v := G^6
      let W := ((k : ℝ)+2)*u
      let ε := exp (-(t^2))
      let τ := ε/100
      let ξ := exp (-(t^3))
      let n := slotsNeeded A k e l (l^2)
      (n : ℝ) * (W+1) ≤ v ∧
      C + ((k : ℝ)+1) * excess k u v τ + ξ ≤ u/2 ∧
      ((k : ℝ)+1)*(u + excess k u v τ) + τ + ξ ≤ W ∧
      (n : ℝ) ≤ exp (t^2) ∧ u ≤ exp (t^2) ∧ v ≤ exp (t^2) ∧
      W ≤ exp (t^2) ∧ G ≤ exp (t^2) := by
  have hlog : Tendsto (fun l : ℕ => log (l : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [slot_growth A k e, base_growth, eventually_ge_atTop (k+1).factorial,
    hlog.eventually_ge_atTop 7, hlog.eventually_ge_atTop ((k : ℝ)+3),
    hlog.eventually_ge_atTop (2 * (C + (k : ℝ) + 2))] with l hn hb hf ht hk hC
  let G := (l : ℝ)
  let t := log G
  let u := t^8
  let v := G^6
  let W := ((k : ℝ)+2)*u
  let τ := exp (-(t^2))/100
  let ξ := exp (-(t^3))
  have ht1 : 1 ≤ t := (by norm_num : (1:ℝ) ≤ 7).trans ht
  have hu : t ≤ u := by
    simpa only [pow_one] using (pow_le_pow_right₀ ht1 (by decide : 1 ≤ (8:ℕ)))
  have hu1 : 1 ≤ u := ht1.trans hu
  have hG : 1 ≤ G := hu1.trans hb
  have hg : G^7 ≤ exp (t^2) := by
    have h : (↑(7:ℕ) : ℝ) * t ≤ t^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by norm_num; exact ht) (zero_le_one.trans ht1)
    have h' := exp_le_exp.mpr h
    rw [exp_nat_mul, show exp t = G from exp_log (zero_lt_one.trans_le hG)] at h'
    exact h'
  have hex : excess k u v τ ≤ 1 := round_growth hf hu1 hg
  have hτ : τ ≤ 1 := by
    have h : exp (-(t^2)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))
    unfold τ
    linarith only [h]
  have hξ : ξ ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (zero_le_one.trans ht1) _))
  have hw : W + 1 ≤ G^2 := by
    rw [sq]
    refine le_trans (b := ((k : ℝ)+3)*u) ?_
      (mul_le_mul ((hk.trans hu).trans hb) hb (zero_le_one.trans hu1) (zero_le_one.trans hG))
    unfold W
    linarith only [hu1]
  have hlim : G ≤ exp (t^2) := by
    simpa only [pow_one] using (pow_le_pow_right₀ hG (by decide : 1 ≤ (7:ℕ))).trans hg
  have hke := mul_le_mul_of_nonneg_left hex (show 0 ≤ (k:ℝ)+1 by positivity)
  refine ⟨?_,?_,?_,(hn.trans (pow_le_pow_right₀ hG (by decide : 4 ≤ (7:ℕ)))).trans hg,
    hb.trans hlim,(pow_le_pow_right₀ hG (by decide : 6 ≤ (7:ℕ))).trans hg,
    ((le_add_of_nonneg_right zero_le_one).trans hw).trans
      ((pow_le_pow_right₀ hG (by decide : 2 ≤ (7:ℕ))).trans hg),hlim⟩
  · have hw0 : 0 ≤ W+1 := by unfold W u; positivity
    exact (mul_le_mul hn hw hw0 (by positivity)).trans_eq (pow_add G 4 2).symm
  · have hroom : 2 * (C + (k : ℝ) + 2) ≤ u := hC.trans hu
    change C + ((k:ℝ)+1) * excess k u v τ + ξ ≤ u/2
    linarith only [hroom,hke,hξ]
  · have hwide : (k : ℝ)+3 ≤ u := hk.trans hu
    change ((k:ℝ)+1)*(u + excess k u v τ) + τ + ξ ≤ ((k:ℝ)+2)*u
    linarith only [hwide,hke,hτ,hξ]

end TwoBand.Calibration.Period.Schedule
