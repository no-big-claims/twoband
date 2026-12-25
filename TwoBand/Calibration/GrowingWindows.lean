import TwoBand.Calibration.CorrectedAssembly

/-!
Prime windows at the scales used by the simultaneous construction.
The cutoff is (log G)^8 / (2e), the radius is exp(−(log G)^3),
and the excluded set may vary with G.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real NumberField Finset Filter OAI.NumberTheory.Beal
open scoped Classical

variable {F K : Type} [Fintype F] [Field K] [NumberField K]
    {k e : ℕ}

theorem RawWindows.at_levels (h : RawWindows K) (R : ℕ) (he : 0 < e) :
    ∀ᶠ l : ℕ in atTop,
      let t := log (l:ℝ)
      let b := t^8 / 2 / e
      2 * t^3 ≤ b ∧ ∀ bad : Finset ℕ,
        (∀ p ∈ bad, log (p:ℝ) ≤ b) → ∀ x : ℝ, b ≤ x →
          ∃ q : Fresh K bad R, x ≤ q.weight ∧ q.weight ≤ x + exp (-(t^3)) := by
  obtain ⟨c,X,hc,_,win⟩ := h
  obtain ⟨Y,hy⟩ := ((range (R+1)).image fun p : ℕ => log (p:ℝ)).exists_le
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := (((tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp ht).atTop_div_const
    (by norm_num : (0:ℝ) < 2)).atTop_div_const (show 0 < (e : ℝ) by positivity)
  have h5 := (tendsto_pow_atTop (by decide : (5:ℕ) ≠ 0)).comp ht
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (√2 * √e / c)),
    h5.eventually (eventually_ge_atTop (4 * (e : ℝ))),
    hb.eventually (eventually_ge_atTop (max X Y))] with l hl hc' h5' hb'
  let t := log (l:ℝ)
  let b := t^8 / 2 / e
  change 0 < t at hl
  change √2 * √e / c ≤ t at hc'
  change 4 * (e:ℝ) ≤ t^5 at h5'
  change max X Y ≤ b at hb'
  have hue : 0 < (e:ℝ) := by positivity
  have hξ : exp (-c * √b) ≤ exp (-(t^3)) := by
    rw [exp_le_exp,neg_mul,neg_le_neg_iff]
    unfold b
    rw [sqrt_div (by positivity),sqrt_div (by positivity),show t^8 = (t^4)^2 by ring,
      sqrt_sq (by positivity),← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
    apply (le_div_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hc') (pow_nonneg hl.le 3)
    linarith only [hh]
  dsimp only
  constructor
  · rw [le_div_iff₀ hue,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    change 2 * t^3 * e * 2 ≤ t^8
    linarith only [mul_le_mul_of_nonneg_left h5' (pow_nonneg hl.le 3)]
  · intro bad hbad x hx
    obtain ⟨hX,hY⟩ := max_le_iff.mp hb'
    obtain ⟨q,hq,hl',hr⟩ := win b hX _ hξ (bad ∪ range (R+1)) (by
      intro p hp
      rcases mem_union.mp hp with h|h
      · exact hbad p h
      · exact (hy _ (mem_image_of_mem _ h)).trans hY) x hx
    refine ⟨⟨q,fun ht => hq (mem_union_left _ ht),?_⟩,hl',hr⟩
    exact lt_of_not_ge fun hh => hq (mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le hh)))

end TwoBand.Calibration.Period.Schedule
