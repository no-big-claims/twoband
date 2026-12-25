import TwoBand.Calibration.GrowingPlacement

/-!
# An auxiliary split prime at the growing scale

Choose the additional output prime above all fixed bounds before
excluding it from the simultaneous placement.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule
open Real NumberField Finset Filter

variable {K : Type} [Field K] [NumberField K]

theorem growing_split (h : RawWindows K) (M R : ℕ) (X : ℝ) :
    ∀ᶠ l : ℕ in atTop,
      let t := log (l : ℝ)
      ∃ q : RawSplit K, R < q.v.resPrime.val ∧ M < q.v.resPrime.val ∧
        t^3 ≤ q.lp ∧ q.lp ≤ t^3 + 1 ∧ X ≤ q.lp ∧
        ∀ p ∈ insert q.v.resPrime.val M.primeFactors, log (p : ℝ) ≤ 2*t^3 := by
  obtain ⟨c,X₀,hc,_,win⟩ := h
  let bad := M.primeFactors ∪ range (max R M + 1)
  obtain ⟨Y,hy⟩ := (bad.image fun p : ℕ => log (p : ℝ)).exists_le
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp ht
  filter_upwards [hb.eventually (eventually_ge_atTop (max (max X₀ Y) (max X 1)))] with l hl
  let b := (log (l : ℝ))^3
  change max (max X₀ Y) (max X 1) ≤ b at hl
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hl
  obtain ⟨h₀,hY⟩ := max_le_iff.mp h₁
  obtain ⟨hX,hb'⟩ := max_le_iff.mp h₂
  have hbad : ∀ p ∈ bad, log (p : ℝ) ≤ b :=
    fun p hp => (hy _ (mem_image_of_mem _ hp)).trans hY
  have htol : exp (-c * √b) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg _))
  obtain ⟨q,hq,hlo,hhi⟩ := win b h₀ 1 htol bad hbad b le_rfl
  have hlarge : max R M < q.v.resPrime.val :=
    lt_of_not_ge fun hh => hq (mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le hh)))
  refine ⟨q,(le_max_left _ _).trans_lt hlarge,(le_max_right _ _).trans_lt hlarge,
    hlo,hhi,hX.trans hlo,?_⟩
  intro p hp
  rcases mem_insert.mp hp with rfl | hm
  · exact hhi.trans (by change b + 1 ≤ 2*b; linarith only [hb'])
  · exact (hbad _ (mem_union_left _ hm)).trans (by change b ≤ 2*b; linarith only [hb'])

end TwoBand.Calibration.Period.Schedule
