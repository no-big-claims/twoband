import TwoBand.Calibration.CorrectedSequence

/-!
Uniform log-height control for the signals of a corrected route.
One additive charge works for both kinds of instruction. Its bound on
the correction factors depends on the number of possible runs, not on
the growing primes. Dividing at the end of a level can only decrease
the bound at each embedding.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute
open Real NumberField
open OAI.NumberTheory.Beal
open scoped Classical

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}

def signalCharge (K : Type) [Field K] [NumberField K] (R k nf : ℕ) (C₀ P : ℝ) : ℝ :=
  log 2 + C₀ + P + log (digitConstant K) + log (↑((R+1)^(nf*k) : ℕ) : ℝ)

theorem signalCharge_nonneg (K : Type) [Field K] [NumberField K] (R k nf : ℕ)
    {C₀ P : ℝ} (hc : 0 ≤ C₀) (hp : 0 ≤ P) : 0 ≤ signalCharge K R k nf C₀ P :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hc) hp)
      (log_nonneg (one_le_digitConstant K))) (log_natCast_nonneg _)

def Signal (a : MarkerState K Y) (Z : ℝ) : Prop :=
  ∀ y (ρ : K →+* ℂ) x, log (max 1 ‖ρ ((a.R y).z x : K)‖) ≤ Z

private theorem signal_add (c x d : 𝓞 K) (ρ : K →+* ℂ) {Z C P D H : ℝ}
    (hZ : 0 ≤ Z) (hc : 0 ≤ C) (hp : 0 ≤ P) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hx : log (max 1 ‖ρ (x : K)‖) ≤ Z) (hm : log (max 1 ‖ρ (c : K)‖) ≤ C + P)
    (hr : log (max 1 ‖ρ (d : K)‖) ≤ H + (D + P)) :
    log (max 1 ‖ρ ((c*x+d : 𝓞 K) : K)‖) ≤ Z + (log 2 + C + P + D + H) := by
  let B := Z + C + P + D + H
  have hb : 0 ≤ B := by unfold B; positivity
  have bound (z : 𝓞 K) {b : ℝ} (h : log (max 1 ‖ρ (z : K)‖) ≤ b) :
      ‖ρ (z : K)‖ ≤ exp b :=
    (le_max_right _ _).trans ((log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one
      (le_max_left _ _))).mp h)
  have hc' : ‖ρ (c : K)‖ * ‖ρ (x : K)‖ ≤ exp B := by
    refine (mul_le_mul (bound c hm) (bound x hx) (norm_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by unfold B; linarith only [hd,hh])
  have hd' : ‖ρ (d : K)‖ ≤ exp B :=
    (bound d hr).trans (exp_le_exp.mpr (by unfold B; linarith only [hc,hZ]))
  have hsum : max 1 ‖ρ ((c*x+d : 𝓞 K) : K)‖ ≤ 2 * exp B := by
    rw [two_mul]
    refine max_le ((one_le_exp_iff.mpr hb).trans (le_add_of_nonneg_right (exp_pos _).le)) ?_
    rw [RingOfIntegers.coe_eq_algebraMap,map_add,map_mul,map_add,map_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add hc' hd'
  refine (log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hsum).trans ?_
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
  unfold B
  exact le_of_eq (by ring)

variable (r : CorrectedRoute U Y) (a : MarkerState K Y) (o : Option (RunKey F k e))
    {Z P : ℝ}

private theorem multiplier_log (hc : 0 ≤ C₀) (hp : 0 ≤ P)
    (hq : ∀ i, (U.q i).weight ≤ P) (hf : r.finalPrime.weight ≤ P)
    (y : Y) (ρ : K →+* ℂ) :
    log (max 1 ‖ρ (((r.prepare o a).R y).c : K)‖) ≤ C₀ + P := by
  cases o with
  | none =>
    change log (max 1 ‖ρ (((r.finalPrime.v.resPrime.val : 𝓞 K) : K))‖) ≤ _
    have hl : (1 : ℝ) ≤ r.finalPrime.v.resPrime.val :=
      by exact_mod_cast r.finalPrime.v.resPrime.property.pos
    rw [RingOfIntegers.coe_eq_algebraMap,map_natCast,map_natCast,Complex.norm_natCast,max_eq_right hl]
    exact hf.trans (le_add_of_nonneg_left hc)
  | some i =>
    change log (max 1 ‖ρ (↑(if r.active i.1.1 y then (U.data i.1).c i.2 else 1) : K)‖) ≤ _
    split
    · have hdeg : (1 : ℝ) ≤ Module.finrank ℚ K :=
        by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
      exact ((U.data i.1).size i.2 ρ).trans
        (add_le_add_right ((div_le_self (U.q i.1).toRawSplit.lp_pos.le hdeg).trans (hq _)) _)
    · simpa using add_nonneg hc hp

private theorem lift_log (hq : ∀ i, (U.q i).weight ≤ P) (hf : r.finalPrime.weight ≤ P)
    (y : Y) (ρ : K →+* ℂ) (d : ((r.prepare o a).R y).Digit) :
    log (max 1 ‖ρ (((r.prepare o a).R y).rep d : K)‖) ≤
      log (↑((R+1)^(Fintype.card F*k) : ℕ) : ℝ) + (log (digitConstant K) + P) := by
  have hpos : (0 : ℝ) < r.factor y := by
    exact_mod_cast (show 0 < r.factor y from U.correction_pos _ _)
  have hfac := log_le_log hpos (show (r.factor y : ℝ) ≤ ↑((R+1)^(Fintype.card F*k) : ℕ) by
    exact_mod_cast (show r.factor y ≤ (R+1)^(Fintype.card F*k) from U.correction_le _ _))
  cases o with
  | none =>
    exact (scaledCompletion_rep_log a.R r.finalPrime.v σ r.factor r.factor_final y d ρ).trans
      (add_le_add hfac (add_le_add_right hf _))
  | some i =>
    have hprime : log ((place (U := U) i).resPrime.val : ℝ) ≤ P := by
      rw [place, RawSplit.place_prime]
      exact hq i.1
    exact (correctedRow_rep_log (a.R y) (place (U := U) i) (g i.1.1)
      ((U.data i.1).c i.2) (r.single i) (r.active i.1.1 y)
      (r.factor y) (r.factor_run i y) d ρ).trans (add_le_add hfac (add_le_add_right hprime _))

variable [Fintype Y]

/-- Every singleton and the completion incur the same upper charge,
regardless of which of the rows are active. -/
theorem signal_advance (hZ : 0 ≤ Z) (hc : 0 ≤ C₀) (hp : 0 ≤ P)
    (hq : ∀ i, (U.q i).weight ≤ P) (hf : r.finalPrime.weight ≤ P) (ha : Signal a Z) :
    Signal (Route.advance (r.prepare o a)) (Z + signalCharge K R k (Fintype.card F) C₀ P) := by
  have hpre : Signal (r.prepare o a) Z := by cases o <;> exact ha
  intro y ρ x
  exact signal_add ((r.prepare o a).R y).c (((r.prepare o a).R y).z x.1)
    (((r.prepare o a).R y).rep (x.2 y)) ρ hZ hc hp
    (log_nonneg (one_le_digitConstant K)) (log_natCast_nonneg _)
    (hpre y ρ x.1) (r.multiplier_log a o hc hp hq hf y ρ) (r.lift_log a o hq hf y ρ (x.2 y))

/-- Dividing by a positive rational integer contracts every embedding. -/
theorem signal_endAt (ha : Signal (r.result r.order a) Z) : Signal (r.endAt a) Z := by
  intro y ρ x
  have he : ((r.result r.order a).R y).z x =
      (r.factor y : 𝓞 K) * ((r.endAt a).R y).z x :=
    divideSignals_eq (r.result r.order a).R r.scale (r.divisible a) y x
  have hp : (1 : ℝ) ≤ r.factor y := by
    exact_mod_cast (show 0 < r.factor y from U.correction_pos _ _)
  refine le_trans (log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ?_) (ha y ρ x)
  simp only [he,RingOfIntegers.coe_eq_algebraMap,map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  exact max_le_max le_rfl (le_mul_of_one_le_left (norm_nonneg _) hp)

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
