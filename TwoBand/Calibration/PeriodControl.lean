import TwoBand.Calibration.PeriodComparison
import TwoBand.Calibration.PeriodSize

/-!
Uniform normalized error estimate. The two polynomial bounds concern
the geometric input sizes divided by the reporting unit. They involve
neither output tests nor the prices of outputs or shadow backgrounds.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

open OAI.NumberTheory.Beal.Width

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {X : Type} [Finite X] [Nonempty X]
    {A : Env X}
variable {J N : Type} [Fintype J] [Fintype N]
    {I : Sector} {t : GateTree} {η : ℝ} {q : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ}
    {F : Type} [Fintype F] {T M : ℝ} (R : F → Row K X A)
    {G M' m : ℝ}

structure Controlled (v : FinPlace K) (T m G : ℝ) (P Q : Polynomial ℝ) : Prop where
  old : markerCost R v ≤ |P.eval G| * m
  fresh : roundingWeight R T ≤ |Q.eval G| * m

/-- Sufficient inequalities for the two polynomial bounds. S counts
the total sector mass with multiplicity over all scalar inputs. -/
theorem controlled_of_sizes {P Q : Polynomial ℝ} {S N₀ N₁ d d' Z : ℝ}
    (hT : 0 ≤ T) (hd : 0 < d) (hd' : 0 ≤ d') (hZ : 0 ≤ Z)
    (hN₀ : 0 ≤ N₀) (hN₁ : 0 ≤ N₁)
    (hmass : (∑ l, (R l).I.mass) ≤ S)
    (hnum : ∀ l, ((R l).n : ℝ) ≤ N₀) (hnew : ∀ l, ((R l).k : ℝ) ≤ N₁)
    (hlo : ∀ l j, d ≤ ((R l).old j).D.len) (hhi : ∀ l j, ((R l).old j).D.len ≤ d')
    (hz : ∀ l (σ : K →+* ℂ) x, log (max 1 ‖σ ((R l).z x : K)‖) ≤ Z)
    (ha : S * N₀ * (markerSize d Z * (Module.finrank ℚ K : ℝ) +
      d' * log (v.resPrime.val : ℝ)) ≤ |P.eval G| * m)
    (hb : S * T * N₁ ≤ |Q.eval G| * m) :
    Controlled R v T m G P Q := by
  refine ⟨(markerCost_le R v hd hZ hN₀ hmass hnum hlo hz hd' hhi).trans ha,?_⟩
  apply le_trans _ hb
  calc
    _ ≤ ∑ l, (R l).I.mass * T * N₁ := Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (hnew l) (mul_nonneg (R l).I.mass_pos.le hT)
    _ = (∑ l, (R l).I.mass) * T * N₁ := by rw [← Finset.sum_mul,← Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmass hT) hN₁

omit [Nonempty X] in
/-- Quantitative comparison for any choice of small-error backgrounds. -/
theorem error_le_supported {p : ℕ} {P Q : Polynomial ℝ}
    (h : Admissible R v T M M' G p) (hc : Controlled R v T m G P Q)
    (hm : 0 < m) {ρ e : ℝ} (hr : 0 ≤ ρ) (he : e ≤ exp (-G) * m) :
    (e + midScale M' G / M * markerCost R v + ρ * roundingWeight R T) / m ≤
      exp (-G) + exp (-G/2) * |P.eval G| + ρ * |Q.eval G| := by
  obtain ⟨hM,hκ,_,hdiv⟩ := midScale_bounds h.positive h.gap
  rw [div_le_iff₀ hm, add_mul, add_mul, mul_assoc (exp (-G / 2)), mul_assoc ρ]
  exact add_le_add (add_le_add he
    ((mul_le_mul_of_nonneg_left hc.old (div_pos hκ hM).le).trans
      (mul_le_mul_of_nonneg_right hdiv (mul_nonneg (abs_nonneg _) hm.le))))
    (mul_le_mul_of_nonneg_left hc.fresh hr)

omit [Nonempty X] in
theorem error_le {P Q : Polynomial ℝ}
    (h : Placement R v T M M' G) (hc : Controlled R v T m G P Q)
    (hm : 0 < m) {ρ e : ℝ} (hr : 0 ≤ ρ) (he : e ≤ exp (-G) * m) :
    (e + midScale M' G / M * markerCost R v + ρ * roundingWeight R T) / m ≤
      exp (-G) + exp (-G/2) * |P.eval G| + ρ * |Q.eval G| :=
  error_le_supported R h.admissible hc hm hr he

end TwoBand.Calibration.Period
