import TwoBand.Calibration.PeriodStep
import OAI.NumberTheory.Beal.Gauss.Existence
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.WindowPrice.Existence

/-!
Zero-scale comparison for any tap lists related by joint recovery.
The coefficient of the restoration error depends only on the old rows.
No assumption on the number, heights, or fees of auxiliary readings
enters that coefficient.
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
variable {J N : Type} [Fintype N]
    {I : Sector} {t : GateTree} {η : ℝ} {q : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ}
    {F : Type} [Fintype F] {T M : ℝ} (R : F → Row K X A)
    {G M' : ℝ} {x : J → LeafPath t → X → BatchRing K q δ}
    {x' : J → LeafPath t → X × Digits R → BatchRing K q δ}

/-- The standard pricing systems used by the comparison exist for each
number field, using the released cone, profile and sensor results. -/
theorem pricing_system (K : Type) [Field K] [NumberField K] :
    Nonempty (System K) := by
  have := Cone.costs
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  exact WindowPrice.from_inputs Gauss.existence WindowPrice.sensorFormula K

def relative (r : Family A δ ta H x) (m : Test K A)
    (u : Test K (A.prod r.E)) (p : TestPrice K) : ℝ :=
  (background r.C 1).net p (m.pull Env.local_fst + u)

set_option maxHeartbeats 850000 in
theorem step_transfer_supported (P : System K) {p : ℕ} (h : Admissible R v T M M' G p)
    (r : Family A δ ta H x) (r' : Family (A.prod (tags R)) δ ta H x')
    {u : Test K (A.prod r.E)} {u' : Test K ((A.prod (tags R)).prod r'.E)}
    (hu : u.Taps) (hu' : u'.Taps)
    (hs : ∀ L : ScaledModel v (midScale M' G),
      Sends R (L := L) r.C r'.C 1 1 T (u.read L) (u'.read L))
    (len : ∀ l, Fin (R l).k → ℕ → ℝ) {ρ : ℝ}
    (hlen : ∀ l j, ∑ i ∈ (R l).s j, len l j i ≤ log (v.resPrime.val : ℝ) + ρ) :
    relative r (before R T) u P.C + debit R T len ≤
      relative r' (afterStep R T) u' P.C +
        (r.C.err + r'.C.err + midScale M' G / M * markerCost R v + ρ * roundingWeight R T) := by
  have := Cone.costs
  have := bose
  have := profiles
  obtain ⟨hM,hκ,_⟩ := midScale_bounds h.positive h.gap
  have ha : ((before R T).pull Env.local_fst + u).Pure :=
    (Test.all_add ..).mpr ⟨pull_pure Env.local_fst (before_pure R T),hu.pure⟩
  have hb : ((afterStep R T).pull Env.local_fst + u').Pure :=
    (Test.all_add ..).mpr ⟨pull_pure Env.local_fst (after_pure R T),hu'.pure⟩
  have hw := Background.cold (v := v) P hκ
    (approx_background r.C 1) (approx_background r'.C 1) ha hb
    (D := capacity R T) (E := r.C.err + r'.C.err +
      restoration R (midScale M' G * log (v.resPrime.val : ℝ) / M)) (by
        intro L
        have hL := warm_shadows_supported R h.unit hM h.nonneg h.good h.split_e h.split_f
          zero_le_one zero_le_one (hs L)
        rw [one_mul,one_mul, ← sub_add_eq_add_sub] at hL
        rw [Test.read_add,Test.read_add,Test.read_pull,Test.read_pull]
        exact hL)
  rw [map_add,fee_fst,hu.fee,add_zero,← mul_div_assoc] at hw
  have hc := before_loss_le R T hM (fun j => (h.good j).hM) hκ.le v.place.weight_pos.le
    (log (v.resPrime.val : ℝ))
  have hd := debit_le R h.good h.split_f h.distinct h.nonneg hlen
  rw [rounding] at hd
  unfold markerCost relative
  linarith only [hw,hc,hd]

theorem step_transfer (P : System K) (h : Placement R v T M M' G)
    (r : Family A δ ta H x) (r' : Family (A.prod (tags R)) δ ta H x')
    {u : Test K (A.prod r.E)} {u' : Test K ((A.prod (tags R)).prod r'.E)}
    (hu : u.Taps) (hu' : u'.Taps)
    (hs : ∀ L : ScaledModel v (midScale M' G),
      Sends R (L := L) r.C r'.C 1 1 T (u.read L) (u'.read L))
    (len : ∀ l, Fin (R l).k → ℕ → ℝ) {ρ : ℝ}
    (hlen : ∀ l j, ∑ i ∈ (R l).s j, len l j i ≤ log (v.resPrime.val : ℝ) + ρ) :
    relative r (before R T) u P.C + debit R T len ≤
      relative r' (afterStep R T) u' P.C +
        (r.C.err + r'.C.err + midScale M' G / M * markerCost R v + ρ * roundingWeight R T) :=
  step_transfer_supported R P h.admissible r r' hu hu' hs len hlen

end TwoBand.Calibration.Period
