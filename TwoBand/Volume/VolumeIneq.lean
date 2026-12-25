import TwoBand.Volume.NeutralSub

/-!
# From calibrated trials to weighted-frame volume bounds (§§8.5–8.6)

This module keeps the six price and savings estimates separate from
the product formula. It proves their cancellation and the two limiting
arguments, first in the calibration size, then in the frame scale.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.NeutralSubstitution
open scoped Classical BigOperators Topology

/-- One application of the neutral substitution inequality at fixed G and L. -/
structure Trial where
  saving : ℝ
  price : ℝ
  fee : ℝ
  bound : saving ≤ price + fee

section Neutral
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {ι : Type} [Fintype ι]

/-- Supply a trial directly from the short-row and filtered-jet hypotheses. -/
def Trial.ofAdmissible [Profiles]
    (hCheb : ChebotarevResult E)
    (P : WindowPrice.System E)
    {X J : Type} [Finite X] [Nonempty X] [Fintype J]
    {A : Env X} {B : ℕ}
    (part : SlotPartition ι) {u_min : ℝ} (hu_min : 0 < u_min)
    (hpart_lo : ∀ i : ι, u_min ≤ (part.piece i).lo)
    (blocks : Fin B → AdmissibleBlock E ι)
    (hpart : ∀ h, (blocks h).partition = part)
    (hstab : ∀ h, (blocks h).IsStable)
    (Y : FilteredSignals E A J (fun h => (blocks h).rank))
    (T_base : Test E A) (hT : T_base.Pure)
    (S : Finset (FinPlace E)) (hS : ∀ h, (blocks h).flagSupport ⊆ S)
    (ht_nn : ∀ j h, 0 ≤ Y.d j + Y.t h)
    {κ : ℝ} (hk : 0 < κ) {δ_gap : ℝ} (hδ_gap : 0 < δ_gap)
    (hSupply : ∀ᶠ v in cofinite, FilteredJetSupply Y T_base part
      (fun h => (blocks h).leadCount)
      (fun h => (blocks h).leadRows)
      (fun h => (blocks h).leadOrders) hk δ_gap v)
    {archCost : ℝ} (hPF : ModeRPFBound P hk T_base archCost) : Trial where
  saving := ∑ v ∈ S, v.place.weight *
      (P.C.cost (T_base + Y.taps0) -
        (P.W v κ).cost (T_base + Y.tapsFlag (fun h => (blocks h).flagMatrix v)
          (fun h => (blocks h).flagWeights v)))
  price := P.C.cost (T_base + Y.tapsShift (fun h => (blocks h).delta)) -
      P.C.cost (T_base + Y.taps0)
  fee := archCost
  bound := prop_Dneutral_admissible hCheb P part hu_min hpart_lo blocks hpart hstab
    Y T_base hT S hS ht_nn hk hδ_gap hSupply hPF

end Neutral

/-- Averaging with nonnegative weights. The normalization is up to the caller. -/
def Trial.average {L : Type} [Fintype L] (X : L → Trial) (w : L → ℝ)
    (hw : ∀ i, 0 ≤ w i) : Trial where
  saving := ∑ i, w i * (X i).saving
  price := ∑ i, w i * (X i).price
  fee := ∑ i, w i * (X i).fee
  bound := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (X i).bound (hw i)

/-- The three local brackets of D5split, with pivot charges cancelled. -/
theorem local_saving {cy wy wt tz ct leaf prefixR pivot vol det contact flags
    errPrior errExchange errCold : ℝ}
    (prior : leaf + prefixR - errPrior ≤ cy - wy)
    (exchange : pivot + vol - det - contact - errExchange ≤ wy - wt - tz)
    (cold : cy - ct - tz ≤ flags + pivot + errCold) :
    leaf + prefixR + vol - det - contact - flags -
      (errPrior + errExchange + errCold) ≤ ct - wt := by
  linarith only [prior, exchange, cold]

/-- Price and savings hypotheses at one scale, after the average in L and
the sum over places. The pivot charge has the same sign in exchange and cold. -/
structure Calibrated (vol block flags energy contact det err : ℝ) where
  trial : Trial
  width : ℝ
  mass : ℝ
  logP : ℝ
  leaf : ℝ
  old : ℝ
  pivot : ℝ
  oldSaving : ℝ
  prior : ℝ
  exchange : ℝ
  cold : ℝ
  split : trial.saving = oldSaving + (prior + exchange - cold)
  price_le : trial.price ≤ -(width - logP) * mass + block + err
  fee_le : trial.fee ≤ width * mass + energy + leaf + old + err
  old_le : old - err ≤ oldSaving
  prior_le : leaf + mass * logP - err ≤ prior
  exchange_le : pivot + vol - det - contact - err ≤ exchange
  cold_le : cold ≤ flags + pivot + err

/-- All six errors are counted explicitly. -/
theorem Calibrated.inequality {vol block flags energy contact det err : ℝ}
    (x : Calibrated vol block flags energy contact det err) :
    vol ≤ block + flags + energy + contact + det + 6 * err := by
  linarith only [x.trial.bound, x.split, x.price_le, x.fee_le,
    x.old_le, x.prior_le, x.exchange_le, x.cold_le]

/-- DgraphRR by letting the calibration parameter tend to infinity at
a fixed integral graph. The row scale does not vary in this limit. -/
theorem graph_bound {vol block flags energy contact det : ℝ} {α : Type*}
    {l : Filter α} [l.NeBot] {err : α → ℝ}
    (herr : Tendsto err l (𝓝 0))
    (h : ∀ᶠ g in l, Nonempty (Calibrated vol block flags energy contact det (err g))) :
    vol ≤ block + flags + energy + contact + det := by
  have ht := tendsto_const_nhds (x := block + flags + energy + contact + det) |>.add
    (herr.const_mul 6)
  rw [mul_zero, add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [h] with g hg
  exact hg.some.inequality

section Frame
variable {B I : Type} [Fintype B] [Fintype I]

/-- Row scaling adds exactly as much block budget as it removes in the
determinant product. No sign assumption on the slopes or logarithms. -/
theorem cancel_frame_scale (e H : ℝ) (Δ b r g : B → ℝ) (R A : I → ℝ)
    (mass : e * ∑ h, r h * Δ h = ∑ i, R i) :
    (∑ h, Δ h * (b h - e * (g h + r h * H))) - (∑ i, R i * (A i - H)) =
    (∑ h, Δ h * (b h - e * g h)) - ∑ i, R i * A i := by
  have hb (h : B) : Δ h * (b h - e * (g h + r h * H)) =
      Δ h * (b h - e * g h) - e * (r h * Δ h) * H := by ring
  have hi (i : I) : R i * (A i - H) = R i * A i - R i * H := by ring
  simp_rw [hb, hi]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    mass, ← Finset.sum_mul]
  ring

/-- Weighted-frame limit from integral graph inequalities, after the
calibration limit at each fixed H. Here A is the average logarithm of the
integral row multiplier. The three convergence hypotheses concern block
volumes, total flag charge and row scales respectively. -/
theorem weighted_frame (e vol det : ℝ) (Δ b r g : B → ℝ)
    (R price contact energy logt : I → ℝ) (s : ℝ)
    (mass : e * ∑ h, r h * Δ h = ∑ i, R i)
    {G : ℝ → B → ℝ} {S : ℝ → ℝ} {A : ℝ → I → ℝ}
    (hG : ∀ h, Tendsto (fun H => G H h + r h * H) atTop (𝓝 (g h)))
    (hS : Tendsto S atTop (𝓝 s))
    (hA : ∀ i, Tendsto (fun H => A H i - H) atTop (𝓝 (price i / e + logt i)))
    (graph : ∀ᶠ H in atTop, vol ≤ (∑ h, Δ h * (b h - e * G H h)) + e * S H +
      (∑ i, energy i) + (∑ i, contact i) + (det - ∑ i, R i * A H i)) :
    vol ≤ (∑ h, Δ h * (b h - e * g h)) + e * s +
      (∑ i, (contact i - price i * R i / e + energy i)) + det - ∑ i, R i * logt i := by
  have hb := tendsto_finsetSum Finset.univ fun h _ =>
    (tendsto_const_nhds (x := b h) |>.sub ((hG h).const_mul e)).const_mul (Δ h)
  have ha := tendsto_finsetSum Finset.univ fun i _ => (hA i).const_mul (R i)
  have ht := ((hb.sub ha).add (hS.const_mul e)).add
    (tendsto_const_nhds (x := (∑ i, energy i) + (∑ i, contact i) + det))
  have hl : vol ≤ (∑ h, Δ h * (b h - e * g h)) -
      (∑ i, R i * (price i / e + logt i)) + e * s +
      ((∑ i, energy i) + (∑ i, contact i) + det) := by
    apply ge_of_tendsto ht
    filter_upwards [graph] with H hH
    rw [cancel_frame_scale e H Δ b r (G H) R (A H) mass]
    linarith only [hH]
  have hi (i : I) : R i * (price i / e + logt i) =
      price i * R i / e + R i * logt i := by ring
  simp_rw [hi, Finset.sum_add_distrib] at hl
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith only [hl]

/-- The uniform row weight used in the even symmetric power. -/
theorem weighted_frame_uniform (e vol det : ℝ) (Δ b r g : B → ℝ)
    (R price contact energy : I → ℝ) (s Λ : ℝ)
    (mass : e * ∑ h, r h * Δ h = ∑ i, R i)
    {G : ℝ → B → ℝ} {S : ℝ → ℝ} {A : ℝ → I → ℝ}
    (hG : ∀ h, Tendsto (fun H => G H h + r h * H) atTop (𝓝 (g h)))
    (hS : Tendsto S atTop (𝓝 s))
    (hA : ∀ i, Tendsto (fun H => A H i - H) atTop (𝓝 (price i / e + log Λ⁻¹)))
    (graph : ∀ᶠ H in atTop, vol ≤ (∑ h, Δ h * (b h - e * G H h)) + e * S H +
      (∑ i, energy i) + (∑ i, contact i) + (det - ∑ i, R i * A H i)) :
    vol ≤ (∑ h, Δ h * (b h - e * g h)) + e * s +
      (∑ i, (contact i - price i * R i / e + energy i)) + det + log Λ * ∑ i, R i := by
  have h := weighted_frame e vol det Δ b r g R price contact energy (fun _ => log Λ⁻¹)
    s mass hG hS hA graph
  rw [← Finset.sum_mul, log_inv, mul_neg, sub_neg_eq_add, mul_comm _ (log Λ)] at h
  exact h

end Frame

end TwoBand.Volume
