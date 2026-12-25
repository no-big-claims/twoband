import TwoBand.Volume.VolumeIneq
import TwoBand.Height.SymPower

/-!
# Weighted comparison for one symmetric block and auxiliary scalar blocks

The block indexed by none is the even symmetric power. Each other block
is a scalar block. This constructs a transfer from a family of calibrated
trials for integral graphs. It does not supply those trials.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Height.SymTransferInputs

open TwoBand.Volume Real Filter
open scoped BigOperators Classical Topology

variable {n e : ℕ} {V P H : Type} [Fintype V] [Fintype P] [Fintype H]
    (X : SymTransferInputs n e V P H)

def volume : ℝ := (∑ v, X.n_v v * X.D_v_sym v) + ∑ h, X.C_sc h

def flags : ℝ := ∑ v, X.n_v v * ((dynkinIndex n : ℝ) * X.w_v v * X.h_alpha v)

def delta : Option H → ℝ
  | none => X.Δ_sym
  | some h => X.R_sc h / e

def price : Option H → ℝ
  | none => X.B_sym
  | some h => X.B_sc h

def metric : Option H → ℝ
  | none => X.G_sym_val
  | some _ => 0

def rank (n : ℕ) : Option H → ℝ
  | none => symRank n
  | some _ => 1

lemma block_sum :
    ∑ h, X.delta h * (X.price h - (e : ℝ) * X.metric h) =
    X.Δ_sym * (X.B_sym - (e : ℝ) * X.G_sym_val) + ∑ h, X.B_sc h * X.R_sc h / e := by
  rw [Fintype.sum_option]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [delta, price, metric, mul_zero, sub_zero]
  ring

/-- This records the hypotheses still required from the arithmetic construction.
The two scales are distinct. At each fixed H, the calibration error tends to
zero. Convergence of the rescaled metrics is only needed as H tends to infinity. -/
structure GraphFamily where
  G : ℝ → Option H → ℝ
  S : ℝ → ℝ
  A : ℝ → P → ℝ
  mass : (e : ℝ) * ∑ h, rank n h * X.delta h = ∑ i, X.R_pkt i
  blockLimit : ∀ h, Tendsto (fun u => G u h + rank n h * u) atTop (𝓝 (X.metric h))
  flagLimit : Tendsto S atTop (𝓝 X.flags)
  rowLimit : ∀ i, Tendsto (fun u => A u i - u) atTop (𝓝 (X.B_pkt i / e - X.logLambda))
  trials : ∀ᶠ u in atTop, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ g in atTop, Nonempty (Calibrated X.volume
      (∑ h, X.delta h * (X.price h - (e : ℝ) * G u h)) ((e : ℝ) * S u)
      (∑ i, X.leafEnergySum i) (∑ i, X.C_pkt i) (X.D_mult_int - ∑ i, X.R_pkt i * A u i)
      (err g))

/-- No global volume comparison is assumed in the input to this constructor. -/
def transfer (Y : X.GraphFamily) : SymTransferData n e V P H where
  toSymTransferInputs := X
  h_vol_comp := by
    have hg : ∀ᶠ u in atTop, X.volume ≤
        (∑ h, X.delta h * (X.price h - (e : ℝ) * Y.G u h)) + (e : ℝ) * Y.S u +
        (∑ i, X.leafEnergySum i) + (∑ i, X.C_pkt i) +
        (X.D_mult_int - ∑ i, X.R_pkt i * Y.A u i) := by
      filter_upwards [Y.trials] with u hu
      obtain ⟨err,he,ht⟩ := hu
      exact graph_bound he ht
    have ha : ∀ i, Tendsto (fun u => Y.A u i - u) atTop
        (𝓝 (X.B_pkt i / e + log (exp X.logLambda)⁻¹)) := by
      simp only [log_inv, log_exp, ← sub_eq_add_neg]
      exact Y.rowLimit
    have hh := weighted_frame_uniform e X.volume X.D_mult_int X.delta X.price (rank n)
      X.metric X.R_pkt X.B_pkt X.C_pkt X.leafEnergySum X.flags (exp X.logLambda)
      Y.mass Y.blockLimit Y.flagLimit ha hg
    rw [X.block_sum, log_exp] at hh
    exact hh

end TwoBand.Height.SymTransferInputs
