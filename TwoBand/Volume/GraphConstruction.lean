import TwoBand.Volume.SymFrame
import TwoBand.Volume.FrameRealization

/-!
# From calibrated integral graphs to a symmetric transfer (§8.6)

The finite input specifies the packet rows, the desired column metrics, and the
row prefixes computing the block volumes and flag charge. The admissibility
inequality is the uniform specialization of `eq:Dframe`.

`FiniteFrame.transfer_of_calibrated_graphs` constructs the comparison from
calibrations for integral graphs. The three limits in `GraphFamily` follow
from the actual rounded matrices and scalars. A weaker sufficient hypothesis
`Rounded.calibrated` only asks for calibrations along one rounded family.
The arithmetic construction of those calibrations remains a separate input.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Height.SymTransferInputs

open TwoBand.Volume Real Filter NumberField Matrix
open scoped BigOperators Classical Topology ComplexConjugate ComplexOrder

variable {n e : ℕ} {V P H : Type} [Fintype V] [Fintype P] [Fintype H]
  {E ι J : Type} [Field E] [NumberField E] [Fintype ι] [Fintype J]

/-- Finite data for the comparison. The index `J` may combine the supported places,
blocks and flag steps. The local degrees can be absorbed in `weight`. -/
structure FiniteFrame (X : SymTransferInputs n e V P H)
    (E ι J : Type) [Field E] [NumberField E] [Fintype ι] [Fintype J] where
  rows : P → ι → E
  G : (E →+* ℂ) → Matrix ι ι ℂ
  positive : ∀ σ, (G σ).PosDef
  conjugate : ∀ σ i j, G (star σ) i j = conj (G σ i j)
  admissible : ∀ σ y, framePacketSq σ (fun _ => exp (-X.logLambda)) rows y ≤
    (star y ⬝ᵥ (G σ) *ᵥ y).re
  block : Option H → FrameQuotient (E →+* ℂ) ι
  ranks : ∀ h, ((block h).rank : ℝ) = rank n h
  metrics : ∀ h, (block h).logVolume G = X.metric h
  flag : J → FrameQuotient (E →+* ℂ) ι
  weight : J → ℝ
  balanced : ∑ j, weight j * (flag j).rank = 0
  flags : ∑ j, weight j * (flag j).logVolume G = X.flags
  totalMass : ∑ i, X.R_pkt i = (e : ℝ) * (symRank n : ℝ) * X.Δ_sym + ∑ h, X.R_sc h

namespace FiniteFrame

variable {X : SymTransferInputs n e V P H} (F : X.FiniteFrame E ι J)

/-- The graph column metric includes both the coordinate and the residual rows. -/
def graphMetric (a : P → 𝓞 E) (A : Matrix ι ι (𝓞 E)) (σ : E →+* ℂ) : Matrix ι ι ℂ :=
  frameGraphMatrix σ (fun i => X.B_pkt i / e) F.rows a A

def blockVolume (a : P → 𝓞 E) (A : Matrix ι ι (𝓞 E)) (h : Option H) : ℝ :=
  (F.block h).logVolume (F.graphMetric a A)

def flagCharge (a : P → 𝓞 E) (A : Matrix ι ι (𝓞 E)) : ℝ :=
  ∑ j, F.weight j * (F.flag j).logVolume (F.graphMetric a A)

def meanLogScale (a : P → 𝓞 E) (i : P) : ℝ :=
  (∑ σ : E →+* ℂ, log ‖σ (a i)‖) / (Fintype.card (E →+* ℂ) : ℝ)

/-- The exact numerical calibration needed at a single integral graph.
The calibration parameter tends to infinity with the graph held fixed. -/
def calibrate (a : P → 𝓞 E) (A : Matrix ι ι (𝓞 E)) : Prop :=
  ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ g in atTop, Nonempty (Calibrated X.volume
      (∑ h, X.delta h * (X.price h - (e : ℝ) * F.blockVolume a A h))
      ((e : ℝ) * F.flagCharge a A) (∑ i, X.leafEnergySum i) (∑ i, X.C_pkt i)
      (X.D_mult_int - ∑ i, X.R_pkt i * meanLogScale a i) (err g))

/-- The arithmetic hypothesis for arbitrary integral graphs with nonzero packet
scalars. It does not impose any convergence conditions on the frame. -/
def CalibratedGraphs : Prop :=
  ∀ (a : P → 𝓞 E) (A : Matrix ι ι (𝓞 E)), (∀ i, a i ≠ 0) →
    (∀ i j, ∃ z : 𝓞 E, (z : E) = (a i : E) * F.rows i j) → F.calibrate a A

include F in
lemma mass : (e : ℝ) * ∑ h, rank n h * X.delta h = ∑ i, X.R_pkt i := by
  have he : (e : ℝ) ≠ 0 := by exact_mod_cast X.he.ne'
  rw [F.totalMass, Fintype.sum_option, mul_add, Finset.mul_sum]
  congr 1
  · simp only [rank, delta]
    ring
  · exact Finset.sum_congr rfl fun h _ => by simp only [rank, delta]; field_simp

/-- A rounded realization. Existence follows from the semidefinite square root
and lattice rounding, independently of any calibration. -/
structure Rounded where
  a : ℝ → P → 𝓞 E
  A : ℝ → Matrix ι ι (𝓞 E)
  integral : ∀ u i j, ∃ z : 𝓞 E, (z : E) = (a u i : E) * F.rows i j
  nonzero : ∀ᶠ u in atTop, ∀ i, a u i ≠ 0
  scale : ∀ (σ : E →+* ℂ) i, Tendsto (fun u => (exp (-u - X.B_pkt i / e) : ℂ) * σ (a u i))
    atTop (𝓝 (exp (-X.logLambda) : ℂ))
  column : ∀ σ y, Tendsto (fun u => exp (-2 * u) *
    frameGraphSq σ (fun i => X.B_pkt i / e) F.rows (a u) (A u) y)
    atTop (𝓝 (star y ⬝ᵥ (F.G σ) *ᵥ y).re)

theorem nonempty_rounded : Nonempty F.Rounded := by
  obtain ⟨a, A, ha, hn, hs, hc⟩ := exists_weighted_frame_realization
    (fun _ _ => exp (-X.logLambda)) (fun i => X.B_pkt i / e) F.rows F.G
    (fun _ _ => rfl) (fun _ _ => exp_pos _) (fun σ => (F.positive σ).isHermitian)
    F.conjugate F.admissible
  exact ⟨⟨a, A, ha, hn, hs, hc⟩⟩

namespace Rounded

variable {F} (R : F.Rounded)

/-- A family indexed by the scale, with no free metric parameters. -/
def M (u : ℝ) := F.graphMetric (R.a u) (R.A u)

lemma positive (u : ℝ) (σ : E →+* ℂ) : (R.M u σ).PosDef :=
  frameGraphMatrix_posDef σ (fun i => X.B_pkt i / e) F.rows (R.a u) (R.A u)

lemma matrixLimit (σ : E →+* ℂ) :
    Tendsto (fun u => (exp (-2 * u) : ℂ) • R.M u σ) atTop (𝓝 (F.G σ)) :=
  tendsto_frameGraphMatrix σ (fun i => X.B_pkt i / e) F.rows R.a R.A (F.positive σ).isHermitian (R.column σ)

lemma blockLimit (h : Option H) :
    Tendsto (fun u => F.blockVolume (R.a u) (R.A u) h + rank n h * u)
      atTop (𝓝 (X.metric h)) := by
  rw [← F.ranks h, ← F.metrics h]
  exact (F.block h).tendsto_logVolume R.positive F.positive R.matrixLimit

lemma flagLimit :
    Tendsto (fun u => F.flagCharge (R.a u) (R.A u)) atTop (𝓝 X.flags) := by
  rw [← F.flags]
  exact FrameQuotient.tendsto_charge F.flag F.weight F.balanced R.positive F.positive R.matrixLimit

lemma rowLimit (i : P) :
    Tendsto (fun u => meanLogScale (R.a u) i - u)
      atTop (𝓝 (X.B_pkt i / e - X.logLambda)) := by
  have h := tendsto_frame_log_mean_offset (t := fun _ _ => exp (-X.logLambda))
    (a := R.a) (c := fun i => X.B_pkt i / e) (fun _ _ => exp_pos _) R.scale i
  have hn : (Fintype.card (E →+* ℂ) : ℝ) ≠ 0 := by positivity
  simpa only [meanLogScale, log_exp, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    mul_div_cancel_left₀ _ hn, sub_eq_add_neg] using h

/-- Sufficient to calibrate only the rounded family for all large scales. -/
def calibrated : Prop := ∀ᶠ u in atTop, F.calibrate (R.a u) (R.A u)

lemma calibrated_of_all (h : F.CalibratedGraphs) : R.calibrated := by
  filter_upwards [R.nonzero] with u hu
  exact h _ _ hu (R.integral u)

/-- All three limiting hypotheses are now proved from the rounded realization. -/
def graphFamily (h : R.calibrated) : X.GraphFamily where
  G u := F.blockVolume (R.a u) (R.A u)
  S u := F.flagCharge (R.a u) (R.A u)
  A u := meanLogScale (R.a u)
  mass := F.mass
  blockLimit := R.blockLimit
  flagLimit := R.flagLimit
  rowLimit := R.rowLimit
  trials := h

def transfer (h : R.calibrated) : SymTransferData n e V P H :=
  X.transfer (R.graphFamily h)

end Rounded

/-- A finite-dimensional weighted frame and calibrated integral graphs produce an
actual symmetric transfer, with the original numerical inputs definitionally preserved. -/
def transfer_of_calibrated_graphs (h : F.CalibratedGraphs) : SymTransferData n e V P H :=
  let R := Classical.choice F.nonempty_rounded
  R.transfer (R.calibrated_of_all h)

@[simp] theorem transfer_inputs (h : F.CalibratedGraphs) :
    (F.transfer_of_calibrated_graphs h).toSymTransferInputs = X := rfl

theorem exists_transfer (h : F.CalibratedGraphs) :
    ∃ T : SymTransferData n e V P H, T.toSymTransferInputs = X :=
  ⟨F.transfer_of_calibrated_graphs h, F.transfer_inputs h⟩

end FiniteFrame

end TwoBand.Height.SymTransferInputs
