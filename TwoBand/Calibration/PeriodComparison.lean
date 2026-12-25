import TwoBand.Calibration.StepTransfer
import TwoBand.Calibration.ModuleOutputs
import TwoBand.Calibration.PeriodUpdate

/-!
Full-sector linear outputs at zero scale, with the original and updated
marker budgets. A single tap can mix every packet. Its codomain can be
any module on which multiplication by the split prime is injective.
This includes the literal form and every finite target of order coprime
to that prime.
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
    {G M' : ℝ} {x : J → LeafPath t → X → BatchRing K q δ}
    {x' : J → LeafPath t → X × Digits R → BatchRing K q δ}

theorem sends_outputs {p : ℕ} (r : Family A δ ta H x) (r' : Family (A.prod (tags R)) δ ta H x')
    {κ : ℝ} (L : ScaledModel v κ) (hH : 0 ≤ H) (hdepth : 3 ^ t.height * H ≤ T)
    (c : LeafPath t → 𝓞 K) (hp : ∀ l, c l ∣ (p : 𝓞 K))
    (noise : J → LeafPath t → Digits R → BatchRing K q δ)
    (hx : ∀ j l w d, x' j l (w,d) = BatchRing.scalar (c l) * x j l w + noise j l d)
    (b : N → Output K (J × Fin q))
    (hm : ∀ i, (b i).Good p) (hh : ∀ i, (b i).h ≤ H) :
    Sends R (L := L) r.C r'.C 1 1 T
      ((outputs b r.typed).read L) ((outputs b r'.typed).read L) := by
  have hc : (∏ l, c l) ∣ (p : 𝓞 K) ^ Fintype.card (LeafPath t) := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      Finset.prod_dvd_prod_of_dvd (s := Finset.univ) c (fun _ => (p : 𝓞 K))
        (fun l _ => hp l)
  intro W w h₁ h₂ hu hd
  have diff : W.At (up H) (fun i a => r'.out ((w i a).1,(w i a).2.2) -
      (∏ l, c l) • r.out ((w i a).1.1,(w i a).2.1) :
      W.Val (fun _ => J × Fin q → 𝓞 K)) :=
    World.at_pi.mpr (family_difference R r r' L hH hdepth c noise hx W w h₁ h₂ hd)
  refine sees_outputs.mpr ⟨h₁.assigns, fun j => ?_⟩
  have hn := (sees_outputs.mp hu).2 j
  have he := hn.sub ((diff.map fun _ => (b j).f).cool (by simpa using hh j))
  refine he.of_factors (.of_forall fun i a a' ha => (b j).cancel (hm j) hc ?_)
  simpa only [Pi.sub_apply,map_sub,map_smul,sub_sub_cancel] using ha

variable {k : ℕ} (δ : 𝓞 K) (ta : TreeAngle t η I)
    (idx : J → LeafPath t → Fin k → F) (B : J → LeafPath t → Matrix (Fin q) (Fin k) (𝓞 K))

/-- The cost c of the period comparison. The normalizer is supplied
separately so one can take the number of packets times the leaf
dimension times the output sector mass. -/
def normalized (r : Original R δ ta idx B H) (P : System K)
    (T m : ℝ) (b : N → Output K (J × Fin q)) : ℝ :=
  (relative r (before R T) (outputs b r.typed) P.C - budget R T) / m

set_option maxHeartbeats 850000 in
theorem period_comparison_supported {p : ℕ} (h : Admissible R v T M M' G p)
    {c : LeafPath t → 𝓞 K} (hc : Layout R ta idx v c p)
    (hH : 0 ≤ H) (hdepth : 3 ^ t.height * H ≤ T)
    (r : Original R δ ta idx B H) (r' : Enlarged R δ ta idx B H)
    (P : System K) (b : N → Output K (J × Fin q))
    (hm : ∀ i, (b i).Good p) (hh : ∀ i, (b i).h ≤ H)
    {ρ : ℝ} (hlen : ∀ l j, ∑ i ∈ (R l).s j, addedLen R l j i ≤ log (v.resPrime.val : ℝ) + ρ)
    (S : F → Row K (X × Digits R) (A.prod (tags R))) {m : ℝ} (hpos : 0 < m) :
    normalized R δ ta idx B r P T m b -
      (r.C.err + r'.C.err + midScale M' G / M * markerCost R v + ρ * roundingWeight R T) / m ≤
      normalized (updated R S) δ ta idx B r' P T m b := by
  have hw := step_transfer_supported R P h r r' (outputs_taps b r.typed) (outputs_taps b r'.typed)
    (fun L => sends_outputs R r r' L hH hdepth c hc.divisor
      (fun j => digitInput δ R (idx j) (B j))
      (fun j => input_eq δ R (idx j) (B j) c (hc.common j)) b hm hh) (addedLen R) hlen
  unfold normalized
  rw [before_updated,budget_updated,← sub_div]
  apply div_le_div_of_nonneg_right _ hpos.le
  change relative r (before R T) (outputs b r.typed) P.C - budget R T - _ ≤
    relative r' (afterStep R T) (outputs b r'.typed) P.C - _
  linarith only [hw]

theorem period_comparison (h : Placement R v T M M' G)
    {c : LeafPath t → 𝓞 K} (hc : Layout R ta idx v c)
    (hH : 0 ≤ H) (hdepth : 3 ^ t.height * H ≤ T)
    (r : Original R δ ta idx B H) (r' : Enlarged R δ ta idx B H)
    (P : System K) (b : N → Output K (J × Fin q))
    (hm : ∀ i, (b i).Good v.resPrime.val) (hh : ∀ i, (b i).h ≤ H)
    {ρ : ℝ} (hlen : ∀ l j, ∑ i ∈ (R l).s j, addedLen R l j i ≤ log (v.resPrime.val : ℝ) + ρ)
    (S : F → Row K (X × Digits R) (A.prod (tags R))) {m : ℝ} (hpos : 0 < m) :
    normalized R δ ta idx B r P T m b -
      (r.C.err + r'.C.err + midScale M' G / M * markerCost R v + ρ * roundingWeight R T) / m ≤
      normalized (updated R S) δ ta idx B r' P T m b :=
  period_comparison_supported R δ ta idx B h.admissible hc hH hdepth r r' P b hm hh hlen S hpos

end TwoBand.Calibration.Period
