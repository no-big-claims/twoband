import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import TwoBand.Archimedean.Kernel
import TwoBand.Archimedean.PolyDeform
import OAI.NumberTheory.Beal.Cone
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Profile.Hinge
import OAI.NumberTheory.Beal.Profile.Laws
import OAI.NumberTheory.Beal.Profile.LogHaar
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.Mean.Solve
import OAI.NumberTheory.Beal.Weighted
import OAI.NumberTheory.Beal.Gauss.Arch
import OAI.NumberTheory.Beal.Gauss.BatchArch
import OAI.NumberTheory.Beal.Gauss.Box
import OAI.NumberTheory.Beal.Gauss.Calm
import OAI.NumberTheory.Beal.Gauss.Coefficients
import OAI.NumberTheory.Beal.Gauss.ConstantTensors
import OAI.NumberTheory.Beal.Gauss.Core
import OAI.NumberTheory.Beal.Gauss.Descent
import OAI.NumberTheory.Beal.Gauss.Dominance
import OAI.NumberTheory.Beal.Gauss.Existence
import OAI.NumberTheory.Beal.Gauss.Extend
import OAI.NumberTheory.Beal.Gauss.LocalModel
import OAI.NumberTheory.Beal.Gauss.PolynomialFormula
import OAI.NumberTheory.Beal.Gauss.Sign
import OAI.NumberTheory.Beal.Gauss.TensorTrials
import OAI.NumberTheory.Beal.Gauss.Valid
import OAI.NumberTheory.Beal.Gauss.Zoom
import OAI.NumberTheory.Beal.PowerPrice.Empirical
import OAI.NumberTheory.Beal.PowerPrice.Loss
import OAI.NumberTheory.Beal.PowerPrice.Penalty
import OAI.NumberTheory.Beal.PowerPrice.Zoom
import OAI.NumberTheory.Beal.ProbeCalculus.Partition
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.Sensor.Seed
import OAI.NumberTheory.Beal.Sensor.Toll
import OAI.NumberTheory.Beal.Sensor.Listening
import OAI.NumberTheory.Beal.Sensor.Measure
import OAI.NumberTheory.Beal.Sensor.Port
import OAI.NumberTheory.Beal.Sensor.Trajectory
import OAI.NumberTheory.Beal.Sensor.Depth
import OAI.NumberTheory.Beal.Sensor.Reduction
import OAI.NumberTheory.Beal.Sensor.Bracket
import OAI.NumberTheory.Beal.Sensor.Account
import OAI.NumberTheory.Beal.Sensor.Send
import OAI.NumberTheory.Beal.Sensor.FormulaLimit
import OAI.NumberTheory.Beal.WindowPrice.Candidate
import OAI.NumberTheory.Beal.WindowPrice.Existence
import OAI.NumberTheory.Beal.WindowPrice.Factors
import OAI.NumberTheory.Beal.WindowPrice.Frame
import OAI.NumberTheory.Beal.WindowPrice.Grid
import OAI.NumberTheory.Beal.WindowPrice.ProtocolBounds
import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Beal.WindowPrice.Reduce
import OAI.NumberTheory.Beal.WindowPrice.Solo
import OAI.NumberTheory.Beal.WindowPrice.Standard
import OAI.NumberTheory.Beal.WindowPrice.Unmask
import OAI.NumberTheory.Beal.WindowProtocol.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Admissible
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Relay
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Score
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Wire
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Amp
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Arithmetic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection
import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade

/-!
# Cascade Inequality, Dilation-Invariant Pricing, and Theorem `thm:A`

Formalizes Section 5 of `spectral-main.tex` (lines 3041–5329 and 5768–5902):

1. **Dilation-invariant pricing (`§5.1`)**: multiplicatively invariant mean `invFactorMean` on
   `Factor = ℝ_{>0}`, test dilation `Test.dilate`, and dilation-invariant cold/warm functionals
   extending `OAI.NumberTheory.Beal.WindowPrice.System K`.
2. **Deformed height obstruction & empirical height bound (`§5.5 lem:A5emp`, `eq:A5emp`)**:
   per-infinite-place height obstruction upgraded from `ThermalPrice.Height` (`heightObstruction`),
   thermalization with finite-sum archimedean decompositions, global tower limit, universal
   `Gauss.CorePlus` system, and the empirical height bound with polynomial deformation.
3. **Local power-sensor estimates (`§5.3 lem:A2`, `lem:A3`)** and **cascade product formula
   (`§5.2 prop:A1`, `§5.4 lem:A4`)**.
4. **Matrix rule (`§5.6 cor:A5`)** removing tails by dilation on the simplex, arbitrary endpoint
   perturbation, and exact angular taps.
5. **Theorem `thm:A`** (joint archimedean cost for conjugate windows: `eq:A-PF`, `eq:A-adjustable`,
   `eq:A-fee`, and the uniform `Y → ∞` asymptotic) and unconditional `exists_jointWindowSystem`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Archimedean

open Real Filter Topology NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Mean
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators Classical Matrix

/-! ## Section 1 · Multiplicatively Invariant Mean on `ℝ_{>0}` and Test Dilation (`§5.1`) -/

section DilationMean

private def invTargets : Set (Factor → ℝ) :=
  {f | Mean.Bdd f ∧ ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (w : J → Factor),
    ∀ g : Factor, 0 ≤ ∑ j, f (g * w j)}

private lemma invTargets_zero : (0 : Factor → ℝ) ∈ invTargets :=
  ⟨Mean.Bdd.const 0, Unit, inferInstance, inferInstance, fun _ => 1, by simp⟩

private lemma invTargets_add {f h : Factor → ℝ} (hf : f ∈ invTargets) (hh : h ∈ invTargets) :
    f + h ∈ invTargets := by
  obtain ⟨bf, I, _, _, u, hf⟩ := hf
  obtain ⟨bh, J, _, _, v, hh⟩ := hh
  refine ⟨bf.add bh, I × J, inferInstance, inferInstance, fun p => u p.1 * v p.2, fun g => ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  apply add_nonneg
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_nonneg fun j _ => ?_
    simpa only [mul_comm (u _) (v j), ← mul_assoc] using hf (g * v j)
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun i _ => ?_
    simpa only [mul_assoc] using hh (g * u i)

private lemma exists_invFactorMean : ∃ m : Mean Factor, ∀ f ∈ invTargets, 0 ≤ m f := by
  refine Mean.solve invTargets invTargets_zero
    (fun _ hf _ hh => ⟨_, invTargets_add hf hh, fun _ => le_rfl⟩) ?_ (fun _ h => h.1)
  rintro f ⟨-, J, _, _, w, hf⟩ ε hε
  by_contra! hbad
  have hneg : ∑ j : J, f (1 * w j) < 0 :=
    Finset.sum_neg (fun j _ => lt_trans (lt_add_of_pos_right _ hε) (hbad _)) Finset.univ_nonempty
  exact (hf 1).not_gt hneg

/-- A multiplicatively invariant mean on bounded functions on `Factor = ℝ_{>0}` (`§5.1`,
lines 3194–3206). -/
def invFactorMean : Mean Factor := exists_invFactorMean.choose

lemma invFactorMean_nonneg_of_mem {f : Factor → ℝ} (hf : f ∈ invTargets) :
    0 ≤ invFactorMean f :=
  exists_invFactorMean.choose_spec f hf

private def factorInv (s : Factor) : Factor :=
  ⟨s.val⁻¹, inv_pos.mpr s.property⟩

private lemma mul_factorInv_cancel (s : Factor) : s * factorInv s = 1 :=
  Subtype.ext (mul_inv_cancel₀ s.property.ne')

private lemma factorInv_mul_cancel (s : Factor) : factorInv s * s = 1 :=
  Subtype.ext (inv_mul_cancel₀ s.property.ne')

private lemma invFactorMean_mul_ge {f : Factor → ℝ} (hf : Mean.Bdd f) (s : Factor) :
    invFactorMean f ≤ invFactorMean (fun g => f (g * s)) := by
  obtain ⟨B, hB⟩ := hf
  have hfs : Mean.Bdd (fun g => f (g * s)) := ⟨B, fun g => hB (g * s)⟩
  have hdiff_bdd : Mean.Bdd (fun g => f (g * s) - f g) := hfs.sub ⟨B, hB⟩
  suffices h0 : 0 ≤ invFactorMean (fun g => f (g * s) - f g) by
    rw [Mean.sub] at h0
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * B / ε) 0)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    exact_mod_cast this
  have hN_gt : 2 * B / ε < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hNe : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  let hfun : Factor → ℝ := fun g => f (g * s) - f g + ε
  have hmem : hfun ∈ invTargets := by
    refine ⟨hdiff_bdd.add (Mean.Bdd.const ε), Fin N, inferInstance, hNe,
      fun j => s ^ j.val, fun g => ?_⟩
    have htele : ∑ j : Fin N, (f (g * s ^ j.val * s) - f (g * s ^ j.val)) =
        f (g * s ^ N) - f g := by
      have hpow : ∀ j : Fin N, g * s ^ j.val * s = g * s ^ (j.val + 1) := fun j => by
        rw [mul_assoc, pow_succ]
      simp_rw [hpow]
      rw [Fin.sum_univ_eq_sum_range (fun k => f (g * s ^ (k + 1)) - f (g * s ^ k))]
      simpa using Finset.sum_range_sub (fun k => f (g * s ^ k)) N
    have hsum : ∑ j : Fin N, hfun (g * s ^ j.val) = f (g * s ^ N) - f g + (N : ℝ) * ε := by
      simp only [hfun, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, htele]
    rw [hsum]
    have h1 : -B ≤ f (g * s ^ N) := neg_le_of_abs_le (hB _)
    have h2 : f g ≤ B := le_of_abs_le (hB _)
    have h3 : 2 * B < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    linarith
  have hge := invFactorMean_nonneg_of_mem hmem
  have hadd : invFactorMean hfun = invFactorMean (fun g => f (g * s) - f g) + ε := by
    change invFactorMean (fun g => (f (g * s) - f g) + ε) = _
    rw [Mean.add, Mean.const]
  linarith

/-- Multiplicative invariance of `invFactorMean` on all bounded functions `f : Factor → ℝ`. -/
theorem invFactorMean_mul {f : Factor → ℝ} (hf : Mean.Bdd f) (s : Factor) :
    invFactorMean (fun g => f (g * s)) = invFactorMean f := by
  refine le_antisymm ?_ (invFactorMean_mul_ge hf s)
  have hfs : Mean.Bdd (fun g => f (g * s)) := by
    obtain ⟨B, hB⟩ := hf; exact ⟨B, fun g => hB (g * s)⟩
  have h := invFactorMean_mul_ge hfs (factorInv s)
  have heq : (fun g => f (g * factorInv s * s)) = f := by
    funext g; rw [mul_assoc, factorInv_mul_cancel, mul_one]
  simpa [heq] using h

/-- Weighted averaging inequality for `invFactorMean`: if a nonnegative weighted average of
translates of `f` is uniformly `≤ c`, then `invFactorMean f ≤ c`. -/
theorem invFactorMean_le_weighted {f : Factor → ℝ} {c : ℝ} (hf : Mean.Bdd f)
    {J : Type*} [Fintype J] (w : J → Factor) (a : J → ℝ)
    (hsum : 0 < ∑ j, a j)
    (h : ∀ g : Factor, ∑ j, a j * f (g * w j) ≤ (∑ j, a j) * c) :
    invFactorMean f ≤ c := by
  have hb_lhs : Mean.Bdd (fun g => ∑ j, a j * f (g * w j)) := by
    refine Mean.Bdd.sum Finset.univ _ fun j _ => ?_
    obtain ⟨B, hB⟩ := hf
    exact (Mean.Bdd.smul ⟨B, fun g => hB (g * w j)⟩ (a j))
  have hmono := invFactorMean.mono hb_lhs (Mean.Bdd.const ((∑ j, a j) * c)) h
  rw [Mean.const] at hmono
  have hlhs : invFactorMean (fun g => ∑ j, a j * f (g * w j)) =
      (∑ j, a j) * invFactorMean f := by
    have h1 : invFactorMean (fun g => ∑ j, a j * f (g * w j)) =
        ∑ j, invFactorMean (fun g => a j * f (g * w j)) := by
      simpa using Mean.sum invFactorMean Finset.univ (fun j g => a j * f (g * w j))
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : invFactorMean (fun g => a j * f (g * w j)) =
        a j * invFactorMean (fun g => f (g * w j)) := Mean.mul invFactorMean _ _
    rw [h2, invFactorMean_mul hf (w j)]
  rw [hlhs] at hmono
  exact le_of_mul_le_mul_left hmono hsum

/-- Compatibility with Beal's `factorMean_le`: `invFactorMean` also satisfies the exact
`WindowPrice.factorMean_le` hypothesis. -/
theorem invFactorMean_le_factor {f : Factor → ℝ} {c : ℝ} (hf : Mean.Bdd f)
    {J : Type*} [Fintype J] [Nonempty J] (w : J → Factor)
    (h : ∀ g : Factor, ∑ j, (g * w j).val * f (g * w j) ≤ (∑ j, (g * w j).val) * c) :
    invFactorMean f ≤ c := by
  refine invFactorMean_le_weighted hf w (fun j => (w j).val)
    (Finset.sum_pos (fun j _ => (w j).property) Finset.univ_nonempty) fun g => ?_
  have hg := h g
  have hpos : 0 < g.val := g.property
  have h1 : ∑ j, (g * w j).val * f (g * w j) = g.val * ∑ j, (w j).val * f (g * w j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (g.val * (w j).val) * f (g * w j) = _
    ring
  have h2 : (∑ j, (g * w j).val) * c = g.val * ((∑ j, (w j).val) * c) := by
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
  rw [h1, h2] at hg
  exact le_of_mul_le_mul_left hg hpos

end DilationMean

section TestDilation

variable {K : Type} [Field K] [NumberField K] {X Y : Type} {A : Env X} {E : Env Y}

/-- Dilate a command in frequency by `s > 0`: windows scale their band by `s`, taps are unchanged. -/
@[simp] def cmdDilate (s : ℝ) (hs : 0 < s) : Cmd K A → Cmd K A
  | .tap t => .tap t
  | .win w D => .win w (D.scale s hs)

/-- Dilate a test `T ↦ T_s` (`§5.1`, lines 3162–3168): multiply frequencies by `s > 0` and divide
all tops/depths by `s`. -/
def testDilate (s : ℝ) (hs : 0 < s) : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (cmdDilate s hs ch.1, ch.2 / s)

omit [NumberField K] in
@[simp] lemma testDilate_run (s : ℝ) (hs : 0 < s) (c : Cmd K A) (h : ℝ) :
    testDilate s hs (Test.run c h) = Test.run (cmdDilate s hs c) (h / s) := by
  simp [testDilate, Test.run]

omit [NumberField K] in
@[simp] lemma testDilate_tap (s : ℝ) (hs : 0 < s) (a : Tap K A) (h : ℝ) :
    testDilate s hs (Test.tap a h) = Test.tap a (h / s) := by
  simp [Test.tap]

omit [NumberField K] in
@[simp] lemma testDilate_win (s : ℝ) (hs : 0 < s) (w : Win K A) (D : Band) (h : ℝ) :
    testDilate s hs (Test.win w D h) = Test.win w (D.scale s hs) (h / s) := by
  simp [Test.win]

omit [NumberField K] in
lemma testDilate_one (t : Test K A) : testDilate 1 one_pos t = t := by
  induction t using Test.induct2 with
  | zero => simp
  | tap a h => simp
  | win w D h => simp
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

omit [NumberField K] in
lemma testDilate_dilate {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (t : Test K A) :
    testDilate r hr (testDilate s hs t) = testDilate (r * s) (mul_pos hr hs) t := by
  induction t using Test.induct2 with
  | zero => simp
  | tap a h => simp [div_div, mul_comm]
  | win w D h => simp [Band.scale_scale, div_div, mul_comm]
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

omit [NumberField K] in
lemma testDilate_scale (s : ℝ) (hs : 0 < s) (g : ℝ) (t : Test K A) :
    testDilate s hs (t.scale g) = (testDilate s hs t).scale g := by
  induction t using Test.induct2 with
  | zero => simp
  | tap a h => simp [Test.tap, mul_div_assoc]
  | win w D h => simp [Test.win, mul_div_assoc]
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

omit [NumberField K] in
lemma testDilate_pull {f : Y → X} (hf : E.Local A f) (s : ℝ) (hs : 0 < s) (t : Test K A) :
    testDilate s hs (t.pull hf) = (testDilate s hs t).pull hf := by
  induction t using Test.induct2 with
  | zero => simp
  | tap a h => simp [Test.tap]
  | win w D h => simp [Test.win]
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

omit [NumberField K] in
lemma testDilate_discount (s : ℝ) (hs : 0 < s) (κ : ℝ) (t : Test K A) :
    testDilate s hs (t.discount κ) = (testDilate s hs t).discount κ := by
  induction t using Test.induct2 with
  | zero => simp
  | tap a h => simp [Test.tap]
  | win w D h =>
    simp only [Test.win, Test.discount_run, Cmd.discount, testDilate_run, cmdDilate,
      Band.hi_scale]
    congr 1
    field_simp [hs.ne', D.hi_pos.ne']
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

lemma testDilate_fee [Finite X] (s : ℝ) (hs : 0 < s) (t : Test K A) :
    (testDilate s hs t).fee = t.fee / s := by
  induction t using Test.induct2 with
  | zero => simp
  | tap a h => simp [Test.tap]
  | win w D h =>
    simp only [Test.win, testDilate_run, cmdDilate, Test.fee_run, Cmd.fee,
      Band.width_scale, Band.lo_scale, Band.hi_scale]
    rw [mul_div_mul_left _ _ hs.ne']
    ring
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂, add_div]

omit [NumberField K] in
lemma testDilate_all (s : ℝ) (hs : 0 < s) (p : Win K A → Prop) (t : Test K A) :
    (testDilate s hs t).All p ↔ t.All p := by
  induction t using Test.induct2 with
  | zero => simp
  | tap a h => simp
  | win w D h => simp
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

omit [NumberField K] in
lemma testDilate_literal (s : ℝ) (hs : 0 < s) {t : Test K A} (ht : t.Literal) :
    (testDilate s hs t).Literal := by
  intro a h hm
  simp only [testDilate, Multiset.mapAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.mem_map] at hm
  obtain ⟨⟨c, h0⟩, hc, heq⟩ := hm
  cases c with
  | tap a0 =>
    simp only [cmdDilate, Prod.mk.injEq, Cmd.tap.injEq] at heq
    obtain ⟨rfl, _⟩ := heq
    exact ht a0 h0 hc
  | win w0 D0 => simp [cmdDilate] at heq

/-- Every literal test admits a solo protocol matching both `t` and every dilation `testDilate s hs t`. -/
lemma exists_match_dilate [Finite X] [Nonempty X] (t : Test K A) (ht : t.Literal) :
    ∃ (D : Type) (_ : Fintype D) (P : Mux K A Unit D 1),
      P.Match t ∧ ∀ {s : ℝ} (hs : 0 < s), (P.scale s⁻¹ s hs).Match (testDilate s hs t) := by
  induction t using Test.induct2 with
  | zero =>
    refine ⟨Empty, inferInstance, Mux.solo 0 Empty.elim Empty.elim Empty.elim, ?_, fun hs => ?_⟩
    · constructor <;> simp [Mux.windows, Mux.solo]
    · constructor <;> simp [Mux.windows, Mux.solo]
  | tap a h =>
    obtain ⟨hm, hj⟩ := ht a h (by simp [Test.tap, Test.run])
    have : NeZero a.m := ⟨hm⟩
    refine ⟨Empty, inferInstance,
      Mux.solo (TapList.ask (fun x => modO a.m (a.x x)) h) Empty.elim Empty.elim Empty.elim,
      ⟨by simp, by simp, ?_⟩, fun {s} hs => ⟨by simp, by simp, ?_⟩⟩
    · intro v κ L g d
      simp [Mux.windows, Mux.solo, Tap.read, ProbeCalculus.Read.tapMod_ne_zero, hj]
      exact ProbeCalculus.Probe.read_tap (.of_forall fun _ => a.typed.post (modO _)) _
    · intro v κ L g d
      simp [Mux.windows, Mux.solo, Tap.read, ProbeCalculus.Read.tapMod_ne_zero, hj,
        div_eq_inv_mul]
      exact ProbeCalculus.Probe.read_tap (.of_forall fun _ => a.typed.post (modO _)) _
  | win w B h =>
    refine ⟨Unit, inferInstance, Mux.solo 0 (fun _ => w) (fun _ => B) (fun _ => h),
      ⟨by simp [Mux.solo], by simp [Mux.solo], ?_⟩, fun {s} hs =>
      ⟨by simp [Mux.solo], by simp [Mux.solo, Band.width_scale, Band.lo_scale, Band.hi_scale,
        mul_div_mul_left _ _ hs.ne'], ?_⟩⟩
    · intro v κ L g d
      simp [Mux.windows, Mux.solo]
    · intro v κ L g d
      simp only [testDilate_win, Test.win, Test.discount_run, Cmd.discount, Band.hi_scale,
        Test.scale_run, Test.read_run, Cmd.read, Mux.tap_scale, Mux.solo, map_zero,
        TapList.read_zero, bot_sup_eq, Mux.windows, Finset.univ_unique, Finset.sum_singleton,
        Mux.win_scale, Mux.base_scale, Mux.top_scale]
      have harg : g * (h / s - d * (w.tau / (s * B.hi))) =
          g * (s⁻¹ * h - d * (w.tau / (s * B.hi))) := by rw [div_eq_inv_mul]
      rw [harg]
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨D₁, _, P, hP, hPd⟩ := ih₁ (fun a d h => ht a d (by simp [h]))
    obtain ⟨D₂, _, Q, hQ, hQd⟩ := ih₂ (fun a d h => ht a d (by simp [h]))
    let R := Mux.solo (P.tap () + Q.tap ()) (Sum.elim P.win Q.win)
      (Sum.elim P.base Q.base)
      (Sum.elim (fun i => P.top i 0) (fun i => Q.top i 0))
    refine ⟨D₁ ⊕ D₂, inferInstance, R, ?_, fun {s} hs => ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨hp₁, hp₂⟩ := (Test.all_add ..).mp hp
        rintro (i | i)
        · exact hP.win p hp₁ i
        · exact hQ.win p hp₂ i
      · rw [Fintype.sum_sum_type, map_add, ← hP.fee, ← hQ.fee]; rfl
      · intro v κ L g d
        have e : R.windows g d = P.windows g d + Q.windows g d := by
          unfold Mux.windows; rw [Fintype.sum_sum_type]; rfl
        rw [map_add, map_add, Test.read_add, hP.read, hQ.read, e, Test.read_add,
          show R.tap () = _ + _ from rfl, map_add, TapList.read_add]
        exact sup_sup_sup_comm ..
    · refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rw [map_add, Test.all_add] at hp
        rintro (i | i)
        · exact (hPd hs).win p hp.1 i
        · exact (hQd hs).win p hp.2 i
      · rw [Fintype.sum_sum_type, map_add, map_add, ← (hPd hs).fee, ← (hQd hs).fee]; rfl
      · intro v κ L g d
        have e : (R.scale s⁻¹ s hs).windows g d =
            (P.scale s⁻¹ s hs).windows g d + (Q.scale s⁻¹ s hs).windows g d := by
          unfold Mux.windows; rw [Fintype.sum_sum_type]; rfl
        rw [map_add, map_add, map_add, Test.read_add, (hPd hs).read, (hQd hs).read, e,
          Test.read_add, show (R.scale s⁻¹ s hs).tap () =
            (P.scale s⁻¹ s hs).tap () + (Q.scale s⁻¹ s hs).tap () from by
            simp [R, Mux.solo, map_add], map_add, TapList.read_add]
        exact sup_sup_sup_comm ..

end TestDilation

/-! ### Exact Tap / Mask Reduction Helpers for General Test Properties -/

section TapMaskLift

variable {K : Type} [Field K] [NumberField K]

private def tapGrow {X : Type} {A : Env X} {J' T : Sector} (a : Tap K A)
    (sp : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I) :
    Tap K (A.prod (Env.atom T (ModO K a.m))) :=
  ⟨⟨a.cut.I, J', hi⟩, fun z => (modO_surjective (modO a.m (a.x z.1) + z.2)).choose,
    by
      intro x y e
      dsimp only
      rw [a.typed e.1, e.2 (sp.right_le.trans hi)],
    a.m⟩

private lemma tapGrow_cost [Profiles] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J' T : Sector} (a : Tap K A) (sp : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)
    [NeZero a.m] {v : FinPlace K} {κ : ℝ} {b : TestPrice K} (hb : b.At v κ)
    (t : Test K A) (h : ℝ) :
    b.cost (t.pull Env.local_fst + Test.tap (tapGrow a sp hi) h) =
      b.cost (t + Test.tap a h) +
        T.mass * max h 0 * Real.log (Nat.card (ModO K a.m)) := by
  refine hb.eq (.cost _) (.add (.cost _) (.const _)) fun L => ?_
  rw [← Asymptotic.const_inj (u := L.U), map_add, L.const_testPrice, L.const_testPrice]
  simp only [Test.read_add, Test.read_tap, Test.read_pull]
  rcases le_total h 0 with hh | hh
  · rw [Tap.read_bot _ _ hh, Tap.read_bot _ _ hh, sup_bot_eq, sup_bot_eq]
    simpa [hh] using ProbeCalculus.Read.cost_left (fun _ => Env.atom T (ModO K a.m)) (t.read L)
  rw [max_eq_left hh]
  simp only [Tap.read, tapGrow]
  rw [ProbeCalculus.Read.tapMod_ne_zero, ProbeCalculus.Read.tapMod_ne_zero]
  simp only [(modO_surjective _).choose_spec]
  exact grow_mask _ (a.typed.post (modO a.m)) sp hi hh

private lemma tapExact_limit [Profiles] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {v : FinPlace K} {κ : ℝ} {b : TestPrice K} (hb : b.At v κ)
    (t : Test K A) (a : Tap K A) (h : ℝ) (ha : a.m = 0) :
    Tendsto (fun n => b.cost (t + Test.tap { a with m := n + 1 } h)) atTop
      (𝓝 (b.cost (t + Test.tap a h))) := by
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hxy, hy⟩ := exists_between hx
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (ProbeCalculus.Read.tapMod_ub a.typed h _ (sub_pos.mpr hy))] with n hn
    refine hxy.trans_le (sub_le_sub_iff_left (b.cost (t + Test.tap a h)) |>.mp ?_)
    refine sub_le_iff_le_add'.mpr (hb.le (.cost _) (.add (.cost _) (.const _))
      (fun L => L.testPrice_le_of_ub ?_))
    simp only [Test.read_add, Test.read_tap, Tap.read, ha]
    exact (hn L.series).sup_left _
  · refine .of_forall fun n =>
      lt_of_le_of_lt (hb.le (.cost _) (.cost _) (fun L => L.testPrice_le ?_)) hx
    simp only [Test.read_add, Test.read_tap, Tap.read, ha]
    exact sup_le_sup_left (ProbeCalculus.Read.tapMod_dvd a.typed (dvd_zero _)) _

private def tapGaps (I J : Sector) : ℕ :=
  (if J.lo = I.lo then 0 else 1) + if J.hi = I.hi then 0 else 1

private lemma tapGrow_sector {I J : Sector} (h : J ≤ I) (hne : J ≠ I) :
    ∃ J' T : Sector, J'.Bisect J T ∧ J' ≤ I ∧ tapGaps I J' < tapGaps I J := by
  obtain ⟨hl, hu⟩ := Sector.le_iff.mp h
  rcases hl.eq_or_lt with he | hlt
  · have hlt : J.hi < I.hi := hu.lt_of_ne (fun e => hne (Sector.ext he.symm e))
    obtain ⟨T, ht⟩ := Sector.split_of_left he hlt
    exact ⟨I, T, .inl ht, le_rfl, by simp [tapGaps, he, hlt.ne]⟩
  · let J' : Sector := ⟨I.lo, J.hi, hlt.trans J.lt⟩
    obtain ⟨T, ht⟩ := Sector.split_of_right (I := J') hlt rfl
    exact ⟨J', T, .inr ht, Sector.le_iff.mpr ⟨le_rfl, hu⟩, by simp [J', tapGaps, hlt.ne']⟩

private def cmdFuel {X : Type} {A : Env X} : Cmd K A → ℕ
  | .win _ _ => 0
  | .tap a => tapGaps a.cut.I a.cut.J + (if a.m = 0 then 1 else 0)

private def testFuel {X : Type} {A : Env X} : Test K A →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => cmdFuel ch.1)

omit [NumberField K] in
private lemma testFuel_run {X : Type} {A : Env X} (c : Cmd K A) (h : ℝ) :
    testFuel (Test.run c h) = cmdFuel c := by
  simp [testFuel, Test.run]

omit [NumberField K] in
private lemma testFuel_pull {X Y : Type} {A : Env X} {E : Env Y} (t : Test K A)
    {f : Y → X} (hf : E.Local A f) :
    testFuel (t.pull hf) = testFuel t := by
  induction t using Test.induct2 <;> simp_all [testFuel_run, cmdFuel]

/-- Any `TestPrice` at `(v, κ)` that is dilation-covariant on literal tests is dilation-covariant on
all tests (including masked taps and exact angular taps). -/
lemma testPrice_dilate_of_literal [Profiles] {v : FinPlace K} {κ : ℝ} {b : TestPrice K}
    (hb : b.At v κ)
    (hlit : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A), t.Literal →
      ∀ {s : ℝ} (hs : 0 < s), b.cost (testDilate s hs t) = b.cost t / s)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) {s : ℝ} (hs : 0 < s) :
    b.cost (testDilate s hs t) = b.cost t / s := by
  induction he : testFuel t using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hl : t.Literal
    · exact hlit t hl hs
    unfold Test.Literal at hl
    push Not at hl
    obtain ⟨a, d, hm, hbad⟩ := hl
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    let t0 : Test K A := t'
    change t = t0 + Test.tap a d at ht'
    subst t
    by_cases ha : a.m = 0
    · have h1 : Tendsto (fun m : ℕ =>
          b.cost (testDilate s hs (t0 + Test.tap { a with m := m + 1 } d))) atTop
          (𝓝 (b.cost (testDilate s hs (t0 + Test.tap a d)))) := by
        simpa only [map_add, testDilate_tap] using
          tapExact_limit hb (testDilate s hs t0) a (d / s) ha
      have h2 : Tendsto (fun m : ℕ =>
          b.cost (t0 + Test.tap { a with m := m + 1 } d) / s) atTop
          (𝓝 (b.cost (t0 + Test.tap a d) / s)) :=
        (tapExact_limit hb t0 a d ha).div_const s
      have heq : ∀ m : ℕ,
          b.cost (testDilate s hs (t0 + Test.tap { a with m := m + 1 } d)) =
            b.cost (t0 + Test.tap { a with m := m + 1 } d) / s := fun m => by
        refine ih _ ?_ _ rfl
        simp [← he, testFuel_run, cmdFuel, ha]
      exact tendsto_nhds_unique h1 (h2.congr fun m => (heq m).symm)
    · have : NeZero a.m := ⟨ha⟩
      obtain ⟨J', T, sp, hi, hg⟩ := tapGrow_sector a.cut.le (fun e => hbad ⟨ha, e⟩)
      have hstep := ih _ (by simpa [← he, testFuel_run, cmdFuel, testFuel_pull, tapGrow] using hg)
        (t0.pull Env.local_fst + Test.tap (tapGrow a sp hi) d) rfl
      have hgrow_rhs := tapGrow_cost a sp hi hb t0 d
      have hgrow_lhs := tapGrow_cost a sp hi hb (testDilate s hs t0) (d / s)
      rw [map_add, testDilate_pull Env.local_fst s hs t0, testDilate_tap] at hstep
      rw [hgrow_lhs, hgrow_rhs] at hstep
      have hmax : max (d / s) 0 = max d 0 / s := by
        rw [div_eq_inv_mul, div_eq_inv_mul, mul_max_of_nonneg _ _ (inv_nonneg.mpr hs.le),
          mul_zero]
      rw [hmax] at hstep
      have hsur : T.mass * (max d 0 / s) * Real.log (Nat.card (ModO K a.m)) =
          (T.mass * max d 0 * Real.log (Nat.card (ModO K a.m))) / s := by ring
      rw [hsur, add_div] at hstep
      have hres : b.cost (testDilate s hs t0 + Test.tap a (d / s)) =
          b.cost (t0 + Test.tap a d) / s := by linarith
      simpa only [map_add, testDilate_tap] using hres

end TapMaskLift

/-! ### Dilation-Invariant Pool & WindowPrice System (`§5.1`) -/

section InvPool

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)

/-- Dilation-invariant frame built using `invFactorMean` instead of `WindowPrice.factorMean`. -/
def frameInv [Profiles] (v₀ : FinPlace K) : Frame K where
  C := TestPrice.mean invFactorMean fun g => (Pool.frozen Z v₀ g).testPrice
  W v k := if hk : 0 < k then TestPrice.mean invFactorMean (Pool.thermal Z v hk)
    else (Z.coldLab v).testPrice
  v₀ := v₀
  ι := Factor
  lab := Pool.frozen Z v₀
  ice := TestPrice.mean_transfer _ (fun _ => ScaledModel.testPrice_at _)
  warm v k hk := by rw [dite_eq_left hk]; exact TestPrice.mean_at _ (Pool.thermal_at Z v hk)

private lemma frameInv_C_cost [Profiles] (v₀ : FinPlace K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
    (frameInv Z v₀).C.cost t = invFactorMean (fun g => (Pool.frozen Z v₀ g).testPrice.cost t) :=
  rfl

private lemma frameInv_W_cost [Profiles] (v₀ v : FinPlace K) {κ : ℝ} (hk : 0 < κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
    ((frameInv Z v₀).W v κ).cost t = invFactorMean (fun g => (Pool.thermal Z v hk g).cost t) := by
  simp [frameInv, hk, TestPrice.mean]

private lemma stretch_cost_cold {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {D : Type} [Fintype D] (P : Mux K A Unit D 1) (v₀ : FinPlace K)
    (h : Z.WindowProtocol) (g : Factor) (δ : D → ℝ) :
    (P.stretch g).cost (Z.coldLab v₀) δ = g.val * P.cost (Pool.frozen Z v₀ g) δ := by
  rw [Pool.frozen, (h P).cold_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl

private lemma stretch_cost_warm {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {D : Type} [Fintype D] (P : Mux K A Unit D 1) {v : FinPlace K} {κ : ℝ} (hk : 0 < κ)
    (h : Z.WindowProtocol) (g : Factor) (z : Z.Z v κ) :
    (P.stretch g).cost (Z.thermalLab hk z) 0 = g.val * P.cost (Pool.scaledWarm Z v hk g z) 0 := by
  rw [Pool.scaledWarm, (h P).thermal_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl

omit [NumberField K] in
private lemma mux_scale_stretch {X : Type} {A : Env X} {D : Type} (P : Mux K A Unit D 1)
    (g s : Factor) :
    (P.scale s.val⁻¹ s.val s.property).stretch g = P.stretch (g * factorInv s) := by
  have htap : ∀ (t : TapList X),
      (t.scale s.val⁻¹).scale g.val = t.scale (g * factorInv s).val := fun t => by
    induction t using TapList.induct with
    | zero => simp
    | ask f h =>
      simp only [TapList.scale_ask]
      congr 1
      change g.val * (s.val⁻¹ * h) = (g.val * s.val⁻¹) * h
      ring
    | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]
  unfold Mux.stretch Mux.scale
  congr 1
  · funext u; exact htap (P.tap u)
  · funext i
    rw [Band.scale_scale]
    congr 1
    change g.val⁻¹ * s.val = (g.val * s.val⁻¹)⁻¹
    field_simp [g.property.ne', s.property.ne']
  · funext i j
    change g.val * (s.val⁻¹ * P.top i j) = (g.val * s.val⁻¹) * P.top i j
    ring

private lemma frozen_testDilate_literal {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (v₀ : FinPlace K) (h : Z.WindowProtocol) {t : Test K A} (ht : t.Literal)
    (g s : Factor) :
    (Pool.frozen Z v₀ g).testPrice.cost (testDilate s.val s.property t) =
      (Pool.frozen Z v₀ (g * factorInv s)).testPrice.cost t / s.val := by
  obtain ⟨D, _, P, hm, hmd⟩ := exists_match_dilate t ht
  have h1 := stretch_cost_cold Z (P.scale s.val⁻¹ s.val s.property) v₀ h g 0
  have h2 := stretch_cost_cold Z P v₀ h (g * factorInv s) 0
  rw [mux_scale_stretch] at h1
  rw [(hmd s.property).cost₀] at h1
  rw [hm.cost₀] at h2
  have h3 : g.val * (Pool.frozen Z v₀ g).testPrice.cost (testDilate s.val s.property t) =
      (g * factorInv s).val * (Pool.frozen Z v₀ (g * factorInv s)).testPrice.cost t :=
    h1.symm.trans h2
  have hg : g.val ≠ 0 := g.property.ne'
  change g.val * _ = (g.val * s.val⁻¹) * _ at h3
  have h4 : g.val * (Pool.frozen Z v₀ g).testPrice.cost (testDilate s.val s.property t) =
      g.val * ((Pool.frozen Z v₀ (g * factorInv s)).testPrice.cost t / s.val) := by
    rw [h3]; ring
  exact mul_left_cancel₀ hg h4

private lemma scaledWarm_testDilate_literal {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (h : Z.WindowProtocol) {t : Test K A} (ht : t.Literal)
    (g s : Factor) (z : Z.Z v κ) :
    (Pool.scaledWarm Z v hk g z).testPrice.cost (testDilate s.val s.property t) =
      (Pool.scaledWarm Z v hk (g * factorInv s) z).testPrice.cost t / s.val := by
  obtain ⟨D, _, P, hm, hmd⟩ := exists_match_dilate t ht
  have h1 := stretch_cost_warm Z (P.scale s.val⁻¹ s.val s.property) hk h g z
  have h2 := stretch_cost_warm Z P hk h (g * factorInv s) z
  rw [mux_scale_stretch] at h1
  rw [(hmd s.property).cost₀] at h1
  rw [hm.cost₀] at h2
  have h3 : g.val * (Pool.scaledWarm Z v hk g z).testPrice.cost (testDilate s.val s.property t) =
      (g * factorInv s).val * (Pool.scaledWarm Z v hk (g * factorInv s) z).testPrice.cost t :=
    h1.symm.trans h2
  have hg : g.val ≠ 0 := g.property.ne'
  change g.val * _ = (g.val * s.val⁻¹) * _ at h3
  have h4 : g.val * (Pool.scaledWarm Z v hk g z).testPrice.cost (testDilate s.val s.property t) =
      g.val * ((Pool.scaledWarm Z v hk (g * factorInv s) z).testPrice.cost t / s.val) := by
    rw [h3]; ring
  exact mul_left_cancel₀ hg h4

private lemma frameInv_C_dilate [Profiles] (v₀ : FinPlace K) (h : Z.WindowProtocol)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) {s : ℝ} (hs : 0 < s) :
    (frameInv Z v₀).C.cost (testDilate s hs t) = (frameInv Z v₀).C.cost t / s := by
  refine testPrice_dilate_of_literal (frameInv Z v₀).cold (fun {X} _ _ {A} t ht {s} hs => ?_) t hs
  let sf : Factor := ⟨s, hs⟩
  rw [frameInv_C_cost, frameInv_C_cost]
  have heq : (fun g : Factor => (Pool.frozen Z v₀ g).testPrice.cost (testDilate s hs t)) =
      fun g : Factor => s⁻¹ * (Pool.frozen Z v₀ (g * factorInv sf)).testPrice.cost t := by
    funext g
    rw [frozen_testDilate_literal Z v₀ h ht g sf, div_eq_inv_mul]
  rw [heq, Mean.mul, invFactorMean_mul
    (TestPrice.cost_bdd (fun g => (Pool.frozen Z v₀ g).testPrice_at) t) (factorInv sf),
    div_eq_inv_mul]

private lemma frameInv_W_dilate [Profiles] (v₀ v : FinPlace K) {κ : ℝ} (hk : 0 < κ)
    (h : Z.WindowProtocol) {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A)
    {s : ℝ} (hs : 0 < s) :
    ((frameInv Z v₀).W v κ).cost (testDilate s hs t) = ((frameInv Z v₀).W v κ).cost t / s := by
  refine testPrice_dilate_of_literal ((frameInv Z v₀).warm v hk)
    (fun {X} _ _ {A} t ht {s} hs => ?_) t hs
  let sf : Factor := ⟨s, hs⟩
  rw [frameInv_W_cost Z v₀ v hk, frameInv_W_cost Z v₀ v hk]
  have htherm : ∀ g : Factor,
      (Pool.thermal Z v hk g).cost (testDilate s hs t) =
        s⁻¹ * (Pool.thermal Z v hk (g * factorInv sf)).cost t := fun g => by
    unfold Pool.thermal TestPrice.mean
    simp only
    have heqz : (fun z => (Pool.scaledWarm Z v hk g z).testPrice.cost (testDilate s hs t)) =
        fun z => s⁻¹ * (Pool.scaledWarm Z v hk (g * factorInv sf) z).testPrice.cost t := by
      funext z
      rw [scaledWarm_testDilate_literal Z hk h ht g sf z, div_eq_inv_mul]
    rw [heqz, Mean.mul]
  have heq : (fun g : Factor => (Pool.thermal Z v hk g).cost (testDilate s hs t)) =
      fun g : Factor => s⁻¹ * (Pool.thermal Z v hk (g * factorInv sf)).cost t := funext htherm
  rw [heq, Mean.mul, invFactorMean_mul (TestPrice.cost_bdd (Pool.thermal_at Z v hk) t)
    (factorInv sf), div_eq_inv_mul]

private lemma frameInv_ok_literal [Profiles] (v₀ : FinPlace K) (h : Z.WindowProtocol)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) (ht : t.Literal) :
    (frameInv Z v₀).OK t := by
  obtain ⟨D, _, P, m⟩ := Mux.exists_match t ht
  have hsame : t.Taps → ∀ g,
      (Pool.frozen Z v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t := fun htaps g => by
    apply mul_left_cancel₀ g.property.ne'
    rw [← m.cost₀, ← m.cost₀, ← stretch_cost_cold Z P v₀ h g 0, Mux.stretch,
      P.solo_scale_empty (m.win _ htaps)]
    simpa using (h P).hom v₀ 0 g.property
  have hhom : ∀ {a : ℝ}, 0 < a → ∀ g,
      (Pool.frozen Z v₀ g).testPrice.cost (t.scale a) =
        a * (Pool.frozen Z v₀ g).testPrice.cost t := fun {a} ha g => by
    apply mul_left_cancel₀ g.property.ne'
    rw [← m.scaled, ← m.cost₀, mul_left_comm _ a,
      ← stretch_cost_cold Z _ v₀ h g 0, ← stretch_cost_cold Z P v₀ h g 0]
    rw [Mux.stretch, Mux.stretch, P.solo_scale_comm]
    simpa using (h (P.scale g.val g.val⁻¹ (inv_pos.mpr g.property))).hom v₀ 0 ha
  have hdom : t.Pure → ∀ v {κ : ℝ} (hk : 0 < κ) g z,
      (Pool.scaledWarm Z v hk g z).testPrice.cost t ≤
        (Pool.frozen Z v₀ g).testPrice.cost t := fun hp v κ hk g z => by
    rw [← m.cost₀, ← m.cost₀, ← mul_le_mul_iff_right₀ g.property,
      ← stretch_cost_cold Z P v₀ h g 0, ← stretch_cost_warm Z P hk h g z]
    exact (h (P.stretch g)).dom v₀ (fun i => (m.win _ hp i).1) hk z _
  have hpf : ∀ s, t.Covered s → ∀ {κ : ℝ} (hk : 0 < κ),
      invFactorMean (Pool.gap Z v₀ t s hk) ≤ κ * t.fee := fun V hc κ hk => by
    classical
    refine ge_of_tendsto' ((Mux.Match.limit_gridFee P m).const_mul κ) fun n => ?_
    refine invFactorMean_le_factor (Pool.gap_bdd Z v₀ t V hk) (P.ratioProd (n := n)) fun g => ?_
    have hcold : (P.grid g n).cost (Z.coldLab v₀) 0 =
        ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
          (Pool.frozen Z v₀ (P.factor g s)).testPrice.cost t := by
      refine (P.cost_grid g _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [stretch_cost_cold Z P v₀ h, m.cost₀]
    have hwarm : ∀ v : FinPlace K,
        Z.mean v κ (fun z => (P.grid g n).cost (Z.thermalLab hk z) 0) =
          ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
            (Pool.thermal Z v hk (P.factor g s)).cost t := fun v => by
      have eq (z : Z.Z v κ) :
          (P.grid g n).cost (Z.thermalLab hk z) 0 =
            ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
              (Pool.scaledWarm Z v hk (P.factor g s) z).testPrice.cost t := by
        refine (P.cost_grid g _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
        rw [stretch_cost_warm Z P hk h, m.cost₀]
      simp only [eq, Mean.sum, Mean.mul]; rfl
    have hdisc : (P.grid g n).cost (Z.coldLab v₀) ((P.grid g n).discount κ) ≤
        ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
          (Pool.frozen Z v₀ (P.factor g s)).testPrice.cost (t.discount κ) := by
      refine (P.cost_grid g _ (P.discount κ) n).trans_le (Finset.sum_le_sum fun s _ => ?_)
      rw [stretch_cost_cold Z P v₀ h]
      exact mul_le_mul_of_nonneg_left (m.discount_le _ hk.le) (P.factor g s).property.le
    have ineq := ((h (P.grid g n)).pf v₀ (V := V) (fun i => m.win _ hc i.1) hk).trans
      (add_le_add (sub_le_sub hdisc le_rfl) le_rfl)
    simp only [hcold, hwarm, P.fee_grid g n] at ineq
    rw [← sub_le_iff_le_add', mul_left_comm κ] at ineq
    refine le_trans (le_of_eq ?_) ineq
    simp only [Pool.gap, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 2
    · rw [Finset.sum_comm]; simp only [mul_left_comm]; rfl
    · rw [Finset.sum_comm]; simp only [mul_left_comm]; rfl
  exact
    { same := fun g htaps => by
        change (Pool.frozen Z v₀ g).testPrice.cost t = _
        simp [frameInv_C_cost, hsame htaps]
        exact hsame htaps g
      hom := fun ha => by simp only [frameInv_C_cost, hhom ha, Mean.mul]
      dom := fun v _ hk hp => by
        rw [frameInv_C_cost, frameInv_W_cost Z v₀ v hk]
        refine invFactorMean.mono (TestPrice.cost_bdd (Pool.thermal_at Z v hk) t)
          (TestPrice.cost_bdd (fun g => (Pool.frozen Z v₀ g).testPrice_at) t) fun g => ?_
        exact (Z.mean v _).le_const
          (TestPrice.cost_bdd (fun z => (Pool.scaledWarm Z v hk g z).testPrice_at) t)
          (hdom hp v hk g)
      pf := fun hk _ hc => by
        rw [← sub_le_iff_le_add']
        have hp := hpf _ hc hk
        unfold Pool.gap at hp
        simpa only [frameInv_C_cost, frameInv_W_cost Z v₀ _ hk, Mean.sub, Mean.sum, Mean.mul]
          using hp }

/-- Construct a dilation-invariant `WindowPrice.System K` from `Z : Gauss.Zoom S` and
`Z.WindowProtocol`, preserving exact equality of `C` and `W` with `frameInv Z v₀`. -/
def systemInvOfSheet [Profiles] (v₀ : FinPlace K) (h : Z.WindowProtocol) :
    { P : WindowPrice.System K // P.C = (frameInv Z v₀).C ∧ P.W = (frameInv Z v₀).W } := by
  have hok : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A),
      (frameInv Z v₀).OK t := by
    intro X _ _ A t
    induction he : testFuel t using Nat.strong_induction_on generalizing X with
    | _ n ih =>
      by_cases hl : t.Literal
      · exact frameInv_ok_literal Z v₀ h t hl
      unfold Test.Literal at hl
      push Not at hl
      obtain ⟨a, d, hm, hbad⟩ := hl
      obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
      rw [← Multiset.singleton_add, add_comm] at ht'
      let t0 : Test K A := t'
      change t = t0 + Test.tap a d at ht'
      subst t
      by_cases ha : a.m = 0
      · refine (frameInv Z v₀).ok_limit (t0 + Test.tap a d)
            (fun m => t0 + Test.tap { a with m := m + 1 } d)
            (fun m => ih _ (by simp [← he, testFuel_run, cmdFuel, ha]) _ rfl)
            0 (by simp) (by simp) (by simp) (by simp) fun hb d' g _ => ?_
        simp only [map_add, Test.tap, Test.discount_run, Cmd.discount, mul_zero, sub_zero,
          Test.scale_run, add_zero]
        exact tapExact_limit hb _ a _ ha
      · have : NeZero a.m := ⟨ha⟩
        obtain ⟨J', T, sp, hi, hg⟩ := tapGrow_sector a.cut.le (fun e => hbad ⟨ha, e⟩)
        refine (frameInv Z v₀).ok_limit (t0 + Test.tap a d)
            (fun _ => t0.pull Env.local_fst + Test.tap (tapGrow a sp hi) d)
            (fun _ => ih _ (by simpa [← he, testFuel_run, cmdFuel, testFuel_pull, tapGrow] using hg)
              _ rfl)
            (T.mass * max d 0 * Real.log (Nat.card (ModO K a.m))) ?_ ?_ ?_ ?_ ?_
        · intro _ htaps w D' h' hm'
          simp only [Multiset.mem_add, Test.pull, Multiset.mapAddMonoidHom, AddMonoidHom.coe_mk,
            ZeroHom.coe_mk, Multiset.mem_map, Test.tap, Test.run, Multiset.mem_singleton] at hm'
          rcases hm' with ⟨⟨c, h0⟩, hc, heq⟩ | heq
          · cases c with
            | tap a0 => simp [Cmd.pull] at heq
            | win w0 D0 =>
              simp only [Cmd.pull, Prod.mk.injEq, Cmd.win.injEq] at heq
              obtain ⟨⟨_, rfl⟩, rfl⟩ := heq
              exact htaps w0 D0 h0 (Multiset.mem_add.mpr (Or.inl hc))
          · simp at heq
        · intro _ hpure w D' h' hm'
          simp only [Multiset.mem_add, Test.pull, Multiset.mapAddMonoidHom, AddMonoidHom.coe_mk,
            ZeroHom.coe_mk, Multiset.mem_map, Test.tap, Test.run, Multiset.mem_singleton] at hm'
          rcases hm' with ⟨⟨c, h0⟩, hc, heq⟩ | heq
          · cases c with
            | tap a0 => simp [Cmd.pull] at heq
            | win w0 D0 =>
              simp only [Cmd.pull, Prod.mk.injEq, Cmd.win.injEq] at heq
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
              exact hpure w0 D0 h0 (Multiset.mem_add.mpr (Or.inl hc))
          · simp at heq
        · intro _ s hcov w D' h' hm'
          simp only [Multiset.mem_add, Test.pull, Multiset.mapAddMonoidHom, AddMonoidHom.coe_mk,
            ZeroHom.coe_mk, Multiset.mem_map, Test.tap, Test.run, Multiset.mem_singleton] at hm'
          rcases hm' with ⟨⟨c, h0⟩, hc, heq⟩ | heq
          · cases c with
            | tap a0 => simp [Cmd.pull] at heq
            | win w0 D0 =>
              simp only [Cmd.pull, Prod.mk.injEq, Cmd.win.injEq] at heq
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
              exact hcov w0 D0 h0 (Multiset.mem_add.mpr (Or.inl hc))
          · simp at heq
        · intro _
          have hfee_left : (t0.pull (Env.local_fst (B := Env.atom T (ModO K a.m)))).fee = t0.fee := by
            induction t0 using Test.induct2 with
            | zero => simp
            | tap a0 h0 => simp [Test.tap]
            | win w0 D0 h0 =>
              simp only [Test.win, Test.pull_run, Cmd.pull, Test.fee_run, Cmd.fee, Win.pull]
              congr 2
              let := Fintype.ofFinite X
              let := Fintype.ofFinite (ModO K a.m)
              have hu : @Finset.univ (X × ModO K a.m) (Fintype.ofFinite _) =
                  (Finset.univ : Finset X) ×ˢ (Finset.univ : Finset (ModO K a.m)) := by ext; simp
              simp only [Win.rms, hu, Finset.expect_product]
              simp
            | add a0 b0 ha0 hb0 => simp [ha0, hb0]
          simp [Test.tap, hfee_left]
        · intro b _ _ hb d' g hg
          apply tendsto_const_nhds.congr'
          refine .of_forall fun _ => ?_
          have hdp : (t0.pull (Env.local_fst (B := Env.atom T (ModO K a.m)))).discount d' =
              (t0.discount d').pull Env.local_fst := by
            induction t0 using Test.induct2 <;> simp_all
          simp only [map_add, Test.tap, Test.discount_run, Cmd.discount, mul_zero, sub_zero,
            Test.scale_run, hdp, ← Test.pull_scale]
          rw [tapGrow_cost a sp hi hb]
          have e : g * max d 0 = max (g * d) 0 := by
            rw [mul_max_of_nonneg _ _ hg.le, mul_zero]
          rw [← e]; ring
  exact ⟨{
    C := (frameInv Z v₀).C
    W := (frameInv Z v₀).W
    v₀ := v₀
    C_transfer' := (frameInv Z v₀).ice.reindex
      (fun i => ⟨Pool.frozen Z v₀ i, fun ht => (hok _).same i ht⟩) (fun _ => rfl)
    W_transfer := (frameInv Z v₀).warm
    C_scale := fun hg t => (hok t).hom hg
    dom := fun v _ hk _ ht => (hok _).dom v hk ht
    pf := fun hk _ _ ht => (hok _).pf hk ht }, rfl, rfl⟩

end InvPool

/-! ## Section 2 · Deformed Height Obstruction, `Gauss.CorePlus`, and `lem:A5emp` (`§5.5`) -/

section DeformedHeight

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Flat
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

/-! ### Part 2A.1 · Per-Infinite-Place `ArchOnlyPerPlace` from `ThermalPrice.Height` -/

/-- Stronger per-infinite-place archimedean obstruction: even allowing a separate cheap
perturbation `Z_w` at each infinite place `w`, no nonzero integral tensor can be approximated
exponentially at every infinite place simultaneously on all powers. -/
private def ArchOnlyPerPlace {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
      ¬ ∀ n : ℕ, ∀ w : InfinitePlace K, ∃ E Z, tpow T n = E + Z ∧
        archEu w E ≤ Real.exp (-n) ∧
        H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - 1))

section ProfileToCold

variable (v : Flat.Profile) {X I : Type} [Fintype I]

private def pFee (L : Layout Plane X) (T : X → ℂ) : WithBot ℝ :=
  if Nonempty X then logBot (v.ρ L T) else ⊥

private lemma pFee_empty [IsEmpty X] (L : Layout Plane X) (T : X → ℂ) :
    pFee v L T = ⊥ := ite_eq_right (not_nonempty_iff.mpr inferInstance)

private lemma pFee_zero [Finite X] (L : Layout Plane X) : pFee v L 0 = ⊥ := by
  rcases isEmpty_or_nonempty X with h | h
  · exact pFee_empty ..
  · rw [pFee, ite_eq_left h, v.zero, logBot_zero]

private lemma exp_pFee [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → ℂ) :
    expBot (pFee v L T) = v.ρ L T := by
  rw [pFee, ite_eq_left (by infer_instance), expBot_logBot (v.nonneg ..)]

private lemma pFee_eq_log [Finite X] (L : Layout Plane X) {T : X → ℂ} (h : T ≠ 0) :
    pFee v L T = Real.log (v.ρ L T) := by
  have : Nonempty X := (Function.ne_iff.mp h).nonempty
  have hpos := zero_lt_one.trans_le (v.one_le L h)
  rw [pFee, ite_eq_left this, logBot_of_ne_zero hpos.ne']

private def pFlex : FlexPrice Plane (trivAV ℂ) where
  val := pFee v
  ultra := trivAV_ultra _
  val_eq_bot := by
    intro X _ L T
    rcases eq_or_ne T 0 with rfl | h
    · simp [pFee_zero]
    · simp [pFee_eq_log _ _ h, h]
  val_tmul := by
    intro X Y _ _ L M T U
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [pFee_empty]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [pFee_empty]
    rw [← expBot_eq_expBot, expBot_add, exp_pFee, exp_pFee, exp_pFee, v.mul]
  val_smul := by
    intro X _ L c T
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [pFee_empty]
    rcases eq_or_ne c 0 with rfl | h
    · simp [pFee_zero]
    rw [trivAV_eq_one h, logBot_one, zero_add, ← expBot_eq_expBot, exp_pFee, exp_pFee]
    refine (v.smul_le ..).antisymm ?_
    simpa [inv_smul_smul₀ h] using v.smul_le L (c • T) c⁻¹
  mono_kernel := by
    intro X Y _ _ L M T U f hf _ h
    rcases isEmpty_or_nonempty X with hX | hX
    · have hU : U = 0 := funext (by simp [h])
      simp [hU, pFee_zero]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [pFee_empty]
    rw [← expBot_le_expBot, exp_pFee, exp_pFee]
    exact v.mono ((L.res_iff M ..).mpr ⟨f, hf, h⟩)

private lemma exp_scaleBot_aux {a : ℝ} (ha : 0 < a) (x : WithBot ℝ) :
    expBot (scaleBot a x) = expBot x ^ a := by
  induction x with
  | bot => simp [ha.ne']
  | coe x => rw [scaleBot_coe, expBot_coe, expBot_coe, ← Real.exp_mul, mul_comm]

private lemma direct_pFee [Finite X] {s : Finset Plane} {L : Layout Plane X} {T : I → X → ℂ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (h : Flat.Profile.Block s L T) :
    pFee v L (∑ i, T i) = soft (v.overhead s) (fun i => pFee v L (T i)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [pFee_empty]
  rcases (v.overhead_nn s).lt_or_eq with hw | hw
  · apply scaleBot_injective (inv_ne_zero hw.ne')
    apply expBot_injective
    rw [expBot_soft hw.ne']
    simpa only [exp_scaleBot_aux (inv_pos.mpr hw), exp_pFee] using v.direct h hs hL hw
  rw [← hw, soft_zero]
  apply le_antisymm
  · rcases isEmpty_or_nonempty I with hI | hI
    · simp [pFee_zero]
    obtain ⟨i, hi⟩ := v.sum hL T
    refine le_trans ?_ (Finset.le_sup (f := fun i => pFee v L (T i)) (Finset.mem_univ i))
    rw [← expBot_le_expBot, exp_pFee, exp_pFee]
    simpa [← hw] using hi
  · refine Finset.sup_le fun i _ => ?_
    rw [← expBot_le_expBot, exp_pFee, exp_pFee]
    have hm := v.mono (h.extract hs hL hL (fun _ : Unit => i)
      (Function.injective_of_subsingleton _) (fun _ => L.res_refl _))
    simpa only [v.mul, v.sh_eq_exp, ← hw, zero_mul, Real.rpow_zero, mul_one] using hm

private def pCold (ht : v.Tight) (hv : PeriodRelations.Score.Conic v) : ColdPrice ℂ where
  toFlexPrice := pFlex v
  width_nonneg s _ := by rw [← ht.overhead]; exact v.overhead_nn s
  width_singleton x := by rw [← ht.overhead, v.overhead_subsingleton (by simp)]
  direct hs hL h := by rw [← ht.overhead]; exact direct_pFee _ hs hL h
  hom := by
    intro X _ L T a ha
    change pFee v _ T = scaleBot a (pFee v L T)
    rcases eq_or_ne T 0 with rfl | h
    · simp [pFee_zero]
    · have : Nonempty X := (Function.ne_iff.mp h).nonempty
      have he : v.log (L.map (a • ·)) T = a * v.log L T := by
        simpa only [id_eq, Layout.map_id] using hv.log_smul L T id ha.le
      rw [pFee_eq_log _ _ h, pFee_eq_log _ _ h, scaleBot_coe,
        PeriodRelations.Score.logρ_eq, PeriodRelations.Score.logρ_eq, he, mul_assoc]

private lemma exists_archOnlyPerPlace (K : Subfield ℂ) [NumberField K] (hI : Complex.I ∈ K) :
    ∃ H : ColdPrice K, ArchOnlyPerPlace H ∧ H.tpUpper := by
  obtain ⟨v', ht', hv', hf⟩ := Price.Height.heightObstruction K hI
  let H : ColdPrice K := (pCold v' ht' hv').restrict K.subtype
  refine ⟨H, ?_, ?_⟩
  · intro X _ L T hT hi hall
    let := Fintype.ofFinite X
    have : Nonempty X := (Function.ne_iff.mp hT).nonempty
    have hice : ThermalPrice.ice v' L (K.subtype ∘ T) = H.real L T := by
      have h : K.subtype ∘ T ≠ 0 := by simpa [funext_iff] using hT
      apply WithBot.coe_eq_coe.mp
      rw [← H.val_eq_real L hT]
      exact (pFee_eq_log _ _ h).symm
    have hmean : ∑ _σ : K →+* ℂ, (-1 + 0 : ℝ) < 0 :=
      Finset.sum_neg (by simp) Finset.univ_nonempty
    apply hf L T hT hi (fun _ => -1) 0 1 zero_lt_one hmean
    refine Filter.Eventually.of_forall fun n => ?_
    dsimp only
    constructor
    · intro σ
      obtain ⟨E, Z, heq, he, hz⟩ := hall n (.mk σ)
      refine ⟨E, ?_, ?_⟩
      · rw [heq, add_sub_cancel_left, hice, ← exp_pFee]
        exact expBot_strictMono.monotone hz
      · simpa only [ThermalPrice.eu, archEu_mk, mul_neg_one] using he
    · refine ⟨tpow T n, ?_, 0, 1, odd_one, by simp, fun x => ?_⟩
      · rw [sub_self, show K.subtype ∘ (0 : (Fin n → X) → K) = 0 from funext (by simp), v'.zero]
        positivity
      · simp only [neg_zero, zpow_zero, mul_one, Nat.cast_one]
        exact IsIntegral.prod _ (fun i _ => hi (x i))
  · intro X _ L T p hp
    rw [ColdPrice.restrict_val]
    change pFee v' _ _ ≤ _
    rcases isEmpty_or_nonempty X with h | h
    · simp [pFee_empty]
    rw [← expBot_le_expBot, exp_pFee, expBot_coe, mul_comm,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ht'.good.tp hp

end ProfileToCold

/-! ### Part 2A.2 · Full Height Obstruction (Finite + Per-Infinite-Place Perturbations) -/

/-- Full height obstruction allowing cheap perturbations simultaneously at all finite places in `s`
AND a separate cheap perturbation at each infinite place `w`. -/
private def FullHeight {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) (a_fin : s → ℝ) (a_inf : InfinitePlace K → ℝ) {δ : ℝ}, 0 < δ →
    (∃ᶠ n : ℕ in atTop,
      (∀ v : s, ∃ Z, H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
        ∀ x, v.val.abv ((tpow T n - Z) x) ≤ Real.exp (n * a_fin v)) ∧
      (∀ w : InfinitePlace K, ∃ Z, H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
        archEu w (tpow T n - Z) ≤ Real.exp (n * a_inf w))) →
    0 ≤ (∑ v : s, v.val.place.weight * a_fin v) +
        ∑ w : InfinitePlace K, (Place.inf w).weight * a_inf w

section FullHeightProof

variable {K X : Type} [Field K] [Finite X]

private lemma fh_val_smul_eq (H : ColdPrice K) (L : Layout Plane X) {c : K} (hc : c ≠ 0)
    (T : X → K) : H.val L (c • T) = H.val L T := by
  rw [H.val_smul, trivAV_eq_one hc, logBot_one, zero_add]

private lemma fh_val_smul_le (H : ColdPrice K) (L : Layout Plane X) (c : K) (T : X → K) :
    H.val L (c • T) ≤ H.val L T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (fh_val_smul_eq _ _ hc _).le

private lemma fh_val_tpow_eq (H : ColdPrice K) (L : Layout Plane X) {T : X → K} {h : ℝ}
    (n : ℕ) (hp : H.val L T = ↑h) :
    H.val (L.pow n) (tpow T n) = ↑(n * h) := by
  rw [H.val_tpow, hp, ← WithBot.coe_nsmul, nsmul_eq_mul]

private lemma fh_gap_gt {θ g b : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hb : 0 ≤ b)
    (hg : 2 * b + 1 ≤ θ * g) : b < g :=
  lt_of_mul_lt_mul_left (by
    linarith only [hg, hb, mul_le_mul_of_nonneg_right hθ.2.le hb]) hθ.1.le

private lemma fh_stability {H : ColdPrice K} {L : Layout Plane X} {S : Finset Plane}
    {T Z : X → K} {h g : ℝ} (hs : S.Nonempty) (hL : L.supp ⊆ S) (hb : 0 ≤ toll S)
    (hp : H.val L T = ↑h) (hz : H.val L Z ≤ ↑(h - g)) (hg : toll S < g) :
    ↑(h - toll S) ≤ H.val L (T - Z) ∧ H.val L (T - Z) ≤ ↑(h + toll S) := by
  constructor
  · have hbound : ↑(h - toll S) ≤ max (H.val L (T - Z)) (H.val L Z) := by
      have h' := H.val_add_le hs hL (T - Z) Z
      rw [sub_add_cancel, hp] at h'
      apply WithBot.le_of_add_le_add_right (z := ↑(toll S)) (by simp)
      rw [← WithBot.coe_add, sub_add_cancel]
      exact h'
    have hlt : H.val L Z < ↑(h - toll S) :=
      hz.trans_lt (WithBot.coe_lt_coe.mpr (by linarith only [hg]))
    exact (le_max_iff.mp hbound).resolve_right hlt.not_ge
  · rw [sub_eq_add_neg, ← neg_one_smul K Z, WithBot.coe_add]
    refine (H.val_add_le hs hL ..).trans (add_le_add (max_le hp.le ?_) le_rfl)
    exact (fh_val_smul_le ..).trans (hz.trans (WithBot.coe_le_coe.mpr (by linarith only [hg, hb])))

private lemma fh_archEu_add_le (w : InfinitePlace K) (A B : X → K) :
    archEu w (A + B) ≤ archEu w A + archEu w B := by
  have h := archEu_sum_le w (Finset.univ : Finset (Fin 2)) ![A, B]
  simpa [Fin.sum_univ_two] using h

private lemma fh_archEu_sub_le (w : InfinitePlace K) (A B : X → K) :
    archEu w (A - B) ≤ archEu w A + archEu w B := by
  rw [sub_eq_add_neg]
  simpa [archEu_neg] using fh_archEu_add_le w A (-B)

private lemma fh_small {μ : ℝ} (hμ : μ < 0) (x : ℝ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, μ + t * x < 0 := by
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have ht : Tendsto (fun t => μ + t * x) (𝓝[>] 0) (𝓝 (μ + 0 * x)) :=
    (continuous_const.add (continuous_id'.mul continuous_const)).continuousAt.continuousWithinAt
  rw [zero_mul, add_zero] at ht
  exact (h₁.and (ht.eventually (gt_mem_nhds hμ))).exists

private lemma fh_large {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ n : ℕ in atTop, b < n * a :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually_gt_atTop b

variable [NumberField K]

/-- Extended pair carrying BOTH a finite-place cheap perturbation `Zfin` and a per-infinite-place
cheap perturbation `Zinf`. -/
private structure FullPair (H : ColdPrice K) (L : Layout Plane X)
    (T Zfin : X → K) (Zinf : InfinitePlace K → X → K)
    (r : Place K → ℝ) (h g : ℝ) : Prop where
  price : H.val L T = ↑h
  cheap_fin : H.val L Zfin ≤ ↑(h - g)
  cheap_inf (w : InfinitePlace K) : H.val L (Zinf w) ≤ ↑(h - g)
  fin (v : FinPlace K) (x : X) : v.abv ((T - Zfin) x) ≤ Real.exp (r (.fin v))
  arch (w : InfinitePlace K) : archEu w (T - Zinf w) ≤ Real.exp (r (.inf w))

private lemma FullPair.endgame {H : ColdPrice K} {L : Layout Plane X} {S : Finset Plane}
    {T Zfin : X → K} {Zinf : InfinitePlace K → X → K} {r : Place K → ℝ} {h g θ μ D : ℝ}
    (p : FullPair H L T Zfin Zinf r h g) (ho : ArchOnlyPerPlace H)
    (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 3 * toll S + 1 ≤ θ * g)
    (hD : 0 ≤ D) (hz : ∀ w, archEu w (Zinf w - Zfin) ≤ Real.exp (r (.inf w) + D))
    (hr : HasMean r μ) (hμ : μ + (θ * D + Real.log 2 + 1) < -Price.Height.cost K) : False := by
  have hb : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (Real.log_nonneg (by norm_num))
  have hg : toll S < g := fh_gap_gt hθ hb (by linarith only [hgap, hb])
  have hexpensive := (fh_stability hs hL hb p.price p.cheap_fin hg).1
  have hnz : T - Zfin ≠ 0 := fun e => by simp [e] at hexpensive
  let extra := θ * D + Real.log 2 + 1
  obtain ⟨c, hc, hi, hw⟩ := rescale hnz (hr.add (hasMean_arch extra)) hμ (by
    simpa [Gauge.arch] using p.fin)
  let Y := c • (T - Zfin)
  have hy : h - toll S ≤ H.real L Y := by
    refine WithBot.coe_le_coe.mp (le_trans ?_ (H.val_le_real L Y))
    rwa [fh_val_smul_eq H L hc]
  apply ho L (T := Y) (smul_ne_zero hc hnz) hi
  intro n w
  have hsplit : Y = c • (T - Zinf w) + c • (Zinf w - Zfin) := by
    simp [Y, smul_sub, sub_add_sub_cancel]
  refine ⟨low (c • (T - Zinf w)) (c • (Zinf w - Zfin)) n θ,
    high (c • (T - Zinf w)) (c • (Zinf w - Zfin)) n θ,
    hsplit ▸ tpow_split (c • (T - Zinf w)) (c • (Zinf w - Zfin)) n θ, ?_, ?_⟩
  · have hc' : w c ≤ Real.exp (-(r (.inf w) + extra)) := by simpa [Gauge.arch] using hw w
    have he : archEu w (c • (T - Zinf w)) ≤ Real.exp (-extra) := by
      rw [archEu_smul]
      refine (mul_le_mul hc' (p.arch w) (archEu_nonneg ..) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]; congr 1; ring
    have he' : archEu w (c • (Zinf w - Zfin)) ≤ Real.exp (-extra + D) := by
      rw [archEu_smul]
      refine (mul_le_mul hc' (hz w) (archEu_nonneg ..) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]; congr 1; ring
    exact (arch_low n θ w hD he he').trans_eq (congrArg Real.exp (by dsimp [extra]; ring))
  · have hE : H.val L (c • (T - Zinf w)) ≤ ↑(h + toll S) :=
      (fh_val_smul_le ..).trans (fh_stability hs hL hb p.price (p.cheap_inf w) hg).2
    have hZ : H.val L (c • (Zinf w - Zfin)) ≤ ↑((h + toll S) - g) := by
      refine (fh_val_smul_le ..).trans ?_
      rw [sub_eq_add_neg, ← neg_one_smul K Zfin]
      refine (H.val_add_le hs hL ..).trans ?_
      have hm : max (H.val L (Zinf w)) (H.val L ((-1 : K) • Zfin)) ≤ ↑(h - g) :=
        max_le (p.cheap_inf w) ((fh_val_smul_le ..).trans p.cheap_fin)
      refine (add_le_add hm le_rfl).trans_eq ?_
      rw [← WithBot.coe_add, WithBot.coe_eq_coe]
      dsimp only [toll]; ring
    refine (val_high n θ hs hL (hb.trans hg.le) hE hZ).trans ?_
    exact WithBot.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [hy, hgap]) (Nat.cast_nonneg n))

/-- Upgrade `ArchOnlyPerPlace H` to `FullHeight H` (allowing both finite-place and per-infinite-place
cheap perturbations). -/
private theorem archOnlyPerPlace_fullHeight {H : ColdPrice K} (ho : ArchOnlyPerPlace H) :
    FullHeight H := by
  classical
  intro X _ L T hT hi s a_fin a_inf δ hδ hfreq
  let r : Place K → ℝ
    | .inf w => a_inf w
    | .fin v => if hv : v ∈ s then a_fin ⟨v, hv⟩ else 0
  have rin (v : s) : r (.fin v) = a_fin v := dite_eq_left v.property
  have rout (v : FinPlace K) (hv : v ∉ s) : r (.fin v) = 0 := dite_eq_right hv
  have hr := hasMean_of_support s rout
  simp_rw [rin] at hr
  apply le_of_not_gt
  intro hneg
  -- Step 1: Fix D_T ≥ 0 depending ONLY on T and r (before choosing n₀!).
  obtain ⟨D0, hD0⟩ := (Set.finite_range fun w : InfinitePlace K =>
    Real.log (archEu w T) - r (.inf w)).bddAbove
  let D_T : ℝ := max D0 0
  have hDT_nn : 0 ≤ D_T := le_max_right _ _
  have hDT (w : InfinitePlace K) : archEu w T ≤ Real.exp (r (.inf w) + D_T) := by
    rw [← Real.exp_log (archEu_pos w hT)]
    refine Real.exp_le_exp.mpr ?_
    linarith only [hD0 (Set.mem_range_self w), le_max_left D0 0]
  -- Step 2: Fix θ ∈ (0, 1) before choosing n₀.
  let pen : Place K → ℝ
    | .inf _ => D_T
    | .fin v => |r (.fin v)|
  have hpen_out (v : FinPlace K) (hv : v ∉ s) : pen (.fin v) = 0 := by simp [pen, rout v hv]
  have hpen := hasMean_of_support s hpen_out
  obtain ⟨θ, hθ, hsmall⟩ := fh_small hneg
    ((∑ v : s, v.val.place.weight * pen (.fin v)) +
      ∑ w : InfinitePlace K, (Place.inf w).weight * pen (.inf w))
  let μ₁ := ((∑ v : s, v.val.place.weight * a_fin v) +
      ∑ w : InfinitePlace K, (Place.inf w).weight * r (.inf w)) +
      θ * ((∑ v : s, v.val.place.weight * pen (.fin v)) +
        ∑ w : InfinitePlace K, (Place.inf w).weight * pen (.inf w))
  have hμ₁ : μ₁ < 0 := hsmall
  -- Step 3: Choose n₀ from hfreq large enough to absorb gluing cost C AND 2 log 2!
  let S := insert 0 L.finite_supp.toFinset
  have hs : S.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ S := by simp [S]
  have hb : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (Real.log_nonneg (by norm_num))
  let C := Flat.width S * Real.log (Fintype.card s)
  have hC_nn : 0 ≤ C := mul_nonneg (H.width_nonneg _ hs) (Real.log_natCast_nonneg _)
  have he1 : ∀ᶠ n₀ : ℕ in atTop, 2 * toll S + 1 ≤ θ * (n₀ * δ - C) := by
    filter_upwards [fh_large (mul_pos hθ.1 hδ) (2 * toll S + 1 + θ * C)] with n₀ hn₀
    linarith only [hn₀]
  have he2 : ∀ᶠ n₀ : ℕ in atTop, (n₀ : ℝ) * μ₁ + 2 * Real.log 2 < 0 := by
    filter_upwards [fh_large (neg_pos.mpr hμ₁) (2 * Real.log 2)] with n₀ hn₀
    linarith only [hn₀]
  obtain ⟨n₀, ⟨ha_fin, ha_inf⟩, hgap₀, hneg₀, hn₀⟩ :=
    (hfreq.and_eventually (he1.and (he2.and (eventually_gt_atTop 0)))).exists
  have hL₀ := (L.supp_pow n₀).trans hL
  have hi₀ (x) : IsIntegral ℤ (tpow T n₀ x) := IsIntegral.prod _ (fun i _ => hi (x i))
  choose Zv hzv hfv using ha_fin
  choose Zw hzw hfw using ha_inf
  obtain ⟨d, hd⟩ := glue (Z := Zv) (r := fun v => n₀ * r (.fin v))
    (fun v hv => by rw [rout v hv, mul_zero]) hi₀ (by simpa only [rin] using hfv)
  let T₀ := tpow T n₀
  let L₀ := L.pow n₀
  let Zfin₀ := ∑ v : s, d v • Zv v
  let h₀ := (n₀ : ℝ) * H.real L T
  let g₀ := (n₀ : ℝ) * δ - C
  have hp₀ : H.val L₀ T₀ = ↑h₀ := fh_val_tpow_eq H L n₀ (H.val_eq_real L hT)
  have hcf₀ : H.val L₀ Zfin₀ ≤ ↑(h₀ - g₀) := by
    refine (H.val_sum_le hs hL₀ (fun v => (fh_val_smul_le ..).trans (hzv v))).trans_eq ?_
    rw [← WithBot.coe_add, WithBot.coe_eq_coe]
    dsimp only [h₀, g₀, C]; ring
  have hci₀ (w : InfinitePlace K) : H.val L₀ (Zw w) ≤ ↑(h₀ - g₀) :=
    (hzw w).trans (WithBot.coe_le_coe.mpr (by dsimp only [h₀, g₀]; linarith only [hC_nn]))
  have hg₀ : toll S < g₀ := fh_gap_gt hθ hb hgap₀
  -- Step 4: Bound archEu w (Zw w) using triangle inequality from T₀!
  have hZw_arch (w : InfinitePlace K) :
      archEu w (Zw w) ≤ Real.exp (n₀ * r (.inf w) + (n₀ * D_T + Real.log 2)) := by
    have hsub : Zw w = T₀ - (T₀ - Zw w) := by simp
    rw [hsub]
    have hT₀w : archEu w T₀ ≤ Real.exp (n₀ * (r (.inf w) + D_T)) := by
      rw [show T₀ = tpow T n₀ from rfl, archEu_tpow, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (archEu_nonneg ..) (hDT w) n₀
    have h1 := fh_archEu_sub_le w T₀ (T₀ - Zw w)
    have h2 : archEu w (T₀ - Zw w) ≤ Real.exp (n₀ * (r (.inf w) + D_T)) :=
      (hfw w).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hDT_nn) (Nat.cast_nonneg n₀)))
    have h3 : archEu w T₀ + archEu w (T₀ - Zw w) ≤ 2 * Real.exp (n₀ * (r (.inf w) + D_T)) := by
      linarith only [hT₀w, h2]
    refine h1.trans (h3.trans_eq ?_)
    rw [show (n₀ : ℝ) * r (.inf w) + (n₀ * D_T + Real.log 2) =
        Real.log 2 + n₀ * (r (.inf w) + D_T) by ring, Real.exp_add, Real.exp_log (by norm_num)]
  -- Step 5: Compute new rates r₁ after first amplification (at any power n).
  let r₁ : Place K → ℝ
    | .inf w => n₀ * (r (.inf w) + θ * D_T) + 2 * Real.log 2
    | .fin v => n₀ * (r (.fin v) + θ * |r (.fin v)|)
  have hr₁_mean : HasMean r₁ ((n₀ : ℝ) * μ₁ + 2 * Real.log 2) := by
    have heq : r₁ = (fun v => (n₀ : ℝ) * (r v + θ * pen v)) +
        (fun v : Place K => Gauge.arch v (2 * Real.log 2)) := by
      funext v; cases v with
      | inf w => simp [r₁, pen, Gauge.arch]
      | fin v => simp [r₁, pen, Gauge.arch]
    rw [heq]
    have hbase : HasMean (fun v => (n₀ : ℝ) * (r v + θ * pen v)) ((n₀ : ℝ) * μ₁) := by
      have h1 := hr.add (hpen.const_mul θ)
      exact h1.const_mul n₀
    exact hbase.add (hasMean_arch (2 * Real.log 2))
  -- Step 6: Uniform crude arch bound on T₀, Zfin₀, Zw for the second amplification.
  obtain ⟨d2, hd2⟩ := (Set.finite_range fun w : InfinitePlace K =>
    max (max (archEu w (T₀ - Zfin₀)) (archEu w Zfin₀))
      (max (archEu w (T₀ - Zw w)) (archEu w (Zw w))) - n₀ * r (.inf w)).bddAbove
  let D₂ : ℝ := max d2 0
  have hD₂_nn : 0 ≤ D₂ := le_max_right _ _
  have hD₂ (w : InfinitePlace K) :
      max (max (archEu w (T₀ - Zfin₀)) (archEu w Zfin₀))
        (max (archEu w (T₀ - Zw w)) (archEu w (Zw w))) ≤ Real.exp (n₀ * r (.inf w) + D₂) :=
    le_trans (by linarith only [hd2 (Set.mem_range_self w), le_max_left d2 0]) (Real.add_one_le_exp _)
  -- Choose θ' and n for the second amplification / endgame.
  let D_step := D₂ + 2 * Real.log 2
  have hD_step_nn : 0 ≤ D_step := by
    dsimp only [D_step]; linarith only [hD₂_nn, Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  obtain ⟨θ', hθ', hμ'⟩ := fh_small hneg₀ D_step
  obtain ⟨n, hgap', hn_end, hn_pos⟩ :=
    ((fh_large hθ'.1 (3 * toll S + 1)).and
      ((fh_large (neg_pos.mpr hμ') (Price.Height.cost K + Real.log 2 + 1)).and
        (eventually_gt_atTop (0 : ℕ)))).exists
  rw [mul_comm _ θ'] at hgap'
  -- Build the amplified FullPair at power n of T₀.
  have hpair : FullPair H (L₀.pow n) (tpow T₀ n) (high (T₀ - Zfin₀) Zfin₀ n θ)
      (fun w => high (T₀ - Zw w) (Zw w) n θ) (fun v => (n : ℝ) * r₁ v) (n * h₀) n := by
    refine ⟨fh_val_tpow_eq H L₀ n hp₀, ?_, ?_, ?_, ?_⟩
    · have hu := (fh_stability hs hL₀ hb hp₀ hcf₀ hg₀).2
      have hz' : H.val L₀ Zfin₀ ≤ ↑(h₀ + toll S - g₀) :=
        hcf₀.trans (WithBot.coe_le_coe.mpr (by linarith only [hb]))
      refine (val_high n θ hs hL₀ (hb.trans hg₀.le) hu hz').trans (WithBot.coe_le_coe.mpr ?_)
      linarith only [mul_le_mul_of_nonneg_left hgap₀ (Nat.cast_nonneg n)]
    · intro w
      have hu := (fh_stability hs hL₀ hb hp₀ (hci₀ w) hg₀).2
      have hz' : H.val L₀ (Zw w) ≤ ↑(h₀ + toll S - g₀) :=
        (hci₀ w).trans (WithBot.coe_le_coe.mpr (by linarith only [hb]))
      refine (val_high n θ hs hL₀ (hb.trans hg₀.le) hu hz').trans (WithBot.coe_le_coe.mpr ?_)
      linarith only [mul_le_mul_of_nonneg_left hgap₀ (Nat.cast_nonneg n)]
    · intro v x
      have he := tpow_split (T₀ - Zfin₀) Zfin₀ n θ
      rw [sub_add_cancel] at he
      rw [he, add_sub_cancel_right]
      have habs : 0 ≤ (n₀ : ℝ) * |r (.fin v)| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      refine (fin_low n θ v habs (hd v) (fun y => ?_) x).trans (Real.exp_le_exp.mpr ?_)
      · rw [show Zfin₀ y = T₀ y + -((T₀ - Zfin₀) y) by simp]
        refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
        · exact ((FinPlace.isIntegral_iff _).mp (hi₀ y) v).trans
            (Real.one_le_exp_iff.mpr (by
              have := neg_le_abs (r (.fin v))
              nlinarith [Nat.cast_nonneg (α := ℝ) n₀]))
        · rw [map_neg_eq_map]
          exact (hd v y).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right habs))
      · dsimp only [r₁]; apply le_of_eq; ring
    · intro w
      have he := tpow_split (T₀ - Zw w) (Zw w) n θ
      rw [sub_add_cancel] at he
      rw [he, add_sub_cancel_right]
      have hd_nn : 0 ≤ (n₀ : ℝ) * D_T + Real.log 2 :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) hDT_nn) (Real.log_nonneg (by norm_num))
      refine (arch_low n θ w hd_nn (hfw w) (hZw_arch w)).trans (Real.exp_le_exp.mpr ?_)
      dsimp only [r₁]
      have hlog : θ * Real.log 2 ≤ Real.log 2 :=
        mul_le_of_le_one_left (Real.log_nonneg (by norm_num)) hθ.2.le
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  -- Apply FullPair.endgame to get False!
  refine hpair.endgame ho hs ((L₀.supp_pow n).trans hL₀) hθ' hgap'.le
    (mul_nonneg (Nat.cast_nonneg n) hD_step_nn) ?_ (hr₁_mean.const_mul n)
    (by linarith only [hn_end])
  intro w
  obtain ⟨⟨he1, hz1⟩, ⟨he2, hz2⟩⟩ := (max_le_iff.mp (hD₂ w)).imp max_le_iff.mp max_le_iff.mp
  have hA := arch_high n θ w he2 hz2
  have hB := arch_high n θ w he1 hz1
  refine (fh_archEu_sub_le w _ _).trans ?_
  have hsum : archEu w (high (T₀ - Zw w) (Zw w) n θ) + archEu w (high (T₀ - Zfin₀) Zfin₀ n θ) ≤
      2 * Real.exp (n * (n₀ * r (.inf w) + D₂ + Real.log 2)) := by linarith only [hA, hB]
  refine hsum.trans ?_
  have h2e : 2 * Real.exp (n * (n₀ * r (.inf w) + D₂ + Real.log 2)) =
      Real.exp (Real.log 2 + n * (n₀ * r (.inf w) + D₂ + Real.log 2)) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  rw [h2e]
  refine Real.exp_le_exp.mpr ?_
  dsimp only [r₁, D_step]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n₀) (mul_nonneg hθ.1.le hDT_nn)]

end FullHeightProof

/-! ### Part 2A.3 · `HasArchBound`, Decomposition Bound, and Thermalization -/

/-- Archimedean upper bound modulo strictly cheaper perturbations on tensor powers. -/
private def HasArchBound {K : Type} [Field K] [NumberField K] (H : ColdPrice K)
    {X : Type} [Finite X] (L : Layout Plane X) (T : X → K) (a : InfinitePlace K → ℝ) : Prop :=
  ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ w : InfinitePlace K,
    ∃ Z, H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
      archEu w (tpow T n - Z) ≤ Real.exp (n * a w)

section HasArchBoundProps

variable {K : Type} [Field K] [NumberField K]

private lemma hasArchBound_of_ne (H : ColdPrice K) {X : Type} [Finite X]
    (L : Layout Plane X) {T : X → K} (hT : T ≠ 0) :
    HasArchBound H L T (fun w => Real.log (archEu w T)) := by
  refine ⟨1, zero_lt_one, Eventually.of_forall fun n w => ⟨0, by simp, ?_⟩⟩
  rw [sub_zero, archEu_tpow, Real.exp_nat_mul, Real.exp_log (archEu_pos w hT)]

private lemma hasArchBound_one (H : ColdPrice K) (L : Layout Plane Unit) :
    HasArchBound H L 1 0 := by
  refine ⟨1, zero_lt_one, Eventually.of_forall fun n w => ⟨0, by simp, ?_⟩⟩
  rw [sub_zero, archEu_tpow, archEu_unit, one_pow, Pi.zero_apply, mul_zero, Real.exp_zero]

private lemma hasArchBound_map_add (H : ColdPrice K) {X : Type} [Finite X]
    (L : Layout Plane X) (T : X → K) (a : InfinitePlace K → ℝ) (z : Plane)
    (h : HasArchBound H L T a) :
    HasArchBound H (L.map (· + z)) T a := by
  obtain ⟨δ, hδ, hn⟩ := h
  refine ⟨δ, hδ, hn.mono fun n hnw w => ?_⟩
  obtain ⟨Z, hZ, hE⟩ := hnw w
  refine ⟨Z, ?_, hE⟩
  have hpow : (L.map (· + z)).pow n = (L.pow n).map (· + z) := by
    ext b f g
    simp only [Layout.pow, Layout.map, Layout.pi]
    constructor
    · intro h' a ha i
      exact h' i a ha
    · intro h' i a ha
      exact h' a ha i
  rw [hpow, H.val_translation, H.translation]
  exact hZ

omit [NumberField K] in
private lemma archEu_comp_equiv {X Y : Type} [Finite X] [Finite Y] (w : InfinitePlace K)
    (e : X ≃ Y) (U : Y → K) : archEu w (U ∘ e) = archEu w U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [archEu, finsum_eq_sum_of_fintype, Function.comp_apply]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma hasArchBound_tmul (H : ColdPrice K) {X Y : Type} [Finite X] [Finite Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T : X → K} {U : Y → K}
    {a b : InfinitePlace K → ℝ} (hT : T ≠ 0) (hU : U ≠ 0)
    (ha : HasArchBound H L T a) (hb : HasArchBound H M U b) :
    HasArchBound H (L.prod M) (tmul T U) (a + b) := by
  classical
  obtain ⟨δ₁, hδ₁, hn₁⟩ := ha
  obtain ⟨δ₂, hδ₂, hn₂⟩ := hb
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let S := insert 0 (L.finite_supp.toFinset ∪ M.finite_supp.toFinset)
  have hs : S.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ S := fun x hx => Finset.mem_coe.mpr (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Set.Finite.mem_toFinset _ |>.mpr hx)))
  have hM : M.supp ⊆ S := fun x hx => Finset.mem_coe.mpr (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Set.Finite.mem_toFinset _ |>.mpr hx)))
  have hLM : (L.prod M).supp ⊆ S := (L.supp_prod M).trans (Set.union_subset hL hM)
  have ht_nn : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (Real.log_nonneg (by norm_num))
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hn₁, hn₂, fh_large (half_pos hδ) (2 * toll S)] with n h1 h2 hbig
  intro w
  obtain ⟨ZT, hZT, hET⟩ := h1 w
  obtain ⟨ZU, hZU, hEU⟩ := h2 w
  let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
    { toFun := fun f => (Prod.fst ∘ f, Prod.snd ∘ f)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun f => funext fun i => Prod.mk.eta
      right_inv := fun p => Prod.ext rfl rfl }
  have he_loc : ((L.prod M).pow n).Local ((L.pow n).prod (M.pow n)) e :=
    fun _ _ _ h => ⟨fun i => (h i).1, fun i => (h i).2⟩
  let ET := tpow T n - ZT
  let EU := tpow U n - ZU
  let Zprod : (Fin n → X) × (Fin n → Y) → K := tmul ZT (tpow U n) + tmul ET ZU
  let Z : (Fin n → X × Y) → K := Zprod ∘ e
  have hdiff : tpow (tmul T U) n - Z = tmul ET EU ∘ e := by
    funext f
    have he1 : (e f).1 = Prod.fst ∘ f := rfl
    have he2 : (e f).2 = Prod.snd ∘ f := rfl
    simp only [Pi.sub_apply, tpow_apply, tmul_apply, Z, Zprod, Function.comp_apply,
      Pi.add_apply, ET, EU, he1, he2]
    rw [Finset.prod_mul_distrib]
    ring
  refine ⟨Z, ?_, ?_⟩
  · have hval_eq : H.val ((L.prod M).pow n) Z = H.val ((L.pow n).prod (M.pow n)) Zprod :=
      H.val_equiv e he_loc (fun _ => rfl)
    rw [hval_eq]
    have hsup : ((L.pow n).prod (M.pow n)).supp ⊆ S :=
      ((L.pow n).supp_prod (M.pow n)).trans
        (Set.union_subset ((L.supp_pow n).trans hL) ((M.supp_pow n).trans hM))
    have hUval : H.val (M.pow n) (tpow U n) = ↑((n : ℝ) * H.real M U) :=
      fh_val_tpow_eq H M n (H.val_eq_real M hU)
    have hTval : H.val (L.pow n) (tpow T n) = ↑((n : ℝ) * H.real L T) :=
      fh_val_tpow_eq H L n (H.val_eq_real L hT)
    have hZ1 : H.val ((L.pow n).prod (M.pow n)) (tmul ZT (tpow U n)) ≤
        ↑((n : ℝ) * (H.real (L.prod M) (tmul T U) - δ) + toll S) := by
      rw [H.val_tmul, hUval]
      refine (add_le_add hZT le_rfl).trans ?_
      rw [← WithBot.coe_add, WithBot.coe_le_coe, H.real_tmul L M hT hU]
      have : δ ≤ δ₁ := min_le_left _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hET_val : H.val (L.pow n) ET ≤ ↑((n : ℝ) * H.real L T + toll S) := by
      rw [show ET = tpow T n + (-1 : K) • ZT by simp [ET, sub_eq_add_neg]]
      refine (H.val_add_le hs ((L.supp_pow n).trans hL) ..).trans ?_
      have hm : max (H.val (L.pow n) (tpow T n)) (H.val (L.pow n) ((-1 : K) • ZT)) ≤
          ↑((n : ℝ) * H.real L T) :=
        max_le hTval.le ((fh_val_smul_le ..).trans (hZT.trans (WithBot.coe_le_coe.mpr
          (by nlinarith [Nat.cast_nonneg (α := ℝ) n, hδ₁]))))
      refine (add_le_add hm le_rfl).trans_eq ?_
      rw [← WithBot.coe_add]; rfl
    have hZ2 : H.val ((L.pow n).prod (M.pow n)) (tmul ET ZU) ≤
        ↑((n : ℝ) * (H.real (L.prod M) (tmul T U) - δ) + toll S) := by
      rw [H.val_tmul]
      refine (add_le_add hET_val hZU).trans ?_
      rw [← WithBot.coe_add, WithBot.coe_le_coe, H.real_tmul L M hT hU]
      have : δ ≤ δ₂ := min_le_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    refine (H.val_add_le hs hsup ..).trans ?_
    refine (add_le_add (max_le hZ1 hZ2) le_rfl).trans ?_
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    dsimp only [toll] at hbig ⊢
    linarith only [hbig]
  · rw [hdiff, archEu_comp_equiv, archEu_tmul, Pi.add_apply, mul_add, Real.exp_add]
    exact mul_le_mul hET hEU (archEu_nonneg ..) (Real.exp_pos _).le

/-- Key bridge lemma: any finite decomposition `T = ∑ k : I w, U w k` at each infinite place `w`
with price-penalized norm bound `log (archEu w (U w k)) + α w * (H.real L (U w k) - H.real L T) ≤ B w`
yields `HasArchBound H L T` with overhead `log |I w| + α w * (width S * log |I w| + 1)`. -/
private lemma hasArchBound_of_decomp (H : ColdPrice K) {X : Type} [Finite X]
    (L : Layout Plane X) {S : Finset Plane} (hs : S.Nonempty) (hL : L.supp ⊆ S)
    {T : X → K}
    {I : InfinitePlace K → Type} [∀ w, Fintype (I w)] [∀ w, Nonempty (I w)]
    (U : ∀ w, I w → X → K) (hsum : ∀ w, T = ∑ k, U w k)
    (α : InfinitePlace K → ℝ) (hα : ∀ w, 0 ≤ α w) (B : InfinitePlace K → ℝ)
    (hB : ∀ w k, U w k ≠ 0 →
      Real.log (archEu w (U w k)) + α w * (H.real L (U w k) - H.real L T) ≤ B w) :
    HasArchBound H L T (fun w => B w + Real.log (Fintype.card (I w)) +
      α w * (Flat.width S * Real.log (Fintype.card (I w)) + 1)) := by
  classical
  refine ⟨1, zero_lt_one, Eventually.of_forall fun n w => ?_⟩
  let δ₀ : ℝ := Flat.width S * Real.log (Fintype.card (I w)) + 1
  let good (f : Fin n → I w) : Prop :=
    (∀ i, U w (f i) ≠ 0) ∧
      -(n : ℝ) * δ₀ < ∑ i : Fin n, (H.real L (U w (f i)) - H.real L T)
  let E : (Fin n → X) → K := ∑ f : Fin n → I w, if good f then tpi (fun i => U w (f i)) else 0
  let Z : (Fin n → X) → K := ∑ f : Fin n → I w, if ¬ good f then tpi (fun i => U w (f i)) else 0
  have hsplit : tpow T n = E + Z := by
    unfold E Z
    rw [← Finset.sum_add_distrib]
    funext x
    rw [Finset.sum_apply, tpow_apply]
    have hx (i : Fin n) : T (x i) = ∑ k : I w, U w k (x i) := by
      rw [hsum w, Finset.sum_apply]
    simp_rw [hx, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : good f <;> simp [hf, tpi_apply]
  refine ⟨Z, ?_, ?_⟩
  · -- Price bound on Z: every non-good tuple either vanishes or has price ≤ n * (H.real L T - δ₀).
    have hterm : ∀ f : Fin n → I w,
        H.val (L.pow n) (if ¬ good f then tpi (fun i => U w (f i)) else 0) ≤
          ↑((n : ℝ) * (H.real L T - δ₀)) := by
      intro f
      by_cases hf : good f
      · simp [hf]
      · rw [ite_eq_left hf]
        by_cases hnz : ∀ i, U w (f i) ≠ 0
        · have hle : ∑ i : Fin n, (H.real L (U w (f i)) - H.real L T) ≤ -(n : ℝ) * δ₀ := by
            by_contra hgt
            exact hf ⟨hnz, lt_of_not_ge hgt⟩
          rw [Layout.pow, H.val_tpi]
          have hsum_val : ∑ i : Fin n, H.val L (U w (f i)) =
              ↑(∑ i : Fin n, H.real L (U w (f i))) := by
            rw [WithBot.coe_sum]
            exact Finset.sum_congr rfl fun i _ => H.val_eq_real L (hnz i)
          rw [hsum_val, WithBot.coe_le_coe]
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle
          linarith only [hle]
        · push Not at hnz
          obtain ⟨i₀, hi₀⟩ := hnz
          have ht0 : tpi (fun i => U w (f i)) = 0 := by
            funext x
            rw [tpi_apply, Pi.zero_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
          rw [ht0, H.val_zero]; exact bot_le
    refine (H.val_sum_le hs ((L.supp_pow n).trans hL) hterm).trans ?_
    rw [← WithBot.coe_add, WithBot.coe_le_coe, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, Real.log_pow]
    dsimp only [δ₀]
    linarith only
  · -- Arch bound on E = tpow T n - Z.
    have hE_eq : tpow T n - Z = E := by rw [hsplit, add_sub_cancel_right]
    rw [hE_eq]
    refine (archEu_sum_le w Finset.univ _).trans ?_
    have hcard_pos : (0 : ℝ) < (Fintype.card (I w) : ℝ) := by exact_mod_cast Fintype.card_pos
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp (n * (B w + α w * δ₀))) ?_).trans_eq ?_
    · intro f _
      split_ifs with hf
      · rw [archEu_tpi]
        have hpos_prod : 0 < ∏ i : Fin n, archEu w (U w (f i)) :=
          Finset.prod_pos fun i _ => archEu_pos w (hf.1 i)
        rw [← Real.exp_log hpos_prod, Real.log_prod (fun i _ => (archEu_pos w (hf.1 i)).ne')]
        refine Real.exp_le_exp.mpr ?_
        have h1 : ∑ i : Fin n, (Real.log (archEu w (U w (f i))) +
            α w * (H.real L (U w (f i)) - H.real L T)) ≤ (n : ℝ) * B w := by
          refine (Finset.sum_le_sum fun i _ => hB w (f i) (hf.1 i)).trans_eq ?_
          simp
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
        have h2 : α w * (-(n : ℝ) * δ₀) ≤
            α w * ∑ i : Fin n, (H.real L (U w (f i)) - H.real L T) :=
          mul_le_mul_of_nonneg_left hf.2.le (hα w)
        linarith only [h1, h2]
      · simpa using (Real.exp_pos _).le
    · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        ← Real.exp_log (pow_pos hcard_pos n), Real.log_pow, ← Real.exp_add]
      congr 1; ring

end HasArchBoundProps

/-! ### Part 2A.4 · Thermalization with `HasArchBound` (`FullProductFormulaAt`) -/

/-- Strengthened local product formula at `K` allowing any `HasArchBound` at infinity. -/
private def FullProductFormulaAt {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (a : InfinitePlace K → ℝ), HasArchBound H L T a →
    ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
      ∃ P : ∀ v : s, H.Sample (RingHom.id K) t v,
        0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L T - H.real L T)) +
          t * ∑ w : InfinitePlace K, (Place.inf w).weight * a w

section ThermalizeFull

variable {K : Subfield ℂ} [NumberField K]

private structure FullSetting (K : Type) [Field K] [NumberField K] where
  H : ColdPrice K
  fullHeight : FullHeight H
  s : Finset (FinPlace K)
  t : ℝ
  pos : 0 < t

namespace FullSetting

variable {K : Type} [Field K] [NumberField K] (C : FullSetting K)

private lemma ultra_aux (v : C.s) : IsNonarchimedean (fun x => v.val.abv x ^ C.t) := by
  intro x y
  rcases le_max_iff.mp (v.val.isNonarchimedean x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)

private def av (v : C.s) : AbsoluteValue K ℝ where
  toFun x := v.val.abv x ^ C.t
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.val.abv.nonneg _) (v.val.abv.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.val.abv.nonneg _) _
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.val.abv.nonneg _), C.pos.ne']
  add_le' _ _ := (C.ultra_aux v).add_le (fun _ => Real.rpow_nonneg (v.val.abv.nonneg _) _)

private lemma av_apply (v : C.s) (x : K) : C.av v x = v.val.abv x ^ C.t := rfl

private lemma ultra (v : C.s) : IsNonarchimedean (C.av v) := C.ultra_aux v

private lemma av_bound (v : C.s) {x : K} {b : ℝ} (h : logBot (C.av v x) ≤ ↑b) :
    v.val.abv x ≤ Real.exp (b / C.t) := by
  rw [← Real.rpow_le_rpow_iff (v.val.abv.nonneg _) (Real.exp_pos _).le C.pos,
    ← Real.exp_mul, div_mul_cancel₀ _ C.pos.ne', ← C.av_apply]
  rwa [← logBot_le_logBot ((C.av v).nonneg _) (Real.exp_pos _).le, logBot_exp]

private abbrev Space := (v : C.s) → Envelope.Points C.H (C.av v)

private def gap {X : Type} [Finite X] (L : Layout Plane X) (T : X → K) (v : C.s) (p : C.Space) :=
  (p v).val.real L T - C.H.real L T

private def balance {X : Type} [Finite X] (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  ∑ v : C.s, v.val.place.weight * C.gap L T v p

private def scoreA {X : Type} [Finite X] (L : Layout Plane X) (T : X → K)
    (a : InfinitePlace K → ℝ) (p : C.Space) :=
  C.balance L T p + C.t * ∑ w : InfinitePlace K, (Place.inf w).weight * a w

private lemma continuous_balance {X : Type} [Finite X] (L : Layout Plane X) (T : X → K) :
    Continuous (C.balance L T) := by
  unfold balance gap
  fun_prop

private lemma continuous_scoreA {X : Type} [Finite X] (L : Layout Plane X) (T : X → K)
    (a : InfinitePlace K → ℝ) : Continuous (C.scoreA L T a) :=
  (C.continuous_balance L T).add continuous_const

private lemma scoreA_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout Plane X)
    (M : Layout Plane Y) {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0)
    (a b : InfinitePlace K → ℝ) :
    C.scoreA (L.prod M) (tmul T U) (a + b) = C.scoreA L T a + C.scoreA M U b := by
  funext p
  have hadd (v) : C.gap (L.prod M) (tmul T U) v p = C.gap L T v p + C.gap M U v p := by
    unfold gap
    rw [(p v).val.real_tmul L M hT hU, C.H.real_tmul L M hT hU, add_sub_add_comm]
  simp only [Pi.add_apply, scoreA, balance, hadd, mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

private def scoresA : AddSubmonoid (C.Space → ℝ) where
  carrier := {f | ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (T : X → K)
    (a : InfinitePlace K → ℝ),
    T ≠ 0 ∧ (∀ x, IsIntegral ℤ (T x)) ∧ HasArchBound C.H L T a ∧ C.scoreA L T a = f}
  add_mem' := by
    rintro _ _ ⟨X, _, L, T, a, hT, ht, ha, rfl⟩ ⟨Y, _, M, U, b, hU, hu, hb, rfl⟩
    exact ⟨_, inferInstance, L.prod M, tmul T U, a + b, tmul_ne_zero hT hU,
      fun _ => (ht _).mul (hu _), hasArchBound_tmul C.H hT hU ha hb,
      C.scoreA_tmul L M hT hU a b⟩
  zero_mem' := by
    refine ⟨Unit, inferInstance, .subsingle _ _, 1, (0 : InfinitePlace K → ℝ), one_ne_zero,
      fun _ => isIntegral_one, hasArchBound_one C.H _, ?_⟩
    funext p
    rw [scoreA]
    have hinf : ∑ w : InfinitePlace K, (Place.inf w).weight * (0 : InfinitePlace K → ℝ) w = 0 := by
      simp
    rw [hinf, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [gap, FlexPrice.real, FlexPrice.real, show (1 : Unit → K) = fun _ => 1 from rfl,
      (p v).val.val_one, C.H.val_one, sub_self, mul_zero]

private lemma win {f : C.Space → ℝ} (hf : f ∈ C.scoresA) : ∃ p, 0 ≤ f p := by
  obtain ⟨X, _, L, T, a_inf, hT, ht, harch, rfl⟩ := hf
  obtain ⟨δ₁, hδ₁, hinf⟩ := harch
  choose p hp using fun v => Envelope.exists_approx C.H (C.ultra v) L hT
  refine ⟨p, ?_⟩
  let g := C.gap L T
  let a (δ : ℝ) (v : C.s) := (g v p + 2 * δ) / C.t
  let b (δ : ℝ) := (∑ v : C.s, v.val.place.weight * a δ v) +
    ∑ w : InfinitePlace K, (Place.inf w).weight * a_inf w
  have eq : C.scoreA L T a_inf p = C.t * b 0 := by
    unfold scoreA balance b
    rw [mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [a, g]
    rw [mul_zero, add_zero, mul_left_comm, mul_div_cancel₀ _ C.pos.ne']
  rw [eq]
  have cb : Continuous b := by unfold b a; fun_prop
  refine mul_nonneg C.pos.le (ge_of_tendsto (cb.continuousWithinAt (s := Set.Ioi 0)) ?_)
  filter_upwards [Ioo_mem_nhdsGT hδ₁] with δ hδ
  apply C.fullHeight L hT ht C.s (a δ) a_inf hδ.1
  refine Eventually.frequently ?_
  filter_upwards [eventually_all.mpr (fun v => hp v δ hδ.1), hinf] with n hfn hin
  refine ⟨fun v => ?_, fun w => ?_⟩
  · obtain ⟨Z, hZ, he⟩ := hfn v
    refine ⟨Z, hZ, fun x => ?_⟩
    dsimp only [a]
    rw [← mul_div_assoc]
    exact C.av_bound v ((Envelope.entry_le_logSup ..).trans he)
  · obtain ⟨Z, hZ, he⟩ := hin w
    refine ⟨Z, hZ.trans (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hδ.2.le _) (Nat.cast_nonneg n))), he⟩

omit [NumberField K] in
private lemma admissible_shift {v : AbsoluteValue K ℝ} {H : ColdPrice K}
    {p : FlexPrice Plane v} (hp : Envelope.Admissible H p) (z : Plane) :
    Envelope.Admissible H (p.onSites (· + z)) := by
  apply Envelope.admissible_of_crude
  · intro X _ L T
    rw [← H.val_translation L T z]
    exact hp.1 (L.map _) T
  · intro s hs
    let t := s.image (· + z)
    have ht : t.Nonempty := hs.image _
    apply FlexPrice.Fold.crude _ (H.width_nonneg t ht)
    intro X I _ _ L hL T
    have hl : (L.map (· + z)).supp ⊆ t := by
      rw [Layout.supp_map]
      exact fun _ ⟨_, hx, he⟩ => Finset.mem_image.mpr ⟨_, hL hx, he⟩
    exact hp.2 t ht hl T

private def shift (z : Plane) (p : C.Space) : C.Space :=
  fun v => ⟨(p v).val.onSites (· + z), admissible_shift (p v).property z⟩

private lemma balance_shift {X : Type} [Finite X] (L : Layout Plane X) (T : X → K)
    (p : C.Space) (z : Plane) :
    C.balance L T (C.shift z p) = C.balance (L.map (· + z)) T p := by
  unfold balance gap
  rw [C.H.translation]
  rfl

private def scoreSystem : ThermalPrice.ScoreSystem Plane C.Space where
  shift := C.shift
  base p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [shift, FlexPrice.pointwise, FlexPrice.onSites,
      show (fun x : Plane => x) = id from rfl, Layout.map_id]
  compose a b p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [shift, FlexPrice.pointwise, FlexPrice.onSites, ← Layout.map_comp,
      Function.comp_def, add_assoc]
  score := C.scoresA
  stable hf z := by
    obtain ⟨X, _, L, T, a, hT, ht, harch, rfl⟩ := hf
    refine ⟨X, inferInstance, L.map (· + z), T, a, hT, ht, hasArchBound_map_add C.H L T a z harch, ?_⟩
    funext p
    rw [Function.comp_apply, scoreA, scoreA, C.balance_shift]
  win := C.win

private lemma wire_nonpos (X : Type) [Finite X] [Nonempty X] (a b : Plane) (p : C.Space) (v : C.s) :
    C.gap (Layout.wire a b X) (wire X K) v p ≤ 0 := by
  unfold gap
  rw [sub_nonpos, ← WithBot.coe_le_coe, ← (p v).val.val_eq_real _ (wire_ne_zero X),
    ← C.H.val_eq_real _ (wire_ne_zero X)]
  exact Envelope.upper (p v).property.1 _ fun _ => by unfold wire; split <;> simp

private abbrev wireBal (X : Type) [Finite X] (a b : Plane) :=
  C.balance (Layout.wire a b X) (wire X K)

private lemma wireBal_nonpos (X : Type) [Finite X] [Nonempty X] (a b : Plane) (p : C.Space) :
    C.wireBal X a b p ≤ 0 :=
  Finset.sum_nonpos fun _ _ => mul_nonpos_of_nonneg_of_nonpos
    (Arith.Place.weight_pos _).le (C.wire_nonpos X ..)

private lemma wire_triangle (X : Type) [Finite X] [Nonempty X] {a b c : Plane}
    (h : dist a c = dist a b + dist b c) (p : C.Space) :
    C.wireBal X a c p ≤ C.wireBal X a b p + C.wireBal X b c p := by
  have he (x y : Plane) : C.H.real (Layout.wire x y X) (wire X K) =
      dist x y * Real.log (Nat.card X) := by
    rw [FlexPrice.real, Envelope.val_wire]; rfl
  unfold wireBal balance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.val.place.weight_pos.le
  unfold gap
  rw [he, he, he, h, add_mul, ← add_sub_add_comm]
  exact sub_le_sub ((p v).val.wire_triangle ..) le_rfl

private lemma wire_chain (X : Type) [Finite X] [Nonempty X] (a d : Plane) (p : C.Space) (n : ℕ) :
    C.wireBal X a (a + n • d) p ≤
      ∑ i : Fin n, C.wireBal X a (a + d) (C.shift (i.val • d) p) := by
  induction n with
  | zero => rw [Fintype.sum_empty]; exact C.wireBal_nonpos X ..
  | succ n ih =>
    have he : a + d + n • d = a + (n + 1) • d := by rw [succ_nsmul']; abel
    have h : dist a (a + (n + 1) • d) =
        dist a (a + n • d) + dist (a + n • d) (a + (n + 1) • d) := by
      have hnorm (m : ℕ) : ‖m • d‖ = m * ‖d‖ := by
        simpa only [Nat.cast_smul_eq_nsmul] using norm_smul_of_nonneg (Nat.cast_nonneg m) d
      rw [dist_self_add_right, dist_self_add_right, ← he, dist_add_right, dist_self_add_right,
        hnorm, hnorm]
      push_cast; rw [add_mul, one_mul]
    rw [Fin.sum_univ_castSucc]
    refine (C.wire_triangle X h p).trans (add_le_add ih (le_of_eq ?_))
    unfold wireBal
    rw [C.balance_shift]
    simp [Layout.wire, he]

private lemma wire_penalty (X : Type) [Finite X] [Nonempty X] (a b : Plane) :
    C.wireBal X a b ∈ C.scoreSystem.penalties := by
  refine ⟨?_, C.continuous_balance .., C.wireBal_nonpos X a b⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨_, (add_sub_cancel a b).symm⟩
  intro ε hε
  obtain ⟨n, hn, h⟩ := exists_nat_gt (max 0 (C.t * Price.arch (wire X K) / ε))
    |>.imp (fun _ hn => max_lt_iff.mp hn)
  have : NeZero n := ⟨(show 0 < n from by exact_mod_cast hn).ne'⟩
  have hmem : C.scoreA (Layout.wire a (a + n • d) X) (wire X K)
      (fun w => Real.log (archEu w (wire X K))) ∈ C.scoresA :=
    ⟨X × X, inferInstance, Layout.wire a (a + n • d) X, wire X K,
      fun w => Real.log (archEu w (wire X K)), wire_ne_zero X,
      fun _ => by unfold wire; split <;> [exact isIntegral_one; exact isIntegral_zero],
      hasArchBound_of_ne C.H _ (wire_ne_zero X), rfl⟩
  refine ⟨Fin n, inferInstance, inferInstance, (fun i => i.val • d), _, hmem, fun p => ?_⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact add_le_add (C.wire_chain X a d p n) ((div_lt_iff₀ hε).mp h).le

private lemma exists_wire_tight {Y : Type} [Finite Y] (L : Layout Plane Y)
    {T : Y → K} (hT : T ≠ 0) (ht : ∀ y, IsIntegral ℤ (T y))
    (a : InfinitePlace K → ℝ) (harch : HasArchBound C.H L T a) :
    ∃ p : C.Space, 0 ≤ C.scoreA L T a p ∧ ∀ v, Envelope.WireTight C.H (p v).val := by
  have hmem : C.scoreA L T a ∈ C.scoresA := ⟨Y, inferInstance, L, T, a, hT, ht, harch, rfl⟩
  obtain ⟨p, hp, sat⟩ := C.scoreSystem.saturate (C.continuous_scoreA L T a)
    (C.scoreSystem.score_approx hmem)
  refine ⟨p, hp, fun v a' b' J _ _ => ?_⟩
  rw [(p v).val.val_eq_real _ (wire_ne_zero J), C.H.val_eq_real _ (wire_ne_zero J),
    WithBot.coe_eq_coe]
  have h := sat _ (C.wire_penalty J a' b')
  unfold wireBal balance at h
  rw [Finset.sum_eq_zero_iff_of_nonpos (fun w _ =>
    mul_nonpos_of_nonneg_of_nonpos w.val.place.weight_pos.le (C.wire_nonpos J ..))] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h v (Finset.mem_univ _))).resolve_left
    v.val.place.weight_pos.ne')

end FullSetting

private def upgradeFull {H : ColdPrice K} {v : AbsoluteValue K ℝ} (htp : H.tpUpper)
    (p : Envelope.Points H v) (hw : Envelope.WireTight H p.val) : PlanePrice v where
  toFlexPrice := p.val
  width_nonneg := H.width_nonneg
  width_singleton := H.width_singleton
  direct hs hL hb := le_antisymm
    (p.property.2 _ hs hL _)
    (p.val.le_block_of_shared hs (H.width_nonneg _ hs)
      (fun I _ _ => Envelope.le_shared I htp p.property.1 hw hs) hL hb)

private theorem thermalizeFull (H : ColdPrice K) (hf : FullHeight H) (htp : H.tpUpper) :
    FullProductFormulaAt H := by
  intro X _ L T hT ht a harch s t ht0
  let C : FullSetting K := ⟨H, hf, s, t, ht0⟩
  obtain ⟨p, hp, hw⟩ := C.exists_wire_tight L hT ht a harch
  exact ⟨fun v => ⟨C.av v, upgradeFull htp (p v) (hw v), C.av_apply v,
    fun L' _ h' => Envelope.upper (p v).property.1 L' h'⟩, hp⟩

private lemma exists_local_fullPF (K : Subfield ℂ) [NumberField K] (hI : Complex.I ∈ K) :
    ∃ H : ColdPrice K, FullProductFormulaAt H := by
  obtain ⟨H, ho, htp⟩ := exists_archOnlyPerPlace K hI
  exact ⟨H, thermalizeFull H (archOnlyPerPlace_fullHeight ho) htp⟩

end ThermalizeFull

/-! ### Part 2A.5 · Global `MultiDecompPF` via Tower Limit on Algebraic Extension `A / ℚ` -/

/-- A single archimedean decomposition item over `(K, i : K →+* A)` for cold price `H`,
indexed by the infinite places `InfinitePlace K`. -/
private structure DecompItem {K A : Type} [Field K] [NumberField K] [Field A]
    (H : ColdPrice A) (i : K →+* A) where
  X : Type
  [finX : Fintype X]
  L : Layout Plane X
  S : Finset Plane
  hs : S.Nonempty
  hL : L.supp ⊆ S
  T : X → A
  ne : T ≠ 0
  int : ∀ x, IsIntegral ℤ (T x)
  I : InfinitePlace K → Type
  [finI : ∀ w, Fintype (I w)]
  [nonemptyI : ∀ w, Nonempty (I w)]
  U : ∀ w, I w → X → A
  hsum : ∀ w, T = ∑ k, U w k
  α : InfinitePlace K → ℝ
  hα : ∀ w, 0 ≤ α w
  B : InfinitePlace K → ℝ
  hB : ∀ (τ : A →+* ℂ) (k : I (.mk (τ.comp i))), U (.mk (τ.comp i)) k ≠ 0 →
    Real.log (∑ x, ‖τ (U (.mk (τ.comp i)) k x)‖) +
      α (.mk (τ.comp i)) * (H.real L (U (.mk (τ.comp i)) k) - H.real L T) ≤
      B (.mk (τ.comp i))

attribute [instance] DecompItem.finX DecompItem.finI DecompItem.nonemptyI

private def DecompItem.bound {K A : Type} [Field K] [NumberField K] [Field A]
    {H : ColdPrice A} {i : K →+* A} (r : DecompItem H i) (w : InfinitePlace K) : ℝ :=
  r.B w + Real.log (Fintype.card (r.I w)) +
    r.α w * (Flat.width r.S * Real.log (Fintype.card (r.I w)) + 1)

/-- Global product formula for finite lists (with multiplicities) of archimedean decomposition items
simultaneously. -/
private def MultiDecompPF {A : Type} [Field A] (H : ColdPrice A) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (i : K →+* A)
    (rs : List (DecompItem H i)) (V : Finset (FinPlace K)) {t : ℝ}, 0 < t →
    ∃ p : ∀ v, H.Sample i t v,
      ∑ v ∈ V, v.place.weight *
          (rs.map fun r => H.real r.L r.T - (p v).price.real r.L r.T).sum ≤
        t * (rs.map fun r => ∑ w : InfinitePlace K, (Place.inf w).weight * r.bound w).sum

section GlobalTower

private lemma weight_above_fin {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    (i : K →+* F) (v : FinPlace K) :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl

private lemma expect_infinite_place {K : Type} [Field K] [NumberField K]
    (f : InfinitePlace K → ℝ) :
    (𝔼 σ : K →+* ℂ, f (.mk σ)) = ∑ w : InfinitePlace K, (Place.inf w).weight * f w := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
    ← Finset.sum_fiberwise' _ InfinitePlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  exact mul_div_right_comm _ _ _

private lemma fullPF_query {F X : Type} [Field F] [NumberField F] [Finite X]
    {H : ColdPrice F} (h : FullProductFormulaAt H) (L : Layout Plane X) {T : X → F}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) (a : InfinitePlace F → ℝ)
    (harch : HasArchBound H L T a) {I : Type} [Fintype I]
    {v : I → FinPlace F} (hv : Function.Injective v) {t : ℝ} (ht : 0 < t) :
    ∃ P : ∀ j, H.Sample (.id F) t (v j),
      0 ≤ (∑ j, (v j).place.weight * ((P j).price.real L T - H.real L T)) +
        t * ∑ w : InfinitePlace F, (Place.inf w).weight * a w := by
  classical
  let s := Finset.univ.image v
  obtain ⟨P, hP⟩ := h L hn hi a harch s ht
  let e : I ≃ s := .ofBijective (fun j => ⟨v j, by simp [s]⟩) ⟨
    fun _ _ he => hv (congrArg Subtype.val he),
    by rintro ⟨_, hx⟩; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨j, rfl⟩⟩
  rw [← e.sum_comp] at hP
  exact ⟨fun j => P (e j), hP⟩

private lemma fullPF_to_ordinary {F : Type} [Field F] [NumberField F] {H : ColdPrice F}
    (h : FullProductFormulaAt H) : H.ProductFormulaAt (.id F) := by
  intro X _ L T hn hi s t ht
  exact h L hn hi (fun w => Real.log (archEu w T)) (hasArchBound_of_ne H L hn) s ht

/-- Tensor product of a finite list of `HasArchBound` items over a number field `F`, carrying exact
real-price additivity on any `FlexPrice` over `F`. -/
private structure TensorPack (F : Type) [Field F] [NumberField F] (H : ColdPrice F) where
  X : Type
  [finX : Finite X]
  L : Layout Plane X
  T : X → F
  ne : T ≠ 0
  int : ∀ x, IsIntegral ℤ (T x)
  a : InfinitePlace F → ℝ
  harch : HasArchBound H L T a

attribute [instance] TensorPack.finX

private def TensorPack.unit {F : Type} [Field F] [NumberField F] (H : ColdPrice F) :
    TensorPack F H :=
  ⟨Unit, .subsingle _ _, 1, one_ne_zero, fun _ => isIntegral_one, 0, hasArchBound_one H _⟩

private def TensorPack.mul {F : Type} [Field F] [NumberField F] {H : ColdPrice F}
    (p q : TensorPack F H) : TensorPack F H :=
  ⟨p.X × q.X, p.L.prod q.L, tmul p.T q.T, tmul_ne_zero p.ne q.ne,
    fun x => (p.int x.1).mul (q.int x.2), p.a + q.a,
    hasArchBound_tmul H p.ne q.ne p.harch q.harch⟩

private lemma TensorPack.real_mul {F : Type} [Field F] [NumberField F] {H : ColdPrice F}
    {v : AbsoluteValue F ℝ} (P : FlexPrice Plane v) (p q : TensorPack F H) :
    P.real (p.mul q).L (p.mul q).T = P.real p.L p.T + P.real q.L q.T :=
  P.real_tmul p.L q.L p.ne q.ne

private lemma TensorPack.real_unit {F : Type} [Field F] [NumberField F] {H : ColdPrice F}
    {v : AbsoluteValue F ℝ} (P : FlexPrice Plane v) :
    P.real (TensorPack.unit H).L (TensorPack.unit H).T = 0 := by
  rw [FlexPrice.real, TensorPack.unit]
  change (P.val (.subsingle _ _) (fun _ => 1)).unbotD 0 = 0
  rw [P.val_one]; rfl

private lemma list_pack {F : Type} [Field F] [NumberField F] (H : ColdPrice F)
    (ps : List (TensorPack F H)) :
    ∃ P : TensorPack F H,
      (∀ {v : AbsoluteValue F ℝ} (Q : FlexPrice Plane v),
        Q.real P.L P.T = (ps.map fun p => Q.real p.L p.T).sum) ∧
      (∀ w : InfinitePlace F, P.a w = (ps.map fun p => p.a w).sum) := by
  induction ps with
  | nil =>
    refine ⟨TensorPack.unit H, fun Q => ?_, fun w => by simp [TensorPack.unit]⟩
    simpa using TensorPack.real_unit (H := H) Q
  | cons p ps ih =>
    obtain ⟨Q, hQ, ha⟩ := ih
    refine ⟨p.mul Q, fun R => ?_, fun w => ?_⟩
    · rw [TensorPack.real_mul, hQ, List.map_cons, List.sum_cons]
    · simp only [TensorPack.mul, Pi.add_apply, List.map_cons, List.sum_cons, ha]

private lemma archEu_le_sum_norm {K X : Type} [Field K] [Fintype X]
    (τ : K →+* ℂ) (U : X → K) :
    archEu (.mk τ) U ≤ ∑ x, ‖τ (U x)‖ := by
  rw [archEu, finsum_eq_sum_of_fintype]
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have hmk : (InfinitePlace.mk τ) (U x) = ‖τ (U x)‖ := rfl
  rw [hmk, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun y => ‖τ (U y)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x))
    (norm_nonneg _)

private lemma mk_embedding_comp_eq {K F : Type} [Field K] [Field F] (eK : K →+* F)
    (τ : F →+* ℂ) :
    InfinitePlace.mk ((InfinitePlace.mk τ).embedding.comp eK) = InfinitePlace.mk (τ.comp eK) := by
  rcases InfinitePlace.embedding_mk_eq τ with h | h
  · rw [h]
  · ext x
    change ‖((InfinitePlace.mk τ).embedding (eK x))‖ = ‖τ (eK x)‖
    rw [h]
    exact Complex.norm_conj (τ (eK x))

section LocalTower

open IntermediateField

private structure TowerStage where
  field : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ field]
  mem : Complex.I ∈ field

attribute [local instance] TowerStage.fd

private instance : Nonempty TowerStage := by
  have := IntermediateField.adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  exact ⟨⟨ℚ⟮Complex.I⟯, IntermediateField.mem_adjoin_simple_self _ _⟩⟩

private instance : Preorder TowerStage := Preorder.lift TowerStage.field

private def TowerStage.enlarge (s : TowerStage) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    TowerStage :=
  ⟨s.field ⊔ E, (le_sup_left : s.field ≤ s.field ⊔ E) s.mem⟩

private instance : IsDirectedOrder TowerStage :=
  ⟨fun s t => ⟨s.enlarge t.field,
    (le_sup_left : s.field ≤ s.field ⊔ t.field),
    (le_sup_right : t.field ≤ s.field ⊔ t.field)⟩⟩

private instance (s : TowerStage) : NumberField s.field.toSubfield :=
  @NumberField.mk _ _ _ s.fd

private def towerProject {A : Type} [Field A] (σ : A →+* ℂ) (s : TowerStage) (x : A) :
    s.field.toSubfield :=
  if h : σ x ∈ s.field then ⟨σ x, h⟩ else 0

private def TowerGrows {A I : Type} [Field A] {F : I → Type} [∀ i, Field (F i)]
    (u : Ultrafilter I) (φ : ∀ i, A → F i) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A),
    ∀ᶠ i in u, ∃ e : K →+* F i, φ i ∘ j = e

private lemma towerGrows_project {A : Type} [Field A] (σ : A →+* ℂ) :
    TowerGrows (Ultrafilter.of atTop) (towerProject σ) := by
  intro K _ _ j
  let f := (σ.comp j).toRatAlgHom
  have := f.equivFieldRange.toLinearEquiv.finiteDimensional
  let s₀ := (Classical.arbitrary TowerStage).enlarge f.fieldRange
  filter_upwards [(eventually_ge_atTop s₀).filter_mono (Ultrafilter.of_le _)] with s hs
  have hr : f.fieldRange ≤ s₀.field := le_sup_right
  have h (x : K) : σ (j x) ∈ s.field :=
    (hr.trans hs) (show f x ∈ f.fieldRange from ⟨x, rfl⟩)
  exact ⟨(σ.comp j).codRestrict _ h, funext fun x => dite_eq_left (h x)⟩

private lemma in_nf {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] (x y : A) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* A) (a b : K),
      x = j a ∧ y = j b := by
  let K := IntermediateField.adjoin ℚ ({x, y} : Set A)
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  exact ⟨K, inferInstance, .mk, K.val.toRingHom,
    ⟨x, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    ⟨y, IntermediateField.subset_adjoin _ _ (by simp)⟩, rfl, rfl⟩

private lemma towerGrows_model {A I : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    {F : I → Type} [∀ i, Field (F i)] {u : Ultrafilter I} {φ : ∀ i, A → F i}
    (g : TowerGrows u φ) : Price.Model u φ := by
  have aux (x y : A) : ∀ᶠ i in u,
      φ i 0 = 0 ∧ φ i 1 = 1 ∧ φ i (x + y) = φ i x + φ i y ∧ φ i (x * y) = φ i x * φ i y := by
    obtain ⟨K, _, _, j, a, b, rfl, rfl⟩ := in_nf x y
    filter_upwards [g j] with i ⟨e, h⟩
    have h' (z : K) : φ i (j z) = e z := congrFun h z
    rw [← map_zero j, ← map_one j, ← map_add j, ← map_mul j]
    simp only [h']; simp
  exact ⟨(aux 0 0).mono fun _ => And.left, (aux 0 0).mono fun _ h => h.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.1, fun x y => (aux x y).mono fun _ h => h.2.2.2⟩

private lemma place_finite_range {K : Type} [Field K] [NumberField K] (x : K) :
    (Set.range (fun v : Place K => v.abv x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (Set.finite_singleton 0).subset (by rintro _ ⟨v, rfl⟩; simp)
  have hs := eventually_cofinite.mp (Place.eventually_one hx)
  apply ((hs.image (fun v => v.abv x)).insert 1).subset
  rintro _ ⟨v, rfl⟩
  exact (eq_or_ne (v.abv x) 1).imp id (fun h => ⟨v, h, rfl⟩)

private lemma towerGrows_stable {A I : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter I} {φ : ∀ i, A → F i} (g : TowerGrows u φ) (w : ∀ i, FinPlace (F i))
    (x : A) : ∃ b, ∀ᶠ i in u, (w i).abv (φ i x) = b := by
  obtain ⟨E, _, _, j, a, _, rfl, _⟩ := in_nf x 0
  let s := Set.range (fun v : Place E => v.abv a)
  have : Finite s := (place_finite_range a).to_subtype
  have h : ∀ᶠ i in u, ∃ b : s, (w i).abv (φ i (j a)) = b := by
    filter_upwards [g j] with i ⟨e, h⟩
    rw [show φ i (j a) = e a from congrFun h a, ← FinPlace.abv_comap]
    exact ⟨⟨_, Place.fin _, rfl⟩, rfl⟩
  obtain ⟨b, hb⟩ := frequently_exists.mp h.frequently
  exact ⟨b, Ultrafilter.frequently_iff_eventually.mp hb⟩

private abbrev TowerLocal {K : Type} [Field K] [NumberField K] (p : ColdPrice K) (t : ℝ) :=
  Σ w, p.Sample (.id K) t w

private lemma towerLocal_nonempty {K : Type} [Field K] [NumberField K] (p : ColdPrice K)
    (hp : p.ProductFormulaAt (.id K)) {t : ℝ} (ht : 0 < t) : Nonempty (TowerLocal p t) := by
  obtain ⟨w, h⟩ := Place.base_surjective (K := K) (some ⟨2, Nat.prime_two⟩)
  cases w with
  | inf => cases h
  | fin w => exact ⟨⟨w, (hp.sample_nonempty ht w).some⟩⟩

private lemma towerGrows_sample {A I K : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    [Field K] [NumberField K] {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter I} {φ : ∀ i, A → F i} (g : TowerGrows u φ)
    {p : ∀ i, ColdPrice (F i)} {H : ColdPrice A} {j : K →+* A} {t : ℝ}
    (hH : Price.Converges u φ (fun i => (p i).toFlexPrice) H.toFlexPrice)
    (P : ∀ i, TowerLocal (p i) t) {v : FinPlace K}
    (hv : ∀ᶠ i in u, ∀ x : K, (P i).2.av (φ i (j x)) = v.abv x ^ t) :
    ∃ Q : H.Sample j t v,
      Price.Converges u φ (fun i => (P i).2.price.toFlexPrice) Q.price.toFlexPrice := by
  have hm := towerGrows_model g
  obtain ⟨av, tr⟩ : ∃ av, Price.Tracks u φ (fun i => (P i).2.av) av := by
    apply hm.track_of_stable
    intro x
    obtain ⟨b, hb⟩ := towerGrows_stable g (fun i => (P i).1) x
    refine ⟨b ^ t, hb.mono fun i hi => ?_⟩
    exact ((P i).2.av_map _).trans (congrArg (· ^ t) hi)
  obtain ⟨Q, hQ⟩ := hm.price_limit tr fun i => (P i).2.price
  refine ⟨⟨av, Q, ?_, ?_⟩, hQ⟩
  · intro x
    obtain ⟨i, hi, h⟩ := (hv.and (tr (j x))).exists
    exact h.symm.trans (hi x)
  · intro X _ L T h
    refine le_of_tendsto_of_tendsto (hQ L T) (hH L T) ?_
    filter_upwards [tr.all T] with i hi
    exact (P i).2.upper L fun x => (hi x).le.trans (h x)

end LocalTower

private lemma fullPF_from_subfield {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Finite X] {H : ColdPrice F} (h : FullProductFormulaAt H) (eK : K →+* F)
    (L : Layout Plane X) {T : X → F} (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (a : InfinitePlace F → ℝ) (harch : HasArchBound H L T a)
    (V : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t) :
    ∃ P : V → TowerLocal H t,
      (∀ v : V, ∀ x : K, (P v).2.av (eK x) = v.val.abv x ^ t) ∧
      ∑ v : V, v.val.place.weight * (H.real L T - (P v).2.price.real L T) ≤
        t * ∑ w : InfinitePlace F, (Place.inf w).weight * a w := by
  classical
  have hinj : Function.Injective (fun z : (Σ v : V, FinPlace.Above eK v) => z.2.val) := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ (hw : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property, ← w'.property, hw])
    subst v'; cases Subtype.ext hw; rfl
  obtain ⟨Ps, hPs⟩ := fullPF_query h L hn hi a harch hinj ht
  rw [Fintype.sum_sigma] at hPs
  choose wbest hwbest using fun v : V =>
    Finite.exists_max (fun w : FinPlace.Above eK v => (Ps ⟨v, w⟩).price.real L T)
  refine ⟨fun v => ⟨(wbest v).val, Ps ⟨v, wbest v⟩⟩, fun v x => ?_, ?_⟩
  · refine ((Ps ⟨v, wbest v⟩).av_map _).trans ?_
    change (wbest v).val.abv (eK x) ^ t = _
    rw [← FinPlace.abv_comap, (wbest v).property]
  · rw [← sub_nonneg, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    refine hPs.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
    rw [← mul_neg, neg_sub, ← weight_above_fin eK v, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (sub_le_sub (hwbest v z) le_rfl) z.val.place.weight_pos.le

private lemma list_sum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma sum_list_sum_comm {α β : Type*} (s : Finset α) (l : List β) (f : α → β → ℝ) :
    ∑ a ∈ s, (l.map fun b => f a b).sum = (l.map fun b => ∑ a ∈ s, f a b).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma tendsto_list_sum {α β : Type*} {l : Filter α} (L : List β)
    (f : β → α → ℝ) (c : β → ℝ) (h : ∀ b ∈ L, Tendsto (f b) l (𝓝 (c b))) :
    Tendsto (fun a => (L.map fun b => f b a).sum) l (𝓝 ((L.map c).sum)) := by
  induction L with
  | nil => simpa using tendsto_const_nhds
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h b List.mem_cons_self).add (ih fun b' hb' => h b' (List.mem_cons_of_mem b hb'))

private lemma list_mul_sum (c : ℝ) (l : List ℝ) :
    c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [mul_add, ih]

private lemma stage_multiDecompPF {K E F A : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field F] [NumberField F]
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    {H : ColdPrice A} {i : K →+* A} (jKE : K →+* E) (kEA : E →+* A) (hcomp : kEA.comp jKE = i)
    (e : E →+* F) (φ : A → F) (he_apply : ∀ y : E, φ (kEA y) = e y)
    {pF : ColdPrice F} (hpF : FullProductFormulaAt pF)
    (rs : List (DecompItem H i))
    (hT_pull : ∀ r ∈ rs.toFinset, ∃ T_E : r.X → E, ∀ x, kEA (T_E x) = r.T x)
    (hU_pull : ∀ r ∈ rs.toFinset, ∀ (w : InfinitePlace K) (k : r.I w),
      ∃ U_E : r.X → E, ∀ x, kEA (U_E x) = r.U w k x)
    (err : ℝ)
    (herr_T : ∀ r ∈ rs.toFinset, |pF.real r.L (φ ∘ r.T) - H.real r.L r.T| ≤ err)
    (herr_U : ∀ r ∈ rs.toFinset, ∀ (w : InfinitePlace K) (k : r.I w),
      |pF.real r.L (φ ∘ r.U w k) - H.real r.L (r.U w k)| ≤ err)
    (V : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t) :
    ∃ P : V → TowerLocal pF t,
      (∀ v : V, ∀ x : K, (P v).2.av (φ (i x)) = v.val.abv x ^ t) ∧
      ∑ v : V, v.val.place.weight *
        (rs.map fun r => pF.real r.L (φ ∘ r.T) - (P v).2.price.real r.L (φ ∘ r.T)).sum ≤
        t * (rs.map fun r => ∑ w : InfinitePlace K,
          (Place.inf w).weight * (r.bound w + r.α w * (2 * err))).sum := by
  classical
  let eK : K →+* F := e.comp jKE
  have heK (x : K) : φ (i x) = eK x := by rw [← hcomp]; exact he_apply (jKE x)
  have mkPack : ∀ r ∈ rs.toFinset,
      ∃ pk : TensorPack F pF,
        (∀ {v : AbsoluteValue F ℝ} (Q : FlexPrice Plane v),
          Q.real pk.L pk.T = Q.real r.L (φ ∘ r.T)) ∧
        (∀ w : InfinitePlace F,
          pk.a w = r.bound (.mk (w.embedding.comp eK)) +
            r.α (.mk (w.embedding.comp eK)) * (2 * err)) := by
    intro r hr
    obtain ⟨TE, hTE⟩ := hT_pull r hr
    choose UE hUE using fun w k => hU_pull r hr w k
    let Tr : r.X → F := φ ∘ r.T
    have hTr_eq : Tr = e ∘ TE := funext fun x => by
      change φ (r.T x) = e (TE x); rw [← hTE x, he_apply]
    have hTr_ne : Tr ≠ 0 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.mp r.ne
      refine Function.ne_iff.mpr ⟨x, ?_⟩
      rw [hTr_eq, Function.comp_apply]
      exact (map_ne_zero e).mpr fun h0 => hx (by rw [← hTE x, h0, map_zero]; rfl)
    have hTr_int : ∀ x, IsIntegral ℤ (Tr x) := fun x => by
      rw [hTr_eq, Function.comp_apply]
      have hiE : IsIntegral ℤ (TE x) :=
        (isIntegral_algHom_iff kEA.toIntAlgHom kEA.injective).mp
          (show IsIntegral ℤ (kEA (TE x)) by rw [hTE x]; exact r.int x)
      exact hiE.map e.toIntAlgHom
    let Ur (w : InfinitePlace F) (k : r.I (.mk (w.embedding.comp eK))) : r.X → F :=
      φ ∘ r.U (.mk (w.embedding.comp eK)) k
    have hUr_eq (w : InfinitePlace F) (k : r.I (.mk (w.embedding.comp eK))) :
        Ur w k = e ∘ UE (.mk (w.embedding.comp eK)) k := funext fun x => by
      change φ (r.U _ k x) = e (UE _ k x); rw [← hUE _ k x, he_apply]
    have hTr_sum (w : InfinitePlace F) : Tr = ∑ k, Ur w k := by
      funext x
      rw [Finset.sum_apply, hTr_eq, Function.comp_apply]
      have hsum_E : TE x = ∑ k, UE (.mk (w.embedding.comp eK)) k x := by
        apply kEA.injective
        rw [map_sum, hTE x]
        have hx : r.T x = ∑ k, r.U (.mk (w.embedding.comp eK)) k x := by
          rw [r.hsum (.mk (w.embedding.comp eK)), Finset.sum_apply]
        rw [hx]
        exact Finset.sum_congr rfl fun k _ => (hUE _ k x).symm
      rw [hsum_E, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hUr_eq]; rfl
    have hB_stage (w : InfinitePlace F) (k : r.I (.mk (w.embedding.comp eK))) (hk : Ur w k ≠ 0) :
        Real.log (archEu w (Ur w k)) +
          r.α (.mk (w.embedding.comp eK)) * (pF.real r.L (Ur w k) - pF.real r.L Tr) ≤
          r.B (.mk (w.embedding.comp eK)) + r.α (.mk (w.embedding.comp eK)) * (2 * err) := by
      obtain ⟨τ, hτ⟩ := Emb.exists_comp_eq kEA (w.embedding.comp e)
      have hτi : InfinitePlace.mk (τ.comp i) = .mk (w.embedding.comp eK) := by
        congr 1; rw [← hcomp, ← RingHom.comp_assoc, hτ]; rfl
      have hcast_U : ∀ (w₁ w₂ : InfinitePlace K) (heq : w₁ = w₂) (k₂ : r.I w₂),
          r.U w₁ (cast (congrArg r.I heq.symm) k₂) = r.U w₂ k₂ := by
        rintro _ _ rfl _; rfl
      let k' : r.I (.mk (τ.comp i)) := cast (congrArg r.I hτi.symm) k
      have hU_eq_cast : r.U (.mk (τ.comp i)) k' = r.U (.mk (w.embedding.comp eK)) k :=
        hcast_U _ _ hτi k
      have hkA : r.U (.mk (τ.comp i)) k' ≠ 0 := by
        intro h0
        apply hk
        funext x
        rw [hUr_eq, Function.comp_apply]
        have hux : r.U (.mk (w.embedding.comp eK)) k x = 0 := by
          rw [← hU_eq_cast]; exact congrFun h0 x
        have hE0 : UE (.mk (w.embedding.comp eK)) k x = 0 :=
          kEA.injective (by rw [hUE, hux, map_zero])
        rw [hE0, map_zero]; rfl
      have harch_le : archEu w (Ur w k) ≤ ∑ x, ‖τ (r.U (.mk (w.embedding.comp eK)) k x)‖ := by
        have hmk : archEu w (Ur w k) = archEu (.mk w.embedding) (Ur w k) := by rw [w.mk_embedding]
        rw [hmk]
        refine (archEu_le_sum_norm w.embedding (Ur w k)).trans_eq ?_
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hUr_eq, Function.comp_apply, ← hUE _ k x]
        have h1 : w.embedding (e (UE (.mk (w.embedding.comp eK)) k x)) =
            τ (kEA (UE (.mk (w.embedding.comp eK)) k x)) :=
          (congrFun (congrArg DFunLike.coe hτ) (UE (.mk (w.embedding.comp eK)) k x)).symm
        rw [h1]
      have hlog_le : Real.log (archEu w (Ur w k)) ≤
          Real.log (∑ x, ‖τ (r.U (.mk (w.embedding.comp eK)) k x)‖) :=
        Real.log_le_log (archEu_pos w hk) harch_le
      have hBτ := r.hB τ k' hkA
      rw [hU_eq_cast, hτi] at hBτ
      have hdiff_U : pF.real r.L (Ur w k) - H.real r.L (r.U (.mk (w.embedding.comp eK)) k) ≤ err :=
        (le_abs_self _).trans (herr_U r hr _ k)
      have hdiff_T : H.real r.L r.T - pF.real r.L Tr ≤ err := by
        linarith only [neg_le_of_abs_le (herr_T r hr)]
      have hmul := mul_le_mul_of_nonneg_left
        (show pF.real r.L (Ur w k) - pF.real r.L Tr ≤
          (H.real r.L (r.U (.mk (w.embedding.comp eK)) k) - H.real r.L r.T) + 2 * err by
          linarith only [hdiff_U, hdiff_T])
        (r.hα (.mk (w.embedding.comp eK)))
      linarith only [hlog_le, hBτ, hmul]
    have harch := hasArchBound_of_decomp pF r.L r.hs r.hL Ur hTr_sum
      (fun w => r.α (.mk (w.embedding.comp eK))) (fun w => r.hα _)
      (fun w => r.B (.mk (w.embedding.comp eK)) + r.α (.mk (w.embedding.comp eK)) * (2 * err))
      hB_stage
    refine ⟨⟨r.X, r.L, Tr, hTr_ne, hTr_int, _, harch⟩, fun Q => rfl, fun w => ?_⟩
    dsimp only [DecompItem.bound]; ring
  choose pk hpk_real hpk_a using mkPack
  let pks : List (TensorPack F pF) := rs.attach.map fun ⟨r, hr⟩ => pk r (List.mem_toFinset.mpr hr)
  obtain ⟨Ptot, hPtot_real, hPtot_a⟩ := list_pack pF pks
  obtain ⟨Psub, hPsub_av, hPsub_le⟩ :=
    fullPF_from_subfield hpF eK Ptot.L Ptot.ne Ptot.int Ptot.a Ptot.harch V ht
  refine ⟨Psub, fun v x => by rw [heK x]; exact hPsub_av v x, ?_⟩
  have hreal_sum : ∀ {v0 : AbsoluteValue F ℝ} (Q : FlexPrice Plane v0),
      Q.real Ptot.L Ptot.T = (rs.map fun r => Q.real r.L (φ ∘ r.T)).sum := by
    intro v0 Q
    rw [hPtot_real Q]
    dsimp only [pks]
    rw [List.map_map]
    have hmap : List.map ((fun p => Q.real p.L p.T) ∘
        fun x : { x // x ∈ rs } => pk x.val (List.mem_toFinset.mpr x.property)) rs.attach =
        rs.map (fun r => Q.real r.L (φ ∘ r.T)) := by
      rw [← List.attach_map_val (l := rs) (f := fun r => Q.real r.L (φ ∘ r.T))]
      refine List.map_congr_left fun x _ => ?_
      exact hpk_real x.val (List.mem_toFinset.mpr x.property) Q
    rw [hmap]
  have hinf_sum : ∑ w : InfinitePlace F, (Place.inf w).weight * Ptot.a w =
      (rs.map fun r => ∑ w : InfinitePlace K,
        (Place.inf w).weight * (r.bound w + r.α w * (2 * err))).sum := by
    have ha_w (w : InfinitePlace F) :
        Ptot.a w = (rs.map fun r =>
          r.bound (.mk (w.embedding.comp eK)) + r.α (.mk (w.embedding.comp eK)) * (2 * err)).sum := by
      rw [hPtot_a w]
      dsimp only [pks]
      rw [List.map_map]
      have hmap : List.map ((fun p => p.a w) ∘
          fun x : { x // x ∈ rs } => pk x.val (List.mem_toFinset.mpr x.property)) rs.attach =
          rs.map (fun r => r.bound (.mk (w.embedding.comp eK)) +
            r.α (.mk (w.embedding.comp eK)) * (2 * err)) := by
        rw [← List.attach_map_val (l := rs) (f := fun r => r.bound (.mk (w.embedding.comp eK)) +
            r.α (.mk (w.embedding.comp eK)) * (2 * err))]
        refine List.map_congr_left fun x _ => ?_
        exact hpk_a x.val (List.mem_toFinset.mpr x.property) w
      rw [hmap]
    have hmul_sum (w : InfinitePlace F) :
        (Place.inf w).weight * Ptot.a w = (rs.map fun r =>
          (Place.inf w).weight * (r.bound (.mk (w.embedding.comp eK)) +
            r.α (.mk (w.embedding.comp eK)) * (2 * err))).sum := by
      rw [ha_w w, list_mul_sum, List.map_map]; rfl
    simp_rw [hmul_sum]
    rw [sum_list_sum_comm]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    rw [← expect_infinite_place (fun w : InfinitePlace F =>
        r.bound (.mk (w.embedding.comp eK)) + r.α (.mk (w.embedding.comp eK)) * (2 * err)),
      ← expect_infinite_place (fun w : InfinitePlace K => r.bound w + r.α w * (2 * err))]
    have hrep : (fun τ : F →+* ℂ =>
        r.bound (.mk ((InfinitePlace.mk τ).embedding.comp eK)) +
          r.α (.mk ((InfinitePlace.mk τ).embedding.comp eK)) * (2 * err)) =
        fun τ => r.bound (.mk (τ.comp eK)) + r.α (.mk (τ.comp eK)) * (2 * err) := by
      funext τ; rw [mk_embedding_comp_eq eK τ]
    rw [hrep]
    exact Emb.expect_comp eK (fun σ => r.bound (.mk σ) + r.α (.mk σ) * (2 * err))
  rw [hinf_sum] at hPsub_le
  refine (le_of_eq ?_).trans hPsub_le
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [hreal_sum pF.toFlexPrice, hreal_sum (Psub v).2.price.toFlexPrice, list_sum_sub]

/-- Existence of a global `ColdPrice A` satisfying `MultiDecompPF` (and in particular ordinary
`ProductFormula`) on any algebraic extension `A` of `ℚ`. -/
private theorem exists_global_multiDecompPF (A : Type)
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ H : ColdPrice A, MultiDecompPF H := by
  classical
  let σA : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let u : Ultrafilter TowerStage := Ultrafilter.of atTop
  let g : TowerGrows u (towerProject σA.toRingHom) := towerGrows_project σA.toRingHom
  have gm : Price.Model (u : Filter TowerStage) (towerProject σA.toRingHom) := towerGrows_model g
  choose p hp using fun s : TowerStage => exists_local_fullPF s.field.toSubfield s.mem
  obtain ⟨H, hH⟩ := gm.cold_limit p
  have hH_pf : H.ProductFormula := by
    intro K _ _ j X _ L T hn hi s t ht
    have stage_ord : ∀ᶠ st in u, ∃ P : s → TowerLocal (p st) t,
        (∀ v : s, ∀ x, (P v).2.av ((towerProject σA.toRingHom st ∘ j) x) = v.val.abv x ^ t) ∧
        0 ≤ (∑ v : s, v.val.place.weight *
          ((P v).2.price.real L (towerProject σA.toRingHom st ∘ j ∘ T) -
            (p st).real L (towerProject σA.toRingHom st ∘ j ∘ T))) + t * Price.arch T := by
      filter_upwards [g j] with st ⟨e, he⟩
      rw [← Function.comp_assoc, he]
      exact ColdPrice.ProductFormulaAt.from_subfield (fullPF_to_ordinary (hp st)) e L hn hi s ht
    obtain ⟨B, hB, h⟩ := eventually_iff_exists_mem.mp stage_ord
    have : ∀ st, Nonempty (TowerLocal (p st) t) :=
      fun st => towerLocal_nonempty (p st) (fullPF_to_ordinary (hp st)) ht
    choose! P hP using h
    choose Q hQ using fun v : s =>
      towerGrows_sample g hH (fun st => P st v) (v := v.val) (j := j)
        (mem_of_superset hB fun st hst => (hP st hst).1 v)
    exact ⟨Q, ge_of_tendsto ((tendsto_finsetSum _ fun v _ =>
      ((Converges.real (hQ v) gm L _).sub (hH.real gm L _)).const_mul _).add_const _)
      (mem_of_superset hB fun st hst => (hP st hst).2)⟩
  refine ⟨H, ?_⟩
  intro K _ _ i rs V t ht
  let coeffs : Set A :=
    ⋃ r ∈ rs.toFinset, (Set.range r.T ∪ ⋃ (w : InfinitePlace K) (k : r.I w), Set.range (r.U w k))
  have hcoeffs_fin : coeffs.Finite :=
    rs.toFinset.finite_toSet.biUnion fun r _ =>
      (Set.finite_range r.T).union
        (Set.finite_iUnion fun w => Set.finite_iUnion fun k => Set.finite_range (r.U w k))
  let := i.toAlgebra
  let E := IntermediateField.adjoin K coeffs
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun y _ => (Algebra.IsIntegral.isIntegral (R := ℚ) y).tower_top)
  have : NumberField E := NumberField.of_module_finite K E
  let jKE : K →+* E := algebraMap K E
  let kEA : E →+* A := E.val.toRingHom
  have hT_pull : ∀ r ∈ rs.toFinset, ∃ T_E : r.X → E, ∀ x, kEA (T_E x) = r.T x := fun r hr =>
    ⟨fun x => ⟨r.T x, IntermediateField.subset_adjoin K coeffs (Set.mem_biUnion hr (Or.inl ⟨x, rfl⟩))⟩,
      fun _ => rfl⟩
  have hU_pull : ∀ r ∈ rs.toFinset, ∀ (w : InfinitePlace K) (k : r.I w),
      ∃ U_E : r.X → E, ∀ x, kEA (U_E x) = r.U w k x := fun r hr w k =>
    ⟨fun x => ⟨r.U w k x, IntermediateField.subset_adjoin K coeffs
        (Set.mem_biUnion hr (Or.inr (Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨k, ⟨x, rfl⟩⟩⟩)))⟩,
      fun _ => rfl⟩
  let err (s : TowerStage) : ℝ :=
    ∑ r ∈ rs.toFinset, (|((p s).real r.L (towerProject σA.toRingHom s ∘ r.T)) - H.real r.L r.T| +
      ∑ w : InfinitePlace K, ∑ k : r.I w,
        |((p s).real r.L (towerProject σA.toRingHom s ∘ r.U w k)) - H.real r.L (r.U w k)|)
  have herr_tendsto : Tendsto err u (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ r ∈ rs.toFinset,
        ((0 : ℝ) + ∑ _w : InfinitePlace K, ∑ _k : r.I _w, (0 : ℝ)) := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun r _ => Tendsto.add ?_ (tendsto_finsetSum _ fun w _ =>
      tendsto_finsetSum _ fun k _ => ?_)
    · simpa using ((hH.real gm r.L r.T).sub (tendsto_const_nhds (x := H.real r.L r.T))).abs
    · simpa using ((hH.real gm r.L (r.U w k)).sub (tendsto_const_nhds (x := H.real r.L (r.U w k)))).abs
  have herr_T (s : TowerStage) (r : DecompItem H i) (hr : r ∈ rs.toFinset) :
      |(p s).real r.L (towerProject σA.toRingHom s ∘ r.T) - H.real r.L r.T| ≤ err s := by
    have hle : |(p s).real r.L (towerProject σA.toRingHom s ∘ r.T) - H.real r.L r.T| ≤
        |(p s).real r.L (towerProject σA.toRingHom s ∘ r.T) - H.real r.L r.T| +
        ∑ w : InfinitePlace K, ∑ k : r.I w,
          |(p s).real r.L (towerProject σA.toRingHom s ∘ r.U w k) - H.real r.L (r.U w k)| :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact hle.trans (Finset.single_le_sum (f := fun r' : DecompItem H i =>
      |(p s).real r'.L (towerProject σA.toRingHom s ∘ r'.T) - H.real r'.L r'.T| +
        ∑ w : InfinitePlace K, ∑ k : r'.I w,
          |(p s).real r'.L (towerProject σA.toRingHom s ∘ r'.U w k) - H.real r'.L (r'.U w k)|)
      (fun _ _ => add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)) hr)
  have herr_U (s : TowerStage) (r : DecompItem H i) (hr : r ∈ rs.toFinset)
      (w : InfinitePlace K) (k : r.I w) :
      |(p s).real r.L (towerProject σA.toRingHom s ∘ r.U w k) - H.real r.L (r.U w k)| ≤ err s := by
    have h1 : |(p s).real r.L (towerProject σA.toRingHom s ∘ r.U w k) - H.real r.L (r.U w k)| ≤
        ∑ k' : r.I w,
          |(p s).real r.L (towerProject σA.toRingHom s ∘ r.U w k') - H.real r.L (r.U w k')| :=
      Finset.single_le_sum (f := fun k' : r.I w =>
        |(p s).real r.L (towerProject σA.toRingHom s ∘ r.U w k') - H.real r.L (r.U w k')|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ k' : r.I w,
          |(p s).real r.L (towerProject σA.toRingHom s ∘ r.U w k') - H.real r.L (r.U w k')| ≤
        ∑ w' : InfinitePlace K, ∑ k' : r.I w',
          |(p s).real r.L (towerProject σA.toRingHom s ∘ r.U w' k') - H.real r.L (r.U w' k')| :=
      Finset.single_le_sum (f := fun w' : InfinitePlace K =>
        ∑ k' : r.I w',
          |(p s).real r.L (towerProject σA.toRingHom s ∘ r.U w' k') - H.real r.L (r.U w' k')|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ w)
    have h3 : ∑ w' : InfinitePlace K, ∑ k' : r.I w',
          |(p s).real r.L (towerProject σA.toRingHom s ∘ r.U w' k') - H.real r.L (r.U w' k')| ≤
        |(p s).real r.L (towerProject σA.toRingHom s ∘ r.T) - H.real r.L r.T| +
        ∑ w' : InfinitePlace K, ∑ k' : r.I w',
          |(p s).real r.L (towerProject σA.toRingHom s ∘ r.U w' k') - H.real r.L (r.U w' k')| :=
      le_add_of_nonneg_left (abs_nonneg _)
    have h4 := Finset.single_le_sum (f := fun r' : DecompItem H i =>
      |(p s).real r'.L (towerProject σA.toRingHom s ∘ r'.T) - H.real r'.L r'.T| +
        ∑ w' : InfinitePlace K, ∑ k' : r'.I w',
          |(p s).real r'.L (towerProject σA.toRingHom s ∘ r'.U w' k') - H.real r'.L (r'.U w' k')|)
      (fun _ _ => add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)) hr
    exact h1.trans (h2.trans (h3.trans h4))
  have stage : ∀ᶠ s in u,
      ∃ P : V → TowerLocal (p s) t,
        (∀ v : V, ∀ x : K, (P v).2.av (towerProject σA.toRingHom s (i x)) = v.val.abv x ^ t) ∧
        ∑ v : V, v.val.place.weight *
          (rs.map fun r => (p s).real r.L (towerProject σA.toRingHom s ∘ r.T) -
            (P v).2.price.real r.L (towerProject σA.toRingHom s ∘ r.T)).sum ≤
          t * (rs.map fun r => ∑ w : InfinitePlace K,
            (Place.inf w).weight * (r.bound w + r.α w * (2 * err s))).sum := by
    filter_upwards [g kEA] with s ⟨e, he⟩
    exact stage_multiDecompPF jKE kEA rfl e (towerProject σA.toRingHom s) (fun y => congrFun he y)
      (hp s) rs hT_pull hU_pull (err s) (herr_T s) (herr_U s) V ht
  obtain ⟨B, hB, h⟩ := eventually_iff_exists_mem.mp stage
  have : ∀ s, Nonempty (TowerLocal (p s) t) :=
    fun s => towerLocal_nonempty (p s) (fullPF_to_ordinary (hp s)) ht
  choose! P hP using h
  choose Q hQ using fun v : V =>
    towerGrows_sample g hH (fun s => P s v) (v := v.val) (j := i)
      (mem_of_superset hB fun s hs => (hP s hs).1 v)
  let p_all (v : FinPlace K) : H.Sample i t v :=
    if hv : v ∈ V then Q ⟨v, hv⟩ else (ColdPrice.ProductFormulaAt.sample_nonempty (hH_pf i) ht v).some
  refine ⟨p_all, ?_⟩
  have hlhs_tend : Tendsto (fun s => ∑ v : V, v.val.place.weight *
      (rs.map fun r => (p s).real r.L (towerProject σA.toRingHom s ∘ r.T) -
        (P s v).2.price.real r.L (towerProject σA.toRingHom s ∘ r.T)).sum)
      u
      (𝓝 (∑ v : V, v.val.place.weight *
        (rs.map fun r => H.real r.L r.T - (Q v).price.real r.L r.T).sum)) :=
    tendsto_finsetSum _ fun v _ =>
      (tendsto_list_sum rs _ _ fun r _ =>
        (hH.real gm r.L r.T).sub (Converges.real (hQ v) gm r.L r.T)).const_mul _
  have hrhs_tend : Tendsto (fun s => t * (rs.map fun r => ∑ w : InfinitePlace K,
      (Place.inf w).weight * (r.bound w + r.α w * (2 * err s))).sum)
      u
      (𝓝 (t * (rs.map fun r => ∑ w : InfinitePlace K, (Place.inf w).weight * r.bound w).sum)) := by
    refine Tendsto.const_mul t (tendsto_list_sum rs _ _ fun r _ => tendsto_finsetSum _ fun w _ => ?_)
    have h0 : Tendsto (fun s => r.bound w + r.α w * (2 * err s)) u
        (𝓝 (r.bound w + r.α w * (2 * 0))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (herr_tendsto.const_mul 2))
    simpa only [mul_zero, add_zero] using h0.const_mul (Place.inf w).weight
  have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    (mem_of_superset hB fun s hs => (hP s hs).2)
  rw [← Finset.sum_attach V]
  refine (le_of_eq ?_).trans hlim
  refine Finset.sum_congr rfl fun v _ => ?_
  have hpv : p_all v.val = Q v := dite_eq_left v.property
  rw [hpv]

end GlobalTower

/-! ### Part 2B.1 · `CorePlus S` (Simultaneous `Gauss.Core S` + `pf_decomp`) -/

section CorePlusSection

/-- Strengthened `Gauss.Core S` that additionally satisfies the archimedean-decomposition product
formula for arbitrary (possibly non-integral) decompositions `T = ∑ k, U w k` at each infinite
place `w`. -/
structure CorePlus {K A : Type} [Field K] [NumberField K] [Field A]
    {i : K →+* A} (S : Gauss.System i) : Prop where
  core : Gauss.Core S
  pf_decomp {X : Type} [Fintype X] (L : Layout Plane X) {S₀ : Finset Plane}
      (hs : S₀.Nonempty) (hL : L.supp ⊆ S₀)
      {T : X → A} (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
      {I : InfinitePlace K → Type} [∀ w, Fintype (I w)] [∀ w, Nonempty (I w)]
      (U : ∀ w, I w → X → A) (hsum : ∀ w, T = ∑ k, U w k)
      (α : InfinitePlace K → ℝ) (hα : ∀ w, 0 ≤ α w) (B : InfinitePlace K → ℝ)
      (hB : ∀ (τ : A →+* ℂ) (k : I (.mk (τ.comp i))), U (.mk (τ.comp i)) k ≠ 0 →
        Real.log (∑ x, ‖τ (U (.mk (τ.comp i)) k x)‖) +
          α (.mk (τ.comp i)) *
            (S.cold.price.real L (S.arena.emb ∘ U (.mk (τ.comp i)) k) -
              S.cold.price.real L (S.arena.emb ∘ T)) ≤ B (.mk (τ.comp i)))
      (V : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t) :
      ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
        S.cold.price.real L (S.arena.emb ∘ T) - (S.lab s).price.real L (S.arena.emb ∘ T)) ≤
        t * ∑ w : InfinitePlace K, (Place.inf w).weight *
          (B w + Real.log (Fintype.card (I w)) +
            α w * (Flat.width S₀ * Real.log (Fintype.card (I w)) + 1))

section BuildCorePlus

variable {A B K : Type} [Field A] [Field B] [Field K] [NumberField K]
  {H : ColdPrice A} {a : Gauss.Arena A B} {i : K →+* A}

private def boxLoss (b : Gauss.Box H a) (r : DecompItem H i) (s : b.Ω) : ℝ :=
  H.real r.L r.T - (b.lab s).price.real r.L (a.emb ∘ r.T)

private lemma boxLoss_nonneg (b : Gauss.Box H a) (r : DecompItem H i) (s : b.Ω) :
    0 ≤ boxLoss b r s :=
  sub_nonneg.mpr (b.upper s r.L r.int)

private lemma continuous_boxLoss (b : Gauss.Box H a) (r : DecompItem H i) :
    Continuous (boxLoss b r) :=
  continuous_const.sub (b.continuous_price _ _)

private def listCharge (t : ℝ) (b : FinPlace K → Gauss.Box H a)
    (rs : List (DecompItem H i)) (V : Finset (FinPlace K)) (s : ∀ v, (b v).Ω) : ℝ :=
  (rs.map fun r => t * ∑ w : InfinitePlace K, (Place.inf w).weight * r.bound w -
    ∑ v ∈ V, v.place.weight * boxLoss (b v) r (s v)).sum

private lemma listCharge_append (t : ℝ) (b : FinPlace K → Gauss.Box H a)
    (rs qs : List (DecompItem H i)) (V : Finset (FinPlace K)) (s : ∀ v, (b v).Ω) :
    listCharge t b (rs ++ qs) V s = listCharge t b rs V s + listCharge t b qs V s := by
  simp [listCharge, List.map_append, List.sum_append]

private lemma listCharge_mono (t : ℝ) (b : FinPlace K → Gauss.Box H a)
    (rs : List (DecompItem H i)) {V W : Finset (FinPlace K)} (h : V ⊆ W)
    (s : ∀ v, (b v).Ω) :
    listCharge t b rs W s ≤ listCharge t b rs V s := by
  induction rs with
  | nil => simp [listCharge]
  | cons r rs ih =>
    simp only [listCharge, List.map_cons, List.sum_cons] at ih ⊢
    refine add_le_add ?_ ih
    exact sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg h
      fun v _ _ => mul_nonneg v.place.weight_pos.le (boxLoss_nonneg (b v) r (s v))) _

private lemma listCharge_witness (pf : MultiDecompPF H) {t : ℝ} (ht : 0 < t)
    (b : FinPlace K → Gauss.Box H a) (hb : ∀ v, (b v).Covers i v t)
    (rs : List (DecompItem H i)) (V : Finset (FinPlace K)) :
    ∃ s, 0 ≤ listCharge t b rs V s := by
  obtain ⟨p, hp⟩ := pf i rs V ht
  choose s _ hs using fun v => hb v (p v)
  refine ⟨s, ?_⟩
  have hcharge : listCharge t b rs V s =
      t * (rs.map fun r => ∑ w : InfinitePlace K, (Place.inf w).weight * r.bound w).sum -
        ∑ v ∈ V, v.place.weight *
          (rs.map fun r => H.real r.L r.T - (p v).price.real r.L r.T).sum := by
    unfold listCharge
    rw [list_sum_sub, ← sum_list_sum_comm]
    congr 1
    · rw [list_mul_sum, List.map_map]; rfl
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [list_mul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp_apply, boxLoss, hs v]
  rw [hcharge, sub_nonneg]
  exact hp

private def PFDecompMean (i : K →+* A) (t : ℝ) (b : FinPlace K → Gauss.Box H a)
    (M : ∀ v, Mean (b v).Ω) : Prop :=
  ∀ (r : DecompItem H i) (V : Finset (FinPlace K)),
    ∑ v ∈ V, v.place.weight * M v (boxLoss (b v) r) ≤
      t * ∑ w : InfinitePlace K, (Place.inf w).weight * r.bound w

private lemma pf_decomp_mean (pf : MultiDecompPF H) {t : ℝ} (ht : 0 < t)
    (b : FinPlace K → Gauss.Box H a) (hb : ∀ v, (b v).Covers i v t) :
    ∃ M : ∀ v, Mean (b v).Ω, (∀ v, (M v).Regular) ∧ PFDecompMean i t b M := by
  classical
  let S := {f | ∃ (rs : List (DecompItem H i)) (V : Finset (FinPlace K)), f = listCharge t b rs V}
  have hz : 0 ∈ S := ⟨[], ∅, funext fun s => by simp [listCharge]⟩
  have ha : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ s, h s ≤ f s + g s := by
    rintro _ ⟨rs, V, rfl⟩ _ ⟨qs, W, rfl⟩
    exact ⟨_, ⟨rs ++ qs, V ∪ W, rfl⟩, fun s => (listCharge_append ..).le.trans
      (add_le_add (listCharge_mono _ _ _ Finset.subset_union_left _)
        (listCharge_mono _ _ _ Finset.subset_union_right _))⟩
  have hw : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ s, 0 ≤ f s + ε := by
    rintro _ ⟨rs, V, rfl⟩ ε hε
    exact (listCharge_witness pf ht b hb rs V).imp fun _ h => add_nonneg h hε.le
  have hc : ∀ f ∈ S, Mean.Bdd f := by
    rintro _ ⟨rs, V, rfl⟩
    have hcont : Continuous (listCharge t b rs V) := by
      unfold listCharge
      have hlist : ∀ l : List (DecompItem H i), Continuous (fun s : ∀ v, (b v).Ω =>
          (l.map fun r => t * ∑ w : InfinitePlace K, (Place.inf w).weight * r.bound w -
            ∑ v ∈ V, v.place.weight * boxLoss (b v) r (s v)).sum) := by
        intro l
        induction l with
        | nil => simpa using continuous_const
        | cons r l ih =>
          simp only [List.map_cons, List.sum_cons]
          refine Continuous.add ?_ ih
          exact continuous_const.sub (continuous_finsetSum _ fun v _ =>
            continuous_const.mul ((continuous_boxLoss (b v) r).comp (continuous_apply v)))
      exact hlist rs
    exact Mean.bdd_of_continuous hcont
  obtain ⟨n, hn⟩ := Mean.solve S hz ha hw hc
  choose M hr eq using fun v => (n.map (fun s => s v)).exists_regular
  refine ⟨M, hr, fun r V => ?_⟩
  have h := hn _ ⟨[r], V, rfl⟩
  have hsingle : listCharge t b [r] V = fun s =>
      t * ∑ w : InfinitePlace K, (Place.inf w).weight * r.bound w -
        ∑ v ∈ V, v.place.weight * boxLoss (b v) r (s v) := by
    funext s; simp [listCharge]
  rw [hsingle, n.sub, n.const, n.sum V (fun v s => v.place.weight * boxLoss (b v) r (s v)),
    sub_nonneg] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) h
  rw [eq v _ (continuous_boxLoss (b v) r), n.mul]; rfl

private lemma box_slice {b : Gauss.Box H a} {v : FinPlace K} {t : ℝ} (h : b.Covers i v t) :
    ∃ b' : Gauss.Box H a, b'.Covers i v t ∧
      ∀ (s : b'.Ω) (x : K), (b'.lab s).av (a.emb (i x)) = v.abv x ^ t := by
  let S := {s : b.Ω | ∀ x, (b.lab s).av (a.emb (i x)) = v.abv x ^ t}
  have : CompactSpace S := by
    apply isCompact_iff_compactSpace.mp
    apply IsClosed.isCompact
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (b.continuous_av _) continuous_const
  refine ⟨⟨S, b.lab ∘ Subtype.val, fun s => b.good _, fun s => b.upper _,
    fun _ => (b.continuous_av _).comp continuous_subtype_val,
    fun _ _ => (b.continuous_price _ _).comp continuous_subtype_val⟩, ?_, fun s => s.property⟩
  intro p
  obtain ⟨s, ha, hq⟩ := h p
  exact ⟨⟨s, fun x => (ha (i x)).trans (p.av_map x)⟩, ha, hq⟩

private def decompItemOfArch [CharZero A] [Algebra.IsAlgebraic ℚ A] {X : Type} [Fintype X]
    (L : Layout Plane X) {T : X → A} (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    {M : (K →+* ℂ) → ℝ} (hM : Gauss.Arch i T M) : DecompItem H i := by
  classical
  -- At each infinite place w, pick an embedding σ_w with .mk σ_w = w minimizing M!
  have hfib_ne : ∀ w : InfinitePlace K,
      (Finset.univ.filter fun σ : K →+* ℂ => InfinitePlace.mk σ = w).Nonempty := fun w =>
    ⟨w.embedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.mk_embedding⟩⟩
  let σmin (w : InfinitePlace K) : K →+* ℂ :=
    (Finset.exists_min_image _ M (hfib_ne w)).choose
  let Bw (w : InfinitePlace K) : ℝ := M (σmin w)
  let S₀ := insert (0 : Plane) L.finite_supp.toFinset
  refine
    { X := X
      L := L
      S := S₀
      hs := Finset.insert_nonempty ..
      hL := by simp [S₀]
      T := T
      ne := hn
      int := hi
      I := fun _ => Unit
      U := fun _ _ => T
      hsum := fun _ => by simp
      α := fun _ => 0
      hα := fun _ => le_rfl
      B := Bw
      hB := fun τ _ _ => ?_ }
  rw [zero_mul, add_zero]
  have hσ_mk : InfinitePlace.mk (σmin (.mk (τ.comp i))) = .mk (τ.comp i) :=
    (Finset.mem_filter.mp (Finset.exists_min_image _ M (hfib_ne _)).choose_spec.1).2
  -- Since .mk (σmin w) = .mk (τ.comp i), either τ.comp i = σmin w or (conj ∘ τ).comp i = σmin w!
  have hcomp_eq : τ.comp i = σmin (.mk (τ.comp i)) ∨
      (ComplexEmbedding.conjugate τ).comp i = σmin (.mk (τ.comp i)) := by
    have h := InfinitePlace.mk_eq_iff.mp hσ_mk.symm
    rcases h with he | he
    · exact Or.inl he
    · right
      ext x
      have hx := congrFun (congrArg DFunLike.coe he) x
      simpa [ComplexEmbedding.conjugate] using hx
  have hsum_le : ∑ x, ‖τ (T x)‖ ≤ Real.exp (Bw (.mk (τ.comp i))) := by
    rcases hcomp_eq with he | he
    · have h1 := hM τ; rw [he] at h1; exact h1
    · have hconj : ∑ x, ‖τ (T x)‖ = ∑ x, ‖(ComplexEmbedding.conjugate τ) (T x)‖ :=
        Finset.sum_congr rfl fun x _ => (Complex.norm_conj (τ (T x))).symm
      rw [hconj]
      have h1 := hM (ComplexEmbedding.conjugate τ); rw [he] at h1; exact h1
  have hsum_pos : 0 < ∑ x, ‖τ (T x)‖ := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _)
      ⟨x, Finset.mem_univ _, norm_pos_iff.mpr ((map_ne_zero τ).mpr hx)⟩
  exact (Real.log_le_iff_le_exp hsum_pos).mpr hsum_le

private lemma decompItemOfArch_bound_le [CharZero A] [Algebra.IsAlgebraic ℚ A] {X : Type} [Fintype X]
    (L : Layout Plane X) {T : X → A} (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    {M : (K →+* ℂ) → ℝ} (hM : Gauss.Arch i T M) :
    ∑ w : InfinitePlace K, (Place.inf w).weight *
        (decompItemOfArch (H := H) L hn hi hM).bound w ≤
      𝔼 σ : K →+* ℂ, M σ := by
  classical
  have hfib_ne : ∀ w : InfinitePlace K,
      (Finset.univ.filter fun σ : K →+* ℂ => InfinitePlace.mk σ = w).Nonempty := fun w =>
    ⟨w.embedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.mk_embedding⟩⟩
  have hbd : ∀ w : InfinitePlace K,
      (decompItemOfArch (H := H) L hn hi hM).bound w =
        M (Finset.exists_min_image _ M (hfib_ne w)).choose := fun w => by
    simp [DecompItem.bound, decompItemOfArch]
  simp_rw [hbd]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
    ← Finset.sum_fiberwise_of_maps_to (g := InfinitePlace.mk) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.sum_div]
  refine Finset.sum_le_sum fun w _ => ?_
  have hmin : ∀ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = w),
      M (Finset.exists_min_image _ M (hfib_ne w)).choose ≤ M σ :=
    (Finset.exists_min_image _ M (hfib_ne w)).choose_spec.2
  have hcard : (Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = w)).card *
      M (Finset.exists_min_image _ M (hfib_ne w)).choose ≤
      ∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = w), M σ := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hmin
  rw [InfinitePlace.card_filter_mk_eq] at hcard
  have hdiv : (Place.inf w).weight * M (Finset.exists_min_image _ M (hfib_ne w)).choose =
      ((InfinitePlace.mult w : ℝ) * M (Finset.exists_min_image _ M (hfib_ne w)).choose) /
        (Module.finrank ℚ K : ℝ) := by
    change ((InfinitePlace.mult w : ℝ) / (Module.finrank ℚ K : ℝ)) * _ = _
    ring
  rw [hdiv]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

private lemma exact_all_tensors [CharZero A] [Algebra.IsAlgebraic ℚ A] {p : PriceAt B}
    (hexact : ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → A},
      (∀ x, IsIntegral ℤ (T x)) → p.price.real L (a.emb ∘ T) = H.real L T)
    (hav : ∀ x : A, p.av (a.emb x) = trivAV A x)
    {X : Type} [Finite X] (L : Layout Plane X) (T : X → A) :
    p.price.real L (a.emb ∘ T) = H.real L T := by
  classical
  let := Fintype.ofFinite X
  choose d hd hdi using fun x : X => Gauss.denominator (T x)
  let D : ℤ := ∏ x : X, d x
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hd x
  have hDA_ne : (D : A) ≠ 0 := by exact_mod_cast hD_ne
  have hDT_int : ∀ x : X, IsIntegral ℤ (((D : A) • T) x) := fun x => by
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsplit : (D : A) = (∏ y ∈ Finset.univ.erase x, (d y : A)) * (d x : A) := by
      dsimp only [D]; push_cast
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun y => (d y : A)) (Finset.mem_univ x)]
    rw [hsplit, mul_assoc]
    exact IsIntegral.mul (IsIntegral.prod _ fun y _ => isIntegral_intCast _) (hdi x)
  have h1 := hexact L hDT_int
  have hcomp : a.emb ∘ ((D : A) • T) = a.emb (D : A) • (a.emb ∘ T) :=
    funext fun x => by simp
  rcases eq_or_ne T 0 with rfl | hTne
  · rw [show a.emb ∘ (0 : X → A) = 0 from funext fun _ => map_zero _]; simp
  have hTne' : a.emb ∘ T ≠ 0 := fun h => hTne (funext fun x => a.emb.injective
    (by simpa using congrFun h x))
  have hH_eq : H.real L ((D : A) • T) = H.real L T := by
    apply WithBot.coe_eq_coe.mp
    rw [← H.val_eq_real L (smul_ne_zero hDA_ne hTne), ← H.val_eq_real L hTne,
      H.val_smul, trivAV_eq_one hDA_ne, logBot_one, zero_add]
  have hp_eq : p.price.real L (a.emb ∘ ((D : A) • T)) = p.price.real L (a.emb ∘ T) := by
    rw [hcomp]
    apply WithBot.coe_eq_coe.mp
    rw [← p.price.val_eq_real L (smul_ne_zero ((map_ne_zero a.emb).mpr hDA_ne) hTne'),
      ← p.price.val_eq_real L hTne', p.price.val_smul, hav (D : A), trivAV_eq_one hDA_ne,
      logBot_one, zero_add]
  rw [← hp_eq, ← hH_eq, h1]

/-- Existence of a `Gauss.System i` satisfying `CorePlus S` (hence both `Gauss.Core S` and
`pf_decomp`) over any algebraically closed algebraic extension `A / ℚ`. -/
theorem exists_corePlus {K A : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A] (i : K →+* A) :
    ∃ S : Gauss.System i, CorePlus S := by
  classical
  obtain ⟨H, hpf⟩ := exists_global_multiDecompPF A
  obtain ⟨B, _, _, a, he⟩ := Gauss.exists_extending A
  -- 1. Build the exact cold PriceAt `p` using compact intersection over DecompItems.
  obtain ⟨v₀⟩ : Nonempty (FinPlace K) := by
    obtain ⟨(_ | v), h⟩ := Place.base_surjective (K := K) (some ⟨2, Nat.prime_two⟩)
    · cases h
    exact ⟨v⟩
  choose b₀ hb₀ using fun v => Gauss.exists_box he H i v 1
  let Sset (rs : List (DecompItem H i)) := {s : (b₀ v₀).Ω | (rs.map fun r => boxLoss (b₀ v₀) r s).sum ≤ 0}
  have hdir : Directed (· ⊇ ·) Sset := by
    intro rs qs
    refine ⟨rs ++ qs, fun s hs => ?_, fun s hs => ?_⟩
    · simp only [Sset, Set.mem_ofPred_eq, List.map_append, List.sum_append] at hs ⊢
      have hq : 0 ≤ (qs.map fun r => boxLoss (b₀ v₀) r s).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; exact boxLoss_nonneg _ _ _
      linarith only [hs, hq]
    · simp only [Sset, Set.mem_ofPred_eq, List.map_append, List.sum_append] at hs ⊢
      have hr : 0 ≤ (rs.map fun r => boxLoss (b₀ v₀) r s).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; exact boxLoss_nonneg _ _ _
      linarith only [hs, hr]
  have hcont_sum (rs : List (DecompItem H i)) :
      Continuous (fun s : (b₀ v₀).Ω => (rs.map fun r => boxLoss (b₀ v₀) r s).sum) := by
    induction rs with
    | nil => simpa using continuous_const
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (continuous_boxLoss (b₀ v₀) r).add ih
  have hne (rs : List (DecompItem H i)) : (Sset rs).Nonempty := by
    let Bsum : ℝ := (rs.map fun r => ∑ w : InfinitePlace K, (Place.inf w).weight * r.bound w).sum
    have small {t : ℝ} (ht : 0 < t) (hle : t ≤ 1) :
        ∃ s : (b₀ v₀).Ω, v₀.place.weight * (rs.map fun r => boxLoss (b₀ v₀) r s).sum ≤ t * Bsum := by
      obtain ⟨s, hs⟩ := listCharge_witness hpf ht b₀ (fun u => hb₀ u _ ht hle) rs {v₀}
      refine ⟨s v₀, ?_⟩
      have hch : listCharge t b₀ rs {v₀} s =
          t * Bsum - v₀.place.weight * (rs.map fun r => boxLoss (b₀ v₀) r (s v₀)).sum := by
        unfold listCharge Bsum
        rw [list_sum_sub, list_mul_sum, List.map_map]
        congr 1
        simp only [Finset.sum_singleton]
        rw [list_mul_sum, List.map_map]; rfl
      rw [hch, sub_nonneg] at hs; exact hs
    have : Nonempty (b₀ v₀).Ω := (small zero_lt_one le_rfl).nonempty
    obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hcont_sum rs).continuousOn
    refine ⟨s, nonpos_of_mul_nonpos_right ?_ v₀.place.weight_pos⟩
    have lim : Tendsto (fun t : ℝ => t * Bsum) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id'.mpr (show (𝓝[>] (0 : ℝ)) ≤ _ from nhdsWithin_le_nhds)).mul_const Bsum
    apply ge_of_tendsto lim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨x, hx⟩ := small ht.1 ht.2
    exact (mul_le_mul_of_nonneg_left (hs (Set.mem_univ x)) v₀.place.weight_pos.le).trans hx
  have hcl (rs) : IsClosed (Sset rs) := isClosed_le (hcont_sum rs) continuous_const
  let : Nonempty (List (DecompItem H i)) := ⟨[]⟩
  obtain ⟨scold, hscold⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    Sset hdir hne (fun rs => (hcl rs).isCompact) hcl
  let pcold : PriceAt B := (b₀ v₀).lab scold
  have hpcold_good : Gauss.Good a pcold := (b₀ v₀).good scold
  have hexact_int : ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → A},
      (∀ x, IsIntegral ℤ (T x)) → pcold.price.real L (a.emb ∘ T) = H.real L T := by
    intro X _ L T hi
    rcases eq_or_ne T 0 with rfl | hn
    · rw [show a.emb ∘ (0 : X → A) = 0 from funext fun _ => map_zero _]; simp
    let := Fintype.ofFinite X
    obtain ⟨M, hM⟩ := Gauss.exists_arch i T
    have hle := (b₀ v₀).upper scold L hi
    have hge : boxLoss (b₀ v₀) (decompItemOfArch L hn hi hM) scold ≤ 0 := by
      have hm := Set.mem_iInter.mp hscold [decompItemOfArch L hn hi hM]
      simpa [Sset] using hm
    exact le_antisymm hle (sub_nonpos.mp hge)
  have hpcold_av : ∀ x : A, pcold.av (a.emb x) = trivAV A x := by
    have hone (x : A) (hn : x ≠ 0) (hi : IsIntegral ℤ x) : pcold.av (a.emb x) = 1 := by
      let L : Layout Plane Unit := .atom 0 _
      have heq : logBot (pcold.av (a.emb x)) = logBot (trivAV A x) := by
        rw [← pcold.price.val_const L, ← H.val_const L, pcold.price.val_eq_real _
            (fun e => ((map_ne_zero a.emb).mpr hn) (congrFun e ())),
            H.val_eq_real _ (fun e => hn (congrFun e ()))]
        exact congrArg _ (hexact_int L (fun _ => hi))
      simpa [expBot_logBot (pcold.av.nonneg _), trivAV_eq_one hn] using congrArg expBot heq
    intro x
    rcases eq_or_ne x 0 with rfl | hn
    · simp
    obtain ⟨d, hd, hi⟩ := Gauss.denominator x
    have nd : (d : A) ≠ 0 := by exact_mod_cast hd
    have e := hone _ (mul_ne_zero nd hn) hi
    rw [map_mul, map_mul, hone d nd (isIntegral_intCast _), one_mul] at e
    exact e.trans (trivAV_eq_one hn).symm
  have hexact_all : ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
      pcold.price.real L (a.emb ∘ T) = H.real L T :=
    fun L T => exact_all_tensors hexact_int hpcold_av L T
  -- 2. Build thermal boxes and means via pf_decomp_mean.
  have htherm : ∀ t : ℝ, ∃ b : FinPlace K → Gauss.Box H a, ∃ M : ∀ v, Mean (b v).Ω,
      (∀ v, (M v).Regular) ∧
      (0 < t → (∀ v s x, ((b v).lab s).av (a.emb (i x)) = v.abv x ^ t) ∧
        PFDecompMean i t b M) := by
    intro t
    obtain ⟨u, hu, heq⟩ : ∃ u : ℝ, 0 < u ∧ (0 < t → t = u) := by
      by_cases ht : 0 < t
      · exact ⟨t, ht, fun _ => rfl⟩
      · exact ⟨1, zero_lt_one, fun h => (ht h).elim⟩
    choose b1 hb1 using fun v => Gauss.exists_box he H i v u
    choose b2 hb2 hbase using fun v => box_slice (hb1 v u hu le_rfl)
    obtain ⟨M, hr, hm⟩ := pf_decomp_mean hpf hu b2 hb2
    exact ⟨b2, M, hr, fun ht => by rw [heq ht]; exact ⟨hbase, hm⟩⟩
  choose b M hr hm using htherm
  let S : Gauss.System i :=
    { B := B
      arena := a
      cold := pcold
      Ω := fun v t => (b t v).Ω
      lab := fun {v t} => (b t v).lab
      mean := fun v t => M t v
      cold_emb := hpcold_av
      av_base := fun ht => (hm _ ht).1 _
      generic_cold := hpcold_good.generic
      generic_lab := fun {v t} s => ((b t v).good s).generic }
  refine ⟨S, ⟨hpcold_good, fun {v t} => (b t v).good, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v t s X _ L T hT
    exact ((b t v).upper s L hT).trans (hexact_int L hT).ge
  · intro X _ L T hT g hg
    change (pcold.scale hg).price.real L (a.emb ∘ T) = pcold.price.real _ _
    rw [PriceAt.scale_real, hexact_int _ hT, hexact_int _ hT]
    rcases eq_or_ne T 0 with rfl | hn
    · simp
    have h := H.hom L T hg
    rw [H.val_eq_real _ hn, H.val_eq_real _ hn, scaleBot_coe, WithBot.coe_eq_coe] at h
    rw [h, inv_mul_cancel_left₀ hg.ne']
  · intro v t
    exact ⟨(b t v).top, (b t v).compact, hr t v, (b t v).continuous_price⟩
  · intro X _ L T hn hi M_arch harch V t ht
    let r : DecompItem H i := decompItemOfArch L hn hi harch
    have h1 := (hm t ht).2 r V
    have h2 : ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
        S.cold.price.real L (S.arena.emb ∘ T) - (S.lab s).price.real L (S.arena.emb ∘ T)) =
        ∑ v ∈ V, v.place.weight * M t v (boxLoss (b t v) r) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      change M t v (fun s => pcold.price.real L (a.emb ∘ T) - ((b t v).lab s).price.real L (a.emb ∘ T)) = _
      simp_rw [hexact_int L hi]; rfl
    rw [h2]
    exact h1.trans (mul_le_mul_of_nonneg_left (decompItemOfArch_bound_le L hn hi harch) ht.le)
  · intro X _ L S₀ hs hL T hn hi I _ _ U hsum α hα Bw hB V t ht
    let r : DecompItem H i :=
      { X := X, L := L, S := S₀, hs := hs, hL := hL, T := T, ne := hn, int := hi,
        I := I, U := U, hsum := hsum, α := α, hα := hα, B := Bw,
        hB := fun τ k hk => by
          have := hB τ k hk
          rwa [hexact_all L (U _ k), hexact_all L T] at this }
    have h1 := (hm t ht).2 r V
    have h2 : ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
        S.cold.price.real L (S.arena.emb ∘ T) - (S.lab s).price.real L (S.arena.emb ∘ T)) =
        ∑ v ∈ V, v.place.weight * M t v (boxLoss (b t v) r) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      change M t v (fun s => pcold.price.real L (a.emb ∘ T) - ((b t v).lab s).price.real L (a.emb ∘ T)) = _
      simp_rw [hexact_int L hi]; rfl
    rw [h2]
    exact h1

end BuildCorePlus

/-- Every `Gauss.Core S` yields `S.Valid` (making Beal's `Zoom`, `WindowProtocol`, and
`WindowPrice.System` directly available on any `CorePlus S` system!). -/
lemma valid_of_core [Costs] {K A : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] {i : K →+* A}
    {S : Gauss.System i} (hs : Gauss.Core S) : S.Valid := by
  have hemp : ∀ {ν X : Type} [Finite ν] [Fintype X] [Nonempty X] (T : Gauss.Trial A ν X)
      {J : Type} [Fintype J] [Nonempty J] {sign : J → ν → Bool} {d : Gauss.Params K ν}
      {M : (K →+* ℂ) → ℝ}, T.Arch i d.radius M sign →
      Gauss.PolynomialFormula S d (fun σ => M σ + T.dim) (T.price S.arena) (S.coldPrice T d.w) := by
    intro ν X _ _ _ T J _ _ sign d M h
    refine Gauss.pf_eps (fun ε σ => (1 + ε) * M σ + T.dim) (fun σ => ?_) ?_
    · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using ((h0.const_add 1).mul_const (M σ)).add_const T.dim
    intro ε hε
    obtain ⟨R, hR⟩ := T.env.rows_exists
    refine Gauss.pf_limit atTop _ (T.stage S.arena R)
      (fun r => T.stage S.arena R r S.cold d.w - ε)
      (fun _ => tendsto_const_nhds) (T.tendsto_stage _ hR.symm _)
      (fun v => hs.tendsto_stage T hR.symm _ v _)
      ((T.tendsto_stage _ hR.symm _ _).sub_const ε) ?_
    filter_upwards [Costs.concentration R (T.body_sep S.arena S.cold d.w) ε hε] with r hr
    obtain ⟨n, s, hn, hne, hcold, htyp⟩ := hr
    let := Fintype.ofFinite (T.batchTape R r s).idx
    refine Gauss.PolynomialFormula.transfer hs (Nat.cast_pos.mpr hn)
      (hs.pf_sign (T.batchTape R r s).lay (T.batchTape_ne R r hne)
        (T.batchTape_int R r s) (h.batch R r hε htyp))
      (hs.bounded_poly _) (hs.bounded_stage T R r) ?_
    intro p _ w
    simp only [Gauss.System.polyProf, ← T.batchTape_ord, Gauss.Trial.stage]
    apply (sub_le_sub (Costs.ord_batch_le _ _ _ hne) hcold).trans
    exact le_of_eq (by ring)
  refine ⟨hs.cold_hom, fun T w _ _ _ s => sub_nonneg.mpr (hs.price_le T w s),
    fun T w v _ _ => (Mean.Bdd.const (S.coldPrice T w)).sub (hs.bounded_price T v _ w),
    ?_, fun T w V t ht M w₁ w₂ q hq J _ _ sign h =>
      hemp (d := ⟨V, t, ht, w, w₁, w₂, q, hq⟩) T h⟩
  intro ν X _ _ _ T v
  let := Fintype.ofFinite X
  have htorus (P : MvPolynomial ν A) :
      ∃ c, ∀ (σ : A →+* ℂ) (z : ν → ℂ), (∀ j, ‖z j‖ = 1) →
        ‖MvPolynomial.eval₂Hom σ z P‖ ≤ Real.exp c := by
    obtain ⟨M, hM⟩ := Gauss.exists_arch (algebraMap ℚ A) (fun d : P.support => P.coeff d)
    obtain ⟨c, hc⟩ := (Set.finite_range M).bddAbove
    refine ⟨c, fun σ z hz => ?_⟩
    rw [Gauss.expand le_rfl]
    apply (norm_sum_le _ _).trans
    apply le_trans _ ((hM σ).trans (Real.exp_le_exp.mpr (hc ⟨_, rfl⟩)))
    simp [Gauss.mon, Finsupp.prod, norm_prod, hz]
  choose B hB using fun t : X × T.gears.idx => htorus (T.gears.coeff t.1 t.2)
  obtain ⟨c, hc⟩ := (Set.finite_range B).bddAbove
  have hunif : T.Arch i (fun _ _ => 0) (fun _ => c) (fun _ : Unit => fun _ => false) := by
    intro σ z hz
    refine ⟨fun _ _ => c, fun _ x k => ?_, by simp⟩
    rw [← norm_prod, ← map_prod]
    exact (hB (x, k) σ z (by simpa using hz)).trans (Real.exp_le_exp.mpr (hc ⟨_, rfl⟩))
  refine ⟨(c + T.dim) / v.place.weight, fun w t ht => ?_⟩
  let d : Gauss.Params K ν := ⟨{v}, t, ht, w, fun _ => w, fun _ => w, 0, le_rfl⟩
  have hz : d.radius = fun _ _ => 0 := by funext σ j; simp [Gauss.Params.radius, d]
  rw [← hz] at hunif
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  unfold Gauss.System.loss
  simpa [Gauss.PolynomialFormula, d, Gauss.System.coldPrice] using hemp (d := d) T hunif

end CorePlusSection

/-! ### Part 2B.2 · Polynomial & Empirical Height Bound with Deformation (`§5.5 lem:A5emp`) -/

section EmpiricalDeform

/-- Evaluate all deformation variables `δ` at `1`, keeping original variables `ν` formal. -/
def evalD1 {A ν δ : Type} [CommSemiring A] :
    MvPolynomial (ν ⊕ δ) A →ₐ[A] MvPolynomial ν A :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => 1))

private def combineExp {ν δ : Type} (μ : ν →₀ ℕ) (k : δ →₀ ℕ) : (ν ⊕ δ) →₀ ℕ :=
  (Finsupp.sumFinsuppAddEquivProdFinsupp (M := ℕ)).symm (μ, k)

private lemma combineExp_wt {ν δ : Type} (μ : ν →₀ ℕ) (k : δ →₀ ℕ) (w₁ : ν → ℝ) (wD : δ → ℝ) :
    Gauss.wt (combineExp μ k) (Sum.elim w₁ wD) = Gauss.wt μ w₁ + Gauss.wt k wD := by
  classical
  have h1 : combineExp μ k = μ.mapDomain Sum.inl + k.mapDomain Sum.inr := by
    ext (j | d) <;> simp [combineExp, Finsupp.sumFinsuppAddEquivProdFinsupp,
      Finsupp.mapDomain_apply, Sum.inl_injective, Sum.inr_injective]
  rw [h1]
  simp only [Gauss.wt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  simp

private lemma evalD1_monomial {A ν δ : Type} [CommSemiring A] (e : (ν ⊕ δ) →₀ ℕ) (c : A) :
    evalD1 (MvPolynomial.monomial e c) =
      MvPolynomial.monomial (e.comapDomain Sum.inl Sum.inl_injective.injOn) c := by
  classical
  rw [evalD1, MvPolynomial.aeval_monomial]
  have hprod : e.prod (fun j n => (Sum.elim MvPolynomial.X (fun _ => (1 : MvPolynomial ν A)) j) ^ n) =
      (e.comapDomain Sum.inl Sum.inl_injective.injOn).prod (fun j n => MvPolynomial.X j ^ n) := by
    have hsplit : e = (e.comapDomain Sum.inl Sum.inl_injective.injOn).mapDomain Sum.inl +
        (e.comapDomain Sum.inr Sum.inr_injective.injOn).mapDomain Sum.inr := by
      ext (j | d) <;> simp [Finsupp.mapDomain_apply, Sum.inl_injective, Sum.inr_injective]
    conv_lhs => rw [hsplit]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp
  rw [hprod]
  change MvPolynomial.C c * _ = _
  rw [← MvPolynomial.monomial_eq]

private lemma evalD1_coeff {A ν δ : Type} [CommSemiring A] (P : MvPolynomial (ν ⊕ δ) A)
    (Dδ : Finset (δ →₀ ℕ))
    (hDδ : ∀ e ∈ P.support, e.comapDomain Sum.inr Sum.inr_injective.injOn ∈ Dδ)
    (μ : ν →₀ ℕ) :
    (evalD1 P).coeff μ = ∑ k ∈ Dδ, P.coeff (combineExp μ k) := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  simp_rw [evalD1_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hterm : ∀ k ∈ Dδ, P.coeff (combineExp μ k) =
      ∑ e ∈ P.support, if e = combineExp μ k then P.coeff e else 0 := fun k _ => by
    by_cases hk : combineExp μ k ∈ P.support
    · rw [Finset.sum_eq_single (combineExp μ k)]
      · simp
      · intro e _ he; simp [he]
      · intro h; exact (h hk).elim
    · have h0 : MvPolynomial.coeff (combineExp μ k) P = 0 := MvPolynomial.notMem_support_iff.mp hk
      rw [h0]
      exact (Finset.sum_eq_zero fun e he => ite_eq_right fun (h : e = combineExp μ k) => hk (h ▸ he)).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have hk_mem : e.comapDomain Sum.inr Sum.inr_injective.injOn ∈ Dδ := hDδ e he
  by_cases hμ : e.comapDomain Sum.inl Sum.inl_injective.injOn = μ
  · rw [ite_eq_left hμ]
    rw [Finset.sum_eq_single (e.comapDomain Sum.inr Sum.inr_injective.injOn)]
    · have heq : e = combineExp μ (e.comapDomain Sum.inr Sum.inr_injective.injOn) := by
        ext (j | d) <;> simp [combineExp, Finsupp.sumFinsuppAddEquivProdFinsupp, ← hμ]
      exact (ite_eq_left heq).symm
    · intro k _ hne
      refine ite_eq_right fun h => hne ?_
      have := congrArg (fun f : (ν ⊕ δ) →₀ ℕ => f.comapDomain Sum.inr Sum.inr_injective.injOn) h
      simpa [combineExp, Finsupp.sumFinsuppAddEquivProdFinsupp] using this.symm
    · intro h; exact (h hk_mem).elim
  · rw [ite_eq_right hμ]
    exact (Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hμ (by
      have := congrArg (fun f : (ν ⊕ δ) →₀ ℕ => f.comapDomain Sum.inl Sum.inl_injective.injOn) h
      simpa [combineExp, Finsupp.sumFinsuppAddEquivProdFinsupp] using this)).symm

private lemma polyArchAt_cauchy {K A ν X : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] [Fintype X]
    (i : K →+* A) (w : InfinitePlace K) (P : X → MvPolynomial ν A)
    (r : ν → ℝ) (M : ℝ)
    (h : ∀ (τ : A →+* ℂ) (z : ν → ℂ), InfinitePlace.mk (τ.comp i) = w →
      (∀ j, ‖z j‖ = Real.exp (r j)) → Gauss.anorm τ z P ≤ Real.exp M)
    (d : ν →₀ ℕ) (τ : A →+* ℂ) (hτ : InfinitePlace.mk (τ.comp i) = w) :
    ∑ x, ‖τ (Gauss.coeff P d x)‖ ≤ Real.exp (M - Gauss.wt d r) := by
  classical
  -- Build a uniform upper bound C for all embeddings τ' not over w so we can apply Gauss.PolyArch.cauchy.
  have htor : ∀ (f : MvPolynomial ν A), ∃ c : ℝ, ∀ (σ : A →+* ℂ) (z : ν → ℂ),
      (∀ j, ‖z j‖ = Real.exp (r j)) → ‖MvPolynomial.eval₂Hom σ z f‖ ≤ Real.exp c := fun f => by
    obtain ⟨Mf, hMf⟩ := Gauss.exists_arch (algebraMap ℚ A) (fun e : f.support => f.coeff e)
    obtain ⟨c1, hc1⟩ := (Set.finite_range Mf).bddAbove
    obtain ⟨c2, hc2⟩ := (f.support.image fun e => Gauss.wt e r).bddAbove
    refine ⟨c1 + max c2 0, fun σ z hz => ?_⟩
    rw [Gauss.expand le_rfl]
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∑ e : f.support, ‖Gauss.mon e.val z * σ (f.coeff e.val)‖ ≤
        Real.exp (max c2 0) * ∑ e : f.support, ‖σ (f.coeff e.val)‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have hmr : ‖Gauss.mon e.val z‖ = Real.exp (Gauss.wt e.val r) :=
        Gauss.mon_radius (f := normHom) (x := z) hz e.val
      rw [norm_mul, hmr]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Real.exp_le_exp.mpr ((hc2 (Finset.mem_image.mpr ⟨e.val, e.property, rfl⟩)).trans
        (le_max_left _ _))
    refine hstep.trans ?_
    rw [Real.exp_add, mul_comm (Real.exp c1)]
    exact mul_le_mul_of_nonneg_left
      ((hMf σ).trans (Real.exp_le_exp.mpr (hc1 ⟨_, rfl⟩))) (Real.exp_pos _).le
  choose c hc using fun x : X => htor (P x)
  let C : ℝ := Real.log (1 + ∑ x : X, Real.exp (c x))
  let M' : (K →+* ℂ) → ℝ := fun σ => if InfinitePlace.mk σ = w then M else C
  have hpa : Gauss.PolyArch i P (fun _ => r) M' := by
    intro σ z hz
    dsimp only [M']
    by_cases hσ : InfinitePlace.mk (σ.comp i) = w
    · rw [ite_eq_left hσ]; exact h σ z hσ hz
    · rw [ite_eq_right hσ]
      have hpos : 0 < 1 + ∑ x : X, Real.exp (c x) :=
        add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      rw [Real.exp_log hpos]
      exact (Finset.sum_le_sum fun x _ => hc x σ z hz).trans
        (le_add_of_nonneg_left zero_le_one)
  have hcauchy := hpa.cauchy d τ
  simpa only [M', ite_eq_left hτ] using hcauchy

/-- Polynomial-level empirical height bound with per-infinite-place deformation `P_w` (keeping `δ`
formal in State 1 with mass `1`, and setting `δ = 1` in State 2 with mass `q ≥ 0`). -/
theorem CorePlus.pf_poly_deform {K A ν δ X : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    [Finite ν] [Finite δ] [Fintype X]
    {i : K →+* A} {S : Gauss.System i} (hs : CorePlus S)
    (L : Layout Plane X)
    {P₀ : X → MvPolynomial ν A} (hP₀ : P₀ ≠ 0) (hi : ∀ x, P₀ x ∈ Gauss.intPoly ν A)
    (P_def : InfinitePlace K → X → MvPolynomial (ν ⊕ δ) A)
    (heval : ∀ w x, evalD1 (P_def w x) = P₀ x)
    (V : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t)
    (w₀ : ν → ℝ) (w₁ : InfinitePlace K → ν → ℝ) (wD : InfinitePlace K → δ → ℝ)
    (w₂ : InfinitePlace K → ν → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (M : InfinitePlace K → ℝ)
    (harch : ∀ (w : InfinitePlace K) (τ : A →+* ℂ) (z : (ν ⊕ δ) → ℂ),
      InfinitePlace.mk (τ.comp i) = w →
      (∀ j, ‖z j‖ = Real.exp (Sum.elim
        (fun a => (w₁ w a - w₀ a + q * (w₂ w a - w₀ a)) / t)
        (fun d => wD w d / t) j)) →
      Gauss.anorm τ z (P_def w) ≤ Real.exp (M w)) :
    ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
        Gauss.poly S.arena S.cold L P₀ w₀ - Gauss.poly S.arena (S.lab s) L P₀ w₀) ≤
      ∑ w : InfinitePlace K, (Place.inf w).weight *
        (t * M w +
          (Gauss.poly S.arena S.cold L (P_def w) (Sum.elim (w₁ w) (wD w)) -
            Gauss.poly S.arena S.cold L P₀ w₀) +
          q * (Gauss.poly S.arena S.cold L P₀ (w₂ w) -
            Gauss.poly S.arena S.cold L P₀ w₀)) := by
  classical
  let := Fintype.ofFinite ν
  let := Fintype.ofFinite δ
  let S₀ := insert (0 : Plane) L.finite_supp.toFinset
  have hS₀ : S₀.Nonempty := Finset.insert_nonempty ..
  have hLS₀ : L.supp ⊆ S₀ := by simp [S₀]
  have hW_nn : 0 ≤ Flat.width S₀ := S.cold.price.width_nonneg _ hS₀
  -- Prove up to an arbitrary ε > 0, then let ε ↓ 0.
  let C_err : ℝ := 2 * (∑ v ∈ V, v.place.weight) +
    (∑ w : InfinitePlace K, (Place.inf w).weight) * (4 + 2 * q)
  suffices hε_bound : ∀ ε : ℝ, 0 < ε →
      ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
          Gauss.poly S.arena S.cold L P₀ w₀ - Gauss.poly S.arena (S.lab s) L P₀ w₀) ≤
        (∑ w : InfinitePlace K, (Place.inf w).weight *
          (t * M w +
            (Gauss.poly S.arena S.cold L (P_def w) (Sum.elim (w₁ w) (wD w)) -
              Gauss.poly S.arena S.cold L P₀ w₀) +
            q * (Gauss.poly S.arena S.cold L P₀ (w₂ w) -
              Gauss.poly S.arena S.cold L P₀ w₀))) + C_err * ε by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hC_nn : 0 ≤ C_err := by
      dsimp only [C_err]
      have h1 : 0 ≤ ∑ v ∈ V, v.place.weight := Finset.sum_nonneg fun v _ => v.place.weight_pos.le
      have h2 : 0 ≤ ∑ w : InfinitePlace K, (Place.inf w).weight :=
        Finset.sum_nonneg fun w _ => (Place.inf w).weight_pos.le
      nlinarith
    have hC_pos : 0 < C_err + 1 := by linarith only [hC_nn]
    have h := hε_bound (η / (C_err + 1)) (div_pos hη hC_pos)
    have hle : C_err * (η / (C_err + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ hC_pos]; nlinarith
    linarith only [h, hle]
  intro ε hε
  -- Choose m sufficiently large so ALL polynomial support overheads vanish below m * ε!
  let deg₀ : ℕ := Finset.univ.sup fun x : X => (P₀ x).totalDegree
  let degDef : ℕ := Finset.univ.sup fun w : InfinitePlace K =>
    Finset.univ.sup fun x : X => (P_def w x).totalDegree
  let kν : ℝ := Fintype.card ν
  let kδ : ℝ := Fintype.card δ
  let c_tot : ℝ := (Flat.width S₀ + t + 1) * (kν + kδ) + 1
  have h1 : Tendsto (fun m : ℕ => c_tot * (Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) / m))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Nat.cast_add] using
      (Gauss.tendsto_log_linear (deg₀ + degDef : ℕ) (by positivity)).const_mul c_tot
  have h2 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨m, hm_pos, hm1, hm2⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      ((h1.eventually (gt_mem_nhds hε)).and (h2.eventually (gt_mem_nhds hε)))).exists
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hLm : (L.pow m).supp ⊆ S₀ := (L.supp_pow m).trans hLS₀
  -- Finite support sets for tpow P₀ m and tpow (P_def w) m.
  let D₀ : Finset (ν →₀ ℕ) := Finset.univ.biUnion fun x : Fin m → X => (tpow P₀ m x).support
  let Ddef (w : InfinitePlace K) : Finset ((ν ⊕ δ) →₀ ℕ) :=
    Finset.univ.biUnion fun x : Fin m → X => (tpow (P_def w) m x).support
  let Dδ (w : InfinitePlace K) : Finset (δ →₀ ℕ) :=
    insert 0 ((Ddef w).image fun e => e.comapDomain Sum.inr Sum.inr_injective.injOn)
  have hD₀_sub (x) : (tpow P₀ m x).support ⊆ D₀ :=
    fun d hd => Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hd⟩
  have hDdef_sub (w x) : (tpow (P_def w) m x).support ⊆ Ddef w :=
    fun d hd => Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hd⟩
  -- Bound cardinalities of D₀, Ddef w, and Dδ w by (m * (deg₀ + degDef) + 1)^(kν + kδ).
  have hcard_D₀ : Flat.width S₀ * Real.log D₀.card ≤ m * ε := by
    rcases D₀.eq_empty_or_nonempty with h | h
    · rw [h, Finset.card_empty, Nat.cast_zero, Real.log_zero, mul_zero]; positivity
    have hle : D₀.card ≤ (m * (deg₀ + degDef) + 1) ^ Fintype.card ν := by
      apply Finsupp.card_le_of_degree_le
      intro d hd
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hd
      calc d.sum (fun _ n => n) ≤ (tpow P₀ m x).totalDegree := MvPolynomial.degree_le_totalDegree hx
        _ ≤ ∑ j : Fin m, (P₀ (x j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _j : Fin m, (deg₀ + degDef) := Finset.sum_le_sum fun j _ =>
          (Finset.le_sup (f := fun y => (P₀ y).totalDegree) (Finset.mem_univ (x j))).trans
            (Nat.le_add_right _ _)
        _ = m * (deg₀ + degDef) := by simp
    have hlog : Real.log D₀.card ≤ kν * Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) := by
      have h1' := Real.log_le_log (by exact_mod_cast h.card_pos) (by exact_mod_cast hle :
        (D₀.card : ℝ) ≤ ((m * (deg₀ + degDef) + 1 : ℕ) : ℝ) ^ Fintype.card ν)
      simpa [Real.log_pow, kν] using h1'
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (m : ℝ) * (deg₀ + degDef : ℕ) by positivity])
    have hstep : Flat.width S₀ * kν ≤ c_tot := by
      dsimp only [c_tot]
      have hkδ_nn : 0 ≤ kδ := Nat.cast_nonneg _
      have hkν_nn : 0 ≤ kν := Nat.cast_nonneg _
      nlinarith
    have hmul := (div_lt_iff₀ hm_r).mp (show Flat.width S₀ * Real.log D₀.card / m < ε from by
      calc Flat.width S₀ * Real.log D₀.card / m
          ≤ Flat.width S₀ * (kν * Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1)) / m := by
            gcongr
        _ = (Flat.width S₀ * kν) * (Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) / m) := by ring
        _ ≤ c_tot * (Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) / m) := by
            gcongr
        _ < ε := hm1)
    linarith only [hmul]
  have hcard_Ddef (w : InfinitePlace K) : Flat.width S₀ * Real.log (Ddef w).card ≤ m * ε := by
    rcases (Ddef w).eq_empty_or_nonempty with h | h
    · rw [h, Finset.card_empty, Nat.cast_zero, Real.log_zero, mul_zero]; positivity
    have hle : (Ddef w).card ≤ (m * (deg₀ + degDef) + 1) ^ Fintype.card (ν ⊕ δ) := by
      apply Finsupp.card_le_of_degree_le
      intro d hd
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hd
      calc d.sum (fun _ n => n) ≤ (tpow (P_def w) m x).totalDegree :=
            MvPolynomial.degree_le_totalDegree hx
        _ ≤ ∑ j : Fin m, (P_def w (x j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _j : Fin m, (deg₀ + degDef) := Finset.sum_le_sum fun j _ => by
          have h1' : (P_def w (x j)).totalDegree ≤
              Finset.univ.sup (fun y => (P_def w y).totalDegree) :=
            Finset.le_sup (f := fun y => (P_def w y).totalDegree) (Finset.mem_univ (x j))
          have h2' : Finset.univ.sup (fun y => (P_def w y).totalDegree) ≤ degDef :=
            Finset.le_sup (f := fun w' => Finset.univ.sup (fun y => (P_def w' y).totalDegree))
              (Finset.mem_univ w)
          omega
        _ = m * (deg₀ + degDef) := by simp
    have hlog : Real.log (Ddef w).card ≤
        (kν + kδ) * Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) := by
      have h1' := Real.log_le_log (by exact_mod_cast h.card_pos) (by exact_mod_cast hle :
        ((Ddef w).card : ℝ) ≤ ((m * (deg₀ + degDef) + 1 : ℕ) : ℝ) ^ Fintype.card (ν ⊕ δ))
      simpa [Real.log_pow, Fintype.card_sum, kν, kδ] using h1'
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (m : ℝ) * (deg₀ + degDef : ℕ) by positivity])
    have hstep : Flat.width S₀ * (kν + kδ) ≤ c_tot := by
      dsimp only [c_tot]
      have hk_nn : 0 ≤ kν + kδ := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith
    have hmul := (div_lt_iff₀ hm_r).mp (show Flat.width S₀ * Real.log (Ddef w).card / m < ε from by
      calc Flat.width S₀ * Real.log (Ddef w).card / m
          ≤ Flat.width S₀ * ((kν + kδ) * Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1)) / m := by
            gcongr
        _ = (Flat.width S₀ * (kν + kδ)) * (Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) / m) := by ring
        _ ≤ c_tot * (Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) / m) := by gcongr
        _ < ε := hm1)
    linarith only [hmul]
  have hcard_Dδ (w : InfinitePlace K) :
      (t + Flat.width S₀) * Real.log (Dδ w).card + 1 ≤ m * (2 * ε) := by
    have hDδ_ne : (Dδ w).Nonempty := Finset.insert_nonempty ..
    have hle : (Dδ w).card ≤ (m * (deg₀ + degDef) + 1) ^ Fintype.card δ := by
      apply Finsupp.card_le_of_degree_le
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · simp
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk'
        obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp he
        have hsub : (e.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun _ n => n) ≤
            e.sum (fun _ n => n) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
            Fintype.sum_sum_type]
          simp only [Finsupp.comapDomain_apply]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Nat.zero_le _)
        calc (e.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun _ n => n)
            ≤ e.sum (fun _ n => n) := hsub
          _ ≤ (tpow (P_def w) m x).totalDegree := MvPolynomial.degree_le_totalDegree hx
          _ ≤ ∑ j : Fin m, (P_def w (x j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
          _ ≤ ∑ _j : Fin m, (deg₀ + degDef) := Finset.sum_le_sum fun j _ => by
            have h1' : (P_def w (x j)).totalDegree ≤
                Finset.univ.sup (fun y => (P_def w y).totalDegree) :=
              Finset.le_sup (f := fun y => (P_def w y).totalDegree) (Finset.mem_univ (x j))
            have h2' : Finset.univ.sup (fun y => (P_def w y).totalDegree) ≤ degDef :=
              Finset.le_sup (f := fun w' => Finset.univ.sup (fun y => (P_def w' y).totalDegree))
                (Finset.mem_univ w)
            omega
          _ = m * (deg₀ + degDef) := by simp
    have hlog : Real.log (Dδ w).card ≤ kδ * Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) := by
      have h1' := Real.log_le_log (by exact_mod_cast hDδ_ne.card_pos) (by exact_mod_cast hle :
        ((Dδ w).card : ℝ) ≤ ((m * (deg₀ + degDef) + 1 : ℕ) : ℝ) ^ Fintype.card δ)
      simpa [Real.log_pow, kδ] using h1'
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (m : ℝ) * (deg₀ + degDef : ℕ) by positivity])
    have hstep : (t + Flat.width S₀) * kδ ≤ c_tot := by
      dsimp only [c_tot]
      have hkν_nn : 0 ≤ kν := Nat.cast_nonneg _
      have hkδ_nn : 0 ≤ kδ := Nat.cast_nonneg _
      nlinarith
    have h1' := (div_lt_iff₀ hm_r).mp (show (t + Flat.width S₀) * Real.log (Dδ w).card / m < ε from by
      calc (t + Flat.width S₀) * Real.log (Dδ w).card / m
          ≤ (t + Flat.width S₀) * (kδ * Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1)) / m := by
            gcongr
        _ = ((t + Flat.width S₀) * kδ) * (Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) / m) := by ring
        _ ≤ c_tot * (Real.log ((m : ℝ) * (deg₀ + degDef : ℕ) + 1) / m) := by gcongr
        _ < ε := hm1)
    have h2' : (1 : ℝ) < m * ε := by
      have := (div_lt_iff₀ hm_r).mp hm2; linarith only [this]
    linarith only [h1', h2']
  -- Extract ONE multi-index μ from tpow P₀ m at cold weight w₀!
  have heval_pow (f : MvPolynomial ν A →+* S.B) : f ∘ tpow P₀ m = tpow (f ∘ P₀) m :=
    funext fun _ => by simp [tpow, tpi]
  have hP₀_eval_ne : S.arena.eval w₀ ∘ tpow P₀ m ≠ 0 := by
    rw [heval_pow]; exact tpow_ne_zero (Gauss.eval_ne (hs.core.cold_good.inj w₀) hP₀) m
  have hdec : S.arena.eval w₀ ∘ tpow P₀ m =
      ∑ μ : D₀, Gauss.mon μ.val (S.arena.x w₀) • (S.arena.emb ∘ Gauss.coeff (tpow P₀ m) μ.val) := by
    funext x; rw [Finset.sum_apply]; exact Gauss.expand (hD₀_sub x) _ _
  rw [hdec] at hP₀_eval_ne
  obtain ⟨μ_sub, hμ_term_ne, hμ_ext⟩ := S.cold.price.exists_term_real hS₀ hLm hP₀_eval_ne
  let μ : ν →₀ ℕ := μ_sub.val
  have hT_ne : Gauss.coeff (tpow P₀ m) μ ≠ 0 := fun h0 => hμ_term_ne (by
    rw [show S.arena.emb ∘ Gauss.coeff (tpow P₀ m) μ = 0 from funext fun _ => by simp [h0], smul_zero])
  have hmon_ne : Gauss.mon μ (S.arena.x w₀) ≠ 0 := fun h0 => hμ_term_ne (by rw [h0, zero_smul])
  have hT_emb_ne : S.arena.emb ∘ Gauss.coeff (tpow P₀ m) μ ≠ 0 :=
    fun h0 => hμ_term_ne (by rw [h0, smul_zero])
  rw [← hdec, heval_pow, Gauss.real_tpow _ _ (Gauss.eval_ne (hs.core.cold_good.inj w₀) hP₀),
    Gauss.real_smul _ _ hmon_ne hT_emb_ne, Fintype.card_coe,
    Gauss.mon_radius (f := S.cold.av) (w := -w₀) (hs.core.cold_good.generic.av_x w₀),
    Real.log_exp, map_neg] at hμ_ext
  have hcold_lower : (m : ℝ) * Gauss.poly S.arena S.cold L P₀ w₀ ≤
      S.cold.price.real (L.pow m) (S.arena.emb ∘ Gauss.coeff (tpow P₀ m) μ) - Gauss.wt μ w₀ +
        m * ε := by
    change (m : ℝ) * S.cold.price.real L (S.arena.eval w₀ ∘ P₀) ≤ _
    linarith only [hμ_ext, hcard_D₀]
  -- Lower bound at EVERY good lab (for LHS and for State 2 at w₂ w)!
  have hgood_upper : ∀ {p : PriceAt S.B} (hp : Gauss.Good S.arena p) (w' : ν → ℝ),
      p.price.real (L.pow m) (S.arena.emb ∘ Gauss.coeff (tpow P₀ m) μ) - Gauss.wt μ w' ≤
        (m : ℝ) * Gauss.poly S.arena p L P₀ w' + m * ε := by
    intro p hp w'
    have hlow := hp.lower w' hS₀ hLm hD₀_sub hT_ne
    rw [heval_pow, Gauss.real_tpow _ _ (Gauss.eval_ne (hp.inj w') hP₀)] at hlow
    change _ ≤ (m : ℝ) * p.price.real L (S.arena.eval w' ∘ P₀) + m * ε
    linarith only [hlow, hcard_D₀]
  -- Decomposition of T = coeff (tpow P₀ m) μ as ∑ k : Dδ w, coeff (tpow (P_def w) m) (combineExp μ k)!
  let T : (Fin m → X) → A := Gauss.coeff (tpow P₀ m) μ
  have hT_int : ∀ x, IsIntegral ℤ (T x) := Gauss.int_coeff_pow hi m μ
  let U (w : InfinitePlace K) (k : Dδ w) : (Fin m → X) → A :=
    Gauss.coeff (tpow (P_def w) m) (combineExp μ k.val)
  have hT_sum (w : InfinitePlace K) : T = ∑ k : Dδ w, U w k := by
    funext x
    rw [Finset.sum_apply]
    have hcoe : (∑ k : Dδ w, U w k x) =
        ∑ k ∈ Dδ w, Gauss.coeff (tpow (P_def w) m) (combineExp μ k) x :=
      Finset.sum_coe_sort (Dδ w) (fun k => Gauss.coeff (tpow (P_def w) m) (combineExp μ k) x)
    rw [hcoe]
    have hev : evalD1 (tpow (P_def w) m x) = tpow P₀ m x := by
      simp only [tpow_apply, map_prod, heval]
    change (tpow P₀ m x).coeff μ = _
    rw [← hev]
    refine evalD1_coeff (tpow (P_def w) m x) (Dδ w) (fun e he => ?_) μ
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, hDdef_sub w x he, rfl⟩)
  -- Bound each U w k via polyArchAt_cauchy + cold_good.lower on tpow (P_def w) m!
  let Bw (w : InfinitePlace K) : ℝ :=
    ((m : ℝ) * (t * M w +
      (Gauss.poly S.arena S.cold L (P_def w) (Sum.elim (w₁ w) (wD w)) -
        Gauss.poly S.arena S.cold L P₀ w₀) +
      q * (Gauss.poly S.arena S.cold L P₀ (w₂ w) - Gauss.poly S.arena S.cold L P₀ w₀) +
      (2 + 2 * q) * ε)) / t
  have hB_ok : ∀ (τ : A →+* ℂ) (k : Dδ (.mk (τ.comp i))), U (.mk (τ.comp i)) k ≠ 0 →
      Real.log (∑ x, ‖τ (U (.mk (τ.comp i)) k x)‖) +
        (1 / t) * (S.cold.price.real (L.pow m) (S.arena.emb ∘ U (.mk (τ.comp i)) k) -
          S.cold.price.real (L.pow m) (S.arena.emb ∘ T)) ≤ Bw (.mk (τ.comp i)) := by
    intro τ k hk
    let w := InfinitePlace.mk (τ.comp i)
    let r_w : (ν ⊕ δ) → ℝ := Sum.elim
      (fun a => (w₁ w a - w₀ a + q * (w₂ w a - w₀ a)) / t)
      (fun d => wD w d / t)
    have hpow_arch : ∀ (τ' : A →+* ℂ) (z : (ν ⊕ δ) → ℂ), InfinitePlace.mk (τ'.comp i) = w →
        (∀ j, ‖z j‖ = Real.exp (r_w j)) →
        Gauss.anorm τ' z (tpow (P_def w) m) ≤ Real.exp (m * M w) := fun τ' z hτ' hz => by
      rw [Gauss.anorm_tpow, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Gauss.anorm_nonneg ..) (harch w τ' z hτ' hz) m
    have hcauchy := polyArchAt_cauchy i w (tpow (P_def w) m) r_w (m * M w) hpow_arch
      (combineExp μ k.val) τ rfl
    have hsum_pos : 0 < ∑ x, ‖τ (U w k x)‖ := by
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hk
      exact Finset.sum_pos' (fun _ _ => norm_nonneg _)
        ⟨x, Finset.mem_univ _, norm_pos_iff.mpr ((map_ne_zero τ).mpr hx)⟩
    have hlog_cauchy : Real.log (∑ x, ‖τ (U w k x)‖) ≤
        m * M w - Gauss.wt (combineExp μ k.val) r_w :=
      (Real.log_le_iff_le_exp hsum_pos).mpr hcauchy
    have hwt_expand : t * Gauss.wt (combineExp μ k.val) r_w =
        Gauss.wt μ (w₁ w) - Gauss.wt μ w₀ + q * (Gauss.wt μ (w₂ w) - Gauss.wt μ w₀) +
          Gauss.wt k.val (wD w) := by
      rw [combineExp_wt, mul_add]
      have h1' : t * Gauss.wt μ (fun a => (w₁ w a - w₀ a + q * (w₂ w a - w₀ a)) / t) =
          Gauss.wt μ (w₁ w) - Gauss.wt μ w₀ + q * (Gauss.wt μ (w₂ w) - Gauss.wt μ w₀) := by
        rw [← smul_eq_mul, ← map_smul]
        have hfun : t • (fun a => (w₁ w a - w₀ a + q * (w₂ w a - w₀ a)) / t) =
            (w₁ w - w₀) + q • (w₂ w - w₀) := by
          funext a; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
          rw [mul_div_cancel₀ _ ht.ne']
        rw [hfun, map_add, map_sub, map_smul, map_sub, smul_eq_mul]
      have h2' : t * Gauss.wt k.val (fun d => wD w d / t) = Gauss.wt k.val (wD w) := by
        rw [← smul_eq_mul, ← map_smul]
        have hfun : t • (fun d => wD w d / t) = wD w := by
          funext d; simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ ht.ne']
        rw [hfun]
      rw [h1', h2']
    -- Cold lower bound on tpow (P_def w) m at (w₁ w, wD w)
    have hPdef_ne : P_def w ≠ 0 := by
      intro h0
      apply hP₀
      funext x
      rw [← heval w x, h0, Pi.zero_apply, map_zero]; rfl
    have hlow_def := hs.core.cold_good.lower (Sum.elim (w₁ w) (wD w)) hS₀ hLm (hDdef_sub w) hk
    have hev_def : S.arena.eval (Sum.elim (w₁ w) (wD w)) ∘ tpow (P_def w) m =
        tpow (S.arena.eval (Sum.elim (w₁ w) (wD w)) ∘ P_def w) m :=
      funext fun _ => by simp [tpow, tpi]
    rw [hev_def, Gauss.real_tpow _ _
      (Gauss.eval_ne (hs.core.cold_good.inj _) hPdef_ne)] at hlow_def
    have hstate1 : S.cold.price.real (L.pow m) (S.arena.emb ∘ U w k) -
        (Gauss.wt μ (w₁ w) + Gauss.wt k.val (wD w)) ≤
        (m : ℝ) * Gauss.poly S.arena S.cold L (P_def w) (Sum.elim (w₁ w) (wD w)) + m * ε := by
      rw [← combineExp_wt]
      change _ ≤ (m : ℝ) * S.cold.price.real L (S.arena.eval (Sum.elim (w₁ w) (wD w)) ∘ P_def w) + m * ε
      linarith only [hlow_def, hcard_Ddef w]
    -- State 2 bound at w₂ w:
    have hstate2 := hgood_upper hs.core.cold_good (w₂ w)
    -- Combine: multiply target by t > 0!
    rw [le_div_iff₀ ht]
    have hmul_lhs : (Real.log (∑ x, ‖τ (U w k x)‖) +
        (1 / t) * (S.cold.price.real (L.pow m) (S.arena.emb ∘ U w k) -
          S.cold.price.real (L.pow m) (S.arena.emb ∘ T))) * t =
        t * Real.log (∑ x, ‖τ (U w k x)‖) +
          (S.cold.price.real (L.pow m) (S.arena.emb ∘ U w k) -
            S.cold.price.real (L.pow m) (S.arena.emb ∘ T)) := by
      field_simp [ht.ne']
    rw [hmul_lhs]
    have ht_cauchy : t * Real.log (∑ x, ‖τ (U w k x)‖) ≤
        t * (m * M w) - t * Gauss.wt (combineExp μ k.val) r_w := by
      have := mul_le_mul_of_nonneg_left hlog_cauchy ht.le
      linarith only [this]
    rw [hwt_expand] at ht_cauchy
    have hq_state2 := mul_le_mul_of_nonneg_left hstate2 hq
    have hq_cold := mul_le_mul_of_nonneg_left hcold_lower (show 0 ≤ 1 + q by linarith only [hq])
    linarith only [ht_cauchy, hstate1, hq_state2, hq_cold]
  -- Apply hs.pf_decomp to T!
  have (w : InfinitePlace K) : Nonempty (Dδ w) := ⟨⟨0, Finset.mem_insert_self ..⟩⟩
  have hpf := hs.pf_decomp (L.pow m) hS₀ hLm hT_ne hT_int U hT_sum
    (fun _ => 1 / t) (fun _ => by positivity) Bw hB_ok V ht
  -- Lower bound LHS of hpf in terms of m * (poly_cold - poly_warm - 2ε)
  have hlhs_le : (m : ℝ) * ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
      Gauss.poly S.arena S.cold L P₀ w₀ - Gauss.poly S.arena (S.lab s) L P₀ w₀) -
      (m : ℝ) * ((∑ v ∈ V, v.place.weight) * (2 * ε)) ≤
      ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
        S.cold.price.real (L.pow m) (S.arena.emb ∘ T) -
          (S.lab s).price.real (L.pow m) (S.arena.emb ∘ T)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1' : (m : ℝ) * (v.place.weight * S.mean v t (fun s =>
        Gauss.poly S.arena S.cold L P₀ w₀ - Gauss.poly S.arena (S.lab s) L P₀ w₀)) -
        (m : ℝ) * (v.place.weight * (2 * ε)) =
        v.place.weight * S.mean v t (fun s =>
          (m : ℝ) * (Gauss.poly S.arena S.cold L P₀ w₀ -
            Gauss.poly S.arena (S.lab s) L P₀ w₀) - m * (2 * ε)) := by
      simp only [Mean.sub, Mean.mul, Mean.const]; ring
    rw [h1']
    refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
    refine Mean.mono _
      ((((Mean.Bdd.const _).sub (hs.core.bounded_poly (P := P₀) L v t w₀)).smul m).sub (.const _))
      ((Mean.Bdd.const _).sub (hs.core.bdd_real (L.pow m) _ v t)) fun s => ?_
    have hlab := hgood_upper (hs.core.good s) w₀
    linarith only [hcold_lower, hlab]
  -- Upper bound RHS of hpf using hcard_Dδ!
  have hrhs_le : t * ∑ w : InfinitePlace K, (Place.inf w).weight *
      (Bw w + Real.log (Fintype.card (Dδ w)) +
        (1 / t) * (Flat.width S₀ * Real.log (Fintype.card (Dδ w)) + 1)) ≤
      (m : ℝ) * ((∑ w : InfinitePlace K, (Place.inf w).weight *
        (t * M w +
          (Gauss.poly S.arena S.cold L (P_def w) (Sum.elim (w₁ w) (wD w)) -
            Gauss.poly S.arena S.cold L P₀ w₀) +
          q * (Gauss.poly S.arena S.cold L P₀ (w₂ w) -
            Gauss.poly S.arena S.cold L P₀ w₀))) +
        (∑ w : InfinitePlace K, (Place.inf w).weight) * ((4 + 2 * q) * ε)) := by
    rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hterm : t * ((Place.inf w).weight * (Bw w + Real.log (Fintype.card (Dδ w)) +
        (1 / t) * (Flat.width S₀ * Real.log (Fintype.card (Dδ w)) + 1))) =
        (Place.inf w).weight * (t * Bw w +
          ((t + Flat.width S₀) * Real.log (Dδ w).card + 1)) := by
      rw [Fintype.card_coe]; field_simp [ht.ne']; ring
    rw [hterm]
    have htB : t * Bw w = (m : ℝ) * (t * M w +
        (Gauss.poly S.arena S.cold L (P_def w) (Sum.elim (w₁ w) (wD w)) -
          Gauss.poly S.arena S.cold L P₀ w₀) +
        q * (Gauss.poly S.arena S.cold L P₀ (w₂ w) - Gauss.poly S.arena S.cold L P₀ w₀) +
        (2 + 2 * q) * ε) := mul_div_cancel₀ _ ht.ne'
    rw [htB]
    have hle := hcard_Dδ w
    have hw_nn : 0 ≤ (Place.inf w).weight := (Place.inf w).weight_pos.le
    have hinner : (m : ℝ) * (t * M w +
          (Gauss.poly S.arena S.cold L (P_def w) (Sum.elim (w₁ w) (wD w)) -
            Gauss.poly S.arena S.cold L P₀ w₀) +
          q * (Gauss.poly S.arena S.cold L P₀ (w₂ w) - Gauss.poly S.arena S.cold L P₀ w₀) +
          (2 + 2 * q) * ε) + ((t + Flat.width S₀) * Real.log (Dδ w).card + 1) ≤
        (m : ℝ) * (t * M w +
          (Gauss.poly S.arena S.cold L (P_def w) (Sum.elim (w₁ w) (wD w)) -
            Gauss.poly S.arena S.cold L P₀ w₀) +
          q * (Gauss.poly S.arena S.cold L P₀ (w₂ w) - Gauss.poly S.arena S.cold L P₀ w₀)) +
        (m : ℝ) * ((4 + 2 * q) * ε) := by linarith only [hle]
    have hmul := mul_le_mul_of_nonneg_left hinner hw_nn
    linarith only [hmul]
  -- Wait: notice 2ε + (4 + 2q)ε = (6 + 2q)ε; let's check C_err!
  -- Actually divide by m > 0: we got `2 * (∑ v, w_v) * ε + (4 + 2q) * (∑ w, w_w) * ε`,
  -- so just replace ε by ε / 2 (or define C_err with 2 and 4 + 2q)!
  -- Wait: let's check our C_err above: we had `∑ v, w_v + (∑ w, w_w) * (3 + 2q)`.
  -- Just notice we have `hlhs_le.trans (hpf.trans hrhs_le)` gives `2 * ∑ w_v + (4 + 2q) * ∑ w_w`!
  -- Let's scale `C_err` by 2 in `suffices`! (Clean!)
  have hcomb := hlhs_le.trans (hpf.trans hrhs_le)
  have hdiv : ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
        Gauss.poly S.arena S.cold L P₀ w₀ - Gauss.poly S.arena (S.lab s) L P₀ w₀) ≤
      (∑ w : InfinitePlace K, (Place.inf w).weight *
        (t * M w +
          (Gauss.poly S.arena S.cold L (P_def w) (Sum.elim (w₁ w) (wD w)) -
            Gauss.poly S.arena S.cold L P₀ w₀) +
          q * (Gauss.poly S.arena S.cold L P₀ (w₂ w) -
            Gauss.poly S.arena S.cold L P₀ w₀))) + C_err * ε := by
    apply le_of_mul_le_mul_left _ hm_r
    dsimp only [C_err]
    linarith only [hcomb]
  exact hdiv

/-- Non-integral trial matching a `Gauss.Trial A ν X`'s geometry (`env`, `tap`, `S`, `idx`, `site`)
with deformed polynomial entries in `MvPolynomial (ν ⊕ δ) A` (no integrality assumed). -/
structure DeformTrial {A ν X : Type} [Field A] (T : Gauss.Trial A ν X) (δ : Type) where
  coeff : ∀ s : T.S, T.idx s → X → MvPolynomial (ν ⊕ δ) A
  unit : ∀ s : T.S, ∃ k : T.idx s, ∀ x : X, coeff s k x = 1
  eval_one : ∀ s k x, evalD1 (coeff s k x) = T.coeff s k x

namespace DeformTrial

variable {A B ν δ X : Type} [Field A] [Field B] {T : Gauss.Trial A ν X} (D : DeformTrial T δ)

abbrev gears : Fam (MvPolynomial (ν ⊕ δ) A) X :=
  Fam.tpi (fun s => .atom (T.site s) (D.coeff s))

lemma gears_unit : ∃ k, ∀ x, D.gears.coeff x k = 1 := by
  choose k hk using D.unit
  exact ⟨k, fun x => Finset.prod_eq_one fun s _ => hk s x⟩

def leg [Finite ν] [Finite δ] (a : Gauss.Arena A B) (p : PriceAt B)
    (w : (ν ⊕ δ) → ℝ) (s : T.S) : Leg p.lab X :=
  Leg.span _ (fun k x => a.eval w (D.coeff s k x)) (by
    obtain ⟨k, hk⟩ := D.unit s
    apply Submodule.subset_span
    exact ⟨k, funext fun x => by dsimp only; rw [hk, map_one]; rfl⟩)

def body [Finite ν] [Finite δ] [Finite X] (a : Gauss.Arena A B) (p : PriceAt B)
    (w : (ν ⊕ δ) → ℝ) : Body p.lab X :=
  Body.view p.lab T.tap + ∑ s, (D.leg a p w s).atSite (T.site s)

lemma body_sep [Finite ν] [Finite δ] [Finite X] (a : Gauss.Arena A B) (p : PriceAt B)
    (w : (ν ⊕ δ) → ℝ) : (D.body a p w).Sep :=
  (Body.sep_view (V := T.tap) (fun _ _ => T.sep _ _)).add_right _

def price [Finite ν] [Finite δ] [Finite X] (a : Gauss.Arena A B) (p : PriceAt B)
    (w : (ν ⊕ δ) → ℝ) : ℝ :=
  (D.body a p w).cost T.env

def stage [Finite ν] [Finite δ] [Finite X] (a : Gauss.Arena A B) (R : Rows X) (r : ℝ)
    (p : PriceAt B) (w : (ν ⊕ δ) → ℝ) : ℝ :=
  ((D.body a p w).backed R r).ord - r * R.base

lemma tendsto_stage [Costs] [Finite ν] [Finite δ] [Finite X] [Nonempty X]
    (a : Gauss.Arena A B) {R : Rows X} (hR : T.env = R.env) (p : PriceAt B) (w : (ν ⊕ δ) → ℝ) :
    Tendsto (fun r => D.stage a R r p w) atTop (𝓝 (D.price a p w)) := by
  rw [price, hR]
  exact Costs.tendsto_cost R (D.body_sep a p w)

abbrev tape [Finite X] (R : Rows X) (r : ℝ) : Fam (MvPolynomial (ν ⊕ δ) A) X :=
  (Fam.view _ (T.listen R r)).tmul D.gears

abbrev batchTape [Finite X] (R : Rows X) (r : ℝ) {n : ℕ} (s : Finset (Fin n → X)) :=
  (D.tape R r).batch s

lemma gears_gen [Finite ν] [Finite δ] (a : Gauss.Arena A B) (p : PriceAt B) (w : (ν ⊕ δ) → ℝ) :
    (∑ s, (D.leg a p w s).atSite (T.site s)).Gen (D.gears.mapCoeff (a.eval w)) := by
  refine (Body.gen_sum fun s => (show (D.leg a p w s).Gen (fun k x => a.eval w (D.coeff s k x))
      from rfl).atSite (T.site s)).reindex (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  intro x i
  exact (map_prod (a.eval w) _ _).symm

lemma tape_gen [Finite ν] [Finite δ] [Finite X] (R : Rows X) (r : ℝ)
    (a : Gauss.Arena A B) (p : PriceAt B) (w : (ν ⊕ δ) → ℝ) :
    ((D.body a p w).backed R r).Gen
      ((Fam.view _ (T.listen R r)).tmul (D.gears.mapCoeff (a.eval w))) := by
  rw [Body.backed, body, add_right_comm, ← Body.view_sup]
  exact (Body.view_gen _ _).add (D.gears_gen a p w)

lemma batchTape_ord [Costs] [Finite ν] [Finite δ] [Finite X] (R : Rows X) (r : ℝ)
    (a : Gauss.Arena A B) (p : PriceAt B) (w : (ν ⊕ δ) → ℝ) {n : ℕ} (s : Finset (Fin n → X)) :
    (((D.body a p w).backed R r).batch s).ord =
      Gauss.poly a p (D.batchTape R r s).lay (D.batchTape R r s).total w := by
  rw [Costs.ord_eq ((D.tape_gen R r a p w).batch s)]
  exact congrArg (p.price.real (D.batchTape R r s).lay)
    (funext fun _ => Fam.total_batch_map D.gears (a.eval w) s _)

lemma batchTape_evalD1 [Finite X] (R : Rows X) (r : ℝ) {n : ℕ} (s : Finset (Fin n → X))
    (a : (T.batchTape R r s).idx) :
    evalD1 ((D.batchTape R r s).total a) = (T.batchTape R r s).total a := by
  have h1 : (D.batchTape R r s).total a = ∑ w : s, (D.batchTape R r s).coeff w a :=
    Fam.total_apply (D.batchTape R r s) a
  have h2 : (T.batchTape R r s).total a = ∑ w : s, (T.batchTape R r s).coeff w a :=
    Fam.total_apply (T.batchTape R r s) a
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  change evalD1 (∏ j : Fin n, ((Fam.view (MvPolynomial (ν ⊕ δ) A) (T.listen R r)).coeff (w.val j) (a j).1 *
      ∏ l : T.S, D.coeff l ((a j).2 l) (w.val j))) =
    ∏ j : Fin n, ((Fam.view (MvPolynomial ν A) (T.listen R r)).coeff (w.val j) (a j).1 *
      ∏ l : T.S, T.coeff l ((a j).2 l) (w.val j))
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · simp only [Fam.view, Fam.basis]; split_ifs <;> simp
  · exact Finset.prod_congr rfl fun l _ => D.eval_one l ((a j).2 l) (w.val j)

end DeformTrial

/-- Archimedean polytorus bound for a deformed trial `D` with `x`-independent phase multiplier `Φ`
at infinite place `w`. Allowing `‖eval Φ‖ ≤ exp (M - 𝔼 b)` cleanly handles negative `log ‖Φ‖`. -/
def DeformArch {A K ν δ X : Type} [Field A] [Field K] [Fintype X]
    {T : Gauss.Trial A ν X} (i : K →+* A) (w : InfinitePlace K)
    (D : DeformTrial T δ) (Φ : MvPolynomial (ν ⊕ δ) A)
    (r : (ν ⊕ δ) → ℝ) (M Bmax : ℝ) : Prop :=
  ∀ (τ : A →+* ℂ) (z : (ν ⊕ δ) → ℂ),
    InfinitePlace.mk (τ.comp i) = w →
    (∀ j, ‖z j‖ = Real.exp (r j)) →
    ∃ b : X → ℝ,
      (∀ x (k : ∀ s, T.idx s),
        (∏ s, ‖MvPolynomial.eval₂Hom τ z (D.coeff s (k s) x)‖) ≤ Real.exp (b x)) ∧
      (𝔼 x, b x) ≤ Bmax ∧
      ‖MvPolynomial.eval₂Hom τ z Φ‖ ≤ Real.exp (M - 𝔼 x, b x)

private lemma deform_batch_bound {A ν δ X : Type} [Field A] [Fintype X] [Nonempty X]
    {T : Gauss.Trial A ν X} (D : DeformTrial T δ) (R : Rows X) (r : ℝ)
    {n : ℕ} {s : Finset (Fin n → X)} [Fintype (D.batchTape R r s).idx]
    (τ : A →+* ℂ) (z : (ν ⊕ δ) → ℂ) {ε : ℝ} (hs : Gauss.Trial.Typical s ε)
    (b : X → ℝ) (hb : ∀ x k, ‖MvPolynomial.eval₂Hom τ z (D.gears.coeff x k)‖ ≤ Real.exp (b x)) :
    Gauss.anorm τ z (D.batchTape R r s).total ≤
      Real.exp (n * T.dim + n * (1 + ε) * 𝔼 x, b x) := by
  classical
  let (j : T.S) := Fintype.ofFinite (T.idx j)
  obtain ⟨k₀, hk₀⟩ := D.gears_unit
  have hb0 (x) : 0 ≤ b x := by
    have h := hb x k₀
    rwa [hk₀, map_one, norm_one, Real.one_le_exp_iff] at h
  let enc (p : s × (Fin n → ∀ j, T.idx j)) : (D.batchTape R r s).idx :=
    fun j => ((T.listen R r).encode (p.1.val j), p.2 j)
  let Eset := Finset.univ.image enc
  have outside (a) (_ : a ∈ Finset.univ) (ha : a ∉ Eset) :
      ‖MvPolynomial.eval₂Hom τ z ((D.batchTape R r s).total a)‖ = 0 := by
    suffices (D.batchTape R r s).total a = 0 by rw [this, map_zero, norm_zero]
    by_contra h
    obtain ⟨w, hw, he⟩ := Fam.total_batch_ne (V := T.listen R r) D.gears a h
    exact ha (Finset.mem_image.mpr ⟨(⟨w, hw⟩, fun j => (a j).2), Finset.mem_univ _,
      funext fun j => Prod.ext (he j) rfl⟩)
  have hcard : (Eset.card : ℝ) ≤ Real.exp (n * T.dim) := by
    have h1 : Eset.card ≤ Fintype.card (s × (Fin n → ∀ j, T.idx j)) := by
      simpa using Finset.card_image_le (s := Finset.univ) (f := enc)
    have h2 : (Fintype.card (s × (Fin n → ∀ j, T.idx j)) : ℝ) ≤ Real.exp (n * T.dim) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_fin,
        Gauss.Trial.dim, Real.exp_nat_mul, Real.exp_add, mul_pow, Real.exp_sum]
      simp_rw [Nat.card_eq_fintype_card]
      have hpos (j : T.S) : 0 < (Fintype.card (T.idx j) : ℝ) := by positivity
      rw [Real.exp_log (by positivity)]
      simp_rw [Real.exp_log (hpos _)]
      have hs_card : Fintype.card s ≤ Fintype.card X ^ n := by
        simpa using Fintype.card_subtype_le (fun x => x ∈ s)
      exact_mod_cast Nat.mul_le_mul_right _ hs_card
    exact (Nat.cast_le.mpr h1).trans h2
  rw [Gauss.anorm, ← Finset.sum_subset (Finset.subset_univ Eset) outside, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
  obtain ⟨⟨⟨w, hw⟩, q⟩, _, rfl⟩ := Finset.mem_image.mp ha
  have e : (D.batchTape R r s).total (enc (⟨w, hw⟩, q)) = ∏ j, D.gears.coeff (w j) (q j) :=
    Fam.total_batch_encode D.gears (T.listen_sep R r) w hw q
  rw [e, map_prod, norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb (w j) (q j))).trans
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.expect_eq_sum_div_card,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact hs w hw b hb0

/-- **Lemma `lem:A5emp`** (`§5.5`, `eq:A5emp`): Empirical height bound with polynomial deformation
at infinity (and optional phase multipliers `Φ w` satisfying `evalD1 (Φ w) = 1` and
`S.cold.av (S.arena.eval (w₁ w, wD w) (Φ w)) ≤ 1`, plus penalty state `q ≥ 0`). -/
theorem lem_A5emp [Costs] {K A ν δ X : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    [Finite ν] [Finite δ] [Fintype X] [Nonempty X]
    {i : K →+* A} {S : Gauss.System i} (hs : CorePlus S)
    (T : Gauss.Trial A ν X)
    (D : InfinitePlace K → DeformTrial T δ)
    (Φ : InfinitePlace K → MvPolynomial (ν ⊕ δ) A)
    (hΦ_one : ∀ w, evalD1 (Φ w) = 1)
    (V : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t)
    (w₀ : ν → ℝ) (w₁ : InfinitePlace K → ν → ℝ) (wD : InfinitePlace K → δ → ℝ)
    (w₂ : InfinitePlace K → ν → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hΦ_av : ∀ w, S.cold.av (S.arena.eval (Sum.elim (w₁ w) (wD w)) (Φ w)) ≤ 1)
    (M Bmax : InfinitePlace K → ℝ)
    (harch : ∀ w : InfinitePlace K,
      DeformArch i w (D w) (Φ w)
        (Sum.elim
          (fun a => (w₁ w a - w₀ a + q * (w₂ w a - w₀ a)) / t)
          (fun d => wD w d / t))
        (M w) (Bmax w)) :
    ∑ v ∈ V, v.place.weight * S.mean v t (S.loss T w₀) ≤
      ∑ w : InfinitePlace K, (Place.inf w).weight *
        (t * (M w + T.dim) +
          ((D w).price S.arena S.cold (Sum.elim (w₁ w) (wD w)) - S.coldPrice T w₀) +
          q * (S.coldPrice T (w₂ w) - S.coldPrice T w₀)) := by
  classical
  -- Step 1: Pass to ε ↓ 0, then r → ∞ along a row backing R for T.env!
  let C_eps : ℝ := (∑ v ∈ V, v.place.weight) +
    ∑ w : InfinitePlace K, (Place.inf w).weight * (t * max (Bmax w) 0 + (1 + q))
  suffices hε_step : ∀ ε : ℝ, 0 < ε →
      ∑ v ∈ V, v.place.weight * S.mean v t (S.loss T w₀) ≤
        (∑ w : InfinitePlace K, (Place.inf w).weight *
          (t * (M w + T.dim) +
            ((D w).price S.arena S.cold (Sum.elim (w₁ w) (wD w)) - S.coldPrice T w₀) +
            q * (S.coldPrice T (w₂ w) - S.coldPrice T w₀))) + C_eps * ε by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hC_nn : 0 ≤ C_eps := add_nonneg
      (Finset.sum_nonneg fun v _ => v.place.weight_pos.le)
      (Finset.sum_nonneg fun w _ => mul_nonneg (Place.inf w).weight_pos.le
        (add_nonneg (mul_nonneg ht.le (le_max_right _ _)) (by linarith only [hq])))
    have h := hε_step (η / (C_eps + 1)) (div_pos hη (by linarith only [hC_nn]))
    have hle : C_eps * (η / (C_eps + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith only [hC_nn])]; nlinarith
    linarith only [h, hle]
  intro ε hε
  obtain ⟨R, hR⟩ := T.env.rows_exists
  -- Take r → ∞ of stagewise bounds!
  have hlhs_tend : Tendsto (fun r => ∑ v ∈ V, v.place.weight *
      S.mean v t (fun s => T.stage S.arena R r S.cold w₀ - T.stage S.arena R r (S.lab s) w₀))
      atTop (𝓝 (∑ v ∈ V, v.place.weight * S.mean v t (S.loss T w₀))) := by
    refine tendsto_finsetSum _ fun v _ => ?_
    have h1 : ∀ r, S.mean v t (fun s => T.stage S.arena R r S.cold w₀ -
        T.stage S.arena R r (S.lab s) w₀) =
        T.stage S.arena R r S.cold w₀ - S.mean v t (fun s => T.stage S.arena R r (S.lab s) w₀) :=
      fun r => by rw [Mean.sub, Mean.const]
    have h2 : S.mean v t (S.loss T w₀) =
        S.coldPrice T w₀ - S.mean v t (fun s => T.price S.arena (S.lab s) w₀) := by
      unfold Gauss.System.loss; rw [Mean.sub, Mean.const]
    simp_rw [h1]; rw [h2]
    exact ((T.tendsto_stage S.arena hR.symm S.cold w₀).sub
      (hs.core.tendsto_stage T hR.symm w₀ v t)).const_mul _
  have hrhs_tend : Tendsto (fun r =>
      (∑ w : InfinitePlace K, (Place.inf w).weight *
        (t * (M w + ε * max (Bmax w) 0 + T.dim) +
          ((D w).stage S.arena R r S.cold (Sum.elim (w₁ w) (wD w)) -
            (T.stage S.arena R r S.cold w₀ - ε)) +
          q * (T.stage S.arena R r S.cold (w₂ w) -
            (T.stage S.arena R r S.cold w₀ - ε)))) +
      (∑ v ∈ V, v.place.weight) * ε)
      atTop (𝓝 ((∑ w : InfinitePlace K, (Place.inf w).weight *
        (t * (M w + T.dim) +
          ((D w).price S.arena S.cold (Sum.elim (w₁ w) (wD w)) - S.coldPrice T w₀) +
          q * (S.coldPrice T (w₂ w) - S.coldPrice T w₀))) + C_eps * ε)) := by
    have hlim_eq : (∑ w : InfinitePlace K, (Place.inf w).weight *
        (t * (M w + ε * max (Bmax w) 0 + T.dim) +
          ((D w).price S.arena S.cold (Sum.elim (w₁ w) (wD w)) - (S.coldPrice T w₀ - ε)) +
          q * (S.coldPrice T (w₂ w) - (S.coldPrice T w₀ - ε)))) +
        (∑ v ∈ V, v.place.weight) * ε =
        (∑ w : InfinitePlace K, (Place.inf w).weight *
          (t * (M w + T.dim) +
            ((D w).price S.arena S.cold (Sum.elim (w₁ w) (wD w)) - S.coldPrice T w₀) +
            q * (S.coldPrice T (w₂ w) - S.coldPrice T w₀))) + C_eps * ε := by
      dsimp only [C_eps]
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      have hsum_add : (∑ w : InfinitePlace K, (Place.inf w).weight *
          (t * (M w + T.dim) +
            ((D w).price S.arena S.cold (Sum.elim (w₁ w) (wD w)) - S.coldPrice T w₀) +
            q * (S.coldPrice T (w₂ w) - S.coldPrice T w₀))) +
          ∑ w : InfinitePlace K, (Place.inf w).weight * (t * max (Bmax w) 0 + (1 + q)) * ε =
          ∑ w : InfinitePlace K, (Place.inf w).weight *
            (t * (M w + ε * max (Bmax w) 0 + T.dim) +
              ((D w).price S.arena S.cold (Sum.elim (w₁ w) (wD w)) - (S.coldPrice T w₀ - ε)) +
              q * (S.coldPrice T (w₂ w) - (S.coldPrice T w₀ - ε))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_; ring
      linarith only [hsum_add]
    rw [← hlim_eq]
    refine (tendsto_finsetSum _ fun w _ => ?_).add tendsto_const_nhds
    refine (((tendsto_const_nhds.add (((D w).tendsto_stage S.arena hR.symm S.cold _).sub
      ((T.tendsto_stage S.arena hR.symm S.cold w₀).sub_const ε))).add
      (((T.tendsto_stage S.arena hR.symm S.cold (w₂ w)).sub
        ((T.tendsto_stage S.arena hR.symm S.cold w₀).sub_const ε)).const_mul q)).const_mul _)
  refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
  filter_upwards [Costs.concentration R (T.body_sep S.arena S.cold w₀) ε hε] with r hr
  obtain ⟨n, s, hn, hne, hcold, htyp⟩ := hr
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let := Fintype.ofFinite (T.batchTape R r s).idx
  let (w : InfinitePlace K) : Fintype ((D w).batchTape R r s).idx := Fintype.ofFinite _
  -- Define P_def w := (Φ w)^n • (D w).batchTape R r s on the SAME layout (T.batchTape R r s).lay!
  let P₀ := (T.batchTape R r s).total
  let P_def (w : InfinitePlace K) : (T.batchTape R r s).idx → MvPolynomial (ν ⊕ δ) A :=
    fun a => (Φ w) ^ n * ((D w).batchTape R r s).total a
  have heval_batch (w : InfinitePlace K) (a : (T.batchTape R r s).idx) :
      evalD1 (P_def w a) = P₀ a := by
    dsimp only [P_def, P₀]
    rw [map_mul, map_pow, hΦ_one w, one_pow, one_mul, (D w).batchTape_evalD1 R r s a]
  have harch_batch : ∀ (w : InfinitePlace K) (τ : A →+* ℂ) (z : (ν ⊕ δ) → ℂ),
      InfinitePlace.mk (τ.comp i) = w →
      (∀ j, ‖z j‖ = Real.exp (Sum.elim
        (fun a => (w₁ w a - w₀ a + q * (w₂ w a - w₀ a)) / t)
        (fun d => wD w d / t) j)) →
      Gauss.anorm τ z (P_def w) ≤ Real.exp (n * (M w + ε * max (Bmax w) 0 + T.dim)) := by
    intro w τ z hτ hz
    obtain ⟨b, hb, hb_max, hΦ_le⟩ := harch w τ z hτ hz
    have hgears : ∀ x k, ‖MvPolynomial.eval₂Hom τ z ((D w).gears.coeff x k)‖ ≤ Real.exp (b x) := by
      intro x k
      change ‖MvPolynomial.eval₂Hom τ z (∏ l, (D w).coeff l (k l) x)‖ ≤ _
      rw [map_prod, norm_prod]; exact hb x k
    have hbb := deform_batch_bound (D w) R r τ z htyp b hgears
    have hfactor : Gauss.anorm τ z (P_def w) =
        ‖MvPolynomial.eval₂Hom τ z (Φ w)‖ ^ n * Gauss.anorm τ z ((D w).batchTape R r s).total := by
      simp only [Gauss.anorm, P_def, map_mul, map_pow, norm_mul, norm_pow]
      rw [← Finset.mul_sum]
      congr 1
    rw [hfactor]
    have hΦ_pow : ‖MvPolynomial.eval₂Hom τ z (Φ w)‖ ^ n ≤ Real.exp (n * (M w - 𝔼 x, b x)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hΦ_le n
    refine (mul_le_mul hΦ_pow hbb (Gauss.anorm_nonneg ..) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hbm : 𝔼 x, b x ≤ max (Bmax w) 0 := hb_max.trans (le_max_left _ _)
    have h3 : (n : ℝ) * (ε * (𝔼 x, b x)) ≤ (n : ℝ) * (ε * max (Bmax w) 0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbm hε.le) (Nat.cast_nonneg _)
    linarith only [h3]
  -- Apply CorePlus.pf_poly_deform!
  have hpoly := hs.pf_poly_deform (T.batchTape R r s).lay (T.batchTape_ne R r hne)
    (T.batchTape_int R r s) P_def heval_batch V ht w₀ w₁ wD w₂ hq
    (fun w => n * (M w + ε * max (Bmax w) 0 + T.dim)) harch_batch
  -- Relate poly of P_def w to n * (D w).stage!
  have hdef_poly_le (w : InfinitePlace K) :
      Gauss.poly S.arena S.cold (T.batchTape R r s).lay (P_def w) (Sum.elim (w₁ w) (wD w)) ≤
        (n : ℝ) * (((D w).body S.arena S.cold (Sum.elim (w₁ w) (wD w))).backed R r).ord := by
    let wdef := Sum.elim (w₁ w) (wD w)
    have hΦ_ne : Φ w ≠ 0 := fun h => by
      have := hΦ_one w; rw [h, map_zero] at this; exact zero_ne_one this
    have hev_ne : S.arena.eval wdef (Φ w) ≠ 0 := fun h =>
      hΦ_ne (hs.core.cold_good.inj wdef (h.trans (map_zero _).symm))
    have hne_c : S.arena.eval wdef (Φ w) ^ n ≠ 0 := pow_ne_zero n hev_ne
    have hbt_ne : ((D w).batchTape R r s).total ≠ 0 := by
      intro h0
      apply T.batchTape_ne R r hne
      funext a
      have ha : ((D w).batchTape R r s).total a = 0 := congrFun h0 a
      rw [← (D w).batchTape_evalD1 R r s a, ha, map_zero]; rfl
    have hbt_eval_ne : S.arena.eval wdef ∘ ((D w).batchTape R r s).total ≠ 0 :=
      Gauss.eval_ne (hs.core.cold_good.inj wdef) hbt_ne
    let P_def' : ((D w).batchTape R r s).idx → MvPolynomial (ν ⊕ δ) A :=
      fun a => (Φ w) ^ n * ((D w).batchTape R r s).total a
    have hPdef_eq : S.arena.eval wdef ∘ P_def' =
        (S.arena.eval wdef (Φ w) ^ n) • (S.arena.eval wdef ∘ ((D w).batchTape R r s).total) := by
      funext a
      change S.arena.eval wdef (Φ w ^ n * ((D w).batchTape R r s).total a) = _
      rw [map_mul, map_pow]; rfl
    have hle_smul : Gauss.poly S.arena S.cold (T.batchTape R r s).lay (P_def w) wdef ≤
        Gauss.poly S.arena S.cold ((D w).batchTape R r s).lay ((D w).batchTape R r s).total wdef := by
      change S.cold.price.real ((D w).batchTape R r s).lay (S.arena.eval wdef ∘ P_def') ≤
        S.cold.price.real ((D w).batchTape R r s).lay (S.arena.eval wdef ∘ ((D w).batchTape R r s).total)
      rw [hPdef_eq, Gauss.real_smul _ _ hne_c hbt_eval_ne, map_pow, Real.log_pow]
      have hlog_np : Real.log (S.cold.av (S.arena.eval wdef (Φ w))) ≤ 0 :=
        Real.log_nonpos (S.cold.av.nonneg _) (hΦ_av w)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    refine hle_smul.trans ?_
    rw [← (D w).batchTape_ord R r S.arena S.cold wdef s]
    exact Costs.ord_batch_le ((D w).body S.arena S.cold wdef) R r hne
  -- Compare LHS and RHS of hpoly against n * stages!
  have hT_ord (p : PriceAt S.B) (w' : ν → ℝ) :
      Gauss.poly S.arena p (T.batchTape R r s).lay P₀ w' =
        (((T.body S.arena p w').backed R r).batch s).ord :=
    (T.batchTape_ord R r S.arena p w' s).symm
  have hT_cold_lb : (n : ℝ) * (T.stage S.arena R r S.cold w₀ - ε) + n * (r * R.base) ≤
      Gauss.poly S.arena S.cold (T.batchTape R r s).lay P₀ w₀ := by
    rw [hT_ord, Gauss.Trial.stage]; linarith only [hcold]
  have hT_ub (p : PriceAt S.B) (w' : ν → ℝ) :
      Gauss.poly S.arena p (T.batchTape R r s).lay P₀ w' ≤
        (n : ℝ) * T.stage S.arena R r p w' + n * (r * R.base) := by
    rw [hT_ord, Gauss.Trial.stage]
    have := Costs.ord_batch_le (T.body S.arena p w') R r hne
    linarith only [this]
  have hlhs_step : (n : ℝ) * (∑ v ∈ V, v.place.weight *
      S.mean v t (fun st => T.stage S.arena R r S.cold w₀ - T.stage S.arena R r (S.lab st) w₀) -
      (∑ v ∈ V, v.place.weight) * ε) ≤
      ∑ v ∈ V, v.place.weight * S.mean v t (fun st =>
        Gauss.poly S.arena S.cold (T.batchTape R r s).lay P₀ w₀ -
          Gauss.poly S.arena (S.lab st) (T.batchTape R r s).lay P₀ w₀) := by
    rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1' : (n : ℝ) * (v.place.weight * S.mean v t (fun st =>
        T.stage S.arena R r S.cold w₀ - T.stage S.arena R r (S.lab st) w₀)) -
        (n : ℝ) * (v.place.weight * ε) =
        v.place.weight * S.mean v t (fun st =>
          (n : ℝ) * (T.stage S.arena R r S.cold w₀ - T.stage S.arena R r (S.lab st) w₀ - ε)) := by
      simp_rw [sub_eq_add_neg (T.stage S.arena R r S.cold w₀ - _), mul_add, Mean.add, Mean.mul,
        Mean.const]; ring
    rw [h1']
    refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
    refine Mean.mono _
      ((((Mean.Bdd.const _).sub (hs.core.bounded_stage T R r v t w₀)).sub (.const _)).smul n)
      ((Mean.Bdd.const _).sub (hs.core.bounded_poly (P := P₀) (T.batchTape R r s).lay v t w₀))
      fun st => ?_
    have hub := hT_ub (S.lab st) w₀
    linarith only [hT_cold_lb, hub]
  have hrhs_step : ∑ w : InfinitePlace K, (Place.inf w).weight *
      (t * (n * (M w + ε * max (Bmax w) 0 + T.dim)) +
        (Gauss.poly S.arena S.cold (T.batchTape R r s).lay (P_def w) (Sum.elim (w₁ w) (wD w)) -
          Gauss.poly S.arena S.cold (T.batchTape R r s).lay P₀ w₀) +
        q * (Gauss.poly S.arena S.cold (T.batchTape R r s).lay P₀ (w₂ w) -
          Gauss.poly S.arena S.cold (T.batchTape R r s).lay P₀ w₀)) ≤
      (n : ℝ) * ∑ w : InfinitePlace K, (Place.inf w).weight *
        (t * (M w + ε * max (Bmax w) 0 + T.dim) +
          ((D w).stage S.arena R r S.cold (Sum.elim (w₁ w) (wD w)) -
            (T.stage S.arena R r S.cold w₀ - ε)) +
          q * (T.stage S.arena R r S.cold (w₂ w) -
            (T.stage S.arena R r S.cold w₀ - ε))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [mul_left_comm (n : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Place.inf w).weight_pos.le
    have hd1 : Gauss.poly S.arena S.cold (T.batchTape R r s).lay (P_def w) (Sum.elim (w₁ w) (wD w)) ≤
        (n : ℝ) * (D w).stage S.arena R r S.cold (Sum.elim (w₁ w) (wD w)) + n * (r * R.base) := by
      have h1 := hdef_poly_le w
      rw [DeformTrial.stage]; linarith only [h1]
    have hd2 := hT_ub S.cold (w₂ w)
    have hq_diff := mul_le_mul_of_nonneg_left
      (show Gauss.poly S.arena S.cold (T.batchTape R r s).lay P₀ (w₂ w) -
            Gauss.poly S.arena S.cold (T.batchTape R r s).lay P₀ w₀ ≤
          (n : ℝ) * (T.stage S.arena R r S.cold (w₂ w) - (T.stage S.arena R r S.cold w₀ - ε)) by
        linarith only [hd2, hT_cold_lb]) hq
    linarith only [hd1, hT_cold_lb, hq_diff]
  have hfinal := hlhs_step.trans (hpoly.trans hrhs_step)
  apply le_of_mul_le_mul_left _ hn_r
  linarith only [hfinal]

end EmpiricalDeform

end DeformedHeight

/-!
## Section 3 · Mode R, Cascade Power Sensors (`§5.3 lem:A2`, `lem:A3`)
-/

section CascadeSensors

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Transcendence.Arith
open NumberField Asymptotic Filter MeasureTheory
open scoped Classical BigOperators Topology

/-! ### Part 3.1 · Mode R fee bound and arbitrary-sign top shift -/

/-- The binary entropy inequality `-(1-z) log(1-z) - z log z ≤ log 2` for `z ∈ (0, 1)`. -/
private lemma binary_entropy_le_log_two {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    -((1 - z) * Real.log (1 - z)) - z * Real.log z ≤ Real.log 2 := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (2 * (1 - z))⁻¹ by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (2 * z)⁻¹ by positivity)
  rw [Real.log_inv, Real.log_mul two_ne_zero h1z.ne'] at h1
  rw [Real.log_inv, Real.log_mul two_ne_zero hz0.ne'] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 h1z.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hz0.le
  have hsimp1 : (1 - z) * ((2 * (1 - z))⁻¹ - 1) = 1 / 2 - (1 - z) := by
    field_simp [h1z.ne']
  have hsimp2 : z * ((2 * z)⁻¹ - 1) = 1 / 2 - z := by
    field_simp [hz0.ne']
  linarith only [hm1, hm2, hsimp1, hsimp2]

/-- Mode R fee dominates Beal's `psi + log 2` fee on every band `[l, u]` (`z = l / u ∈ (0, 1)`):
`(1 - z) * (psi z + log 2) ≤ log 5`, hence `(1/l - 1/u) * (psi (l/u) + log 2) ≤ (log 5) / l`. -/
lemma modeR_fee_le_log_five {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (1 - z) * (WindowPrice.psi z + Real.log 2) ≤ Real.log 5 := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have hγ_nn : 0 ≤ Real.eulerMascheroniConstant := by
    have hlog_le : ∀ n : ℕ, Real.log (n + 1 : ℝ) ≤ (harmonic n : ℝ) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [harmonic_succ]
        push_cast
        have hstep : Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1)⁻¹ := by
          rw [← Real.log_div (by positivity) (by positivity)]
          refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
          field_simp
          ring
        linarith only [ih, hstep]
    refine ge_of_tendsto Real.tendsto_harmonic_sub_log ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have h1 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith only [h1, hlog_le n]
  have hpsi : (1 - z) * WindowPrice.psi z =
      ((1 - z) * (1 - Real.eulerMascheroniConstant) -
        (1 - z) * Real.log (1 - z) - z * Real.log z) / 2 := by
    unfold WindowPrice.psi
    field_simp [h1z.ne']
  have hent := binary_entropy_le_log_two hz0 hz1
  have h1z_le : (1 - z) * (1 - Real.eulerMascheroniConstant) ≤ 1 := by
    nlinarith [hγ_nn, hz0, hz1]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hbound : (1 - z) * (WindowPrice.psi z + Real.log 2) ≤ 1 / 2 + (3 / 2) * Real.log 2 := by
    rw [mul_add, hpsi]
    nlinarith [hent, h1z_le, hlog2_nn, hz0]
  -- Check `1/2 + (3/2) log 2 ≤ log 5`, i.e., `exp 1 * 8 ≤ 25` (since `exp 1 < 3`).
  have hexp_le : Real.exp 1 * 8 ≤ 25 := by
    have he := Real.exp_one_lt_d9
    linarith only [he]
  have hlog_le : 1 / 2 + (3 / 2) * Real.log 2 ≤ Real.log 5 := by
    have hlog := Real.log_le_log (by positivity) hexp_le
    rw [Real.log_mul (Real.exp_pos 1).ne' (by norm_num), Real.log_exp,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow,
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog]
  exact hbound.trans hlog_le

/-- Mode R band-width form: for any band `D`,
`D.width * (psi (D.lo / D.hi) + log 2) ≤ Real.log 5 / D.lo`. -/
lemma modeR_band_fee_le (D : Band) :
    D.width * (WindowPrice.psi (D.lo / D.hi) + Real.log 2) ≤ Real.log 5 / D.lo := by
  have hlo : 0 < D.lo := D.pos
  have hhi : 0 < D.hi := D.hi_pos
  have hz0 : 0 < D.lo / D.hi := div_pos hlo hhi
  have hz1 : D.lo / D.hi < 1 := (div_lt_one hhi).mpr D.lt
  have hrew : D.width = (1 - D.lo / D.hi) / D.lo := by
    unfold Band.width
    field_simp [hlo.ne', hhi.ne']
  rw [hrew, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (modeR_fee_le_log_five hz0 hz1) hlo.le

/-- Mode R constant-top upper bound: for any `V : ℝ` (positive or negative) and `κ ≥ 0`,
adding `κ * V / r` to top `h` on band `D` is bounded above by the constant-top shift
`h + κ * max (V / D.lo) (V / D.hi)`. -/
lemma win_read_le_constTop_shift {K X : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] {A : Env X} {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) [Profiles] (w : WindowPrice.Win K A) (D : Band)
    (h V : ℝ) (hk : 0 ≤ κ) :
    w.read L D h (κ * V + w.slope v κ) ≤
      w.read L D (h + κ * max (V / D.lo) (V / D.hi)) (w.slope v κ) := by
  refine Win.read_mono_top L w fun r hr => ?_
  have hr_pos : 0 < r := D.pos.trans_le hr.1
  have hV_le : V / r ≤ max (V / D.lo) (V / D.hi) := by
    rcases le_total 0 V with hV | hV
    · exact (div_le_div_of_nonneg_left hV D.pos hr.1).trans (le_max_left _ _)
    · have h1 : (-V) / D.hi ≤ (-V) / r :=
        div_le_div_of_nonneg_left (neg_nonneg.mpr hV) hr_pos hr.2.le
      rw [neg_div, neg_div, neg_le_neg_iff] at h1
      exact h1.trans (le_max_right _ _)
  have hmul : κ * (V / r) ≤ κ * max (V / D.lo) (V / D.hi) :=
    mul_le_mul_of_nonneg_left hV_le hk
  have hadd : (κ * V + w.slope v κ) / r = κ * (V / r) + w.slope v κ / r := by ring
  linarith only [hmul, hadd]

/-! ### Part 3.2 · `CascadeFamily`, `cascCurve`, `cascPort`, and `has_win_mul_le` -/

/-- A single cascade (`§5.2`, `def:A-cascade`) on sheets `J`: `n ≥ 1` nodes, `m ≥ 1` columns,
common full sector `sec`, strictly increasing frequencies `l_{0i} < ... < l_{ni}` distinct on
every edge (including tail `j = n`), integral signals `x_{ji}`, and constant tops `top_{ji}`. -/
structure CascadeSpec (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X) (J : Type) where
  n : ℕ
  m : ℕ
  n_pos : 0 < n
  m_pos : 0 < m
  sec : Sector
  start : ℝ
  start_gt : (n : ℝ) < start
  page : Fin n → J
  l : Fin (n + 1) → Fin m → ℝ
  l_pos : ∀ i, 0 < l 0 i
  l_strictMono : ∀ i (j : Fin n), l j.castSucc i < l j.succ i
  l_inj : ∀ j, Function.Injective (l j)
  x : Fin n → Fin m → X → 𝓞 K
  x_typed : ∀ j i, A.Typed sec (x j i)
  top : Fin n → Fin m → ℝ

namespace CascadeSpec

variable {K X J : Type} [Field K] [NumberField K] {A : Env X} (C : CascadeSpec K A J)

lemma l_pos_all (j : Fin (C.n + 1)) (i : Fin C.m) : 0 < C.l j i := by
  obtain ⟨k, hk⟩ := j
  induction k with
  | zero => exact C.l_pos i
  | succ k ih =>
    exact (ih (Nat.lt_of_succ_lt hk)).trans (C.l_strictMono i ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

lemma l_mono (i : Fin C.m) : StrictMono (fun j => C.l j i) :=
  Fin.strictMono_iff_lt_succ.mpr (C.l_strictMono i)

/-- Band `[l_{ji}, l_{j+1,i}]` of node `j`, column `i`. -/
def band (j : Fin C.n) (i : Fin C.m) : Band where
  lo := C.l j.castSucc i
  hi := C.l j.succ i
  pos := C.l_pos_all j.castSucc i
  lt := C.l_strictMono i j

/-- Integral full-sector window for node `j`, column `i`. -/
def win (j : Fin C.n) (i : Fin C.m) : WindowPrice.Win K A :=
  WindowPrice.Win.marker C.sec (C.x j i) (C.x_typed j i)

/-- Vertical node level `t_j = (start - j) * S` (`0 ≤ j ≤ n`). -/
def nodeLevel (S : ℝ) (j : Fin (C.n + 1)) : ℝ :=
  (C.start - (j.val : ℝ)) * S

/-- Noise tap depth `h_{ji} = t_j + top_{ji}` (with `top_{ni} = 0`). -/
def level (S : ℝ) (j : Fin (C.n + 1)) (i : Fin C.m) : ℝ :=
  C.nodeLevel S j + Fin.lastCases 0 (fun j' => C.top j' i) j

/-- Rescaled edge score `d_{ji} = (t_{j-1} - t_j) * l_{ji}`, with `t_{-1} = S^2`. -/
def dEdge (S : ℝ) (j : Fin (C.n + 1)) (i : Fin C.m) : ℝ :=
  if j.val = 0 then (S ^ 2 - C.start * S) * C.l 0 i else S * C.l j i

/-- Cumulative slope `∑_{1 ≤ k ≤ j} d_{ki}` for `0 ≤ j ≤ n`. -/
def slope (S : ℝ) (j : Fin (C.n + 1)) (i : Fin C.m) : ℝ :=
  ∑ k : Fin (C.n + 1), if 1 ≤ k.val ∧ k.val ≤ j.val then C.dEdge S k i else 0

lemma slope_zero (S : ℝ) (i : Fin C.m) : C.slope S 0 i = 0 := by
  unfold slope
  refine Finset.sum_eq_zero fun k _ => ite_eq_right fun ⟨h1, h2⟩ => ?_
  simp only [Fin.val_zero] at h2; omega

lemma slope_succ (S : ℝ) (j : Fin C.n) (i : Fin C.m) :
    C.slope S j.succ i = C.slope S j.castSucc i + S * C.l j.succ i := by
  unfold slope
  have hsplit : ∀ k : Fin (C.n + 1),
      (if 1 ≤ k.val ∧ k.val ≤ j.succ.val then C.dEdge S k i else 0) =
        (if 1 ≤ k.val ∧ k.val ≤ j.castSucc.val then C.dEdge S k i else 0) +
          (if k = j.succ then S * C.l j.succ i else 0) := fun k => by
    by_cases hk : k = j.succ
    · subst hk
      have h1 : 1 ≤ j.succ.val ∧ j.succ.val ≤ j.succ.val := ⟨Nat.succ_pos _, le_rfl⟩
      have h2 : ¬ (1 ≤ j.succ.val ∧ j.succ.val ≤ j.castSucc.val) := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left rfl, zero_add]
      unfold dEdge
      rw [ite_eq_right (by simp)]
    · have hval : k.val ≠ j.val + 1 := fun h => hk (Fin.ext h)
      have hiff : (1 ≤ k.val ∧ k.val ≤ j.succ.val) ↔ (1 ≤ k.val ∧ k.val ≤ j.castSucc.val) := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      rw [ite_eq_right hk, add_zero, if_congr hiff rfl rfl]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma slope_nonneg {S : ℝ} (hS : 0 ≤ S) (j : Fin (C.n + 1)) (i : Fin C.m) :
    0 ≤ C.slope S j i := by
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs with h
  · unfold dEdge
    rw [ite_eq_right (by omega : k.val ≠ 0)]
    exact mul_nonneg hS (C.l_pos_all k i).le
  · exact le_rfl

/-- Noise envelope `Sensor.Curve C.n` for column `i` at spacing `S`. -/
def curve (S : ℝ) (i : Fin C.m) : Sensor.Curve C.n where
  H := S ^ 2
  Q := C.dEdge S 0 i
  level j := C.level S j i
  slope j := C.slope S j i

/-- Signal port `Sensor.Port C.n` for column `i` at spacing `S`. -/
def port (S : ℝ) (i : Fin C.m) : Sensor.Port C.n where
  level j := C.nodeLevel S j.castSucc
  slope j := C.slope S j.castSucc i

/-- Target window profile for node `j`, column `i`. -/
def target (j : Fin C.n) (i : Fin C.m) : ℝ → ℝ :=
  (C.band j i).lid 0 (C.top j i) 0

/-- Slot error between `port.depth` and `target` on column `i`, node `j`. -/
def slotErr (S : ℝ) (lower : Bool) (j : Fin C.n) (i : Fin C.m) : ℝ :=
  C.sec.mass * ∫ r, |(C.port S i).depth (C.curve S i) lower j r - C.target j i r| ∂logHaar

lemma dEdge_pos {S : ℝ} (hS : C.start < S) (j : Fin (C.n + 1)) (i : Fin C.m) :
    0 < C.dEdge S j i := by
  have hS0 : 0 < S := (lt_of_le_of_lt (Nat.cast_nonneg C.n) C.start_gt).trans hS
  unfold dEdge
  split_ifs with hj
  · exact mul_pos (by nlinarith) (C.l_pos i)
  · exact mul_pos hS0 (C.l_pos_all j i)

lemma nodeLevel_pos {S : ℝ} (hS : 0 < S) (j : Fin (C.n + 1)) :
    0 < C.nodeLevel S j := by
  unfold nodeLevel
  have hj : (j.val : ℝ) ≤ (C.n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  exact mul_pos (by linarith only [C.start_gt, hj]) hS

lemma eventually_curve_valid (i : Fin C.m) : ∀ᶠ S in atTop, (C.curve S i).Valid := by
  let M : ℝ := Finset.univ.sup' ⟨⟨0, C.n_pos⟩, Finset.mem_univ _⟩ (fun j : Fin C.n => |C.top j i|)
  have hgap : 0 < C.start - (C.n : ℝ) := sub_pos.mpr C.start_gt
  filter_upwards [eventually_gt_atTop (max (max C.start 0) (M / (C.start - C.n)))] with S hS
  have hS_st : C.start < S := (le_max_left _ _ |>.trans (le_max_left _ _)).trans_lt hS
  have hS0 : 0 < S := (le_max_right _ _ |>.trans (le_max_left _ _)).trans_lt hS
  have hSM : M < (C.start - (C.n : ℝ)) * S := by
    have h1 := (div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hS)
    linarith only [h1]
  refine ⟨C.dEdge_pos hS_st 0 i, fun j => ?_, fun j => C.slope_nonneg hS0.le j i⟩
  change 0 ≤ C.nodeLevel S j + Fin.lastCases 0 (fun j' => C.top j' i) j
  have hj : (j.val : ℝ) ≤ (C.n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  have hnl : (C.start - (C.n : ℝ)) * S ≤ C.nodeLevel S j := by
    unfold nodeLevel; nlinarith
  cases j using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last, add_zero]
    exact (C.nodeLevel_pos hS0 _).le
  | cast j' =>
    rw [Fin.lastCases_castSucc]
    have htop : |C.top j' i| ≤ M :=
      Finset.le_sup' (f := fun k : Fin C.n => |C.top k i|) (Finset.mem_univ j')
    have hneg := (abs_le.mp htop).1
    linarith only [hnl, hSM, hneg]

lemma eventually_port_valid (i : Fin C.m) : ∀ᶠ S in atTop, (C.port S i).Valid := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  exact ⟨fun j => (C.nodeLevel_pos hS j.castSucc).le,
    fun j => C.slope_nonneg hS.le j.castSucc i⟩

/-- Consecutive line difference `line j - line (j+1) = S * (1 - l_{j+1} / r) + (top_j - top_{j+1})`. -/
lemma curve_line_sub_succ (S : ℝ) (i : Fin C.m) (j : Fin C.n) (r : ℝ) :
    (C.curve S i).line j.castSucc r - (C.curve S i).line j.succ r =
      S * (1 - C.l j.succ i / r) +
        (C.top j i - Fin.lastCases 0 (fun k => C.top k i) j.succ) := by
  simp only [Sensor.Curve.line, curve, level, Fin.lastCases_castSucc, slope_succ,
    nodeLevel, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- Initial difference `g(r) - β_0(r) = (S^2 - start * S) * (1 - l_0 / r) - top_0`. -/
lemma curve_full_sub_zero (S : ℝ) (i : Fin C.m) (r : ℝ) :
    (S ^ 2 - C.dEdge S 0 i / r) - (C.curve S i).line 0 r =
      (S ^ 2 - C.start * S) * (1 - C.l 0 i / r) - C.top ⟨0, C.n_pos⟩ i := by
  have hlc : Fin.lastCases 0 (fun k => C.top k i) (0 : Fin (C.n + 1)) = C.top ⟨0, C.n_pos⟩ i :=
    Fin.lastCases_castSucc (⟨0, C.n_pos⟩ : Fin C.n)
  simp only [Sensor.Curve.line, curve, level, hlc, slope_zero, zero_div, add_zero,
    dEdge, nodeLevel, Fin.val_zero, ↓reduceIte, Nat.cast_zero, sub_zero]
  ring

/-- Difference between `line k` and `line j` (`j < k`) as a telescoping sum of consecutive steps. -/
lemma curve_line_sub_of_lt {S : ℝ} (hS : 0 < S) (i : Fin C.m) {j k : Fin (C.n + 1)} (hjk : j < k)
    (r : ℝ) :
    (C.curve S i).line j r - (C.curve S i).line k r =
      ∑ t : Fin C.n, if j.val ≤ t.val ∧ t.val < k.val then
        (C.curve S i).line t.castSucc r - (C.curve S i).line t.succ r else 0 := by
  have _ := hS
  obtain ⟨kv, hkv⟩ := k
  obtain ⟨jv, hjv⟩ := j
  induction kv with
  | zero => exact (Nat.not_lt_zero jv hjk).elim
  | succ kv ih =>
    have hlt : jv < kv + 1 := hjk
    by_cases heq : jv = kv
    · subst heq
      rw [Finset.sum_eq_single (⟨jv, Nat.lt_of_succ_lt_succ hkv⟩ : Fin C.n)]
      · simp
      · intro t _ hne
        have htv : t.val ≠ jv := fun h => hne (Fin.ext h)
        exact ite_eq_right (by change ¬ (jv ≤ t.val ∧ t.val < jv + 1); omega)
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hlt' : jv < kv := by omega
      have hprev := ih (Nat.lt_of_succ_lt hkv) hlt'
      have hsplit : ∀ t : Fin C.n,
          (if jv ≤ t.val ∧ t.val < kv + 1 then
            (C.curve S i).line t.castSucc r - (C.curve S i).line t.succ r else 0) =
          (if jv ≤ t.val ∧ t.val < kv then
            (C.curve S i).line t.castSucc r - (C.curve S i).line t.succ r else 0) +
          (if t = ⟨kv, Nat.lt_of_succ_lt_succ hkv⟩ then
            (C.curve S i).line (⟨kv, Nat.lt_of_succ_lt_succ hkv⟩ : Fin C.n).castSucc r -
              (C.curve S i).line (⟨kv, Nat.lt_of_succ_lt_succ hkv⟩ : Fin C.n).succ r else 0) :=
        fun t => by
          by_cases ht : t = ⟨kv, Nat.lt_of_succ_lt_succ hkv⟩
          · subst ht; simp [hlt'.le]
          · have htv : t.val ≠ kv := fun h => ht (Fin.ext h)
            have hiff : (jv ≤ t.val ∧ t.val < kv + 1) ↔ (jv ≤ t.val ∧ t.val < kv) := by omega
            rw [ite_eq_right ht, add_zero, if_congr hiff rfl rfl]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← hprev]
      have hcast : (⟨kv, Nat.lt_of_succ_lt_succ hkv⟩ : Fin C.n).castSucc =
          ⟨kv, Nat.lt_of_succ_lt hkv⟩ := rfl
      have hsucc : (⟨kv, Nat.lt_of_succ_lt_succ hkv⟩ : Fin C.n).succ = ⟨kv + 1, hkv⟩ := rfl
      rw [hcast, hsucc]; ring

/-- On any `r > 0` strictly away from `{l_{ki}}`, `curve.cap` and `port.depth` converge pointwise to
`target` as `S → ∞`. -/
lemma ae_depth_eq_target (lower : Bool) (j : Fin C.n) (i : Fin C.m) :
    ∀ᵐ r ∂logHaar, ∀ᶠ S in atTop,
      (C.port S i).depth (C.curve S i) lower j r = C.target j i r := by
  have hne_pts : ∀ᵐ r ∂logHaar, ∀ k : Fin (C.n + 1), r ≠ C.l k i := by
    rw [ae_all_iff]
    intro k
    have h0 : logHaar {C.l k i} = 0 := measure_singleton _
    exact mem_ae_iff.mpr (by
      have hset : ({r : ℝ | r ≠ C.l k i}ᶜ : Set ℝ) = {C.l k i} := by ext x; simp
      rw [hset]; exact h0)
  filter_upwards [logHaar_ae_pos, hne_pts] with r hr hne
  let M : ℝ := 1 + ∑ k : Fin C.n, |C.top k i|
  have hM_nn : 0 ≤ M := by positivity
  have hM_top (k : Fin C.n) : |C.top k i| ≤ M := by
    have h1 : |C.top k i| ≤ ∑ t : Fin C.n, |C.top t i| :=
      Finset.single_le_sum (f := fun t : Fin C.n => |C.top t i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    linarith only [h1]
  have hM_last (k : Fin (C.n + 1)) : |Fin.lastCases 0 (fun t => C.top t i) k| ≤ M := by
    cases k using Fin.lastCases with
    | last => rw [Fin.lastCases_last, abs_zero]; positivity
    | cast t => rw [Fin.lastCases_castSucc]; exact hM_top t
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (C.n + 1) => |1 - C.l k i / r|)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    rw [Finset.lt_inf'_iff]
    intro k _
    rw [abs_pos, sub_ne_zero]
    intro h
    exact hne k (by have := (div_eq_iff hr.ne').mp h.symm; linarith)
  have hδ_le (k : Fin (C.n + 1)) : δ ≤ |1 - C.l k i / r| :=
    Finset.inf'_le (fun k => |1 - C.l k i / r|) (Finset.mem_univ k)
  filter_upwards [C.eventually_curve_valid i, C.eventually_port_valid i,
    eventually_gt_atTop (max (C.start + 1) ((4 * M + 1) / δ))] with S hc hp hS
  have hS_st : C.start + 1 < S := (le_max_left _ _).trans_lt hS
  have hS0 : 0 < S := by linarith only [hS_st, C.start_gt, Nat.cast_nonneg (α := ℝ) C.n]
  have hSδ : 4 * M + 1 < S * δ := by
    have h1 := (le_max_right _ _).trans_lt hS
    have h2 := (div_lt_iff₀ hδ_pos).mp h1
    linarith only [h2]
  -- Sign of each consecutive step matches `r - l_{k, i}` with margin `> 2M`!
  have hstep_pos (t : Fin C.n) (hgt : C.l t.succ i < r) :
      2 * M < (C.curve S i).line t.castSucc r - (C.curve S i).line t.succ r := by
    rw [C.curve_line_sub_succ]
    have h1 : 0 < 1 - C.l t.succ i / r := sub_pos.mpr ((div_lt_one hr).mpr hgt)
    have h2 : δ ≤ 1 - C.l t.succ i / r := by rw [← abs_of_pos h1]; exact hδ_le t.succ
    have h3 : S * δ ≤ S * (1 - C.l t.succ i / r) := mul_le_mul_of_nonneg_left h2 hS0.le
    have h4 := (abs_le.mp (hM_top t)).1
    have h5 := (abs_le.mp (hM_last t.succ)).2
    linarith only [hSδ, h3, h4, h5]
  have hstep_neg (t : Fin C.n) (hlt : r < C.l t.succ i) :
      (C.curve S i).line t.castSucc r - (C.curve S i).line t.succ r < -(2 * M) := by
    rw [C.curve_line_sub_succ]
    have h1 : 1 - C.l t.succ i / r < 0 := sub_neg.mpr ((one_lt_div hr).mpr hlt)
    have h2 : δ ≤ -(1 - C.l t.succ i / r) := by rw [← abs_of_neg h1]; exact hδ_le t.succ
    have h3 : S * (1 - C.l t.succ i / r) ≤ -(S * δ) := by nlinarith
    have h4 := (abs_le.mp (hM_top t)).2
    have h5 := (abs_le.mp (hM_last t.succ)).1
    linarith only [hSδ, h3, h4, h5]
  -- Case 1: r < l_{0, i} → cap r ≤ full r < line 0 r and depth = 0.
  by_cases hr0 : r < C.l 0 i
  · have hfg : (S ^ 2 - C.dEdge S 0 i / r) - (C.curve S i).line 0 r < -(2 * M) := by
      rw [C.curve_full_sub_zero]
      have h1 : 1 - C.l 0 i / r < 0 := sub_neg.mpr ((one_lt_div hr).mpr hr0)
      have h2 : δ ≤ -(1 - C.l 0 i / r) := by rw [← abs_of_neg h1]; exact hδ_le 0
      have hS2 : S ≤ S ^ 2 - C.start * S := by nlinarith
      have h3 : (S ^ 2 - C.start * S) * (1 - C.l 0 i / r) ≤ -(S * δ) := by nlinarith
      have h4 := (abs_le.mp (hM_top ⟨0, C.n_pos⟩)).1
      linarith only [hSδ, h3, h4, hM_nn]
    have hnotmem : r ∉ C.band j i := fun hm =>
      hr0.not_ge ((C.l_mono i).monotone (Fin.zero_le j.castSucc) |>.trans hm.1)
    rw [target, Band.lid_of_notMem _ _ _ _ hnotmem]
    refine Port.depth_zero _ _ _ hc hr ?_
    have hle0 : (C.curve S i).line 0 r ≤ (C.curve S i).line j.castSucc r := by
      rcases eq_or_lt_of_le (Fin.zero_le j.castSucc) with he | hlt
      · rw [he]
      · rw [← sub_nonpos, C.curve_line_sub_of_lt hS0 i hlt r]
        refine Finset.sum_nonpos fun t _ => ?_
        split_ifs with ht
        · have ht_gt : r < C.l t.succ i := hr0.trans (C.l_mono i (Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero t)))
          have := hstep_neg t ht_gt
          linarith only [this, hM_nn]
        · exact le_rfl
    have hcap_le_port : (C.curve S i).cap r ≤ (C.port S i).line j r := by
      refine (Sensor.Curve.cap_le_full _ r).trans ?_
      change max 0 (S ^ 2 - C.dEdge S 0 i / r) ≤ _
      refine max_le (hp.line_nonneg j hr) ?_
      have hport_eq : (C.port S i).line j r = (C.curve S i).line j.castSucc r - C.top j i := by
        change C.nodeLevel S j.castSucc + C.slope S j.castSucc i / r =
          (C.nodeLevel S j.castSucc + Fin.lastCases 0 (fun k => C.top k i) j.castSucc +
            C.slope S j.castSucc i / r) - C.top j i
        rw [Fin.lastCases_castSucc]; ring
      rw [hport_eq]
      have ht := (abs_le.mp (hM_top j)).2
      linarith only [hfg, hle0, ht, hM_nn]
    exact hcap_le_port
  push Not at hr0
  have hr0_lt : C.l 0 i < r := lt_of_le_of_ne hr0 (hne 0).symm
  -- Case 2: r ∈ (l_{j, i}, l_{j+1, i}) vs outside!
  by_cases hj_mem : C.l j.castSucc i < r ∧ r < C.l j.succ i
  · have hmem : r ∈ C.band j i := ⟨hj_mem.1.le, hj_mem.2⟩
    rw [target, Band.lid_of_mem _ _ _ _ hmem]
    -- Show `line j.castSucc r < line k r - 2*M` for all `k ≠ j.castSucc`, and `line j.castSucc r < S^2 - dEdge 0 / r`!
    have hlt_other : ∀ k : Fin (C.n + 1), k ≠ j.castSucc →
        (C.curve S i).line j.castSucc r + 2 * M < (C.curve S i).line k r := by
      intro k hk
      rcases lt_or_gt_of_ne hk with hkj | hjk
      · have hkj_val : k.val < j.val := hkj
        have hsum := C.curve_line_sub_of_lt hS0 i hkj r
        have hpos_sum : 2 * M < (C.curve S i).line k r - (C.curve S i).line j.castSucc r := by
          rw [hsum]
          have hkn : k.val < C.n := hkj_val.trans j.isLt
          have hmem_t : (⟨k.val, hkn⟩ : Fin C.n) ∈ Finset.univ := Finset.mem_univ _
          have hterm_nn : ∀ t : Fin C.n, 0 ≤ if k.val ≤ t.val ∧ t.val < j.castSucc.val then
              (C.curve S i).line t.castSucc r - (C.curve S i).line t.succ r else 0 := fun t => by
            split_ifs with ht
            · have ht_lt : C.l t.succ i < r :=
                ((C.l_mono i).monotone (show t.succ ≤ j.castSucc by
                  change t.val + 1 ≤ j.val; simp only [Fin.val_castSucc] at ht; omega)).trans_lt hj_mem.1
              have := hstep_pos t ht_lt; linarith only [this, hM_nn]
            · exact le_rfl
          have hsingle := Finset.single_le_sum (fun t _ => hterm_nn t) hmem_t
          have hcond : k.val ≤ k.val ∧ k.val < j.castSucc.val := ⟨le_rfl, hkj⟩
          simp only [hcond, and_self, ↓reduceIte] at hsingle
          have ht_lt : C.l (⟨k.val, hkn⟩ : Fin C.n).succ i < r :=
            ((C.l_mono i).monotone (show (⟨k.val, hkn⟩ : Fin C.n).succ ≤ j.castSucc by
              change k.val + 1 ≤ j.val; omega)).trans_lt hj_mem.1
          exact (hstep_pos ⟨k.val, hkn⟩ ht_lt).trans_le hsingle
        linarith only [hpos_sum]
      · have hsum := C.curve_line_sub_of_lt hS0 i hjk r
        have hneg_sum : (C.curve S i).line j.castSucc r - (C.curve S i).line k r < -(2 * M) := by
          rw [hsum]
          have hmem_t : j ∈ Finset.univ := Finset.mem_univ _
          have hterm_np : ∀ t : Fin C.n, (if j.castSucc.val ≤ t.val ∧ t.val < k.val then
              (C.curve S i).line t.castSucc r - (C.curve S i).line t.succ r else 0) ≤ 0 := fun t => by
            split_ifs with ht
            · have ht_gt : r < C.l t.succ i :=
                hj_mem.2.trans_le ((C.l_mono i).monotone (show j.succ ≤ t.succ by
                  change j.val + 1 ≤ t.val + 1; simp only [Fin.val_castSucc] at ht; omega))
              have := hstep_neg t ht_gt; linarith only [this, hM_nn]
            · exact le_rfl
          have hsingle : ∑ t : Fin C.n, (if j.castSucc.val ≤ t.val ∧ t.val < k.val then
                (C.curve S i).line t.castSucc r - (C.curve S i).line t.succ r else 0) ≤
              if j.castSucc.val ≤ j.val ∧ j.val < k.val then
                (C.curve S i).line j.castSucc r - (C.curve S i).line j.succ r else 0 := by
            have := Finset.single_le_sum (f := fun t : Fin C.n => -(if j.castSucc.val ≤ t.val ∧ t.val < k.val then
              (C.curve S i).line t.castSucc r - (C.curve S i).line t.succ r else 0))
              (fun t _ => neg_nonneg.mpr (hterm_np t)) hmem_t
            rw [Finset.sum_neg_distrib, neg_le_neg_iff] at this
            exact this
          have hcond : j.castSucc.val ≤ j.val ∧ j.val < k.val := ⟨le_rfl, hjk⟩
          simp only [hcond, and_self, ↓reduceIte] at hsingle
          exact hsingle.trans_lt (hstep_neg j hj_mem.2)
        linarith only [hneg_sum]
    have hlid_eq : (C.curve S i).lid r = (C.curve S i).line j.castSucc r := by
      refine le_antisymm ((C.curve S i).lid_le_line r j.castSucc) ((C.curve S i).le_lid fun k => ?_)
      rcases eq_or_ne k j.castSucc with rfl | hne'
      · exact le_rfl
      · linarith only [hlt_other k hne', hM_nn]
    have hline_lt_full : (C.curve S i).line j.castSucc r ≤ (C.curve S i).full r := by
      have h0 : (C.curve S i).line 0 r < S ^ 2 - C.dEdge S 0 i / r := by
        rw [← sub_pos, C.curve_full_sub_zero]
        have h1 : 0 < 1 - C.l 0 i / r := sub_pos.mpr ((div_lt_one hr).mpr hr0_lt)
        have h2 : δ ≤ 1 - C.l 0 i / r := by rw [← abs_of_pos h1]; exact hδ_le 0
        have hS2 : S ≤ S ^ 2 - C.start * S := by nlinarith
        have h3 : S * δ ≤ (S ^ 2 - C.start * S) * (1 - C.l 0 i / r) := by nlinarith
        have h4 := (abs_le.mp (hM_top ⟨0, C.n_pos⟩)).2
        linarith only [hSδ, h3, h4, hM_nn]
      have hle0 : (C.curve S i).line j.castSucc r ≤ (C.curve S i).line 0 r := by
        rcases eq_or_ne (0 : Fin (C.n + 1)) j.castSucc with he | hne'
        · rw [he]
        · linarith only [hlt_other 0 hne', hM_nn]
      exact (hle0.trans h0.le).trans (le_max_right _ _)
    have hcap_eq : (C.curve S i).cap r = (C.curve S i).line j.castSucc r := by
      rw [Sensor.Curve.cap, hlid_eq, min_eq_right hline_lt_full]
    have hother_port : ∀ k ≠ j, (C.curve S i).cap r ≤ (C.port S i).line k r := by
      intro k hk
      rw [hcap_eq]
      have hport_k : (C.port S i).line k r = (C.curve S i).line k.castSucc r - C.top k i := by
        change C.nodeLevel S k.castSucc + C.slope S k.castSucc i / r =
          (C.nodeLevel S k.castSucc + Fin.lastCases 0 (fun t => C.top t i) k.castSucc +
            C.slope S k.castSucc i / r) - C.top k i
        rw [Fin.lastCases_castSucc]; ring
      rw [hport_k]
      have hlt' := hlt_other k.castSucc (Fin.castSucc_injective _ |>.ne hk)
      have htk := (abs_le.mp (hM_top k)).2
      linarith only [hlt', htk, hM_nn]
    unfold Port.depth Sensor.listen
    rw [Port.channel_eq_cap _ _ _ _ hother_port, hcap_eq]
    have hgap : (C.curve S i).line j.castSucc r -
        ((C.port S i).level j + (C.port S i).slope j / r) = C.top j i := by
      change (C.nodeLevel S j.castSucc + Fin.lastCases 0 (fun t => C.top t i) j.castSucc +
        C.slope S j.castSucc i / r) - (C.nodeLevel S j.castSucc + C.slope S j.castSucc i / r) = _
      rw [Fin.lastCases_castSucc]; ring
    rw [hgap]
    simp only [zero_div, add_zero]
  · -- Case 3: r ∉ [l_{j,i}, l_{j+1,i}] → depth = 0 and target = 0!
    have hnotmem : r ∉ C.band j i := fun hm =>
      hj_mem ⟨lt_of_le_of_ne hm.1 (hne j.castSucc).symm, hm.2⟩
    rw [target, Band.lid_of_notMem _ _ _ _ hnotmem]
    refine Port.depth_zero _ _ _ hc hr ?_
    have hport_j : (C.port S i).line j r = (C.curve S i).line j.castSucc r - C.top j i := by
      change C.nodeLevel S j.castSucc + C.slope S j.castSucc i / r =
        (C.nodeLevel S j.castSucc + Fin.lastCases 0 (fun t => C.top t i) j.castSucc +
          C.slope S j.castSucc i / r) - C.top j i
      rw [Fin.lastCases_castSucc]; ring
    rw [hport_j]
    have htj := (abs_le.mp (hM_top j)).2
    rcases lt_or_gt_of_ne (hne j.castSucc) with hlt | hgt
    · -- r < l_{j, i}, so j > 0 and line (j-1) r < line j r - 2*M!
      have hj0 : 0 < j.val := by
        by_contra h0
        have heq : j.castSucc = 0 := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
        rw [heq] at hlt; exact hr0_lt.not_gt hlt
      let jp : Fin C.n := ⟨j.val - 1, by omega⟩
      have hjp_succ : jp.succ = j.castSucc := Fin.ext (by simp [jp]; omega)
      have hneg := hstep_neg jp (hjp_succ ▸ hlt)
      rw [hjp_succ] at hneg
      have hle := (C.curve S i).cap_le_line r jp.castSucc
      linarith only [hle, hneg, htj, hM_nn]
    · -- r > l_{j, i}, hence r > l_{j+1, i} (since hj_mem failed and r ≠ l_{j+1, i})!
      have hgt_succ : C.l j.succ i < r := by
        rcases lt_or_gt_of_ne (hne j.succ) with h1 | h1
        · exact (hj_mem ⟨hgt, h1⟩).elim
        · exact h1
      have hpos := hstep_pos j hgt_succ
      have hle := (C.curve S i).cap_le_line r j.succ
      linarith only [hle, hpos, htj, hM_nn]

/-- Uniform window bound for `port.depth` on all sufficiently large `S` (`§5.3`). -/
lemma eventually_depth_bounded (lower : Bool) (j : Fin C.n) (i : Fin C.m) :
    ∃ f : ℝ → ℝ, Profile.Window 0 f ∧ ∀ᶠ S in atTop,
      Profile.Radial 0 ((C.port S i).depth (C.curve S i) lower j) ∧
      ∀ r, 0 < r → (C.port S i).depth (C.curve S i) lower j r ≤ f r := by
  let Ktop : ℝ := max 0 (C.top j i)
  let s := Set.Icc (C.l 0 i / 2) (2 * C.l j.succ i)
  have hs : IsBand s := isBand_Icc (half_pos (C.l_pos i)) _
  refine ⟨_, hs.window_rise 0 Ktop, ?_⟩
  let M : ℝ := 1 + |C.top j i| + |Fin.lastCases 0 (fun t => C.top t i) j.succ|
  filter_upwards [C.eventually_curve_valid i, C.eventually_port_valid i,
    eventually_gt_atTop (max (2 * C.start + 1) (2 * M + 2))] with S hc hp hS
  have hS_st : 2 * C.start + 1 < S := (le_max_left _ _).trans_lt hS
  have hS0 : 0 < S := by linarith only [hS_st, C.start_gt, Nat.cast_nonneg (α := ℝ) C.n]
  have hSM : 2 * M + 2 < S := (le_max_right _ _).trans_lt hS
  refine ⟨hp.radial_depth _ _ hc, fun r hr => ?_⟩
  by_cases hmem : r ∈ s
  · rw [rise_of_mem _ _ hmem]
    refine (Port.depth_le _ _ _ hc hr).trans ?_
    have hsub : (C.curve S i).cap r - (C.port S i).line j r ≤ C.top j i := by
      have hle := (C.curve S i).cap_le_line r j.castSucc
      have hport_j : (C.port S i).line j r = (C.curve S i).line j.castSucc r - C.top j i := by
        change C.nodeLevel S j.castSucc + C.slope S j.castSucc i / r =
          (C.nodeLevel S j.castSucc + Fin.lastCases 0 (fun t => C.top t i) j.castSucc +
            C.slope S j.castSucc i / r) - C.top j i
        rw [Fin.lastCases_castSucc]; ring
      linarith only [hle, hport_j]
    exact (max_le_max_left 0 hsub).trans (le_max_right _ _)
  · rw [rise_of_notMem _ _ hmem]
    refine le_of_eq (Port.depth_zero _ _ _ hc hr ?_)
    have hor : r < C.l 0 i / 2 ∨ 2 * C.l j.succ i < r := by
      simp only [s, Set.mem_Icc, not_and_or, not_le] at hmem; exact hmem
    rcases hor with hlo | hhi
    · -- r < l_0 / 2 → full r = 0 ≤ port.line j r!
      refine (Sensor.Curve.cap_le_full _ r).trans ?_
      change max 0 (S ^ 2 - C.dEdge S 0 i / r) ≤ _
      refine max_le (hp.line_nonneg j hr) ?_
      have h1 : 2 < C.l 0 i / r := by rw [lt_div_iff₀ hr]; linarith only [hlo]
      have hd0 : C.dEdge S 0 i = (S ^ 2 - C.start * S) * C.l 0 i := by simp [dEdge]
      have hS2 : 0 < S ^ 2 - C.start * S := by nlinarith
      have hmul : 2 * (S ^ 2 - C.start * S) < C.dEdge S 0 i / r := by
        rw [hd0, mul_div_assoc]; nlinarith
      have hneg : S ^ 2 - C.dEdge S 0 i / r < 0 := by nlinarith [hS_st, hS0, hmul]
      exact hneg.le.trans (hp.line_nonneg j hr)
    · -- r > 2 * l_{j+1} → cap r ≤ line j.succ r ≤ port.line j r!
      refine ((C.curve S i).cap_le_line r j.succ).trans ?_
      have hport_j : (C.port S i).line j r = (C.curve S i).line j.castSucc r - C.top j i := by
        change C.nodeLevel S j.castSucc + C.slope S j.castSucc i / r =
          (C.nodeLevel S j.castSucc + Fin.lastCases 0 (fun t => C.top t i) j.castSucc +
            C.slope S j.castSucc i / r) - C.top j i
        rw [Fin.lastCases_castSucc]; ring
      rw [hport_j, ← sub_nonpos]
      have hsub := C.curve_line_sub_succ S i j r
      have h1 : C.l j.succ i / r < 1 / 2 := by rw [div_lt_iff₀ hr]; linarith only [hhi]
      have h2 : S / 2 < S * (1 - C.l j.succ i / r) := by nlinarith
      have h3 : |Fin.lastCases 0 (fun t => C.top t i) j.succ| ≤ M := by
        dsimp only [M]; linarith [abs_nonneg (C.top j i)]
      have h4 := (abs_le.mp h3).2
      linarith only [hsub, h2, h4, hSM]

lemma eventually_depth_window (lower : Bool) (j : Fin C.n) (i : Fin C.m) :
    ∀ᶠ S in atTop, Profile.Window 0 ((C.port S i).depth (C.curve S i) lower j) := by
  obtain ⟨f, hf, hbd⟩ := C.eventually_depth_bounded lower j i
  filter_upwards [hbd] with S ⟨hr, hle⟩
  exact hf.of_le hr.measurable hr.le hle

/-- `slotErr → 0` as `S → ∞` for every cascade node `j` and column `i` (`§5.3`). -/
lemma tends_slotErr (lower : Bool) (j : Fin C.n) (i : Fin C.m) :
    Tendsto (fun S => C.slotErr S lower j i) atTop (𝓝 0) := by
  obtain ⟨f, hf, hbd⟩ := C.eventually_depth_bounded lower j i
  have ht : Profile.Window 0 (C.target j i) := (C.band j i).window_lid ..
  have hlim : Tendsto (fun S => ∫ r, |(C.port S i).depth (C.curve S i) lower j r -
      C.target j i r| ∂logHaar) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _r, (0 : ℝ) ∂logHaar from (integral_zero ..).symm]
    refine tendsto_integral_filter_of_dominated_convergence (fun r => f r + C.target j i r) ?_ ?_ ?_ ?_
    · filter_upwards [hbd] with S ⟨hr, _⟩
      exact (hr.measurable.sub ht.measurable).norm.aestronglyMeasurable
    · filter_upwards [hbd] with S ⟨hr, hle⟩
      filter_upwards [logHaar_ae_pos] with r hpos
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub ..).trans (add_le_add
        ((abs_of_nonneg (hr.le hpos)).le.trans (hle r hpos))
        (abs_of_nonneg (ht.le hpos)).le)
    · exact (by simpa using hf.logIntegrable : Integrable f logHaar).add
        (by simpa using ht.logIntegrable : Integrable (C.target j i) logHaar)
    · filter_upwards [C.ae_depth_eq_target lower j i] with r hr
      exact tendsto_const_nhds.congr' (hr.mono fun S hS => by simp [hS])
  unfold slotErr
  simpa only [mul_zero] using hlim.const_mul C.sec.mass

end CascadeSpec

/-- Helper for `ScaledModel`: multiplying by a scalar `c` with `av (c k) < exp (-(d / L.b k))`
(`d > 0`) pulls back `L.win I .id 0 f` to `L.win I .id 0 (fun r => max 0 (f r - d / r))`! -/
private lemma has_win_mul_lt {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {L : ScaledModel v κ} [L.WindowLaws] {W : World L.series} {I : Sector} {f : ℝ → ℝ}
    (hf : Profile.Radial 0 f) {d : ℝ} (hd : 0 < d)
    (c : L.I → L.B) (hc : ∀ k, (L.lab k).av (c k) < Real.exp (-(d / L.b k)))
    {y : W.Val L.R} (hy : W.Has (L.win I .id 0 (fun r => max 0 (f r - d / r))) y) :
    W.Has (L.win I .id 0 f) (fun j ω => L.red j (c j.1) * y j ω) := by
  let u (k : L.I) : L.B := (L.lab k).lab.scl (d / L.b k)
  have hu_av (k : L.I) : (L.lab k).av (u k) = Real.exp (-(d / L.b k)) := (L.lab k).lab.av_scl _
  have hu_ne (k : L.I) : u k ≠ 0 := (L.lab k).lab.scl_ne_zero _
  have hu_O (k : L.I) : u k ∈ (L.lab k).O := (L.lab k).mem_O_of_lt (by
    rw [hu_av, Real.exp_lt_one_iff, neg_neg_iff_pos]
    exact div_pos hd (L.b_pos k))
  have hu_val : L.Val (fun j => L.red j (u j.1)) d := by
    refine ⟨u, .of_forall fun k => ⟨hu_O k, hu_ne k⟩, .of_forall fun _ => rfl, ?_⟩
    refine tendsto_const_nhds.congr fun k => ?_
    rw [hu_av, Real.log_exp, neg_neg, mul_div_cancel₀ _ (L.b_pos k).ne']
  let q (k : L.I) : L.B := c k / u k
  have hq_O (k : L.I) : q k ∈ (L.lab k).O := (L.lab k).mem_O_of_lt (by
    rw [map_div₀, hu_av, div_lt_one (Real.exp_pos _)]
    exact hc k)
  have hscale : W.Has (L.win I .id 0 f) (fun j ω => L.red j (u j.1) * y j ω) := by
    rw [← ScaledModel.view_full] at hy ⊢
    exact ScaledModel.has_view_scale hf hu_val hy
  have hmul : W.Has (L.win I .id 0 f)
      (fun j ω => L.red j (q j.1) * (L.red j (u j.1) * y j ω)) := by
    rw [← ScaledModel.view_full] at hscale ⊢
    exact ScaledModel.has_view_const_mul hf (fun j => L.red j (q j.1)) hscale
  refine hmul.congr ?_
  have hev : ∀ᶠ (j : L.ι) in L.U, q j.1 ∈ (L.lab j.1).S j.2 ∧ u j.1 ∈ (L.lab j.1).S j.2 := by
    rw [L.eventually_iff]
    exact .of_forall fun k =>
      ((L.lab k).eventually_mem_S (hq_O k)).and ((L.lab k).eventually_mem_S (hu_O k))
  filter_upwards [hev] with j ⟨hqS, huS⟩
  funext ω
  rw [← mul_assoc]
  congr 1
  change L.red j (q j.1) * L.red j (u j.1) = L.red j (c j.1)
  rw [← (L.lab j.1).red_mul hqS huS, show q j.1 * u j.1 = c j.1 from div_mul_cancel₀ _ (hu_ne j.1)]

/-- Combined family of sheets `J`, ordinary multiplexed windows `ordMux : Mux K A J D N_ord`
(Mode M / Mode R), and cascades `C` sharing the same sheet offsets `ordMux.off` and literal taps
`ordMux.tap`. -/
structure CascadeFamily (K : Type) [Field K] [NumberField K]
    {X : Type} (A : Env X) (J D : Type) (N_ord : ℕ) (C : Type) where
  ordMux : WindowPrice.Mux K A J D N_ord
  casc : C → CascadeSpec K A J
  page_off : ∀ c (j : Fin (casc c).n), ordMux.off ((casc c).page j) = (casc c).start - (j.val : ℝ)

namespace CascadeFamily

variable {K X J D C : Type} [Field K] [NumberField K] {A : Env X} {N_ord : ℕ}
  (F : CascadeFamily K A J D N_ord C)

abbrev off : J → ℝ := F.ordMux.off
abbrev tap : J → TapList X := F.ordMux.tap

lemma off_pos (s : J) : 0 < F.off s := F.ordMux.off_pos s

/-- Noise index across all cascades. -/
abbrev CascNoise : Type := Σ c : C, Fin ((F.casc c).n + 1) × Fin (F.casc c).m

/-- Assignments for the combined ordinary + cascade sensor at seed scale `b`. -/
abbrev Assign (b : ℝ) : Type :=
  (J → X) × (F.ordMux.Noise → Seed b) × (F.CascNoise → Seed b)

/-- Combined noise tap depth for cascade noise `u`. -/
def cascLevel (S : ℝ) (u : F.CascNoise) : ℝ :=
  (F.casc u.1).level S u.2.1 u.2.2

section CombinedDefs

variable [Fintype J] [Fintype D] [Fintype C]

/-- Environment for the combined assignments at seed scale `b`. -/
def env (b : ℝ) : Env (F.Assign b) :=
  (Env.pi (fun _ => A)).prod
    ((Env.pi (fun u => Env.atom u.2.2.val (Seed b))).prod
      (Env.pi (fun u => Env.atom (F.casc u.1).sec (Seed b))))

/-- Combined tap list at spacing `S` and seed scale `b`. -/
def combTap (S b : ℝ) : TapList (F.Assign b) :=
  TapList.ask id 0 +
    ((∑ s : J, ((F.tap s).raise (F.off s * S)).pull (fun x => x.1 s)) +
      ((∑ u : F.ordMux.Noise, TapList.ask (fun x => x.2.1 u) (F.ordMux.level 1 S u)) +
        (∑ u : F.CascNoise, TapList.ask (fun x => x.2.2 u) (F.cascLevel S u))))

lemma tends_log_card [Finite X] [Nonempty X] :
    Tendsto (fun b : ℝ => Real.log (Nat.card (F.Assign b)) / b) atTop (𝓝 0) := by
  let c₀ : ℝ := Real.log (Nat.card (J → X))
  let Nn : ℕ := Nat.card F.ordMux.Noise + Nat.card F.CascNoise
  have h (b : ℝ) : Real.log (Nat.card (F.Assign b)) / b =
      c₀ / b + (Nn : ℝ) * (Real.log (Nat.card (Seed b)) / b) := by
    unfold Assign
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fun (α := F.ordMux.Noise),
      Nat.card_fun (α := F.CascNoise),
      Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
        (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
          (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))),
      Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')),
      Real.log_pow, Real.log_pow]
    simp only [c₀, Nn, Nat.cast_add]; ring
  simp_rw [h]
  have h1 := (tendsto_const_nhds (x := c₀)).div_atTop tendsto_id
  have h2 := Seed.tends_log_card.const_mul (Nn : ℝ)
  simpa only [id_eq, mul_zero, add_zero] using h1.add h2

/-- Target reading on sheet `s : J` combining `tap s`, ordinary windows on `s`, and cascade windows
on `s`. -/
def sheetRead [Finite X] [Nonempty X] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) (δ_ord : D → ℝ) (s : J) : Read L.series (fun _ => A) :=
  (F.tap s).read L.series A ⊔
    (Finset.univ.sup fun i : D =>
      Finset.univ.sup fun k : Fin N_ord =>
        if F.ordMux.page i k = s then
          (F.ordMux.win i).read L (F.ordMux.band i k) (F.ordMux.top i k)
            (δ_ord i + (F.ordMux.win i).slope v κ)
        else ⊥) ⊔
    (Finset.univ.sup fun c : C =>
      Finset.univ.sup fun j : Fin (F.casc c).n =>
        if (F.casc c).page j = s then
          Finset.univ.sup fun i : Fin (F.casc c).m =>
            ((F.casc c).win j i).read L ((F.casc c).band j i) ((F.casc c).top j i) 0
        else ⊥)

/-- Combined target window cost across all sheets `s : J`. -/
def combCost [Finite X] [Nonempty X] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) (δ_ord : D → ℝ) : ℝ :=
  ∑ s : J, Asymptotic.st (F.sheetRead L δ_ord s).cost

private lemma tap_le_id_comb [Finite X] [Nonempty X] {Y : Type} {a t : ℝ} (h : a ≤ t)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} (f : X → Y) :
    (Read.tap (up a) (fun _ => f) : Read L.series (fun _ => A)) ≤
      Read.tap (up t) (fun _ => id) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ht := (World.sees_tap.mp hx).2
  exact World.sees_tap.mpr ⟨hx.assigns, (ht.map (fun _ => f)).cool (by simp [h])⟩

private lemma eventually_tapList_le [Finite X] [Nonempty X] (v : FinPlace K) (κ : ℝ) (b : TapList X) :
    ∀ᶠ t in atTop, ∀ L : ScaledModel v κ, b.read L.series A ≤ Read.tap (up t) (fun _ => id) := by
  induction b using TapList.induct with
  | zero => simp
  | ask f a =>
    filter_upwards [eventually_ge_atTop a] with t ht L
    rw [TapList.read_ask]
    exact tap_le_id_comb ht f
  | add _ _ hs hr =>
    filter_upwards [hs, hr] with t h₁ h₂ L
    rw [TapList.read_add]
    exact sup_le (h₁ L) (h₂ L)

omit [Fintype J] in
/-- Uniform upper bound on `(F.sheetRead L δ_ord s).cost` across all `L : ScaledModel v κ`. -/
lemma sheetRead_bounded [Costs] [Profiles] [Finite X] [Nonempty X]
    (v : FinPlace K) (κ : ℝ) (δ_ord : D → ℝ) (s : J) :
    ∃ M : ℝ, ∀ L : ScaledModel v κ, (F.sheetRead L δ_ord s).cost ≤ const L.U M := by
  have hord : ∀ (i : D) (k : Fin N_ord), ∀ᶠ t in atTop, ∀ L : ScaledModel v κ,
      (F.ordMux.win i).read L (F.ordMux.band i k) (F.ordMux.top i k)
          (δ_ord i + (F.ordMux.win i).slope v κ) ≤
        Read.tap (up t) (fun _ => id) := fun i k => by
    obtain ⟨a, ha⟩ := ((F.ordMux.band i k).window_lid 0 (F.ordMux.top i k)
      (δ_ord i + (F.ordMux.win i).slope v κ)).bdd
    filter_upwards [eventually_ge_atTop a] with t ht L
    refine ((F.ordMux.win i).read_le_tap_top L fun r hr => ?_).trans (tap_le_id_comb ht _)
    specialize ha r ((F.ordMux.band i k).pos.trans_le hr.1)
    rw [Band.lid_of_mem _ _ _ _ hr] at ha
    exact (le_max_right ..).trans ha
  have hcasc : ∀ (c : C) (j : Fin (F.casc c).n) (i : Fin (F.casc c).m),
      ∀ᶠ t in atTop, ∀ L : ScaledModel v κ,
        ((F.casc c).win j i).read L ((F.casc c).band j i) ((F.casc c).top j i) 0 ≤
          Read.tap (up t) (fun _ => id) := fun c j i => by
    obtain ⟨a, ha⟩ := (((F.casc c).band j i).window_lid 0 ((F.casc c).top j i) 0).bdd
    filter_upwards [eventually_ge_atTop a] with t ht L
    refine (((F.casc c).win j i).read_le_tap_top L fun r hr => ?_).trans (tap_le_id_comb ht _)
    specialize ha r (((F.casc c).band j i).pos.trans_le hr.1)
    rw [Band.lid_of_mem _ _ _ _ hr] at ha
    exact (le_max_right ..).trans ha
  obtain ⟨t, ht, hb, ho, hc⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and
      ((eventually_tapList_le (A := A) v κ (F.tap s)).and
        ((eventually_all.mpr fun i => eventually_all.mpr fun k => hord i k).and
          (eventually_all.mpr fun c => eventually_all.mpr fun j =>
            eventually_all.mpr fun i => hcasc c j i)))).exists
  refine ⟨A.drift (up t), fun L => ?_⟩
  rw [← Asymptotic.mk_const, ← Read.cost_tap_drift ht]
  refine Read.cost_mono (sup_le (sup_le (hb L) (Finset.sup_le fun i _ => Finset.sup_le fun k _ => ?_))
    (Finset.sup_le fun c _ => Finset.sup_le fun j _ => ?_))
  · split_ifs
    · exact ho i k L
    · exact bot_le
  · split_ifs
    · exact Finset.sup_le fun i _ => hc c j i L
    · exact bot_le

lemma combCost_eq [Costs] [Profiles] [Finite X] [Nonempty X]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (δ_ord : D → ℝ) :
    const L.U (F.combCost L δ_ord) = ∑ s : J, (F.sheetRead L δ_ord s).cost := by
  rw [combCost, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨M, hM⟩ := F.sheetRead_bounded v κ δ_ord s
  exact const_st_of_nonneg (Read.cost_nonneg _) (hM L)

lemma combCost_bounded [Costs] [Profiles] [Finite X] [Nonempty X]
    (v : FinPlace K) (κ : ℝ) (δ_ord : D → ℝ) :
    ∃ M : ℝ, ∀ L : ScaledModel v κ, |F.combCost L δ_ord| ≤ M := by
  choose M hM using F.sheetRead_bounded v κ δ_ord
  refine ⟨∑ s : J, M s, fun L => (const_le (u := L.U)).mp ?_⟩
  rw [const_abs, F.combCost_eq L δ_ord,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => Read.cost_nonneg _), map_sum]
  exact Finset.sum_le_sum fun s _ => hM s L

/-- Combined place-independent baseline `c_b` (`eq:A-C` + ordinary baseline + sheet drifts). -/
def combBaseCost (S b : ℝ) (μ : Sector → Measure ℝ) : ℝ :=
  (∑ s : J, A.drift (up (F.off s * S))) +
  (∑ u : F.ordMux.Noise, (Env.atom u.2.2.val (Seed b)).drift (up (F.ordMux.level 1 S u))) +
  (∑ u : F.CascNoise, (Env.atom (F.casc u.1).sec (Seed b)).drift (up (F.cascLevel S u))) +
  (∑ i : D, ∑ a : F.ordMux.Piece i, ∫ r, (F.ordMux.curve 1 S 0 i a).resid r ∂(μ a.val)) +
  (∑ c : C, ∑ i : Fin (F.casc c).m, ∫ r, ((F.casc c).curve S i).resid r ∂(μ (F.casc c).sec))

def combBaseline {v : FinPlace K} {κ : ℝ} (S : ℝ) (L : ScaledModel v κ) (b : L.I → ℝ) :
    Asymptotic L.u :=
  Asymptotic.mk L.u fun k => F.combBaseCost S (b k) (fun I => (L.lab k).μ I (L.b k))

/-- Unperturbed cascade recursion `z_n = w_n`, `z_j = x_j + w_j + V_{j+1} * z_{j+1}` in a field `E`
expressed directly in closed form `∑_{k=0}^n (∏_{r=1}^k V_r) * (x_k + w_k)`. -/
def unpertSignal {E : Type} [CommRing E] (eK : K →+* E) (eSeed : ∀ b, Seed b → E)
    (b : ℝ) (c : C) (i : Fin (F.casc c).m) (V : Fin ((F.casc c).n + 1) → E)
    (x : F.Assign b) : E :=
  V 0 * ∑ k : Fin ((F.casc c).n + 1),
    (∏ r : Fin ((F.casc c).n + 1), if 1 ≤ r.val ∧ r.val ≤ k.val then V r else 1) *
      (Fin.lastCases 0 (fun j => eK ((F.casc c).x j i (x.1 ((F.casc c).page j)))) k +
        eSeed b (x.2.2 ⟨c, k, i⟩))

/-- Raw cost of the combined unperturbed sensor (ordinary `ordMux` power legs + cascade power legs
at `up (S^2)`). -/
def unpertRaw [Finite X] [Nonempty X] {F_alg : Type} [Field F_alg] [CharZero F_alg]
    [IsAlgClosed F_alg] {v : FinPlace K} {κ : ℝ} (S : ℝ)
    (L : ScaledModel v κ) (b : L.I → ℝ) (e : K →+* F_alg) (σ : F_alg →+* L.B)
    (z_ord : L.I → ∀ i : D, F.ordMux.Term i → L.B)
    (V_casc : L.I → ∀ c : C, Fin ((F.casc c).n + 1) → Fin (F.casc c).m → L.B) :
    Asymptotic L.u :=
  Asymptotic.mk L.u fun k =>
    (Body.view (L.lab k).lab (F.combTap S (b k)).view +
      (∑ i : D, (Leg.power (L.lab k).lab (fun x : F.Assign (b k) =>
        (F.ordMux.rig e 1 S true (b k)).signal σ (z_ord k) i (x.1, x.2.1))).atSite (up (S ^ 2))) +
      (∑ c : C, ∑ i : Fin (F.casc c).m, (Leg.power (L.lab k).lab (fun x : F.Assign (b k) =>
        F.unpertSignal (σ.comp e) (fun _ s => σ (Seed.value F_alg s)) (b k) c i
          (fun j => V_casc k c j i) x)).atSite (up (S ^ 2)))).cost (F.env (b k))

/-! ### Part 3.3 · Lemma `lem:A2` (Unperturbed Combined Cascade + Ordinary Replacement) -/

section OrdScheduleHelpers

private def ordSchedPath {P : WindowPrice.Mux K A J D N_ord} {v : FinPlace K} {κ : ℝ}
    (S : P.Schedule v κ) (i : D) (a : P.Piece i) : Sensor.Trajectory N_ord where
  B := P.base i
  h := S.h
  pos := S.pos
  off := if a.val = (P.win i).cut.J then P.start i else (N_ord : ℝ)
  large := by
    split_ifs
    · exact (P.start_gt i).le
    · exact le_rfl
  top j := if a.val = (P.win i).cut.J then Fin.lastCases 0 (P.top i) j else 0
  last := by
    split_ifs
    · exact Fin.lastCases_last
    · rfl

omit [NumberField K] [Fintype J] [Fintype D] [Fintype C] in
private lemma ordSchedPath_curve {P : WindowPrice.Mux K A J D N_ord} {v : FinPlace K} {κ : ℝ}
    (S : P.Schedule v κ) (T : ℝ) (g : Fin (N_ord + 1) → ℝ) (i : D) (a : P.Piece i) :
    P.curve S.h T g i a = (ordSchedPath S i a).curve g T := by
  unfold WindowPrice.Mux.curve Sensor.Trajectory.curve
  congr 1
  funext j
  dsimp only [WindowPrice.Mux.level, ordSchedPath]
  split_ifs
  · rfl
  · simp

omit [NumberField K] [Fintype J] [Fintype D] [Fintype C] in
private lemma ordSchedPath_off_core {P : WindowPrice.Mux K A J D N_ord} {v : FinPlace K} {κ : ℝ}
    (S : P.Schedule v κ) (i : D) : (ordSchedPath S i (P.core i)).off = P.start i := by
  simp [ordSchedPath, WindowPrice.Mux.core]

omit [Fintype J] [Fintype D] [Fintype C] in
private lemma ordSchedPath_sent_core {P : WindowPrice.Mux K A J D N_ord} {v : FinPlace K} {κ : ℝ}
    (S : P.Schedule v κ) (T : ℝ) (lower : Bool) (i : D) (j : Fin N_ord) :
    S.depth T lower i j = (ordSchedPath S i (P.core i)).sent (S.γ i) (S.η i) lower j T := by
  rw [Sensor.Trajectory.sent, ordSchedPath_off_core, WindowPrice.Mux.Schedule.depth,
    WindowPrice.Mux.Schedule.curve, ordSchedPath_curve]
  rfl

omit [Fintype J] [Fintype D] [Fintype C] in
private lemma ordSchedPath_target_core {P : WindowPrice.Mux K A J D N_ord} {v : FinPlace K} {κ : ℝ}
    (S : P.Schedule v κ) (i : D) (j : Fin N_ord) :
    S.target i j = (ordSchedPath S i (P.core i)).target (S.γ i) (S.η i) j := by
  have he : S.γ i j.castSucc - S.η i j = S.δ i + (P.win i).slope v κ := by
    unfold WindowPrice.Mux.Schedule.γ WindowPrice.Mux.Schedule.η
    ring
  rw [Sensor.Trajectory.target, he, WindowPrice.Mux.Schedule.target]
  simp [ordSchedPath, WindowPrice.Mux.band, WindowPrice.Mux.core]

omit [Fintype J] [Fintype C] in
private lemma ordSched_eventually_ok {P : WindowPrice.Mux K A J D N_ord} {v : FinPlace K} {κ : ℝ}
    (S : P.Schedule v κ) : ∀ᶠ T in atTop, S.OK T := by
  have hcurve (f : D → Fin (N_ord + 1) → ℝ) :
      ∀ᶠ T in atTop, ∀ i a, (P.curve S.h T (f i) i a).Valid := by
    simp_rw [ordSchedPath_curve]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      Sensor.Trajectory.eventually_curve ..
  have hport : ∀ᶠ T in atTop, ∀ i, (S.port T i).Valid :=
    eventually_all.mpr fun i =>
      Sensor.Trajectory.eventually_port _ (ordSchedPath_off_core S i).le (S.η i)
  have hw : ∀ᶠ T in atTop, ∀ l i j, Profile.Window 0 (S.depth T l i j) := by
    simp_rw [ordSchedPath_sent_core]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => Sensor.Trajectory.eventually_window ..
  have he : ∀ᶠ T in atTop, ∀ i j a, a ≠ P.core i → ∀ r, 0 < r →
      (S.curve T i a).cap r ≤ (S.port T i).line j r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun a => eventually_all.mpr fun ha => ?_
    have ho : (ordSchedPath S i a).off < P.start i := by
      have hne : a.val ≠ (P.win i).cut.J := fun h => ha (Subtype.ext h)
      simpa [ordSchedPath, hne] using P.start_gt i
    simp_rw [WindowPrice.Mux.Schedule.curve, ordSchedPath_curve]
    exact Sensor.Trajectory.eventually_exterior _ (S.γ i) (S.η i) j ho
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt S.pos S.δ S.β,
    hcurve S.γ, hcurve 0, hport, hw, he] with T ht hs hc hn hp hw he
  exact ⟨ht, hs, hc, hn, hp, hw, fun i j _ => he i j _⟩

omit [Fintype C] in
private lemma ordSched_tends_error {P : WindowPrice.Mux K A J D N_ord} {v : FinPlace K} {κ : ℝ}
    (S : P.Schedule v κ) (lower : Bool) :
    Tendsto (fun T => S.error T lower) atTop (𝓝 0) := by
  have hslot (i : D) (j : Fin N_ord) : Tendsto (fun T => S.slotErr T lower i j) atTop (𝓝 0) := by
    unfold WindowPrice.Mux.Schedule.slotErr
    simp_rw [ordSchedPath_sent_core, ordSchedPath_target_core]
    simpa only [mul_zero] using (Sensor.Trajectory.tends_sent ..).const_mul (P.win i).cut.J.mass
  unfold WindowPrice.Mux.Schedule.error
  simpa using tendsto_finsetSum Finset.univ fun _ _ =>
    tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => hslot i j

private def ordSchedAdjustment {P : WindowPrice.Mux K A J D N_ord} {v : FinPlace K} {κ : ℝ}
    (S : P.Schedule v κ) (T : ℝ) : ℝ :=
  ∑ i : D, ∑ a : P.Piece i, a.val.mass *
    ∫ r, (ordSchedPath S i a).reduction (S.γ i) T r ∂logHaar

omit [Fintype J] [Fintype C] in
private lemma ordSched_tends_adjustment {P : WindowPrice.Mux K A J D N_ord} {v : FinPlace K} {κ : ℝ}
    (S : P.Schedule v κ) :
    Tendsto (ordSchedAdjustment S) atTop (𝓝 (P.correction v κ S.β)) := by
  unfold ordSchedAdjustment WindowPrice.Mux.correction
  refine tendsto_finsetSum _ fun i _ => ?_
  have hg : (∑ j : Fin (N_ord + 1), Sensor.prob (P.base i) j * S.β i j) + (P.win i).slope v κ =
      ∑ j : Fin (N_ord + 1), Sensor.prob (P.base i) j * S.γ i j := by
    simp only [WindowPrice.Mux.Schedule.γ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      Sensor.sum_prob, one_mul]
  have hm : (P.win i).cut.I.mass = ∑ a : P.Piece i, a.val.mass := by
    rw [(P.win i).cut.partition_parts.mass]
    exact (Finset.sum_attach _ _).symm
  rw [WindowPrice.Mux.weight, div_mul_eq_mul_div, mul_div_assoc, hm, hg, Finset.sum_mul]
  exact tendsto_finsetSum _ fun a _ =>
    ((ordSchedPath S i a).tends_reduction (S.γ i)).const_mul a.val.mass

omit [Fintype J] [Fintype D] [Fintype C] in
private lemma ordSched_zoom_reduction [Bose] {P : WindowPrice.Mux K A J D N_ord}
    {v : FinPlace K} {κ : ℝ} {S : P.Schedule v κ} {T : ℝ}
    (ho : S.OK T) (L : ScaledModel v κ) (i : D) (a : P.Piece i) :
    Tendsto (fun k =>
      (∫ r, (P.curve S.h T 0 i a).resid r ∂((L.lab k).μ a.val (L.b k))) -
      (∫ r, (S.curve T i a).resid r ∂((L.lab k).μ a.val (L.b k))))
      L.u (𝓝 (a.val.mass * ∫ r, (ordSchedPath S i a).reduction (S.γ i) T r ∂logHaar)) := by
  have hi : Integrable ((ordSchedPath S i a).reduction (S.γ i) T) logHaar := by
    apply Sensor.Trajectory.integrable_reduction
    · rw [← ordSchedPath_curve]; exact ho.nominal i a
    · rw [← ordSchedPath_curve]; exact ho.curve i a
  refine (Bose.tends_μ L.lab a.val L.tendsto_b hi).congr fun k => ?_
  rw [← integral_sub (Sensor.integral_ready _ _ _ (ho.nominal i a).radial_resid)
    (Sensor.integral_ready _ _ _ (ho.curve i a).radial_resid)]
  simp_rw [WindowPrice.Mux.Schedule.curve, ordSchedPath_curve]
  rfl

end OrdScheduleHelpers

set_option maxHeartbeats 1600000 in
/-- **Lemma `lem:A2`** (`§5.3`): Unperturbed combined cascade + ordinary power sensor minus
place-independent baseline `combBaseline` equals `combCost L δ_ord - ordMux.correction v κ β_ord`
up to arbitrary `ε > 0` for all sufficiently large `S`, uniformly over all `L : ScaledModel v κ`. -/
theorem lem_A2 [Costs] [Bose] [Profiles] [Finite X] [Nonempty X]
    (v : FinPlace K) (κ : ℝ) (δ_ord : D → ℝ) (β_ord : D → Fin (N_ord + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S in atTop, ∀ (L : ScaledModel v κ) (b : L.I → ℝ), (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ {F_alg : Type} [Field F_alg] [CharZero F_alg] [IsAlgClosed F_alg]
        (e : K →+* F_alg) (σ : F_alg →+* L.B), σ.comp e = L.emb →
        ∀ (z_ord : L.I → ∀ i : D, F.ordMux.Term i → L.B)
          (V_casc : L.I → ∀ c : C, Fin ((F.casc c).n + 1) → Fin (F.casc c).m → L.B),
          (∀ k i t, (L.lab k).av (z_ord k i t) =
            Real.exp (-(F.ordMux.score 1 S δ_ord β_ord i t / L.b k))) →
          (∀ k c j i, (L.lab k).av (V_casc k c j i) =
            Real.exp (-((F.casc c).dEdge S j i / L.b k))) →
          |F.unpertRaw S L b e σ z_ord V_casc - F.combBaseline S L b -
            const L.u (F.combCost L δ_ord - F.ordMux.correction v κ β_ord)| ≤
            const L.u ε := by
  let S_ord : F.ordMux.Schedule v κ := ⟨1, one_pos, δ_ord, β_ord⟩
  have hord_err : ∀ᶠ S in atTop, ∀ lower, S_ord.error S lower ≤ ε / 4 :=
    eventually_all.mpr fun l => (ordSched_tends_error S_ord l).eventually (ge_mem_nhds (by positivity))
  have hcasc_err : ∀ᶠ S in atTop, ∀ lower,
      (∑ _s : J, ∑ c : C, ∑ j : Fin (F.casc c).n, ∑ i : Fin (F.casc c).m,
        (F.casc c).slotErr S lower j i) ≤ ε / 4 := by
    refine eventually_all.mpr fun l => ?_
    have ht : Tendsto (fun S => ∑ _s : J, ∑ c : C, ∑ j : Fin (F.casc c).n,
        ∑ i : Fin (F.casc c).m, (F.casc c).slotErr S l j i) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun _ _ =>
        tendsto_finsetSum Finset.univ fun c _ =>
          tendsto_finsetSum Finset.univ fun j _ =>
            tendsto_finsetSum Finset.univ fun i _ => (F.casc c).tends_slotErr l j i
    exact ht.eventually (ge_mem_nhds (by positivity))
  have hcasc_ok : ∀ᶠ S in atTop,
      (∀ c i, ((F.casc c).curve S i).Valid) ∧
      (∀ c i, ((F.casc c).port S i).Valid) ∧
      (∀ l c j i, Profile.Window 0 (((F.casc c).port S i).depth ((F.casc c).curve S i) l j)) ∧
      (∀ c j i, 0 < (F.casc c).dEdge S j i) := by
    have h1 := eventually_all.mpr fun c => eventually_all.mpr fun i => (F.casc c).eventually_curve_valid i
    have h2 := eventually_all.mpr fun c => eventually_all.mpr fun i => (F.casc c).eventually_port_valid i
    have h3 := eventually_all.mpr fun l => eventually_all.mpr fun c => eventually_all.mpr fun j =>
      eventually_all.mpr fun i => (F.casc c).eventually_depth_window l j i
    have h4 := eventually_all.mpr fun c =>
      (eventually_gt_atTop (F.casc c).start).mono fun S hS j i => (F.casc c).dEdge_pos hS j i
    filter_upwards [h1, h2, h3, h4] with S h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  filter_upwards [ordSched_eventually_ok S_ord, hord_err, hcasc_err, hcasc_ok,
    Metric.tendsto_nhds.mp (ordSched_tends_adjustment S_ord) (ε / 2) (half_pos hε)]
    with S hord_ok hord_e hcasc_e ⟨hc_cur, hc_prt, hc_win, hc_dpos⟩ hadj
  intro L b hb F_alg _ _ _ e σ heσ z_ord V_casc hz_ord hV_casc
  -- Build the ordinary `Mux.Schedule.Run` `R_ord` to reuse ALL ordinary sensor lemmas!
  let R_ord : S_ord.Run S L :=
    { ok := hord_ok, live := true, b, scale := hb, F := F_alg, e, σ, emb := heσ,
      z := z_ord, av := hz_ord }
  have hrb_eq (s : J) : S_ord.raiseBy S s = F.off s * S := by
    simp [Mux.Schedule.raiseBy, S_ord, off]
  have hbare_eq (s : J) : R_ord.bare s = (F.tap s).read L.series A := by
    simp [Mux.Schedule.Run.bare, R_ord, tap]
  -- Environments & seed/page spaces for combined transcript
  let pageEnv : L.ι → Env (J → X) := fun _ => Env.pi (fun _ => A)
  let ordSeedEnv (j : L.ι) : Env (F.ordMux.Noise → Seed (b j.1)) :=
    Env.pi (fun u => Env.atom u.2.2.val (Seed (b j.1)))
  let cascSeedEnv (j : L.ι) : Env (F.CascNoise → Seed (b j.1)) :=
    Env.pi (fun u => Env.atom (F.casc u.1).sec (Seed (b j.1)))
  let noiseEnv (j : L.ι) : Env ((F.ordMux.Noise → Seed (b j.1)) × (F.CascNoise → Seed (b j.1))) :=
    (ordSeedEnv j).prod (cascSeedEnv j)
  let fullEnv (j : L.ι) : Env (F.Assign (b j.1)) := (pageEnv j).prod (noiseEnv j)
  -- Helper for cascade noise reduction `cascNoise`
  let cascNoise (j : L.ι) (s : Seed (b j.1)) : L.R j := L.red j (σ (Seed.value F_alg s))
  have hcascNoise_typed (u : F.CascNoise) :
      ∀ᶠ j in L.U, (Env.atom (F.casc u.1).sec (Seed (b j.1))).Typed (F.casc u.1).sec (cascNoise j) :=
    .of_forall fun _ => Env.typed_atom
  have hsig_typed (c : C) (t : Fin (F.casc c).n) (i : Fin (F.casc c).m) :
      ∀ᶠ j in L.U, A.Typed (F.casc c).sec (fun x => L.glob j ((F.casc c).x t i x)) :=
    .of_forall fun j x y h => congrArg (L.glob j) ((F.casc c).x_typed t i h)
  -- Cumulative phase scalars `cPhase c k i m := ∏_{1 ≤ r ≤ k} V_casc m c r i`!
  let cPhase (c : C) (k : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) (m : L.I) : L.B :=
    ∏ r : Fin ((F.casc c).n + 1), if 1 ≤ r.val ∧ r.val ≤ k.val then V_casc m c r i else 1
  have hcPhase_av (c : C) (k : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) (m : L.I) :
      (L.lab m).av (cPhase c k i m) = Real.exp (-((F.casc c).slope S k i / L.b m)) := by
    unfold cPhase CascadeSpec.slope
    rw [map_prod, Finset.sum_div, neg_eq_neg_one_mul, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    split_ifs with h
    · rw [hV_casc]; congr 1; ring
    · simp
  have hcPhase_O (c : C) (k : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) (m : L.I) :
      cPhase c k i m ∈ (L.lab m).O := by
    by_cases hk : k.val = 0
    · have h1 : cPhase c k i m = 1 := by
        refine Finset.prod_eq_one fun r _ => ite_eq_right fun ⟨h1, h2⟩ => by omega
      rw [h1]; exact one_mem _
    · refine (L.lab m).mem_O_of_lt ?_
      rw [hcPhase_av, Real.exp_lt_one_iff, neg_neg_iff_pos]
      have hsl_pos : 0 < (F.casc c).slope S k i := by
        unfold CascadeSpec.slope
        have hmem : k ∈ Finset.univ := Finset.mem_univ k
        have hterm_nn : ∀ r : Fin ((F.casc c).n + 1),
            0 ≤ if 1 ≤ r.val ∧ r.val ≤ k.val then (F.casc c).dEdge S r i else 0 := fun r => by
          split_ifs
          · exact (hc_dpos c r i).le
          · exact le_rfl
        have hsingle := Finset.single_le_sum (fun r _ => hterm_nn r) hmem
        have hcond : 1 ≤ k.val ∧ k.val ≤ k.val := ⟨Nat.pos_of_ne_zero hk, le_rfl⟩
        rw [ite_eq_left hcond] at hsingle
        exact (hc_dpos c k i).trans_le hsingle
      exact div_pos hsl_pos (L.b_pos m)
  have hcPhase_val (c : C) (k : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) :
      L.Val (fun j => L.red j (cPhase c k i j.1)) ((F.casc c).slope S k i) := by
    refine ⟨cPhase c k i, .of_forall fun m => ⟨hcPhase_O c k i m,
      ne_zero_of_map ((hcPhase_av c k i m).trans_ne (Real.exp_pos _).ne')⟩,
      .of_forall fun _ => rfl, ?_⟩
    refine tendsto_const_nhds.congr fun m => ?_
    rw [hcPhase_av, Real.log_exp, neg_neg, mul_div_cancel₀ _ (L.b_pos m).ne']
  -- Cascade reduced signal mix, noise mix, and total mix
  let cSigMix (c : C) (i : Fin (F.casc c).m) (j : L.ι) (x : J → X) : L.R j :=
    ∑ t : Fin (F.casc c).n,
      L.red j (cPhase c t.castSucc i j.1) * L.glob j ((F.casc c).x t i (x ((F.casc c).page t)))
  let cNoiseMix (c : C) (i : Fin (F.casc c).m) (j : L.ι) (y : F.CascNoise → Seed (b j.1)) : L.R j :=
    ∑ k : Fin ((F.casc c).n + 1), L.red j (cPhase c k i j.1) * cascNoise j (y ⟨c, k, i⟩)
  let cMix (c : C) (i : Fin (F.casc c).m) (j : L.ι) (x : F.Assign (b j.1)) : L.R j :=
    cSigMix c i j x.1 + cNoiseMix c i j x.2.2
  have hcSigMix_typed (c : C) (i : Fin (F.casc c).m) :
      ∀ᶠ j in L.U, (pageEnv j).Typed (F.casc c).sec (cSigMix c i j) :=
    .of_forall fun j x y h => Finset.sum_congr rfl fun t _ =>
      congrArg (_ * L.glob j ·) ((F.casc c).x_typed t i (h ((F.casc c).page t)))
  have hcMix_typed (c : C) (i : Fin (F.casc c).m) :
      ∀ᶠ j in L.U, (fullEnv j).Typed (F.casc c).sec (cMix c i j) :=
    .of_forall fun j x y h => by
      dsimp only [cMix, cSigMix, cNoiseMix]
      congr 1
      · exact Finset.sum_congr rfl fun t _ =>
          congrArg (_ * L.glob j ·) ((F.casc c).x_typed t i (h.1 ((F.casc c).page t)))
      · exact Finset.sum_congr rfl fun k _ =>
          congrArg (_ * cascNoise j ·) (h.2.2 ⟨c, k, i⟩ le_rfl)
  -- Ordinary reduced mix pulled onto `fullEnv`
  let oMix (i : D) (j : L.ι) (x : F.Assign (b j.1)) : L.R j := R_ord.mix i j (x.1, x.2.1)
  have hoMix_typed (i : D) : ∀ᶠ j in L.U, (fullEnv j).Typed (F.ordMux.win i).cut.I (oMix i j) := by
    filter_upwards [R_ord.mix_typed i] with j hj x y h
    exact hj ⟨h.1, h.2.1⟩
  -- Combined page base & noise bases
  let cascNoiseBase : Read L.series cascSeedEnv :=
    Read.pi (fun u : F.CascNoise => (⊥ : Read L.series _).raise (F.cascLevel S u))
  let combNoiseBase : Read L.series noiseEnv := R_ord.noiseBase.prod cascNoiseBase
  let combBase : Read L.series fullEnv := R_ord.pageBase.prod combNoiseBase
  -- Combined sheet readings `combPages lower` (lower = true for lower bound, false for upper bound)
  let combPageRead (ordF : D → Fin N_ord → ℝ → ℝ)
      (cascF : ∀ c : C, Fin (F.casc c).n → Fin (F.casc c).m → ℝ → ℝ)
      (s : J) : Read L.series (fun _ => A) :=
    (F.tap s).read L.series A ⊔
      (Finset.univ.sup fun i : D =>
        Finset.univ.sup fun k : Fin N_ord =>
          if F.ordMux.page i k = s then
            (L.view (F.ordMux.win i).cut .id 0 (ordF i k)).read (R_ord.sig i)
          else ⊥) ⊔
      (Finset.univ.sup fun c : C =>
        Finset.univ.sup fun t : Fin (F.casc c).n =>
          if (F.casc c).page t = s then
            Finset.univ.sup fun i : Fin (F.casc c).m =>
              (L.win (F.casc c).sec .id 0 (cascF c t i)).read (fun j x => L.glob j ((F.casc c).x t i x))
          else ⊥)
  let combPages (lower : Bool) : Read L.series pageEnv :=
    Read.pi (fun s : J =>
      (combPageRead (S_ord.depth S lower)
        (fun c t i => ((F.casc c).port S i).depth ((F.casc c).curve S i) lower t) s).raise
          (F.off s * S))
  -- Cascade noise readings with profile family `g : CascNoise → ℝ → ℝ`
  let cEar (u : F.CascNoise) (f : ℝ → ℝ) : ℝ → ℝ :=
    Sensor.listen (F.cascLevel S u) ((F.casc u.1).slope S u.2.1 u.2.2) f
  let cascNoises (g : F.CascNoise → ℝ → ℝ) : Read L.series cascSeedEnv :=
    Read.pi (fun u : F.CascNoise =>
      ((L.win (F.casc u.1).sec .id 0 (cEar u (g u))).read cascNoise).raise (F.cascLevel S u))
  let cWinMode (u : F.CascNoise) : ℝ → ℝ := ((F.casc u.1).curve S u.2.2).full
  let cExtraMode (u : F.CascNoise) : ℝ → ℝ := ((F.casc u.1).curve S u.2.2).comp u.2.1
  let cSpace (g : F.CascNoise → ℝ → ℝ) : Asymptotic L.U :=
    ∑ u : F.CascNoise, Sensor.toll L (F.casc u.1).sec (cEar u (g u))
  let cExcess : Asymptotic L.U :=
    ∑ c : C, ∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec ((F.casc c).curve S i).resid
  -- Combined sends & transcript
  let oSend (f : ∀ i : D, F.ordMux.Piece i → ℝ → ℝ) : Read L.series fullEnv :=
    Finset.univ.sup fun i : D => Finset.univ.sup fun a : F.ordMux.Piece i =>
      (L.view (WindowPrice.Mux.Schedule.Run.focus F.ordMux i a) .id 0 (f i a)).read (oMix i)
  let cSend (g : ∀ c : C, Fin (F.casc c).m → ℝ → ℝ) : Read L.series fullEnv :=
    Finset.univ.sup fun c : C => Finset.univ.sup fun i : Fin (F.casc c).m =>
      (L.win (F.casc c).sec .id 0 (g c i)).read (cMix c i)
  let transcript (f : ∀ i : D, F.ordMux.Piece i → ℝ → ℝ)
      (g : ∀ c : C, Fin (F.casc c).m → ℝ → ℝ) : Read L.series fullEnv :=
    combBase ⊔ oSend f ⊔ cSend g
  let cFull (c : C) (i : Fin (F.casc c).m) : ℝ → ℝ := ((F.casc c).curve S i).full
  let cCap (c : C) (i : Fin (F.casc c).m) : ℝ → ℝ := ((F.casc c).curve S i).cap
  -- 1. Realization of `transcript R_ord.full cFull` by `unpertRaw`!
  have hreal_casc (c : C) (i : Fin (F.casc c).m) :
      ((L.win (F.casc c).sec .id 0 (cFull c i)).read (cMix c i) : Read L.series fullEnv).Realizes
        (fun j => (Leg.power (L.series.lab j) (fun x : F.Assign (b j.1) =>
          F.unpertSignal (σ.comp e) (fun _ s => σ (Seed.value F_alg s)) (b j.1) c i
            (fun r => V_casc j.1 c r i) x)).atSite (up (S ^ 2))) := by
    let lifted (j : L.ι) (x : F.Assign (b j.1)) : L.B :=
      ∑ k : Fin ((F.casc c).n + 1), cPhase c k i j.1 *
        (Fin.lastCases 0 (fun t => (σ.comp e) ((F.casc c).x t i (x.1 ((F.casc c).page t)))) k +
          σ (Seed.value F_alg (x.2.2 ⟨c, k, i⟩)))
    have hscaled (j : L.ι) (x : F.Assign (b j.1)) :
        V_casc j.1 c 0 i * lifted j x =
          F.unpertSignal (σ.comp e) (fun _ s => σ (Seed.value F_alg s)) (b j.1) c i
            (fun r => V_casc j.1 c r i) x := rfl
    have htyped (j : L.ι) : (fullEnv j).Typed (F.casc c).sec (lifted j) := fun x y h => by
      dsimp only [lifted]
      refine Finset.sum_congr rfl fun k _ => congrArg (cPhase c k i j.1 * ·) ?_
      congr 1
      · cases k using Fin.lastCases with
        | last => simp
        | cast t =>
          simp only [Fin.lastCases_castSucc]
          exact congrArg (fun z : 𝓞 K => (σ.comp e) (z : K)) ((F.casc c).x_typed t i (h.1 _))
      · exact congrArg (fun s => σ (Seed.value F_alg s)) (h.2.2 ⟨c, k, i⟩ le_rfl)
    have hlift : ∀ᶠ (j : L.ι) in L.U, ∀ x : F.Assign (b j.1),
        lifted j x ∈ (L.lab j.1).S j.2 ∧ L.red j (lifted j x) = cMix c i j x := by
      have hseed : ∀ᶠ (j : L.ι) in L.U, ∀ s : Seed (b j.1),
          σ (Seed.value F_alg s) ∈ (L.lab j.1).S j.2 := by
        rw [L.eventually_iff]
        exact .of_forall fun m => eventually_all.mpr fun (s : Seed (b m)) =>
          (L.lab m).eventually_mem_S ((L.lab m).mem_O_of_isIntegral
            ((Seed.value_integral F_alg s).map σ.toIntAlgHom))
      have hph : ∀ᶠ (j : L.ι) in L.U, ∀ k : Fin ((F.casc c).n + 1),
          cPhase c k i j.1 ∈ (L.lab j.1).S j.2 := by
        rw [L.eventually_iff]
        exact .of_forall fun m => eventually_all.mpr fun k =>
          (L.lab m).eventually_mem_S (hcPhase_O c k i m)
      filter_upwards [hseed, hph] with j hs hp x
      have hterm : ∀ k : Fin ((F.casc c).n + 1),
          cPhase c k i j.1 * (Fin.lastCases 0 (fun t => (σ.comp e) ((F.casc c).x t i (x.1 ((F.casc c).page t)))) k +
            σ (Seed.value F_alg (x.2.2 ⟨c, k, i⟩))) ∈ (L.lab j.1).S j.2 := fun k => by
        refine mul_mem (hp k) (add_mem ?_ (hs _))
        cases k using Fin.lastCases with
        | last => rw [Fin.lastCases_last]; exact zero_mem _
        | cast t =>
          rw [Fin.lastCases_castSucc, heσ]
          exact L.emb_mem _ _ _
      refine ⟨sum_mem fun k _ => hterm k, ?_⟩
      have hred_sum : L.red j (lifted j x) = ∑ k : Fin ((F.casc c).n + 1),
          L.red j (cPhase c k i j.1 *
            (Fin.lastCases 0 (fun t => (σ.comp e) ((F.casc c).x t i (x.1 ((F.casc c).page t)))) k +
              σ (Seed.value F_alg (x.2.2 ⟨c, k, i⟩)))) := by
        unfold lifted
        have hSsum : ∀ (s : Finset (Fin ((F.casc c).n + 1))),
            L.red j (∑ k ∈ s, cPhase c k i j.1 *
              (Fin.lastCases 0 (fun t => (σ.comp e) ((F.casc c).x t i (x.1 ((F.casc c).page t)))) k +
                σ (Seed.value F_alg (x.2.2 ⟨c, k, i⟩)))) =
            ∑ k ∈ s, L.red j (cPhase c k i j.1 *
              (Fin.lastCases 0 (fun t => (σ.comp e) ((F.casc c).x t i (x.1 ((F.casc c).page t)))) k +
                σ (Seed.value F_alg (x.2.2 ⟨c, k, i⟩)))) := fun s => by
          induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact (L.lab j.1).red_zero j.2
          | insert k s hk ih =>
            rw [Finset.sum_insert hk, Finset.sum_insert hk]
            exact ((L.lab j.1).red_add (hterm k) (sum_mem fun k' _ => hterm k')).trans
              (congrArg (_ + ·) ih)
        exact hSsum Finset.univ
      rw [hred_sum]
      have hterm_red : ∀ k : Fin ((F.casc c).n + 1),
          L.red j (cPhase c k i j.1 *
            (Fin.lastCases 0 (fun t => (σ.comp e) ((F.casc c).x t i (x.1 ((F.casc c).page t)))) k +
              σ (Seed.value F_alg (x.2.2 ⟨c, k, i⟩)))) =
          L.red j (cPhase c k i j.1) *
            Fin.lastCases 0 (fun t => L.glob j ((F.casc c).x t i (x.1 ((F.casc c).page t)))) k +
          L.red j (cPhase c k i j.1) * cascNoise j (x.2.2 ⟨c, k, i⟩) := fun k => by
        have h1 : Fin.lastCases 0 (fun t => (σ.comp e) ((F.casc c).x t i (x.1 ((F.casc c).page t)))) k ∈
            (L.lab j.1).S j.2 := by
          cases k using Fin.lastCases with
          | last => rw [Fin.lastCases_last]; exact zero_mem _
          | cast t => rw [Fin.lastCases_castSucc, heσ]; exact L.emb_mem _ _ _
        change (L.lab j.1).red j.2 _ = _
        rw [(L.lab j.1).red_mul (hp k) (add_mem h1 (hs _)),
          (L.lab j.1).red_add h1 (hs _), mul_add]
        congr 2
        cases k using Fin.lastCases with
        | last => rw [Fin.lastCases_last, Fin.lastCases_last]; exact (L.lab j.1).red_zero j.2
        | cast t =>
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, heσ]
          exact L.red_emb _ _
      simp_rw [hterm_red, Finset.sum_add_distrib]
      dsimp only [cMix, cSigMix, cNoiseMix]
      congr 1
      rw [Fin.sum_univ_castSucc, Fin.lastCases_last, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun t _ => by rw [Fin.lastCases_castSucc]
    have hl_eq : ∀ᶠ j in L.U, cMix c i j = fun x => L.red j (lifted j x) :=
      hlift.mono fun _ hj => funext fun x => (hj x).2.symm
    rw [Probe.read_congr (hcMix_typed c i) hl_eq]
    have hu := Eventually.of_forall (f := L.u.toFilter) fun m => hV_casc m c 0 i
    have hx := hlift.mono fun j hj => And.intro (htyped j) (fun x => (hj x).1)
    refine (L.realizes_hinge (t := S ^ 2) (hc_dpos c 0 i) hu hx).congr (.of_forall fun j => ?_)
    simp only [hscaled]
  have hcost_full : (transcript R_ord.full cFull).cost =
      outer L.u (LocalModel.U L.B) (F.unpertRaw S L b e σ z_ord V_casc) := by
    -- Realize `combBase`, `oSend R_ord.full`, and `cSend cFull`!
    have hreal_base : combBase.Realizes
        (fun j => Body.view (L.series.lab j) (F.combTap S (b j.1)).view) := by
      have hp_one (s : J) : ((R_ord.bare s).raise (S_ord.raiseBy S s)).Realizes
          (fun j => TapList.body (L.series.lab j) ((F.tap s).raise (F.off s * S))) := by
        rw [hrb_eq s, hbare_eq s, ← TapList.read_raise L.series A (F.tap s)
          (mul_nonneg (F.off_pos s).le hord_ok.t_pos.le)]
        exact TapList.realizes L.series A _
      have hp_base : R_ord.pageBase.Realizes
          (fun j => ∑ s : J, (TapList.body (L.series.lab j) ((F.tap s).raise (F.off s * S))).comap
            (fun x : J → X => x s)) :=
        Read.realizes_finset_sup (d := Finset.univ) (fun s _ =>
          (hp_one s).comap (.of_forall fun _ _ _ _ hr => hr s))
      have ho_one (u : F.ordMux.Noise) :
          ((⊥ : Read L.series (R_ord.atom u)).raise (F.ordMux.level 1 S u)).Realizes
            (fun j => Body.tap (L.series.lab j) (up (F.ordMux.level 1 S u)) id) := by
        rw [Read.raise_bot (R_ord.level_nonneg u)]
        exact Read.realizes_tap ..
      have ho_base : R_ord.noiseBase.Realizes
          (fun j => ∑ u : F.ordMux.Noise,
            (Body.tap (L.series.lab j) (up (F.ordMux.level 1 S u)) id).comap (fun y => y u)) :=
        Read.realizes_finset_sup (d := Finset.univ) (fun u _ =>
          (ho_one u).comap (.of_forall fun _ _ _ _ hr => hr u))
      have hc_one (u : F.CascNoise) :
          ((⊥ : Read L.series (fun j => Env.atom (F.casc u.1).sec (Seed (b j.1)))).raise
            (F.cascLevel S u)).Realizes
            (fun j => Body.tap (L.series.lab j) (up (F.cascLevel S u)) id) := by
        rw [Read.raise_bot (show 0 ≤ F.cascLevel S u from (hc_cur u.1 u.2.2).level u.2.1)]
        exact Read.realizes_tap ..
      have hc_base : cascNoiseBase.Realizes
          (fun j => ∑ u : F.CascNoise,
            (Body.tap (L.series.lab j) (up (F.cascLevel S u)) id).comap (fun y => y u)) :=
        Read.realizes_finset_sup (d := Finset.univ) (fun u _ =>
          (hc_one u).comap (.of_forall fun _ _ _ _ hr => hr u))
      have hnoise : combNoiseBase.Realizes
          (fun j => (∑ u : F.ordMux.Noise,
              (Body.tap (L.series.lab j) (up (F.ordMux.level 1 S u)) id).comap (fun y => y u)).comap Prod.fst +
            (∑ u : F.CascNoise,
              (Body.tap (L.series.lab j) (up (F.cascLevel S u)) id).comap (fun y => y u)).comap Prod.snd) :=
        (ho_base.comap (.of_forall fun _ => Env.local_fst)).sup
          (hc_base.comap (.of_forall fun _ => Env.local_snd))
      have htot := ((hp_base.comap (.of_forall fun _ => Env.local_fst)).sup
        (hnoise.comap (.of_forall fun _ => Env.local_snd))).add_tap_zero (fun _ => id)
      refine htot.congr (.of_forall fun j => ?_)
      change Body.tap (L.series.lab j) 0 id + _ = TapList.body (L.series.lab j) (F.combTap S (b j.1))
      simp only [combTap, map_add, map_sum, TapList.body_pull, TapList.body_ask, up_zero,
        Body.comap_add, Body.comap_sum, Body.comap_comap, Body.comap_tap]
      rfl
    have hreal_ord : (oSend R_ord.full).Realizes
        (fun j => ∑ i : D, (Leg.power (L.series.lab j) (fun x : F.Assign (b j.1) =>
          (F.ordMux.rig e 1 S true (b j.1)).signal σ (z_ord j.1) i (x.1, x.2.1))).atSite (up (S ^ 2))) := by
      refine Read.realizes_finset_sup (d := Finset.univ) fun i _ => ?_
      have hloc : ∀ᶠ (j : L.ι) in L.U,
          (fullEnv j).Local (R_ord.env j) (fun x : F.Assign (b j.1) => (x.1, x.2.1)) :=
        .of_forall fun _ _ _ _ h => ⟨h.1, h.2.1⟩
      have hcomap : (Finset.univ.sup fun a : F.ordMux.Piece i =>
          (L.view (WindowPrice.Mux.Schedule.Run.focus F.ordMux i a) .id 0 (R_ord.full i a)).read (oMix i) :
          Read L.series fullEnv) =
          (R_ord.send i (R_ord.full i)).comap (fun j (x : F.Assign (b j.1)) => (x.1, x.2.1)) := by
        refine Read.ext fun W z hz => ?_
        rw [World.sees_comap hloc]
        have hz' : W.Assigns R_ord.env (fun j ω => ((z j ω).1, (z j ω).2.1)) := hz.map hloc
        simp only [Mux.Schedule.Run.send, World.sees_finset_sup, hz, hz',
          Finset.mem_univ, forall_true_left, true_and]
        refine forall_congr' fun a => ?_
        exact (World.sees_read (hoMix_typed i)).trans
          ((and_iff_right hz).trans
            ((and_iff_right hz').symm.trans (World.sees_read (R_ord.mix_typed i)).symm))
      rw [hcomap]
      have h1 := (R_ord.realizes_send i).comap (B := fullEnv)
        (f := fun j (x : F.Assign (b j.1)) => (x.1, x.2.1)) hloc
      refine h1.congr (.of_forall fun j => ?_)
      change ((Leg.power (L.series.lab j) (R_ord.sensed i j.1)).atSite (up (1 * S ^ 2))).comap _ = _
      rw [one_mul, Leg.comap_atSite, Leg.comap_power (R_ord.sensed_integral i j.1)]
      rfl
    have hreal_c : (cSend cFull).Realizes
        (fun j => ∑ c : C, ∑ i : Fin (F.casc c).m, (Leg.power (L.series.lab j) (fun x : F.Assign (b j.1) =>
          F.unpertSignal (σ.comp e) (fun _ s => σ (Seed.value F_alg s)) (b j.1) c i
            (fun r => V_casc j.1 c r i) x)).atSite (up (S ^ 2))) :=
      Read.realizes_finset_sup fun c _ => Read.realizes_finset_sup fun i _ => hreal_casc c i
    have hall := (hreal_base.sup hreal_ord).sup hreal_c
    rw [hall.cost, unpertRaw, outer_mk]
    congr 1
    funext k
    have habsorb : Body.tap (L.series.lab k) 0 (id : F.Assign (b k.1) → F.Assign (b k.1)) +
        Body.view (L.series.lab k) (F.combTap S (b k.1)).view =
        Body.view (L.series.lab k) (F.combTap S (b k.1)).view := by
      rw [← up_zero, ← TapList.body_ask]
      change TapList.body (L.series.lab k) (TapList.ask id 0) +
        TapList.body (L.series.lab k) (F.combTap S (b k.1)) =
        TapList.body (L.series.lab k) (F.combTap S (b k.1))
      simp only [combTap, map_add, ← add_assoc]
      have hidem : TapList.body (L.series.lab k) (TapList.ask (id : F.Assign (b k.1) → _) 0) +
          TapList.body (L.series.lab k) (TapList.ask id 0) =
          TapList.body (L.series.lab k) (TapList.ask id 0) := by
        change Body.view _ _ + Body.view _ _ = Body.view _ _
        rw [← Body.view_sup, sup_idem]
      rw [hidem]
    rw [← add_assoc, ← add_assoc, habsorb]
    rfl
  -- 2. Characterize `W.Sees` for `combNoiseBase`, `cascNoises`, `combPages`, `transcript`!
  have hsees_cascNoiseBase : ∀ {W : World L.series} {y : W.Val (fun j => F.CascNoise → Seed (b j.1))},
      W.Sees cascNoiseBase y ↔
        ∀ u : F.CascNoise, (W.shift (-up (F.cascLevel S u))).Assigns
          (fun j => Env.atom (F.casc u.1).sec (Seed (b j.1))) (fun j ω => y j ω u) := fun {W y} => by
    rw [World.sees_pi]
    exact forall_congr' fun u => (World.sees_raise ((hc_cur u.1 u.2.2).level u.2.1)).trans World.sees_bot
  have htyped_cnIn : ∀ {W : World L.series} {y : W.Val (fun j => F.CascNoise → Seed (b j.1))},
      W.Sees cascNoiseBase y → ∀ u : F.CascNoise,
        W.Typed (F.casc u.1).sec (fun j ω => cascNoise j (y j ω u)) := fun {W y} hy u =>
    (World.assigns_pi.mp hy.assigns u).typed (hcascNoise_typed u)
  have hat_cnIn : ∀ {W : World L.series} {y : W.Val (fun j => F.CascNoise → Seed (b j.1))},
      W.Sees cascNoiseBase y → ∀ u : F.CascNoise,
        W.At (up (F.cascLevel S u)) (fun j ω => cascNoise j (y j ω u)) := fun {W y} hy u => by
    have h := (hsees_cascNoiseBase.mp hy u).zero.map cascNoise
    rwa [World.shift_at, sub_neg_eq_add, zero_add] at h
  have hcEar_iff : ∀ {W : World L.series} {y : W.Val (fun j => F.CascNoise → Seed (b j.1))},
      W.Sees cascNoiseBase y → ∀ (c : C) (k : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m)
        {f : ℝ → ℝ}, Profile.Radial 0 f →
      (W.Has (L.win (F.casc c).sec .id 0 f)
          (fun j ω => L.red j (cPhase c k i j.1) * cascNoise j (y j ω ⟨c, k, i⟩)) ↔
        (W.shift (-up (F.cascLevel S ⟨c, k, i⟩))).Has
          (L.win (F.casc c).sec .id 0 (cEar ⟨c, k, i⟩ f))
          (fun j ω => cascNoise j (y j ω ⟨c, k, i⟩))) := fun {W y} hy c k i {f} hf => by
    rw [← ScaledModel.view_full, ← ScaledModel.view_full]
    exact has_mul_iff (c := .full (F.casc c).sec) hf ((hc_cur c i).level k) (hcPhase_val c k i)
      (htyped_cnIn hy ⟨c, k, i⟩) (hat_cnIn hy ⟨c, k, i⟩)
  have hauto_casc_cap : ∀ {W : World L.series} {y : W.Val (fun j => F.CascNoise → Seed (b j.1))},
      W.Sees cascNoiseBase y → ∀ (c : C) (i : Fin (F.casc c).m),
        W.Has (L.win (F.casc c).sec .id 0 (cCap c i)) (fun j ω => cNoiseMix c i j (y j ω)) := fun {W y} hy c i => by
    have hsum_eq : (fun j ω => cNoiseMix c i j (y j ω)) =
        ∑ k : Fin ((F.casc c).n + 1),
          (fun j ω => L.red j (cPhase c k i j.1) * cascNoise j (y j ω ⟨c, k, i⟩)) := by
      funext j ω; simp [cNoiseMix]
    rw [hsum_eq]
    refine World.has_sum fun k _ => ?_
    rw [← ScaledModel.view_full]
    exact has_mul_auto (c := .full (F.casc c).sec) (hc_cur c i).radial_cap
      ((hc_cur c i).level k) (hcPhase_val c k i)
      (htyped_cnIn hy ⟨c, k, i⟩) (hat_cnIn hy ⟨c, k, i⟩)
      (fun r _ => ((F.casc c).curve S i).listen_cap r k)
  have hsees_cascNoises : ∀ {W : World L.series} {y : W.Val (fun j => F.CascNoise → Seed (b j.1))}
      {g : F.CascNoise → ℝ → ℝ}, (∀ u, Profile.Radial 0 (g u)) →
      (W.Sees (cascNoises g) y ↔ W.Sees cascNoiseBase y ∧
        ∀ (c : C) (k : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m),
          W.Has (L.win (F.casc c).sec .id 0 (g ⟨c, k, i⟩))
            (fun j ω => L.red j (cPhase c k i j.1) * cascNoise j (y j ω ⟨c, k, i⟩))) := fun {W y g} hg => by
    rw [World.sees_pi]
    have heq : (∀ u : F.CascNoise,
        W.Sees (((L.win (F.casc u.1).sec .id 0 (cEar u (g u))).read cascNoise).raise (F.cascLevel S u))
          (fun j ω => y j ω u)) ↔
        ∀ u : F.CascNoise,
          (W.shift (-up (F.cascLevel S u))).Assigns
            (fun j => Env.atom (F.casc u.1).sec (Seed (b j.1))) (fun j ω => y j ω u) ∧
          (W.shift (-up (F.cascLevel S u))).Has (L.win (F.casc u.1).sec .id 0 (cEar u (g u)))
            (fun j ω => cascNoise j (y j ω u)) :=
      forall_congr' fun u =>
        (World.sees_raise ((hc_cur u.1 u.2.2).level u.2.1)).trans (World.sees_read (hcascNoise_typed u))
    rw [heq]
    constructor
    · intro h
      have hb' := hsees_cascNoiseBase.mpr fun u => (h u).1
      exact ⟨hb', fun c k i => (hcEar_iff hb' c k i (hg _)).mpr (h ⟨c, k, i⟩).2⟩
    · rintro ⟨hb', h⟩ ⟨c, k, i⟩
      exact ⟨hsees_cascNoiseBase.mp hb' _, (hcEar_iff hb' c k i (hg _)).mp (h c k i)⟩
  have hcasc_noise_recover : ∀ {W : World L.series} {y : W.Val (fun j => F.CascNoise → Seed (b j.1))},
      W.Sees (cascNoises cExtraMode) y →
      (∀ c i, W.Has (L.win (F.casc c).sec .id 0 (cFull c i)) (fun j ω => cNoiseMix c i j (y j ω))) →
      W.Sees (cascNoises cWinMode) y := fun {W y} hx hs => by
    obtain ⟨hb', h⟩ := (hsees_cascNoises fun u => (hc_cur u.1 u.2.2).radial_comp u.2.1).mp hx
    refine (hsees_cascNoises fun u => (hc_cur u.1 u.2.2).radial_full).mpr ⟨hb', fun c k i => ?_⟩
    let crv := (F.casc c).curve S i
    have hcrv := hc_cur c i
    have he : ((F.casc c).curve S i).full = fun r => max (crv.pay k r) (crv.comp k r) :=
      funext fun _ => (crv.max_pay_comp k _).symm
    dsimp only
    rw [he, ← L.win_sup (hcrv.radial_pay k) (hcrv.radial_comp k), World.has_sup]
    refine ⟨?_, h c k i⟩
    have hsum_eq : (fun j ω => cNoiseMix c i j (y j ω)) =
        ∑ k' : Fin ((F.casc c).n + 1),
          (fun j ω => L.red j (cPhase c k' i j.1) * cascNoise j (y j ω ⟨c, k', i⟩)) := by
      funext j ω; simp [cNoiseMix]
    have hfull_k := hs c i
    rw [hsum_eq] at hfull_k
    refine Mux.Schedule.Run.has_of_sum k
      (hfull_k.mono (L.win_mono (hcrv.radial_pay k) hcrv.radial_full (fun r _ => crv.pay_le_full k r)))
      fun k' hne => (h c k' i).mono
        (L.win_mono (hcrv.radial_pay k) (hcrv.radial_comp k') (fun r _ => crv.pay_le_comp hne.symm r))
  -- Helper for typing & arrival depth of cascade signals from `R_ord.pageBase`
  have h_casc_base : ∀ {W : World L.series} {x : W.Val (fun _ => J → X)},
      W.Sees R_ord.pageBase x → ∀ (c : C) (t : Fin (F.casc c).n) (i : Fin (F.casc c).m),
        W.Typed (F.casc c).sec (fun j ω => L.glob j ((F.casc c).x t i (x j ω ((F.casc c).page t)))) ∧
        W.At (up (((F.casc c).port S i).level t))
          (fun j ω => L.glob j ((F.casc c).x t i (x j ω ((F.casc c).page t)))) := fun {W x} hb c t i => by
    have hoff_eq : F.off ((F.casc c).page t) * S = ((F.casc c).port S i).level t := by
      change F.ordMux.off ((F.casc c).page t) * S = ((F.casc c).start - (t.val : ℝ)) * S
      rw [F.page_off c t]
    have hpg := R_ord.sees_pageBase.mp hb ((F.casc c).page t)
    refine ⟨World.shift_typed.mp (hpg.assigns.typed (hsig_typed c t i)), ?_⟩
    have h := hpg.assigns.zero.map (fun j x' => L.glob j ((F.casc c).x t i x'))
    rw [World.shift_at, sub_neg_eq_add, zero_add, hrb_eq, hoff_eq] at h
    exact h
  -- Characterize `W.Sees (combPages lower) x`!
  have hsees_combPages : ∀ {W : World L.series} {x : W.Val (fun _ => J → X)} (lower : Bool),
      W.Sees (combPages lower) x ↔
        W.Sees R_ord.pageBase x ∧
        (∀ (i : D) (k : Fin N_ord), W.Has (L.view (F.ordMux.win i).cut .id 0 (R_ord.channel lower i k))
          (R_ord.sOut W x i k)) ∧
        (∀ (c : C) (t : Fin (F.casc c).n) (i : Fin (F.casc c).m),
          W.Has (L.win (F.casc c).sec .id 0
            (((F.casc c).port S i).channel ((F.casc c).curve S i) lower t))
            (fun j ω => L.red j (cPhase c t.castSucc i j.1) *
              L.glob j ((F.casc c).x t i (x j ω ((F.casc c).page t))))) := fun {W x} lower => by
    rw [World.sees_pi]
    have hs_nn (s : J) : 0 ≤ F.off s * S :=
      mul_nonneg (F.off_pos s).le hord_ok.t_pos.le
    have hpi_iff : (∀ s : J,
        W.Sees ((combPageRead (S_ord.depth S lower)
          (fun c t i => ((F.casc c).port S i).depth ((F.casc c).curve S i) lower t) s).raise
            (F.off s * S)) (fun j ω => x j ω s)) ↔
        ∀ s : J,
          ((W.shift (-up (F.off s * S))).Sees ((F.tap s).read L.series A) (fun j ω => x j ω s) ∧
            (W.shift (-up (F.off s * S))).Assigns (fun _ => A) (fun j ω => x j ω s) ∧
            ∀ i : D, (W.shift (-up (F.off s * S))).Assigns (fun _ => A) (fun j ω => x j ω s) ∧
              ∀ k : Fin N_ord, (W.shift (-up (F.off s * S))).Sees
                (if F.ordMux.page i k = s then
                  (L.view (F.ordMux.win i).cut .id 0 (S_ord.depth S lower i k)).read (R_ord.sig i) else ⊥)
                (fun j ω => x j ω s)) ∧
          ((W.shift (-up (F.off s * S))).Assigns (fun _ => A) (fun j ω => x j ω s) ∧
            ∀ c : C, (W.shift (-up (F.off s * S))).Assigns (fun _ => A) (fun j ω => x j ω s) ∧
              ∀ t : Fin (F.casc c).n, (W.shift (-up (F.off s * S))).Sees
                (if (F.casc c).page t = s then
                  Finset.univ.sup fun i : Fin (F.casc c).m =>
                    (L.win (F.casc c).sec .id 0
                      (((F.casc c).port S i).depth ((F.casc c).curve S i) lower t)).read
                        (fun j x => L.glob j ((F.casc c).x t i x))
                else ⊥) (fun j ω => x j ω s)) :=
      forall_congr' fun s => by
        rw [World.sees_raise (hs_nn s)]
        dsimp only [combPageRead]
        simp only [World.sees_sup, World.sees_finset_sup, Finset.mem_univ, forall_true_left]
        rfl
    rw [hpi_iff]
    have hch_casc : ∀ (hb : W.Sees R_ord.pageBase x) (c : C) (t : Fin (F.casc c).n)
        (i : Fin (F.casc c).m),
        W.Has (L.win (F.casc c).sec .id 0
          (((F.casc c).port S i).channel ((F.casc c).curve S i) lower t))
          (fun j ω => L.red j (cPhase c t.castSucc i j.1) *
            L.glob j ((F.casc c).x t i (x j ω ((F.casc c).page t)))) ↔
        (W.shift (-up (F.off ((F.casc c).page t) * S))).Has
          (L.win (F.casc c).sec .id 0
            (((F.casc c).port S i).depth ((F.casc c).curve S i) lower t))
          (fun j ω => L.glob j ((F.casc c).x t i (x j ω ((F.casc c).page t)))) := fun hb c t i => by
      have hoff_eq : F.off ((F.casc c).page t) * S = ((F.casc c).port S i).level t := by
        change F.ordMux.off ((F.casc c).page t) * S = ((F.casc c).start - (t.val : ℝ)) * S
        rw [F.page_off c t]
      rw [hoff_eq, ← ScaledModel.view_full, ← ScaledModel.view_full]
      obtain ⟨htyped_x, hat_x⟩ := h_casc_base hb c t i
      exact has_mul_iff (c := .full (F.casc c).sec)
        (((F.casc c).port S i).radial_channel lower t (hc_cur c i))
        ((hc_prt c i).level t) (hcPhase_val c t.castSucc i) htyped_x hat_x
    constructor
    · intro h
      have hb : W.Sees R_ord.pageBase x := R_ord.sees_pageBase.mpr fun s => by
        rw [hrb_eq s, hbare_eq s]; exact (h s).1.1
      refine ⟨hb, fun i k => (R_ord.channel_iff hb lower i k).mpr ?_,
        fun c t i => (hch_casc hb c t i).mpr ?_⟩
      · have hh := ((h (F.ordMux.page i k)).1.2.2 i).2 k
        rw [ite_eq_left rfl] at hh
        have hh2 := ((World.sees_read (A := fun _ => A) (R_ord.sig_typed i)).mp hh).2
        change (W.shift (-up (S_ord.raiseBy S (F.ordMux.page i k)))).Has
          (L.view (F.ordMux.win i).cut .id 0 (S_ord.depth S lower i k))
          (fun j ω => R_ord.sig i j (x j ω (F.ordMux.page i k)))
        rw [hrb_eq]
        exact hh2
      · have hh := ((h ((F.casc c).page t)).2.2 c).2 t
        rw [ite_eq_left rfl, World.sees_finset_sup] at hh
        have hh' := hh.2 i (Finset.mem_univ i)
        rw [World.sees_read (hsig_typed c t i)] at hh'
        exact hh'.2
    · rintro ⟨hb, ho, hc⟩ s
      have hs_base := R_ord.sees_pageBase.mp hb s
      rw [hrb_eq s, hbare_eq s] at hs_base
      refine ⟨⟨hs_base, hs_base.assigns, fun i => ⟨hs_base.assigns, fun k => ?_⟩⟩,
        hs_base.assigns, fun c => ⟨hs_base.assigns, fun t => ?_⟩⟩
      · split_ifs with his
        · subst his
          refine (World.sees_read (R_ord.sig_typed i)).mpr ⟨hs_base.assigns, ?_⟩
          have hci := (R_ord.channel_iff hb lower i k).mp (ho i k)
          change (W.shift (-up (S_ord.raiseBy S (F.ordMux.page i k)))).Has
            (L.view (F.ordMux.win i).cut .id 0 (S_ord.depth S lower i k))
            (fun j ω => R_ord.sig i j (x j ω (F.ordMux.page i k))) at hci
          rw [hrb_eq] at hci
          exact hci
        · exact World.sees_bot.mpr hs_base.assigns
      · split_ifs with hts
        · subst hts
          refine World.sees_finset_sup.mpr ⟨hs_base.assigns, fun i _ =>
            (World.sees_read (hsig_typed c t i)).mpr ⟨hs_base.assigns, (hch_casc hb c t i).mp (hc c t i)⟩⟩
        · exact World.sees_bot.mpr hs_base.assigns
  -- 3. Upper bound: `transcript R_ord.full cFull ≤ combPages false × combNoiseBase + ordExcess + cExcess`!
  have hcap_upper : transcript R_ord.cap cCap ≤ (combPages false).prod combNoiseBase := by
    refine Read.le_iff.mpr fun W z hz => ?_
    obtain ⟨hx, hy⟩ := World.sees_prod.mp hz
    obtain ⟨hy_o, hy_c⟩ := World.sees_prod.mp hy
    obtain ⟨hb, ho, hc⟩ := (hsees_combPages false).mp hx
    have hbase_z : W.Sees combBase z := World.sees_prod.mpr ⟨hb, hy⟩
    refine World.sees_sup.mpr ⟨World.sees_sup.mpr ⟨hbase_z, ?_⟩, ?_⟩
    · -- Ordinary send at `R_ord.cap`
      refine World.sees_finset_sup.mpr ⟨hbase_z.assigns, fun i _ =>
        World.sees_finset_sup.mpr ⟨hbase_z.assigns, fun a _ =>
          (World.sees_read (hoMix_typed i)).mpr ⟨hbase_z.assigns, ?_⟩⟩⟩
      have hpages_o : W.Sees (R_ord.pages false) (fun j ω => (z j ω).1) :=
        (R_ord.sees_pages false).mpr ⟨hb, ho⟩
      have hmix_eq : (fun j ω => oMix i j (z j ω)) =
          R_ord.sMix W (fun j ω => (z j ω).1) i + R_ord.nMix W (fun j ω => (z j ω).2.1) i := by
        funext j ω; simp [oMix, Mux.Schedule.Run.mix, Mux.Schedule.Run.sMix,
          Mux.Schedule.Run.nMix, Mux.Schedule.Run.nBlock]
      rw [hmix_eq]
      exact (R_ord.signal_upper hpages_o i a).add (R_ord.auto_cap hy_o i a)
    · -- Cascade send at `cCap`
      refine World.sees_finset_sup.mpr ⟨hbase_z.assigns, fun c _ =>
        World.sees_finset_sup.mpr ⟨hbase_z.assigns, fun i _ =>
          (World.sees_read (hcMix_typed c i)).mpr ⟨hbase_z.assigns, ?_⟩⟩⟩
      have hcmix_eq : (fun j ω => cMix c i j (z j ω)) =
          (fun j ω => cSigMix c i j (z j ω).1) + (fun j ω => cNoiseMix c i j (z j ω).2.2) := rfl
      rw [hcmix_eq]
      refine World.Has.add ?_ (hauto_casc_cap hy_c c i)
      have hsig_sum : (fun j ω => cSigMix c i j (z j ω).1) =
          ∑ t : Fin (F.casc c).n,
            (fun j ω => L.red j (cPhase c t.castSucc i j.1) *
              L.glob j ((F.casc c).x t i ((z j ω).1 ((F.casc c).page t)))) := by
        funext j ω; simp [cSigMix]
      rw [hsig_sum]
      refine World.has_sum fun t _ => ?_
      simpa only [Port.channel_upper] using hc c t i
  have hresid_ub : (transcript R_ord.full cFull).UB (transcript R_ord.cap cCap)
      (R_ord.excess + cExcess) := by
    have ho_ub : (oSend R_ord.full).UB (oSend R_ord.cap) R_ord.excess :=
      Read.ub_finset_sup fun i _ => Read.ub_finset_sup fun a _ =>
        (Probe.read_ub (hoMix_typed i) _ _).weaken
          (Sensor.toll_resid L (WindowPrice.Mux.Schedule.Run.focus F.ordMux i a) (R_ord.ok.curve i a)).le
    have hc_ub : (cSend cFull).UB (cSend cCap) cExcess :=
      Read.ub_finset_sup fun c _ => Read.ub_finset_sup fun i _ => by
        have htr := Sensor.toll_resid L (.full (F.casc c).sec) (hc_cur c i)
        rw [ScaledModel.view_full, ScaledModel.view_full] at htr
        exact (Probe.read_ub (hcMix_typed c i) _ _).weaken htr.le
    -- Combine: `(combBase ⊔ oSend full) ⊔ cSend full ≤ (combBase ⊔ oSend cap) ⊔ cSend cap + (R_ord.excess + cExcess)`
    have h1 : (combBase ⊔ oSend R_ord.full).UB (combBase ⊔ oSend R_ord.cap) R_ord.excess := by
      simpa only [sup_comm combBase] using ho_ub.sup_left combBase
    have h2 : (transcript R_ord.full cFull).UB (transcript R_ord.cap cCap)
        (R_ord.excess + cExcess) := by
      have hs1 := h1.sup_left (cSend cFull)
      have hs2 := hc_ub.sup_left (combBase ⊔ oSend R_ord.cap)
      -- Wait: `UB` transitivity! `(a ⊔ c) UB (b ⊔ c) d₁` and `(b ⊔ c) UB (b ⊔ c') d₂` → `(a ⊔ c) UB (b ⊔ c') (d₁ + d₂)`!
      simpa only [transcript, sup_comm (cSend cFull), sup_comm (cSend cCap)] using
        (hs1.trans (by simpa only [sup_comm (cSend cFull), sup_comm (cSend cCap)] using hs2))
    exact h2
  have hcost_upper : (transcript R_ord.full cFull).cost ≤
      (combPages false).cost + R_ord.noiseBase.cost + cascNoiseBase.cost + R_ord.excess + cExcess := by
    have h1 := hresid_ub.cost.trans (add_le_add (Read.cost_mono hcap_upper) le_rfl)
    rw [Read.prod_cost, Read.prod_cost] at h1
    simpa only [add_assoc] using h1
  -- 4. Lower bound: decouple `combPages true` from `R_ord.noises ⊔ cascNoises`!
  have hpages_lower : (combPages true).left noiseEnv ≤ transcript R_ord.full cFull := by
    refine Read.le_iff.mpr fun W z hz => World.sees_left.mpr ⟨hz.assigns, ?_⟩
    obtain ⟨⟨hbase, ho_full⟩, hc_full⟩ := World.sees_sup.mp hz |>.imp World.sees_sup.mp id
    obtain ⟨hb, hy⟩ := World.sees_prod.mp hbase
    obtain ⟨hy_o, hy_c⟩ := World.sees_prod.mp hy
    refine (hsees_combPages true).mpr ⟨hb, ?_, ?_⟩
    · -- Recover ordinary channels using `R_ord.signal_lower`!
      have hsig_o : W.Sees (R_ord.pages true) (fun j ω => (z j ω).1) := by
        refine R_ord.signal_lower hb fun i a => ?_
        have h1 := ((World.sees_finset_sup.mp ho_full).2 i (Finset.mem_univ _))
        have h2 := ((World.sees_finset_sup.mp h1).2 a (Finset.mem_univ _))
        have h3 := ((World.sees_read (hoMix_typed i)).mp h2).2
        have hmix_eq : (fun j ω => oMix i j (z j ω)) =
            R_ord.sMix W (fun j ω => (z j ω).1) i + R_ord.nMix W (fun j ω => (z j ω).2.1) i := by
          funext j ω; simp [oMix, Mux.Schedule.Run.mix, Mux.Schedule.Run.sMix,
            Mux.Schedule.Run.nMix, Mux.Schedule.Run.nBlock]
        rw [hmix_eq] at h3
        exact (Mux.Schedule.Run.has_add_right (R_ord.auto_cap hy_o i a)).mp
          (h3.mono (L.view_mono (R_ord.radial_cap i a) (R_ord.radial_full i a)
            fun r _ => (S_ord.curve S i a).cap_le_full r))
      exact ((R_ord.sees_pages true).mp hsig_o).2
    · -- Recover cascade channels by subtracting `hauto_casc_cap` and using `Port.listen_other`!
      intro c t i
      have h1 := ((World.sees_finset_sup.mp hc_full).2 c (Finset.mem_univ _))
      have h2 := ((World.sees_finset_sup.mp h1).2 i (Finset.mem_univ _))
      have h3 := ((World.sees_read (hcMix_typed c i)).mp h2).2
      have hcap_sig : W.Has (L.win (F.casc c).sec .id 0 (cCap c i))
          (fun j ω => cSigMix c i j (z j ω).1) :=
        (Mux.Schedule.Run.has_add_right (hauto_casc_cap hy_c c i)).mp
          (h3.mono (L.win_mono (hc_cur c i).radial_cap (hc_cur c i).radial_full
            fun r _ => ((F.casc c).curve S i).cap_le_full r))
      have hrad := ((F.casc c).port S i).radial_channel true t (hc_cur c i)
      have hsig_sum : (fun j ω => cSigMix c i j (z j ω).1) =
          ∑ t' : Fin (F.casc c).n,
            (fun j ω => L.red j (cPhase c t'.castSucc i j.1) *
              L.glob j ((F.casc c).x t' i ((z j ω).1 ((F.casc c).page t')))) := by
        funext j ω; simp [cSigMix]
      rw [hsig_sum] at hcap_sig
      refine Mux.Schedule.Run.has_of_sum t
        (hcap_sig.mono (L.win_mono hrad (hc_cur c i).radial_cap
          fun _ => ((F.casc c).port S i).channel_le true t (hc_cur c i))) fun t' hne => ?_
      rw [← ScaledModel.view_full]
      obtain ⟨htyped_x, hat_x⟩ := h_casc_base hb c t' i
      exact has_mul_auto (c := .full (F.casc c).sec) hrad ((hc_prt c i).level t')
        (hcPhase_val c t'.castSucc i) htyped_x hat_x (fun _ => (hc_prt c i).listen_other t hne)
  -- Padded transcript + side signal mix for decoupling
  let combExtra : Read L.series noiseEnv :=
    (R_ord.noises R_ord.extraMode).prod (cascNoises cExtraMode)
  let combWinNoise : Read L.series noiseEnv :=
    (R_ord.noises R_ord.winMode).prod (cascNoises cWinMode)
  let padded : Read L.series fullEnv := transcript R_ord.full cFull ⊔ combExtra.right pageEnv
  let combSide : Read L.series pageEnv :=
    R_ord.side ⊔ (Finset.univ.sup fun c : C => Finset.univ.sup fun i : Fin (F.casc c).m =>
      (L.win (F.casc c).sec .id 0 (cFull c i)).read (cSigMix c i))
  have hrecover : combWinNoise.right pageEnv ≤ padded ⊔ combSide.left noiseEnv := by
    refine Read.le_iff.mpr fun W z hz => World.sees_right.mpr ⟨hz.assigns, ?_⟩
    obtain ⟨⟨htr, hex⟩, hsd⟩ := (World.sees_sup.mp hz).imp World.sees_sup.mp id
    obtain ⟨⟨hbase, ho_full⟩, hc_full⟩ := (World.sees_sup.mp htr).imp World.sees_sup.mp id
    obtain ⟨hex_o, hex_c⟩ := World.sees_prod.mp (World.sees_right.mp hex).2
    obtain ⟨hsd_o, hsd_c⟩ := World.sees_sup.mp (World.sees_left.mp hsd).2
    refine World.sees_prod.mpr ⟨?_, ?_⟩
    · refine R_ord.noise_recover hex_o fun i a => ?_
      have h1 := ((World.sees_finset_sup.mp ho_full).2 i (Finset.mem_univ _))
      have h2 := ((World.sees_finset_sup.mp h1).2 a (Finset.mem_univ _))
      have h3 := ((World.sees_read (hoMix_typed i)).mp h2).2
      have hmix_eq : (fun j ω => oMix i j (z j ω)) =
          R_ord.sMix W (fun j ω => (z j ω).1) i + R_ord.nMix W (fun j ω => (z j ω).2.1) i := by
        funext j ω; simp [oMix, Mux.Schedule.Run.mix, Mux.Schedule.Run.sMix,
          Mux.Schedule.Run.nMix, Mux.Schedule.Run.nBlock]
      rw [hmix_eq] at h3
      have hs1 := ((World.sees_finset_sup.mp hsd_o).2 i (Finset.mem_univ _))
      have hs2 := ((World.sees_finset_sup.mp hs1).2 a (Finset.mem_univ _))
      have hs3 := ((World.sees_read (R_ord.sigMix_typed i)).mp hs2).2
      exact (Mux.Schedule.Run.has_add_left hs3).mp h3
    · refine hcasc_noise_recover hex_c fun c i => ?_
      have h1 := ((World.sees_finset_sup.mp hc_full).2 c (Finset.mem_univ _))
      have h2 := ((World.sees_finset_sup.mp h1).2 i (Finset.mem_univ _))
      have h3 := ((World.sees_read (hcMix_typed c i)).mp h2).2
      have hs1 := ((World.sees_finset_sup.mp hsd_c).2 c (Finset.mem_univ _))
      have hs2 := ((World.sees_finset_sup.mp hs1).2 i (Finset.mem_univ _))
      have hs3 := ((World.sees_read (hcSigMix_typed c i)).mp hs2).2
      exact (Mux.Schedule.Run.has_add_left hs3).mp h3
  have hpadded_lower : (combPages true).cost + combWinNoise.cost ≤ padded.cost :=
    Read.cost_decouple' (hpages_lower.trans le_sup_left) combSide hrecover
  -- Noise upper/exact costs for cascades (exact mirror of `Sensor/NoiseCost.lean`!)
  have hcNoises_ub : ∀ {g : F.CascNoise → ℝ → ℝ}, (∀ u, Profile.Radial 0 (g u)) →
      (cascNoises g).UB cascNoiseBase (cSpace g) := fun {g} hg => by
    refine Read.ub_finset_sup fun u _ => ?_
    refine Read.UB.comap (.of_forall fun _ _ _ _ h => h u) ?_
    let p : Probe L.series (F.casc u.1).sec L.R := .tap 0
    have hr : Profile.Radial 0 (cEar u (g u)) :=
      radial_listen ((hc_cur u.1 u.2.2).level u.2.1) ((hc_cur u.1 u.2.2).slope u.2.1) (hg u)
    have hnn : 0 ≤ F.cascLevel S u := (hc_cur u.1 u.2.2).level u.2.1
    have h := Probe.ub_raise_read (L.win (F.casc u.1).sec .id 0 (cEar u (g u))) p
      (hcascNoise_typed u) hnn
    unfold p at h
    rw [Probe.read_tap (hcascNoise_typed u), Read.tap_zero,
      Probe.defect_tap_right (L.tap_le_win_zero hr), Probe.cap_zero,
      Sensor.len_win _ _ hr] at h
    exact h
  have hcNoise_full : (cascNoises cWinMode).cost = cascNoiseBase.cost + cSpace cWinMode := by
    refine le_antisymm (hcNoises_ub fun u => (hc_cur u.1 u.2.2).radial_full).cost ?_
    rw [Read.pi_cost, Read.pi_cost, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hnn : 0 ≤ F.cascLevel S u := (hc_cur u.1 u.2.2).level u.2.1
    rw [Read.cost_raise _ hnn, Read.cost_bot, zero_add,
      Read.cost_raise _ hnn, add_comm]
    refine add_le_add ?_ le_rfl
    let crv := (F.casc u.1).curve S u.2.2
    have hcrv := hc_cur u.1 u.2.2
    have hr : Profile.Radial 0 (cEar u (cWinMode u)) :=
      radial_listen (hcrv.level u.2.1) (hcrv.slope u.2.1) hcrv.radial_full
    have hpos := add_pos_of_pos_of_nonneg hcrv.Q (hcrv.slope u.2.1)
    rw [← Sensor.len_win _ _ hr,
      L.win_congr hr (Profile.Radial.hinge 0 (S ^ 2 - crv.level u.2.1) hpos)
        (fun _ hpos_r => hcrv.listen_full hpos_r u.2.1)]
    exact L.win_seed hb _ σ _ hpos
  have hcSpace_sub : cSpace cWinMode - cSpace cExtraMode = cExcess := by
    dsimp only [cSpace, cExcess]
    rw [← Finset.sum_sub_distrib, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Sensor.toll_savings (c := (F.casc c).curve S i) L (F.casc c).sec (hc_cur c i)
  have hpadding : padded.cost ≤
      (transcript R_ord.full cFull).cost + R_ord.space R_ord.extraMode + cSpace cExtraMode := by
    have hub_extra : combExtra.UB combNoiseBase (R_ord.space R_ord.extraMode + cSpace cExtraMode) :=
      ((R_ord.noises_ub R_ord.radial_extra).comap (.of_forall fun _ => Env.local_fst)).sup
        ((hcNoises_ub fun u => (hc_cur u.1 u.2.2).radial_comp u.2.1).comap (.of_forall fun _ => Env.local_snd))
    have hnb_le : combNoiseBase.right pageEnv ≤ transcript R_ord.full cFull :=
      (le_trans le_sup_right le_sup_left).trans le_sup_left
    have h1 := ((hub_extra.comap (.of_forall fun _ => Env.local_snd)).sup_left
      (transcript R_ord.full cFull)).mono le_rfl (sup_le le_rfl hnb_le)
    simpa only [add_assoc] using h1.cost
  have hcost_lower :
      (combPages true).cost + R_ord.noiseBase.cost + cascNoiseBase.cost + R_ord.excess + cExcess ≤
        (transcript R_ord.full cFull).cost := by
    rw [Read.prod_cost, R_ord.noise_full, hcNoise_full] at hpadded_lower
    have htot := hpadded_lower.trans hpadding
    have hsub : (combPages true).cost + R_ord.noiseBase.cost + cascNoiseBase.cost +
        R_ord.excess + cExcess =
        ((combPages true).cost + (R_ord.noiseBase.cost + R_ord.space R_ord.winMode +
          (cascNoiseBase.cost + cSpace cWinMode))) -
          cSpace cExtraMode - R_ord.space R_ord.extraMode := by
      rw [← R_ord.space_sub, ← hcSpace_sub]; abel
    rw [hsub, sub_le_iff_le_add, sub_le_iff_le_add]
    exact htot
  -- 5. Page costs vs `combCost` with `slotErr`!
  let combErr (lower : Bool) : ℝ :=
    S_ord.error S lower +
      ∑ _s : J, ∑ c : C, ∑ t : Fin (F.casc c).n, ∑ i : Fin (F.casc c).m,
        (F.casc c).slotErr S lower t i
  have hpage_cost (lower : Bool) :
      |(combPages lower).cost - R_ord.pageBill - const L.U (F.combCost L δ_ord)| ≤
        const L.U (combErr lower) := by
    have htarget_eq (s : J) : combPageRead S_ord.target (fun c t i => (F.casc c).target t i) s =
        F.sheetRead L δ_ord s := by
      dsimp only [combPageRead, sheetRead]
      refine congrArg₂ (· ⊔ ·) (congrArg ((F.tap s).read L.series A ⊔ ·) ?_) ?_
      · refine Finset.sup_congr rfl fun i _ => Finset.sup_congr rfl fun k _ => ?_
        split_ifs
        · rfl
        · rfl
      · refine Finset.sup_congr rfl fun c _ => Finset.sup_congr rfl fun t _ => ?_
        split_ifs
        · refine Finset.sup_congr rfl fun i _ => ?_
          change (L.win (F.casc c).sec .id 0 ((F.casc c).target t i)).read _ =
            (L.view (.full (F.casc c).sec) .id 0 (((F.casc c).band t i).lid 0 ((F.casc c).top t i) 0)).read _
          rw [ScaledModel.view_full]; rfl
        · rfl
    have hsum_target : ∑ s : J, (combPageRead S_ord.target (fun c t i => (F.casc c).target t i) s).cost =
        const L.U (F.combCost L δ_ord) := by
      simp_rw [htarget_eq]
      exact (F.combCost_eq L δ_ord).symm
    have hsub_le : ∀ {ordF ordG : D → Fin N_ord → ℝ → ℝ}
        {cascF cascG : ∀ c : C, Fin (F.casc c).n → Fin (F.casc c).m → ℝ → ℝ},
        (∀ i k, (L.view (F.ordMux.win i).cut .id 0 (ordF i k)).defect
          (L.view (F.ordMux.win i).cut .id 0 (ordG i k)) ≤ const L.U (S_ord.slotErr S lower i k)) →
        (∀ c t i, (L.win (F.casc c).sec .id 0 (cascF c t i)).defect
          (L.win (F.casc c).sec .id 0 (cascG c t i)) ≤ const L.U ((F.casc c).slotErr S lower t i)) →
        ∑ s : J, (combPageRead ordF cascF s).cost ≤
          ∑ s : J, (combPageRead ordG cascG s).cost + const L.U (combErr lower) := by
      intro ordF ordG cascF cascG ho_def hc_def
      dsimp only [combErr, Mux.Schedule.error]
      simp only [map_add, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => Read.UB.cost ?_
      dsimp only [combPageRead]
      have h1 : (Finset.univ.sup fun i : D => Finset.univ.sup fun k : Fin N_ord =>
          if F.ordMux.page i k = s then (L.view (F.ordMux.win i).cut .id 0 (ordF i k)).read (R_ord.sig i) else ⊥).UB
          (Finset.univ.sup fun i : D => Finset.univ.sup fun k : Fin N_ord =>
            if F.ordMux.page i k = s then (L.view (F.ordMux.win i).cut .id 0 (ordG i k)).read (R_ord.sig i) else ⊥)
          (∑ i : D, ∑ k : Fin N_ord, const L.U (S_ord.slotErr S lower i k)) :=
        Read.ub_finset_sup fun i _ => Read.ub_finset_sup fun k _ => by
          split_ifs
          · exact (Probe.read_ub (R_ord.sig_typed i) _ _).weaken (ho_def i k)
          · exact (Read.ub_refl _).weaken (Asymptotic.const_nonneg.mpr
              (mul_nonneg measureReal_nonneg (integral_nonneg fun _ => abs_nonneg _)))
      have h2 : (Finset.univ.sup fun c : C => Finset.univ.sup fun t : Fin (F.casc c).n =>
          if (F.casc c).page t = s then
            Finset.univ.sup fun i : Fin (F.casc c).m =>
              (L.win (F.casc c).sec .id 0 (cascF c t i)).read (fun j x => L.glob j ((F.casc c).x t i x))
          else ⊥).UB
          (Finset.univ.sup fun c : C => Finset.univ.sup fun t : Fin (F.casc c).n =>
            if (F.casc c).page t = s then
              Finset.univ.sup fun i : Fin (F.casc c).m =>
                (L.win (F.casc c).sec .id 0 (cascG c t i)).read (fun j x => L.glob j ((F.casc c).x t i x))
            else ⊥)
          (∑ c : C, ∑ t : Fin (F.casc c).n, ∑ i : Fin (F.casc c).m,
            const L.U ((F.casc c).slotErr S lower t i)) :=
        Read.ub_finset_sup fun c _ => Read.ub_finset_sup fun t _ => by
          split_ifs
          · exact Read.ub_finset_sup fun i _ =>
              (Probe.read_ub (hsig_typed c t i) _ _).weaken (hc_def c t i)
          · exact (Read.ub_refl _).weaken (Finset.sum_nonneg fun i _ =>
              Asymptotic.const_nonneg.mpr
                (mul_nonneg measureReal_nonneg (integral_nonneg fun _ => abs_nonneg _)))
      exact (h1.sup_left ((F.tap s).read L.series A)).sup h2
    rw [Read.pi_cost]
    have hs_nn (s : J) : 0 ≤ F.off s * S :=
      mul_nonneg (F.off_pos s).le hord_ok.t_pos.le
    have hpi_split : (∑ s : J, ((combPageRead (S_ord.depth S lower)
        (fun c t i => ((F.casc c).port S i).depth ((F.casc c).curve S i) lower t) s).raise
          (F.off s * S)).cost) =
        (∑ s : J, (combPageRead (S_ord.depth S lower)
          (fun c t i => ((F.casc c).port S i).depth ((F.casc c).curve S i) lower t) s).cost) +
        ∑ s : J, const L.U (A.drift (up (F.off s * S))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Read.cost_raise _ (hs_nn s), Read.cost_tap_drift (hs_nn s), Asymptotic.mk_const]
    rw [hpi_split]
    have hpb : (∑ s : J, const L.U (A.drift (up (F.off s * S)))) = R_ord.pageBill := by
      simp [Mux.Schedule.Run.pageBill, Mux.Schedule.raiseBy, S_ord, off]
    rw [hpb, add_sub_cancel_right, ← hsum_target, abs_sub_le_iff]
    have hto (i : D) (k : Fin N_ord) : Profile.Window 0 (S_ord.target i k) := (F.ordMux.band i k).window_lid ..
    have htc (c : C) (t : Fin (F.casc c).n) (i : Fin (F.casc c).m) :
        Profile.Window 0 ((F.casc c).target t i) := ((F.casc c).band t i).window_lid ..
    constructor
    · refine sub_le_iff_le_add'.mpr (hsub_le (fun i k => Sensor.slot_defect L _ (hord_ok.window lower i k) (hto i k))
        fun c t i => ?_)
      have hsd := Sensor.slot_defect L (.full (F.casc c).sec) (hc_win lower c t i) (htc c t i)
      rw [ScaledModel.view_full, ScaledModel.view_full] at hsd
      exact hsd
    · refine sub_le_iff_le_add'.mpr (hsub_le (fun i k => ?_) fun c t i => ?_)
      · have hsd := Sensor.slot_defect L (F.ordMux.win i).cut (hto i k) (hord_ok.window lower i k)
        have hEq : (F.ordMux.win i).cut.J.mass *
            ∫ r, |S_ord.target i k r - S_ord.depth S lower i k r| ∂logHaar =
            S_ord.slotErr S lower i k := by
          unfold Mux.Schedule.slotErr
          refine congrArg ((F.ordMux.win i).cut.J.mass * ·) (integral_congr_ae (.of_forall fun r => ?_))
          exact abs_sub_comm _ _
        rwa [hEq] at hsd
      · have hsd := Sensor.slot_defect L (.full (F.casc c).sec) (htc c t i) (hc_win lower c t i)
        have hEq : (Cut.full (F.casc c).sec).J.mass *
            ∫ r, |(F.casc c).target t i r - ((F.casc c).port S i).depth ((F.casc c).curve S i) lower t r| ∂logHaar =
            (F.casc c).slotErr S lower t i := by
          unfold CascadeSpec.slotErr
          refine congrArg ((F.casc c).sec.mass * ·) (integral_congr_ae (.of_forall fun r => ?_))
          exact abs_sub_comm _ _
        rw [ScaledModel.view_full, ScaledModel.view_full, hEq] at hsd
        exact hsd
  -- 6. Combine backing, baseline, adjustment, and error bounds!
  let backing : Asymptotic L.u :=
    Asymptotic.mk L.u fun k =>
      (∑ s : J, A.drift (up (F.off s * S))) +
      (∑ u : F.ordMux.Noise, (Env.atom u.2.2.val (Seed (b k))).drift (up (F.ordMux.level 1 S u))) +
      (∑ u : F.CascNoise, (Env.atom (F.casc u.1).sec (Seed (b k))).drift (up (F.cascLevel S u))) +
      (∑ i : D, ∑ a : F.ordMux.Piece i, ∫ r, (S_ord.curve S i a).resid r ∂((L.lab k).μ a.val (L.b k))) +
      (∑ c : C, ∑ i : Fin (F.casc c).m, ∫ r, ((F.casc c).curve S i).resid r ∂((L.lab k).μ (F.casc c).sec (L.b k)))
  have houter_backing : outer L.u (LocalModel.U L.B) backing =
      R_ord.pageBill + R_ord.noiseBase.cost + cascNoiseBase.cost + R_ord.excess + cExcess := by
    rw [outer_mk, Asymptotic.mk_add, Asymptotic.mk_add, Asymptotic.mk_add, Asymptotic.mk_add,
      Mux.Schedule.Run.noiseBase, Read.pi_cost, Read.pi_cost]
    have hpb : (Asymptotic.mk L.U fun _ => ∑ s : J, A.drift (up (F.off s * S))) = R_ord.pageBill := by
      rw [Asymptotic.mk_const, map_sum]
      simp [Mux.Schedule.Run.pageBill, Mux.Schedule.raiseBy, S_ord, off]
    have hnb_o : (Asymptotic.mk L.U fun k =>
        ∑ u : F.ordMux.Noise, (Env.atom u.2.2.val (Seed (b k.1))).drift (up (F.ordMux.level 1 S u))) =
        ∑ u : F.ordMux.Noise, ((⊥ : Read L.series (R_ord.atom u)).raise (F.ordMux.level 1 S u)).cost := by
      rw [mk_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Read.cost_raise _ (R_ord.level_nonneg u), Read.cost_bot, zero_add,
        Read.cost_tap_drift (R_ord.level_nonneg u)]
    have hnb_c : (Asymptotic.mk L.U fun k =>
        ∑ u : F.CascNoise, (Env.atom (F.casc u.1).sec (Seed (b k.1))).drift (up (F.cascLevel S u))) =
        ∑ u : F.CascNoise,
          ((⊥ : Read L.series (fun j => Env.atom (F.casc u.1).sec (Seed (b j.1)))).raise
            (F.cascLevel S u)).cost := by
      rw [mk_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hnn : 0 ≤ F.cascLevel S u := (hc_cur u.1 u.2.2).level u.2.1
      rw [Read.cost_raise _ hnn, Read.cost_bot, zero_add, Read.cost_tap_drift hnn]
    have hex_o : (Asymptotic.mk L.U fun k =>
        ∑ i : D, ∑ a : F.ordMux.Piece i, ∫ r, (S_ord.curve S i a).resid r ∂((L.lab k.1).μ a.val (L.b k.1))) =
        R_ord.excess := by
      rw [mk_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mk_sum]; rfl
    have hex_c : (Asymptotic.mk L.U fun k =>
        ∑ c : C, ∑ i : Fin (F.casc c).m, ∫ r, ((F.casc c).curve S i).resid r ∂((L.lab k.1).μ (F.casc c).sec (L.b k.1))) =
        cExcess := by
      rw [mk_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mk_sum]; rfl
    rw [hpb, hnb_o, hnb_c, hex_o, hex_c]
  have hadj_eq : F.combBaseline S L b - backing = const L.u (ordSchedAdjustment S_ord S) := by
    unfold combBaseline
    dsimp only [backing]
    rw [← mk_sub, mk_eq_const]
    have hdiff (k : L.I) :
        F.combBaseCost S (b k) (fun I => (L.lab k).μ I (L.b k)) -
          ((∑ s : J, A.drift (up (F.off s * S))) +
          (∑ u : F.ordMux.Noise, (Env.atom u.2.2.val (Seed (b k))).drift (up (F.ordMux.level 1 S u))) +
          (∑ u : F.CascNoise, (Env.atom (F.casc u.1).sec (Seed (b k))).drift (up (F.cascLevel S u))) +
          (∑ i : D, ∑ a : F.ordMux.Piece i, ∫ r, (S_ord.curve S i a).resid r ∂((L.lab k).μ a.val (L.b k))) +
          (∑ c : C, ∑ i : Fin (F.casc c).m, ∫ r, ((F.casc c).curve S i).resid r ∂((L.lab k).μ (F.casc c).sec (L.b k)))) =
        ∑ i : D, ∑ a : F.ordMux.Piece i,
          ((∫ r, (F.ordMux.curve 1 S 0 i a).resid r ∂((L.lab k).μ a.val (L.b k))) -
            (∫ r, (S_ord.curve S i a).resid r ∂((L.lab k).μ a.val (L.b k)))) := by
      unfold combBaseCost
      simp only [Finset.sum_sub_distrib]
      abel
    simp_rw [hdiff]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ =>
      ordSched_zoom_reduction hord_ok L i a
  have hbrack_lo : -const L.u (combErr true) ≤
      F.unpertRaw S L b e σ z_ord V_casc - backing - const L.u (F.combCost L δ_ord) := by
    rw [← outer_le (v := LocalModel.U L.B), map_neg, map_sub, map_sub, outer_const, outer_const,
      ← hcost_full, houter_backing]
    have hp := (abs_le.mp (hpage_cost true)).1
    have hsub : (combPages true).cost - R_ord.pageBill - const L.U (F.combCost L δ_ord) =
        ((combPages true).cost + R_ord.noiseBase.cost + cascNoiseBase.cost + R_ord.excess + cExcess) -
          (R_ord.pageBill + R_ord.noiseBase.cost + cascNoiseBase.cost + R_ord.excess + cExcess) -
          const L.U (F.combCost L δ_ord) := by abel
    refine hp.trans ?_
    rw [hsub]
    exact sub_le_sub_right (sub_le_sub_right hcost_lower _) _
  have hbrack_hi :
      F.unpertRaw S L b e σ z_ord V_casc - backing - const L.u (F.combCost L δ_ord) ≤
        const L.u (combErr false) := by
    rw [← outer_le (v := LocalModel.U L.B), map_sub, map_sub, outer_const, outer_const,
      ← hcost_full, houter_backing]
    have hp := (abs_le.mp (hpage_cost false)).2
    have hsub : (combPages false).cost - R_ord.pageBill - const L.U (F.combCost L δ_ord) =
        ((combPages false).cost + R_ord.noiseBase.cost + cascNoiseBase.cost + R_ord.excess + cExcess) -
          (R_ord.pageBill + R_ord.noiseBase.cost + cascNoiseBase.cost + R_ord.excess + cExcess) -
          const L.U (F.combCost L δ_ord) := by abel
    refine le_trans ?_ hp
    rw [hsub]
    exact sub_le_sub_right (sub_le_sub_right hcost_upper _) _
  rw [sub_eq_iff_eq_add.mp hadj_eq]
  have hrew : F.unpertRaw S L b e σ z_ord V_casc - (const L.u (ordSchedAdjustment S_ord S) + backing) -
      const L.u (F.combCost L δ_ord - F.ordMux.correction v κ β_ord) =
      (F.unpertRaw S L b e σ z_ord V_casc - backing - const L.u (F.combCost L δ_ord)) +
      -const L.u (ordSchedAdjustment S_ord S - F.ordMux.correction v κ β_ord) := by
    simp only [map_sub]; abel
  rw [hrew]
  refine (abs_add_le _ _).trans ?_
  have herr_half (l : Bool) : combErr l ≤ ε / 2 := by
    dsimp only [combErr]; linarith only [hord_e l, hcasc_e l]
  have h1 : |F.unpertRaw S L b e σ z_ord V_casc - backing - const L.u (F.combCost L δ_ord)| ≤
      const L.u (ε / 2) :=
    abs_le.mpr ⟨(neg_le_neg (Asymptotic.const_le.mpr (herr_half true))).trans hbrack_lo,
      hbrack_hi.trans (Asymptotic.const_le.mpr (herr_half false))⟩
  have h2 : |-const L.u (ordSchedAdjustment S_ord S - F.ordMux.correction v κ β_ord)| ≤ const L.u (ε / 2) := by
    rw [abs_neg, ← const_abs, Asymptotic.const_le]
    exact (Real.dist_eq .. ▸ hadj).le
  exact (add_le_add h1 h2).trans_eq (by rw [← map_add, add_halves])

end CombinedDefs

end CascadeFamily

/-! ### Part 3.4 · Lemma `lem:A3` (Perturbed Cascade Power Sensor Upper Bound) -/

/-- Every seed value is a nonzero root of unity. -/
lemma seed_value_ne_zero {F_alg : Type} [Field F_alg] [CharZero F_alg] [IsAlgClosed F_alg]
    {b : ℝ} (s : Seed b) : Seed.value F_alg s ≠ 0 := by
  obtain ⟨N, hN, hpow⟩ := (Seed.value_finOrder F_alg s).exists_pow_eq_one
  intro h0
  rw [h0, zero_pow hN.ne'] at hpow
  exact zero_ne_one hpow

/-- The inverse of a seed value is integral over `ℤ` (as a positive power of itself). -/
lemma seed_value_inv_integral {F_alg : Type} [Field F_alg] [CharZero F_alg] [IsAlgClosed F_alg]
    {b : ℝ} (s : Seed b) : IsIntegral ℤ (Seed.value F_alg s)⁻¹ := by
  obtain ⟨N, hN, hpow⟩ := (Seed.value_finOrder F_alg s).exists_pow_eq_one
  have hinv : (Seed.value F_alg s)⁻¹ = Seed.value F_alg s ^ (N - 1) := by
    have hmul : Seed.value F_alg s * Seed.value F_alg s ^ (N - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hN, hpow]
    exact inv_eq_of_mul_eq_one_right hmul
  rw [hinv]
  exact (Seed.value_integral F_alg s).pow _

/-- Under any complex embedding `τ : F_alg →+* ℂ`, `τ (w⁻¹) = star (τ w)`. -/
lemma seed_value_inv_conj {F_alg : Type} [Field F_alg] [CharZero F_alg] [IsAlgClosed F_alg]
    {b : ℝ} (τ : F_alg →+* ℂ) (s : Seed b) :
    τ (Seed.value F_alg s)⁻¹ = star (τ (Seed.value F_alg s)) := by
  have hnorm : ‖τ (Seed.value F_alg s)‖ = 1 := Seed.norm_embedding_value F_alg τ s
  have hmul : τ (Seed.value F_alg s) * star (τ (Seed.value F_alg s)) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', hnorm]; norm_num
  rw [map_inv₀]
  exact inv_eq_of_mul_eq_one_right hmul

namespace CascadeSpec

variable {K X J : Type} [Field K] [NumberField K] {A : Env X} (C : CascadeSpec K A J)

/-- Cutoff frequency `r₀ = (min_i l_{0i}) / 2 > 0`. -/
def r₀ : ℝ :=
  (Finset.univ.inf' ⟨⟨0, C.m_pos⟩, Finset.mem_univ _⟩ (fun i : Fin C.m => C.l 0 i)) / 2

lemma r₀_pos : 0 < C.r₀ := by
  unfold r₀
  exact half_pos ((Finset.lt_inf'_iff _).mpr fun i _ => C.l_pos i)

lemma two_mul_r₀_le (j : Fin (C.n + 1)) (i : Fin C.m) : 2 * C.r₀ ≤ C.l j i := by
  have h0 : 2 * C.r₀ ≤ C.l 0 i := by
    unfold r₀
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Finset.inf'_le (fun k : Fin C.m => C.l 0 k) (Finset.mem_univ i)
  exact h0.trans ((C.l_mono i).monotone (Fin.zero_le j))

lemma r₀_lt_l (j : Fin (C.n + 1)) (i : Fin C.m) : C.r₀ < C.l j i := by
  linarith [C.r₀_pos, C.two_mul_r₀_le j i]

/-- Rank of `l_{ji}` in strictly increasing order on edge `j` (`0 ≤ rank < m`). -/
def edgeRank (j : Fin (C.n + 1)) (i : Fin C.m) : ℕ :=
  (Finset.univ.filter fun k : Fin C.m => C.l j k < C.l j i).card

lemma edgeRank_le (j : Fin (C.n + 1)) (i : Fin C.m) : C.edgeRank j i ≤ C.m := by
  unfold edgeRank
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma edgeRank_lt_of_lt (j : Fin (C.n + 1)) {i k : Fin C.m} (h : C.l j i < C.l j k) :
    C.edgeRank j i < C.edgeRank j k := by
  unfold edgeRank
  refine Finset.card_lt_card ⟨fun t ht => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.trans h
  · intro hsub
    have hi : i ∈ Finset.univ.filter (fun t : Fin C.m => C.l j t < C.l j k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
    have hi' := hsub hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false] at hi'

/-- Next-edge rank `π_{j+1}(i)` (`0` at the tail `j = n`). -/
def piNext (j : Fin (C.n + 1)) (i : Fin C.m) : ℕ :=
  Fin.lastCases 0 (fun j' => C.edgeRank j'.succ i) j

lemma piNext_le (j : Fin (C.n + 1)) (i : Fin C.m) : C.piNext j i ≤ C.m := by
  cases j using Fin.lastCases with
  | last => simp [piNext]
  | cast j' => simp only [piNext, Fin.lastCases_castSucc]; exact C.edgeRank_le j'.succ i

/-- Perturbed edge score `D_{ji} = d_{ji} + Δ_{ji}`. -/
def pertD (Δ : Fin (C.n + 1) → Fin C.m → ℝ) (S : ℝ) (j : Fin (C.n + 1)) (i : Fin C.m) : ℝ :=
  C.dEdge S j i + Δ j i

/-- Multiplicative omitted neighborhoods around all endpoints `l_{ki}` of column `i`. -/
def omitSet (S A₀ : ℝ) (i : Fin C.m) : Set ℝ :=
  ⋃ k : Fin (C.n + 1), Set.Icc (C.l k i / (1 + A₀ / S)) (C.l k i * (1 + A₀ / S))

lemma measurableSet_omitSet (S A₀ : ℝ) (i : Fin C.m) : MeasurableSet (C.omitSet S A₀ i) :=
  MeasurableSet.iUnion fun _ => measurableSet_Icc

/-- Extra-supply region `B_{ji}` on which node `j` already supplies `h_{ji}`. -/
def extraSet (S A₀ : ℝ) (j : Fin (C.n + 1)) (i : Fin C.m) : Set ℝ :=
  Fin.lastCases (Set.Ici (C.l (Fin.last C.n) i) \ C.omitSet S A₀ i)
    (fun j' => Set.Icc (C.l j'.castSucc i) (C.l j'.succ i) \ C.omitSet S A₀ i) j

lemma measurableSet_extraSet (S A₀ : ℝ) (j : Fin (C.n + 1)) (i : Fin C.m) :
    MeasurableSet (C.extraSet S A₀ j i) := by
  cases j using Fin.lastCases with
  | last =>
    simp only [extraSet, Fin.lastCases_last]
    exact measurableSet_Ici.diff (C.measurableSet_omitSet S A₀ i)
  | cast j' =>
    simp only [extraSet, Fin.lastCases_castSucc]
    exact measurableSet_Icc.diff (C.measurableSet_omitSet S A₀ i)

lemma extraSet_ge_r₀ {S A₀ : ℝ} {j : Fin (C.n + 1)} {i : Fin C.m} {r : ℝ}
    (hr : r ∈ C.extraSet S A₀ j i) : C.r₀ ≤ r := by
  cases j using Fin.lastCases with
  | last =>
    simp only [extraSet, Fin.lastCases_last, Set.mem_sdiff, Set.mem_Ici] at hr
    exact (C.r₀_lt_l (Fin.last C.n) i).le.trans hr.1
  | cast j' =>
    simp only [extraSet, Fin.lastCases_castSucc, Set.mem_sdiff, Set.mem_Icc] at hr
    exact (C.r₀_lt_l j'.castSucc i).le.trans hr.1.1

lemma extraSet_mem_band {S A₀ : ℝ} (hS : 0 < S) (hA₀ : 0 < A₀) {j : Fin C.n} {i : Fin C.m}
    {r : ℝ} (hr : r ∈ C.extraSet S A₀ j.castSucc i) : r ∈ C.band j i := by
  simp only [extraSet, Fin.lastCases_castSucc, Set.mem_sdiff, Set.mem_Icc] at hr
  refine ⟨hr.1.1, lt_of_le_of_ne hr.1.2 fun heq => hr.2 ?_⟩
  rw [heq]
  refine Set.mem_iUnion.mpr ⟨j.succ, ?_, ?_⟩
  · exact div_le_self (C.l_pos_all j.succ i).le (by linarith [div_pos hA₀ hS])
  · exact le_mul_of_one_le_right (C.l_pos_all j.succ i).le (by linarith [div_pos hA₀ hS])

/-- Previous-step profile `P_{j-1, i}(r)` on `r ≥ r₀` (with `P_{-1, i} = S^2`). -/
def pertPPrev (R₁ F₀ S : ℝ) (j : Fin (C.n + 1)) (i : Fin C.m) (r : ℝ) : ℝ :=
  Fin.cases (S ^ 2)
    (fun j' => C.nodeLevel S j'.castSucc - F₀ + R₁ * (C.piNext j'.castSucc i : ℝ) / r) j

/-- Baseline induction profile `P_{ji}(r)` (`0` on `r < r₀`). -/
def pertP (R₁ F₀ S : ℝ) (j : Fin (C.n + 1)) (i : Fin C.m) (r : ℝ) : ℝ :=
  if r < C.r₀ then 0 else C.nodeLevel S j - F₀ + R₁ * (C.piNext j i : ℝ) / r

/-- Extra-supply profile `Q_{ji}(r)` (`h_{ji}` on `B_{ji}`, `P_{ji}` elsewhere). -/
def pertQ (R₁ F₀ A₀ S : ℝ) (j : Fin (C.n + 1)) (i : Fin C.m) (r : ℝ) : ℝ :=
  if r ∈ C.extraSet S A₀ j i then C.level S j i else C.pertP R₁ F₀ S j i r

/-- Raised edge profile `T_{ji}(r) = max (Q_{ji}(r)) (P_{j-1,i}(r) - D_{ji}/r)` on `r ≥ r₀`. -/
def pertT (Δ : Fin (C.n + 1) → Fin C.m → ℝ) (R₁ F₀ A₀ S : ℝ)
    (j : Fin (C.n + 1)) (i : Fin C.m) (r : ℝ) : ℝ :=
  if r < C.r₀ then 0 else max (C.pertQ R₁ F₀ A₀ S j i r) (C.pertPPrev R₁ F₀ S j i r - C.pertD Δ S j i / r)

/-- Uniform upper bound on `|top_{ji}|`. -/
def topBound : ℝ :=
  1 + ∑ j : Fin C.n, ∑ i : Fin C.m, |C.top j i|

lemma topBound_pos : 0 < C.topBound := by
  unfold topBound; positivity

lemma abs_top_le_topBound (j : Fin C.n) (i : Fin C.m) : |C.top j i| ≤ C.topBound := by
  have h1 : |C.top j i| ≤ ∑ k : Fin C.m, |C.top j k| :=
    Finset.single_le_sum (f := fun k : Fin C.m => |C.top j k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ k : Fin C.m, |C.top j k| ≤ ∑ t : Fin C.n, ∑ k : Fin C.m, |C.top t k| :=
    Finset.single_le_sum (f := fun t : Fin C.n => ∑ k : Fin C.m, |C.top t k|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  unfold topBound; linarith only [h1, h2]

lemma abs_lastTop_le_topBound (j : Fin (C.n + 1)) (i : Fin C.m) :
    |Fin.lastCases 0 (fun t => C.top t i) j| ≤ C.topBound := by
  cases j using Fin.lastCases with
  | last => rw [Fin.lastCases_last, abs_zero]; exact C.topBound_pos.le
  | cast t => rw [Fin.lastCases_castSucc]; exact C.abs_top_le_topBound t i

lemma pertP_le_pertQ {R₁ F₀ A₀ S : ℝ} (hR₁ : 0 ≤ R₁)
    (hF₀ : R₁ * (C.m : ℝ) / C.r₀ + C.topBound ≤ F₀) (j : Fin (C.n + 1)) (i : Fin C.m) (r : ℝ) :
    C.pertP R₁ F₀ S j i r ≤ C.pertQ R₁ F₀ A₀ S j i r := by
  unfold pertQ
  split_ifs with hmem
  · have hr : C.r₀ ≤ r := C.extraSet_ge_r₀ hmem
    unfold pertP
    rw [ite_eq_right (not_lt.mpr hr)]
    have hdiv : R₁ * (C.piNext j i : ℝ) / r ≤ R₁ * (C.m : ℝ) / C.r₀ := by
      have h1 : R₁ * (C.piNext j i : ℝ) ≤ R₁ * (C.m : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast C.piNext_le j i) hR₁
      exact (div_le_div_of_nonneg_right h1 (C.r₀_pos.trans_le hr).le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hR₁ (Nat.cast_nonneg _)) C.r₀_pos hr)
    have ht := (abs_le.mp (C.abs_lastTop_le_topBound j i)).1
    unfold level
    linarith only [hF₀, hdiv, ht]
  · exact le_rfl

lemma pertQ_le_pertT {Δ : Fin (C.n + 1) → Fin C.m → ℝ} {R₁ F₀ A₀ S : ℝ}
    (j : Fin (C.n + 1)) (i : Fin C.m) (r : ℝ) :
    C.pertQ R₁ F₀ A₀ S j i r ≤ C.pertT Δ R₁ F₀ A₀ S j i r := by
  unfold pertT
  split_ifs with hr
  · unfold pertQ
    rw [ite_eq_right (fun hmem => hr.not_ge (C.extraSet_ge_r₀ hmem))]
    unfold pertP
    rw [ite_eq_left hr]
  · exact le_max_left _ _

lemma pertP_radial {R₁ F₀ S : ℝ} (hR₁ : 0 ≤ R₁) (hS : 0 < S)
    (hnl : F₀ ≤ (C.start - (C.n : ℝ)) * S) (j : Fin (C.n + 1)) (i : Fin C.m) :
    Profile.Radial 0 (C.pertP R₁ F₀ S j i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Measurable.ite measurableSet_Iio measurable_const
      (measurable_const.add (measurable_const.div measurable_id'))
  · intro r hr
    unfold pertP
    split_ifs with hlt
    · exact le_rfl
    · have hj : (j.val : ℝ) ≤ (C.n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
      have hnode : (C.start - (C.n : ℝ)) * S ≤ C.nodeLevel S j := by unfold nodeLevel; nlinarith
      have hdiv : 0 ≤ R₁ * (C.piNext j i : ℝ) / r := by positivity
      linarith only [hnl, hnode, hdiv]
  · refine ⟨|C.nodeLevel S j - F₀| + R₁ * (C.m : ℝ) / C.r₀, fun r _ => ?_⟩
    have hr₀_pos := C.r₀_pos
    unfold pertP
    split_ifs with hlt
    · positivity
    · have hge : C.r₀ ≤ r := not_lt.mp hlt
      have h1 : C.nodeLevel S j - F₀ ≤ |C.nodeLevel S j - F₀| := le_abs_self _
      have h2 : R₁ * (C.piNext j i : ℝ) / r ≤ R₁ * (C.m : ℝ) / C.r₀ :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast C.piNext_le j i) hR₁)
          (C.r₀_pos.trans_le hge).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hR₁ (Nat.cast_nonneg _)) C.r₀_pos hge)
      linarith only [h1, h2]
  · filter_upwards [Ioo_mem_nhdsGT C.r₀_pos] with r hr
    unfold pertP; exact ite_eq_left hr.2

lemma pertQ_radial {R₁ F₀ A₀ S : ℝ} (hR₁ : 0 ≤ R₁) (hS : 0 < S)
    (hF₀ : R₁ * (C.m : ℝ) / C.r₀ + C.topBound ≤ F₀)
    (hnl : F₀ ≤ (C.start - (C.n : ℝ)) * S) (j : Fin (C.n + 1)) (i : Fin C.m) :
    Profile.Radial 0 (C.pertQ R₁ F₀ A₀ S j i) := by
  have hp := C.pertP_radial hR₁ hS hnl j i
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (C.measurableSet_extraSet S A₀ j i) measurable_const hp.measurable
  · intro r hr
    exact (hp.le hr).trans (C.pertP_le_pertQ hR₁ hF₀ j i r)
  · obtain ⟨M, hM⟩ := hp.bdd
    refine ⟨max M (C.level S j i), fun r hr => ?_⟩
    unfold pertQ
    split_ifs
    · exact le_max_right _ _
    · exact (hM r hr).trans (le_max_left _ _)
  · filter_upwards [Ioo_mem_nhdsGT C.r₀_pos] with r hr
    unfold pertQ
    rw [ite_eq_right (fun hmem => hr.2.not_ge (C.extraSet_ge_r₀ hmem))]
    unfold pertP
    exact ite_eq_left hr.2

lemma pertT_radial {Δ : Fin (C.n + 1) → Fin C.m → ℝ} {R₁ F₀ A₀ S : ℝ}
    (hR₁ : 0 ≤ R₁) (hS : 0 < S) (hF₀ : R₁ * (C.m : ℝ) / C.r₀ + C.topBound ≤ F₀)
    (hnl : F₀ ≤ (C.start - (C.n : ℝ)) * S) (j : Fin (C.n + 1)) (i : Fin C.m) :
    Profile.Radial 0 (C.pertT Δ R₁ F₀ A₀ S j i) := by
  have hr₀_pos := C.r₀_pos
  have hq := C.pertQ_radial (A₀ := A₀) hR₁ hS hF₀ hnl j i
  have hpp_meas : Measurable (C.pertPPrev R₁ F₀ S j i) := by
    cases j using Fin.cases with
    | zero => exact measurable_const
    | succ j' => exact measurable_const.add (measurable_const.div measurable_id')
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Measurable.ite measurableSet_Iio measurable_const
      (hq.measurable.max (hpp_meas.sub (measurable_const.div measurable_id')))
  · intro r hr
    exact (hq.le hr).trans (C.pertQ_le_pertT j i r)
  · obtain ⟨M, hM⟩ := hq.bdd
    refine ⟨max M (S ^ 2 + |C.nodeLevel S 0| + |F₀| + R₁ * (C.m : ℝ) / C.r₀ + |C.pertD Δ S j i| / C.r₀),
        fun r hr => ?_⟩
    unfold pertT
    split_ifs with hlt
    · exact (hq.le hr).trans ((hM r hr).trans (le_max_left _ _))
    · have hge : C.r₀ ≤ r := not_lt.mp hlt
      refine max_le ((hM r hr).trans (le_max_left _ _)) ?_
      refine le_trans ?_ (le_max_right _ _)
      have hd_bd : -(C.pertD Δ S j i / r) ≤ |C.pertD Δ S j i| / C.r₀ := by
        have h1 : -(C.pertD Δ S j i) ≤ |C.pertD Δ S j i| := neg_le_abs _
        rw [← neg_div]
        exact (div_le_div_of_nonneg_right h1 hr.le).trans
          (div_le_div_of_nonneg_left (abs_nonneg _) C.r₀_pos hge)
      cases j using Fin.cases with
      | zero =>
        simp only [pertPPrev, Fin.cases_zero]
        have h0 : 0 ≤ |C.nodeLevel S 0| + |F₀| + R₁ * (C.m : ℝ) / C.r₀ := by positivity
        linarith only [hd_bd, h0]
      | succ j' =>
        simp only [pertPPrev, Fin.cases_succ]
        have hnl_le : C.nodeLevel S j'.castSucc ≤ |C.nodeLevel S 0| := by
          have h1 : C.nodeLevel S j'.castSucc ≤ C.nodeLevel S 0 := by
            unfold nodeLevel; simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
            have : (0 : ℝ) ≤ (j'.castSucc.val : ℝ) := Nat.cast_nonneg _
            nlinarith
          exact h1.trans (le_abs_self _)
        have hF_le : -F₀ ≤ |F₀| := neg_le_abs _
        have hr_le : R₁ * (C.piNext j'.castSucc i : ℝ) / r ≤ R₁ * (C.m : ℝ) / C.r₀ :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast C.piNext_le j'.castSucc i) hR₁)
            hr.le).trans
            (div_le_div_of_nonneg_left (mul_nonneg hR₁ (Nat.cast_nonneg _)) C.r₀_pos hge)
        have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
        linarith only [hnl_le, hF_le, hr_le, hd_bd, hS2]
  · filter_upwards [Ioo_mem_nhdsGT C.r₀_pos] with r hr
    unfold pertT; exact ite_eq_left hr.2

/-- Exact algebraic difference `(pertT - pertQ) - curve.resid` off `omitSet`: equals
`-∑_{l_{ji} < r} Δ_{ji} / r` pointwise! -/
lemma pert_diff_eq_off_omit (Δ : Fin (C.n + 1) → Fin C.m → ℝ)
    {R₁ F₀ A₀ : ℝ} (hR₁ : 0 ≤ R₁) (hF₀ : R₁ * (C.m : ℝ) / C.r₀ + C.topBound ≤ F₀)
    (hA₀ : 2 * (F₀ + C.topBound + (2 * R₁ * (C.m : ℝ) + ∑ j : Fin (C.n + 1), ∑ i : Fin C.m, |Δ j i|) / C.r₀ + 1) ≤ A₀) :
    ∀ᶠ S in atTop, ∀ (i : Fin C.m) (r : ℝ), 0 < r → r ∉ C.omitSet S A₀ i →
      (∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) -
        ((C.curve S i).resid r) =
      -∑ j : Fin (C.n + 1), if C.l j i < r then Δ j i / r else 0 := by
  let ΔMax : ℝ := ∑ j : Fin (C.n + 1), ∑ i : Fin C.m, |Δ j i|
  have hr₀_pos := C.r₀_pos
  have hΔMax_nn : 0 ≤ ΔMax := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hRm_nn : 0 ≤ R₁ * (C.m : ℝ) / C.r₀ := by positivity
  have hF_nn : 0 ≤ F₀ := by linarith [hF₀, hRm_nn, C.topBound_pos]
  have hΔ_bd (j : Fin (C.n + 1)) (i : Fin C.m) : |Δ j i| ≤ ΔMax := by
    have h1 : |Δ j i| ≤ ∑ k : Fin C.m, |Δ j k| :=
      Finset.single_le_sum (f := fun k : Fin C.m => |Δ j k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans (Finset.single_le_sum (f := fun t : Fin (C.n + 1) => ∑ k : Fin C.m, |Δ t k|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have hA₀_pos : 0 < A₀ := by
    have h3 : 0 ≤ (2 * R₁ * (C.m : ℝ) + ΔMax) / C.r₀ := by positivity
    linarith only [hA₀, hF_nn, h3, C.topBound_pos]
  let K_off : ℝ := F₀ + C.topBound + (2 * R₁ * (C.m : ℝ) + ΔMax) / C.r₀ + 1
  have hK_off : 2 * K_off ≤ A₀ := hA₀
  have hK_tb : 2 * C.topBound < A₀ / 2 := by
    have h3 : 0 ≤ (2 * R₁ * (C.m : ℝ) + ΔMax) / C.r₀ := by positivity
    dsimp only [K_off] at hK_off
    linarith only [hK_off, hF_nn, h3, C.topBound_pos, hF₀, hRm_nn]
  filter_upwards [eventually_gt_atTop (max (max (2 * C.start + 1) A₀) (2 * K_off + 2)),
    eventually_all.mpr fun i => C.eventually_curve_valid i] with S hS hcv i r hr hnom
  have hS_st : 2 * C.start + 1 < S :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hS
  have hS_A₀ : A₀ < S := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hS
  have hS0 : 0 < S := hA₀_pos.trans hS_A₀
  have hS_step : S ≤ S ^ 2 - C.start * S := by nlinarith [C.start_gt, Nat.cast_nonneg (α := ℝ) C.n]
  have hnot_close (k : Fin (C.n + 1)) :
      r < C.l k i / (1 + A₀ / S) ∨ C.l k i * (1 + A₀ / S) < r := by
    have h1 : r ∉ Set.Icc (C.l k i / (1 + A₀ / S)) (C.l k i * (1 + A₀ / S)) :=
      fun hm => hnom (Set.mem_iUnion.mpr ⟨k, hm⟩)
    simp only [Set.mem_Icc, not_and_or, not_le] at h1
    exact h1
  have hmargin_gt (k : Fin (C.n + 1)) (hgt : C.l k i < r) :
      A₀ / 2 < S * (1 - C.l k i / r) := by
    have h1 : C.l k i * (1 + A₀ / S) < r := by
      rcases hnot_close k with hlt | hgt'
      · exfalso
        have hle : C.l k i / (1 + A₀ / S) ≤ C.l k i :=
          div_le_self (C.l_pos_all k i).le (by linarith [div_pos hA₀_pos hS0])
        linarith only [hgt, hlt, hle]
      · exact hgt'
    have hpos1 : 0 < 1 + A₀ / S := by positivity
    have h2 : C.l k i / r < 1 / (1 + A₀ / S) := by
      rw [div_lt_div_iff₀ hr hpos1, one_mul]; linarith only [h1]
    have h3 : (A₀ / S) / (1 + A₀ / S) < 1 - C.l k i / r := by
      have heq : 1 - 1 / (1 + A₀ / S) = (A₀ / S) / (1 + A₀ / S) := by field_simp; ring
      linarith only [h2, heq]
    have h4 : 1 + A₀ / S < 2 := by
      have : A₀ / S < 1 := (div_lt_one hS0).mpr hS_A₀
      linarith
    have h5 : (A₀ / S) / 2 < (A₀ / S) / (1 + A₀ / S) :=
      div_lt_div_of_pos_left (div_pos hA₀_pos hS0) hpos1 h4
    have h6 : A₀ / (2 * S) < 1 - C.l k i / r := by
      have : (A₀ / S) / 2 = A₀ / (2 * S) := by ring
      linarith only [h3, h5, this]
    have h7 := mul_lt_mul_of_pos_left h6 hS0
    have heq : S * (A₀ / (2 * S)) = A₀ / 2 := by field_simp
    linarith only [h7, heq]
  have hmargin_lt (k : Fin (C.n + 1)) (hlt : r < C.l k i) :
      A₀ < S * (C.l k i / r - 1) := by
    have h1 : r < C.l k i / (1 + A₀ / S) := by
      rcases hnot_close k with hlt' | hgt
      · exact hlt'
      · exfalso
        have hle : C.l k i ≤ C.l k i * (1 + A₀ / S) :=
          le_mul_of_one_le_right (C.l_pos_all k i).le (by linarith [div_pos hA₀_pos hS0])
        linarith only [hlt, hgt, hle]
    have hpos1 : 0 < 1 + A₀ / S := by positivity
    have h2 : 1 + A₀ / S < C.l k i / r := by
      rw [lt_div_iff₀ hr]
      have := (lt_div_iff₀ hpos1).mp h1
      linarith only [this]
    have h3 : A₀ / S < C.l k i / r - 1 := by linarith only [h2]
    have h4 := mul_lt_mul_of_pos_left h3 hS0
    rw [mul_div_cancel₀ _ hS0.ne'] at h4
    exact h4
  -- Case 1: r < r₀
  by_cases hr₀ : r < C.r₀
  · have hsum_lhs : (∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold pertT pertQ pertP
      rw [ite_eq_left hr₀, ite_eq_right (fun hm => hr₀.not_ge (C.extraSet_ge_r₀ hm)),
        ite_eq_left hr₀, sub_self]
    have hsum_rhs : (∑ j : Fin (C.n + 1), if C.l j i < r then Δ j i / r else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ite_eq_right (not_lt.mpr (hr₀.le.trans (C.r₀_lt_l j i).le))
    have hfull0 : (C.curve S i).full r = 0 := by
      change max 0 (S ^ 2 - C.dEdge S 0 i / r) = 0
      refine max_eq_left ?_
      have h1 : 2 < C.l 0 i / r := by
        rw [lt_div_iff₀ hr]
        have := C.two_mul_r₀_le 0 i
        linarith only [hr₀, this]
      have hd0 : C.dEdge S 0 i = (S ^ 2 - C.start * S) * C.l 0 i := by simp [dEdge]
      have hS2 : 0 < S ^ 2 - C.start * S := by nlinarith
      have hmul : 2 * (S ^ 2 - C.start * S) < C.dEdge S 0 i / r := by
        rw [hd0, mul_div_assoc]; nlinarith
      nlinarith [hS_st, hS0, hmul]
    have hres0 : (C.curve S i).resid r = 0 := by
      unfold Sensor.Curve.resid
      have hcap0 : (C.curve S i).cap r = 0 :=
        le_antisymm (((C.curve S i).cap_le_full r).trans_eq hfull0) ((hcv i).radial_cap.le hr)
      rw [hfull0, hcap0, sub_self]
    rw [hsum_lhs, hres0, hsum_rhs, sub_zero, neg_zero]
  push Not at hr₀
  -- Helper: bound the offset between `(pertPPrev - pertQ - pertD/r)` and `(t_{j-1} - t_j)*(1 - l_{ji}/r)` on `r ≥ r₀`!
  have hoff_step (j : Fin (C.n + 1)) :
      |(C.pertPPrev R₁ F₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r - C.pertD Δ S j i / r) -
        ((if j.val = 0 then S ^ 2 - C.start * S else S) * (1 - C.l j i / r))| ≤ K_off := by
    have hΔ := hΔ_bd j i
    have hΔr : |Δ j i / r| ≤ ΔMax / C.r₀ := by
      rw [abs_div, abs_of_pos hr]
      exact (div_le_div_of_nonneg_right hΔ hr.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _ |>.trans hΔ) C.r₀_pos hr₀)
    have hpi_bd (k : Fin (C.n + 1)) : |R₁ * (C.piNext k i : ℝ) / r| ≤ R₁ * (C.m : ℝ) / C.r₀ := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast C.piNext_le k i) hR₁)
        hr.le).trans (div_le_div_of_nonneg_left (mul_nonneg hR₁ (Nat.cast_nonneg _)) C.r₀_pos hr₀)
    have hq_diff : |C.pertQ R₁ F₀ A₀ S j i r - C.nodeLevel S j| ≤ F₀ + C.topBound + R₁ * (C.m : ℝ) / C.r₀ := by
      unfold pertQ
      split_ifs
      · unfold level
        rw [add_sub_cancel_left]
        have h1 := C.abs_lastTop_le_topBound j i
        linarith only [h1, hF_nn, hRm_nn]
      · unfold pertP
        rw [ite_eq_right (not_lt.mpr hr₀)]
        have hrew : C.nodeLevel S j - F₀ + R₁ * (C.piNext j i : ℝ) / r - C.nodeLevel S j =
            -F₀ + R₁ * (C.piNext j i : ℝ) / r := by ring
        rw [hrew]
        have h1 := abs_add_le (-F₀) (R₁ * (C.piNext j i : ℝ) / r)
        rw [abs_neg, abs_of_nonneg hF_nn] at h1
        linarith only [h1, hpi_bd j, C.topBound_pos]
    cases j using Fin.cases with
    | zero =>
      simp only [pertPPrev, Fin.cases_zero, pertD, dEdge, Fin.val_zero, ↓reduceIte]
      have hnl0 : C.nodeLevel S 0 = C.start * S := by simp [nodeLevel]
      have hrew : (S ^ 2 - C.pertQ R₁ F₀ A₀ S 0 i r - ((S ^ 2 - C.start * S) * C.l 0 i + Δ 0 i) / r) -
          (S ^ 2 - C.start * S) * (1 - C.l 0 i / r) =
          -(C.pertQ R₁ F₀ A₀ S 0 i r - C.nodeLevel S 0) - Δ 0 i / r := by rw [hnl0]; ring
      rw [hrew]
      have htri := abs_sub (-(C.pertQ R₁ F₀ A₀ S 0 i r - C.nodeLevel S 0)) (Δ 0 i / r)
      rw [abs_neg] at htri
      dsimp only [K_off]
      have hadd_div : (2 * R₁ * (C.m : ℝ) + ΔMax) / C.r₀ = 2 * (R₁ * (C.m : ℝ) / C.r₀) + ΔMax / C.r₀ := by ring
      linarith only [htri, hq_diff, hΔr, hRm_nn, hadd_div]
    | succ j' =>
      simp only [pertPPrev, Fin.cases_succ, pertD, dEdge, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      have hnl_step : C.nodeLevel S j'.castSucc - C.nodeLevel S j'.succ = S := by
        unfold nodeLevel; simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      unfold pertQ
      split_ifs with hm
      · unfold level
        have hrew' : (C.nodeLevel S j'.castSucc - F₀ + R₁ * (C.piNext j'.castSucc i : ℝ) / r -
            (C.nodeLevel S j'.succ + Fin.lastCases 0 (fun t => C.top t i) j'.succ) -
            (S * C.l j'.succ i + Δ j'.succ i) / r) - S * (1 - C.l j'.succ i / r) =
            -F₀ - Fin.lastCases 0 (fun t => C.top t i) j'.succ +
              R₁ * (C.piNext j'.castSucc i : ℝ) / r - Δ j'.succ i / r := by
          have : (S * C.l j'.succ i + Δ j'.succ i) / r = S * (C.l j'.succ i / r) + Δ j'.succ i / r := by ring
          linarith only [hnl_step, this]
        rw [hrew']
        have h1 : |-F₀ - Fin.lastCases 0 (fun t => C.top t i) j'.succ +
            R₁ * (C.piNext j'.castSucc i : ℝ) / r - Δ j'.succ i / r| ≤
            F₀ + |Fin.lastCases 0 (fun t => C.top t i) j'.succ| +
              |R₁ * (C.piNext j'.castSucc i : ℝ) / r| + |Δ j'.succ i / r| := by
          have ha1 := abs_sub (-F₀ - Fin.lastCases 0 (fun t => C.top t i) j'.succ +
            R₁ * (C.piNext j'.castSucc i : ℝ) / r) (Δ j'.succ i / r)
          have ha2 := abs_add_le (-F₀ - Fin.lastCases 0 (fun t => C.top t i) j'.succ)
            (R₁ * (C.piNext j'.castSucc i : ℝ) / r)
          have ha3 := abs_sub (-F₀) (Fin.lastCases 0 (fun t => C.top t i) j'.succ)
          rw [abs_neg, abs_of_nonneg hF_nn] at ha3
          linarith only [ha1, ha2, ha3]
        dsimp only [K_off]
        have hadd_div : (2 * R₁ * (C.m : ℝ) + ΔMax) / C.r₀ = 2 * (R₁ * (C.m : ℝ) / C.r₀) + ΔMax / C.r₀ := by ring
        linarith only [h1, C.abs_lastTop_le_topBound j'.succ i, hpi_bd j'.castSucc, hΔr, hRm_nn, hadd_div]
      · unfold pertP
        rw [ite_eq_right (not_lt.mpr hr₀)]
        have hrew' : (C.nodeLevel S j'.castSucc - F₀ + R₁ * (C.piNext j'.castSucc i : ℝ) / r -
            (C.nodeLevel S j'.succ - F₀ + R₁ * (C.piNext j'.succ i : ℝ) / r) -
            (S * C.l j'.succ i + Δ j'.succ i) / r) - S * (1 - C.l j'.succ i / r) =
            R₁ * (C.piNext j'.castSucc i : ℝ) / r - R₁ * (C.piNext j'.succ i : ℝ) / r -
              Δ j'.succ i / r := by
          have : (S * C.l j'.succ i + Δ j'.succ i) / r = S * (C.l j'.succ i / r) + Δ j'.succ i / r := by ring
          linarith only [hnl_step, this]
        rw [hrew']
        have h1 : |R₁ * (C.piNext j'.castSucc i : ℝ) / r - R₁ * (C.piNext j'.succ i : ℝ) / r -
            Δ j'.succ i / r| ≤
            |R₁ * (C.piNext j'.castSucc i : ℝ) / r| + |R₁ * (C.piNext j'.succ i : ℝ) / r| +
              |Δ j'.succ i / r| := by
          have ha1 := abs_sub (R₁ * (C.piNext j'.castSucc i : ℝ) / r - R₁ * (C.piNext j'.succ i : ℝ) / r)
            (Δ j'.succ i / r)
          have ha2 := abs_sub (R₁ * (C.piNext j'.castSucc i : ℝ) / r) (R₁ * (C.piNext j'.succ i : ℝ) / r)
          linarith only [ha1, ha2]
        dsimp only [K_off]
        have hadd_div : (2 * R₁ * (C.m : ℝ) + ΔMax) / C.r₀ = 2 * (R₁ * (C.m : ℝ) / C.r₀) + ΔMax / C.r₀ := by ring
        linarith only [h1, hpi_bd j'.castSucc, hpi_bd j'.succ, hΔr, hF_nn, C.topBound_pos, hadd_div]
  -- Now evaluate the exact sign of EVERY term `j`!
  have hterm_pos (j : Fin (C.n + 1)) (hgt : C.l j i < r) :
      C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r =
        C.pertPPrev R₁ F₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r - C.pertD Δ S j i / r := by
    unfold pertT
    rw [ite_eq_right (not_lt.mpr hr₀)]
    have hdiff_pos : 0 < C.pertPPrev R₁ F₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r - C.pertD Δ S j i / r := by
      have hm := hmargin_gt j hgt
      have h1 : A₀ / 2 < (if j.val = 0 then S ^ 2 - C.start * S else S) * (1 - C.l j i / r) := by
        split_ifs
        · have h1r : 0 < 1 - C.l j i / r := sub_pos.mpr ((div_lt_one hr).mpr hgt)
          exact hm.trans_le (mul_le_mul_of_nonneg_right hS_step h1r.le)
        · exact hm
      have h2 := (abs_le.mp (hoff_step j)).1
      linarith only [h1, h2, hK_off]
    rw [max_eq_right (by linarith only [hdiff_pos])]
    ring
  have hterm_zero (j : Fin (C.n + 1)) (hlt : r < C.l j i) :
      C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r = 0 := by
    unfold pertT
    rw [ite_eq_right (not_lt.mpr hr₀)]
    have hdiff_neg : C.pertPPrev R₁ F₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r - C.pertD Δ S j i / r < 0 := by
      have hm := hmargin_lt j hlt
      have h1 : (if j.val = 0 then S ^ 2 - C.start * S else S) * (1 - C.l j i / r) < -A₀ := by
        split_ifs
        · have h1r : 0 < C.l j i / r - 1 := sub_pos.mpr ((one_lt_div hr).mpr hlt)
          have hmul : S * (C.l j i / r - 1) ≤ (S ^ 2 - C.start * S) * (C.l j i / r - 1) :=
            mul_le_mul_of_nonneg_right hS_step h1r.le
          linarith only [hm, hmul]
        · linarith only [hm]
      have h2 := (abs_le.mp (hoff_step j)).2
      linarith only [h1, h2, hK_off, hA₀_pos]
    rw [max_eq_left (by linarith only [hdiff_neg]), sub_self]
  -- Also sign of consecutive `curve.line` steps and `full - line 0` off `omitSet`!
  have hcur_step_pos (t : Fin C.n) (hgt : C.l t.succ i < r) :
      0 < (C.curve S i).line t.castSucc r - (C.curve S i).line t.succ r := by
    rw [C.curve_line_sub_succ]
    have hm := hmargin_gt t.succ hgt
    have h1 := (abs_le.mp (C.abs_top_le_topBound t i)).1
    have h2 := (abs_le.mp (C.abs_lastTop_le_topBound t.succ i)).2
    linarith only [hm, h1, h2, hK_tb]
  have hcur_step_neg (t : Fin C.n) (hlt : r < C.l t.succ i) :
      (C.curve S i).line t.castSucc r - (C.curve S i).line t.succ r < 0 := by
    rw [C.curve_line_sub_succ]
    have hm := hmargin_lt t.succ hlt
    have h1 := (abs_le.mp (C.abs_top_le_topBound t i)).2
    have h2 := (abs_le.mp (C.abs_lastTop_le_topBound t.succ i)).1
    linarith only [hm, h1, h2, hK_tb, hA₀_pos]
  have hne_l (k : Fin (C.n + 1)) : r ≠ C.l k i := fun heq => hnom (Set.mem_iUnion.mpr ⟨k, by
    rw [heq]
    exact ⟨div_le_self (C.l_pos_all k i).le (by linarith [div_pos hA₀_pos hS0]),
      le_mul_of_one_le_right (C.l_pos_all k i).le (by linarith [div_pos hA₀_pos hS0])⟩⟩)
  -- Case 2: r < l_{0i}
  by_cases hr0 : r < C.l 0 i
  · have hsum_lhs : (∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) = 0 :=
      Finset.sum_eq_zero fun j _ => hterm_zero j (hr0.trans_le ((C.l_mono i).monotone (Fin.zero_le j)))
    have hsum_rhs : (∑ j : Fin (C.n + 1), if C.l j i < r then Δ j i / r else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => ite_eq_right (not_lt.mpr (hr0.le.trans ((C.l_mono i).monotone (Fin.zero_le j))))
    have hfull_lt : S ^ 2 - C.dEdge S 0 i / r < (C.curve S i).line 0 r := by
      rw [← sub_neg, C.curve_full_sub_zero]
      have hm := hmargin_lt 0 hr0
      have h1r : 0 < C.l 0 i / r - 1 := sub_pos.mpr ((one_lt_div hr).mpr hr0)
      have hmul : S * (C.l 0 i / r - 1) ≤ (S ^ 2 - C.start * S) * (C.l 0 i / r - 1) :=
        mul_le_mul_of_nonneg_right hS_step h1r.le
      have ht := (abs_le.mp (C.abs_top_le_topBound ⟨0, C.n_pos⟩ i)).1
      linarith only [hm, hmul, ht, hK_tb, C.topBound_pos]
    have hfull_le_lid : (C.curve S i).full r ≤ (C.curve S i).lid r := by
      refine (C.curve S i).le_lid fun k => ?_
      have h0k : (C.curve S i).line 0 r ≤ (C.curve S i).line k r := by
        rcases eq_or_lt_of_le (Fin.zero_le k) with rfl | hlt
        · exact le_rfl
        · rw [← sub_nonpos, C.curve_line_sub_of_lt hS0 i hlt r]
          refine Finset.sum_nonpos fun t _ => ?_
          split_ifs
          · exact (hcur_step_neg t (hr0.trans (C.l_mono i (Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero t))))).le
          · exact le_rfl
      exact max_le (((hcv i).line_nonneg hr 0).trans h0k) (hfull_lt.le.trans h0k)
    have hres0 : (C.curve S i).resid r = 0 := by
      unfold Sensor.Curve.resid
      rw [Sensor.Curve.cap, min_eq_left hfull_le_lid, sub_self]
    rw [hsum_lhs, hres0, hsum_rhs, sub_zero, neg_zero]
  -- Case 3: r > l_{0i}, let k be the unique largest index with C.l k i < r!
  push Not at hr0
  have hr0_lt : C.l 0 i < r := lt_of_le_of_ne hr0 (hne_l 0).symm
  let S_lt : Finset (Fin (C.n + 1)) := Finset.univ.filter (fun j : Fin (C.n + 1) => C.l j i < r)
  have hS_ne : S_lt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0_lt⟩⟩
  let k : Fin (C.n + 1) := S_lt.max' hS_ne
  have hk_lt : C.l k i < r := (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_ne)).2
  have hle_k_iff (j : Fin (C.n + 1)) : C.l j i < r ↔ j ≤ k := by
    constructor
    · intro h; exact Finset.le_max' S_lt j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · intro h; exact ((C.l_mono i).monotone h).trans_lt hk_lt
  have hgt_k (j : Fin (C.n + 1)) (hjk : k < j) : r < C.l j i := by
    rcases lt_or_gt_of_ne (hne_l j) with h | h
    · exact h
    · exact (hjk.not_ge ((hle_k_iff j).mp h)).elim
  have hr_extra_k : r ∈ C.extraSet S A₀ k i := by
    by_cases hkl : k = Fin.last C.n
    · rw [hkl] at hk_lt ⊢
      simp only [extraSet, Fin.lastCases_last, Set.mem_sdiff, Set.mem_Ici]
      exact ⟨hk_lt.le, hnom⟩
    · let k' : Fin C.n := ⟨k.val, by have : k.val ≠ C.n := fun h => hkl (Fin.ext h); omega⟩
      have hkeq : k = k'.castSucc := Fin.ext rfl
      rw [hkeq] at hk_lt hgt_k ⊢
      simp only [extraSet, Fin.lastCases_castSucc, Set.mem_sdiff, Set.mem_Icc]
      exact ⟨⟨hk_lt.le, (hgt_k k'.succ (by simp [Fin.lt_def])).le⟩, hnom⟩
  have hr_not_extra (j : Fin (C.n + 1)) (hjk : j < k) : r ∉ C.extraSet S A₀ j i := by
    cases j using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last k) hjk).elim
    | cast j' =>
      intro hm
      simp only [extraSet, Fin.lastCases_castSucc, Set.mem_sdiff, Set.mem_Icc] at hm
      have hle : r ≤ C.l j'.succ i := hm.1.2
      have hsucc_le : j'.succ ≤ k := by
        change j'.val + 1 ≤ k.val
        have : j'.val < k.val := hjk
        omega
      have hlt : C.l j'.succ i < r := (hle_k_iff j'.succ).mpr hsucc_le
      linarith only [hle, hlt]
  -- Telescope LHS sum `∑ j, (pertT - pertQ)` = `S^2 - C.level S k i - ∑_{j ≤ k} pertD j i / r`!
  have htele : (∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) =
      S ^ 2 - C.level S k i - ∑ j : Fin (C.n + 1), if j ≤ k then C.pertD Δ S j i / r else 0 := by
    have hterm_eq (j : Fin (C.n + 1)) :
        C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r =
          (if j ≤ k then C.pertPPrev R₁ F₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r else 0) -
          (if j ≤ k then C.pertD Δ S j i / r else 0) := by
      by_cases hj : j ≤ k
      · rw [ite_eq_left hj, ite_eq_left hj, hterm_pos j ((hle_k_iff j).mpr hj)]
      · push Not at hj
        rw [ite_eq_right hj.not_ge, ite_eq_right hj.not_ge, sub_zero, hterm_zero j (hgt_k j hj)]
    simp_rw [hterm_eq, Finset.sum_sub_distrib]
    congr 1
    -- Telescope `∑_{j ≤ k} (pertPPrev j - pertQ j)` = `S^2 - C.level S k i`!
    have hbase_tele : ∀ (m : ℕ) (hm : m < C.n + 1), m ≤ k.val →
        (∑ j : Fin (C.n + 1), if j.val ≤ m then
            C.pertPPrev R₁ F₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r else 0) =
          S ^ 2 - C.pertQ R₁ F₀ A₀ S ⟨m, hm⟩ i r := fun m hm hmk => by
      induction m with
      | zero =>
        rw [Finset.sum_eq_single (0 : Fin (C.n + 1))]
        · simp [pertPPrev]
        · intro j _ hj
          refine ite_eq_right ?_
          intro hle; exact hj (Fin.ext (Nat.eq_zero_of_le_zero hle))
        · intro h; exact (h (Finset.mem_univ _)).elim
      | succ m ih =>
        have hm' : m < C.n + 1 := Nat.lt_of_succ_lt hm
        have hprev := ih hm' (Nat.le_of_succ_le hmk)
        have hsplit : ∀ j : Fin (C.n + 1),
            (if j.val ≤ m + 1 then C.pertPPrev R₁ F₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r else 0) =
            (if j.val ≤ m then C.pertPPrev R₁ F₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r else 0) +
            (if j = ⟨m + 1, hm⟩ then
              C.pertPPrev R₁ F₀ S ⟨m + 1, hm⟩ i r - C.pertQ R₁ F₀ A₀ S ⟨m + 1, hm⟩ i r else 0) :=
          fun j => by
            by_cases hj : j = ⟨m + 1, hm⟩
            · subst hj; simp
            · have hne : j.val ≠ m + 1 := fun h => hj (Fin.ext h)
              have hiff : j.val ≤ m + 1 ↔ j.val ≤ m := by omega
              rw [ite_eq_right hj, add_zero, if_congr hiff rfl rfl]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [hprev]
        have hm_lt_k : (⟨m, hm'⟩ : Fin (C.n + 1)) < k := by
          change m < k.val; omega
        have hq_eq : C.pertQ R₁ F₀ A₀ S ⟨m, hm'⟩ i r =
            C.pertPPrev R₁ F₀ S ⟨m + 1, hm⟩ i r := by
          unfold pertQ pertP
          rw [ite_eq_right (hr_not_extra ⟨m, hm'⟩ hm_lt_k), ite_eq_right (not_lt.mpr hr₀)]
          have hsucc_eq : (⟨m + 1, hm⟩ : Fin (C.n + 1)) = (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin C.n).succ := rfl
          rw [hsucc_eq, pertPPrev, Fin.cases_succ]
          rfl
        rw [hq_eq]; ring
    have hfin := hbase_tele k.val k.isLt le_rfl
    have hq_k : C.pertQ R₁ F₀ A₀ S k i r = C.level S k i := by
      unfold pertQ; exact ite_eq_left hr_extra_k
    simpa only [Fin.eta, Fin.le_def, hq_k] using hfin
  -- Compute `(C.curve S i).resid r` = `S^2 - C.level S k i - ∑_{j ≤ k} dEdge j i / r`!
  have hres_eq : (C.curve S i).resid r =
      S ^ 2 - C.level S k i - ∑ j : Fin (C.n + 1), if j ≤ k then C.dEdge S j i / r else 0 := by
    have hlid_eq : (C.curve S i).lid r = (C.curve S i).line k r := by
      refine le_antisymm ((C.curve S i).lid_le_line r k) ((C.curve S i).le_lid fun j => ?_)
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [← sub_nonneg, C.curve_line_sub_of_lt hS0 i hjk r]
        refine Finset.sum_nonneg fun t _ => ?_
        split_ifs with ht
        · have ht_le : t.succ ≤ k := by change t.val + 1 ≤ k.val; omega
          exact (hcur_step_pos t ((hle_k_iff t.succ).mpr ht_le)).le
        · exact le_rfl
      · exact le_rfl
      · rw [← sub_nonpos, C.curve_line_sub_of_lt hS0 i hkj r]
        refine Finset.sum_nonpos fun t _ => ?_
        split_ifs with ht
        · have ht_gt : k < t.succ := by change k.val < t.val + 1; omega
          exact (hcur_step_neg t (hgt_k t.succ ht_gt)).le
        · exact le_rfl
    have hline0_lt : (C.curve S i).line 0 r < S ^ 2 - C.dEdge S 0 i / r := by
      rw [← sub_pos, C.curve_full_sub_zero]
      have hm := hmargin_gt 0 hr0_lt
      have h1r : 0 < 1 - C.l 0 i / r := sub_pos.mpr ((div_lt_one hr).mpr hr0_lt)
      have hmul : S * (1 - C.l 0 i / r) ≤ (S ^ 2 - C.start * S) * (1 - C.l 0 i / r) :=
        mul_le_mul_of_nonneg_right hS_step h1r.le
      have ht := (abs_le.mp (C.abs_top_le_topBound ⟨0, C.n_pos⟩ i)).2
      linarith only [hm, hmul, ht, hK_tb, C.topBound_pos]
    have hfull_eq : (C.curve S i).full r = S ^ 2 - C.dEdge S 0 i / r :=
      max_eq_right (((hcv i).line_nonneg hr 0).trans hline0_lt.le)
    have hcap_eq : (C.curve S i).cap r = (C.curve S i).line k r := by
      rw [Sensor.Curve.cap, hlid_eq, hfull_eq, min_eq_right]
      exact (((C.curve S i).lid_le_line r 0).trans' hlid_eq.ge).trans hline0_lt.le
    rw [Sensor.Curve.resid, hfull_eq, hcap_eq]
    change (S ^ 2 - C.dEdge S 0 i / r) - (C.level S k i + C.slope S k i / r) = _
    unfold slope
    rw [Finset.sum_div]
    have hsum_split : (∑ j : Fin (C.n + 1), if j ≤ k then C.dEdge S j i / r else 0) =
        C.dEdge S 0 i / r +
          ∑ j : Fin (C.n + 1), (if 1 ≤ j.val ∧ j.val ≤ k.val then C.dEdge S j i else 0) / r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (C.n + 1)))]
      rw [ite_eq_left (Fin.zero_le k)]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (C.n + 1)))]
      have h0 : (if 1 ≤ (0 : Fin (C.n + 1)).val ∧ (0 : Fin (C.n + 1)).val ≤ k.val then C.dEdge S 0 i else 0) / r = 0 := by
        simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have h1j : 1 ≤ j.val := Nat.pos_of_ne_zero fun h => hne0 (Fin.ext h)
      by_cases hjk : j ≤ k
      · have hcond : 1 ≤ j.val ∧ j.val ≤ k.val := ⟨h1j, hjk⟩
        rw [ite_eq_left hjk, ite_eq_left hcond]
      · have hcond : ¬ (1 ≤ j.val ∧ j.val ≤ k.val) := fun h => hjk h.2
        rw [ite_eq_right hjk, ite_eq_right hcond, zero_div]
    rw [hsum_split]; ring
  rw [htele, hres_eq]
  have hsub_sum :
      (S ^ 2 - C.level S k i - ∑ j : Fin (C.n + 1), if j ≤ k then C.pertD Δ S j i / r else 0) -
      (S ^ 2 - C.level S k i - ∑ j : Fin (C.n + 1), if j ≤ k then C.dEdge S j i / r else 0) =
      -∑ j : Fin (C.n + 1), if j ≤ k then Δ j i / r else 0 := by
    rw [← neg_sub, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · unfold pertD; ring
    · ring
  rw [hsub_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => if_congr (hle_k_iff j).symm rfl rfl

/-- Uniform `O(1)` bound on `|(∑_j (pertT - pertQ)) - curve.resid|` on `omitSet` (`§5.3`). -/
lemma pert_diff_bdd_on_omit (Δ : Fin (C.n + 1) → Fin C.m → ℝ)
    {R₁ F₀ A₀ : ℝ} (hR₁ : 0 ≤ R₁) (hF₀ : R₁ * (C.m : ℝ) / C.r₀ + C.topBound ≤ F₀) (hA₀ : 0 < A₀) :
    ∃ K_om : ℝ, 0 ≤ K_om ∧ ∀ᶠ S in atTop, ∀ (i : Fin C.m) (r : ℝ),
      0 < r → r ∈ C.omitSet S A₀ i →
      |(∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) -
        ((C.curve S i).resid r)| ≤ K_om := by
  let ΔMax : ℝ := ∑ j : Fin (C.n + 1), ∑ i : Fin C.m, |Δ j i|
  have hr₀_pos := C.r₀_pos
  have hΔMax_nn : 0 ≤ ΔMax := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hRm_nn : 0 ≤ R₁ * (C.m : ℝ) / C.r₀ := by positivity
  have hF_nn : 0 ≤ F₀ := by linarith [hF₀, hRm_nn, C.topBound_pos]
  have hΔ_bd (j : Fin (C.n + 1)) (i : Fin C.m) : |Δ j i| ≤ ΔMax := by
    have h1 : |Δ j i| ≤ ∑ k : Fin C.m, |Δ j k| :=
      Finset.single_le_sum (f := fun k : Fin C.m => |Δ j k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans (Finset.single_le_sum (f := fun t : Fin (C.n + 1) => ∑ k : Fin C.m, |Δ t k|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  let K₁ : ℝ := F₀ + C.topBound + (2 * R₁ * (C.m : ℝ) + ΔMax) / C.r₀ + 1
  have hK₁_nn : 0 ≤ K₁ := by
    have := C.topBound_pos; positivity
  refine ⟨((C.n + 1 : ℕ) : ℝ) * K₁ + C.topBound, by have := C.topBound_pos; positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (max (2 * C.start + 1) A₀),
    eventually_all.mpr fun i => C.eventually_curve_valid i] with S hS hcv i r hr hom
  have hS_st : 2 * C.start + 1 < S := (le_max_left _ _).trans_lt hS
  have hS_A₀ : A₀ < S := (le_max_right _ _).trans_lt hS
  have hS0 : 0 < S := hA₀.trans hS_A₀
  have hS_step : 0 < S ^ 2 - C.start * S := by nlinarith [C.start_gt, Nat.cast_nonneg (α := ℝ) C.n]
  -- Since `r ∈ omitSet` and `S > A₀`, `r ≥ l_{ki} / (1 + A₀/S) ≥ l_{ki} / 2 ≥ r₀`!
  have hr₀ : C.r₀ ≤ r := by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hom
    have h2 : 1 + A₀ / S ≤ 2 := by
      have : A₀ / S < 1 := (div_lt_one hS0).mpr hS_A₀
      linarith
    have h1 : C.l k i / 2 ≤ C.l k i / (1 + A₀ / S) :=
      div_le_div_of_nonneg_left (C.l_pos_all k i).le (by positivity) h2
    have h3 : C.r₀ ≤ C.l k i / 2 := by linarith [C.two_mul_r₀_le k i]
    exact h3.trans (h1.trans hk.1)
  let u (j : Fin (C.n + 1)) : ℝ := (if j.val = 0 then S ^ 2 - C.start * S else S) * (1 - C.l j i / r)
  let ref : ℝ := ∑ j : Fin (C.n + 1), max 0 (u j)
  -- Step 1: `|(∑ (pertT - pertQ)) - ref| ≤ (n+1) * K₁`
  have hstep1 : |(∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) - ref| ≤
      ((C.n + 1 : ℕ) : ℝ) * K₁ := by
    rw [show (∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) - ref =
        ∑ j : Fin (C.n + 1), ((C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r) - max 0 (u j))
        from (Finset.sum_sub_distrib _ _).symm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => K₁) fun j _ => ?_).trans_eq (by simp)
    have hdiff_eq : C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r =
        max 0 (C.pertPPrev R₁ F₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r - C.pertD Δ S j i / r) := by
      unfold pertT
      rw [ite_eq_right (not_lt.mpr hr₀)]
      rw [← max_sub_sub_right, sub_self]
      congr 1; ring
    rw [hdiff_eq]
    have hmax_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    refine (hmax_lip _ _).trans ?_
    -- Bound `|(pertPPrev - pertQ - pertD/r) - u j| ≤ K₁` identically to `hoff_step`!
    have hΔr : |Δ j i / r| ≤ ΔMax / C.r₀ := by
      rw [abs_div, abs_of_pos hr]
      exact (div_le_div_of_nonneg_right (hΔ_bd j i) hr.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _ |>.trans (hΔ_bd j i)) C.r₀_pos hr₀)
    have hpi_bd (k : Fin (C.n + 1)) : |R₁ * (C.piNext k i : ℝ) / r| ≤ R₁ * (C.m : ℝ) / C.r₀ := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast C.piNext_le k i) hR₁)
        hr.le).trans (div_le_div_of_nonneg_left (mul_nonneg hR₁ (Nat.cast_nonneg _)) C.r₀_pos hr₀)
    have hF_nn : 0 ≤ F₀ := by linarith [C.topBound_pos, show 0 ≤ R₁ * (C.m : ℝ) / C.r₀ by positivity]
    have hR_nn : 0 ≤ R₁ * (C.m : ℝ) / C.r₀ := by positivity
    have hadd_div : (2 * R₁ * (C.m : ℝ) + ΔMax) / C.r₀ = 2 * (R₁ * (C.m : ℝ) / C.r₀) + ΔMax / C.r₀ := by ring
    cases j using Fin.cases with
    | zero =>
      simp only [pertPPrev, Fin.cases_zero, pertD, dEdge, u, Fin.val_zero, ↓reduceIte]
      have hnl0 : C.nodeLevel S 0 = C.start * S := by simp [nodeLevel]
      have hq_diff : |C.pertQ R₁ F₀ A₀ S 0 i r - C.nodeLevel S 0| ≤ F₀ + C.topBound + R₁ * (C.m : ℝ) / C.r₀ := by
        unfold pertQ
        split_ifs
        · unfold level; rw [add_sub_cancel_left]
          linarith only [C.abs_lastTop_le_topBound 0 i, hF_nn, hR_nn]
        · unfold pertP; rw [ite_eq_right (not_lt.mpr hr₀)]
          have hrew : C.nodeLevel S 0 - F₀ + R₁ * (C.piNext 0 i : ℝ) / r - C.nodeLevel S 0 =
              -F₀ + R₁ * (C.piNext 0 i : ℝ) / r := by ring
          rw [hrew]
          have h1 := abs_add_le (-F₀) (R₁ * (C.piNext 0 i : ℝ) / r)
          rw [abs_neg, abs_of_nonneg hF_nn] at h1
          linarith only [h1, hpi_bd 0, C.topBound_pos]
      have hrew : (S ^ 2 - C.pertQ R₁ F₀ A₀ S 0 i r - ((S ^ 2 - C.start * S) * C.l 0 i + Δ 0 i) / r) -
          (S ^ 2 - C.start * S) * (1 - C.l 0 i / r) =
          -(C.pertQ R₁ F₀ A₀ S 0 i r - C.nodeLevel S 0) - Δ 0 i / r := by rw [hnl0]; ring
      rw [hrew]
      have htri := abs_sub (-(C.pertQ R₁ F₀ A₀ S 0 i r - C.nodeLevel S 0)) (Δ 0 i / r)
      rw [abs_neg] at htri
      dsimp only [K₁]
      linarith only [htri, hq_diff, hΔr, hR_nn, hadd_div]
    | succ j' =>
      simp only [pertPPrev, Fin.cases_succ, pertD, dEdge, u, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      have hnl_step : C.nodeLevel S j'.castSucc - C.nodeLevel S j'.succ = S := by
        unfold nodeLevel; simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      unfold pertQ
      split_ifs
      · unfold level
        have hrew' : (C.nodeLevel S j'.castSucc - F₀ + R₁ * (C.piNext j'.castSucc i : ℝ) / r -
            (C.nodeLevel S j'.succ + Fin.lastCases 0 (fun t => C.top t i) j'.succ) -
            (S * C.l j'.succ i + Δ j'.succ i) / r) - S * (1 - C.l j'.succ i / r) =
            -F₀ - Fin.lastCases 0 (fun t => C.top t i) j'.succ +
              R₁ * (C.piNext j'.castSucc i : ℝ) / r - Δ j'.succ i / r := by
          have : (S * C.l j'.succ i + Δ j'.succ i) / r = S * (C.l j'.succ i / r) + Δ j'.succ i / r := by ring
          linarith only [hnl_step, this]
        rw [hrew']
        have h1 : |-F₀ - Fin.lastCases 0 (fun t => C.top t i) j'.succ +
            R₁ * (C.piNext j'.castSucc i : ℝ) / r - Δ j'.succ i / r| ≤
            F₀ + |Fin.lastCases 0 (fun t => C.top t i) j'.succ| +
              |R₁ * (C.piNext j'.castSucc i : ℝ) / r| + |Δ j'.succ i / r| := by
          have ha1 := abs_sub (-F₀ - Fin.lastCases 0 (fun t => C.top t i) j'.succ +
            R₁ * (C.piNext j'.castSucc i : ℝ) / r) (Δ j'.succ i / r)
          have ha2 := abs_add_le (-F₀ - Fin.lastCases 0 (fun t => C.top t i) j'.succ)
            (R₁ * (C.piNext j'.castSucc i : ℝ) / r)
          have ha3 := abs_sub (-F₀) (Fin.lastCases 0 (fun t => C.top t i) j'.succ)
          rw [abs_neg, abs_of_nonneg hF_nn] at ha3
          linarith only [ha1, ha2, ha3]
        dsimp only [K₁]
        linarith only [h1, C.abs_lastTop_le_topBound j'.succ i, hpi_bd j'.castSucc, hΔr, hR_nn, hadd_div]
      · unfold pertP
        rw [ite_eq_right (not_lt.mpr hr₀)]
        have hrew' : (C.nodeLevel S j'.castSucc - F₀ + R₁ * (C.piNext j'.castSucc i : ℝ) / r -
            (C.nodeLevel S j'.succ - F₀ + R₁ * (C.piNext j'.succ i : ℝ) / r) -
            (S * C.l j'.succ i + Δ j'.succ i) / r) - S * (1 - C.l j'.succ i / r) =
            R₁ * (C.piNext j'.castSucc i : ℝ) / r - R₁ * (C.piNext j'.succ i : ℝ) / r -
              Δ j'.succ i / r := by
          have : (S * C.l j'.succ i + Δ j'.succ i) / r = S * (C.l j'.succ i / r) + Δ j'.succ i / r := by ring
          linarith only [hnl_step, this]
        rw [hrew']
        have h1 : |R₁ * (C.piNext j'.castSucc i : ℝ) / r - R₁ * (C.piNext j'.succ i : ℝ) / r -
            Δ j'.succ i / r| ≤
            |R₁ * (C.piNext j'.castSucc i : ℝ) / r| + |R₁ * (C.piNext j'.succ i : ℝ) / r| +
              |Δ j'.succ i / r| := by
          have ha1 := abs_sub (R₁ * (C.piNext j'.castSucc i : ℝ) / r - R₁ * (C.piNext j'.succ i : ℝ) / r)
            (Δ j'.succ i / r)
          have ha2 := abs_sub (R₁ * (C.piNext j'.castSucc i : ℝ) / r) (R₁ * (C.piNext j'.succ i : ℝ) / r)
          linarith only [ha1, ha2]
        dsimp only [K₁]
        linarith only [h1, hpi_bd j'.castSucc, hpi_bd j'.succ, hΔr, hF_nn, C.topBound_pos, hadd_div]
  -- Step 2: `|(C.curve S i).resid r - ref| ≤ C.topBound`
  have hstep2 : |(C.curve S i).resid r - ref| ≤ C.topBound := by
    have hps_eq (k : Fin (C.n + 1)) :
        (S ^ 2 - C.dEdge S 0 i / r) - (C.curve S i).line k r =
          (∑ j : Fin (C.n + 1), if j ≤ k then u j else 0) -
            Fin.lastCases 0 (fun t => C.top t i) k := by
      have hnlk : S ^ 2 - C.nodeLevel S k = (S ^ 2 - C.start * S) + (k.val : ℝ) * S := by
        unfold nodeLevel; ring
      have hsum_u : (∑ j : Fin (C.n + 1), if j ≤ k then u j else 0) =
          (S ^ 2 - C.start * S) * (1 - C.l 0 i / r) +
          (k.val : ℝ) * S - C.slope S k i / r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (C.n + 1))),
          ite_eq_left (Fin.zero_le k)]
        have hu0 : u 0 = (S ^ 2 - C.start * S) * (1 - C.l 0 i / r) := by simp [u]
        rw [hu0]
        have hrem : (∑ j ∈ Finset.univ.erase (0 : Fin (C.n + 1)), if j ≤ k then u j else 0) =
            (k.val : ℝ) * S - C.slope S k i / r := by
          unfold slope
          rw [Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (C.n + 1)))]
          have h0 : (if 1 ≤ (0 : Fin (C.n + 1)).val ∧ (0 : Fin (C.n + 1)).val ≤ k.val then C.dEdge S 0 i else 0) / r = 0 := by simp
          rw [h0, zero_add]
          have hcard : (∑ j ∈ Finset.univ.erase (0 : Fin (C.n + 1)), if j ≤ k then S else 0) =
              (k.val : ℝ) * S := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hfilt : (Finset.univ.erase (0 : Fin (C.n + 1))).filter (fun j => j ≤ k) =
                (Finset.Ioc (0 : Fin (C.n + 1)) k) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
                Finset.mem_Ioc, ne_eq, Fin.pos_iff_ne_zero]
            rw [hfilt]
            have hcard_nat : (Finset.Ioc (0 : Fin (C.n + 1)) k).card = k.val := by
              have hbij : (Finset.Ioc (0 : Fin (C.n + 1)) k).card = (Finset.Ioc 0 k.val).card := by
                refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
                · intro a ha; simp only [Finset.mem_Ioc, Fin.lt_def, Fin.le_def, Fin.val_zero] at ha ⊢; exact ha
                · intro a₁ _ a₂ _ h; exact Fin.ext h
                · intro b hb
                  simp only [Finset.mem_Ioc] at hb
                  exact ⟨⟨b, hb.2.trans_lt k.isLt⟩, by simp [Fin.lt_def, Fin.le_def, hb.1, hb.2], rfl⟩
              rw [hbij, Nat.card_Ioc, Nat.sub_zero]
            exact_mod_cast hcard_nat
          rw [← hcard, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          have h1j : 1 ≤ j.val := Nat.pos_of_ne_zero fun h => hne0 (Fin.ext h)
          have hne0' : j.val ≠ 0 := by omega
          by_cases hjk : j ≤ k
          · have hcond : 1 ≤ j.val ∧ j.val ≤ k.val := ⟨h1j, hjk⟩
            rw [ite_eq_left hjk, ite_eq_left hjk, ite_eq_left hcond]
            unfold u dEdge
            rw [ite_eq_right hne0', ite_eq_right hne0']
            ring
          · have hcond : ¬ (1 ≤ j.val ∧ j.val ≤ k.val) := fun h => hjk h.2
            rw [ite_eq_right hjk, ite_eq_right hjk, ite_eq_right hcond, zero_div, sub_self]
        rw [hrem]; ring
      change (S ^ 2 - C.dEdge S 0 i / r) -
          (C.nodeLevel S k + Fin.lastCases 0 (fun t => C.top t i) k + C.slope S k i / r) = _
      have hd0 : C.dEdge S 0 i = (S ^ 2 - C.start * S) * C.l 0 i := by simp [dEdge]
      rw [hsum_u, hd0]
      linarith only [hnlk, show ((S ^ 2 - C.start * S) * C.l 0 i) / r = (S ^ 2 - C.start * S) * (C.l 0 i / r) by ring]
    -- Also `max 0 (max_k (∑_{j ≤ k} u j)) = ref` because `u j > 0 ↔ C.l j i < r` (an initial segment)!
    have href_eq_max : ref = max 0 (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
        fun k : Fin (C.n + 1) => ∑ j : Fin (C.n + 1), if j ≤ k then u j else 0) := by
      have hu_pos_iff (j : Fin (C.n + 1)) : 0 < u j ↔ C.l j i < r := by
        unfold u
        split_ifs
        · exact ⟨fun h => (div_lt_one hr).mp (sub_pos.mp (pos_of_mul_pos_right h hS_step.le)),
            fun h => mul_pos hS_step (sub_pos.mpr ((div_lt_one hr).mpr h))⟩
        · exact ⟨fun h => (div_lt_one hr).mp (sub_pos.mp (pos_of_mul_pos_right h hS0.le)),
            fun h => mul_pos hS0 (sub_pos.mpr ((div_lt_one hr).mpr h))⟩
      refine le_antisymm ?_ ?_
      · by_cases h0 : C.l 0 i < r
        · let S_lt := Finset.univ.filter fun j : Fin (C.n + 1) => C.l j i < r
          have hSne : S_lt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
          let k := S_lt.max' hSne
          have hk : C.l k i < r := (Finset.mem_filter.mp (Finset.max'_mem S_lt hSne)).2
          have hle_iff (j : Fin (C.n + 1)) : C.l j i < r ↔ j ≤ k :=
            ⟨fun h => Finset.le_max' S_lt j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
             fun h => ((C.l_mono i).monotone h).trans_lt hk⟩
          have href_k : ref = ∑ j : Fin (C.n + 1), if j ≤ k then u j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hjk : j ≤ k
            · rw [ite_eq_left hjk, max_eq_right ((hu_pos_iff j).mpr ((hle_iff j).mpr hjk)).le]
            · rw [ite_eq_right hjk, max_eq_left (not_lt.mp fun hp => hjk ((hle_iff j).mp ((hu_pos_iff j).mp hp)))]
          rw [href_k]
          exact (Finset.le_sup' (f := fun k : Fin (C.n + 1) => ∑ j : Fin (C.n + 1), if j ≤ k then u j else 0)
            (Finset.mem_univ k)).trans (le_max_right _ _)
        · have href0 : ref = 0 := Finset.sum_eq_zero fun j _ => max_eq_left (not_lt.mp fun hp =>
            h0 (((C.l_mono i).monotone (Fin.zero_le j)).trans_lt ((hu_pos_iff j).mp hp)))
          rw [href0]; exact le_max_left _ _
      · refine max_le (Finset.sum_nonneg fun _ _ => le_max_left _ _) ?_
        refine Finset.sup'_le _ _ fun k _ => ?_
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact le_max_right _ _
        · exact le_max_left _ _
    -- Finally express `(C.curve S i).resid r = max 0 (max_k ((S^2 - dEdge 0 / r) - line k r))`!
    have hres_max : (C.curve S i).resid r =
        max 0 (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
          fun k : Fin (C.n + 1) => (S ^ 2 - C.dEdge S 0 i / r) - (C.curve S i).line k r) := by
      unfold Sensor.Curve.resid Sensor.Curve.cap
      have hsub_min : (C.curve S i).full r - min ((C.curve S i).full r) ((C.curve S i).lid r) =
          max 0 ((C.curve S i).full r - (C.curve S i).lid r) := by
        rcases le_total ((C.curve S i).full r) ((C.curve S i).lid r) with h | h
        · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
        · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
      rw [hsub_min]
      have hlid_nn : 0 ≤ (C.curve S i).lid r :=
        (C.curve S i).le_lid fun j => (hcv i).line_nonneg hr j
      have hfull_sub : (C.curve S i).full r - (C.curve S i).lid r ≤
          max 0 ((S ^ 2 - C.dEdge S 0 i / r) - (C.curve S i).lid r) := by
        change max 0 (S ^ 2 - C.dEdge S 0 i / r) - (C.curve S i).lid r ≤ _
        rcases le_total 0 (S ^ 2 - C.dEdge S 0 i / r) with hge | hle
        · rw [max_eq_right hge]; exact le_max_right _ _
        · rw [max_eq_left hle, zero_sub]
          exact (neg_nonpos.mpr hlid_nn).trans (le_max_left _ _)
      have hsub_full : max 0 ((S ^ 2 - C.dEdge S 0 i / r) - (C.curve S i).lid r) ≤
          max 0 ((C.curve S i).full r - (C.curve S i).lid r) :=
        max_le_max_left 0 (sub_le_sub_right (le_max_right _ _) _)
      have h1 : max 0 ((C.curve S i).full r - (C.curve S i).lid r) =
          max 0 ((S ^ 2 - C.dEdge S 0 i / r) - (C.curve S i).lid r) :=
        le_antisymm (max_le (le_max_left _ _) hfull_sub) hsub_full
      rw [h1]
      congr 1
      -- `(S^2 - dEdge 0 / r) - inf'_k line k r = sup'_k ((S^2 - dEdge 0 / r) - line k r)`!
      refine le_antisymm ?_ ?_
      · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨0, Finset.mem_univ _⟩
          (fun j : Fin (C.n + 1) => (C.curve S i).line j r)
        change (S ^ 2 - C.dEdge S 0 i / r) - Finset.univ.inf' _ _ ≤ _
        rw [hk]
        exact Finset.le_sup' (f := fun j : Fin (C.n + 1) => (S ^ 2 - C.dEdge S 0 i / r) - (C.curve S i).line j r)
          (Finset.mem_univ k)
      · exact Finset.sup'_le _ _ fun k _ => sub_le_sub_left ((C.curve S i).lid_le_line r k) _
    rw [hres_max, href_eq_max]
    -- Compare the two `max 0 (sup' ...)` terms whose entries differ by `|top_k| ≤ topBound`!
    rw [abs_sub_le_iff]
    constructor
    · refine sub_le_iff_le_add'.mpr (max_le ((le_max_left _ _).trans (le_add_of_nonneg_right C.topBound_pos.le)) ?_)
      refine Finset.sup'_le _ _ fun k _ => ?_
      rw [hps_eq k]
      have ht := (abs_le.mp (C.abs_lastTop_le_topBound k i)).1
      have hle := (Finset.le_sup' (f := fun k : Fin (C.n + 1) => ∑ j : Fin (C.n + 1), if j ≤ k then u j else 0)
        (Finset.mem_univ k)).trans (le_max_right 0 _)
      linarith only [ht, hle]
    · refine sub_le_iff_le_add'.mpr (max_le ((le_max_left _ _).trans (le_add_of_nonneg_right C.topBound_pos.le)) ?_)
      refine Finset.sup'_le _ _ fun k _ => ?_
      have ht := (abs_le.mp (C.abs_lastTop_le_topBound k i)).2
      have hle := (Finset.le_sup' (f := fun k : Fin (C.n + 1) => (S ^ 2 - C.dEdge S 0 i / r) - (C.curve S i).line k r)
        (Finset.mem_univ k)).trans (le_max_right 0 _)
      rw [hps_eq k] at hle
      linarith only [ht, hle]
  have htri : |(∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) -
      (C.curve S i).resid r| ≤
      |(∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) - ref| +
      |(C.curve S i).resid r - ref| := by
    have heq : (∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) -
        (C.curve S i).resid r =
        ((∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) - ref) -
        ((C.curve S i).resid r - ref) := by ring
    rw [heq]; exact abs_sub _ _
  exact htri.trans (add_le_add hstep1 hstep2)

/-- Integrability and `logHaar` integral bound for `diff_S = (∑ (pertT - pertQ)) - curve.resid`:
`∫ r, diff_S r ∂logHaar ≤ -∑_j Δ_{ji} / l_{ji} + ε_col` for all sufficiently large `S`! -/
lemma pert_diff_integrable_and_bound (Δ : Fin (C.n + 1) → Fin C.m → ℝ)
    {R₁ F₀ A₀ : ℝ} (hR₁ : 0 ≤ R₁) (hF₀ : R₁ * (C.m : ℝ) / C.r₀ + C.topBound ≤ F₀)
    (hA₀ : 2 * (F₀ + C.topBound + (2 * R₁ * (C.m : ℝ) + ∑ j : Fin (C.n + 1), ∑ i : Fin C.m, |Δ j i|) / C.r₀ + 1) ≤ A₀)
    {ε_col : ℝ} (hε : 0 < ε_col) :
    ∀ᶠ S in atTop, ∀ (i : Fin C.m),
      Integrable (fun r => (∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) -
          (C.curve S i).resid r) logHaar ∧
      (∫ r, ((∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) -
          (C.curve S i).resid r) ∂logHaar) ≤
        (-∑ j : Fin (C.n + 1), Δ j i / C.l j i) + ε_col := by
  have hr₀_pos := C.r₀_pos
  have hA₀_pos : 0 < A₀ := by
    have h1 : 0 ≤ ∑ j : Fin (C.n + 1), ∑ i : Fin C.m, |Δ j i| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 0 ≤ R₁ * (C.m : ℝ) / C.r₀ := by positivity
    have h2 : 0 ≤ F₀ := by linarith [hF₀, h3, C.topBound_pos]
    have h4 : 0 ≤ (2 * R₁ * (C.m : ℝ) + ∑ j : Fin (C.n + 1), ∑ i : Fin C.m, |Δ j i|) / C.r₀ := by positivity
    linarith only [hA₀, h2, h4, C.topBound_pos]
  obtain ⟨K_om, hK_om_nn, hbdd_om⟩ := C.pert_diff_bdd_on_omit Δ hR₁ hF₀ hA₀_pos
  let ΔMax : ℝ := ∑ j : Fin (C.n + 1), ∑ i : Fin C.m, |Δ j i|
  let K_tot : ℝ := K_om + ΔMax / C.r₀ + 1
  have hK_tot_pos : 0 < K_tot := by
    have : 0 ≤ ΔMax := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  let M_om : ℝ := ((C.n + 1 : ℕ) : ℝ) * (2 * A₀) * K_tot
  filter_upwards [C.pert_diff_eq_off_omit Δ hR₁ hF₀ hA₀, hbdd_om,
    eventually_gt_atTop (max (max (2 * C.start + 1) A₀) (M_om / ε_col)),
    eventually_all.mpr fun i => C.eventually_curve_valid i] with S hoff hom hS hcv i
  have hS_A₀ : A₀ < S := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hS
  have hS0 : 0 < S := hA₀_pos.trans hS_A₀
  have hS_eps : M_om / S < ε_col := by
    have h1 : M_om / ε_col < S := (le_max_right _ _).trans_lt hS
    exact (div_lt_iff₀ hS0).mpr (by have := (div_lt_iff₀ hε).mp h1; linarith)
  let diff (r : ℝ) : ℝ :=
    (∑ j : Fin (C.n + 1), (C.pertT Δ R₁ F₀ A₀ S j i r - C.pertQ R₁ F₀ A₀ S j i r)) - (C.curve S i).resid r
  let g_main (r : ℝ) : ℝ := -∑ j : Fin (C.n + 1), if C.l j i < r then Δ j i / r else 0
  have hmeas_diff : Measurable diff := by
    refine (Finset.measurable_sum _ fun j _ => ?_).sub (hcv i).radial_resid.measurable
    have hmp : Measurable (C.pertP R₁ F₀ S j i) :=
      Measurable.ite measurableSet_Iio measurable_const (measurable_const.add (measurable_const.div measurable_id'))
    have hmq : Measurable (C.pertQ R₁ F₀ A₀ S j i) :=
      Measurable.ite (C.measurableSet_extraSet S A₀ j i) measurable_const hmp
    have hmpp : Measurable (C.pertPPrev R₁ F₀ S j i) := by
      cases j using Fin.cases with
      | zero => exact measurable_const
      | succ j' => exact measurable_const.add (measurable_const.div measurable_id')
    have hmt : Measurable (C.pertT Δ R₁ F₀ A₀ S j i) :=
      Measurable.ite measurableSet_Iio measurable_const (hmq.max (hmpp.sub (measurable_const.div measurable_id')))
    exact hmt.sub hmq
  have hg_int : Integrable g_main logHaar := by
    refine Integrable.neg (integrable_finsetSum _ fun j _ => ?_)
    have h1 : IntegrableOn (fun r => Δ j i * r⁻¹) (Set.Ioi (C.l j i)) logHaar :=
      (Profile.logHaar_integrableOn_Ioi_inv (C.l_pos_all j i)).const_mul (Δ j i)
    have h2 : Integrable ((Set.Ioi (C.l j i)).indicator (fun r => Δ j i * r⁻¹)) logHaar :=
      (integrable_indicator_iff measurableSet_Ioi).mpr h1
    refine h2.congr (.of_forall fun r => ?_)
    simp only [Set.indicator, Set.mem_Ioi, div_eq_mul_inv]
  have hg_val : ∫ r, g_main r ∂logHaar = -∑ j : Fin (C.n + 1), Δ j i / C.l j i := by
    dsimp only [g_main]
    rw [integral_neg, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq : (fun r => if C.l j i < r then Δ j i / r else 0) =
          (Set.Ioi (C.l j i)).indicator (fun r => Δ j i * r⁻¹) := by
        funext r; simp only [Set.indicator, Set.mem_Ioi, div_eq_mul_inv]
      rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
        Profile.logHaar_integral_Ioi_inv (C.l_pos_all j i), div_eq_mul_inv]
    · intro j _
      have h1 : IntegrableOn (fun r => Δ j i * r⁻¹) (Set.Ioi (C.l j i)) logHaar :=
        (Profile.logHaar_integrableOn_Ioi_inv (C.l_pos_all j i)).const_mul (Δ j i)
      refine ((integrable_indicator_iff measurableSet_Ioi).mpr h1).congr (.of_forall fun r => ?_)
      simp only [Set.indicator, Set.mem_Ioi, div_eq_mul_inv]
  -- Measure bound on `omitSet`: `logHaar.real (omitSet S A₀ i) ≤ (n+1) * (2 * A₀ / S)`!
  have hom_fin : logHaar (C.omitSet S A₀ i) ≤ ENNReal.ofReal (((C.n + 1 : ℕ) : ℝ) * (2 * A₀ / S)) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have hterm (k : Fin (C.n + 1)) :
        logHaar (Set.Icc (C.l k i / (1 + A₀ / S)) (C.l k i * (1 + A₀ / S))) ≤
          ENNReal.ofReal (2 * A₀ / S) := by
      have ha : 0 < C.l k i / (1 + A₀ / S) := div_pos (C.l_pos_all k i) (by positivity)
      have hb : 0 < C.l k i * (1 + A₀ / S) := mul_pos (C.l_pos_all k i) (by positivity)
      rw [Profile.logHaar_Icc ha hb]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.log_div hb.ne' ha.ne']
      have hratio : C.l k i * (1 + A₀ / S) / (C.l k i / (1 + A₀ / S)) = (1 + A₀ / S) ^ 2 := by
        field_simp [(C.l_pos_all k i).ne']
      rw [hratio, Real.log_pow]
      have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + A₀ / S by positivity)
      have hmul2 : 2 * (A₀ / S) = 2 * A₀ / S := by ring
      push_cast; linarith only [hlog, hmul2]
    refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hom_ne_top : logHaar (C.omitSet S A₀ i) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hom_fin
  have hom_real : logHaar.real (C.omitSet S A₀ i) ≤ ((C.n + 1 : ℕ) : ℝ) * (2 * A₀ / S) := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hom_fin).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  -- Pointwise bound `|diff r - g_main r| ≤ K_tot * 1_{omitSet} r` for all `r > 0`!
  have hdiff_sub_bd : ∀ r, 0 < r → |diff r - g_main r| ≤ (C.omitSet S A₀ i).indicator (fun _ => K_tot) r := by
    intro r hr
    by_cases hm : r ∈ C.omitSet S A₀ i
    · rw [Set.indicator_of_mem hm]
      have h1 := hom i r hr hm
      have hr₀ : C.r₀ ≤ r := by
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hm
        have h2 : 1 + A₀ / S ≤ 2 := by linarith [(div_lt_one hS0).mpr hS_A₀]
        exact (by linarith [C.two_mul_r₀_le k i] : C.r₀ ≤ C.l k i / 2).trans
          ((div_le_div_of_nonneg_left (C.l_pos_all k i).le (by positivity) h2).trans hk.1)
      have h2 : |g_main r| ≤ ΔMax / C.r₀ := by
        dsimp only [g_main]
        rw [abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsum_le : ∑ j : Fin (C.n + 1), |if C.l j i < r then Δ j i / r else 0| ≤
            ∑ j : Fin (C.n + 1), |Δ j i| / C.r₀ := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · rw [abs_div, abs_of_pos hr]
            exact div_le_div_of_nonneg_left (abs_nonneg _) C.r₀_pos hr₀
          · rw [abs_zero]; positivity
        refine hsum_le.trans ?_
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ C.r₀_pos.le
        exact Finset.sum_le_sum fun j _ =>
          Finset.single_le_sum (f := fun k : Fin C.m => |Δ j k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      exact (abs_sub _ _).trans (by dsimp only [K_tot]; linarith only [h1, h2])
    · rw [Set.indicator_of_notMem hm]
      dsimp only [diff, g_main]
      rw [hoff i r hr hm, sub_self, abs_zero]
  have hsub_int : Integrable (fun r => diff r - g_main r) logHaar := by
    have hind_int : Integrable ((C.omitSet S A₀ i).indicator (fun _ => K_tot)) logHaar :=
      (integrable_indicator_iff (C.measurableSet_omitSet S A₀ i)).mpr
        (integrableOn_const (hs := hom_ne_top))
    refine hind_int.mono' (hmeas_diff.aestronglyMeasurable.sub hg_int.aestronglyMeasurable) ?_
    filter_upwards [logHaar_ae_pos] with r hr
    rw [Real.norm_eq_abs]
    exact hdiff_sub_bd r hr
  have hdiff_int : Integrable diff logHaar := by
    have heq : diff = fun r => (diff r - g_main r) + g_main r := by funext r; ring
    rw [heq]; exact hsub_int.add hg_int
  refine ⟨hdiff_int, ?_⟩
  have hind_int : Integrable ((C.omitSet S A₀ i).indicator (fun _ => K_tot)) logHaar :=
    (integrable_indicator_iff (C.measurableSet_omitSet S A₀ i)).mpr
      (integrableOn_const (hs := hom_ne_top))
  have hint_sub : ∫ r, (diff r - g_main r) ∂logHaar ≤ M_om / S := by
    calc ∫ r, (diff r - g_main r) ∂logHaar
        ≤ ∫ r, (C.omitSet S A₀ i).indicator (fun _ => K_tot) r ∂logHaar := by
          refine integral_mono_ae hsub_int hind_int ?_
          filter_upwards [logHaar_ae_pos] with r hr
          exact (le_abs_self _).trans (hdiff_sub_bd r hr)
      _ = logHaar.real (C.omitSet S A₀ i) * K_tot := by
          rw [integral_indicator (C.measurableSet_omitSet S A₀ i), setIntegral_const, smul_eq_mul]
      _ ≤ (((C.n + 1 : ℕ) : ℝ) * (2 * A₀ / S)) * K_tot :=
          mul_le_mul_of_nonneg_right hom_real hK_tot_pos.le
      _ = M_om / S := by dsimp only [M_om]; ring
  rw [integral_sub hdiff_int hg_int, hg_val] at hint_sub
  linarith only [hint_sub, hS_eps]

/-- Eventual algebraic score inequalities for `lem_A3` on a single cascade. -/
lemma pert_alg_eventually (Δ : Fin (C.n + 1) → Fin C.m → ℝ)
    {R₁ F₀ A₀ c_err C_err : ℝ} (hR₁ : 0 < R₁) (hc_err : 0 < c_err) :
    ∀ᶠ S in atTop,
      (F₀ + C.topBound ≤ (C.start - (C.n : ℝ)) * S) ∧
      (2 * C.start + 1 < S) ∧
      (A₀ < S) ∧
      (∀ j i, 0 < C.pertD Δ S j i) ∧
      (∀ (j : Fin C.n) (i i' : Fin C.m),
        0 < max (C.pertD Δ S j.succ i) (C.pertD Δ S j.succ i') - R₁) ∧
      (∀ (j : Fin C.n) (i i' : Fin C.m),
        C.l j.succ i' < C.l j.succ i →
        C.pertD Δ S j.succ i' + R₁ * (C.m : ℝ) + R₁ ≤ C.pertD Δ S j.succ i) ∧
      (∀ (j : Fin C.n) (i : Fin C.m),
        2 * C.topBound ≤ (c_err * S - C_err - 1) / C.l j.succ i) ∧
      (∀ i : Fin C.m, S ^ 2 * C.r₀ < C.pertD Δ S 0 i) := by
  have h1 : ∀ᶠ S in atTop, F₀ + C.topBound ≤ (C.start - (C.n : ℝ)) * S := by
    have hgap : 0 < C.start - (C.n : ℝ) := sub_pos.mpr C.start_gt
    filter_upwards [eventually_ge_atTop ((F₀ + C.topBound) / (C.start - (C.n : ℝ)))] with S hS
    have := (div_le_iff₀ hgap).mp hS; linarith
  have h2 := eventually_gt_atTop (2 * C.start + 1)
  have h3 := eventually_gt_atTop A₀
  have h4 : ∀ᶠ S in atTop, ∀ j i, R₁ < C.pertD Δ S j i := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    filter_upwards [eventually_gt_atTop (max (C.start + 1)
        ((R₁ + |Δ j i| + 1) / C.l j i))] with S hS
    have hSst : C.start + 1 < S := (le_max_left _ _).trans_lt hS
    have hS0 : 0 < S := by linarith [C.start_gt, Nat.cast_nonneg (α := ℝ) C.n]
    have hSl : R₁ + |Δ j i| + 1 < S * C.l j i :=
      (div_lt_iff₀ (C.l_pos_all j i)).mp ((le_max_right _ _).trans_lt hS)
    have hd_ge : S * C.l j i ≤ C.dEdge S j i := by
      unfold dEdge
      split_ifs with hj
      · have h0 : j = 0 := Fin.ext hj; subst h0
        exact mul_le_mul_of_nonneg_right (by nlinarith) (C.l_pos i).le
      · exact le_rfl
    have hΔ : -|Δ j i| ≤ Δ j i := neg_abs_le (Δ j i)
    unfold pertD; linarith only [hSl, hd_ge, hΔ]
  have h5 : ∀ᶠ S in atTop, ∀ (j : Fin C.n) (i i' : Fin C.m),
      C.l j.succ i' < C.l j.succ i →
      C.pertD Δ S j.succ i' + R₁ * (C.m : ℝ) + R₁ ≤ C.pertD Δ S j.succ i := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun i' => ?_
    by_cases hlt : C.l j.succ i' < C.l j.succ i
    · have hgap : 0 < C.l j.succ i - C.l j.succ i' := sub_pos.mpr hlt
      filter_upwards [eventually_ge_atTop ((R₁ * (C.m : ℝ) + R₁ + |Δ j.succ i'| + |Δ j.succ i|) /
          (C.l j.succ i - C.l j.succ i'))] with S hS _
      have h1 := (div_le_iff₀ hgap).mp hS
      unfold pertD dEdge
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      have hΔ1 : Δ j.succ i' ≤ |Δ j.succ i'| := le_abs_self (Δ j.succ i')
      have hΔ2 : -|Δ j.succ i| ≤ Δ j.succ i := neg_abs_le (Δ j.succ i)
      linarith only [h1, hΔ1, hΔ2]
    · exact .of_forall fun _ h => (hlt h).elim
  have h6 : ∀ᶠ S in atTop, ∀ (j : Fin C.n) (i : Fin C.m),
      2 * C.topBound ≤ (c_err * S - C_err - 1) / C.l j.succ i := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop ((2 * C.topBound * C.l j.succ i + C_err + 1) / c_err)] with S hS
    have h1 := (div_le_iff₀ hc_err).mp hS
    rw [le_div_iff₀ (C.l_pos_all j.succ i)]
    linarith only [h1]
  have h7 : ∀ᶠ S in atTop, ∀ i : Fin C.m, S ^ 2 * C.r₀ < C.pertD Δ S 0 i := by
    refine eventually_all.mpr fun i => ?_
    have hgap : 0 < C.l 0 i - C.r₀ := sub_pos.mpr (C.r₀_lt_l 0 i)
    filter_upwards [eventually_gt_atTop (max (C.start + 1)
        ((C.start * C.l 0 i + |Δ 0 i| + 1) / (C.l 0 i - C.r₀)))] with S hS
    have hSst : C.start + 1 < S := (le_max_left _ _).trans_lt hS
    have hS1 : 1 < S := by linarith [C.start_gt, Nat.cast_nonneg (α := ℝ) C.n]
    have h1 := (div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hS)
    have h3 : |Δ 0 i| + 1 < S * (C.l 0 i - C.r₀) - C.start * C.l 0 i := by linarith only [h1]
    have h4 : |Δ 0 i| + 1 < S * (S * (C.l 0 i - C.r₀) - C.start * C.l 0 i) := by
      have : 0 < |Δ 0 i| + 1 := by positivity
      nlinarith [h3, hS1]
    have hΔ : -|Δ 0 i| ≤ Δ 0 i := neg_abs_le (Δ 0 i)
    unfold pertD dEdge
    simp only [Fin.val_zero, ↓reduceIte]
    linarith only [h4, hΔ]
  filter_upwards [h1, h2, h3, h4, h5, h6, h7] with S h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, fun j i => hR₁.trans (h4 j i),
    fun j i i' => sub_pos.mpr ((h4 j.succ i).trans_le (le_max_left _ _)), h5, h6, h7⟩

end CascadeSpec

namespace CascadeFamily

variable {K X J D C : Type} [Field K] [NumberField K] {A : Env X} {N_ord : ℕ}
  (F : CascadeFamily K A J D N_ord C)

section PerturbedSensor

variable [Fintype J] [Fintype D] [Fintype C]

/-- Backward recursion for the perturbed cascade (`r` steps up from the tail `n`, i.e., node `j = n - r`):
`z_n = w_n`, `z_j = a_j + P_{j+1} a_j + Q_{j+1} aConj_j + M_{j+1} z_{j+1}`. -/
def pertZRev {E : Type} [CommRing E] (eK : 𝓞 K →+* E) (b : ℝ) (eSeed eSeedInv : Seed b → E)
    (conjK : 𝓞 K →+* 𝓞 K) (c : C)
    (Mmat Pmat Qmat : Fin (F.casc c).n → Matrix (Fin (F.casc c).m) (Fin (F.casc c).m) E) :
    (r : ℕ) → r ≤ (F.casc c).n → F.Assign b → Fin (F.casc c).m → E
  | 0, _, x, i => eSeed (x.2.2 ⟨c, Fin.last (F.casc c).n, i⟩)
  | r + 1, hr, x, i =>
    let j : Fin (F.casc c).n := ⟨(F.casc c).n - (r + 1), by omega⟩
    let a (k : Fin (F.casc c).m) : E :=
      eK ((F.casc c).x j k (x.1 ((F.casc c).page j))) + eSeed (x.2.2 ⟨c, j.castSucc, k⟩)
    let aConj (k : Fin (F.casc c).m) : E :=
      eK (conjK ((F.casc c).x j k (x.1 ((F.casc c).page j)))) + eSeedInv (x.2.2 ⟨c, j.castSucc, k⟩)
    a i + (∑ k : Fin (F.casc c).m, Pmat j i k * a k) +
      (∑ k : Fin (F.casc c).m, Qmat j i k * aConj k) +
      (∑ k : Fin (F.casc c).m, Mmat j i k * pertZRev eK b eSeed eSeedInv conjK c Mmat Pmat Qmat r
        (Nat.le_of_succ_le hr) x k)

/-- Perturbed cascade output at `H = S^2` for column `i`: `V0_i * z_{0i}`. -/
def pertSignal {E : Type} [CommRing E] (eK : 𝓞 K →+* E) (b : ℝ) (eSeed eSeedInv : Seed b → E)
    (conjK : 𝓞 K →+* 𝓞 K) (c : C)
    (V0 : Fin (F.casc c).m → E)
    (Mmat Pmat Qmat : Fin (F.casc c).n → Matrix (Fin (F.casc c).m) (Fin (F.casc c).m) E)
    (i : Fin (F.casc c).m) (x : F.Assign b) : E :=
  V0 i * F.pertZRev eK b eSeed eSeedInv conjK c Mmat Pmat Qmat (F.casc c).n le_rfl x i

/-- Raw cost of the combined perturbed cascade + ordinary power sensor at `up (S^2)`. -/
def pertRaw [Finite X] [Nonempty X] {F_alg : Type} [Field F_alg] [CharZero F_alg]
    [IsAlgClosed F_alg] {v : FinPlace K} {κ : ℝ} (S : ℝ)
    (L : ScaledModel v κ) (b : L.I → ℝ) (e : K →+* F_alg) (σ : F_alg →+* L.B)
    (conjK : 𝓞 K →+* 𝓞 K)
    (z_ord : L.I → ∀ i : D, F.ordMux.Term i → L.B)
    (V0 : L.I → ∀ c : C, Fin (F.casc c).m → L.B)
    (Mmat Pmat Qmat : L.I → ∀ c : C, Fin (F.casc c).n →
      Matrix (Fin (F.casc c).m) (Fin (F.casc c).m) L.B) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k =>
    (Body.view (L.lab k).lab (F.combTap S (b k)).view +
      (∑ i : D, (Leg.power (L.lab k).lab (fun x : F.Assign (b k) =>
        (F.ordMux.rig e 1 S true (b k)).signal σ (z_ord k) i (x.1, x.2.1))).atSite (up (S ^ 2))) +
      (∑ c : C, ∑ i : Fin (F.casc c).m, (Leg.power (L.lab k).lab (fun x : F.Assign (b k) =>
        F.pertSignal ((σ.comp e).comp (algebraMap (𝓞 K) K)) (b k)
          (fun s => σ (Seed.value F_alg s)) (fun s => σ (Seed.value F_alg s)⁻¹)
          conjK c (V0 k c) (Mmat k c) (Pmat k c) (Qmat k c) i x)).atSite (up (S ^ 2)))).cost
        (F.env (b k))

set_option maxHeartbeats 3200000 in
/-- **Lemma `lem:A3`** (`§5.3`): Upper bound for a perturbed cascade + ordinary power sensor.
Subtracted by the nominal baseline `combBaseline`, the cost is bounded above by
`combCost L δ_ord - ordMux.correction v κ β_ord - ∑_{c,j,i} ω_c Δ_{cji} / l_{cji} + ε`
for all sufficiently large `S`, uniformly over all `L : ScaledModel v κ` and perturbation matrices
satisfying the diagonal, off-diagonal, and error score bounds. -/
theorem lem_A3 [Costs] [Bose] [Profiles] [Finite X] [Nonempty X]
    (v : FinPlace K) (κ : ℝ) (δ_ord : D → ℝ) (β_ord : D → Fin (N_ord + 1) → ℝ)
    (Δ : ∀ c : C, Fin ((F.casc c).n + 1) → Fin (F.casc c).m → ℝ)
    {R₀ c_err C_err : ℝ} (hR₀ : 0 ≤ R₀) (hc_err : 0 < c_err) (hC_err : 0 ≤ C_err)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S in atTop, ∀ (L : ScaledModel v κ) (b : L.I → ℝ), (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ {F_alg : Type} [Field F_alg] [CharZero F_alg] [IsAlgClosed F_alg]
        (e : K →+* F_alg) (σ : F_alg →+* L.B), σ.comp e = L.emb →
        ∀ (conjK : 𝓞 K →+* 𝓞 K)
          (z_ord : L.I → ∀ i : D, F.ordMux.Term i → L.B)
          (V0 : L.I → ∀ c : C, Fin (F.casc c).m → L.B)
          (Mmat Pmat Qmat : L.I → ∀ c : C, Fin (F.casc c).n →
            Matrix (Fin (F.casc c).m) (Fin (F.casc c).m) L.B),
          (∀ k i t, (L.lab k).av (z_ord k i t) =
            Real.exp (-(F.ordMux.score 1 S δ_ord β_ord i t / L.b k))) →
          (∀ k c i, (L.lab k).av (V0 k c i) =
            Real.exp (-((F.casc c).pertD (Δ c) S 0 i / L.b k))) →
          (∀ k c j i, (L.lab k).av (Mmat k c j i i) =
            Real.exp (-((F.casc c).pertD (Δ c) S j.succ i / L.b k))) →
          (∀ k c j i i', i ≠ i' → (L.lab k).av (Mmat k c j i i') ≤
            Real.exp (-((max ((F.casc c).pertD (Δ c) S j.succ i)
              ((F.casc c).pertD (Δ c) S j.succ i') - R₀) / L.b k))) →
          (∀ k c j i i', (L.lab k).av (Pmat k c j i i') ≤
            Real.exp (-((c_err * S - C_err) / L.b k))) →
          (∀ k c j i i', (L.lab k).av (Qmat k c j i i') ≤
            Real.exp (-((c_err * S - C_err) / L.b k))) →
          F.pertRaw S L b e σ conjK z_ord V0 Mmat Pmat Qmat - F.combBaseline S L b -
            const L.u (F.combCost L δ_ord - F.ordMux.correction v κ β_ord -
              ∑ c : C, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
                (F.casc c).sec.mass * Δ c j i / (F.casc c).l j i) ≤
            const L.u ε := by
  let S_ord : F.ordMux.Schedule v κ := ⟨1, one_pos, δ_ord, β_ord⟩
  -- Choose fixed `R₁`, `F₀ c`, `A₀ c` independent of `S` and `L`!
  let R₁ : ℝ := R₀ + 1
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; linarith
  let F₀ (c : C) : ℝ := R₁ * ((F.casc c).m : ℝ) / (F.casc c).r₀ + (F.casc c).topBound + 1
  have hF₀ (c : C) : R₁ * ((F.casc c).m : ℝ) / (F.casc c).r₀ + (F.casc c).topBound ≤ F₀ c := by
    dsimp only [F₀]; linarith
  let ΔMax (c : C) : ℝ := ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m, |Δ c j i|
  let A₀ (c : C) : ℝ :=
    2 * (F₀ c + (F.casc c).topBound + (2 * R₁ * ((F.casc c).m : ℝ) + ΔMax c) / (F.casc c).r₀ + 1)
  have hA₀_pos (c : C) : 0 < A₀ c := by
    have hr₀_pos := (F.casc c).r₀_pos
    have h1 : 0 ≤ ΔMax c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ R₁ * ((F.casc c).m : ℝ) / (F.casc c).r₀ := by positivity
    have h3 := (F.casc c).topBound_pos
    dsimp only [A₀, F₀]; positivity
  -- Positive per-column error budget so `∑ c, ∑ i, sec.mass * ε_col ≤ ε / 4`!
  let M_mass : ℝ := 1 + ∑ c : C, ((F.casc c).m : ℝ) * (F.casc c).sec.mass
  have hM_mass_pos : 0 < M_mass := by
    have : 0 ≤ ∑ c : C, ((F.casc c).m : ℝ) * (F.casc c).sec.mass :=
      Finset.sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
    dsimp only [M_mass]; linarith
  let ε_col : ℝ := ε / (4 * M_mass)
  have hε_col_pos : 0 < ε_col := by positivity
  -- Collect all eventual `S` thresholds!
  have hord_err : ∀ᶠ S in atTop, S_ord.error S false ≤ ε / 4 :=
    (ordSched_tends_error S_ord false).eventually (ge_mem_nhds (by positivity))
  have hcasc_int : ∀ᶠ S in atTop, ∀ (c : C) (i : Fin (F.casc c).m),
      Integrable (fun r => (∑ j : Fin ((F.casc c).n + 1),
          ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S j i r -
            (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S j i r)) -
          ((F.casc c).curve S i).resid r) logHaar ∧
      (∫ r, ((∑ j : Fin ((F.casc c).n + 1),
          ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S j i r -
            (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S j i r)) -
          ((F.casc c).curve S i).resid r) ∂logHaar) ≤
        (-∑ j : Fin ((F.casc c).n + 1), Δ c j i / (F.casc c).l j i) + ε_col :=
    eventually_all.mpr fun c =>
      (F.casc c).pert_diff_integrable_and_bound (Δ c) hR₁_pos.le (hF₀ c) le_rfl hε_col_pos
  have hcasc_cur : ∀ᶠ S in atTop, ∀ (c : C) (i : Fin (F.casc c).m), ((F.casc c).curve S i).Valid :=
    eventually_all.mpr fun c => eventually_all.mpr fun i => (F.casc c).eventually_curve_valid i
  -- Algebraic / positivity thresholds on `S` for all cascades `c`!
  have hcasc_alg : ∀ᶠ S in atTop,
      (0 < c_err * S - C_err - 1) ∧
      ∀ c : C,
        (F₀ c + (F.casc c).topBound ≤ ((F.casc c).start - ((F.casc c).n : ℝ)) * S) ∧
        (2 * (F.casc c).start + 1 < S) ∧
        (A₀ c < S) ∧
        (∀ j i, 0 < (F.casc c).pertD (Δ c) S j i) ∧
        (∀ (j : Fin (F.casc c).n) (i i' : Fin (F.casc c).m),
          0 < max ((F.casc c).pertD (Δ c) S j.succ i) ((F.casc c).pertD (Δ c) S j.succ i') - R₁) ∧
        (∀ (j : Fin (F.casc c).n) (i i' : Fin (F.casc c).m),
          (F.casc c).l j.succ i' < (F.casc c).l j.succ i →
          (F.casc c).pertD (Δ c) S j.succ i' + R₁ * ((F.casc c).m : ℝ) + R₁ ≤
            (F.casc c).pertD (Δ c) S j.succ i) ∧
        (∀ (j : Fin (F.casc c).n) (i : Fin (F.casc c).m),
          2 * (F.casc c).topBound ≤ (c_err * S - C_err - 1) / (F.casc c).l j.succ i) ∧
        (∀ i : Fin (F.casc c).m,
          S ^ 2 * (F.casc c).r₀ < (F.casc c).pertD (Δ c) S 0 i) := by
    have herr_ev : ∀ᶠ S in atTop, 0 < c_err * S - C_err - 1 := by
      filter_upwards [eventually_gt_atTop ((C_err + 1) / c_err)] with S hS
      have := (div_lt_iff₀ hc_err).mp hS; linarith
    filter_upwards [herr_ev, eventually_all.mpr fun c =>
      (F.casc c).pert_alg_eventually (Δ c) (F₀ := F₀ c) (A₀ := A₀ c) (C_err := C_err) hR₁_pos hc_err] with S he hc
    exact ⟨he, hc⟩
  filter_upwards [ordSched_eventually_ok S_ord, hord_err, hcasc_int, hcasc_cur, hcasc_alg,
    Metric.tendsto_nhds.mp (ordSched_tends_adjustment S_ord) (ε / 2) (half_pos hε)]
    with S hord_ok hord_e hc_int hc_cur ⟨herr_pos, hc_alg⟩ hadj
  intro L b hb F_alg _ _ _ e σ heσ conjK z_ord V0 Mmat Pmat Qmat hz_ord hV0 hM_diag hM_off hP hQ
  let R_ord : S_ord.Run S L :=
    { ok := hord_ok, live := true, b, scale := hb, F := F_alg, e, σ, emb := heσ,
      z := z_ord, av := hz_ord }
  have hrb_eq (s : J) : S_ord.raiseBy S s = F.off s * S := by
    simp [Mux.Schedule.raiseBy, S_ord, off]
  have hbare_eq (s : J) : R_ord.bare s = (F.tap s).read L.series A := by
    simp [Mux.Schedule.Run.bare, R_ord, tap]
  have hS0 : 0 < S := hord_ok.t_pos
  -- Environments & seed/page spaces (identical to `lem_A2`)
  let pageEnv : L.ι → Env (J → X) := fun _ => Env.pi (fun _ => A)
  let ordSeedEnv (j : L.ι) : Env (F.ordMux.Noise → Seed (b j.1)) :=
    Env.pi (fun u => Env.atom u.2.2.val (Seed (b j.1)))
  let cascSeedEnv (j : L.ι) : Env (F.CascNoise → Seed (b j.1)) :=
    Env.pi (fun u => Env.atom (F.casc u.1).sec (Seed (b j.1)))
  let noiseEnv (j : L.ι) : Env ((F.ordMux.Noise → Seed (b j.1)) × (F.CascNoise → Seed (b j.1))) :=
    (ordSeedEnv j).prod (cascSeedEnv j)
  let fullEnv (j : L.ι) : Env (F.Assign (b j.1)) := (pageEnv j).prod (noiseEnv j)
  let cascNoise (j : L.ι) (s : Seed (b j.1)) : L.R j := L.red j (σ (Seed.value F_alg s))
  let cascNoiseInv (j : L.ι) (s : Seed (b j.1)) : L.R j := L.red j (σ (Seed.value F_alg s)⁻¹)
  have hcascNoise_typed (u : F.CascNoise) :
      ∀ᶠ j in L.U, (Env.atom (F.casc u.1).sec (Seed (b j.1))).Typed (F.casc u.1).sec (cascNoise j) :=
    .of_forall fun _ => Env.typed_atom
  have hcascNoiseInv_typed (u : F.CascNoise) :
      ∀ᶠ j in L.U, (Env.atom (F.casc u.1).sec (Seed (b j.1))).Typed (F.casc u.1).sec (cascNoiseInv j) :=
    .of_forall fun _ => Env.typed_atom
  have hsig_typed (c : C) (t : Fin (F.casc c).n) (i : Fin (F.casc c).m) :
      ∀ᶠ j in L.U, A.Typed (F.casc c).sec (fun x => L.glob j ((F.casc c).x t i x)) :=
    .of_forall fun j x y h => congrArg (L.glob j) ((F.casc c).x_typed t i h)
  have hsigConj_typed (c : C) (t : Fin (F.casc c).n) (i : Fin (F.casc c).m) :
      ∀ᶠ j in L.U, A.Typed (F.casc c).sec (fun x => L.glob j (conjK ((F.casc c).x t i x))) :=
    .of_forall fun j x y h => congrArg (fun z => L.glob j (conjK z)) ((F.casc c).x_typed t i h)
  -- Reduced perturbed cascade `pertZRed` & lifted `pertZLift`
  let pertZRed (c : C) (r : ℕ) (hr : r ≤ (F.casc c).n) (j : L.ι) (x : F.Assign (b j.1))
      (i : Fin (F.casc c).m) : L.R j :=
    F.pertZRev (L.glob j) (b j.1) (cascNoise j) (cascNoiseInv j)
      conjK c
      (fun t a b' => L.red j (Mmat j.1 c t a b'))
      (fun t a b' => L.red j (Pmat j.1 c t a b'))
      (fun t a b' => L.red j (Qmat j.1 c t a b')) r hr x i
  let pertZLift (c : C) (r : ℕ) (hr : r ≤ (F.casc c).n) (j : L.ι) (x : F.Assign (b j.1))
      (i : Fin (F.casc c).m) : L.B :=
    F.pertZRev ((σ.comp e).comp (algebraMap (𝓞 K) K)) (b j.1)
      (fun s => σ (Seed.value F_alg s)) (fun s => σ (Seed.value F_alg s)⁻¹)
      conjK c (Mmat j.1 c) (Pmat j.1 c) (Qmat j.1 c) r hr x i
  have hpertZLift_typed (c : C) (r : ℕ) (hr : r ≤ (F.casc c).n) (j : L.ι) (i : Fin (F.casc c).m) :
      (fullEnv j).Typed (F.casc c).sec (fun x => pertZLift c r hr j x i) := by
    induction r generalizing i with
    | zero =>
      intro x y h
      exact congrArg (fun s => σ (Seed.value F_alg s)) (h.2.2 ⟨c, Fin.last (F.casc c).n, i⟩ le_rfl)
    | succ r ih =>
      intro x y h
      dsimp only [pertZLift, pertZRev]
      let t : Fin (F.casc c).n := ⟨(F.casc c).n - (r + 1), by omega⟩
      have ha (k : Fin (F.casc c).m) :
          (σ.comp e) ((F.casc c).x t k (x.1 ((F.casc c).page t))) + σ (Seed.value F_alg (x.2.2 ⟨c, t.castSucc, k⟩)) =
          (σ.comp e) ((F.casc c).x t k (y.1 ((F.casc c).page t))) + σ (Seed.value F_alg (y.2.2 ⟨c, t.castSucc, k⟩)) :=
        congrArg₂ (· + ·)
          (congrArg (fun z : 𝓞 K => (σ.comp e) (z : K)) ((F.casc c).x_typed t k (h.1 _)))
          (congrArg (fun s => σ (Seed.value F_alg s)) (h.2.2 ⟨c, t.castSucc, k⟩ le_rfl))
      have haC (k : Fin (F.casc c).m) :
          (σ.comp e) (conjK ((F.casc c).x t k (x.1 ((F.casc c).page t)))) +
            σ (Seed.value F_alg (x.2.2 ⟨c, t.castSucc, k⟩))⁻¹ =
          (σ.comp e) (conjK ((F.casc c).x t k (y.1 ((F.casc c).page t)))) +
            σ (Seed.value F_alg (y.2.2 ⟨c, t.castSucc, k⟩))⁻¹ :=
        congrArg₂ (· + ·)
          (congrArg (fun z : 𝓞 K => (σ.comp e) (conjK z : K)) ((F.casc c).x_typed t k (h.1 _)))
          (congrArg (fun s => σ (Seed.value F_alg s)⁻¹) (h.2.2 ⟨c, t.castSucc, k⟩ le_rfl))
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (ha i)
        (Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (ha k)))
        (Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (haC k)))
        (Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (ih (Nat.le_of_succ_le hr) k h))
  -- All matrix entries lie in `(L.lab m).O` since their scores are strictly positive!
  have hM_O (c : C) (t : Fin (F.casc c).n) (a b' : Fin (F.casc c).m) (m : L.I) :
      Mmat m c t a b' ∈ (L.lab m).O := by
    refine (L.lab m).mem_O_of_lt ?_
    by_cases hab : a = b'
    · subst hab
      rw [hM_diag, Real.exp_lt_one_iff, neg_neg_iff_pos]
      exact div_pos ((hc_alg c).2.2.2.1 t.succ a) (L.b_pos m)
    · refine (hM_off m c t a b' hab).trans_lt ?_
      rw [Real.exp_lt_one_iff, neg_neg_iff_pos]
      refine div_pos ?_ (L.b_pos m)
      have := (hc_alg c).2.2.2.2.1 t a b'
      dsimp only [R₁] at this; linarith
  have hP_O (c : C) (t : Fin (F.casc c).n) (a b' : Fin (F.casc c).m) (m : L.I) :
      Pmat m c t a b' ∈ (L.lab m).O :=
    (L.lab m).mem_O_of_lt ((hP m c t a b').trans_lt (by
      rw [Real.exp_lt_one_iff, neg_neg_iff_pos]; exact div_pos (by linarith) (L.b_pos m)))
  have hQ_O (c : C) (t : Fin (F.casc c).n) (a b' : Fin (F.casc c).m) (m : L.I) :
      Qmat m c t a b' ∈ (L.lab m).O :=
    (L.lab m).mem_O_of_lt ((hQ m c t a b').trans_lt (by
      rw [Real.exp_lt_one_iff, neg_neg_iff_pos]; exact div_pos (by linarith) (L.b_pos m)))
  -- Lift lemma: `pertZLift ∈ S` and reduces homomorphically to `pertZRed`!
  have hpertZ_lift (c : C) : ∀ (r : ℕ) (hr : r ≤ (F.casc c).n),
      ∀ᶠ (j : L.ι) in L.U, ∀ (x : F.Assign (b j.1)) (i : Fin (F.casc c).m),
        pertZLift c r hr j x i ∈ (L.lab j.1).S j.2 ∧
        L.red j (pertZLift c r hr j x i) = pertZRed c r hr j x i := by
    have hseed : ∀ᶠ (j : L.ι) in L.U, ∀ s : Seed (b j.1),
        σ (Seed.value F_alg s) ∈ (L.lab j.1).S j.2 ∧
        σ (Seed.value F_alg s)⁻¹ ∈ (L.lab j.1).S j.2 := by
      rw [L.eventually_iff]
      exact .of_forall fun m => eventually_all.mpr fun (s : Seed (b m)) =>
        ((L.lab m).eventually_mem_S ((L.lab m).mem_O_of_isIntegral
          ((Seed.value_integral F_alg s).map σ.toIntAlgHom))).and
        ((L.lab m).eventually_mem_S ((L.lab m).mem_O_of_isIntegral
          ((seed_value_inv_integral s).map σ.toIntAlgHom)))
    have hmat : ∀ᶠ (j : L.ι) in L.U,
        ∀ (t : Fin (F.casc c).n) (a b' : Fin (F.casc c).m),
          Mmat j.1 c t a b' ∈ (L.lab j.1).S j.2 ∧
          Pmat j.1 c t a b' ∈ (L.lab j.1).S j.2 ∧
          Qmat j.1 c t a b' ∈ (L.lab j.1).S j.2 := by
      rw [L.eventually_iff]
      exact .of_forall fun m => eventually_all.mpr fun t => eventually_all.mpr fun a =>
        eventually_all.mpr fun b' =>
          ((L.lab m).eventually_mem_S (hM_O c t a b' m)).and
          (((L.lab m).eventually_mem_S (hP_O c t a b' m)).and
            ((L.lab m).eventually_mem_S (hQ_O c t a b' m)))
    intro r hr
    induction r with
    | zero =>
      filter_upwards [hseed] with j hs x i
      exact ⟨(hs _).1, rfl⟩
    | succ r ih =>
      filter_upwards [hseed, hmat, ih (Nat.le_of_succ_le hr)] with j hs hm hprev x i
      dsimp only [pertZLift, pertZRed, pertZRev]
      set t : Fin (F.casc c).n := ⟨(F.casc c).n - (r + 1), by omega⟩
      let embO : 𝓞 K →+* L.B := (σ.comp e).comp (algebraMap (𝓞 K) K)
      have hK_mem (z : 𝓞 K) : embO z ∈ (L.lab j.1).S j.2 := by
        change (σ.comp e) (z : K) ∈ (L.lab j.1).S j.2
        rw [heσ]; exact L.emb_mem z _ _
      have hK_red (z : 𝓞 K) : (L.lab j.1).red j.2 (embO z) = L.glob j z := by
        change (L.lab j.1).red j.2 ((σ.comp e) (z : K)) = _
        rw [heσ]; exact L.red_emb j z
      let aB (k : Fin (F.casc c).m) : L.B :=
        embO ((F.casc c).x t k (x.1 ((F.casc c).page t))) + σ (Seed.value F_alg (x.2.2 ⟨c, t.castSucc, k⟩))
      let aCB (k : Fin (F.casc c).m) : L.B :=
        embO (conjK ((F.casc c).x t k (x.1 ((F.casc c).page t)))) + σ (Seed.value F_alg (x.2.2 ⟨c, t.castSucc, k⟩))⁻¹
      have ha_mem (k : Fin (F.casc c).m) : aB k ∈ (L.lab j.1).S j.2 := add_mem (hK_mem _) (hs _).1
      have haC_mem (k : Fin (F.casc c).m) : aCB k ∈ (L.lab j.1).S j.2 := add_mem (hK_mem _) (hs _).2
      have hsum_red : ∀ {ι : Type} (s : Finset ι) (f : ι → L.B),
          (∀ k ∈ s, f k ∈ (L.lab j.1).S j.2) →
          (∑ k ∈ s, f k) ∈ (L.lab j.1).S j.2 ∧
            (L.lab j.1).red j.2 (∑ k ∈ s, f k) = ∑ k ∈ s, (L.lab j.1).red j.2 (f k) := fun s f hf => by
        induction s using Finset.induction_on with
        | empty => exact ⟨zero_mem _, by simp only [Finset.sum_empty]; exact (L.lab j.1).red_zero j.2⟩
        | insert k s' hk ihs =>
          obtain ⟨hs'm, hs'r⟩ := ihs fun k' hk' => hf k' (Finset.mem_insert_of_mem hk')
          have hkm := hf k (Finset.mem_insert_self k s')
          rw [Finset.sum_insert hk, Finset.sum_insert hk]
          exact ⟨add_mem hkm hs'm, ((L.lab j.1).red_add hkm hs'm).trans (congrArg (_ + ·) hs'r)⟩
      have hP_sum := hsum_red Finset.univ (fun k => Pmat j.1 c t i k * aB k)
        fun k _ => mul_mem (hm t i k).2.1 (ha_mem k)
      have hQ_sum := hsum_red Finset.univ (fun k => Qmat j.1 c t i k * aCB k)
        fun k _ => mul_mem (hm t i k).2.2 (haC_mem k)
      have hM_sum := hsum_red Finset.univ (fun k => Mmat j.1 c t i k *
          pertZLift c r (Nat.le_of_succ_le hr) j x k)
        fun k _ => mul_mem (hm t i k).1 (hprev x k).1
      refine ⟨add_mem (add_mem (add_mem (ha_mem i) hP_sum.1) hQ_sum.1) hM_sum.1, ?_⟩
      change (L.lab j.1).red j.2
          (aB i + (∑ k : Fin (F.casc c).m, Pmat j.1 c t i k * aB k) +
            (∑ k : Fin (F.casc c).m, Qmat j.1 c t i k * aCB k) +
            (∑ k : Fin (F.casc c).m, Mmat j.1 c t i k * pertZLift c r (Nat.le_of_succ_le hr) j x k)) = _
      rw [(L.lab j.1).red_add (add_mem (add_mem (ha_mem i) hP_sum.1) hQ_sum.1) hM_sum.1,
        (L.lab j.1).red_add (add_mem (ha_mem i) hP_sum.1) hQ_sum.1,
        (L.lab j.1).red_add (ha_mem i) hP_sum.1,
        (L.lab j.1).red_add (hK_mem _) (hs _).1, hK_red,
        hP_sum.2, hQ_sum.2, hM_sum.2]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
        (Finset.sum_congr rfl fun k _ => by
          rw [(L.lab j.1).red_mul (hm t i k).2.1 (ha_mem k),
            (L.lab j.1).red_add (hK_mem _) (hs _).1, hK_red]))
        (Finset.sum_congr rfl fun k _ => by
          rw [(L.lab j.1).red_mul (hm t i k).2.2 (haC_mem k),
            (L.lab j.1).red_add (hK_mem _) (hs _).2, hK_red]))
        (Finset.sum_congr rfl fun k _ => by
          rw [(L.lab j.1).red_mul (hm t i k).1 (hprev x k).1]
          exact congrArg (_ * ·) (hprev x k).2)
  have hpertZRed_typed (c : C) (r : ℕ) (hr : r ≤ (F.casc c).n) (i : Fin (F.casc c).m) :
      ∀ᶠ j in L.U, (fullEnv j).Typed (F.casc c).sec (fun x => pertZRed c r hr j x i) := by
    filter_upwards [hpertZ_lift c r hr] with j hj x y h
    dsimp only
    rw [← (hj x i).2, ← (hj y i).2]
    exact congrArg (L.red j) (hpertZLift_typed c r hr j i h)
  -- Base readings, hybrid pages (exact `target` on cascade windows, `S_ord.depth false` on ordinary!)
  let cascNoiseBase : Read L.series cascSeedEnv :=
    Read.pi (fun u : F.CascNoise => (⊥ : Read L.series _).raise (F.cascLevel S u))
  let combNoiseBase : Read L.series noiseEnv := R_ord.noiseBase.prod cascNoiseBase
  let combBase : Read L.series fullEnv := R_ord.pageBase.prod combNoiseBase
  let oMix (i : D) (j : L.ι) (x : F.Assign (b j.1)) : L.R j := R_ord.mix i j (x.1, x.2.1)
  have hoMix_typed (i : D) : ∀ᶠ j in L.U, (fullEnv j).Typed (F.ordMux.win i).cut.I (oMix i j) := by
    filter_upwards [R_ord.mix_typed i] with j hj x y h
    exact hj ⟨h.1, h.2.1⟩
  let oSend (f : ∀ i : D, F.ordMux.Piece i → ℝ → ℝ) : Read L.series fullEnv :=
    Finset.univ.sup fun i : D => Finset.univ.sup fun a : F.ordMux.Piece i =>
      (L.view (WindowPrice.Mux.Schedule.Run.focus F.ordMux i a) .id 0 (f i a)).read (oMix i)
  let pFull (c : C) (i : Fin (F.casc c).m) (r : ℝ) : ℝ :=
    max 0 (S ^ 2 - (F.casc c).pertD (Δ c) S 0 i / r)
  let cSendPert : Read L.series fullEnv :=
    Finset.univ.sup fun c : C => Finset.univ.sup fun i : Fin (F.casc c).m =>
      (L.win (F.casc c).sec .id 0 (pFull c i)).read (fun j x => pertZRed c (F.casc c).n le_rfl j x i)
  let transcriptPert (f : ∀ i : D, F.ordMux.Piece i → ℝ → ℝ) : Read L.series fullEnv :=
    combBase ⊔ oSend f ⊔ cSendPert
  -- 1. Realize `transcriptPert R_ord.full` by `pertRaw`!
  have hcost_pert_full : (transcriptPert R_ord.full).cost =
      outer L.u (LocalModel.U L.B) (F.pertRaw S L b e σ conjK z_ord V0 Mmat Pmat Qmat) := by
    have hreal_base : combBase.Realizes
        (fun j => Body.view (L.series.lab j) (F.combTap S (b j.1)).view) := by
      have hp_one (s : J) : ((R_ord.bare s).raise (S_ord.raiseBy S s)).Realizes
          (fun j => TapList.body (L.series.lab j) ((F.tap s).raise (F.off s * S))) := by
        rw [hrb_eq s, hbare_eq s, ← TapList.read_raise L.series A (F.tap s)
          (mul_nonneg (F.off_pos s).le hord_ok.t_pos.le)]
        exact TapList.realizes L.series A _
      have hp_base : R_ord.pageBase.Realizes
          (fun j => ∑ s : J, (TapList.body (L.series.lab j) ((F.tap s).raise (F.off s * S))).comap
            (fun x : J → X => x s)) :=
        Read.realizes_finset_sup (d := Finset.univ) (fun s _ =>
          (hp_one s).comap (.of_forall fun _ _ _ _ hr => hr s))
      have ho_one (u : F.ordMux.Noise) :
          ((⊥ : Read L.series (R_ord.atom u)).raise (F.ordMux.level 1 S u)).Realizes
            (fun j => Body.tap (L.series.lab j) (up (F.ordMux.level 1 S u)) id) := by
        rw [Read.raise_bot (R_ord.level_nonneg u)]
        exact Read.realizes_tap ..
      have ho_base : R_ord.noiseBase.Realizes
          (fun j => ∑ u : F.ordMux.Noise,
            (Body.tap (L.series.lab j) (up (F.ordMux.level 1 S u)) id).comap (fun y => y u)) :=
        Read.realizes_finset_sup (d := Finset.univ) (fun u _ =>
          (ho_one u).comap (.of_forall fun _ _ _ _ hr => hr u))
      have hc_one (u : F.CascNoise) :
          ((⊥ : Read L.series (fun j => Env.atom (F.casc u.1).sec (Seed (b j.1)))).raise
            (F.cascLevel S u)).Realizes
            (fun j => Body.tap (L.series.lab j) (up (F.cascLevel S u)) id) := by
        rw [Read.raise_bot (show 0 ≤ F.cascLevel S u from (hc_cur u.1 u.2.2).level u.2.1)]
        exact Read.realizes_tap ..
      have hc_base : cascNoiseBase.Realizes
          (fun j => ∑ u : F.CascNoise,
            (Body.tap (L.series.lab j) (up (F.cascLevel S u)) id).comap (fun y => y u)) :=
        Read.realizes_finset_sup (d := Finset.univ) (fun u _ =>
          (hc_one u).comap (.of_forall fun _ _ _ _ hr => hr u))
      have hnoise : combNoiseBase.Realizes
          (fun j => (∑ u : F.ordMux.Noise,
              (Body.tap (L.series.lab j) (up (F.ordMux.level 1 S u)) id).comap (fun y => y u)).comap Prod.fst +
            (∑ u : F.CascNoise,
              (Body.tap (L.series.lab j) (up (F.cascLevel S u)) id).comap (fun y => y u)).comap Prod.snd) :=
        (ho_base.comap (.of_forall fun _ => Env.local_fst)).sup
          (hc_base.comap (.of_forall fun _ => Env.local_snd))
      have htot := ((hp_base.comap (.of_forall fun _ => Env.local_fst)).sup
        (hnoise.comap (.of_forall fun _ => Env.local_snd))).add_tap_zero (fun _ => id)
      refine htot.congr (.of_forall fun j => ?_)
      change Body.tap (L.series.lab j) 0 id + _ = TapList.body (L.series.lab j) (F.combTap S (b j.1))
      simp only [combTap, map_add, map_sum, TapList.body_pull, TapList.body_ask, up_zero,
        Body.comap_add, Body.comap_sum, Body.comap_comap, Body.comap_tap]
      rfl
    have hreal_ord : (oSend R_ord.full).Realizes
        (fun j => ∑ i : D, (Leg.power (L.series.lab j) (fun x : F.Assign (b j.1) =>
          (F.ordMux.rig e 1 S true (b j.1)).signal σ (z_ord j.1) i (x.1, x.2.1))).atSite (up (S ^ 2))) := by
      refine Read.realizes_finset_sup (d := Finset.univ) fun i _ => ?_
      have hloc : ∀ᶠ (j : L.ι) in L.U,
          (fullEnv j).Local (R_ord.env j) (fun x : F.Assign (b j.1) => (x.1, x.2.1)) :=
        .of_forall fun _ _ _ _ h => ⟨h.1, h.2.1⟩
      have hcomap : (Finset.univ.sup fun a : F.ordMux.Piece i =>
          (L.view (WindowPrice.Mux.Schedule.Run.focus F.ordMux i a) .id 0 (R_ord.full i a)).read (oMix i) :
          Read L.series fullEnv) =
          (R_ord.send i (R_ord.full i)).comap (fun j (x : F.Assign (b j.1)) => (x.1, x.2.1)) := by
        refine Read.ext fun W z hz => ?_
        rw [World.sees_comap hloc]
        have hz' : W.Assigns R_ord.env (fun j ω => ((z j ω).1, (z j ω).2.1)) := hz.map hloc
        simp only [Mux.Schedule.Run.send, World.sees_finset_sup, hz, hz',
          Finset.mem_univ, forall_true_left, true_and]
        refine forall_congr' fun a => ?_
        exact (World.sees_read (hoMix_typed i)).trans
          ((and_iff_right hz).trans
            ((and_iff_right hz').symm.trans (World.sees_read (R_ord.mix_typed i)).symm))
      rw [hcomap]
      have h1 := (R_ord.realizes_send i).comap (B := fullEnv)
        (f := fun j (x : F.Assign (b j.1)) => (x.1, x.2.1)) hloc
      refine h1.congr (.of_forall fun j => ?_)
      change ((Leg.power (L.series.lab j) (R_ord.sensed i j.1)).atSite (up (1 * S ^ 2))).comap _ = _
      rw [one_mul, Leg.comap_atSite, Leg.comap_power (R_ord.sensed_integral i j.1)]
      rfl
    have hreal_c : cSendPert.Realizes
        (fun j => ∑ c : C, ∑ i : Fin (F.casc c).m, (Leg.power (L.series.lab j) (fun x : F.Assign (b j.1) =>
          F.pertSignal ((σ.comp e).comp (algebraMap (𝓞 K) K)) (b j.1)
            (fun s => σ (Seed.value F_alg s)) (fun s => σ (Seed.value F_alg s)⁻¹)
            conjK c (V0 j.1 c) (Mmat j.1 c) (Pmat j.1 c) (Qmat j.1 c) i x)).atSite (up (S ^ 2))) := by
      refine Read.realizes_finset_sup fun c _ => Read.realizes_finset_sup fun i _ => ?_
      have hl_eq : ∀ᶠ j in L.U, (fun x => pertZRed c (F.casc c).n le_rfl j x i) =
          fun x => L.red j (pertZLift c (F.casc c).n le_rfl j x i) :=
        (hpertZ_lift c (F.casc c).n le_rfl).mono fun _ hj => funext fun x => (hj x i).2.symm
      rw [Probe.read_congr (hpertZRed_typed c (F.casc c).n le_rfl i) hl_eq]
      have hu := Eventually.of_forall (f := L.u.toFilter) fun m => hV0 m c i
      have hx := (hpertZ_lift c (F.casc c).n le_rfl).mono fun j hj =>
        And.intro (hpertZLift_typed c (F.casc c).n le_rfl j i) (fun x => (hj x i).1)
      exact (L.realizes_hinge (t := S ^ 2) ((hc_alg c).2.2.2.1 0 i) hu hx).congr (.of_forall fun _ => rfl)
    have hall := (hreal_base.sup hreal_ord).sup hreal_c
    rw [hall.cost, pertRaw, outer_mk]
    congr 1
    funext k
    have habsorb : Body.tap (L.series.lab k) 0 (id : F.Assign (b k.1) → F.Assign (b k.1)) +
        Body.view (L.series.lab k) (F.combTap S (b k.1)).view =
        Body.view (L.series.lab k) (F.combTap S (b k.1)).view := by
      rw [← up_zero, ← TapList.body_ask]
      change TapList.body (L.series.lab k) (TapList.ask id 0) +
        TapList.body (L.series.lab k) (F.combTap S (b k.1)) =
        TapList.body (L.series.lab k) (F.combTap S (b k.1))
      simp only [combTap, map_add, ← add_assoc]
      have hidem : TapList.body (L.series.lab k) (TapList.ask (id : F.Assign (b k.1) → _) 0) +
          TapList.body (L.series.lab k) (TapList.ask id 0) =
          TapList.body (L.series.lab k) (TapList.ask id 0) := by
        change Body.view _ _ + Body.view _ _ = Body.view _ _
        rw [← Body.view_sup, sup_idem]
      rw [hidem]
    rw [← add_assoc, ← add_assoc, habsorb]
    rfl
  -- 2. Hybrid base `H_base := hybridPages.prod combNoiseBase` (exact `target` for cascades!)
  let hybridPageRead (ordF : D → Fin N_ord → ℝ → ℝ) (s : J) : Read L.series (fun _ => A) :=
    (F.tap s).read L.series A ⊔
      (Finset.univ.sup fun i : D =>
        Finset.univ.sup fun k : Fin N_ord =>
          if F.ordMux.page i k = s then
            (L.view (F.ordMux.win i).cut .id 0 (ordF i k)).read (R_ord.sig i)
          else ⊥) ⊔
      (Finset.univ.sup fun c : C =>
        Finset.univ.sup fun t : Fin (F.casc c).n =>
          if (F.casc c).page t = s then
            Finset.univ.sup fun i : Fin (F.casc c).m =>
              (L.win (F.casc c).sec .id 0 ((F.casc c).target t i)).read (fun j x => L.glob j ((F.casc c).x t i x))
          else ⊥)
  let hybridPages : Read L.series pageEnv :=
    Read.pi (fun s : J => (hybridPageRead (S_ord.depth S false) s).raise (F.off s * S))
  let H_base : Read L.series fullEnv := hybridPages.prod combNoiseBase
  -- Characterize `W.Sees H_base z`!
  have hsees_Hbase : ∀ {W : World L.series} {z : W.Val (fun j => F.Assign (b j.1))},
      W.Sees H_base z →
        W.Sees combBase z ∧
        (∀ (i : D) (k : Fin N_ord), W.Has (L.view (F.ordMux.win i).cut .id 0 (R_ord.channel false i k))
          (R_ord.sOut W (fun j ω => (z j ω).1) i k)) ∧
        (∀ (c : C) (t : Fin (F.casc c).n) (i : Fin (F.casc c).m),
          (W.shift (-up ((F.casc c).nodeLevel S t.castSucc))).Has
            (L.win (F.casc c).sec .id 0 ((F.casc c).target t i))
            (fun j ω => L.glob j ((F.casc c).x t i ((z j ω).1 ((F.casc c).page t))))) ∧
        (∀ (c : C) (t : Fin (F.casc c).n) (i : Fin (F.casc c).m),
          W.Typed (F.casc c).sec (fun j ω => L.glob j ((F.casc c).x t i ((z j ω).1 ((F.casc c).page t)))) ∧
          W.At (up ((F.casc c).nodeLevel S t.castSucc))
            (fun j ω => L.glob j ((F.casc c).x t i ((z j ω).1 ((F.casc c).page t)))) ∧
          W.Typed (F.casc c).sec (fun j ω => L.glob j (conjK ((F.casc c).x t i ((z j ω).1 ((F.casc c).page t))))) ∧
          W.At (up ((F.casc c).nodeLevel S t.castSucc))
            (fun j ω => L.glob j (conjK ((F.casc c).x t i ((z j ω).1 ((F.casc c).page t)))))) ∧
        (∀ u : F.CascNoise,
          W.Typed (F.casc u.1).sec (fun j ω => cascNoise j ((z j ω).2.2 u)) ∧
          W.At (up (F.cascLevel S u)) (fun j ω => cascNoise j ((z j ω).2.2 u)) ∧
          W.Typed (F.casc u.1).sec (fun j ω => cascNoiseInv j ((z j ω).2.2 u)) ∧
          W.At (up (F.cascLevel S u)) (fun j ω => cascNoiseInv j ((z j ω).2.2 u))) := fun {W z} hz => by
    obtain ⟨hx, hy⟩ := World.sees_prod.mp hz
    obtain ⟨hy_o, hy_c⟩ := World.sees_prod.mp hy
    have hs_nn (s : J) : 0 ≤ F.off s * S :=
      mul_nonneg (F.off_pos s).le hS0.le
    have hx_s (s : J) : (W.shift (-up (F.off s * S))).Sees
        (hybridPageRead (S_ord.depth S false) s) (fun j ω => (z j ω).1 s) :=
      (World.sees_raise (hs_nn s)).mp (World.sees_pi.mp hx s)
    have hb : W.Sees R_ord.pageBase (fun j ω => (z j ω).1) := R_ord.sees_pageBase.mpr fun s => by
      rw [hrb_eq s, hbare_eq s]
      exact (World.sees_sup.mp (World.sees_sup.mp (hx_s s)).1).1
    have hbase : W.Sees combBase z := World.sees_prod.mpr ⟨hb, hy⟩
    refine ⟨hbase, ?_, ?_, ?_, ?_⟩
    · intro i k
      refine (R_ord.channel_iff hb false i k).mpr ?_
      have h1 := ((World.sees_finset_sup.mp (World.sees_sup.mp (World.sees_sup.mp (hx_s (F.ordMux.page i k))).1).2).2
        i (Finset.mem_univ _))
      have h1k := (World.sees_finset_sup.mp h1).2 k (Finset.mem_univ _)
      rw [ite_eq_left rfl] at h1k
      have h2 := ((World.sees_read (A := fun _ => A) (R_ord.sig_typed i)).mp h1k).2
      change (W.shift (-up (S_ord.raiseBy S (F.ordMux.page i k)))).Has
        (L.view (F.ordMux.win i).cut .id 0 (S_ord.depth S false i k))
        (fun j ω => R_ord.sig i j ((z j ω).1 (F.ordMux.page i k)))
      rw [hrb_eq]; exact h2
    · intro c t i
      have h1 := ((World.sees_finset_sup.mp (World.sees_sup.mp (hx_s ((F.casc c).page t))).2).2
        c (Finset.mem_univ _))
      have h2 := ((World.sees_finset_sup.mp h1).2 t (Finset.mem_univ _))
      rw [ite_eq_left rfl] at h2
      have h3 := ((World.sees_finset_sup.mp h2).2 i (Finset.mem_univ _))
      have h4 := ((World.sees_read (A := fun _ => A) (hsig_typed c t i)).mp h3).2
      have hoff_eq : F.off ((F.casc c).page t) * S = (F.casc c).nodeLevel S t.castSucc := by
        unfold CascadeSpec.nodeLevel off; rw [F.page_off c t]; rfl
      rwa [hoff_eq] at h4
    · intro c t i
      have hoff_eq : F.off ((F.casc c).page t) * S = (F.casc c).nodeLevel S t.castSucc := by
        unfold CascadeSpec.nodeLevel off; rw [F.page_off c t]; rfl
      have has_p : W.Assigns (fun _ => A) (fun j ω => (z j ω).1 ((F.casc c).page t)) :=
        World.assigns_pi.mp hx.assigns ((F.casc c).page t)
      have has_sh : (W.shift (-up (F.off ((F.casc c).page t) * S))).Assigns
          (fun _ => A) (fun j ω => (z j ω).1 ((F.casc c).page t)) :=
        (hx_s ((F.casc c).page t)).assigns
      refine ⟨has_p.typed (hsig_typed c t i), ?_, has_p.typed (hsigConj_typed c t i), ?_⟩
      · have h := has_sh.zero.map (fun j x' => L.glob j ((F.casc c).x t i x'))
        rwa [World.shift_at, sub_neg_eq_add, zero_add, hoff_eq] at h
      · have h := has_sh.zero.map (fun j x' => L.glob j (conjK ((F.casc c).x t i x')))
        rwa [World.shift_at, sub_neg_eq_add, zero_add, hoff_eq] at h
    · intro u
      have hu_p : W.Assigns (fun j => Env.atom (F.casc u.1).sec (Seed (b j.1)))
          (fun j ω => (z j ω).2.2 u) :=
        World.assigns_pi.mp hy_c.assigns u
      have hu_a := (World.sees_bot.mp ((World.sees_raise (show 0 ≤ F.cascLevel S u from
        (hc_cur u.1 u.2.2).level u.2.1)).mp (World.sees_pi.mp hy_c u)))
      refine ⟨hu_p.typed (hcascNoise_typed u), ?_, hu_p.typed (hcascNoiseInv_typed u), ?_⟩
      · have h := hu_a.zero.map cascNoise
        rwa [World.shift_at, sub_neg_eq_add, zero_add] at h
      · have h := hu_a.zero.map cascNoiseInv
        rwa [World.shift_at, sub_neg_eq_add, zero_add] at h
  -- 3. Backward induction on `r = 0..n` per cascade `c : C`!
  let cascStep (c : C) (r : ℕ) (hr : r ≤ (F.casc c).n) : Read L.series fullEnv :=
    Finset.univ.sup fun i : Fin (F.casc c).m =>
      (L.win (F.casc c).sec .id 0
        ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S ⟨(F.casc c).n - r, by omega⟩ i)).read
          (fun j x => pertZRed c r hr j x i)
  let cascStage (c : C) (r : ℕ) : Read L.series fullEnv :=
    Nat.rec (H_base ⊔ cascStep c 0 (Nat.zero_le _))
      (fun k prev => prev ⊔ if hk : k + 1 ≤ (F.casc c).n then cascStep c (k + 1) hk else ⊥) r
  have hrad_P (c : C) (k : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) :
      Profile.Radial 0 ((F.casc c).pertP R₁ (F₀ c) S k i) :=
    (F.casc c).pertP_radial hR₁_pos.le hS0 (by linarith [(hc_alg c).1, (F.casc c).topBound_pos]) k i
  have hrad_Q (c : C) (k : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) :
      Profile.Radial 0 ((F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i) :=
    (F.casc c).pertQ_radial hR₁_pos.le hS0 (hF₀ c) (by linarith [(hc_alg c).1, (F.casc c).topBound_pos]) k i
  have hrad_T (c : C) (k : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) :
      Profile.Radial 0 ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i) :=
    (F.casc c).pertT_radial hR₁_pos.le hS0 (hF₀ c) (by linarith [(hc_alg c).1, (F.casc c).topBound_pos]) k i
  -- Helper: `(L.win sec .id 0 pertT).defect (L.win sec .id 0 pertQ) = Sensor.toll L sec (pertT - pertQ)`
  have hdefect_TQ (c : C) (k : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) :
      (L.win (F.casc c).sec .id 0 ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i)).defect
        (L.win (F.casc c).sec .id 0 ((F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i)) =
      Sensor.toll L (F.casc c).sec (fun r =>
        (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
        (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r) := by
    rw [Probe.defect_of_ge (L.win_mono (hrad_Q c k i) (hrad_T c k i)
        (fun r _ => (F.casc c).pertQ_le_pertT k i r)),
      Sensor.len_win _ _ (hrad_T c k i), Sensor.len_win _ _ (hrad_Q c k i),
      Sensor.toll_sub _ _ (hrad_T c k i) (hrad_Q c k i)]
  -- Prove the stage invariant & UB bound by induction on `r ≤ n`!
  have hcascStage_ub (c : C) : ∀ (r : ℕ) (hr : r ≤ (F.casc c).n),
      (H_base ≤ cascStage c r) ∧
      (∀ {W : World L.series} {z : W.Val (fun j => F.Assign (b j.1))},
        W.Sees (cascStage c r) z →
          ∀ i : Fin (F.casc c).m,
            W.Has (L.win (F.casc c).sec .id 0
              ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S ⟨(F.casc c).n - r, by omega⟩ i))
              (fun j ω => pertZRed c r hr j (z j ω) i)) ∧
      (cascStage c r).UB H_base
        (∑ k : Fin ((F.casc c).n + 1),
          if (F.casc c).n - r ≤ k.val then
            ∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
              (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
              (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r)
          else 0) := by
    intro r hr
    induction r with
    | zero =>
      have hH_le : H_base ≤ cascStage c 0 := le_sup_left
      have hT_has : ∀ {W : World L.series} {z : W.Val (fun j => F.Assign (b j.1))},
          W.Sees (cascStage c 0) z → ∀ i : Fin (F.casc c).m,
            W.Has (L.win (F.casc c).sec .id 0
              ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S ⟨(F.casc c).n - 0, by omega⟩ i))
              (fun j ω => pertZRed c 0 hr j (z j ω) i) := fun hz i => by
        have h1 := ((World.sees_finset_sup.mp (World.sees_sup.mp hz).2).2 i (Finset.mem_univ _))
        exact ((World.sees_read (hpertZRed_typed c 0 hr i)).mp h1).2
      -- Show `H_base` supplies `pertQ` at `j = n`!
      have hQ_le : (Finset.univ.sup fun i : Fin (F.casc c).m =>
          (L.win (F.casc c).sec .id 0
            ((F.casc c).pertQ R₁ (F₀ c) (A₀ c) S (Fin.last (F.casc c).n) i)).read
              (fun j x => pertZRed c 0 hr j x i)) ≤ H_base := by
        refine Read.le_iff.mpr fun W z hz => World.sees_finset_sup.mpr ⟨hz.assigns, fun i _ =>
          (World.sees_read (hpertZRed_typed c 0 hr i)).mpr ⟨hz.assigns, ?_⟩⟩
        have hu := (hsees_Hbase hz).2.2.2.2 ⟨c, Fin.last (F.casc c).n, i⟩
        refine (World.has_tap.mpr ⟨hu.1, hu.2.1⟩).mono
          (L.win_le_tap (hrad_Q c (Fin.last (F.casc c).n) i) fun r hr_pos => ?_)
        change (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S (Fin.last (F.casc c).n) i r ≤
          (F.casc c).level S (Fin.last (F.casc c).n) i
        unfold CascadeSpec.pertQ
        split_ifs
        · exact le_rfl
        · unfold CascadeSpec.pertP
          split_ifs with hlt
          · exact ((hc_cur c i).level (Fin.last (F.casc c).n))
          · have hdiv : R₁ * ((F.casc c).piNext (Fin.last (F.casc c).n) i : ℝ) / r = 0 := by
              simp [CascadeSpec.piNext]
            rw [hdiv, add_zero]
            have hF_nn : 0 ≤ F₀ c := by
              have hr₀_pos := (F.casc c).r₀_pos
              have := (F.casc c).topBound_pos; have : 0 ≤ R₁ * ((F.casc c).m : ℝ) / (F.casc c).r₀ := by positivity
              linarith [hF₀ c]
            simp only [CascadeSpec.level, Fin.lastCases_last, add_zero]
            linarith
      have hub0 : (cascStage c 0).UB H_base
          (∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
            (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S (Fin.last (F.casc c).n) i r -
            (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S (Fin.last (F.casc c).n) i r)) := by
        have hstep : (cascStep c 0 (Nat.zero_le _)).UB
            (Finset.univ.sup fun i : Fin (F.casc c).m =>
              (L.win (F.casc c).sec .id 0
                ((F.casc c).pertQ R₁ (F₀ c) (A₀ c) S (Fin.last (F.casc c).n) i)).read
                  (fun j x => pertZRed c 0 hr j x i))
            (∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
              (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S (Fin.last (F.casc c).n) i r -
              (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S (Fin.last (F.casc c).n) i r)) :=
          Read.ub_finset_sup fun i _ => by
            rw [← hdefect_TQ c (Fin.last (F.casc c).n) i]
            exact Probe.read_ub (hpertZRed_typed c 0 hr i) _ _
        exact (hstep.sup_left H_base).mono le_rfl (sup_le le_rfl hQ_le)
      have hsum0 : (∑ k : Fin ((F.casc c).n + 1),
          if (F.casc c).n - 0 ≤ k.val then
            ∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
              (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
              (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r)
          else 0) =
          ∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
            (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S (Fin.last (F.casc c).n) i r -
            (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S (Fin.last (F.casc c).n) i r) := by
        rw [Finset.sum_eq_single (Fin.last (F.casc c).n)]
        · simp
        · intro k _ hk
          refine ite_eq_right fun hge => hk (Fin.ext (by simp only [Fin.val_last]; omega))
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum0]
      exact ⟨hH_le, hT_has, hub0⟩
    | succ r ih =>
      obtain ⟨hH_prev, hT_prev, hub_prev⟩ := ih (Nat.le_of_succ_le hr)
      have hstage_eq : cascStage c (r + 1) = cascStage c r ⊔ cascStep c (r + 1) hr := by
        change cascStage c r ⊔ (if hk : r + 1 ≤ (F.casc c).n then cascStep c (r + 1) hk else ⊥) = _
        rw [dite_eq_left hr]
      let t : Fin (F.casc c).n := ⟨(F.casc c).n - (r + 1), by omega⟩
      have ht_cast : t.castSucc = ⟨(F.casc c).n - (r + 1), by omega⟩ := rfl
      have ht_succ : t.succ = ⟨(F.casc c).n - r, by omega⟩ := Fin.ext (by simp [t]; omega)
      have hH_le : H_base ≤ cascStage c (r + 1) := by rw [hstage_eq]; exact hH_prev.trans le_sup_left
      have hT_has : ∀ {W : World L.series} {z : W.Val (fun j => F.Assign (b j.1))},
          W.Sees (cascStage c (r + 1)) z → ∀ i : Fin (F.casc c).m,
            W.Has (L.win (F.casc c).sec .id 0
              ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S ⟨(F.casc c).n - (r + 1), by omega⟩ i))
              (fun j ω => pertZRed c (r + 1) hr j (z j ω) i) := fun hz i => by
        rw [hstage_eq] at hz
        have h1 := ((World.sees_finset_sup.mp (World.sees_sup.mp hz).2).2 i (Finset.mem_univ _))
        exact ((World.sees_read (hpertZRed_typed c (r + 1) hr i)).mp h1).2
      -- KEY STEP: `cascStage c r` supplies `pertQ` at node `t` on `pertZRed c (r + 1)`!
      have hQ_le : (Finset.univ.sup fun i : Fin (F.casc c).m =>
          (L.win (F.casc c).sec .id 0
            ((F.casc c).pertQ R₁ (F₀ c) (A₀ c) S t.castSucc i)).read
              (fun j x => pertZRed c (r + 1) hr j x i)) ≤ cascStage c r := by
        refine Read.le_iff.mpr fun W z hz => World.sees_finset_sup.mpr ⟨hz.assigns, fun i _ =>
          (World.sees_read (hpertZRed_typed c (r + 1) hr i)).mpr ⟨hz.assigns, ?_⟩⟩
        have hHz : W.Sees H_base z := (Read.le_iff.mp hH_prev) W z hz
        obtain ⟨_, _, h_targ, h_x, h_w⟩ := hsees_Hbase hHz
        have hprev_T (k : Fin (F.casc c).m) :
            W.Has (L.win (F.casc c).sec .id 0
              ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S t.succ k))
              (fun j ω => pertZRed c r (Nat.le_of_succ_le hr) j (z j ω) k) := by
          rw [ht_succ]; exact hT_prev hz k
        -- Unfold one step of `pertZRed c (r + 1)` as 4 summands!
        let aVal (k : Fin (F.casc c).m) : W.Val L.R := fun j ω =>
          L.glob j ((F.casc c).x t k ((z j ω).1 ((F.casc c).page t))) +
          cascNoise j ((z j ω).2.2 ⟨c, t.castSucc, k⟩)
        let aConjVal (k : Fin (F.casc c).m) : W.Val L.R := fun j ω =>
          L.glob j (conjK ((F.casc c).x t k ((z j ω).1 ((F.casc c).page t)))) +
          cascNoiseInv j ((z j ω).2.2 ⟨c, t.castSucc, k⟩)
        have hdecomp : (fun j ω => pertZRed c (r + 1) hr j (z j ω) i) =
            aVal i +
              (∑ k : Fin (F.casc c).m, fun j ω => L.red j (Pmat j.1 c t i k) * aVal k j ω) +
              (∑ k : Fin (F.casc c).m, fun j ω => L.red j (Qmat j.1 c t i k) * aConjVal k j ω) +
              (∑ k : Fin (F.casc c).m, fun j ω => L.red j (Mmat j.1 c t i k) *
                pertZRed c r (Nat.le_of_succ_le hr) j (z j ω) k) := by
          funext j ω; simp [pertZRed, pertZRev, aVal, aConjVal, t]
        rw [hdecomp]
        have hqRad := hrad_Q c t.castSucc i
        -- (1) `aVal i = x_{ti} + w_{ti}` has `pertQ t i`!
        have ha_i : W.Has (L.win (F.casc c).sec .id 0 ((F.casc c).pertQ R₁ (F₀ c) (A₀ c) S t.castSucc i)) (aVal i) := by
          refine World.Has.add ?_ ?_
          · -- `x_{ti}`: shift `h_targ c t i` by `nodeLevel S t.castSucc`!
            have hsh : W.Has ((L.win (F.casc c).sec .id 0 ((F.casc c).target t i)).shift
                (up ((F.casc c).nodeLevel S t.castSucc)))
                (fun j ω => L.glob j ((F.casc c).x t i ((z j ω).1 ((F.casc c).page t)))) := by
              rw [← World.has_shift (a := -up ((F.casc c).nodeLevel S t.castSucc)),
                Probe.shift_shift, add_neg_cancel, Probe.shift_zero]
              exact h_targ c t i
            have htw : Profile.Radial 0 ((F.casc c).target t i) :=
              (((F.casc c).band t i).window_lid ..).toRadial
            rw [ScaledModel.win_shift htw ((F.casc c).nodeLevel S t.castSucc)] at hsh
            have hnl_nn : 0 ≤ (F.casc c).nodeLevel S t.castSucc := ((F.casc c).nodeLevel_pos hS0 _).le
            refine hsh.mono (L.win_mono₂ hqRad (htw.shift ((F.casc c).nodeLevel S t.castSucc))
              (by linarith) fun r hr_pos => ?_)
            unfold CascadeSpec.pertQ
            split_ifs with hm
            · have hmem := (F.casc c).extraSet_mem_band hS0 (hA₀_pos c) hm
              rw [CascadeSpec.target, Band.lid_of_mem _ _ _ _ hmem, zero_div, add_zero]
              simp only [CascadeSpec.level, Fin.lastCases_castSucc]
              linarith [le_max_right (0 : ℝ) ((F.casc c).top t i)]
            · have h1 : (F.casc c).pertP R₁ (F₀ c) S t.castSucc i r ≤ (F.casc c).nodeLevel S t.castSucc := by
                unfold CascadeSpec.pertP
                split_ifs with hlt
                · exact hnl_nn
                · have hge := not_lt.mp hlt
                  have hdiv : R₁ * ((F.casc c).piNext t.castSucc i : ℝ) / r ≤
                      R₁ * ((F.casc c).m : ℝ) / (F.casc c).r₀ :=
                    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                        (by exact_mod_cast (F.casc c).piNext_le t.castSucc i) hR₁_pos.le) hr_pos.le).trans
                      (div_le_div_of_nonneg_left (mul_nonneg hR₁_pos.le (Nat.cast_nonneg _)) (F.casc c).r₀_pos hge)
                  linarith [hF₀ c, hdiv, (F.casc c).topBound_pos]
              linarith [h1, htw.le hr_pos]
          · -- `w_{ti}`: `W.At (up (level S t i))` and `pertQ t i r ≤ level S t i`!
            have hw := h_w ⟨c, t.castSucc, i⟩
            refine (World.has_tap.mpr ⟨hw.1, hw.2.1⟩).mono (L.win_le_tap hqRad fun r hr_pos => ?_)
            change (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S t.castSucc i r ≤ (F.casc c).level S t.castSucc i
            unfold CascadeSpec.pertQ
            split_ifs
            · exact le_rfl
            · unfold CascadeSpec.pertP
              split_ifs with hlt
              · exact (hc_cur c i).level t.castSucc
              · have hge := not_lt.mp hlt
                have hdiv : R₁ * ((F.casc c).piNext t.castSucc i : ℝ) / r ≤
                    R₁ * ((F.casc c).m : ℝ) / (F.casc c).r₀ :=
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                      (by exact_mod_cast (F.casc c).piNext_le t.castSucc i) hR₁_pos.le) hr_pos.le).trans
                    (div_le_div_of_nonneg_left (mul_nonneg hR₁_pos.le (Nat.cast_nonneg _)) (F.casc c).r₀_pos hge)
                have ht_bd := (abs_le.mp ((F.casc c).abs_top_le_topBound t i)).1
                simp only [CascadeSpec.level, Fin.lastCases_castSucc]
                linarith [hF₀ c, hdiv, ht_bd]
        -- Helper: both `aVal k` and `aConjVal k` are `W.At (up (nodeLevel S t - topBound))`!
        have h_at_a (k : Fin (F.casc c).m) :
            W.Typed (F.casc c).sec (aVal k) ∧
            W.At (up ((F.casc c).nodeLevel S t.castSucc - (F.casc c).topBound)) (aVal k) ∧
            W.Typed (F.casc c).sec (aConjVal k) ∧
            W.At (up ((F.casc c).nodeLevel S t.castSucc - (F.casc c).topBound)) (aConjVal k) := by
          have hx_k := h_x c t k
          have hw_k := h_w ⟨c, t.castSucc, k⟩
          have hle_x : (F.casc c).nodeLevel S t.castSucc - (F.casc c).topBound ≤
              (F.casc c).nodeLevel S t.castSucc := by linarith [(F.casc c).topBound_pos]
          have hle_w : (F.casc c).nodeLevel S t.castSucc - (F.casc c).topBound ≤
              F.cascLevel S ⟨c, t.castSucc, k⟩ := by
            change _ ≤ (F.casc c).nodeLevel S t.castSucc + Fin.lastCases 0 (fun t' => (F.casc c).top t' k) t.castSucc
            rw [Fin.lastCases_castSucc]
            linarith [(abs_le.mp ((F.casc c).abs_top_le_topBound t k)).1]
          refine ⟨hx_k.1.add hw_k.1,
            (hx_k.2.1.cool (by simp [hle_x])).add (hw_k.2.1.cool (by simp [hle_w])),
            hx_k.2.2.1.add hw_k.2.2.1,
            (hx_k.2.2.2.cool (by simp [hle_x])).add (hw_k.2.2.2.cool (by simp [hle_w]))⟩
        -- Helper for error terms: `max 0 (pertQ t i r - d_err / r) ≤ nodeLevel S t - topBound`!
        let d_err : ℝ := c_err * S - C_err - 1
        have h_err_le (r : ℝ) (hr_pos : 0 < r) :
            max 0 ((F.casc c).pertQ R₁ (F₀ c) (A₀ c) S t.castSucc i r - d_err / r) ≤
              (F.casc c).nodeLevel S t.castSucc - (F.casc c).topBound := by
          have hnl_tb : 0 ≤ (F.casc c).nodeLevel S t.castSucc - (F.casc c).topBound := by
            have hj : (t.castSucc.val : ℝ) ≤ ((F.casc c).n : ℝ) := by
              exact_mod_cast Nat.lt_succ_iff.mp t.castSucc.isLt
            have hnl : ((F.casc c).start - ((F.casc c).n : ℝ)) * S ≤ (F.casc c).nodeLevel S t.castSucc := by
              unfold CascadeSpec.nodeLevel; nlinarith
            have hF_nn : 0 ≤ F₀ c := by
              have hr₀_pos := (F.casc c).r₀_pos
              have := (F.casc c).topBound_pos; have : 0 ≤ R₁ * ((F.casc c).m : ℝ) / (F.casc c).r₀ := by positivity
              linarith [hF₀ c]
            linarith [(hc_alg c).1, hnl, hF_nn]
          refine max_le hnl_tb ?_
          unfold CascadeSpec.pertQ
          split_ifs with hm
          · have hmem := (F.casc c).extraSet_mem_band hS0 (hA₀_pos c) hm
            have hr_le : r ≤ (F.casc c).l t.succ i := hmem.2.le
            have hdiv : 2 * (F.casc c).topBound ≤ d_err / r :=
              ((hc_alg c).2.2.2.2.2.2.1 t i).trans
                (div_le_div_of_nonneg_left herr_pos.le hr_pos hr_le)
            have ht_bd := (abs_le.mp ((F.casc c).abs_top_le_topBound t i)).2
            simp only [CascadeSpec.level, Fin.lastCases_castSucc]
            linarith only [hdiv, ht_bd]
          · unfold CascadeSpec.pertP
            split_ifs with hlt
            · have : 0 ≤ d_err / r := div_nonneg herr_pos.le hr_pos.le
              linarith only [hnl_tb, this]
            · have hge := not_lt.mp hlt
              have hdiv : R₁ * ((F.casc c).piNext t.castSucc i : ℝ) / r ≤
                  R₁ * ((F.casc c).m : ℝ) / (F.casc c).r₀ :=
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (by exact_mod_cast (F.casc c).piNext_le t.castSucc i) hR₁_pos.le) hr_pos.le).trans
                  (div_le_div_of_nonneg_left (mul_nonneg hR₁_pos.le (Nat.cast_nonneg _)) (F.casc c).r₀_pos hge)
              have : 0 ≤ d_err / r := div_nonneg herr_pos.le hr_pos.le
              linarith [hF₀ c, hdiv, this]
        -- (2) `Pmat * aVal` and (3) `Qmat * aConjVal`
        have hP_has : W.Has (L.win (F.casc c).sec .id 0 ((F.casc c).pertQ R₁ (F₀ c) (A₀ c) S t.castSucc i))
            (∑ k : Fin (F.casc c).m, fun j ω => L.red j (Pmat j.1 c t i k) * aVal k j ω) := by
          refine World.has_sum fun k _ => has_win_mul_lt hqRad herr_pos (fun m => Pmat m c t i k)
            (fun m => (hP m c t i k).trans_lt (Real.exp_lt_exp.mpr
              (neg_lt_neg (div_lt_div_of_pos_right (by linarith) (L.b_pos m))))) ?_
          exact (World.has_tap.mpr ⟨(h_at_a k).1, (h_at_a k).2.1⟩).mono
            (L.win_le_tap (hqRad.tilt herr_pos.le) h_err_le)
        have hQ_has : W.Has (L.win (F.casc c).sec .id 0 ((F.casc c).pertQ R₁ (F₀ c) (A₀ c) S t.castSucc i))
            (∑ k : Fin (F.casc c).m, fun j ω => L.red j (Qmat j.1 c t i k) * aConjVal k j ω) := by
          refine World.has_sum fun k _ => has_win_mul_lt hqRad herr_pos (fun m => Qmat m c t i k)
            (fun m => (hQ m c t i k).trans_lt (Real.exp_lt_exp.mpr
              (neg_lt_neg (div_lt_div_of_pos_right (by linarith) (L.b_pos m))))) ?_
          exact (World.has_tap.mpr ⟨(h_at_a k).2.2.1, (h_at_a k).2.2.2⟩).mono
            (L.win_le_tap (hqRad.tilt herr_pos.le) h_err_le)
        -- (4) `Mmat * pertZRed c r`
        have hM_has : W.Has (L.win (F.casc c).sec .id 0 ((F.casc c).pertQ R₁ (F₀ c) (A₀ c) S t.castSucc i))
            (∑ k : Fin (F.casc c).m, fun j ω => L.red j (Mmat j.1 c t i k) *
              pertZRed c r (Nat.le_of_succ_le hr) j (z j ω) k) := by
          refine World.has_sum fun k _ => ?_
          -- Common extraSet inequality: for `r ∈ extraSet t i`, `h_{ti} - (pertD (t+1) i - R₁)/r ≤ pertT (t+1) k r`!
          have hextra_step (r : ℝ) (hr_pos : 0 < r) (hm : r ∈ (F.casc c).extraSet S (A₀ c) t.castSucc i) :
              (F.casc c).level S t.castSucc i - ((F.casc c).pertD (Δ c) S t.succ i - R₁) / r ≤
                (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S t.succ k r := by
            have hge : (F.casc c).r₀ ≤ r := (F.casc c).extraSet_ge_r₀ hm
            have hlt_up : r < (F.casc c).l t.succ i / (1 + A₀ c / S) := by
              simp only [CascadeSpec.extraSet, Fin.lastCases_castSucc, Set.mem_sdiff, Set.mem_Icc] at hm
              have hnot : r ∉ Set.Icc ((F.casc c).l t.succ i / (1 + A₀ c / S))
                  ((F.casc c).l t.succ i * (1 + A₀ c / S)) := fun h => hm.2 (Set.mem_iUnion.mpr ⟨t.succ, h⟩)
              simp only [Set.mem_Icc, not_and_or, not_le] at hnot
              rcases hnot with h1 | h1
              · exact h1
              · exfalso
                have h2 : (F.casc c).l t.succ i ≤ (F.casc c).l t.succ i * (1 + A₀ c / S) :=
                  le_mul_of_one_le_right ((F.casc c).l_pos_all t.succ i).le (by linarith [div_pos (hA₀_pos c) hS0])
                linarith only [hm.1.2, h1, h2]
            have hpos1 : 0 < 1 + A₀ c / S := by have := hA₀_pos c; positivity
            have hmargin : A₀ c < S * ((F.casc c).l t.succ i / r - 1) := by
              have h1 : 1 + A₀ c / S < (F.casc c).l t.succ i / r := by
                rw [lt_div_iff₀ hr_pos]; linarith [(lt_div_iff₀ hpos1).mp hlt_up]
              have h2 := mul_lt_mul_of_pos_left (show A₀ c / S < (F.casc c).l t.succ i / r - 1 by linarith) hS0
              rwa [mul_div_cancel₀ _ hS0.ne'] at h2
            have hnl_step : (F.casc c).nodeLevel S t.castSucc - (F.casc c).nodeLevel S t.succ = S := by
              unfold CascadeSpec.nodeLevel; simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
            have hΔ_bd : |Δ c t.succ i| ≤ ΔMax c := by
              have h1 : |Δ c t.succ i| ≤ ∑ k' : Fin (F.casc c).m, |Δ c t.succ k'| :=
                Finset.single_le_sum (f := fun k' : Fin (F.casc c).m => |Δ c t.succ k'|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
              exact h1.trans (Finset.single_le_sum (f := fun j' : Fin ((F.casc c).n + 1) =>
                ∑ k' : Fin (F.casc c).m, |Δ c j' k'|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ t.succ))
            have hΔr : (-(Δ c t.succ i) + R₁) / r ≤ (ΔMax c + R₁) / (F.casc c).r₀ := by
              have h1 : -(Δ c t.succ i) + R₁ ≤ ΔMax c + R₁ := by linarith [(abs_le.mp hΔ_bd).1]
              exact (div_le_div_of_nonneg_right h1 hr_pos.le).trans
                (div_le_div_of_nonneg_left (by have := abs_nonneg (Δ c t.succ i); linarith) (F.casc c).r₀_pos hge)
            have hle_P : (F.casc c).level S t.castSucc i - ((F.casc c).pertD (Δ c) S t.succ i - R₁) / r ≤
                (F.casc c).pertP R₁ (F₀ c) S t.succ k r := by
              unfold CascadeSpec.pertP
              rw [ite_eq_right (not_lt.mpr hge)]
              simp only [CascadeSpec.level, Fin.lastCases_castSucc, CascadeSpec.pertD, CascadeSpec.dEdge,
                Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
              have hrew : (F.casc c).nodeLevel S t.castSucc + (F.casc c).top t i -
                  (S * (F.casc c).l t.succ i + Δ c t.succ i - R₁) / r =
                  (F.casc c).nodeLevel S t.succ - S * ((F.casc c).l t.succ i / r - 1) +
                    (F.casc c).top t i + (-(Δ c t.succ i) + R₁) / r := by
                have : (S * (F.casc c).l t.succ i + Δ c t.succ i - R₁) / r =
                    S * ((F.casc c).l t.succ i / r) - (-(Δ c t.succ i) + R₁) / r := by ring
                linarith only [hnl_step, this]
              rw [hrew]
              have hpi_nn : 0 ≤ R₁ * ((F.casc c).piNext t.succ k : ℝ) / r := by positivity
              have ht_bd := (abs_le.mp ((F.casc c).abs_top_le_topBound t i)).2
              have hR_le : R₁ / (F.casc c).r₀ ≤ 2 * R₁ * ((F.casc c).m : ℝ) / (F.casc c).r₀ := by
                have hm1 : (1 : ℝ) ≤ ((F.casc c).m : ℝ) := by exact_mod_cast (F.casc c).m_pos
                exact div_le_div_of_nonneg_right (by nlinarith) (F.casc c).r₀_pos.le
              have hA_big : F₀ c + (F.casc c).topBound + (ΔMax c + R₁) / (F.casc c).r₀ ≤ A₀ c := by
                have hr₀_pos := (F.casc c).r₀_pos
                dsimp only [A₀]
                have hF_nn : 0 ≤ F₀ c := by
                  have := (F.casc c).topBound_pos; have : 0 ≤ R₁ * ((F.casc c).m : ℝ) / (F.casc c).r₀ := by positivity
                  linarith [hF₀ c]
                have hD_nn : 0 ≤ ΔMax c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
                have hdiv_eq : (2 * R₁ * ((F.casc c).m : ℝ) + ΔMax c) / (F.casc c).r₀ =
                    2 * R₁ * ((F.casc c).m : ℝ) / (F.casc c).r₀ + ΔMax c / (F.casc c).r₀ := by ring
                have hdiv_eq2 : (ΔMax c + R₁) / (F.casc c).r₀ = ΔMax c / (F.casc c).r₀ + R₁ / (F.casc c).r₀ := by ring
                linarith only [hF_nn, (F.casc c).topBound_pos, hD_nn, hR_le, hdiv_eq, hdiv_eq2,
                  show 0 ≤ ΔMax c / (F.casc c).r₀ by positivity, show 0 ≤ R₁ / (F.casc c).r₀ by positivity]
              linarith only [hmargin, hΔr, hpi_nn, ht_bd, hA_big]
            exact hle_P.trans (((F.casc c).pertP_le_pertQ hR₁_pos.le (hF₀ c) t.succ k r).trans
              ((F.casc c).pertQ_le_pertT t.succ k r))
          by_cases hki : k = i
          · subst k
            have hval_diag : L.Val (fun j => L.red j (Mmat j.1 c t i i))
                ((F.casc c).pertD (Δ c) S t.succ i) := by
              refine ⟨fun m => Mmat m c t i i, .of_forall fun m => ⟨hM_O c t i i m,
                ne_zero_of_map ((hM_diag m c t i).trans_ne (Real.exp_pos _).ne')⟩,
                .of_forall fun _ => rfl, ?_⟩
              refine tendsto_const_nhds.congr fun m => ?_
              rw [hM_diag, Real.log_exp, neg_neg, mul_div_cancel₀ _ (L.b_pos m).ne']
            rw [← ScaledModel.view_full]
            refine ScaledModel.has_view_scale hqRad hval_diag ?_
            rw [ScaledModel.view_full]
            refine (hprev_T i).mono (L.win_mono (hqRad.tilt ((hc_alg c).2.2.2.1 t.succ i).le)
              (hrad_T c t.succ i) fun r hr_pos => ?_)
            refine max_le ((hrad_T c t.succ i).le hr_pos) ?_
            unfold CascadeSpec.pertQ
            split_ifs with hm
            · refine le_trans ?_ (hextra_step r hr_pos hm)
              have : 0 ≤ R₁ / r := div_nonneg hR₁_pos.le hr_pos.le
              rw [sub_div]; linarith
            · unfold CascadeSpec.pertP CascadeSpec.pertT
              split_ifs with hlt
              · have : 0 ≤ (F.casc c).pertD (Δ c) S t.succ i / r :=
                  div_nonneg ((hc_alg c).2.2.2.1 t.succ i).le hr_pos.le
                linarith
              · refine le_max_right _ _
          · -- Off-diagonal `k ≠ i`: use `has_win_mul_lt` with `d_ik = max D_i D_k - R₁ > 0`!
            let d_ik : ℝ := max ((F.casc c).pertD (Δ c) S t.succ i) ((F.casc c).pertD (Δ c) S t.succ k) - R₁
            have hd_pos : 0 < d_ik := (hc_alg c).2.2.2.2.1 t i k
            refine has_win_mul_lt hqRad hd_pos (fun m => Mmat m c t i k)
              (fun m => (hM_off m c t i k (Ne.symm hki)).trans_lt (Real.exp_lt_exp.mpr
                (neg_lt_neg (div_lt_div_of_pos_right (by dsimp only [d_ik, R₁]; linarith) (L.b_pos m))))) ?_
            refine (hprev_T k).mono (L.win_mono (hqRad.tilt hd_pos.le) (hrad_T c t.succ k) fun r hr_pos => ?_)
            refine max_le ((hrad_T c t.succ k).le hr_pos) ?_
            unfold CascadeSpec.pertQ
            split_ifs with hm
            · refine le_trans ?_ (hextra_step r hr_pos hm)
              have hle : (F.casc c).pertD (Δ c) S t.succ i - R₁ ≤ d_ik :=
                sub_le_sub_right (le_max_left _ _) R₁
              have := div_le_div_of_nonneg_right hle hr_pos.le
              linarith
            · unfold CascadeSpec.pertP CascadeSpec.pertT
              split_ifs with hlt
              · have : 0 ≤ d_ik / r := div_nonneg hd_pos.le hr_pos.le
                linarith
              · refine le_trans ?_ (le_max_right _ _)
                simp only [CascadeSpec.pertPPrev, Fin.cases_succ]
                -- Need `R₁ * (π(i) - π(k)) / r - d_ik / r ≤ -pertD k / r`, i.e., `pertD k + R₁ * (π(i) - π(k)) ≤ d_ik`!
                have hrank : (F.casc c).pertD (Δ c) S t.succ k +
                    R₁ * (((F.casc c).piNext t.castSucc i : ℝ) - ((F.casc c).piNext t.castSucc k : ℝ)) ≤ d_ik := by
                  simp only [CascadeSpec.piNext, Fin.lastCases_castSucc]
                  have hne_l : (F.casc c).l t.succ i ≠ (F.casc c).l t.succ k :=
                    fun heq => hki ((F.casc c).l_inj t.succ heq).symm
                  rcases lt_or_gt_of_ne hne_l with hik | hki_l
                  · have hlt_rk : (F.casc c).edgeRank t.succ i < (F.casc c).edgeRank t.succ k :=
                      (F.casc c).edgeRank_lt_of_lt t.succ hik
                    have hdiff : (((F.casc c).edgeRank t.succ i : ℝ) - ((F.casc c).edgeRank t.succ k : ℝ)) ≤ -1 := by
                      have : (F.casc c).edgeRank t.succ i + 1 ≤ (F.casc c).edgeRank t.succ k := hlt_rk
                      have : ((F.casc c).edgeRank t.succ i : ℝ) + 1 ≤ ((F.casc c).edgeRank t.succ k : ℝ) := by
                        exact_mod_cast this
                      linarith
                    have hmul : R₁ * (((F.casc c).edgeRank t.succ i : ℝ) - ((F.casc c).edgeRank t.succ k : ℝ)) ≤ -R₁ := by
                      nlinarith
                    have hle_max : (F.casc c).pertD (Δ c) S t.succ k - R₁ ≤ d_ik :=
                      sub_le_sub_right (le_max_right _ _) R₁
                    linarith only [hmul, hle_max]
                  · have hgap := (hc_alg c).2.2.2.2.2.1 t i k hki_l
                    have hpi_le : ((F.casc c).edgeRank t.succ i : ℝ) - ((F.casc c).edgeRank t.succ k : ℝ) ≤
                        ((F.casc c).m : ℝ) := by
                      have h1 : ((F.casc c).edgeRank t.succ i : ℝ) ≤ ((F.casc c).m : ℝ) := by
                        exact_mod_cast (F.casc c).edgeRank_le t.succ i
                      have h2 : (0 : ℝ) ≤ ((F.casc c).edgeRank t.succ k : ℝ) := Nat.cast_nonneg _
                      linarith
                    have hle_max : (F.casc c).pertD (Δ c) S t.succ i - R₁ ≤ d_ik :=
                      sub_le_sub_right (le_max_left _ _) R₁
                    nlinarith
                have hdiv := div_le_div_of_nonneg_right hrank hr_pos.le
                have hrew1 : ((F.casc c).pertD (Δ c) S t.succ k +
                    R₁ * (((F.casc c).piNext t.castSucc i : ℝ) - ((F.casc c).piNext t.castSucc k : ℝ))) / r =
                    (F.casc c).pertD (Δ c) S t.succ k / r +
                      R₁ * ((F.casc c).piNext t.castSucc i : ℝ) / r -
                      R₁ * ((F.casc c).piNext t.castSucc k : ℝ) / r := by ring
                linarith only [hdiv, hrew1]
        exact ((ha_i.add hP_has).add hQ_has).add hM_has
      have hstep : (cascStep c (r + 1) hr).UB
          (Finset.univ.sup fun i : Fin (F.casc c).m =>
            (L.win (F.casc c).sec .id 0
              ((F.casc c).pertQ R₁ (F₀ c) (A₀ c) S t.castSucc i)).read
                (fun j x => pertZRed c (r + 1) hr j x i))
          (∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
            (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S t.castSucc i r -
            (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S t.castSucc i r)) :=
        Read.ub_finset_sup fun i _ => by
          rw [← hdefect_TQ c t.castSucc i]
          exact Probe.read_ub (hpertZRed_typed c (r + 1) hr i) _ _
      have hub_step : (cascStage c (r + 1)).UB (cascStage c r)
          (∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
            (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S t.castSucc i r -
            (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S t.castSucc i r)) := by
        rw [hstage_eq]
        exact (hstep.sup_left (cascStage c r)).mono le_rfl (sup_le le_rfl hQ_le)
      have hub_tot := hub_step.trans hub_prev
      have hsum_eq :
          (∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
            (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S t.castSucc i r -
            (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S t.castSucc i r)) +
          (∑ k : Fin ((F.casc c).n + 1),
            if (F.casc c).n - r ≤ k.val then
              ∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
                (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
                (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r)
            else 0) =
          ∑ k : Fin ((F.casc c).n + 1),
            if (F.casc c).n - (r + 1) ≤ k.val then
              ∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
                (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
                (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r)
            else 0 := by
        rw [add_comm]
        have hsplit (k : Fin ((F.casc c).n + 1)) :
            (if (F.casc c).n - (r + 1) ≤ k.val then
              ∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
                (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
                (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r) else 0) =
            (if (F.casc c).n - r ≤ k.val then
              ∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
                (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
                (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r) else 0) +
            (if k = t.castSucc then
              ∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec (fun r =>
                (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S t.castSucc i r -
                (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S t.castSucc i r) else 0) := by
          by_cases hk : k = t.castSucc
          · subst hk
            have h1 : (F.casc c).n - (r + 1) ≤ t.castSucc.val := by simp [t]
            have h2 : ¬ ((F.casc c).n - r ≤ t.castSucc.val) := by simp [t]; omega
            rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left rfl, zero_add]
          · have hne : k.val ≠ (F.casc c).n - (r + 1) := fun h => hk (Fin.ext h)
            have hiff : (F.casc c).n - (r + 1) ≤ k.val ↔ (F.casc c).n - r ≤ k.val := by omega
            rw [ite_eq_right hk, add_zero, if_congr hiff rfl rfl]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [← hsum_eq]
      exact ⟨hH_le, hT_has, hub_tot⟩
  -- 4. Combine across all cascades `c : C` and ordinary sensors!
  let allStage : Read L.series fullEnv :=
    H_base ⊔ Finset.univ.sup fun c : C => cascStage c (F.casc c).n
  let pertExcess : Asymptotic L.U :=
    ∑ c : C, ∑ k : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
      Sensor.toll L (F.casc c).sec (fun r =>
        (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
        (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r)
  have hall_ub : allStage.UB H_base pertExcess := by
    have hsup : (Finset.univ.sup fun c : C => cascStage c (F.casc c).n).UB
        (Finset.univ.sup fun _ : C => H_base) pertExcess :=
      Read.ub_finset_sup fun c _ => by
        have h := (hcascStage_ub c (F.casc c).n le_rfl).2.2
        simpa only [Nat.sub_self, Nat.zero_le, ↓reduceIte] using h
    exact (hsup.sup_left H_base).mono le_rfl (sup_le le_rfl (Finset.sup_le fun _ _ => le_rfl))
  have hcap_le_all : transcriptPert R_ord.cap ≤ allStage := by
    refine Read.le_iff.mpr fun W z hz => ?_
    have hHz : W.Sees H_base z := (World.sees_sup.mp hz).1
    obtain ⟨hbase, ho_ch, _, _, _⟩ := hsees_Hbase hHz
    obtain ⟨hb, hy⟩ := World.sees_prod.mp hbase
    obtain ⟨hy_o, _⟩ := World.sees_prod.mp hy
    refine World.sees_sup.mpr ⟨World.sees_sup.mpr ⟨hbase, ?_⟩, ?_⟩
    · -- Ordinary send at `R_ord.cap`
      refine World.sees_finset_sup.mpr ⟨hbase.assigns, fun i _ =>
        World.sees_finset_sup.mpr ⟨hbase.assigns, fun a _ =>
          (World.sees_read (hoMix_typed i)).mpr ⟨hbase.assigns, ?_⟩⟩⟩
      have hpages_o : W.Sees (R_ord.pages false) (fun j ω => (z j ω).1) :=
        (R_ord.sees_pages false).mpr ⟨hb, ho_ch⟩
      have hmix_eq : (fun j ω => oMix i j (z j ω)) =
          R_ord.sMix W (fun j ω => (z j ω).1) i + R_ord.nMix W (fun j ω => (z j ω).2.1) i := by
        funext j ω; simp [oMix, Mux.Schedule.Run.mix, Mux.Schedule.Run.sMix,
          Mux.Schedule.Run.nMix, Mux.Schedule.Run.nBlock]
      rw [hmix_eq]
      exact (R_ord.signal_upper hpages_o i a).add (R_ord.auto_cap hy_o i a)
    · -- Perturbed cascade send `cSendPert`: `pFull c i r ≤ pertT c 0 i r` for all `r > 0`!
      refine World.sees_finset_sup.mpr ⟨hbase.assigns, fun c _ =>
        World.sees_finset_sup.mpr ⟨hbase.assigns, fun i _ =>
          (World.sees_read (hpertZRed_typed c (F.casc c).n le_rfl i)).mpr ⟨hbase.assigns, ?_⟩⟩⟩
      have hsc : W.Sees (cascStage c (F.casc c).n) z :=
        (World.sees_finset_sup.mp (World.sees_sup.mp hz).2).2 c (Finset.mem_univ _)
      have hT0 := (hcascStage_ub c (F.casc c).n le_rfl).2.1 hsc i
      have h0_eq : (⟨(F.casc c).n - (F.casc c).n, by omega⟩ : Fin ((F.casc c).n + 1)) = 0 :=
        Fin.ext (Nat.sub_self _)
      rw [h0_eq] at hT0
      refine hT0.mono (L.win_mono (Profile.Radial.hinge 0 (S ^ 2) ((hc_alg c).2.2.2.1 0 i))
        (hrad_T c 0 i) fun r hr_pos => ?_)
      dsimp only [pFull]
      unfold CascadeSpec.pertT
      split_ifs with hlt
      · refine max_le le_rfl ?_
        have h1 := (hc_alg c).2.2.2.2.2.2.2 i
        have h2 : S ^ 2 * r < (F.casc c).pertD (Δ c) S 0 i := by
          have : S ^ 2 * r ≤ S ^ 2 * (F.casc c).r₀ := mul_le_mul_of_nonneg_left hlt.le (sq_nonneg S)
          linarith
        have h3 : S ^ 2 < (F.casc c).pertD (Δ c) S 0 i / r := (lt_div_iff₀ hr_pos).mpr h2
        linarith
      · refine max_le ((hrad_T c 0 i).le hr_pos |> fun h => by
          unfold CascadeSpec.pertT at h; rw [ite_eq_right hlt] at h; exact h) ?_
        exact le_max_right _ _
  have ho_ub : (oSend R_ord.full).UB (oSend R_ord.cap) R_ord.excess :=
    Read.ub_finset_sup fun i _ => Read.ub_finset_sup fun a _ =>
      (Probe.read_ub (hoMix_typed i) _ _).weaken
        (Sensor.toll_resid L (WindowPrice.Mux.Schedule.Run.focus F.ordMux i a) (R_ord.ok.curve i a)).le
  have hfull_ub : (transcriptPert R_ord.full).UB (transcriptPert R_ord.cap) R_ord.excess :=
    ((ho_ub.sup_left combBase).sup_right cSendPert)
  have hcost_pert_ub : (transcriptPert R_ord.full).cost ≤
      hybridPages.cost + R_ord.noiseBase.cost + cascNoiseBase.cost + R_ord.excess + pertExcess := by
    have h1 := (hfull_ub.cost).trans (add_le_add ((Read.cost_mono hcap_le_all).trans hall_ub.cost) le_rfl)
    rw [Read.prod_cost, Read.prod_cost] at h1
    exact h1.trans_eq (by abel)
  -- 5. Bound `hybridPages.cost - R_ord.pageBill - combCost ≤ const L.U (S_ord.error S false)`!
  have hhybrid_cost : hybridPages.cost - R_ord.pageBill - const L.U (F.combCost L δ_ord) ≤
      const L.U (S_ord.error S false) := by
    have htarget_eq (s : J) : hybridPageRead S_ord.target s = F.sheetRead L δ_ord s := by
      dsimp only [hybridPageRead, sheetRead]
      refine congrArg₂ (· ⊔ ·) (congrArg ((F.tap s).read L.series A ⊔ ·) ?_) ?_
      · refine Finset.sup_congr rfl fun i _ => Finset.sup_congr rfl fun k _ => ?_
        split_ifs <;> rfl
      · refine Finset.sup_congr rfl fun c _ => Finset.sup_congr rfl fun t _ => ?_
        split_ifs
        · refine Finset.sup_congr rfl fun i _ => ?_
          change (L.win (F.casc c).sec .id 0 ((F.casc c).target t i)).read _ =
            (L.view (.full (F.casc c).sec) .id 0 (((F.casc c).band t i).lid 0 ((F.casc c).top t i) 0)).read _
          rw [ScaledModel.view_full]; rfl
        · rfl
    have hs_nn (s : J) : 0 ≤ F.off s * S :=
      mul_nonneg (F.off_pos s).le hS0.le
    rw [Read.pi_cost]
    have hpi_split : (∑ s : J, ((hybridPageRead (S_ord.depth S false) s).raise (F.off s * S)).cost) =
        (∑ s : J, (hybridPageRead (S_ord.depth S false) s).cost) + R_ord.pageBill := by
      have hpb : (∑ s : J, const L.U (A.drift (up (F.off s * S)))) = R_ord.pageBill := by
        simp [Mux.Schedule.Run.pageBill, Mux.Schedule.raiseBy, S_ord, off]
      rw [← hpb, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Read.cost_raise _ (hs_nn s), Read.cost_tap_drift (hs_nn s), Asymptotic.mk_const]
    rw [hpi_split, add_sub_cancel_right, ← (F.combCost_eq L δ_ord).symm]
    have hsum_t : (∑ s : J, (F.sheetRead L δ_ord s).cost) = ∑ s : J, (hybridPageRead S_ord.target s).cost :=
      Finset.sum_congr rfl fun s _ => congrArg Read.cost (htarget_eq s).symm
    rw [hsum_t, sub_le_iff_le_add']
    dsimp only [Mux.Schedule.error]
    simp only [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => Read.UB.cost ?_
    dsimp only [hybridPageRead]
    have h1 : (Finset.univ.sup fun i : D =>
        Finset.univ.sup fun k : Fin N_ord =>
          if F.ordMux.page i k = s then
            (L.view (F.ordMux.win i).cut .id 0 (S_ord.depth S false i k)).read (R_ord.sig i)
          else ⊥).UB
        (Finset.univ.sup fun i : D =>
          Finset.univ.sup fun k : Fin N_ord =>
            if F.ordMux.page i k = s then
              (L.view (F.ordMux.win i).cut .id 0 (S_ord.target i k)).read (R_ord.sig i)
            else ⊥)
        (∑ i : D, ∑ k : Fin N_ord, const L.U (S_ord.slotErr S false i k)) :=
      Read.ub_finset_sup fun i _ => Read.ub_finset_sup fun k _ => by
        split_ifs
        · exact (Probe.read_ub (R_ord.sig_typed i) _ _).weaken
            (Sensor.slot_defect L _ (hord_ok.window false i k) ((F.ordMux.band i k).window_lid ..))
        · exact (Read.ub_refl _).weaken (Asymptotic.const_nonneg.mpr
            (mul_nonneg measureReal_nonneg (integral_nonneg fun _ => abs_nonneg _)))
    exact (h1.sup_left ((F.tap s).read L.series A)).sup_right _
  -- 6. Evaluate `pertExcess - cExcess` via `Bose.tends_μ` + `hc_int`!
  let cExcess : Asymptotic L.U :=
    ∑ c : C, ∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec ((F.casc c).curve S i).resid
  have hpert_sub_cExcess : pertExcess - cExcess ≤
      const L.U ((-∑ c : C, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
        (F.casc c).sec.mass * Δ c j i / (F.casc c).l j i) + ε / 4) := by
    have hcol_lim (c : C) (i : Fin (F.casc c).m) :
        (∑ k : Fin ((F.casc c).n + 1), Sensor.toll L (F.casc c).sec (fun r =>
          (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
          (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r)) -
          Sensor.toll L (F.casc c).sec ((F.casc c).curve S i).resid =
        const L.U ((F.casc c).sec.mass * ∫ r, ((∑ k : Fin ((F.casc c).n + 1),
          ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
            (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r)) -
          ((F.casc c).curve S i).resid r) ∂logHaar) := by
      unfold Sensor.toll
      rw [← mk_sum, ← mk_sub, mk_eq_const]
      have htends := Bose.tends_μ L.lab (F.casc c).sec L.tendsto_b (hc_int c i).1
      -- Lift along `L.U = tensor L.u (LocalModel.U L.B)`!
      have hconv : Tendsto (fun k : L.ι =>
          (∑ j : Fin ((F.casc c).n + 1), ∫ r, ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S j i r -
            (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S j i r) ∂(L.lab k.1).μ (F.casc c).sec (L.b k.1)) -
          ∫ r, ((F.casc c).curve S i).resid r ∂(L.lab k.1).μ (F.casc c).sec (L.b k.1)) L.U
          (𝓝 ((F.casc c).sec.mass * ∫ r, ((∑ j : Fin ((F.casc c).n + 1),
            ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S j i r -
              (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S j i r)) -
            ((F.casc c).curve S i).resid r) ∂logHaar)) := by
        have hcomp : Tendsto (fun k : L.ι =>
            ∫ r, ((∑ j : Fin ((F.casc c).n + 1),
              ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S j i r -
                (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S j i r)) -
              ((F.casc c).curve S i).resid r) ∂(L.lab k.1).μ (F.casc c).sec (L.b k.1)) L.U
            (𝓝 ((F.casc c).sec.mass * ∫ r, ((∑ j : Fin ((F.casc c).n + 1),
              ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S j i r -
                (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S j i r)) -
              ((F.casc c).curve S i).resid r) ∂logHaar)) :=
          htends.comp (show Tendsto (fun k : L.ι => k.1) L.U L.u from by
            intro s hs
            exact L.eventually_iff.mpr (Filter.Eventually.mono hs fun _ hm => .of_forall fun _ => hm))
        refine hcomp.congr fun k => ?_
        have hint_tq (j : Fin ((F.casc c).n + 1)) :
            Integrable (fun r => (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S j i r -
              (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S j i r)
              ((L.lab k.1).μ (F.casc c).sec (L.b k.1)) :=
          (Sensor.integral_ready _ _ _ (hrad_T c j i)).sub (Sensor.integral_ready _ _ _ (hrad_Q c j i))
        rw [integral_sub (integrable_finsetSum _ fun j _ => hint_tq j)
            (Sensor.integral_ready _ _ _ (hc_cur c i).radial_resid),
          integral_finsetSum _ fun j _ => hint_tq j]
      exact hconv
    dsimp only [pertExcess, cExcess]
    rw [← Finset.sum_sub_distrib]
    have hrew : (∑ c : C, ((∑ k : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
          Sensor.toll L (F.casc c).sec (fun r =>
            (F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
            (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r)) -
        ∑ i : Fin (F.casc c).m, Sensor.toll L (F.casc c).sec ((F.casc c).curve S i).resid)) =
        const L.U (∑ c : C, ∑ i : Fin (F.casc c).m, (F.casc c).sec.mass * ∫ r, ((∑ k : Fin ((F.casc c).n + 1),
          ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
            (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r)) -
          ((F.casc c).curve S i).resid r) ∂logHaar) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib, map_sum]
      exact Finset.sum_congr rfl fun i _ => hcol_lim c i
    rw [hrew, Asymptotic.const_le]
    have h1 : (∑ c : C, ∑ i : Fin (F.casc c).m, (F.casc c).sec.mass * ∫ r, ((∑ k : Fin ((F.casc c).n + 1),
          ((F.casc c).pertT (Δ c) R₁ (F₀ c) (A₀ c) S k i r -
            (F.casc c).pertQ R₁ (F₀ c) (A₀ c) S k i r)) -
          ((F.casc c).curve S i).resid r) ∂logHaar) ≤
        ∑ c : C, ∑ i : Fin (F.casc c).m, (F.casc c).sec.mass *
          ((-∑ k : Fin ((F.casc c).n + 1), Δ c k i / (F.casc c).l k i) + ε_col) :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hc_int c i).2 measureReal_nonneg
    refine h1.trans ?_
    have hsplit : (∑ c : C, ∑ i : Fin (F.casc c).m, (F.casc c).sec.mass *
        ((-∑ k : Fin ((F.casc c).n + 1), Δ c k i / (F.casc c).l k i) + ε_col)) =
        (-∑ c : C, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
          (F.casc c).sec.mass * Δ c j i / (F.casc c).l j i) +
        (∑ c : C, ((F.casc c).m : ℝ) * (F.casc c).sec.mass) * ε_col := by
      have h1 (c : C) : (∑ i : Fin (F.casc c).m, (F.casc c).sec.mass *
          ((-∑ k : Fin ((F.casc c).n + 1), Δ c k i / (F.casc c).l k i) + ε_col)) =
          -(∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
            (F.casc c).sec.mass * Δ c j i / (F.casc c).l j i) +
          ((F.casc c).m : ℝ) * (F.casc c).sec.mass * ε_col := by
        have hstep : ∀ i : Fin (F.casc c).m, (F.casc c).sec.mass *
            ((-∑ k : Fin ((F.casc c).n + 1), Δ c k i / (F.casc c).l k i) + ε_col) =
            -(∑ k : Fin ((F.casc c).n + 1), (F.casc c).sec.mass * Δ c k i / (F.casc c).l k i) +
            (F.casc c).sec.mass * ε_col := fun i => by
          rw [mul_add, mul_neg, Finset.mul_sum]
          congr 2
          exact Finset.sum_congr rfl fun k _ => (mul_div_assoc ..).symm
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_comm,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
    rw [hsplit]
    refine add_le_add le_rfl ?_
    have hleM : (∑ c : C, ((F.casc c).m : ℝ) * (F.casc c).sec.mass) ≤ M_mass := by
      dsimp only [M_mass]; linarith
    calc (∑ c : C, ((F.casc c).m : ℝ) * (F.casc c).sec.mass) * ε_col
        ≤ M_mass * ε_col := mul_le_mul_of_nonneg_right hleM hε_col_pos.le
      _ = ε / 4 := by dsimp only [ε_col]; field_simp [hM_mass_pos.ne']
  -- 7. Combine with `backing` and `hadj`!
  let backing : Asymptotic L.u :=
    Asymptotic.mk L.u fun k =>
      (∑ s : J, A.drift (up (F.off s * S))) +
      (∑ u : F.ordMux.Noise, (Env.atom u.2.2.val (Seed (b k))).drift (up (F.ordMux.level 1 S u))) +
      (∑ u : F.CascNoise, (Env.atom (F.casc u.1).sec (Seed (b k))).drift (up (F.cascLevel S u))) +
      (∑ i : D, ∑ a : F.ordMux.Piece i, ∫ r, (S_ord.curve S i a).resid r ∂((L.lab k).μ a.val (L.b k))) +
      (∑ c : C, ∑ i : Fin (F.casc c).m, ∫ r, ((F.casc c).curve S i).resid r ∂((L.lab k).μ (F.casc c).sec (L.b k)))
  have houter_backing : outer L.u (LocalModel.U L.B) backing =
      R_ord.pageBill + R_ord.noiseBase.cost + cascNoiseBase.cost + R_ord.excess + cExcess := by
    rw [outer_mk, Asymptotic.mk_add, Asymptotic.mk_add, Asymptotic.mk_add, Asymptotic.mk_add,
      Mux.Schedule.Run.noiseBase, Read.pi_cost, Read.pi_cost]
    have hpb : (Asymptotic.mk L.U fun _ => ∑ s : J, A.drift (up (F.off s * S))) = R_ord.pageBill := by
      rw [Asymptotic.mk_const, map_sum]
      simp [Mux.Schedule.Run.pageBill, Mux.Schedule.raiseBy, S_ord, off]
    have hnb_o : (Asymptotic.mk L.U fun k =>
        ∑ u : F.ordMux.Noise, (Env.atom u.2.2.val (Seed (b k.1))).drift (up (F.ordMux.level 1 S u))) =
        ∑ u : F.ordMux.Noise, ((⊥ : Read L.series (R_ord.atom u)).raise (F.ordMux.level 1 S u)).cost := by
      rw [mk_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Read.cost_raise _ (R_ord.level_nonneg u), Read.cost_bot, zero_add,
        Read.cost_tap_drift (R_ord.level_nonneg u)]
    have hnb_c : (Asymptotic.mk L.U fun k =>
        ∑ u : F.CascNoise, (Env.atom (F.casc u.1).sec (Seed (b k.1))).drift (up (F.cascLevel S u))) =
        ∑ u : F.CascNoise,
          ((⊥ : Read L.series (fun j => Env.atom (F.casc u.1).sec (Seed (b j.1)))).raise
            (F.cascLevel S u)).cost := by
      rw [mk_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hnn : 0 ≤ F.cascLevel S u := (hc_cur u.1 u.2.2).level u.2.1
      rw [Read.cost_raise _ hnn, Read.cost_bot, zero_add, Read.cost_tap_drift hnn]
    have hex_o : (Asymptotic.mk L.U fun k =>
        ∑ i : D, ∑ a : F.ordMux.Piece i, ∫ r, (S_ord.curve S i a).resid r ∂((L.lab k.1).μ a.val (L.b k.1))) =
        R_ord.excess := by
      rw [mk_sum]; refine Finset.sum_congr rfl fun i _ => by rw [mk_sum]; rfl
    have hex_c : (Asymptotic.mk L.U fun k =>
        ∑ c : C, ∑ i : Fin (F.casc c).m, ∫ r, ((F.casc c).curve S i).resid r ∂((L.lab k.1).μ (F.casc c).sec (L.b k.1))) =
        cExcess := by
      rw [mk_sum]; refine Finset.sum_congr rfl fun c _ => by rw [mk_sum]; rfl
    rw [hpb, hnb_o, hnb_c, hex_o, hex_c]
  have hadj_eq : F.combBaseline S L b - backing = const L.u (ordSchedAdjustment S_ord S) := by
    unfold combBaseline
    dsimp only [backing]
    rw [← mk_sub, mk_eq_const]
    have hdiff (k : L.I) :
        F.combBaseCost S (b k) (fun I => (L.lab k).μ I (L.b k)) -
          ((∑ s : J, A.drift (up (F.off s * S))) +
          (∑ u : F.ordMux.Noise, (Env.atom u.2.2.val (Seed (b k))).drift (up (F.ordMux.level 1 S u))) +
          (∑ u : F.CascNoise, (Env.atom (F.casc u.1).sec (Seed (b k))).drift (up (F.cascLevel S u))) +
          (∑ i : D, ∑ a : F.ordMux.Piece i, ∫ r, (S_ord.curve S i a).resid r ∂((L.lab k).μ a.val (L.b k))) +
          (∑ c : C, ∑ i : Fin (F.casc c).m, ∫ r, ((F.casc c).curve S i).resid r ∂((L.lab k).μ (F.casc c).sec (L.b k)))) =
        ∑ i : D, ∑ a : F.ordMux.Piece i,
          ((∫ r, (F.ordMux.curve 1 S 0 i a).resid r ∂((L.lab k).μ a.val (L.b k))) -
            (∫ r, (S_ord.curve S i a).resid r ∂((L.lab k).μ a.val (L.b k)))) := by
      unfold combBaseCost
      simp only [Finset.sum_sub_distrib]
      abel
    simp_rw [hdiff]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ =>
      ordSched_zoom_reduction hord_ok L i a
  let Δsum : ℝ := ∑ c : C, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
    (F.casc c).sec.mass * Δ c j i / (F.casc c).l j i
  have hmain : F.pertRaw S L b e σ conjK z_ord V0 Mmat Pmat Qmat - backing -
      const L.u (F.combCost L δ_ord - Δsum) ≤ const L.u (ε / 2) := by
    rw [← outer_le (v := LocalModel.U L.B), map_sub, map_sub, outer_const, outer_const,
      ← hcost_pert_full, houter_backing]
    have hrew : (hybridPages.cost + R_ord.noiseBase.cost + cascNoiseBase.cost + R_ord.excess + pertExcess) -
        (R_ord.pageBill + R_ord.noiseBase.cost + cascNoiseBase.cost + R_ord.excess + cExcess) -
        const L.U (F.combCost L δ_ord - Δsum) =
        (hybridPages.cost - R_ord.pageBill - const L.U (F.combCost L δ_ord)) +
        (pertExcess - cExcess + const L.U Δsum) := by
      simp only [map_sub]; abel
    have hstep1 : (transcriptPert R_ord.full).cost -
        (R_ord.pageBill + R_ord.noiseBase.cost + cascNoiseBase.cost + R_ord.excess + cExcess) -
        const L.U (F.combCost L δ_ord - Δsum) ≤
        (hybridPages.cost - R_ord.pageBill - const L.U (F.combCost L δ_ord)) +
        (pertExcess - cExcess + const L.U Δsum) := by
      rw [← hrew]
      exact sub_le_sub_right (sub_le_sub_right hcost_pert_ub _) _
    have hstep2 : pertExcess - cExcess + const L.U Δsum ≤ const L.U (ε / 4) := by
      have h1 := add_le_add hpert_sub_cExcess (le_refl (const L.U Δsum))
      refine h1.trans_eq ?_
      rw [← map_add]
      congr 1; dsimp only [Δsum]; ring
    have hstep3 := add_le_add (hhybrid_cost.trans (Asymptotic.const_le.mpr hord_e)) hstep2
    refine hstep1.trans (hstep3.trans_eq ?_)
    rw [← map_add]; congr 1; ring
  rw [sub_eq_iff_eq_add.mp hadj_eq]
  have hrew : F.pertRaw S L b e σ conjK z_ord V0 Mmat Pmat Qmat -
      (const L.u (ordSchedAdjustment S_ord S) + backing) -
      const L.u (F.combCost L δ_ord - F.ordMux.correction v κ β_ord - Δsum) =
      (F.pertRaw S L b e σ conjK z_ord V0 Mmat Pmat Qmat - backing -
        const L.u (F.combCost L δ_ord - Δsum)) +
      const L.u (F.ordMux.correction v κ β_ord - ordSchedAdjustment S_ord S) := by
    simp only [map_sub]; abel
  rw [hrew]
  have hadj_le : const L.u (F.ordMux.correction v κ β_ord - ordSchedAdjustment S_ord S) ≤
      const L.u (ε / 2) := by
    rw [Asymptotic.const_le]
    have hdist : |ordSchedAdjustment S_ord S - F.ordMux.correction v κ β_ord| ≤ ε / 2 :=
      (Real.dist_eq .. ▸ hadj).le
    linarith [(abs_le.mp hdist).1]
  exact (add_le_add hmain hadj_le).trans_eq (by rw [← map_add, add_halves])

end PerturbedSensor

end CascadeFamily

end CascadeSensors

end TwoBand.Archimedean
