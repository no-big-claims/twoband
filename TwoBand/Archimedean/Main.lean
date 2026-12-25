import TwoBand.Archimedean.Dilation
import TwoBand.Archimedean.PolynomialSensor
import TwoBand.Archimedean.Kernel
import TwoBand.Volume.NeutralSub
import TwoBand.Volume.VolumeIneq
import OAI.NumberTheory.Beal.Gauss.Zoom
import OAI.NumberTheory.Beal.WindowProtocol.Main
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.Weighted
import OAI.NumberTheory.Beal.WindowPrice.Existence

/-!
# Theorem A and Mode-R Product Formula Bridge (`spectral-main.tex` §§5.2–5.6)

Wires the compiled `Archimedean` components (`Kernel`, `PolyDeform`, `Cascade`,
`PolynomialSensor`, `Transmission`, `ArithmeticEstimate`, `SensorTransfer`, `Dilation`)
into:

1. **Section 1**: Dilation-invariant `JointSystem K` (reversing `invFactorMean` to match
   `Simplex.family`), Galois complex-conjugation automorphism `conjAut` / `conjInt`,
   local clearing of `Integers v₀`, and `InfinitePlace` expectation identities.
2. **Section 2**: Finite-family cascade + Mode-R product formula (`prop_A1_cascade_pf`,
   Proposition `prop:A1` of `spectral-main.tex` §5.2–5.5).
3. **Section 3**: Simplex dilation & tail removal (`cor_A5_matrix_rule`, Corollary `cor:A5`
   of `spectral-main.tex` §5.6) with full exact-tap and masked-tap lifting.
4. **Section 4**: Joint conjugate-window product formula (`thm_A_joint_adjustable`,
   `thm_A_joint`, `thm_A_joint_asymptotic`, Theorem `thm:A` of `spectral-main.tex` §5.1 & §5.6).
5. **Section 5**: Concrete `TwoBand.Volume.ModeRPFBound` instantiations
   (`modeRPFBound_of_thm_A`, `modeRPFBound_calibrated`, and old-marker archimedean fee bounds).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Archimedean

open Real Filter Topology NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Mean OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators Classical Matrix

/-! ## Section 1 · Dilation-Invariant `JointSystem`, Galois Conjugation, and Local Clearing -/

section JointSystemSetup

/-- Multiplicative inverse on `Factor = ℝ_{>0}`. -/
def factorInv' (s : Factor) : Factor :=
  ⟨s.val⁻¹, inv_pos.mpr s.property⟩

lemma factorInv'_inv (s : Factor) : factorInv' (factorInv' s) = s :=
  Subtype.ext (inv_inv s.val)

lemma factorInv'_mul (s t : Factor) : factorInv' (s * t) = factorInv' s * factorInv' t :=
  Subtype.ext (mul_inv_rev s.val t.val |>.trans (mul_comm _ _))

lemma mul_factorInv'_cancel (s : Factor) : s * factorInv' s = 1 :=
  Subtype.ext (mul_inv_cancel₀ s.property.ne')

lemma factorInv'_mul_cancel (s : Factor) : factorInv' s * s = 1 :=
  Subtype.ext (inv_mul_cancel₀ s.property.ne')

lemma factorInv'_one : factorInv' 1 = 1 :=
  Subtype.ext inv_one

section InvPoolRev

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)

/-- Dilation-invariant frame pairing `invFactorMean` with `factorInv'`, so that copy dilation
`g * x.2.scale s` in `Simplex.family` matches `Pool.frozen Z v₀ (factorInv' (g * x.2.scale s))`
with zero inversion mismatch. -/
def frameInvRev [Profiles] (v₀ : FinPlace K) : Frame K where
  C := TestPrice.mean invFactorMean fun g => (Pool.frozen Z v₀ (factorInv' g)).testPrice
  W v k := if hk : 0 < k then
      TestPrice.mean invFactorMean (fun g => Pool.thermal Z v hk (factorInv' g))
    else (Z.coldLab v).testPrice
  v₀ := v₀
  ι := Factor
  lab g := Pool.frozen Z v₀ (factorInv' g)
  ice := TestPrice.mean_transfer _ (fun _ => ScaledModel.testPrice_at _)
  warm v k hk := by
    rw [dite_eq_left hk]
    exact TestPrice.mean_at _ (fun _ => Pool.thermal_at Z v hk _)

lemma frameInvRev_C_cost [Profiles] (v₀ : FinPlace K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
    (frameInvRev Z v₀).C.cost t =
      invFactorMean (fun g => (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost t) :=
  rfl

lemma frameInvRev_W_cost [Profiles] (v₀ v : FinPlace K) {κ : ℝ} (hk : 0 < κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
    ((frameInvRev Z v₀).W v κ).cost t =
      invFactorMean (fun g => (Pool.thermal Z v hk (factorInv' g)).cost t) := by
  simp [frameInvRev, hk, TestPrice.mean]

lemma stretch_cost_cold' {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {D : Type} [Fintype D] (P : Mux K A Unit D 1) (v₀ : FinPlace K)
    (h : Z.WindowProtocol) (g : Factor) (δ : D → ℝ) :
    (P.stretch g).cost (Z.coldLab v₀) δ = g.val * P.cost (Pool.frozen Z v₀ g) δ := by
  rw [Pool.frozen, (h P).cold_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl

lemma stretch_cost_warm' {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {D : Type} [Fintype D] (P : Mux K A Unit D 1) {v : FinPlace K} {κ : ℝ} (hk : 0 < κ)
    (h : Z.WindowProtocol) (g : Factor) (z : Z.Z v κ) :
    (P.stretch g).cost (Z.thermalLab hk z) 0 = g.val * P.cost (Pool.scaledWarm Z v hk g z) 0 := by
  rw [Pool.scaledWarm, (h P).thermal_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl

omit [NumberField K] in
lemma mux_scale_stretch' {X : Type} {A : Env X} {D : Type} (P : Mux K A Unit D 1)
    (g s : Factor) :
    (P.scale s.val⁻¹ s.val s.property).stretch g = P.stretch (g * factorInv' s) := by
  have htap : ∀ (t : TapList X),
      (t.scale s.val⁻¹).scale g.val = t.scale (g * factorInv' s).val := fun t => by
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

/-- At `g = 1`, `P.stretch 1 = P`, linking dilated solo costs directly to `Pool.frozen (factorInv' d)`. -/
lemma dilate_cost_cold_eq {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {D : Type} [Fintype D] (P : Mux K A Unit D 1) (v₀ : FinPlace K)
    (h : Z.WindowProtocol) (d : Factor) (δ : D → ℝ) :
    d.val * (P.scale d.val⁻¹ d.val d.property).cost (Z.coldLab v₀) δ =
      P.cost (Pool.frozen Z v₀ (factorInv' d)) δ := by
  have h1 : (P.scale d.val⁻¹ d.val d.property).stretch 1 = P.stretch (factorInv' d) := by
    simpa [one_mul] using mux_scale_stretch' P 1 d
  have h2 : (P.scale d.val⁻¹ d.val d.property).stretch 1 = P.scale d.val⁻¹ d.val d.property := by
    unfold Mux.stretch
    simpa using (P.scale d.val⁻¹ d.val d.property).solo_scale_one
  rw [← h2, h1, stretch_cost_cold' Z P v₀ h (factorInv' d) δ]
  change d.val * (d.val⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ d.property.ne', one_mul]

/-- Warm analogue of `dilate_cost_cold_eq`. -/
lemma dilate_cost_warm_eq {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {D : Type} [Fintype D] (P : Mux K A Unit D 1) {v : FinPlace K} {κ : ℝ} (hk : 0 < κ)
    (h : Z.WindowProtocol) (d : Factor) (z : Z.Z v κ) :
    d.val * (P.scale d.val⁻¹ d.val d.property).cost (Z.thermalLab hk z) 0 =
      P.cost (Pool.scaledWarm Z v hk (factorInv' d) z) 0 := by
  have h1 : (P.scale d.val⁻¹ d.val d.property).stretch 1 = P.stretch (factorInv' d) := by
    simpa [one_mul] using mux_scale_stretch' P 1 d
  have h2 : (P.scale d.val⁻¹ d.val d.property).stretch 1 = P.scale d.val⁻¹ d.val d.property := by
    unfold Mux.stretch
    simpa using (P.scale d.val⁻¹ d.val d.property).solo_scale_one
  rw [← h2, h1, stretch_cost_warm' Z P hk h (factorInv' d) z]
  change d.val * (d.val⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ d.property.ne', one_mul]

/-- Local copy-dilation identity for arbitrary literal tests on `Z.coldLab v₀`. -/
lemma frozen_inv_cost_eq_dilate {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (v₀ : FinPlace K) (h : Z.WindowProtocol) {t : Test K A} (ht : t.Literal) (d : Factor) :
    (Pool.frozen Z v₀ (factorInv' d)).testPrice.cost t =
      d.val * (Z.coldLab v₀).testPrice.cost (testDilate d.val d.property t) := by
  obtain ⟨D, _, P, hm, hmd⟩ := exists_match_dilate t ht
  rw [← hm.cost₀, ← (hmd d.property).cost₀]
  exact (dilate_cost_cold_eq Z P v₀ h d 0).symm

/-- Local copy-dilation identity for arbitrary literal tests on `Z.thermalLab hk z`. -/
lemma warm_inv_cost_eq_dilate {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (h : Z.WindowProtocol) {t : Test K A} (ht : t.Literal)
    (d : Factor) (z : Z.Z v κ) :
    (Pool.scaledWarm Z v hk (factorInv' d) z).testPrice.cost t =
      d.val * (Z.thermalLab hk z).testPrice.cost (testDilate d.val d.property t) := by
  obtain ⟨D, _, P, hm, hmd⟩ := exists_match_dilate t ht
  rw [← hm.cost₀, ← (hmd d.property).cost₀]
  exact (dilate_cost_warm_eq Z P hk h d z).symm

private lemma frameInvRev_ok_literal [Profiles] (v₀ : FinPlace K) (h : Z.WindowProtocol)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) (ht : t.Literal) :
    (frameInvRev Z v₀).OK t := by
  obtain ⟨D, _, P, m⟩ := Mux.exists_match t ht
  have hsame : t.Taps → ∀ g,
      (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t :=
    fun htaps g => by
      apply mul_left_cancel₀ (factorInv' g).property.ne'
      rw [← m.cost₀, ← m.cost₀, ← stretch_cost_cold' Z P v₀ h (factorInv' g) 0, Mux.stretch,
        P.solo_scale_empty (m.win _ htaps)]
      simpa using (h P).hom v₀ 0 (factorInv' g).property
  have hhom : ∀ {a : ℝ}, 0 < a → ∀ g,
      (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost (t.scale a) =
        a * (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost t := fun {a} ha g => by
    apply mul_left_cancel₀ (factorInv' g).property.ne'
    rw [← m.scaled, ← m.cost₀, mul_left_comm _ a,
      ← stretch_cost_cold' Z _ v₀ h (factorInv' g) 0,
      ← stretch_cost_cold' Z P v₀ h (factorInv' g) 0]
    rw [Mux.stretch, Mux.stretch, P.solo_scale_comm]
    simpa using (h (P.scale (factorInv' g).val (factorInv' g).val⁻¹
      (inv_pos.mpr (factorInv' g).property))).hom v₀ 0 ha
  have hdom : t.Pure → ∀ v {κ : ℝ} (hk : 0 < κ) g z,
      (Pool.scaledWarm Z v hk (factorInv' g) z).testPrice.cost t ≤
        (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost t := fun hp v κ hk g z => by
    rw [← m.cost₀, ← m.cost₀, ← mul_le_mul_iff_right₀ (factorInv' g).property,
      ← stretch_cost_cold' Z P v₀ h (factorInv' g) 0,
      ← stretch_cost_warm' Z P hk h (factorInv' g) z]
    exact (h (P.stretch (factorInv' g))).dom v₀ (fun i => (m.win _ hp i).1) hk z _
  have hpf : ∀ s, t.Covered s → ∀ {κ : ℝ} (hk : 0 < κ),
      invFactorMean (fun g => Pool.gap Z v₀ t s hk (factorInv' g)) ≤ κ * t.fee := fun V hc κ hk => by
    classical
    refine ge_of_tendsto' ((Mux.Match.limit_gridFee P m).const_mul κ) fun n => ?_
    have hbdd_gap : Mean.Bdd (fun g => Pool.gap Z v₀ t V hk (factorInv' g)) := by
      obtain ⟨B, hB⟩ := Pool.gap_bdd Z v₀ t V hk
      exact ⟨B, fun g => hB (factorInv' g)⟩
    have hsum_pos : 0 < ∑ s : Mux.WindowProtocol D n, (P.ratioProd (n := n) s).val :=
      Finset.sum_pos (fun s _ => (P.ratioProd s).property) Finset.univ_nonempty
    refine invFactorMean_le_weighted hbdd_gap
      (fun s : Mux.WindowProtocol D n => factorInv' (P.ratioProd s))
      (fun s : Mux.WindowProtocol D n => (P.ratioProd s).val) hsum_pos fun g => ?_
    let g' : Factor := factorInv' g
    have hcold : (P.grid g' n).cost (Z.coldLab v₀) 0 =
        ∑ s : Mux.WindowProtocol D n, (P.factor g' s).val *
          (Pool.frozen Z v₀ (P.factor g' s)).testPrice.cost t := by
      refine (P.cost_grid g' _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [stretch_cost_cold' Z P v₀ h, m.cost₀]
    have hwarm : ∀ v : FinPlace K,
        Z.mean v κ (fun z => (P.grid g' n).cost (Z.thermalLab hk z) 0) =
          ∑ s : Mux.WindowProtocol D n, (P.factor g' s).val *
            (Pool.thermal Z v hk (P.factor g' s)).cost t := fun v => by
      have eq (z : Z.Z v κ) :
          (P.grid g' n).cost (Z.thermalLab hk z) 0 =
            ∑ s : Mux.WindowProtocol D n, (P.factor g' s).val *
              (Pool.scaledWarm Z v hk (P.factor g' s) z).testPrice.cost t := by
        refine (P.cost_grid g' _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
        rw [stretch_cost_warm' Z P hk h, m.cost₀]
      simp only [eq, Mean.sum, Mean.mul]; rfl
    have hdisc : (P.grid g' n).cost (Z.coldLab v₀) ((P.grid g' n).discount κ) ≤
        ∑ s : Mux.WindowProtocol D n, (P.factor g' s).val *
          (Pool.frozen Z v₀ (P.factor g' s)).testPrice.cost (t.discount κ) := by
      refine (P.cost_grid g' _ (P.discount κ) n).trans_le (Finset.sum_le_sum fun s _ => ?_)
      rw [stretch_cost_cold' Z P v₀ h]
      exact mul_le_mul_of_nonneg_left (m.discount_le _ hk.le) (P.factor g' s).property.le
    have ineq := ((h (P.grid g' n)).pf v₀ (V := V) (fun i => m.win _ hc i.1) hk).trans
      (add_le_add (sub_le_sub hdisc le_rfl) le_rfl)
    simp only [hcold, hwarm, P.fee_grid g' n] at ineq
    rw [← sub_le_iff_le_add', mul_left_comm κ] at ineq
    have hrew_lhs : ∑ s : Mux.WindowProtocol D n,
        (P.factor g' s).val * Pool.gap Z v₀ t V hk (P.factor g' s) ≤
        (∑ s : Mux.WindowProtocol D n, (P.factor g' s).val) * (κ * P.gridFee n) := by
      refine le_trans (le_of_eq ?_) ineq
      simp only [Pool.gap, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      congr 2
      · rw [Finset.sum_comm]; simp only [mul_left_comm]
      · rw [Finset.sum_comm]; simp only [mul_left_comm]
    have hfac (s : Mux.WindowProtocol D n) :
        factorInv' (g * factorInv' (P.ratioProd s)) = P.factor g' s := by
      rw [factorInv'_mul, factorInv'_inv]; rfl
    have hscale_lhs : ∑ s : Mux.WindowProtocol D n,
        (P.factor g' s).val * Pool.gap Z v₀ t V hk (P.factor g' s) =
        g'.val * ∑ s : Mux.WindowProtocol D n,
          (P.ratioProd s).val * Pool.gap Z v₀ t V hk (factorInv' (g * factorInv' (P.ratioProd s))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hfac s]
      change (g'.val * (P.ratioProd s).val) * _ = _
      ring
    have hscale_rhs : (∑ s : Mux.WindowProtocol D n, (P.factor g' s).val) * (κ * P.gridFee n) =
        g'.val * ((∑ s : Mux.WindowProtocol D n, (P.ratioProd s).val) * (κ * P.gridFee n)) := by
      have hs : (∑ s : Mux.WindowProtocol D n, (P.factor g' s).val) =
          g'.val * ∑ s : Mux.WindowProtocol D n, (P.ratioProd s).val := by
        rw [Finset.mul_sum]; rfl
      rw [hs]; ring
    rw [hscale_lhs, hscale_rhs] at hrew_lhs
    exact le_of_mul_le_mul_left hrew_lhs g'.property
  exact
    { same := fun g htaps => by
        change (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost t = _
        simp [frameInvRev_C_cost, hsame htaps]
        exact hsame htaps g
      hom := fun ha => by simp only [frameInvRev_C_cost, hhom ha, Mean.mul]
      dom := fun v _ hk hp => by
        rw [frameInvRev_C_cost, frameInvRev_W_cost Z v₀ v hk]
        refine invFactorMean.mono
          (by obtain ⟨B, hB⟩ := TestPrice.cost_bdd (Pool.thermal_at Z v hk) t
              exact ⟨B, fun g => hB (factorInv' g)⟩)
          (by obtain ⟨B, hB⟩ := TestPrice.cost_bdd (fun g => (Pool.frozen Z v₀ g).testPrice_at) t
              exact ⟨B, fun g => hB (factorInv' g)⟩) fun g => ?_
        exact (Z.mean v _).le_const
          (TestPrice.cost_bdd (fun z => (Pool.scaledWarm Z v hk (factorInv' g) z).testPrice_at) t)
          (hdom hp v hk g)
      pf := fun hk _ hc => by
        rw [← sub_le_iff_le_add']
        have hp := hpf _ hc hk
        unfold Pool.gap at hp
        simpa only [frameInvRev_C_cost, frameInvRev_W_cost Z v₀ _ hk, Mean.sub, Mean.sum, Mean.mul]
          using hp }

/-- Construct a dilation-invariant `WindowPrice.System K` backed by `frameInvRev Z v₀`. -/
def systemInvRevOfSheet [Profiles] (v₀ : FinPlace K) (h : Z.WindowProtocol) :
    { P : WindowPrice.System K // P.C = (frameInvRev Z v₀).C ∧ P.W = (frameInvRev Z v₀).W } := by
  have hok : ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A),
      (frameInvRev Z v₀).OK t := by
    intro X _ _ A t
    -- Reuse the exact `Frame.reduce` tap-lifting logic via `Frame.OK`!
    -- Since `Frame.reduce` only proves `Nonempty (System K)` without keeping `P.C` / `P.W`,
    -- we use `Frame.ok_limit` on `frameInvRev Z v₀` directly.
    let tapGaps : Sector → Sector → ℕ := fun I J =>
      (if J.lo = I.lo then 0 else 1) + if J.hi = I.hi then 0 else 1
    let cmdFuel : ∀ {Y : Type} {B : Env Y}, Cmd K B → ℕ := fun {Y} {B} c =>
      match c with
      | .win _ _ => 0
      | .tap a => tapGaps a.cut.I a.cut.J + (if a.m = 0 then 1 else 0)
    let testFuel : ∀ {Y : Type} {B : Env Y}, Test K B →+ ℕ := fun {Y} {B} =>
      Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => cmdFuel ch.1)
    have hfuel_run : ∀ {Y : Type} {B : Env Y} (c : Cmd K B) (d : ℝ),
        testFuel (Test.run c d) = cmdFuel c := fun c d => by simp [testFuel, Test.run]
    have hfuel_pull : ∀ {Y Z' : Type} {B : Env Y} {E' : Env Z'} (t' : Test K B)
        {f : Z' → Y} (hf : E'.Local B f), testFuel (t'.pull hf) = testFuel t' := by
      intro Y Z' B E' t' f hf
      induction t' using Test.induct2 <;> simp_all [cmdFuel]
    induction he : testFuel t using Nat.strong_induction_on generalizing X with
    | _ n ih =>
      by_cases hl : t.Literal
      · exact frameInvRev_ok_literal Z v₀ h t hl
      unfold Test.Literal at hl
      push Not at hl
      obtain ⟨a, d, hm, hbad⟩ := hl
      obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
      rw [← Multiset.singleton_add, add_comm] at ht'
      let t0 : Test K A := t'
      change t = t0 + Test.tap a d at ht'
      subst t
      by_cases ha : a.m = 0
      · refine (frameInvRev Z v₀).ok_limit (t0 + Test.tap a d)
            (fun m => t0 + Test.tap { a with m := m + 1 } d)
            (fun m => ih _ (by simp [← he, hfuel_run, cmdFuel, ha]) _ rfl)
            0 (by simp) (by simp) (by simp) (by simp) fun {b} _ _ hb d' g _ => ?_
        simp only [map_add, Test.tap, Test.discount_run, Cmd.discount, mul_zero, sub_zero,
          Test.scale_run, add_zero]
        refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
        · obtain ⟨y, hxy, hy⟩ := exists_between hx
          filter_upwards [(tendsto_add_atTop_nat 1).eventually
            (ProbeCalculus.Read.tapMod_ub a.typed (g * d) _ (sub_pos.mpr hy))] with m hm'
          have hle := hb.le (.cost ((t0.discount d').scale g + Test.run (.tap a) (g * d)))
            (.add (.cost ((t0.discount d').scale g + Test.run (.tap { a with m := m + 1 }) (g * d)))
              (.const (b.cost ((t0.discount d').scale g + Test.run (.tap a) (g * d)) - y)))
            (fun L => L.testPrice_le_of_ub <| by
              simp only [Test.read_add, Test.read_tap, Tap.read, ha]
              exact (hm' L.series).sup_left _)
          linarith
        · refine .of_forall fun m =>
            lt_of_le_of_lt (hb.le (.cost _) (.cost _) (fun L => L.testPrice_le ?_)) hx
          simp only [Test.read_add, Test.read_tap, Tap.read, ha]
          exact sup_le_sup_left (ProbeCalculus.Read.tapMod_dvd a.typed (dvd_zero _)) _
      · have : NeZero a.m := ⟨ha⟩
        have hgrow_sec : ∃ J' T : Sector, J'.Bisect a.cut.J T ∧ J' ≤ a.cut.I ∧
            tapGaps a.cut.I J' < tapGaps a.cut.I a.cut.J := by
          have hne : a.cut.J ≠ a.cut.I := fun e => hbad ⟨ha, e⟩
          obtain ⟨hlo, hhi⟩ := Sector.le_iff.mp a.cut.le
          rcases hlo.eq_or_lt with hle | hlt
          · have hlt' : a.cut.J.hi < a.cut.I.hi :=
              hhi.lt_of_ne (fun e => hne (Sector.ext hle.symm e))
            obtain ⟨T, ht⟩ := Sector.split_of_left hle hlt'
            exact ⟨a.cut.I, T, .inl ht, le_rfl, by simp [tapGaps, hle, hlt'.ne]⟩
          · let J' : Sector := ⟨a.cut.I.lo, a.cut.J.hi, hlt.trans a.cut.J.lt⟩
            obtain ⟨T, ht⟩ := Sector.split_of_right (I := J') hlt rfl
            exact ⟨J', T, .inr ht, Sector.le_iff.mpr ⟨le_rfl, hhi⟩, by simp [J', tapGaps, hlt.ne']⟩
        obtain ⟨J', T, sp, hi, hg⟩ := hgrow_sec
        let aGrow : Tap K (A.prod (Env.atom T (ModO K a.m))) :=
          ⟨⟨a.cut.I, J', hi⟩, fun z => (modO_surjective (modO a.m (a.x z.1) + z.2)).choose,
            by
              intro x y e
              dsimp only
              rw [a.typed e.1, e.2 (sp.right_le.trans hi)],
            a.m⟩
        refine (frameInvRev Z v₀).ok_limit (t0 + Test.tap a d)
            (fun _ => t0.pull Env.local_fst + Test.tap aGrow d)
            (fun _ => ih _ (by simpa [← he, hfuel_run, cmdFuel, hfuel_pull, aGrow] using hg)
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
          have hgrow_c : b.cost (((t0.discount d').scale g).pull Env.local_fst + Test.tap aGrow (g * d)) =
              b.cost ((t0.discount d').scale g + Test.tap a (g * d)) +
                T.mass * max (g * d) 0 * Real.log (Nat.card (ModO K a.m)) := by
            refine hb.eq (.cost _) (.add (.cost _) (.const _)) fun L => ?_
            rw [← Asymptotic.const_inj (u := L.U), map_add, L.const_testPrice, L.const_testPrice]
            simp only [Test.read_add, Test.read_tap, Test.read_pull]
            rcases le_total (g * d) 0 with hh | hh
            · rw [Tap.read_bot _ _ hh, Tap.read_bot _ _ hh, sup_bot_eq, sup_bot_eq]
              simpa [hh] using
                ProbeCalculus.Read.cost_left (fun _ => Env.atom T (ModO K a.m))
                  (((t0.discount d').scale g).read L)
            rw [max_eq_left hh]
            simp only [Tap.read, aGrow]
            rw [ProbeCalculus.Read.tapMod_ne_zero, ProbeCalculus.Read.tapMod_ne_zero]
            simp only [(modO_surjective _).choose_spec]
            exact grow_mask _ (a.typed.post (modO a.m)) sp hi hh
          rw [hgrow_c]
          have e : g * max d 0 = max (g * d) 0 := by
            rw [mul_max_of_nonneg _ _ hg.le, mul_zero]
          rw [← e]; ring
  exact ⟨{
    C := (frameInvRev Z v₀).C
    W := (frameInvRev Z v₀).W
    v₀ := v₀
    C_transfer' := (frameInvRev Z v₀).ice.reindex
      (fun i => ⟨Pool.frozen Z v₀ (factorInv' i), fun ht => (hok _).same i ht⟩) (fun _ => rfl)
    W_transfer := (frameInvRev Z v₀).warm
    C_scale := fun hg t => (hok t).hom hg
    dom := fun v _ hk _ ht => (hok _).dom v hk ht
    pf := fun hk _ _ ht => (hok _).pf hk ht }, rfl, rfl⟩

end InvPoolRev

/-- Canonical `Profiles` instance derived from OAI's `Cone.costs` and `bose`. -/
private abbrev canonicalProfiles : Profiles :=
  @profiles (@bose Cone.costs)

/-- A dilation-invariant `WindowPrice.System K` equipped with its underlying `CorePlus`
Gauss system and simultaneous zoom, supporting Theorem A and Mode R. -/
structure JointSystem (K : Type) [Field K] [NumberField K] where
  F_alg : Type
  [instField : Field F_alg]
  [instCharZero : CharZero F_alg]
  [instAlgClosed : IsAlgClosed F_alg]
  [instAlg : Algebra.IsAlgebraic ℚ F_alg]
  emb : K →+* F_alg
  gaussSys : Gauss.System emb
  corePlus : CorePlus gaussSys
  zoom : Gauss.Zoom gaussSys
  v₀ : FinPlace K
  sys : WindowPrice.System K
  C_eq : sys.C = (@frameInvRev _ _ _ _ _ _ _ _ _ zoom canonicalProfiles v₀).C
  W_eq : sys.W = (@frameInvRev _ _ _ _ _ _ _ _ _ zoom canonicalProfiles v₀).W

attribute [instance] JointSystem.instField JointSystem.instCharZero
  JointSystem.instAlgClosed JointSystem.instAlg

/-- Unconditional existence of a `JointSystem K` for every number field `K`. -/
theorem exists_jointSystem (K : Type) [Field K] [NumberField K] :
    Nonempty (JointSystem K) := by
  have : Cone.Costs := Cone.costs
  have : Bose := bose
  have : UnivBose := univBose
  have : Profiles := canonicalProfiles
  have : Degree.PenaltyTheory := Degree.penaltyTheory
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨S, hcore⟩ := exists_corePlus (algebraMap K (AlgebraicClosure K))
  obtain ⟨Z⟩ := Gauss.exists_zoom S
  obtain ⟨(_ | v₀), hv₀⟩ := Place.base_surjective (K := K) (some ⟨2, Nat.prime_two⟩)
  · cases hv₀
  have hval : S.Valid := valid_of_core hcore.core
  have hwp : Z.WindowProtocol := Z.sheet hval WindowPrice.sensorFormula
  obtain ⟨P, hC, hW⟩ := @systemInvRevOfSheet _ _ _ _ _ _ _ _ _ Z canonicalProfiles v₀ hwp
  exact ⟨{
    F_alg := AlgebraicClosure K
    emb := algebraMap K (AlgebraicClosure K)
    gaussSys := S
    corePlus := hcore
    zoom := Z
    v₀ := v₀
    sys := P
    C_eq := hC
    W_eq := hW }⟩

lemma JointSystem.valid {K : Type} [Field K] [NumberField K] (J : JointSystem K) :
    J.gaussSys.Valid := by
  have : Cone.Costs := Cone.costs
  exact valid_of_core J.corePlus.core

lemma JointSystem.windowProtocol {K : Type} [Field K] [NumberField K] (J : JointSystem K) :
    J.zoom.WindowProtocol := by
  have : Cone.Costs := Cone.costs
  have : Bose := bose
  have : UnivBose := univBose
  have : Profiles := canonicalProfiles
  have : Degree.PenaltyTheory := Degree.penaltyTheory
  intro X _ _ A J' D _ _ N P
  exact J.zoom.sheet J.valid WindowPrice.sensorFormula P

lemma JointSystem.C_cost_eq {K : Type} [Field K] [NumberField K] (J : JointSystem K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
    J.sys.C.cost t =
      invFactorMean (fun g => (Pool.frozen J.zoom J.v₀ (factorInv' g)).testPrice.cost t) := by
  rw [J.C_eq]; rfl

lemma JointSystem.W_cost_eq {K : Type} [Field K] [NumberField K] (J : JointSystem K)
    (v : FinPlace K) {κ : ℝ} (hk : 0 < κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (t : Test K A) :
    (J.sys.W v κ).cost t =
      invFactorMean (fun g => (Pool.thermal J.zoom v hk (factorInv' g)).cost t) := by
  rw [J.W_eq]
  exact @frameInvRev_W_cost _ _ _ _ _ _ _ _ _ J.zoom canonicalProfiles J.v₀ v κ hk _ _ _ _ t

/-! ### Galois Complex Conjugation, `InfinitePlace` Averaging, and Local Clearing -/

section FieldHelpers

variable {K : Type} [Field K] [NumberField K]

/-- Weight-sum over infinite places equals uniform expectation over complex embeddings for
functions factoring through `InfinitePlace.mk`. -/
lemma expect_infinitePlace_mk (f : InfinitePlace K → ℝ) :
    (𝔼 σ : K →+* ℂ, f (InfinitePlace.mk σ)) =
      ∑ w : InfinitePlace K, (Place.inf w).weight * f w := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    ← Finset.sum_fiberwise' _ InfinitePlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_const, NumberField.InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  exact mul_div_right_comm _ _ _

/-- For any conjugate-invariant function `f : (K →+* ℂ) → ℝ`, the infinite-place weighted sum
at `w.embedding` equals the uniform expectation over all embeddings `K →+* ℂ`. -/
lemma sum_infPlace_eq_expect {f : (K →+* ℂ) → ℝ}
    (hconj : ∀ σ : K →+* ℂ, f ((starRingEnd ℂ).comp σ) = f σ) :
    (∑ w : InfinitePlace K, (Place.inf w).weight * f w.embedding) =
      𝔼 σ : K →+* ℂ, f σ := by
  rw [← expect_infinitePlace_mk (fun w => f w.embedding)]
  refine Finset.expect_congr rfl fun σ _ => ?_
  have hmk : InfinitePlace.mk (InfinitePlace.mk σ).embedding = InfinitePlace.mk σ :=
    InfinitePlace.mk_embedding (InfinitePlace.mk σ)
  rcases InfinitePlace.mk_eq_iff.mp hmk with h | h
  · rw [h]
  · change f (InfinitePlace.mk σ).embedding = f σ
    conv_rhs => rw [← h]
    exact (hconj _).symm

/-- Product-formula cancellation for an algebraic integer denominator covered by `V`. -/
lemma sum_log_abv_eq_expect {d : 𝓞 K} {V : Finset (FinPlace K)}
    (hcov : ∀ v : FinPlace K, v ∉ V → v.abv d = 1) :
    ∑ v ∈ V, v.place.weight * (-Real.log (v.abv d)) =
      𝔼 σ : K →+* ℂ, Real.log ‖σ d‖ := by
  have ht := (Weighted.total_log (d : K)).neg
  have heq : Weighted.wsum (fun v : FinPlace K => -Real.log (v.abv d)) =
      𝔼 σ : K →+* ℂ, Real.log ‖σ d‖ := by
    simpa [Finset.expect_neg_distrib] using ht.eq
  rw [← heq, Weighted.wsum, finsum_eq_sum_of_support_subset]
  intro v hv
  by_contra hn
  exact hv (by simp [hcov v hn])

/-- On a Galois number field `K / ℚ`, `g ↦ σ.comp g.toRingHom` is a bijection
`(K ≃ₐ[ℚ] K) → (K →+* ℂ)`. -/
lemma gal_comp_bijective [IsGalois ℚ K] (σ : K →+* ℂ) :
    Function.Bijective (fun g : K ≃ₐ[ℚ] K => σ.comp g.toRingHom) := by
  have hinj : Function.Injective (fun g : K ≃ₐ[ℚ] K => σ.comp g.toRingHom) := by
    intro g₁ g₂ h
    ext x
    exact σ.injective (RingHom.congr_fun h x)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, NumberField.Embeddings.card]

/-- The unique Galois automorphism `conjAut σ ∈ Gal(K/ℚ)` inducing complex conjugation under `σ`. -/
def conjAut [IsGalois ℚ K] (σ : K →+* ℂ) : K ≃ₐ[ℚ] K :=
  (gal_comp_bijective σ).surjective ((starRingEnd ℂ).comp σ) |>.choose

lemma conjAut_spec [IsGalois ℚ K] (σ : K →+* ℂ) (x : K) :
    σ (conjAut σ x) = star (σ x) :=
  RingHom.congr_fun ((gal_comp_bijective σ).surjective ((starRingEnd ℂ).comp σ) |>.choose_spec) x

lemma conjAut_invol [IsGalois ℚ K] (σ : K →+* ℂ) :
    conjAut σ * conjAut σ = 1 := by
  ext x
  apply σ.injective
  rw [AlgEquiv.mul_apply, conjAut_spec, conjAut_spec, star_star, AlgEquiv.one_apply]

lemma conjAut_conj [IsGalois ℚ K] (σ : K →+* ℂ) :
    conjAut ((starRingEnd ℂ).comp σ) = conjAut σ := by
  ext x
  apply σ.injective
  have h := conjAut_spec ((starRingEnd ℂ).comp σ) x
  have h' : star (σ (conjAut ((starRingEnd ℂ).comp σ) x)) = star (star (σ x)) := h
  rw [star_star] at h'
  have h2 := congrArg star h'
  rw [star_star] at h2
  rw [h2, conjAut_spec]

lemma conjAut_ne_one [IsGalois ℚ K] [IsTotallyComplex K] (σ : K →+* ℂ) :
    conjAut σ ≠ 1 := by
  intro h
  apply IsTotallyComplex.complexEmbedding_not_isReal σ
  rw [ComplexEmbedding.isReal_iff]
  ext x
  have hx := conjAut_spec σ x
  rw [h, AlgEquiv.one_apply] at hx
  exact hx.symm

/-- Conjugation action `c_σ(g) = conjAut σ * g` on `Gal(K/ℚ)` for use in `Kernel.A_c` / `A_avg`. -/
def conjAction [IsGalois ℚ K] (σ : K →+* ℂ) (g : K ≃ₐ[ℚ] K) : K ≃ₐ[ℚ] K :=
  conjAut σ * g

lemma conjAction_invol [IsGalois ℚ K] (σ : K →+* ℂ) (g : K ≃ₐ[ℚ] K) :
    conjAction σ (conjAction σ g) = g := by
  simp [conjAction, ← mul_assoc, conjAut_invol]

lemma conjAction_free [IsGalois ℚ K] [IsTotallyComplex K] (σ : K →+* ℂ) (g : K ≃ₐ[ℚ] K) :
    conjAction σ g ≠ g := by
  intro h
  have h1 : conjAut σ * g = 1 * g := by simpa [conjAction] using h
  exact conjAut_ne_one σ (mul_right_cancel h1)

lemma conjAction_conj [IsGalois ℚ K] (σ : K →+* ℂ) :
    conjAction ((starRingEnd ℂ).comp σ) = conjAction σ := by
  funext g
  simp [conjAction, conjAut_conj]

/-- Restriction of a Galois automorphism `g : K ≃ₐ[ℚ] K` to a ring hom `𝓞 K →+* 𝓞 K`. -/
def galInt (g : K ≃ₐ[ℚ] K) : 𝓞 K →+* 𝓞 K where
  toFun x := ⟨g x.1, x.2.map g.toRingHom.toIntAlgHom⟩
  map_one' := Subtype.ext (map_one g)
  map_mul' x y := Subtype.ext (map_mul g x.1 y.1)
  map_zero' := Subtype.ext (map_zero g)
  map_add' x y := Subtype.ext (map_add g x.1 y.1)

@[simp] lemma galInt_coe (g : K ≃ₐ[ℚ] K) (x : 𝓞 K) :
    ((galInt g x : 𝓞 K) : K) = g (x : K) := rfl

/-- Complex conjugation ring hom on `𝓞 K` induced by `σ : K →+* ℂ`. -/
def conjInt [IsGalois ℚ K] (σ : K →+* ℂ) : 𝓞 K →+* 𝓞 K :=
  galInt (conjAut σ)

lemma conjInt_spec [IsGalois ℚ K] (σ : K →+* ℂ) (x : 𝓞 K) :
    σ ((conjInt σ x : 𝓞 K) : K) = star (σ (x : K)) :=
  conjAut_spec σ (x : K)

/-- Clear any finite family of elements of `Integers v₀` by a single `r : 𝓞 K` which is a unit
at `v₀` (`v₀.abv r = 1`). -/
lemma exists_unit_clear_finset (v₀ : FinPlace K) {ι : Type*} [Fintype ι]
    (c : ι → CascadeData.Arithmetic.Integers v₀) :
    ∃ r : 𝓞 K, v₀.abv (r : K) = 1 ∧ ∀ i : ι, IsIntegral ℤ ((r : K) * (c i : K)) := by
  have hsingle : ∀ i : ι, ∃ r : 𝓞 K, v₀.abv (r : K) = 1 ∧ IsIntegral ℤ ((r : K) * (c i : K)) := by
    intro i
    obtain ⟨a, ⟨r, hr⟩, ha⟩ := v₀.exists_primeCompl_mul_eq_of_integer (c i).1 (c i).2
    have habv : v₀.abv (r : K) = 1 := (v₀.abv_eq_one_iff r).mpr hr
    refine ⟨r, habv, ?_⟩
    have hmul : (r : K) * (c i : K) = (a : K) := by
      change (c i : K) * (r : K) = (a : K) at ha
      rw [mul_comm, ha]
    rw [hmul]
    exact a.2
  choose r hr hint using hsingle
  refine ⟨∏ i : ι, r i, ?_, fun i => ?_⟩
  · simp [map_prod, hr]
  · rw [← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i)]
    push_cast
    rw [mul_assoc, mul_left_comm]
    have hprod_int : IsIntegral ℤ (∏ j ∈ Finset.univ.erase i, ((r j : 𝓞 K) : K)) :=
      IsIntegral.prod _ fun j _ => (r j).2
    exact hprod_int.mul (hint i)

end FieldHelpers

end JointSystemSetup

/-! ## Section 2 · Finite-Family Cascade + Mode-R Product Formula (`prop:A1`, §§5.2–5.5) -/

section CascadePF

/-! ### Part 2.1 · Penalty Identity and Truncated Power-Leg Comparisons -/

section PenaltyAndTruncation

/-- Exact identification between `PolyDeform.penalty C₀ (k / b)` and
`PowerPrice.pen (Real.exp (-2 * C₀)) b k`. -/
lemma penalty_eq_powerPrice_pen (C₀ : ℝ) {b : ℝ} (hb : 0 < b) (k : ℕ) :
    penalty C₀ ((k : ℝ) / b) = PowerPrice.pen (Real.exp (-2 * C₀)) b k := by
  by_cases hk : k = 0
  · subst hk; simp [penalty_zero]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hdiv_pos : 0 < (k : ℝ) / b := div_pos hk_pos hb
  rw [penalty_of_pos hdiv_pos, PowerPrice.pen]
  have hlog : Real.log ((k : ℝ) / b) = Real.log k - Real.log b :=
    Real.log_div hk_pos.ne' hb.ne'
  have hlog2 : Real.log (b * Real.exp (-2 * C₀)) = Real.log b - 2 * C₀ := by
    rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have harg : (k : ℝ) / b * (C₀ + (Real.log ((k : ℝ) / b) - 1) / 2) =
      ((k : ℝ) / (2 * b)) * (Real.log k - Real.log (b * Real.exp (-2 * C₀)) - 1) := by
    rw [hlog, hlog2]; field_simp [hb.ne']; ring
  rw [harg, ← div_mul_eq_mul_div, mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (k : ℝ) / (2 * b)),
    mul_zero]

lemma penalty_nat_mono (C₀ : ℝ) {b : ℝ} (hb : 0 < b) :
    Monotone (fun k : ℕ => penalty C₀ ((k : ℝ) / b)) := by
  simpa only [penalty_eq_powerPrice_pen C₀ hb] using PowerPrice.pen_mono (Real.exp (-2 * C₀)) hb

lemma G_exp_neg_two (C₀ m : ℝ) :
    PowerPrice.G (Real.exp (-2 * C₀)) (0, m) =
      m * (C₀ + (Real.log m - Real.eulerMascheroniConstant) / 2) + Real.exp (-2 * C₀) / 2 := by
  unfold PowerPrice.G
  simp only [add_zero, Real.log_exp]
  ring

/-- Generator family for a finite sum of `Leg`s with nonempty index types. -/
lemma leg_gen_finset_sum {L : PriceModel} {X I : Type} [DecidableEq I] {S : Finset I}
    {M : I → Leg L X} {J : I → Type} [∀ i, Nonempty (J i)] {g : ∀ i, J i → X → L.K}
    (hg : ∀ i ∈ S, (M i).Gen (g i)) :
    (∑ i ∈ S, M i).Gen (fun k : ∀ i, J i => ∏ i ∈ S, g i (k i)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h1 : (0 : Leg L X).Gen (fun _ : Unit => (1 : X → L.K)) := Leg.gen_zero
    apply le_antisymm
    · rw [Submodule.span_le, Set.range_subset_iff]
      intro _
      simp only [Finset.prod_empty]
      exact (0 : Leg L X).one
    · rw [← h1, Submodule.span_le, Set.range_subset_iff]
      intro _
      refine Submodule.subset_span ⟨fun i => Classical.arbitrary (J i), ?_⟩
      simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hih := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hadd := (hg a (Finset.mem_insert_self a S)).add hih
    apply le_antisymm
    · rw [← hadd, Submodule.span_le, Set.range_subset_iff]
      intro k
      refine Submodule.subset_span ⟨(k a, k), ?_⟩
      dsimp only
      rw [Finset.prod_insert ha]
    · rw [← hadd, Submodule.span_le, Set.range_subset_iff]
      rintro ⟨ja, k⟩
      let k' : ∀ i, J i := Function.update k a ja
      refine Submodule.subset_span ⟨k', ?_⟩
      dsimp only
      rw [Finset.prod_insert ha]
      congr 1
      · simp [k']
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp [k', hne]

/-- Truncated multi-index power leg with integral scalar weights is bounded above by the sum of
single-column power legs. -/
lemma leg_prod_trunc_le_sum_power {L : PriceModel} {X : Type} [Finite X]
    {m b : ℕ} {f : Fin m → X → L.K} (hf : ∀ i x, L.av (f i x) ≤ 1)
    {wt : (Fin m → Fin (b ^ 2)) → L.K} (hwt : ∀ k, L.av (wt k) ≤ 1)
    (h1 : 1 ∈ Submodule.span L.int
      (Set.range (fun k : Fin m → Fin (b ^ 2) => wt k • ∏ i : Fin m, f i ^ (k i).val))) :
    Leg.span L (fun k : Fin m → Fin (b ^ 2) => wt k • ∏ i : Fin m, f i ^ (k i).val) h1 ≤
      ∑ i : Fin m, Leg.power L (f i) := by
  have hcl : (∑ i : Fin m, Leg.power L (f i)).Closed :=
    Leg.Closed.sum fun i _ => Leg.closed_power L (f i)
  refine (Leg.gen_span _ h1).le fun k => ?_
  have hprod : (∏ i : Fin m, f i ^ (k i).val) ∈ (∑ i : Fin m, Leg.power L (f i)).space := by
    change (∏ i : Fin m, f i ^ (k i).val) ∈ hcl.subring
    refine hcl.subring.prod_mem fun i _ => ?_
    change f i ^ (k i).val ∈ (∑ j : Fin m, Leg.power L (f j)).space
    have hmem : f i ^ (k i).val ∈ (Leg.power L (f i)).space := (Leg.gen_power (hf i)).mem (k i).val
    have hle : Leg.power L (f i) ≤ ∑ j : Fin m, Leg.power L (f j) := by
      have hsub : ({i} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      simpa using Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => Leg.power L (f j)) hsub
        fun j _ _ => (Leg.power L (f j)).nonneg
    exact hle hmem
  exact L.smul_mem (hwt k) hprod

/-- Lower-bound truncation comparison: a sum of single-column penalized series legs is dominated by
the truncated multi-index penalized leg plus the tail power legs `f_i ^ (b^2)`. -/
lemma sum_series_le_trunc_add_tail {L : PriceModel} {X : Type} [Finite X]
    {m b : ℕ} (hb : 0 < b) {f : Fin m → X → L.K} (hf : ∀ i x, L.av (f i x) ≤ 1)
    {pen : Fin m → ℕ → ℝ} (h0 : ∀ i, pen i 0 = 0) (hmono : ∀ i, Monotone (pen i))
    {wt : (Fin m → Fin (b ^ 2)) → L.K}
    (hwt : ∀ k, L.av (wt k) = Real.exp (-∑ i : Fin m, pen i (k i).val))
    (h1 : 1 ∈ Submodule.span L.int
      (Set.range (fun k : Fin m → Fin (b ^ 2) => wt k • ∏ i : Fin m, f i ^ (k i).val))) :
    (∑ i : Fin m, Leg.series L (f i) (pen i)) ≤
      Leg.span L (fun k : Fin m → Fin (b ^ 2) => wt k • ∏ i : Fin m, f i ^ (k i).val) h1 +
        ∑ i : Fin m, Leg.power L (f i ^ (b ^ 2)) := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hgen := leg_gen_finset_sum (S := (Finset.univ : Finset (Fin m)))
    (M := fun i => Leg.series L (f i) (pen i))
    (g := fun i (n : ℕ) => L.scl (pen i n) • f i ^ n)
    (fun i _ => Leg.gen_series (hf i) (h0 i) (hmono i))
  refine hgen.le fun n => ?_
  let r : Fin m → Fin (b ^ 2) := fun i => ⟨n i % (b ^ 2), Nat.mod_lt _ hb2⟩
  let q : Fin m → ℕ := fun i => n i / (b ^ 2)
  have hfac : (∏ i : Fin m, L.scl (pen i (n i)) • f i ^ (n i)) =
      (∏ i : Fin m, L.scl (pen i (n i))) •
        ((∏ i : Fin m, f i ^ (r i).val) * ∏ i : Fin m, (f i ^ (b ^ 2)) ^ (q i)) := by
    funext x
    simp only [Finset.prod_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply,
      Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add, add_comm, Nat.div_add_mod]
  rw [hfac]
  have htail_mem : (∏ i : Fin m, (f i ^ (b ^ 2)) ^ (q i)) ∈
      (∑ i : Fin m, Leg.power L (f i ^ (b ^ 2))).space := by
    have hcl : (∑ i : Fin m, Leg.power L (f i ^ (b ^ 2))).Closed :=
      Leg.Closed.sum fun i _ => Leg.closed_power L _
    change (∏ i : Fin m, (f i ^ (b ^ 2)) ^ (q i)) ∈ hcl.subring
    refine hcl.subring.prod_mem fun i _ => ?_
    change (f i ^ (b ^ 2)) ^ (q i) ∈ (∑ j : Fin m, Leg.power L (f j ^ (b ^ 2))).space
    have hfpow : ∀ x, L.av ((f i ^ (b ^ 2)) x) ≤ 1 := fun x => by
      simp only [Pi.pow_apply, map_pow]
      exact pow_le_one₀ (L.av.nonneg _) (hf i x)
    have hmem := (Leg.gen_power hfpow).mem (q i)
    have hle : Leg.power L (f i ^ (b ^ 2)) ≤ ∑ j : Fin m, Leg.power L (f j ^ (b ^ 2)) := by
      have hsub : ({i} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      simpa using Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => Leg.power L (f j ^ (b ^ 2)))
        hsub fun j _ _ => (Leg.power L _).nonneg
    exact hle hmem
  have htrunc_mem : wt r • (∏ i : Fin m, f i ^ (r i).val) ∈
      (Leg.span L (fun k : Fin m → Fin (b ^ 2) => wt k • ∏ i : Fin m, f i ^ (k i).val) h1).space :=
    (Leg.gen_span _ h1).mem r
  have hmul_mem : wt r • ((∏ i : Fin m, f i ^ (r i).val) * ∏ i : Fin m, (f i ^ (b ^ 2)) ^ (q i)) ∈
      (Leg.span L (fun k : Fin m → Fin (b ^ 2) => wt k • ∏ i : Fin m, f i ^ (k i).val) h1 +
        ∑ i : Fin m, Leg.power L (f i ^ (b ^ 2))).space := by
    rw [← smul_mul_assoc]
    exact Submodule.mul_mem_mul htrunc_mem htail_mem
  have hav_le : L.av (∏ i : Fin m, L.scl (pen i (n i))) ≤ L.av (wt r) := by
    rw [map_prod, hwt r]
    simp_rw [PriceModel.av_scl]
    rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => neg_le_neg (hmono i (Nat.mod_le _ _))
  exact L.shrink hav_le hmul_mem

/-- Adding high-power tail legs `(f_i ^ (b^2))` at site `p` to a body `Body.view L tap + rest`
with `tap.Has 0 id` increases its cost by at most `m * boseCost (dist 0 p) (b^2 * s)`. -/
lemma body_add_tail_cost_le [Costs] {L : PriceModel} {X : Type} [Finite X] [Nonempty X]
    (A : Env X) {tap : View Plane X} (htap : tap.Has 0 (id : X → X)) (rest : Body L X)
    {m b : ℕ} (hb : 0 < b) {f : Fin m → X → L.K} {s : ℝ} (hs : 0 < s)
    (hf : ∀ i x, L.av (f i x) ≤ Real.exp (-s)) (p : Plane) :
    (Body.view L tap + rest + ∑ i : Fin m, (Leg.power L (f i ^ (b ^ 2))).atSite p).cost A ≤
      (Body.view L tap + rest).cost A + (m : ℝ) * boseCost (dist 0 p) ((b ^ 2 : ℝ) * s) := by
  have hsep : (Body.view L tap + rest).Sep :=
    (Body.sep_view (fun _ _ h => htap (h 0))).add_right rest
  have hb2 : (0 : ℝ) < (b ^ 2 : ℝ) := by positivity
  have hpow_av (i : Fin m) (x : X) : L.av ((f i ^ (b ^ 2)) x) ≤ Real.exp (-((b ^ 2 : ℝ) * s)) := by
    simp only [Pi.pow_apply, map_pow]
    refine (pow_le_pow_left₀ (L.av.nonneg _) (hf i x) (b ^ 2)).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have habsorb : Body.view L tap + rest + Body.tap L 0 (id : X → X) = Body.view L tap + rest := by
    rw [add_right_comm, Body.tap, ← Body.view_sup, sup_eq_left.mpr htap.copy_le]
  have hwire (i : Fin m) :
      (Body.view L tap + rest + (Leg.power L (f i ^ (b ^ 2))).atSite p).FrameLE
        (Body.view L tap + rest) (boseCost (dist 0 p) ((b ^ 2 : ℝ) * s)) := by
    have hw := Body.wire_power (L := L) (v := (id : X → X)) (f := f i ^ (b ^ 2))
      (fun _ _ h => congrArg (f i ^ (b ^ 2)) h) (mul_pos hb2 hs) (hpow_av i) 0 p
    have hadd := hw.add_left (Body.view L tap + rest)
    rw [← add_assoc, habsorb] at hadd
    exact hadd
  have hsum := Body.frameLE_pay_sum Finset.univ (Body.view L tap + rest) (fun i _ => hwire i)
  have hcost := hsum.cost A (hsep.add_right _) hsep
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hcost

end PenaltyAndTruncation

/-! ### Part 2.2 · Matching `CascadeFamily` with `PolynomialSensor` and Mode R Bounds -/

section MatchingAndModeR

open CascadeData.Arithmetic CascadeData.Arithmetic.Transmission Gauss

/-- The backward recursion `Transmission.pass` equals `CascadeFamily.pertZRev` for the same
matrices `Mmat, Pmat, Qmat` and assignment/conjugate inputs. -/
lemma pass_eq_pertZRev {K X J D C E : Type} [Field K] [NumberField K]
    [Fintype J] [Fintype D] [Fintype C] [CommRing E]
    {A : Env X} {N_ord : ℕ} (F : CascadeFamily K A J D N_ord C)
    (eK : 𝓞 K →+* E) (b : ℝ) (eSeed eSeedInv : Seed b → E) (conjK : 𝓞 K →+* 𝓞 K)
    (c : C) (p : Table (F.casc c).n (F.casc c).m E) (z : Input (F.casc c).n (F.casc c).m E)
    (d : E) (x : F.Assign b) :
    let a : Input (F.casc c).n (F.casc c).m E := fun j i =>
      Fin.lastCases 0 (fun j' => eK ((F.casc c).x j' i (x.1 ((F.casc c).page j')))) j +
        eSeed (x.2.2 ⟨c, j, i⟩)
    let aConj : Input (F.casc c).n (F.casc c).m E := fun j i =>
      Fin.lastCases 0 (fun j' => eK (conjK ((F.casc c).x j' i (x.1 ((F.casc c).page j'))))) j +
        eSeedInv (x.2.2 ⟨c, j, i⟩)
    ∀ (r : ℕ) (hr : r ≤ (F.casc c).n) (i : Fin (F.casc c).m),
      pass p z d a aConj r hr i =
        F.pertZRev eK b eSeed eSeedInv conjK c (Mmat p z d) (Pmat p z d) (Qmat p z d) r hr x i := by
  intro a aConj r hr
  induction r with
  | zero =>
    intro i
    simp [pass, CascadeFamily.pertZRev, a]
  | succ r ih =>
    intro i
    simp only [pass, CascadeFamily.pertZRev, Pi.add_apply, Matrix.mulVec, dotProduct]
    have hrec : ∀ k, pass p z d a aConj r (Nat.le_of_succ_le hr) k =
        F.pertZRev eK b eSeed eSeedInv conjK c (Mmat p z d) (Pmat p z d) (Qmat p z d) r
          (Nat.le_of_succ_le hr) x k := ih (Nat.le_of_succ_le hr)
    simp_rw [hrec]
    have ha_eq : ∀ k, a (⟨(F.casc c).n - (r + 1), by omega⟩ : Fin (F.casc c).n).castSucc k =
        eK ((F.casc c).x ⟨(F.casc c).n - (r + 1), by omega⟩ k
          (x.1 ((F.casc c).page ⟨(F.casc c).n - (r + 1), by omega⟩))) +
        eSeed (x.2.2 ⟨c, (⟨(F.casc c).n - (r + 1), by omega⟩ : Fin (F.casc c).n).castSucc, k⟩) :=
      fun k => by simp only [a, Fin.lastCases_castSucc]
    have hc_eq : ∀ k, aConj (⟨(F.casc c).n - (r + 1), by omega⟩ : Fin (F.casc c).n).castSucc k =
        eK (conjK ((F.casc c).x ⟨(F.casc c).n - (r + 1), by omega⟩ k
          (x.1 ((F.casc c).page ⟨(F.casc c).n - (r + 1), by omega⟩)))) +
        eSeedInv (x.2.2 ⟨c, (⟨(F.casc c).n - (r + 1), by omega⟩ : Fin (F.casc c).n).castSucc, k⟩) :=
      fun k => by simp only [aConj, Fin.lastCases_castSucc]
    simp_rw [ha_eq, hc_eq]
    abel

/-- Explicit closed form for `pass 0 z 1 a 0`, matching `CascadeFamily.unpertSignal`. -/
lemma pass_zero_one_eq {n m : ℕ} {E : Type} [CommRing E]
    (z a : Input n m E) (r : ℕ) (hr : r ≤ n) (i : Fin m) :
    pass 0 z 1 a 0 r hr i =
      ∑ k : Fin (n + 1),
        if n - r ≤ k.val then
          (∏ s : Fin (n + 1), if n - r < s.val ∧ s.val ≤ k.val then z s i else 1) * a k i
        else 0 := by
  induction r with
  | zero =>
    simp only [pass, Nat.sub_zero]
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp only [Fin.val_last, le_refl, ↓reduceIte]
      have hprod : (∏ s : Fin (n + 1), if n < s.val ∧ s.val ≤ n then z s i else 1) = 1 :=
        Finset.prod_eq_one fun s _ => by
          have : ¬ (n < s.val ∧ s.val ≤ n) := by omega
          rw [ite_eq_right this]
      rw [hprod, one_mul]
    · intro k _ hk
      have : ¬ (n ≤ k.val) := fun h => hk (Fin.ext (le_antisymm (Nat.le_of_lt_succ k.isLt) h))
      rw [ite_eq_right this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ r ih =>
    let j : Fin n := ⟨n - (r + 1), by omega⟩
    have hj_succ : j.succ.val = n - r := by simp [j]; omega
    have hj_cast : j.castSucc.val = n - (r + 1) := rfl
    have hM (j' : Fin n) : Mmat (0 : Table n m E) z 1 j' = Matrix.diagonal (z j'.succ) := by
      simp [Mmat]
    have hP (j' : Fin n) : Pmat (0 : Table n m E) z 1 j' = 0 := by simp [Pmat]
    have hQ (j' : Fin n) : Qmat (0 : Table n m E) z 1 j' = 0 := by simp [Qmat]
    simp only [pass, hM, hP, hQ, Matrix.zero_mulVec, add_zero, Pi.add_apply,
      Matrix.mulVec_diagonal]
    change a j.castSucc i + z j.succ i * pass 0 z 1 a 0 r (Nat.le_of_succ_le hr) i = _
    rw [ih (Nat.le_of_succ_le hr), Finset.mul_sum]
    have hsplit : ∀ k : Fin (n + 1),
        (if n - (r + 1) ≤ k.val then
          (∏ s : Fin (n + 1), if n - (r + 1) < s.val ∧ s.val ≤ k.val then z s i else 1) * a k i
        else 0) =
        (if k = j.castSucc then a j.castSucc i else 0) +
        (z j.succ i * if n - r ≤ k.val then
          (∏ s : Fin (n + 1), if n - r < s.val ∧ s.val ≤ k.val then z s i else 1) * a k i
        else 0) := by
      intro k
      by_cases hk : k = j.castSucc
      · subst hk
        have h1 : n - (r + 1) ≤ j.castSucc.val := le_rfl
        have h2 : ¬ (n - r ≤ j.castSucc.val) := by rw [hj_cast]; omega
        rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_right h2, mul_zero, add_zero]
        have hprod : (∏ s : Fin (n + 1),
            if n - (r + 1) < s.val ∧ s.val ≤ j.castSucc.val then z s i else 1) = 1 :=
          Finset.prod_eq_one fun s _ => by
            have : ¬ (n - (r + 1) < s.val ∧ s.val ≤ j.castSucc.val) := by rw [hj_cast]; omega
            rw [ite_eq_right this]
        rw [hprod, one_mul]
      · rw [ite_eq_right hk, zero_add]
        have hkne : k.val ≠ n - (r + 1) := fun h => hk (Fin.ext h)
        by_cases hge : n - r ≤ k.val
        · have hge' : n - (r + 1) ≤ k.val := by omega
          rw [ite_eq_left hge', ite_eq_left hge, ← mul_assoc]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j.succ)]
          have hjs : n - (r + 1) < j.succ.val ∧ j.succ.val ≤ k.val := by rw [hj_succ]; omega
          rw [ite_eq_left hjs]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ
            (fun s : Fin (n + 1) => if n - r < s.val ∧ s.val ≤ k.val then z s i else 1)
            (Finset.mem_univ j.succ)]
          have hjs2 : ¬ (n - r < j.succ.val ∧ j.succ.val ≤ k.val) := by rw [hj_succ]; omega
          rw [ite_eq_right hjs2, one_mul]
          refine Finset.prod_congr rfl fun s hs => ?_
          have hsne : s.val ≠ n - r := fun h =>
            (Finset.mem_erase.mp hs).1 (Fin.ext (h.trans hj_succ.symm))
          have hiff : (n - (r + 1) < s.val ∧ s.val ≤ k.val) ↔ (n - r < s.val ∧ s.val ≤ k.val) := by
            omega
          exact if_congr hiff rfl rfl
        · have hge' : ¬ (n - (r + 1) ≤ k.val) := by omega
          rw [ite_eq_right hge', ite_eq_right hge, mul_zero]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

/-- Evaluating `Transmission.original` recovers the multi-index product of `CascadeFamily.unpertSignal`. -/
lemma eval_original_eq_unpertSignal {K X J D C B E : Type} [Field K] [NumberField K]
    [Fintype J] [Fintype D] [Fintype C] [CommRing B] [CommRing E]
    {A : Env X} {N_ord : ℕ} (F : CascadeFamily K A J D N_ord C)
    (φ : B →+* E) (eK : K →+* B) (eSeed : ∀ b, Seed b → B) (b : ℝ) (c : C)
    (z : Input (F.casc c).n (F.casc c).m E) (x : F.Assign b) (k : Fin (F.casc c).m → ℕ) :
    let a : Input (F.casc c).n (F.casc c).m B := fun j i =>
      Fin.lastCases 0 (fun j' => eK ((F.casc c).x j' i (x.1 ((F.casc c).page j')))) j +
        eSeed b (x.2.2 ⟨c, j, i⟩)
    MvPolynomial.eval₂Hom φ (fun e : CascadeData.Edges (F.casc c).n (F.casc c).m => z e.1 e.2)
        (original a k) =
      ∏ i : Fin (F.casc c).m,
        (F.unpertSignal (φ.comp eK) (fun b' s => φ (eSeed b' s)) b c i (fun j => z j i) x) ^ k i := by
  intro a
  unfold original
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_mul, MvPolynomial.eval₂Hom_X']
  congr 1
  unfold CascadeFamily.unpertSignal
  congr 1
  have hmp := congrFun (map_pass
    (MvPolynomial.eval₂Hom φ (fun e : CascadeData.Edges (F.casc c).n (F.casc c).m => z e.1 e.2))
    (0 : Table (F.casc c).n (F.casc c).m (MvPolynomial (CascadeData.Edges (F.casc c).n (F.casc c).m) B))
    (fun j i => MvPolynomial.X (j, i)) 1 (change MvPolynomial.C a) 0 (F.casc c).n le_rfl) i
  simp only [Function.comp_apply, map_one] at hmp
  have hzero : (MvPolynomial.eval₂Hom φ (fun e : CascadeData.Edges (F.casc c).n (F.casc c).m => z e.1 e.2)) ∘
      (0 : Table (F.casc c).n (F.casc c).m (MvPolynomial (CascadeData.Edges (F.casc c).n (F.casc c).m) B)) = 0 := by
    funext _; simp
  have hchg_z : change (MvPolynomial.eval₂Hom φ (fun e : CascadeData.Edges (F.casc c).n (F.casc c).m => z e.1 e.2))
      (fun j i => MvPolynomial.X (j, i)) = z := by funext _ _; simp [change]
  have hchg_a : change (MvPolynomial.eval₂Hom φ (fun e : CascadeData.Edges (F.casc c).n (F.casc c).m => z e.1 e.2))
      (change MvPolynomial.C a) = change φ a := by funext _ _; simp [change]
  have hchg_0 : change (MvPolynomial.eval₂Hom φ (fun e : CascadeData.Edges (F.casc c).n (F.casc c).m => z e.1 e.2))
      (0 : Input (F.casc c).n (F.casc c).m _) = 0 := by funext _ _; simp [change]
  rw [hzero, hchg_z, hchg_a, hchg_0] at hmp
  rw [hmp, pass_zero_one_eq z (change φ a) (F.casc c).n le_rfl i]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, Nat.pos_iff_ne_zero]
  congr 1
  · refine Finset.prod_congr rfl fun s _ => ?_
    have hiff : (s.val ≠ 0 ∧ s.val ≤ t.val) ↔ (1 ≤ s.val ∧ s.val ≤ t.val) := by omega
    exact if_congr hiff rfl rfl
  · simp only [change, a, map_add]
    congr 1
    cases t using Fin.lastCases <;> simp

/-- Clearing denominators of `W : Coeffs n m (Integers v₀)` by a single `r : 𝓞 K` with `v₀.abv r = 1`. -/
lemma exists_clear_coeffs {K : Type} [Field K] [NumberField K] {n m : ℕ}
    (v₀ : FinPlace K) (W : CascadeData.Arithmetic.Coeffs n m (CascadeData.Arithmetic.Integers v₀)) :
    ∃ r : 𝓞 K, v₀.abv (r : K) = 1 ∧
      ∀ (k : CascadeData.Arithmetic.Key n m) (d : CascadeData.Edges n m →₀ ℕ),
        IsIntegral ℤ ((r : K) * (((W k).coeff d : CascadeData.Arithmetic.Integers v₀) : K)) := by
  let ι := Σ k : CascadeData.Arithmetic.Key n m, ↥(W k).support
  obtain ⟨r, hr, hint⟩ := exists_unit_clear_finset v₀ (ι := ι) (fun p => (W p.1).coeff p.2.1)
  refine ⟨r, hr, fun k d => ?_⟩
  by_cases hd : d ∈ (W k).support
  · exact hint ⟨k, ⟨d, hd⟩⟩
  · have h0 : MvPolynomial.coeff d (W k) = 0 := MvPolynomial.notMem_support_iff.mp hd
    rw [h0]
    simp [isIntegral_zero]

/-- Multiplying `Transmission.read` by a clearing unit `r` lands in `intPoly`. -/
lemma cleared_read_intPoly {K A ν : Type} [Field K] [NumberField K] [Field A]
    {n m : ℕ} (v₀ : FinPlace K) (e : K →+* A)
    (W : CascadeData.Arithmetic.Coeffs n m (CascadeData.Arithmetic.Integers v₀))
    {r : 𝓞 K}
    (hclear : ∀ (k : CascadeData.Arithmetic.Key n m) (d : CascadeData.Edges n m →₀ ℕ),
      IsIntegral ℤ ((r : K) * (((W k).coeff d : CascadeData.Arithmetic.Integers v₀) : K)))
    (z : Input n m (MvPolynomial ν A)) (hz : ∀ j i, z j i ∈ intPoly ν A)
    (k : CascadeData.Arithmetic.Key n m) :
    let g : CascadeData.Arithmetic.Integers v₀ →+* MvPolynomial ν A :=
      MvPolynomial.C.comp (e.comp (CascadeData.Arithmetic.Integers v₀).subtype)
    MvPolynomial.C (e (r : K)) * Transmission.read g W z k ∈ intPoly ν A := by
  intro g
  rw [Transmission.read, MvPolynomial.as_sum (W k), map_sum, Finset.mul_sum]
  refine sum_mem fun d _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, ← mul_assoc]
  have hcoeff : MvPolynomial.C (e (r : K)) * g ((W k).coeff d) ∈ intPoly ν A := by
    have : MvPolynomial.C (e (r : K)) * g ((W k).coeff d) =
        MvPolynomial.C (e ((r : K) * (((W k).coeff d : CascadeData.Arithmetic.Integers v₀) : K))) := by
      simp [g]
    rw [this]
    exact intPoly_C ((hclear k d).map e.toIntAlgHom)
  refine mul_mem hcoeff (prod_mem fun e' _ => pow_mem ?_ _)
  cases k <;> try exact hz _ _
  simp only [arg]
  split_ifs
  · exact hz _ _
  · exact zero_mem _

/-- Multiplying `Transmission.pass` at depth `k` by `(e r) ^ (6 * k)` lands in `intPoly`. -/
lemma cleared_pass_intPoly {K A ν : Type} [Field K] [NumberField K] [Field A]
    {n m : ℕ} (v₀ : FinPlace K) (e : K →+* A)
    (W : CascadeData.Arithmetic.Coeffs n m (CascadeData.Arithmetic.Integers v₀))
    {r : 𝓞 K}
    (hclear : ∀ (k : CascadeData.Arithmetic.Key n m) (d : CascadeData.Edges n m →₀ ℕ),
      IsIntegral ℤ ((r : K) * (((W k).coeff d : CascadeData.Arithmetic.Integers v₀) : K)))
    (z : Input n m (MvPolynomial ν A)) (hz : ∀ j i, z j i ∈ intPoly ν A)
    (d : MvPolynomial ν A) (hd : d ∈ intPoly ν A)
    (a c : Input n m (MvPolynomial ν A))
    (ha : ∀ j i, a j i ∈ intPoly ν A) (hc : ∀ j i, c j i ∈ intPoly ν A) :
    let g : CascadeData.Arithmetic.Integers v₀ →+* MvPolynomial ν A :=
      MvPolynomial.C.comp (e.comp (CascadeData.Arithmetic.Integers v₀).subtype)
    let p := Transmission.read g W z
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin m),
      MvPolynomial.C (e (r : K)) ^ (6 * k) * pass p z d a c k hk i ∈ intPoly ν A := by
  intro g p
  have hr : MvPolynomial.C (e (r : K)) ∈ intPoly ν A := intPoly_C (r.2.map e.toIntAlgHom)
  have hp (key : CascadeData.Arithmetic.Key n m) : MvPolynomial.C (e (r : K)) * p key ∈ intPoly ν A :=
    cleared_read_intPoly v₀ e W hclear z hz key
  have h1d : (1 : MvPolynomial ν A) - d ∈ intPoly ν A := sub_mem (one_mem _) hd
  have hM (j : Fin n) (i t : Fin m) : MvPolynomial.C (e (r : K)) ^ 6 * Mmat p z d j i t ∈ intPoly ν A := by
    simp only [Mmat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add]
    refine add_mem ?_ ?_
    · refine mul_mem (pow_mem hr 6) ?_
      rw [Matrix.diagonal_apply]; split_ifs
      · exact hz _ _
      · exact zero_mem _
    · rw [mul_left_comm (MvPolynomial.C (e (r : K)) ^ 6), Matrix.sub_apply, mul_sub]
      refine mul_mem h1d (sub_mem ?_ ?_)
      · -- `r^6 * linear`
        simp only [linear, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, U, Transmission.A, L,
          Matrix.of_apply, mul_sub]
        refine sub_mem ?_ ?_
        · rw [Finset.mul_sum]
          refine sum_mem fun u _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine sum_mem fun v _ => ?_
          split_ifs with huv
          · subst huv
            have heq : MvPolynomial.C (e (r : K)) ^ 6 *
                (p (.u j i v) * (p (.scale j v) * z j.succ v) * p (.l j v t)) =
                MvPolynomial.C (e (r : K)) ^ 3 * ((MvPolynomial.C (e (r : K)) * p (.u j i v)) *
                (MvPolynomial.C (e (r : K)) * p (.scale j v)) * (MvPolynomial.C (e (r : K)) * p (.l j v t)) *
                z j.succ v) := by ring
            rw [heq]
            exact mul_mem (pow_mem hr 3) (mul_mem (mul_mem (mul_mem (hp _) (hp _)) (hp _)) (hz _ _))
          · simp [zero_mem]
        · split_ifs
          · have heq : MvPolynomial.C (e (r : K)) ^ 6 *
                (p (.u j i i) * p (.scale j i) * p (.l j i i) * z j.succ i) =
                MvPolynomial.C (e (r : K)) ^ 3 * ((MvPolynomial.C (e (r : K)) * p (.u j i i)) *
                (MvPolynomial.C (e (r : K)) * p (.scale j i)) * (MvPolynomial.C (e (r : K)) * p (.l j i i)) *
                z j.succ i) := by ring
            rw [heq]
            exact mul_mem (pow_mem hr 3) (mul_mem (mul_mem (mul_mem (hp _) (hp _)) (hp _)) (hz _ _))
          · simp [zero_mem]
      · -- `r^6 * nonlinear`
        have hmat_mul : ∀ {X₁ Y₁ : MatrixB m (MvPolynomial ν A)} {k₁ k₂ : ℕ},
            (∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ k₁ * X₁ a₁ b₁ ∈ intPoly ν A) →
            (∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ k₂ * Y₁ a₁ b₁ ∈ intPoly ν A) →
            ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ (k₁ + k₂) * (X₁ * Y₁) a₁ b₁ ∈ intPoly ν A := by
          intro X₁ Y₁ k₁ k₂ hX₁ hY₁ a₁ b₁
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine sum_mem fun s _ => ?_
          have heq : MvPolynomial.C (e (r : K)) ^ (k₁ + k₂) * (X₁ a₁ s * Y₁ s b₁) =
              (MvPolynomial.C (e (r : K)) ^ k₁ * X₁ a₁ s) * (MvPolynomial.C (e (r : K)) ^ k₂ * Y₁ s b₁) := by
            rw [pow_add]; ring
          rw [heq]
          exact mul_mem (hX₁ a₁ s) (hY₁ s b₁)
        have hU1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * U p j a₁ b₁ ∈ intPoly ν A := fun a₁ b₁ => by
          simpa [U] using hp (.u j a₁ b₁)
        have hA1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * Transmission.A p z j a₁ b₁ ∈ intPoly ν A := fun a₁ b₁ => by
          simp only [Transmission.A, Matrix.diagonal_apply, pow_one]; split_ifs
          · rw [← mul_assoc]; exact mul_mem (hp _) (hz _ _)
          · simp [zero_mem]
        have hH1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * H p j a₁ b₁ ∈ intPoly ν A := fun a₁ b₁ => by
          simpa [H] using hp (.mid j a₁ b₁)
        have hC1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * C p j a₁ b₁ ∈ intPoly ν A := fun a₁ b₁ => by
          simpa [C] using hp (.c j a₁ b₁)
        have hL1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * L p j a₁ b₁ ∈ intPoly ν A := fun a₁ b₁ => by
          simpa [L] using hp (.l j a₁ b₁)
        unfold nonlinear
        exact hmat_mul (hmat_mul (hmat_mul (hmat_mul (hmat_mul hU1 hA1) hH1) hC1) hA1) hL1 i t
  have hmat_mul : ∀ {X₁ Y₁ : MatrixB m (MvPolynomial ν A)} {k₁ k₂ : ℕ},
      (∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ k₁ * X₁ a₁ b₁ ∈ intPoly ν A) →
      (∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ k₂ * Y₁ a₁ b₁ ∈ intPoly ν A) →
      ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ (k₁ + k₂) * (X₁ * Y₁) a₁ b₁ ∈ intPoly ν A := by
    intro X₁ Y₁ k₁ k₂ hX₁ hY₁ a₁ b₁
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine sum_mem fun s _ => ?_
    have heq : MvPolynomial.C (e (r : K)) ^ (k₁ + k₂) * (X₁ a₁ s * Y₁ s b₁) =
        (MvPolynomial.C (e (r : K)) ^ k₁ * X₁ a₁ s) * (MvPolynomial.C (e (r : K)) ^ k₂ * Y₁ s b₁) := by
      rw [pow_add]; ring
    rw [heq]
    exact mul_mem (hX₁ a₁ s) (hY₁ s b₁)
  have hP (j : Fin n) (i t : Fin m) : MvPolynomial.C (e (r : K)) ^ 6 * Pmat p z d j i t ∈ intPoly ν A := by
    simp only [Pmat, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
    rw [mul_left_comm (MvPolynomial.C (e (r : K)) ^ 6), mul_neg]
    refine mul_mem h1d (neg_mem ?_)
    have hU1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * U p j a₁ b₁ ∈ intPoly ν A := fun a₁ b₁ => by
      simpa [U] using hp (.u j a₁ b₁)
    have hA1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * Transmission.A p z j a₁ b₁ ∈ intPoly ν A := fun a₁ b₁ => by
      simp only [Transmission.A, Matrix.diagonal_apply, pow_one]; split_ifs
      · rw [← mul_assoc]; exact mul_mem (hp _) (hz _ _)
      · simp [zero_mem]
    have hH1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * H p j a₁ b₁ ∈ intPoly ν A := fun a₁ b₁ => by
      simpa [H] using hp (.mid j a₁ b₁)
    have hC1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * C p j a₁ b₁ ∈ intPoly ν A := fun a₁ b₁ => by
      simpa [C] using hp (.c j a₁ b₁)
    have hI1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * (Matrix.of fun u v => p (.inv j u v)) a₁ b₁ ∈ intPoly ν A :=
      fun a₁ b₁ => by simpa using hp (.inv j a₁ b₁)
    have h5 := hmat_mul (hmat_mul (hmat_mul (hmat_mul hU1 hA1) hH1) hC1) hI1 i t
    rw [show (6 : ℕ) = 1 + 5 by norm_num, pow_add, mul_assoc]
    exact mul_mem (by simpa using hr) h5
  have hQ (j : Fin n) (i t : Fin m) : MvPolynomial.C (e (r : K)) ^ 6 * Qmat p z d j i t ∈ intPoly ν A := by
    simp only [Qmat, Matrix.smul_apply, smul_eq_mul]
    rw [mul_left_comm (MvPolynomial.C (e (r : K)) ^ 6)]
    refine mul_mem h1d ?_
    have hU1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * U p j a₁ b₁ ∈ intPoly ν A := fun a₁ b₁ => by
      simpa [U] using hp (.u j a₁ b₁)
    have hA1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * Transmission.A p z j a₁ b₁ ∈ intPoly ν A := fun a₁ b₁ => by
      simp only [Transmission.A, Matrix.diagonal_apply, pow_one]; split_ifs
      · rw [← mul_assoc]; exact mul_mem (hp _) (hz _ _)
      · simp [zero_mem]
    have hH1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * H p j a₁ b₁ ∈ intPoly ν A := fun a₁ b₁ => by
      simpa [H] using hp (.mid j a₁ b₁)
    have hCI1 : ∀ a₁ b₁, MvPolynomial.C (e (r : K)) ^ 1 * (Matrix.of fun u v => p (.cinv j u v)) a₁ b₁ ∈ intPoly ν A :=
      fun a₁ b₁ => by simpa using hp (.cinv j a₁ b₁)
    have h4 := hmat_mul (hmat_mul (hmat_mul hU1 hA1) hH1) hCI1 i t
    rw [show (6 : ℕ) = 2 + 4 by norm_num, pow_add, mul_assoc]
    exact mul_mem (pow_mem hr 2) h4
  intro k hk
  induction k with
  | zero =>
    intro i; simpa [pass] using ha (Fin.last n) i
  | succ k ih =>
    intro i
    simp only [pass, Pi.add_apply, Matrix.mulVec, dotProduct, mul_add]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact mul_mem (pow_mem hr _) (ha _ i)
    · rw [Finset.mul_sum]
      refine sum_mem fun t _ => ?_
      rw [pow_add, mul_one]
      have heq : MvPolynomial.C (e (r : K)) ^ (6 * k) * MvPolynomial.C (e (r : K)) ^ 6 *
          (Mmat p z d ⟨n - (k + 1), by omega⟩ i t * pass p z d a c k (Nat.le_of_succ_le hk) t) =
          (MvPolynomial.C (e (r : K)) ^ 6 * Mmat p z d ⟨n - (k + 1), by omega⟩ i t) *
          (MvPolynomial.C (e (r : K)) ^ (6 * k) * pass p z d a c k (Nat.le_of_succ_le hk) t) := by
        ring
      rw [heq]
      exact mul_mem (hM _ i t) (ih (Nat.le_of_succ_le hk) t)
    · rw [Finset.mul_sum]
      refine sum_mem fun t _ => ?_
      rw [pow_add, mul_one]
      have heq : MvPolynomial.C (e (r : K)) ^ (6 * k) * MvPolynomial.C (e (r : K)) ^ 6 *
          (Pmat p z d ⟨n - (k + 1), by omega⟩ i t * a (⟨n - (k + 1), by omega⟩ : Fin n).castSucc t) =
          MvPolynomial.C (e (r : K)) ^ (6 * k) *
          ((MvPolynomial.C (e (r : K)) ^ 6 * Pmat p z d ⟨n - (k + 1), by omega⟩ i t) *
          a (⟨n - (k + 1), by omega⟩ : Fin n).castSucc t) := by ring
      rw [heq]
      exact mul_mem (pow_mem hr _) (mul_mem (hP _ i t) (ha _ t))
    · rw [Finset.mul_sum]
      refine sum_mem fun t _ => ?_
      rw [pow_add, mul_one]
      have heq : MvPolynomial.C (e (r : K)) ^ (6 * k) * MvPolynomial.C (e (r : K)) ^ 6 *
          (Qmat p z d ⟨n - (k + 1), by omega⟩ i t * c (⟨n - (k + 1), by omega⟩ : Fin n).castSucc t) =
          MvPolynomial.C (e (r : K)) ^ (6 * k) *
          ((MvPolynomial.C (e (r : K)) ^ 6 * Qmat p z d ⟨n - (k + 1), by omega⟩ i t) *
          c (⟨n - (k + 1), by omega⟩ : Fin n).castSucc t) := by ring
      rw [heq]
      exact mul_mem (pow_mem hr _) (mul_mem (hQ _ i t) (hc _ t))

/-- Pointwise `≤ 1` polytorus bound for a zero-penalty Mode-R ordinary window (`N_ord = 1`). -/
lemma ordSignal_modeR_norm_le_one {K X J D F_alg : Type} [Field K] [NumberField K]
    [Fintype J] [Fintype D] [Field F_alg] [CharZero F_alg] [IsAlgClosed F_alg]
    {A : Env X} (P : WindowPrice.Mux K A J D 1) (e : K →+* F_alg)
    (τ : F_alg →+* ℂ) (S b : ℝ) {κ : ℝ} (hk : 0 < κ) (V_bd : D → ℝ)
    (hV_bd : ∀ i (a : X),
      ‖(τ.comp e) (((P.win i).x a : K) / ((P.win i).d : K))‖ ≤ Real.exp (V_bd i))
    (z : ∀ i : D, P.Term i → ℂ)
    (hz : ∀ i t, ‖z i t‖ = Real.exp
      ((P.score 1 S (κ • V_bd)
          (fun i _ => -κ * (Real.log ‖(τ.comp e) (P.win i).d‖ + Real.log 7)) i t -
        P.score 1 S 0 0 i t) / κ))
    (i : D) (x : P.Assign b) :
    ‖(P.rig e 1 S true b).signal τ z i x‖ ≤ 1 := by
  have hscore (t : P.Term i) :
      (P.score 1 S (κ • V_bd)
          (fun i _ => -κ * (Real.log ‖(τ.comp e) (P.win i).d‖ + Real.log 7)) i t -
        P.score 1 S 0 0 i t) / κ =
      -(Real.log ‖(τ.comp e) (P.win i).d‖ + Real.log 7) -
        (if t.2.isSome then 0 else V_bd i) := by
    simp only [Mux.score, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> field_simp [hk.ne'] <;> ring
  have hd_ne : (τ.comp e) ((P.win i).d : K) ≠ 0 := by
    intro h
    have h0 : ((P.win i).d : K) = 0 := (τ.comp e).injective (h.trans (map_zero _).symm)
    exact (P.win i).ne (NumberField.RingOfIntegers.ext h0)
  have hd_pos : 0 < ‖(τ.comp e) ((P.win i).d : K)‖ := norm_pos_iff.mpr hd_ne
  have hexp_d : Real.exp (-(Real.log ‖(τ.comp e) (P.win i).d‖ + Real.log 7)) *
      ‖(τ.comp e) (P.win i).d‖ = (7 : ℝ)⁻¹ := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hd_pos,
      Real.exp_log (by norm_num : (0 : ℝ) < 7)]
    field_simp [hd_pos.ne']
  unfold PowerPrice.Rig.signal
  refine (norm_sum_le _ _).trans ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hterm_some (j : Fin 2) :
      ∑ a : P.Piece i, ‖z i (j, some a) * τ ((P.rig e 1 S true b).coeff i (j, some a) x)‖ ≤ 3 / 7 := by
    have h1 (a : P.Piece i) :
        ‖z i (j, some a) * τ ((P.rig e 1 S true b).coeff i (j, some a) x)‖ = (7 : ℝ)⁻¹ := by
      rw [norm_mul, hz, hscore]
      simp only [Option.isSome_some, ↓reduceIte, sub_zero, Mux.rig, Mux.coefficient, map_mul,
        norm_mul, Seed.norm_embedding_value, mul_one]
      exact hexp_d
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hcard : ((P.win i).cut.parts.card : ℝ) ≤ 3 := by
      exact_mod_cast (P.win i).cut.card_parts_le_three
    linarith
  have hterm_0 :
      ‖z i (0, none) * τ ((P.rig e 1 S true b).coeff i (0, none) x)‖ ≤ 1 / 7 := by
    rw [norm_mul, hz, hscore]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Mux.rig, Mux.coefficient,
      Mux.carrier, ↓reduceIte]
    have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    rw [h0, Fin.lastCases_castSucc]
    have hdiv := hV_bd i (x.1 (P.page i 0))
    rw [map_div₀, norm_div, div_le_iff₀ hd_pos] at hdiv
    rw [Real.exp_sub, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    calc Real.exp (-(Real.log ‖(τ.comp e) (P.win i).d‖ + Real.log 7)) *
          ‖(τ.comp e) ((P.win i).x (x.1 (P.page i 0)) : K)‖
        ≤ Real.exp (-(Real.log ‖(τ.comp e) (P.win i).d‖ + Real.log 7)) *
          (Real.exp (V_bd i) * ‖(τ.comp e) ((P.win i).d : K)‖) :=
          mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
      _ = 1 / 7 * Real.exp (V_bd i) := by
          rw [mul_left_comm, hexp_d]; ring
  have hterm_1 :
      ‖z i (1, none) * τ ((P.rig e 1 S true b).coeff i (1, none) x)‖ = 0 := by
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    simp only [Mux.rig, Mux.coefficient, Mux.carrier, ↓reduceIte, h1, Fin.lastCases_last,
      map_zero, mul_zero, norm_zero]
  simp only [Fintype.sum_option]
  linarith [hterm_0, hterm_1, hterm_some 0, hterm_some 1]

/-- Conjugate symmetry reduction for `DeformArch`: it suffices to verify the polytorus bound for
extensions `τ : A →+* ℂ` satisfying `τ.comp i = w.embedding`. -/
lemma deformArch_of_embedding {A K ν δ X : Type} [Field A] [Field K] [Fintype X]
    {T : Gauss.Trial A ν X} (i : K →+* A) (w : InfinitePlace K)
    (D : DeformTrial T δ) (Φ : MvPolynomial (ν ⊕ δ) A)
    (r : (ν ⊕ δ) → ℝ) (M Bmax : ℝ)
    (h : ∀ (τ : A →+* ℂ) (z : (ν ⊕ δ) → ℂ),
      τ.comp i = w.embedding →
      (∀ j, ‖z j‖ = Real.exp (r j)) →
      ∃ b : X → ℝ,
        (∀ x (k : ∀ s, T.idx s),
          (∏ s, ‖MvPolynomial.eval₂Hom τ z (D.coeff s (k s) x)‖) ≤ Real.exp (b x)) ∧
        (𝔼 x, b x) ≤ Bmax ∧
        ‖MvPolynomial.eval₂Hom τ z Φ‖ ≤ Real.exp (M - 𝔼 x, b x)) :
    DeformArch i w D Φ r M Bmax := by
  intro τ z hmk hz
  have hstar_eval : ∀ (P : MvPolynomial (ν ⊕ δ) A),
      MvPolynomial.eval₂Hom ((starRingEnd ℂ).comp τ) (star ∘ z) P =
        star (MvPolynomial.eval₂Hom τ z P) := fun P => by
    have hcomp : (starRingEnd ℂ).comp (MvPolynomial.eval₂Hom τ z) =
        MvPolynomial.eval₂Hom ((starRingEnd ℂ).comp τ) (star ∘ z) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro j; simp
    exact (RingHom.congr_fun hcomp P).symm
  have hmk' : InfinitePlace.mk (τ.comp i) = InfinitePlace.mk w.embedding := by
    rw [hmk, InfinitePlace.mk_embedding]
  rcases InfinitePlace.mk_eq_iff.mp hmk' with heq | heq
  · exact h τ z heq hz
  · have hcomp : ((starRingEnd ℂ).comp τ).comp i = w.embedding := by
      ext x
      have hx := RingHom.congr_fun heq x
      change star (τ (i x)) = w.embedding x
      simpa using hx
    obtain ⟨b, hb1, hb2, hb3⟩ := h ((starRingEnd ℂ).comp τ) (star ∘ z) hcomp
      (fun j => by simp [hz j])
    refine ⟨b, fun x k => ?_, hb2, ?_⟩
    · simpa only [hstar_eval, norm_star] using hb1 x k
    · simpa only [hstar_eval, norm_star] using hb3

/-- Evaluation of `F.ordMux.correction v₀ 0 β_ord` for constant-in-`j` Mode-R shift `β_ord`. -/
lemma ordMux_correction_modeR {K X J D : Type} [Field K] [NumberField K]
    [Fintype D] {A : Env X} (P : WindowPrice.Mux K A J D 1)
    (v₀ : FinPlace K) (κ : ℝ) (σ : K →+* ℂ) :
    P.correction v₀ 0 (fun i _ => -κ * (Real.log ‖σ (P.win i).d‖ + Real.log 7)) =
      -κ * ∑ i : D, P.weight i * (Real.log ‖σ (P.win i).d‖ + Real.log 7) := by
  unfold WindowPrice.Mux.correction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Win.slope, zero_mul, add_zero, ← Finset.sum_mul, Sensor.sum_prob, one_mul]
  ring

end MatchingAndModeR

/-! ### Part 2.3 · Combined Trials, Penalty Drop, Archimedean & Cold Bounds, and `prop_A1_cascade_pf` -/

section CombinedTrials

open CascadeData.Arithmetic CascadeData.Arithmetic.Transmission Gauss

section Defs

variable {K X J_sh D ιC F_alg : Type} [Field K] [NumberField K]
variable [Finite X] [Nonempty X] [Fintype J_sh] [Fintype D] [Fintype ιC]
variable [Field F_alg] [CharZero F_alg] [IsAlgClosed F_alg]
variable {A : Env X} (F : CascadeFamily K A J_sh D 1 ιC) (e : K →+* F_alg)

/-- Combined formal variables for a cascade family at seed scale `n`:
ordinary sensor variables, cascade edge variables, and cascade multi-index penalty markers. -/
abbrev CombVar (n : ℕ) : Type :=
  (Σ i : D, F.ordMux.Term i) ⊕
    (Σ c : ιC, CascadeData.Edges (F.casc c).n (F.casc c).m) ⊕
    (Σ c : ιC, HermiteMap.Rows (F.casc c).m (max n 1))

/-- Positive natural seed scale `max n 1`. -/
abbrev bNat (n : ℕ) : ℕ := max n 1

lemma bNat_pos (n : ℕ) : 0 < bNat n := lt_of_lt_of_le Nat.one_pos (le_max_right n 1)

lemma bNat_eq_of_pos {n : ℕ} (hn : 0 < n) : bNat n = n := max_eq_left hn

/-- Zero multi-index in `HermiteMap.Rows m (bNat n)`. -/
def zeroRows (m n : ℕ) : HermiteMap.Rows m (bNat n) :=
  fun _ => ⟨0, sq_pos_of_pos (bNat_pos n)⟩

lemma zeroRows_val (m n : ℕ) (i : Fin m) : (zeroRows m n i).val = 0 := rfl

/-- Embed a cascade's `Transmission.Ring` into `MvPolynomial (CombVar F n ⊕ Unit) F_alg`. -/
def embedCasc (n : ℕ) (c : ιC) :
    Transmission.Ring (F.casc c).n (F.casc c).m F_alg →+*
      MvPolynomial (CombVar F n ⊕ Unit) F_alg :=
  (MvPolynomial.rename (R := F_alg)
    (Sum.elim (fun p : CascadeData.Edges (F.casc c).n (F.casc c).m =>
      (Sum.inl (Sum.inr (Sum.inl ⟨c, p⟩)) : CombVar F n ⊕ Unit)) Sum.inr)).toRingHom

omit [Finite X] [Nonempty X] [Fintype J_sh] [Fintype D] [Fintype ιC] [CharZero F_alg] [IsAlgClosed F_alg] in
lemma evalD1_embedCasc (n : ℕ) (c : ιC)
    (P : Transmission.Ring (F.casc c).n (F.casc c).m F_alg) :
    evalD1 (embedCasc F n c P) =
      MvPolynomial.rename (fun p : CascadeData.Edges (F.casc c).n (F.casc c).m =>
        (Sum.inr (.inl ⟨c, p⟩) : CombVar F n)) (evalD1 P) := by
  have h : (evalD1 : MvPolynomial (CombVar F n ⊕ Unit) F_alg →ₐ[F_alg] _).toRingHom.comp
      (embedCasc F n c) =
      (MvPolynomial.rename (fun p => (Sum.inr (.inl ⟨c, p⟩) : CombVar F n))).toRingHom.comp
        (evalD1 : Transmission.Ring (F.casc c).n (F.casc c).m F_alg →ₐ[F_alg] _).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [embedCasc, evalD1]
    · rintro (p | u) <;> simp [embedCasc, evalD1]
  exact RingHom.congr_fun h P

omit [Finite X] [Nonempty X] [Fintype J_sh] [Fintype D] [Fintype ιC] [CharZero F_alg] [IsAlgClosed F_alg] in
lemma eval₂Hom_embedCasc {E : Type} [CommRing E] (n : ℕ) (c : ιC)
    (φ : F_alg →+* E) (z : CombVar F n ⊕ Unit → E)
    (P : Transmission.Ring (F.casc c).n (F.casc c).m F_alg) :
    MvPolynomial.eval₂Hom φ z (embedCasc F n c P) =
      evaluator φ (fun j i => z (.inl (.inr (.inl ⟨c, (j, i)⟩)))) (z (.inr ())) P := by
  have h : (MvPolynomial.eval₂Hom φ z).comp (embedCasc F n c) =
      evaluator φ (fun j i => z (.inl (.inr (.inl ⟨c, (j, i)⟩)))) (z (.inr ())) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [embedCasc, evaluator]
    · rintro (p | u) <;> simp [embedCasc, evaluator]
  exact RingHom.congr_fun h P

/-- Cascade signal + noise input vector in `F_alg` for assignment `x : F.Assign (bNat n)`. -/
def cascAssign (n : ℕ) (c : ιC) (x : F.Assign (bNat n : ℝ)) :
    Input (F.casc c).n (F.casc c).m F_alg :=
  fun j i =>
    Fin.lastCases 0 (fun j' => e ((F.casc c).x j' i (x.1 ((F.casc c).page j')))) j +
      Seed.value F_alg (x.2.2 ⟨c, j, i⟩)

/-- Conjugate cascade signal + noise input vector in `F_alg` using `conjK : 𝓞 K →+* 𝓞 K`. -/
def cascAssignConj (n : ℕ) (conjK : 𝓞 K →+* 𝓞 K) (c : ιC) (x : F.Assign (bNat n : ℝ)) :
    Input (F.casc c).n (F.casc c).m F_alg :=
  fun j i =>
    Fin.lastCases 0 (fun j' => e (conjK ((F.casc c).x j' i (x.1 ((F.casc c).page j'))))) j +
      (Seed.value F_alg (x.2.2 ⟨c, j, i⟩))⁻¹

omit [Finite X] [Nonempty X] [Fintype J_sh] [Fintype D] [Fintype ιC] in
lemma cascAssign_integral (n : ℕ) (c : ιC) (x : F.Assign (bNat n : ℝ)) (j i) :
    IsIntegral ℤ (cascAssign F e n c x j i) := by
  unfold cascAssign
  refine IsIntegral.add ?_ (Seed.value_integral F_alg _)
  cases j using Fin.lastCases
  · simp [isIntegral_zero]
  · simp only [Fin.lastCases_castSucc]
    exact ((F.casc c).x _ _ _).2.map e.toIntAlgHom

omit [Finite X] [Nonempty X] [Fintype J_sh] [Fintype D] [Fintype ιC] in
lemma cascAssignConj_integral (n : ℕ) (conjK : 𝓞 K →+* 𝓞 K) (c : ιC) (x : F.Assign (bNat n : ℝ))
    (j i) : IsIntegral ℤ (cascAssignConj F e n conjK c x j i) := by
  unfold cascAssignConj
  refine IsIntegral.add ?_ ?_
  · cases j using Fin.lastCases
    · simp [isIntegral_zero]
    · simp only [Fin.lastCases_castSucc]
      exact (conjK ((F.casc c).x _ _ _)).2.map e.toIntAlgHom
  · have hfin := Seed.value_finOrder F_alg (x.2.2 ⟨c, j, i⟩)
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    refine IsIntegral.of_pow hk ?_
    rw [inv_pow, hpow, inv_one]
    exact isIntegral_one

/-- Marker polynomial on cascade `c` for multi-index `k : HermiteMap.Rows m (bNat n)`. -/
def cascMarkPoly (n : ℕ) (c : ιC) (k : HermiteMap.Rows (F.casc c).m (bNat n)) :
    MvPolynomial (CombVar F n) F_alg :=
  if k = zeroRows (F.casc c).m n then 1 else MvPolynomial.X (.inr (.inr ⟨c, k⟩))

omit [Finite X] [Nonempty X] in
lemma combTap_has_zero (S_sp b : ℝ) : (F.combTap S_sp b).view.Has 0 (id : F.Assign b → F.Assign b) := by
  rw [CascadeFamily.combTap, TapList.view_add, TapList.view_ask, up_zero]
  exact fun _ _ h => h.1 rfl

omit [Finite X] [Nonempty X] in
lemma combTap_separates (S_sp b : ℝ) : (F.combTap S_sp b).view.Separates :=
  fun _ _ h => combTap_has_zero F S_sp b (h 0)

/-- Combined unperturbed `Gauss.Trial` for `CascadeFamily F` at spacing `S_sp` and seed scale `n`:
full power legs for Mode-R ordinary windows `D`, and `b^2`-truncated multi-index legs for cascades `ιC`. -/
def combTrial (S_sp : ℝ) (n : ℕ) :
    Gauss.Trial F_alg (CombVar F n) (F.Assign (bNat n : ℝ)) where
  env := F.env (bNat n : ℝ)
  tap := (F.combTap S_sp (bNat n : ℝ)).view
  S := D ⊕ ιC
  idx := Sum.elim
    (fun _ => Fin (Nat.card (F.Assign (bNat n : ℝ))))
    (fun c => HermiteMap.Rows (F.casc c).m (bNat n))
  finIdx s := by cases s <;> dsimp only [Sum.elim] <;> infer_instance
  site _ := up (S_sp ^ 2)
  coeff s k x :=
    match s, k with
    | .inl i, k =>
      ((F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).signal MvPolynomial.C
        (fun i' t => MvPolynomial.X (.inl ⟨i', t⟩)) i (x.1, x.2.1)) ^ k.val
    | .inr c, k =>
      cascMarkPoly F n c k *
        MvPolynomial.rename (fun p => (Sum.inr (.inl ⟨c, p⟩) : CombVar F n))
          (original (cascAssign F e n c x) (fun i => (k i).val))
  sep := combTap_separates F S_sp (bNat n : ℝ)
  unit s :=
    match s with
    | .inl _ => ⟨⟨0, Nat.card_pos⟩, fun _ => by simp⟩
    | .inr c => ⟨zeroRows (F.casc c).m n, fun x => by
        simp [cascMarkPoly, original, zeroRows_val]⟩
  integral s k x :=
    match s, k with
    | .inl i, k => by
      refine pow_mem (sum_mem fun t _ => mul_mem (intPoly_X _) (intPoly_C ?_)) _
      exact (F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).integral i t (x.1, x.2.1)
    | .inr c, k => by
      refine mul_mem ?_ ?_
      · unfold cascMarkPoly; split_ifs
        · exact one_mem _
        · exact intPoly_X _
      · have heq : MvPolynomial.rename (fun p => (Sum.inr (Sum.inl ⟨c, p⟩) : CombVar F n))
            (original (cascAssign F e n c x) (fun i => (k i).val)) =
            ∏ i : Fin (F.casc c).m,
              (F.unpertSignal (MvPolynomial.C.comp e) (fun _ s => MvPolynomial.C (Seed.value F_alg s))
                (bNat n : ℝ) c i (fun j => MvPolynomial.X (Sum.inr (Sum.inl ⟨c, (j, i)⟩))) x) ^
                (k i).val := by
          let fEmb : CascadeData.Edges (F.casc c).n (F.casc c).m → CombVar F n :=
            fun p => Sum.inr (Sum.inl (Sigma.mk (β := fun c' : ιC => CascadeData.Edges (F.casc c').n (F.casc c').m) c p))
          have hren : (MvPolynomial.rename fEmb : MvPolynomial _ F_alg →ₐ[F_alg] _).toRingHom =
              MvPolynomial.eval₂Hom MvPolynomial.C (fun p => MvPolynomial.X (fEmb p)) := by
            apply MvPolynomial.ringHom_ext <;> simp
          have h := eval_original_eq_unpertSignal F MvPolynomial.C e
            (fun _ s => Seed.value F_alg s) (bNat n : ℝ) c
            (fun j i => MvPolynomial.X (fEmb (j, i))) x (fun i => (k i).val)
          exact (RingHom.congr_fun hren _).trans h
        rw [heq]
        refine prod_mem fun i _ => pow_mem ?_ _
        refine mul_mem (intPoly_X _) (sum_mem fun t _ => mul_mem ?_ ?_)
        · refine prod_mem fun r _ => ?_
          split_ifs
          · exact intPoly_X _
          · exact one_mem _
        · refine add_mem ?_ (intPoly_C (Seed.value_integral F_alg _))
          cases t using Fin.lastCases
          · simp [zero_mem]
          · simp only [Fin.lastCases_castSucc]
            exact intPoly_C (((F.casc c).x _ _ _).2.map e.toIntAlgHom)

/-- Deformed trial matching `combTrial` with `PolynomialSensor.coefficient` on cascades `ιC` and
undeformed Mode-R ordinary legs on `D`. -/
def combDeform (v₀ : FinPlace K) (S_sp : ℝ) (n : ℕ)
    (conjK : 𝓞 K →+* 𝓞 K) (σ_any : F_alg →+* ℂ)
    (W : ∀ c : ιC, Coeffs (F.casc c).n (F.casc c).m (Integers v₀)) :
    DeformTrial (combTrial F e S_sp n) Unit where
  coeff s k x :=
    match s, k with
    | .inl i, k =>
      MvPolynomial.rename Sum.inl ((combTrial F e S_sp n).coeff (.inl i) k x)
    | .inr c, k =>
      MvPolynomial.rename Sum.inl (cascMarkPoly F n c k) *
        embedCasc F n c
          (coefficient (e.comp (Integers v₀).subtype) (W c) (Rat.castHom F_alg) (bNat n)
            (cascAssign F e n c x) (cascAssignConj F e n conjK c x) (fun i => (k i).val))
  unit s :=
    match s with
    | .inl _ => ⟨⟨0, Nat.card_pos⟩, fun _ => by simp [combTrial]⟩
    | .inr c => ⟨zeroRows (F.casc c).m n, fun x => by
        have h0 : (fun i : Fin (F.casc c).m => (zeroRows (F.casc c).m n i).val) = 0 := by
          funext i; rfl
        simp [cascMarkPoly, h0, coefficient_zero]⟩
  eval_one s k x :=
    match s, k with
    | .inl i, k => by
      have h : (evalD1 : MvPolynomial (CombVar F n ⊕ Unit) F_alg →ₐ[F_alg] _).toRingHom.comp
          (MvPolynomial.rename Sum.inl).toRingHom = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext <;> simp [evalD1]
      exact RingHom.congr_fun h _
    | .inr c, k => by
      rw [map_mul, evalD1_embedCasc]
      have h : (evalD1 : MvPolynomial (CombVar F n ⊕ Unit) F_alg →ₐ[F_alg] _).toRingHom.comp
          (MvPolynomial.rename Sum.inl).toRingHom = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext <;> simp [evalD1]
      rw [show evalD1 (MvPolynomial.rename Sum.inl (cascMarkPoly F n c k)) = cascMarkPoly F n c k
          from RingHom.congr_fun h _,
        coefficient_at_one σ_any]
      rfl

/-- Combined `x`-independent phase multiplier `Φ = ∏ c, multiplier_c`. -/
def combPhi (v₀ : FinPlace K) (n : ℕ)
    (W : ∀ c : ιC, Coeffs (F.casc c).n (F.casc c).m (Integers v₀)) :
    MvPolynomial (CombVar F n ⊕ Unit) F_alg :=
  ∏ c : ιC, embedCasc F n c (multiplier (e.comp (Integers v₀).subtype) (W c) (bNat n))

omit [Finite X] [Nonempty X] [Fintype J_sh] [Fintype D] [CharZero F_alg] [IsAlgClosed F_alg] in
lemma evalD1_combPhi (v₀ : FinPlace K) (n : ℕ)
    (W : ∀ c : ιC, Coeffs (F.casc c).n (F.casc c).m (Integers v₀)) :
    evalD1 (combPhi F e v₀ n W) = 1 := by
  unfold combPhi
  rw [map_prod]
  refine Finset.prod_eq_one fun c _ => ?_
  rw [evalD1_embedCasc, multiplier_at_one, map_one]

/-- Integrally cleared perturbed trial on `CombVar F n ⊕ Unit` for transferring `S.cold` to
`Z.coldLab v₀` via `Z.loss_cold`. -/
def combPertCleared (v₀ : FinPlace K) (S_sp : ℝ) (n : ℕ)
    (conjK : 𝓞 K →+* 𝓞 K)
    (W : ∀ c : ιC, Coeffs (F.casc c).n (F.casc c).m (Integers v₀))
    (r_c : ιC → 𝓞 K)
    (hclear : ∀ (c : ιC) (k : Key (F.casc c).n (F.casc c).m)
      (d : CascadeData.Edges (F.casc c).n (F.casc c).m →₀ ℕ),
      IsIntegral ℤ ((r_c c : K) * (((W c k).coeff d : Integers v₀) : K))) :
    Gauss.Trial F_alg (CombVar F n ⊕ Unit) (F.Assign (bNat n : ℝ)) where
  env := F.env (bNat n : ℝ)
  tap := (F.combTap S_sp (bNat n : ℝ)).view
  S := D ⊕ (Σ c : ιC, Fin (F.casc c).m)
  idx _ := Fin (Nat.card (F.Assign (bNat n : ℝ)))
  site _ := up (S_sp ^ 2)
  coeff s k x :=
    match s with
    | .inl i => MvPolynomial.rename Sum.inl ((combTrial F e S_sp n).coeff (.inl i) k x)
    | .inr ⟨c, i⟩ =>
      let g : Integers v₀ →+* MvPolynomial (CombVar F n ⊕ Unit) F_alg :=
        MvPolynomial.C.comp (e.comp (Integers v₀).subtype)
      let z : Input (F.casc c).n (F.casc c).m (MvPolynomial (CombVar F n ⊕ Unit) F_alg) :=
        fun j t => MvPolynomial.X (.inl (.inr (.inl ⟨c, (j, t)⟩)))
      let d : MvPolynomial (CombVar F n ⊕ Unit) F_alg := MvPolynomial.X (.inr ())
      (z 0 i * (MvPolynomial.C (e (r_c c : K)) ^ (6 * (F.casc c).n) *
        pass (Transmission.read g (W c) z) z d
          (change MvPolynomial.C (cascAssign F e n c x))
          (change MvPolynomial.C (cascAssignConj F e n conjK c x))
          (F.casc c).n le_rfl i)) ^ k.val
  sep := combTap_separates F S_sp (bNat n : ℝ)
  unit s := ⟨⟨0, Nat.card_pos⟩, fun _ => by cases s <;> simp [combTrial]⟩
  integral s k x := by
    cases s with
    | inl i =>
      dsimp only [combTrial]
      rw [map_pow]
      refine pow_mem ?_ _
      unfold PowerPrice.Rig.signal
      rw [map_sum]
      refine sum_mem fun t _ => ?_
      rw [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
      exact mul_mem (intPoly_X _) (intPoly_C ((F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).integral i t (x.1, x.2.1)))
    | inr ci =>
      rcases ci with ⟨c, i⟩
      let g : Integers v₀ →+* MvPolynomial (CombVar F n ⊕ Unit) F_alg :=
        MvPolynomial.C.comp (e.comp (Integers v₀).subtype)
      let z : Input (F.casc c).n (F.casc c).m (MvPolynomial (CombVar F n ⊕ Unit) F_alg) :=
        fun j t => MvPolynomial.X
          (.inl (.inr (.inl (Sigma.mk (β := fun c' : ιC => CascadeData.Edges (F.casc c').n (F.casc c').m) c (j, t)))))
      let d : MvPolynomial (CombVar F n ⊕ Unit) F_alg := MvPolynomial.X (.inr ())
      have hpass : MvPolynomial.C (e (r_c c : K)) ^ (6 * (F.casc c).n) *
          pass (Transmission.read g (W c) z) z d
            (change MvPolynomial.C (cascAssign F e n c x))
            (change MvPolynomial.C (cascAssignConj F e n conjK c x))
            (F.casc c).n le_rfl i ∈ intPoly (CombVar F n ⊕ Unit) F_alg :=
        cleared_pass_intPoly v₀ e (W c) (hclear c) z (fun _ _ => intPoly_X _) d (intPoly_X _)
          (change MvPolynomial.C (cascAssign F e n c x))
          (change MvPolynomial.C (cascAssignConj F e n conjK c x))
          (fun j t => intPoly_C (cascAssign_integral F e n c x j t))
          (fun j t => intPoly_C (cascAssignConj_integral F e n conjK c x j t))
          (F.casc c).n le_rfl i
      exact pow_mem (mul_mem (intPoly_X _) hpass) k.val

/-- Combined variable weight assignment at scale `b` (`> 0`). -/
def combWeight (n : ℕ) (S_sp : ℝ) (δ_ord : D → ℝ) (β_ord : D → Fin 2 → ℝ)
    (Δ : ∀ c : ιC, Fin ((F.casc c).n + 1) → Fin (F.casc c).m → ℝ)
    (pen : ∀ c : ιC, HermiteMap.Rows (F.casc c).m (bNat n) → ℝ) :
    CombVar F n → ℝ :=
  Sum.elim
    (fun p => F.ordMux.score 1 S_sp δ_ord β_ord p.1 p.2 / (bNat n : ℝ))
    (Sum.elim
      (fun p => (F.casc p.1).pertD (Δ p.1) S_sp p.2.1 p.2.2 / (bNat n : ℝ))
      (fun p => pen p.1 p.2))

/-- Dimension vanishing for `combTrial`: `(κ / Z.b j) * (combTrial ...).dim → 0`. -/
lemma combTrial_dim_vanish {S : Gauss.System e} (Z : Gauss.Zoom S) (S_sp κ : ℝ) :
    Asymptotic.mk Z.U (fun j => κ / (Z.b j : ℝ) * (combTrial F e S_sp (Z.b j)).dim) = 0 := by
  rw [Asymptotic.mk_eq_zero]
  have h1 : Tendsto (fun b : ℕ => Real.log (Nat.card (F.Assign (b : ℝ))) / (b : ℝ)) atTop (𝓝 0) :=
    F.tends_log_card.comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun b : ℕ => Real.log (b : ℝ) / (b : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have htot : Tendsto (fun b : ℕ =>
      κ * ((1 + (Fintype.card D : ℝ)) * (Real.log (Nat.card (F.Assign (b : ℝ))) / (b : ℝ)) +
        (∑ c : ιC, (2 * ((F.casc c).m : ℝ))) * (Real.log (b : ℝ) / (b : ℝ)))) atTop (𝓝 0) := by
    have ha := (h1.const_mul (1 + (Fintype.card D : ℝ))).add
      (hlog_div.const_mul (∑ c : ιC, (2 * ((F.casc c).m : ℝ))))
    simpa using ha.const_mul κ
  refine (htot.comp Z.tendsto_b).congr fun j => ?_
  have hb_eq : bNat (Z.b j) = Z.b j := bNat_eq_of_pos (Z.b_pos j)
  have hdim : (combTrial F e S_sp (Z.b j)).dim =
      (1 + (Fintype.card D : ℝ)) * Real.log (Nat.card (F.Assign (Z.b j : ℝ))) +
        (∑ c : ιC, (2 * ((F.casc c).m : ℝ))) * Real.log (Z.b j : ℝ) := by
    unfold Gauss.Trial.dim combTrial
    simp only [hb_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Nat.card_eq_fintype_card,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard (c : ιC) : (Fintype.card (HermiteMap.Rows (F.casc c).m (Z.b j)) : ℝ) =
        ((Z.b j : ℝ) ^ 2) ^ (F.casc c).m := by
      simp [HermiteMap.Rows]
    have hlog_c (c : ιC) : Real.log (Fintype.card (HermiteMap.Rows (F.casc c).m (Z.b j)) : ℝ) =
        2 * ((F.casc c).m : ℝ) * Real.log (Z.b j : ℝ) := by
      rw [hcard c, Real.log_pow, Real.log_pow]; ring
    simp_rw [hlog_c, ← Finset.sum_mul]
    ring
  rw [Function.comp_apply, hdim]
  field_simp [(Nat.cast_pos.mpr (Z.b_pos j)).ne']

end Defs

section BodyComparisons

private lemma mul_le_one_of_le {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans ((one_mul b).le.trans hb)

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_le_one_of_le (h1 a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))

private lemma leg_atSite_sum {L : PriceModel} {X I : Type} (s : Finset I)
    (f : I → Leg L X) (p : Plane) :
    (∑ i ∈ s, f i).atSite p = ∑ i ∈ s, (f i).atSite p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Leg.atSite_add, ih]

variable {K X J_sh D ιC F_alg : Type} [Field K] [NumberField K]
variable [Finite X] [Nonempty X] [Fintype J_sh] [Fintype D] [Fintype ιC]
variable [Field F_alg] [CharZero F_alg] [IsAlgClosed F_alg]
variable {A : Env X} (F : CascadeFamily K A J_sh D 1 ιC) (e : K →+* F_alg)

omit [Finite X] [Nonempty X] in
lemma unpertSignal_typed {B : Type} [CommRing B] (eK : K →+* B) (eSeed : ∀ b, Seed b → B)
    (b : ℝ) (c : ιC) (i : Fin (F.casc c).m) (V : Fin ((F.casc c).n + 1) → B) :
    (F.env b).Typed (F.casc c).sec (F.unpertSignal eK eSeed b c i V) := by
  intro x y hxy
  unfold CascadeFamily.unpertSignal
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  have hseed : x.2.2 ⟨c, t, i⟩ = y.2.2 ⟨c, t, i⟩ := hxy.2.2 ⟨c, t, i⟩ le_rfl
  rw [hseed]
  congr 1
  cases t using Fin.lastCases with
  | last => simp
  | cast j =>
    simp only [Fin.lastCases_castSucc]
    exact congrArg (fun a : 𝓞 K => eK (a : K)) ((F.casc c).x_typed j i (hxy.1 ((F.casc c).page j)))

omit [Finite X] [Nonempty X] [Fintype J_sh] [Fintype D] [Fintype ιC] in
lemma av_unpertSignal_le {B : Type} [Field B] (p : PriceAt B) (φ : F_alg →+* B)
    (b : ℝ) (c : ιC) (i : Fin (F.casc c).m) (V : Fin ((F.casc c).n + 1) → B)
    (hV : ∀ r : Fin ((F.casc c).n + 1), 1 ≤ r.val → p.av (V r) ≤ 1) (x : F.Assign b) :
    p.av (F.unpertSignal (φ.comp e) (fun _ s => φ (Seed.value F_alg s)) b c i V x) ≤ p.av (V 0) := by
  unfold CascadeFamily.unpertSignal
  rw [map_mul]
  refine mul_le_of_le_one_right (p.av.nonneg _) ?_
  refine Finset.sum_induction _ (fun y => p.av y ≤ 1)
    (fun _ _ h1 h2 => (p.ultra _ _).trans (max_le h1 h2)) (by simp) fun t _ => ?_
  rw [map_mul]
  refine mul_le_one_of_le ?_ (p.av.nonneg _) ?_
  · rw [map_prod]
    refine finset_prod_le_one_of_nonneg Finset.univ (fun _ _ => p.av.nonneg _) fun r _ => ?_
    split_ifs with hr
    · exact hV r hr.1
    · simp
  · refine (p.ultra _ _).trans (max_le ?_ ?_)
    · cases t using Fin.lastCases
      · simp
      · simp only [Fin.lastCases_castSucc]
        exact abv_le_one_of_isIntegral p.ultra (((F.casc c).x _ _ _).2.map (φ.comp e).toIntAlgHom)
    · exact abv_le_one_of_isIntegral p.ultra ((Seed.value_integral F_alg _).map φ.toIntAlgHom)

omit [Finite X] [Nonempty X] [Fintype ιC] in
lemma av_ordSignal_le {B : Type} [Field B] (p : PriceAt B) (φ : F_alg →+* B)
    (S_sp b : ℝ) (z_ord : ∀ i : D, F.ordMux.Term i → B) (i : D)
    (hz : ∀ t, p.av (z_ord i t) ≤ 1) (x : F.Assign b) :
    p.av ((F.ordMux.rig e 1 S_sp true b).signal φ z_ord i (x.1, x.2.1)) ≤ 1 := by
  unfold PowerPrice.Rig.signal
  refine Finset.sum_induction _ (fun y => p.av y ≤ 1)
    (fun _ _ h1 h2 => (p.ultra _ _).trans (max_le h1 h2)) (by simp) fun t _ => ?_
  rw [map_mul]
  refine mul_le_one_of_le (hz t) (p.av.nonneg _) ?_
  exact abv_le_one_of_isIntegral p.ultra
    (((F.ordMux.rig e 1 S_sp true b).integral i t (x.1, x.2.1)).map φ.toIntAlgHom)

/-- Evaluate the ordinary leg of `combTrial` at any generic `PriceAt B` to `Leg.power`. -/
lemma combTrial_leg_ord {B : Type} [Field B] (a : Gauss.Arena F_alg B) (p : PriceAt B)
    (S_sp : ℝ) (n : ℕ) (w : CombVar F n → ℝ) (i : D)
    (hz : ∀ t, p.av (a.x w (.inl ⟨i, t⟩)) ≤ 1) :
    (combTrial F e S_sp n).leg a p w (.inl i) =
      Leg.power p.lab (fun x : F.Assign (bNat n : ℝ) =>
        (F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).signal a.emb
          (fun i' t => a.x w (.inl ⟨i', t⟩)) i (x.1, x.2.1)) := by
  have hsig_le : ∀ x : F.Assign (bNat n : ℝ),
      p.av ((F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).signal a.emb
        (fun i' t => a.x w (.inl ⟨i', t⟩)) i (x.1, x.2.1)) ≤ 1 :=
    av_ordSignal_le F e p a.emb S_sp (bNat n : ℝ) (fun i' t => a.x w (.inl ⟨i', t⟩)) i hz
  have hg : ((combTrial F e S_sp n).leg a p w (.inl i)).Gen
      (fun (k : Fin (Nat.card (F.Assign (bNat n : ℝ)))) (x : F.Assign (bNat n : ℝ)) =>
        a.eval w ((combTrial F e S_sp n).coeff (.inl i) k x)) :=
    (combTrial F e S_sp n).gen_leg a p w (.inl i)
  have heq : (fun (k : Fin (Nat.card (F.Assign (bNat n : ℝ)))) (x : F.Assign (bNat n : ℝ)) =>
      a.eval w ((combTrial F e S_sp n).coeff (.inl i) k x)) =
      (fun (k : Fin (Nat.card (F.Assign (bNat n : ℝ)))) =>
        (fun x : F.Assign (bNat n : ℝ) =>
          (F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).signal a.emb
            (fun i' t => a.x w (.inl ⟨i', t⟩)) i (x.1, x.2.1)) ^ k.val) := by
    funext k x
    simp only [combTrial, map_pow, Pi.pow_apply, PowerPrice.Rig.signal, map_sum, map_mul,
      Gauss.Arena.eval_X, Gauss.Arena.eval_C]
  rw [heq] at hg
  exact hg.unique (Leg.gen_power_card (L := p.lab) hsig_le)

/-- Evaluate the cascade leg `.inr c` of `combTrial` at any generic `PriceAt B` to a multi-index
weighted power span. -/
lemma combTrial_leg_casc_gen {B : Type} [Field B] (a : Gauss.Arena F_alg B) (p : PriceAt B)
    (S_sp : ℝ) (n : ℕ) (w : CombVar F n → ℝ) (c : ιC) :
    ((combTrial F e S_sp n).leg a p w (.inr c)).Gen
      (fun k : HermiteMap.Rows (F.casc c).m (bNat n) =>
        (a.eval w (cascMarkPoly F n c k)) •
          ∏ i : Fin (F.casc c).m,
            (fun x : F.Assign (bNat n : ℝ) =>
              F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
                (bNat n : ℝ) c i (fun j => a.x w (.inr (.inl ⟨c, (j, i)⟩))) x) ^ (k i).val) := by
  have hg : ((combTrial F e S_sp n).leg a p w (.inr c)).Gen
      (fun (k : HermiteMap.Rows (F.casc c).m (bNat n)) (x : F.Assign (bNat n : ℝ)) =>
        a.eval w ((combTrial F e S_sp n).coeff (.inr c) k x)) :=
    (combTrial F e S_sp n).gen_leg a p w (.inr c)
  have heq : (fun (k : HermiteMap.Rows (F.casc c).m (bNat n)) (x : F.Assign (bNat n : ℝ)) =>
      a.eval w ((combTrial F e S_sp n).coeff (.inr c) k x)) =
      (fun k : HermiteMap.Rows (F.casc c).m (bNat n) =>
        (a.eval w (cascMarkPoly F n c k)) •
          ∏ i : Fin (F.casc c).m,
            (fun x : F.Assign (bNat n : ℝ) =>
              F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
                (bNat n : ℝ) c i (fun j => a.x w (.inr (.inl ⟨c, (j, i)⟩))) x) ^ (k i).val) := by
    funext k x
    dsimp only [combTrial]
    rw [map_mul]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_apply, Pi.pow_apply]
    congr 1
    let fEmb : CascadeData.Edges (F.casc c).n (F.casc c).m → CombVar F n :=
      fun p => Sum.inr (Sum.inl (Sigma.mk (β := fun c' : ιC => CascadeData.Edges (F.casc c').n (F.casc c').m) c p))
    have hcomp : (a.eval w).comp (MvPolynomial.rename fEmb).toRingHom =
        MvPolynomial.eval₂Hom a.emb (fun p => a.x w (fEmb p)) := by
      apply MvPolynomial.ringHom_ext <;> simp [Gauss.Arena.eval]
    exact (RingHom.congr_fun hcomp _).trans
      (eval_original_eq_unpertSignal F a.emb e (fun _ s => Seed.value F_alg s)
        (bNat n : ℝ) c (fun j i => a.x w (fEmb (j, i))) x (fun i => (k i).val))
  rwa [heq] at hg

/-- Unperturbed `combTrial` body at `w_unpen` (`pen = 0`) is bounded above by the full unperturbed
power-sensor body (`unpertRaw`). -/
lemma combTrial_unpen_price_le [Costs] {B : Type} [Field B] (a : Gauss.Arena F_alg B) (p : PriceAt B)
    (ha : a.Generic p) {S_sp : ℝ} (hS_ord : ∀ i t, 0 ≤ F.ordMux.score 1 S_sp 0 0 i t)
    (hS_casc : ∀ c, (F.casc c).start < S_sp) (n : ℕ) :
    let w₀ := combWeight F n S_sp 0 0 0 0
    (combTrial F e S_sp n).price a p w₀ ≤
      (Body.view p.lab (F.combTap S_sp (bNat n : ℝ)).view +
        (∑ i : D, (Leg.power p.lab (fun x : F.Assign (bNat n : ℝ) =>
          (F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).signal a.emb
            (fun i' t => a.x w₀ (.inl ⟨i', t⟩)) i (x.1, x.2.1))).atSite (up (S_sp ^ 2))) +
        (∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.power p.lab (fun x : F.Assign (bNat n : ℝ) =>
          F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
            (bNat n : ℝ) c i (fun j => a.x w₀ (.inr (.inl ⟨c, (j, i)⟩))) x)).atSite
          (up (S_sp ^ 2)))).cost (F.env (bNat n : ℝ)) := by
  intro w₀
  have hb_pos : (0 : ℝ) < (bNat n : ℝ) := Nat.cast_pos.mpr (bNat_pos n)
  have hord_av (i : D) (t : F.ordMux.Term i) : p.av (a.x w₀ (.inl ⟨i, t⟩)) ≤ 1 := by
    rw [ha.av_x, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (hS_ord i t) hb_pos.le)
  have hcasc_av (c : ιC) (j : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) :
      p.av (a.x w₀ (.inr (.inl ⟨c, (j, i)⟩))) ≤ 1 := by
    rw [ha.av_x, Real.exp_le_one_iff]
    have hd : 0 < (F.casc c).dEdge S_sp j i := (F.casc c).dEdge_pos (hS_casc c) j i
    exact neg_nonpos.mpr (div_nonneg (by simpa [combWeight, CascadeSpec.pertD] using hd.le) hb_pos.le)
  have hmark_av (c : ιC) (k : HermiteMap.Rows (F.casc c).m (bNat n)) :
      p.av (a.eval w₀ (cascMarkPoly F n c k)) ≤ 1 := by
    unfold cascMarkPoly; split_ifs
    · simp
    · rw [Gauss.Arena.eval_X, ha.av_x]; simp [w₀, combWeight]
  have hsep_lhs : ((combTrial F e S_sp n).body a p w₀).Sep :=
    (Body.sep_view (combTap_separates F S_sp _)).add_right _
  have hsep_rhs : (Body.view p.lab (F.combTap S_sp (bNat n : ℝ)).view +
      (∑ i : D, (Leg.power p.lab (fun x : F.Assign (bNat n : ℝ) =>
        (F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).signal a.emb
          (fun i' t => a.x w₀ (.inl ⟨i', t⟩)) i (x.1, x.2.1))).atSite (up (S_sp ^ 2))) +
      (∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.power p.lab (fun x : F.Assign (bNat n : ℝ) =>
        F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
          (bNat n : ℝ) c i (fun j => a.x w₀ (.inr (.inl ⟨c, (j, i)⟩))) x)).atSite
        (up (S_sp ^ 2)))).Sep :=
    ((Body.sep_view (combTap_separates F S_sp _)).add_right _).add_right _
  refine Costs.cost_mono _ hsep_lhs hsep_rhs ?_
  unfold Gauss.Trial.body
  rw [add_assoc]
  change Body.view p.lab (F.combTap S_sp (bNat n : ℝ)).view +
      ∑ s : D ⊕ ιC, ((combTrial F e S_sp n).leg a p w₀ s).atSite (up (S_sp ^ 2)) ≤ _
  rw [Fintype.sum_sum_type]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [combTrial_leg_ord F e a p S_sp n w₀ i (hord_av i)]
  · refine Finset.sum_le_sum fun c _ => ?_
    rw [← leg_atSite_sum]
    refine Leg.atSite_mono ?_ _
    have hgen := combTrial_leg_casc_gen F e a p S_sp n w₀ c
    have h1 : 1 ∈ Submodule.span p.lab.int (Set.range (fun k : HermiteMap.Rows (F.casc c).m (bNat n) =>
        (a.eval w₀ (cascMarkPoly F n c k)) •
          ∏ i : Fin (F.casc c).m,
            (fun x : F.Assign (bNat n : ℝ) =>
              F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
                (bNat n : ℝ) c i (fun j => a.x w₀ (.inr (.inl ⟨c, (j, i)⟩))) x) ^ (k i).val)) := by
      rw [hgen]; exact ((combTrial F e S_sp n).leg a p w₀ (.inr c)).one
    have heq : (combTrial F e S_sp n).leg a p w₀ (.inr c) = Leg.span p.lab _ h1 :=
      hgen.unique (Leg.gen_span _ h1)
    rw [heq]
    exact leg_prod_trunc_le_sum_power
      (fun i x => (av_unpertSignal_le F e p a.emb (bNat n : ℝ) c i _ (fun r _ => hcasc_av c r i) x).trans
        (hcasc_av c 0 i))
      (hmark_av c) h1

/-- Lower bound comparing penalized `combTrial` against single-column `Leg.series` minus the
vanishing `boseCost` truncation tail. -/
lemma sum_series_cost_le_combTrial_add_tail [Costs] {B : Type} [Field B]
    (a : Gauss.Arena F_alg B) (p : PriceAt B) (ha : a.Generic p)
    {S_sp : ℝ} (hS_ord : ∀ i t, 0 ≤ F.ordMux.score 1 S_sp 0 0 i t)
    (hS_casc : ∀ c, (F.casc c).start < S_sp) (n : ℕ)
    (penCol : ∀ c : ιC, Fin (F.casc c).m → ℕ → ℝ)
    (hpen0 : ∀ c i, penCol c i 0 = 0) (hpenMono : ∀ c i, Monotone (penCol c i)) :
    let penMulti : ∀ c : ιC, HermiteMap.Rows (F.casc c).m (bNat n) → ℝ :=
      fun c k => ∑ i : Fin (F.casc c).m, penCol c i (k i).val
    let w := combWeight F n S_sp 0 0 0 penMulti
    (Body.view p.lab (F.combTap S_sp (bNat n : ℝ)).view +
      (∑ i : D, (Leg.power p.lab (fun x : F.Assign (bNat n : ℝ) =>
        (F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).signal a.emb
          (fun i' t => a.x w (.inl ⟨i', t⟩)) i (x.1, x.2.1))).atSite (up (S_sp ^ 2))) +
      (∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.series p.lab (fun x : F.Assign (bNat n : ℝ) =>
        F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
          (bNat n : ℝ) c i (fun j => a.x w (.inr (.inl ⟨c, (j, i)⟩))) x) (penCol c i)).atSite
        (up (S_sp ^ 2)))).cost (F.env (bNat n : ℝ)) ≤
      (combTrial F e S_sp n).price a p w +
        ∑ c : ιC, ∑ i : Fin (F.casc c).m,
          boseCost (dist 0 (up (S_sp ^ 2))) ((bNat n : ℝ) * (F.casc c).dEdge S_sp 0 i) := by
  intro penMulti w
  have hb_pos : (0 : ℝ) < (bNat n : ℝ) := Nat.cast_pos.mpr (bNat_pos n)
  have hord_av (i : D) (t : F.ordMux.Term i) : p.av (a.x w (.inl ⟨i, t⟩)) ≤ 1 := by
    rw [ha.av_x, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (hS_ord i t) hb_pos.le)
  have hcasc_av (c : ιC) (j : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) :
      p.av (a.x w (.inr (.inl ⟨c, (j, i)⟩))) = Real.exp (-((F.casc c).dEdge S_sp j i / (bNat n : ℝ))) := by
    rw [ha.av_x]; simp [w, combWeight, CascadeSpec.pertD]
  have hcasc_le1 (c : ιC) (j : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) :
      p.av (a.x w (.inr (.inl ⟨c, (j, i)⟩))) ≤ 1 := by
    rw [hcasc_av, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg ((F.casc c).dEdge_pos (hS_casc c) j i).le hb_pos.le)
  have hsig_av (c : ιC) (i : Fin (F.casc c).m) (x : F.Assign (bNat n : ℝ)) :
      p.av (F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
        (bNat n : ℝ) c i (fun j => a.x w (.inr (.inl ⟨c, (j, i)⟩))) x) ≤
        Real.exp (-((F.casc c).dEdge S_sp 0 i / (bNat n : ℝ))) :=
    (av_unpertSignal_le F e p a.emb (bNat n : ℝ) c i _ (fun r _ => hcasc_le1 c r i) x).trans_eq
      (hcasc_av c 0 i)
  have hmark_av (c : ιC) (k : HermiteMap.Rows (F.casc c).m (bNat n)) :
      p.av (a.eval w (cascMarkPoly F n c k)) =
        Real.exp (-∑ i : Fin (F.casc c).m, penCol c i (k i).val) := by
    unfold cascMarkPoly; split_ifs with hk
    · subst hk; simp [zeroRows_val, hpen0]
    · rw [Gauss.Arena.eval_X, ha.av_x]; rfl
  let tailBody : Body p.lab (F.Assign (bNat n : ℝ)) :=
    ∑ c : ιC, ∑ i : Fin (F.casc c).m,
      (Leg.power p.lab ((fun x : F.Assign (bNat n : ℝ) =>
        F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
          (bNat n : ℝ) c i (fun j => a.x w (.inr (.inl ⟨c, (j, i)⟩))) x) ^ (bNat n ^ 2))).atSite
        (up (S_sp ^ 2))
  have hbody_le : Body.view p.lab (F.combTap S_sp (bNat n : ℝ)).view +
      (∑ i : D, (Leg.power p.lab (fun x : F.Assign (bNat n : ℝ) =>
        (F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).signal a.emb
          (fun i' t => a.x w (.inl ⟨i', t⟩)) i (x.1, x.2.1))).atSite (up (S_sp ^ 2))) +
      (∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.series p.lab (fun x : F.Assign (bNat n : ℝ) =>
        F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
          (bNat n : ℝ) c i (fun j => a.x w (.inr (.inl ⟨c, (j, i)⟩))) x) (penCol c i)).atSite
        (up (S_sp ^ 2))) ≤
      (combTrial F e S_sp n).body a p w + tailBody := by
    unfold Gauss.Trial.body
    change _ ≤ Body.view p.lab (F.combTap S_sp (bNat n : ℝ)).view +
        (∑ s : D ⊕ ιC, ((combTrial F e S_sp n).leg a p w s).atSite (up (S_sp ^ 2))) + tailBody
    rw [Fintype.sum_sum_type, add_assoc (Body.view _ _), add_assoc (Body.view _ _),
      add_assoc (∑ i : D, _)]
    refine add_le_add le_rfl (add_le_add ?_ ?_)
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [combTrial_leg_ord F e a p S_sp n w i (hord_av i)]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [← leg_atSite_sum, ← leg_atSite_sum, ← Leg.atSite_add]
      refine Leg.atSite_mono ?_ _
      have hgen := combTrial_leg_casc_gen F e a p S_sp n w c
      have h1 : 1 ∈ Submodule.span p.lab.int
          (Set.range (fun k : HermiteMap.Rows (F.casc c).m (bNat n) =>
            (a.eval w (cascMarkPoly F n c k)) •
              ∏ i : Fin (F.casc c).m,
                (fun x : F.Assign (bNat n : ℝ) =>
                  F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
                    (bNat n : ℝ) c i (fun j => a.x w (.inr (.inl ⟨c, (j, i)⟩))) x) ^ (k i).val)) := by
        rw [hgen]; exact ((combTrial F e S_sp n).leg a p w (.inr c)).one
      have heq : (combTrial F e S_sp n).leg a p w (.inr c) = Leg.span p.lab _ h1 :=
        hgen.unique (Leg.gen_span _ h1)
      rw [heq]
      exact sum_series_le_trunc_add_tail (bNat_pos n)
        (fun i x => (hsig_av c i x).trans (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (div_nonneg ((F.casc c).dEdge_pos (hS_casc c) 0 i).le hb_pos.le))))
        (hpen0 c) (hpenMono c) (hmark_av c) h1
  have hsep_body : ((combTrial F e S_sp n).body a p w).Sep :=
    (Body.sep_view (combTap_separates F S_sp _)).add_right _
  have hsep_lhs : (Body.view p.lab (F.combTap S_sp (bNat n : ℝ)).view +
      (∑ i : D, (Leg.power p.lab (fun x : F.Assign (bNat n : ℝ) =>
        (F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).signal a.emb
          (fun i' t => a.x w (.inl ⟨i', t⟩)) i (x.1, x.2.1))).atSite (up (S_sp ^ 2))) +
      (∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.series p.lab (fun x : F.Assign (bNat n : ℝ) =>
        F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
          (bNat n : ℝ) c i (fun j => a.x w (.inr (.inl ⟨c, (j, i)⟩))) x) (penCol c i)).atSite
        (up (S_sp ^ 2)))).Sep :=
    ((Body.sep_view (combTap_separates F S_sp _)).add_right _).add_right _
  have hcost1 := Costs.cost_mono (F.env (bNat n : ℝ)) hsep_lhs (hsep_body.add_right tailBody) hbody_le
  have habsorb : (combTrial F e S_sp n).body a p w + Body.tap p.lab 0 id =
      (combTrial F e S_sp n).body a p w := by
    unfold Gauss.Trial.body
    rw [add_right_comm, Body.tap, ← Body.view_sup]
    change Body.view p.lab ((F.combTap S_sp (bNat n : ℝ)).view ⊔ View.copy 0 id) + _ = _
    rw [sup_eq_left.mpr (combTap_has_zero F S_sp (bNat n : ℝ)).copy_le]
    rfl
  have hwire (ci : Σ c : ιC, Fin (F.casc c).m) :
      ((combTrial F e S_sp n).body a p w +
        (Leg.power p.lab ((fun x : F.Assign (bNat n : ℝ) =>
          F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
            (bNat n : ℝ) ci.1 ci.2 (fun j => a.x w (.inr (.inl ⟨ci.1, (j, ci.2)⟩))) x) ^
            (bNat n ^ 2))).atSite (up (S_sp ^ 2))).FrameLE
        ((combTrial F e S_sp n).body a p w)
        (boseCost (dist 0 (up (S_sp ^ 2))) ((bNat n : ℝ) * (F.casc ci.1).dEdge S_sp 0 ci.2)) := by
    have hpow_av (x : F.Assign (bNat n : ℝ)) :
        p.av (((fun x : F.Assign (bNat n : ℝ) =>
          F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
            (bNat n : ℝ) ci.1 ci.2 (fun j => a.x w (.inr (.inl ⟨ci.1, (j, ci.2)⟩))) x) ^
            (bNat n ^ 2)) x) ≤
          Real.exp (-((bNat n : ℝ) * (F.casc ci.1).dEdge S_sp 0 ci.2)) := by
      simp only [Pi.pow_apply, map_pow]
      refine (pow_le_pow_left₀ (p.av.nonneg _) (hsig_av ci.1 ci.2 x) (bNat n ^ 2)).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; field_simp [hb_pos.ne']
    have hw := Body.wire_power (L := p.lab) (v := (id : F.Assign (bNat n : ℝ) → F.Assign (bNat n : ℝ)))
      (fun _ _ h => congrArg _ h)
      (mul_pos hb_pos ((F.casc ci.1).dEdge_pos (hS_casc ci.1) 0 ci.2)) hpow_av 0 (up (S_sp ^ 2))
    have hadd := hw.add_left ((combTrial F e S_sp n).body a p w)
    rw [← add_assoc, habsorb] at hadd
    exact hadd
  have hsum := Body.frameLE_pay_sum Finset.univ ((combTrial F e S_sp n).body a p w) (fun ci _ => hwire ci)
  have htail_eq : tailBody = ∑ ci : Σ c : ιC, Fin (F.casc c).m,
      (Leg.power p.lab ((fun x : F.Assign (bNat n : ℝ) =>
        F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
          (bNat n : ℝ) ci.1 ci.2 (fun j => a.x w (.inr (.inl ⟨ci.1, (j, ci.2)⟩))) x) ^
          (bNat n ^ 2))).atSite (up (S_sp ^ 2)) := by
    dsimp only [tailBody]
    exact (Fintype.sum_sigma (fun ci : Σ c : ιC, Fin (F.casc c).m =>
      (Leg.power p.lab ((fun x : F.Assign (bNat n : ℝ) =>
        F.unpertSignal (a.emb.comp e) (fun _ s => a.emb (Seed.value F_alg s))
          (bNat n : ℝ) ci.1 ci.2 (fun j => a.x w (.inr (.inl ⟨ci.1, (j, ci.2)⟩))) x) ^
          (bNat n ^ 2))).atSite (up (S_sp ^ 2)))).symm
  have hcost2 := hsum.cost (F.env (bNat n : ℝ)) (hsep_body.add_right _) hsep_body
  rw [← htail_eq, Fintype.sum_sigma (f := fun ci : Σ c : ιC, Fin (F.casc c).m =>
    boseCost (dist 0 (up (S_sp ^ 2))) ((bNat n : ℝ) * (F.casc ci.1).dEdge S_sp 0 ci.2))] at hcost2
  exact hcost1.trans hcost2

/-- Penalty drop bound via `Degree.PenaltyTheory.bound` for `combTrial`. -/
lemma cascade_penalty_drop_bound [Costs] [Degree.PenaltyTheory] {S : Gauss.System e}
    (Z : Gauss.Zoom S) (hs : S.Valid) (v₀ : FinPlace K)
    {S_sp : ℝ} (hS_pos : 0 < S_sp)
    (hS_ord : ∀ i t, 0 ≤ F.ordMux.score 1 S_sp 0 0 i t)
    (hS_casc : ∀ c, (F.casc c).start + 1 < S_sp) (C₀ : ℝ) {ε_q : ℝ} (hε : 0 < ε_q) :
    let penMulti (n : ℕ) (c : ιC) (k : HermiteMap.Rows (F.casc c).m (bNat n)) : ℝ :=
      ∑ i : Fin (F.casc c).m, ε_q * penalty C₀ (((k i).val : ℝ) / (bNat n : ℝ))
    Asymptotic.mk Z.U (fun j =>
      S.coldPrice (combTrial F e S_sp (Z.b j)) (combWeight F (Z.b j) S_sp 0 0 0 0) -
      S.coldPrice (combTrial F e S_sp (Z.b j)) (combWeight F (Z.b j) S_sp 0 0 0 (penMulti (Z.b j)))) ≤
      Asymptotic.const Z.U (ε_q * ∑ c : ιC, ∑ i : Fin (F.casc c).m,
        PowerPrice.G (Real.exp (-2 * C₀))
          (0, S_sp ^ 2 * (F.casc c).sec.mass /
            ((S_sp ^ 2 - ((F.casc c).start + 1) * S_sp) * (F.casc c).l 0 i))) := by
  classical
  intro penMulti
  have hS_casc0 (c : ιC) : (F.casc c).start < S_sp := by linarith [hS_casc c]
  have hcold0 : Asymptotic.mk Z.U (fun j =>
        S.coldPrice (combTrial F e S_sp (Z.b j)) (combWeight F (Z.b j) S_sp 0 0 0 0)) =
      Asymptotic.mk Z.U (fun j =>
        (combTrial F e S_sp (Z.b j)).price S.arena (S.lab (Z.cold v₀ j))
          (combWeight F (Z.b j) S_sp 0 0 0 0)) :=
    Asymptotic.mk_eq.mpr (Z.loss_cold hs v₀ (fun n => combTrial F e S_sp n)
      (fun n => combWeight F n S_sp 0 0 0 0))
  have hcoldP : Asymptotic.mk Z.U (fun j =>
        S.coldPrice (combTrial F e S_sp (Z.b j)) (combWeight F (Z.b j) S_sp 0 0 0 (penMulti (Z.b j)))) =
      Asymptotic.mk Z.U (fun j =>
        (combTrial F e S_sp (Z.b j)).price S.arena (S.lab (Z.cold v₀ j))
          (combWeight F (Z.b j) S_sp 0 0 0 (penMulti (Z.b j)))) :=
    Asymptotic.mk_eq.mpr (Z.loss_cold hs v₀ (fun n => combTrial F e S_sp n)
      (fun n => combWeight F n S_sp 0 0 0 (penMulti n)))
  rw [Asymptotic.mk_sub, hcold0, hcoldP]
  let w0 (j : Z.I) := combWeight F (Z.b j) S_sp 0 0 0 0
  let wP (j : Z.I) := combWeight F (Z.b j) S_sp 0 0 0 (penMulti (Z.b j))
  let ordBody (j : Z.I) : Body (S.lab (Z.cold v₀ j)).lab (F.Assign (bNat (Z.b j) : ℝ)) :=
    Body.view (S.lab (Z.cold v₀ j)).lab (F.combTap S_sp (bNat (Z.b j) : ℝ)).view +
      ∑ i : D, (Leg.power (S.lab (Z.cold v₀ j)).lab (fun x : F.Assign (bNat (Z.b j) : ℝ) =>
        (F.ordMux.rig e 1 S_sp true (bNat (Z.b j) : ℝ)).signal S.arena.emb
          (fun i' t => S.arena.x (w0 j) (.inl ⟨i', t⟩)) i (x.1, x.2.1))).atSite (up (S_sp ^ 2))
  let cascSig (j : Z.I) (ci : Σ c : ιC, Fin (F.casc c).m) (x : F.Assign (bNat (Z.b j) : ℝ)) : S.B :=
    F.unpertSignal (S.arena.emb.comp e) (fun _ s => S.arena.emb (Seed.value F_alg s))
      (bNat (Z.b j) : ℝ) ci.1 ci.2 (fun r => S.arena.x (w0 j) (.inr (.inl ⟨ci.1, (r, ci.2)⟩))) x
  let penFn (j : Z.I) (_ : Σ c : ιC, Fin (F.casc c).m) (k : ℕ) : ℝ :=
    ε_q * penalty C₀ ((k : ℝ) / (bNat (Z.b j) : ℝ))
  let seriesCost (f : Z.I → (Σ c : ιC, Fin (F.casc c).m) → ℕ → ℝ) : Asymptotic Z.U :=
    Asymptotic.mk Z.U fun j =>
      (ordBody j + ∑ ci : Σ c : ιC, Fin (F.casc c).m,
        (Leg.series (S.lab (Z.cold v₀ j)).lab (cascSig j ci) (f j ci)).atSite (up (S_sp ^ 2))).cost
        (F.env (bNat (Z.b j) : ℝ))
  have hub0 : Asymptotic.mk Z.U (fun j => (combTrial F e S_sp (Z.b j)).price S.arena (S.lab (Z.cold v₀ j)) (w0 j)) ≤
      seriesCost 0 := by
    refine Asymptotic.monotone_mk fun j => ?_
    refine (combTrial_unpen_price_le F e S.arena (S.lab (Z.cold v₀ j)) (S.generic_lab _)
      hS_ord hS_casc0 (Z.b j)).trans_eq ?_
    congr 1
    dsimp only [ordBody, cascSig]
    rw [Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    have hsig_le : ∀ x, (S.lab (Z.cold v₀ j)).av (cascSig j ⟨c, i⟩ x) ≤ 1 := fun x => by
      refine (av_unpertSignal_le F e (S.lab (Z.cold v₀ j)) S.arena.emb _ c i _ (fun r _ => ?_) x).trans ?_
      · rw [(S.generic_lab _).av_x, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (div_nonneg (by simpa [w0, combWeight, CascadeSpec.pertD] using
          ((F.casc c).dEdge_pos (hS_casc0 c) r i).le) (Nat.cast_pos.mpr (bNat_pos _)).le)
      · rw [(S.generic_lab _).av_x, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (div_nonneg (by simpa [w0, combWeight, CascadeSpec.pertD] using
          ((F.casc c).dEdge_pos (hS_casc0 c) 0 i).le) (Nat.cast_pos.mpr (bNat_pos _)).le)
    exact congrArg (Leg.atSite · _) (Leg.series_zero_pen (L := (S.lab (Z.cold v₀ j)).lab) hsig_le).symm
  have hlbP : seriesCost penFn ≤
      Asymptotic.mk Z.U (fun j => (combTrial F e S_sp (Z.b j)).price S.arena (S.lab (Z.cold v₀ j)) (wP j)) := by
    have htail_zero : Asymptotic.mk Z.U (fun j =>
        ∑ c : ιC, ∑ i : Fin (F.casc c).m,
          boseCost (dist 0 (up (S_sp ^ 2))) ((bNat (Z.b j) : ℝ) * (F.casc c).dEdge S_sp 0 i)) = 0 := by
      rw [Asymptotic.mk_eq_zero]
      have ht : Tendsto (fun j : Z.I => ∑ c : ιC, ∑ i : Fin (F.casc c).m,
          boseCost (dist 0 (up (S_sp ^ 2))) ((bNat (Z.b j) : ℝ) * (F.casc c).dEdge S_sp 0 i))
          Z.U (𝓝 (∑ c : ιC, ∑ _i : Fin (F.casc c).m, (0 : ℝ))) := by
        refine tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun i _ => ?_
        have hmul : Tendsto (fun j : Z.I => (bNat (Z.b j) : ℝ) * (F.casc c).dEdge S_sp 0 i) Z.U atTop := by
          have hb : Tendsto (fun j : Z.I => (Z.b j : ℝ)) Z.U atTop :=
            tendsto_natCast_atTop_atTop.comp Z.tendsto_b
          refine (hb.atTop_mul_const ((F.casc c).dEdge_pos (hS_casc0 c) 0 i)).congr fun j => ?_
          rw [bNat_eq_of_pos (Z.b_pos j)]
        exact (boseCost_tendsto_atTop (dist 0 (up (S_sp ^ 2)))).comp hmul
      simpa using ht
    rw [← add_zero (Asymptotic.mk Z.U _), ← htail_zero, ← Asymptotic.mk_add]
    refine Asymptotic.monotone_mk fun j => ?_
    have h := sum_series_cost_le_combTrial_add_tail F e S.arena (S.lab (Z.cold v₀ j))
      (S.generic_lab _) hS_ord hS_casc0 (Z.b j)
      (fun c _ k => ε_q * penalty C₀ ((k : ℝ) / (bNat (Z.b j) : ℝ)))
      (fun _ _ => by simp [penalty_zero])
      (fun _ _ _ _ hkl => mul_le_mul_of_nonneg_left
        (penalty_nat_mono C₀ (Nat.cast_pos.mpr (bNat_pos _)) hkl) hε.le)
    refine le_trans (le_of_eq ?_) h
    congr 1
    dsimp only [ordBody, cascSig, penFn]
    rw [Fintype.sum_sigma]
    rfl
  refine (sub_le_sub hub0 hlbP).trans ?_
  have hsum_sig : (∑ c : ιC, ∑ i : Fin (F.casc c).m,
        PowerPrice.G (Real.exp (-2 * C₀))
          (0, S_sp ^ 2 * (F.casc c).sec.mass /
            ((S_sp ^ 2 - ((F.casc c).start + 1) * S_sp) * (F.casc c).l 0 i))) =
      ∑ ci : Σ c : ιC, Fin (F.casc c).m,
        PowerPrice.G (Real.exp (-2 * C₀))
          (0, S_sp ^ 2 * (F.casc ci.1).sec.mass /
            ((S_sp ^ 2 - ((F.casc ci.1).start + 1) * S_sp) * (F.casc ci.1).l 0 ci.2)) :=
    (Fintype.sum_sigma (fun ci : Σ c : ιC, Fin (F.casc c).m =>
      PowerPrice.G (Real.exp (-2 * C₀))
        (0, S_sp ^ 2 * (F.casc ci.1).sec.mass /
          ((S_sp ^ 2 - ((F.casc ci.1).start + 1) * S_sp) * (F.casc ci.1).l 0 ci.2)))).symm
  rw [hsum_sig, Finset.mul_sum, map_sum]
  suffices htele : ∀ T : Finset (Σ c : ιC, Fin (F.casc c).m),
      seriesCost 0 ≤
        seriesCost (fun j ci => if ci ∈ T then penFn j ci else 0) +
        ∑ ci ∈ T, Asymptotic.const Z.U (ε_q * PowerPrice.G (Real.exp (-2 * C₀))
          (0, S_sp ^ 2 * (F.casc ci.1).sec.mass /
            ((S_sp ^ 2 - ((F.casc ci.1).start + 1) * S_sp) * (F.casc ci.1).l 0 ci.2))) by
    rw [sub_le_iff_le_add']
    simpa using htele Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp; exact le_rfl
  | @insert ci T hci ih =>
    rw [Finset.sum_insert hci, ← add_assoc]
    refine ih.trans (add_le_add ?_ le_rfl)
    let rest (j : Z.I) : Body (S.lab (Z.cold v₀ j)).lab (F.Assign (bNat (Z.b j) : ℝ)) :=
      ordBody j + ∑ ci' ∈ Finset.univ.erase ci,
        (Leg.series (S.lab (Z.cold v₀ j)).lab (cascSig j ci')
          (if ci' ∈ T then penFn j ci' else 0)).atSite (up (S_sp ^ 2))
    let s_col : ℝ := (S_sp ^ 2 - ((F.casc ci.1).start + 1) * S_sp) * (F.casc ci.1).l 0 ci.2
    have hs_col_pos : 0 < s_col := mul_pos (by nlinarith [hS_casc ci.1]) ((F.casc ci.1).l_pos ci.2)
    have hH_pos : 0 < S_sp ^ 2 := sq_pos_of_pos hS_pos
    have hm_pos : 0 < S_sp ^ 2 * (F.casc ci.1).sec.mass / s_col :=
      div_pos (mul_pos hH_pos (F.casc ci.1).sec.mass_pos) hs_col_pos
    have hbd := Degree.PenaltyTheory.bound Z.U (Z.coldLab v₀).lab (fun j => (Z.b j : ℝ))
      (Z.coldLab v₀).rate (fun j => F.env (bNat (Z.b j) : ℝ)) rest
      (F.casc ci.1).sec (fun j => cascSig j ci)
      0 (S_sp ^ 2) s_col hH_pos hs_col_pos
      (fun j => penFn j ci)
      (fun x => ε_q * PowerPrice.G (Real.exp (-2 * C₀)) x)
      (by rw [sub_zero]; exact (PowerPrice.G_continuousAt _ hm_pos).const_mul ε_q)
      (Eventually.of_forall fun j => by
        have hb_eq : bNat (Z.b j) = Z.b j := bNat_eq_of_pos (Z.b_pos j)
        have hb_pos : (0 : ℝ) < (Z.b j : ℝ) := Nat.cast_pos.mpr (Z.b_pos j)
        refine ⟨((Body.sep_view (combTap_separates F S_sp _)).add_right _).add_right _,
          unpertSignal_typed F _ _ _ ci.1 ci.2 _, ?_, ?_, ?_, ?_⟩
        · intro x
          have h1 := av_unpertSignal_le F e (S.lab (Z.cold v₀ j)) S.arena.emb
            (bNat (Z.b j) : ℝ) ci.1 ci.2 (fun r => S.arena.x (w0 j) (.inr (.inl ⟨ci.1, (r, ci.2)⟩)))
            (fun r _ => by
              rw [(S.generic_lab _).av_x, Real.exp_le_one_iff]
              exact neg_nonpos.mpr (div_nonneg (by simpa [w0, combWeight, CascadeSpec.pertD] using
                ((F.casc ci.1).dEdge_pos (hS_casc0 ci.1) r ci.2).le)
                (Nat.cast_pos.mpr (bNat_pos _)).le)) x
          refine h1.trans_lt ?_
          rw [(S.generic_lab _).av_x, Real.exp_lt_exp, neg_lt_neg_iff]
          dsimp only [w0, combWeight, CascadeSpec.pertD, CascadeSpec.dEdge, s_col]
          simp only [Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, add_zero, Fin.val_zero, ↓reduceIte]
          rw [hb_eq]
          refine div_lt_div_of_pos_right ?_ hb_pos
          have hl_pos := (F.casc ci.1).l_pos ci.2
          nlinarith
        · simp [penFn, penalty_zero]
        · intro k1 k2 hkl
          exact mul_le_mul_of_nonneg_left
            (penalty_nat_mono C₀ (Nat.cast_pos.mpr (bNat_pos _)) hkl) hε.le
        · intro N _ k
          dsimp only [penFn]
          simp_rw [hb_eq, penalty_eq_powerPrice_pen C₀ hb_pos, ← Finset.mul_expect]
          exact mul_le_mul_of_nonneg_left
            (PowerPrice.expect_pen_le (Real.exp_pos _) hb_pos k 0) hε.le)
    rw [sub_zero] at hbd
    refine Eq.trans_le ?_ (hbd.trans_eq (congrArg (· + _) ?_))
    · refine congrArg (Asymptotic.mk Z.U) (funext fun j => congrArg (Body.cost · _) ?_)
      change ordBody j + ∑ ci' : Σ c : ιC, Fin (F.casc c).m,
          (Leg.series (S.lab (Z.cold v₀ j)).lab (cascSig j ci') (if ci' ∈ T then penFn j ci' else 0)).atSite (up (S_sp ^ 2)) =
        (ordBody j + ∑ ci' ∈ Finset.univ.erase ci,
          (Leg.series (S.lab (Z.cold v₀ j)).lab (cascSig j ci') (if ci' ∈ T then penFn j ci' else 0)).atSite (up (S_sp ^ 2))) +
          (Leg.series (S.lab (Z.cold v₀ j)).lab (cascSig j ci) 0).atSite (up (S_sp ^ 2))
      rw [add_assoc (ordBody j)]
      congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ci)]
      simp [hci]
    · refine congrArg (Asymptotic.mk Z.U) (funext fun j => congrArg (Body.cost · _) ?_)
      have habs : ordBody j + Body.tap (S.lab (Z.cold v₀ j)).lab (up 0) (cascSig j ci) = ordBody j := by
        dsimp only [ordBody]
        rw [add_right_comm, up_zero, Body.tap, ← Body.view_sup, sup_eq_left.mpr]
        exact (show (F.combTap S_sp (bNat (Z.b j) : ℝ)).view.Has 0 (cascSig j ci) from
          fun _ _ h => congrArg (cascSig j ci) (combTap_has_zero F S_sp _ h)).copy_le
      change (ordBody j + ∑ ci' ∈ Finset.univ.erase ci,
          (Leg.series (S.lab (Z.cold v₀ j)).lab (cascSig j ci') (if ci' ∈ T then penFn j ci' else 0)).atSite (up (S_sp ^ 2))) +
          (Leg.series (S.lab (Z.cold v₀ j)).lab (cascSig j ci) (penFn j ci)).atSite (up (S_sp ^ 2)) +
          Body.tap (S.lab (Z.cold v₀ j)).lab (up 0) (cascSig j ci) =
        ordBody j + ∑ ci' : Σ c : ιC, Fin (F.casc c).m,
          (Leg.series (S.lab (Z.cold v₀ j)).lab (cascSig j ci') (if ci' ∈ insert ci T then penFn j ci' else 0)).atSite (up (S_sp ^ 2))
      have hreassoc : (ordBody j + ∑ ci' ∈ Finset.univ.erase ci,
          (Leg.series (S.lab (Z.cold v₀ j)).lab (cascSig j ci') (if ci' ∈ T then penFn j ci' else 0)).atSite (up (S_sp ^ 2))) +
          (Leg.series (S.lab (Z.cold v₀ j)).lab (cascSig j ci) (penFn j ci)).atSite (up (S_sp ^ 2)) +
          Body.tap (S.lab (Z.cold v₀ j)).lab (up 0) (cascSig j ci) =
          (ordBody j + Body.tap (S.lab (Z.cold v₀ j)).lab (up 0) (cascSig j ci)) +
          ((Leg.series (S.lab (Z.cold v₀ j)).lab (cascSig j ci) (penFn j ci)).atSite (up (S_sp ^ 2)) +
            ∑ ci' ∈ Finset.univ.erase ci,
              (Leg.series (S.lab (Z.cold v₀ j)).lab (cascSig j ci') (if ci' ∈ T then penFn j ci' else 0)).atSite (up (S_sp ^ 2))) := by
        ac_rfl
      rw [hreassoc, habs]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ci)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun ci' hci' => ?_
        have hne : ci' ≠ ci := (Finset.mem_erase.mp hci').1
        simp [hne]

/-- Cold deformed-trial upper bound via `PolynomialSensor.geometric_evaluation` + `Z.loss_cold`:
at `Z.coldLab v₀`, `(combDeform ...).price` is bounded above by `F.pertRaw`. -/
lemma cascade_deform_cold_bound [Costs] {S : Gauss.System e} (Z : Gauss.Zoom S) (hs : S.Valid)
    (v₀ : FinPlace K) (S_sp : ℝ) (conjK : 𝓞 K →+* 𝓞 K) (σ_any : F_alg →+* ℂ)
    (W : ∀ c : ιC, Coeffs (F.casc c).n (F.casc c).m (Integers v₀))
    (htri : ∀ c : ιC, Triangular (F.casc c).l (W c))
    (δ_ord : D → ℝ) (β_ord : D → Fin 2 → ℝ)
    (Δ : ∀ c : ιC, Fin ((F.casc c).n + 1) → Fin (F.casc c).m → ℝ)
    {G : ℝ} (hG : 0 ≤ G)
    (hord_nn : ∀ i t, 0 ≤ F.ordMux.score 1 S_sp δ_ord β_ord i t)
    (hsep : ∀ c : ιC, Separated (F.casc c).l ((F.casc c).pertD (Δ c) S_sp) G ((F.casc c).r₀ * S_sp))
    (hS_pos : 0 < S_sp) :
    let w1 (n : ℕ) := combWeight F n S_sp δ_ord β_ord Δ 0
    let wD (n : ℕ) : Unit → ℝ := fun _ => -(G / (bNat n : ℝ))
    let z_ord_cold (j : Z.I) (i : D) (t : F.ordMux.Term i) : S.B :=
      S.arena.x (Sum.elim (w1 (Z.b j)) (wD (Z.b j))) (.inl (.inl ⟨i, t⟩))
    let z_casc_cold (j : Z.I) (c : ιC) : Input (F.casc c).n (F.casc c).m S.B :=
      fun r i => S.arena.x (Sum.elim (w1 (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, i)⟩)))
    let d_cold (j : Z.I) : S.B := S.arena.x (Sum.elim (w1 (Z.b j)) (wD (Z.b j))) (.inr ())
    let p_cold (j : Z.I) (c : ιC) :=
      Transmission.read (S.arena.emb.comp (e.comp (Integers v₀).subtype)) (W c) (z_casc_cold j c)
    (∀ n : ℕ, S.cold.av (S.arena.eval (Sum.elim (w1 n) (wD n)) (combPhi F e v₀ n W)) ≤ 1) ∧
    Asymptotic.mk Z.U (fun j =>
      (combDeform F e v₀ S_sp (Z.b j) conjK σ_any W).price S.arena S.cold
        (Sum.elim (w1 (Z.b j)) (wD (Z.b j)))) ≤
      F.pertRaw S_sp (Z.coldLab v₀) (fun j => (Z.b j : ℝ)) e S.arena.emb conjK
        z_ord_cold (fun j c i => z_casc_cold j c 0 i)
        (fun j c => Mmat (p_cold j c) (z_casc_cold j c) (d_cold j))
        (fun j c => Pmat (p_cold j c) (z_casc_cold j c) (d_cold j))
        (fun j c => Qmat (p_cold j c) (z_casc_cold j c) (d_cold j)) := by
  intro w1 wD z_ord_cold z_casc_cold d_cold p_cold
  choose r_c hr_abv hclear using fun c : ιC => exists_clear_coeffs v₀ (W c)
  have htriv_le (a : F_alg) : S.cold.av (S.arena.emb a) ≤ 1 := by
    rw [S.cold_emb]
    by_cases ha : a = 0
    · simp [ha]
    · simp [trivAV, ha]
  have hgeo (n : ℕ) (c : ιC) :=
    let wpert := Sum.elim (w1 n) (wD n)
    let z_c : Input (F.casc c).n (F.casc c).m S.B :=
      fun r i => S.arena.x wpert (.inl (.inr (.inl ⟨c, (r, i)⟩)))
    let d_c : S.B := S.arena.x wpert (.inr ())
    geometric_evaluation S.arena.emb (e.comp (Integers v₀).subtype) (Rat.castHom F_alg) (bNat n)
      S.cold.av S.cold.ultra (fun _ => htriv_le _) (fun _ => htriv_le _)
      hG (Nat.cast_pos.mpr (bNat_pos n)) (hsep c) (F.casc c).l_inj (htri c)
      z_c (fun r i => by rw [S.generic_cold.av_x]; rfl)
      d_c (by rw [S.generic_cold.av_x]; simp [wpert, wD])
  have hpass_av : ∀ {p : PriceAt S.B} (hp_int : ∀ a : F_alg, IsIntegral ℤ a → p.av (S.arena.emb a) ≤ 1)
      (c : ιC) (n : ℕ) (z_c : Input (F.casc c).n (F.casc c).m S.B) (d_c : S.B)
      (p_t : Table (F.casc c).n (F.casc c).m S.B)
      (hM_diag : ∀ j i, p.av (Mmat p_t z_c d_c j i i) = rad (bNat n : ℝ) ((F.casc c).pertD (Δ c) S_sp j.succ i))
      (hM_off : ∀ j i k, i ≠ k → p.av (Mmat p_t z_c d_c j i k) ≤
        rad (bNat n : ℝ) (max ((F.casc c).pertD (Δ c) S_sp j.succ i) ((F.casc c).pertD (Δ c) S_sp j.succ k) - G))
      (hP : ∀ j i k, p.av (Pmat p_t z_c d_c j i k) ≤ rad (bNat n : ℝ) ((F.casc c).r₀ * S_sp))
      (hQ : ∀ j i k, p.av (Qmat p_t z_c d_c j i k) ≤ rad (bNat n : ℝ) ((F.casc c).r₀ * S_sp))
      (x : F.Assign (bNat n : ℝ)) (r : ℕ) (hr : r ≤ (F.casc c).n) (i : Fin (F.casc c).m),
      p.av (pass p_t z_c d_c (change S.arena.emb (cascAssign F e n c x))
        (change S.arena.emb (cascAssignConj F e n conjK c x)) r hr i) ≤ 1 := by
    intro p hp_int c n z_c d_c p_t hMd hMo hP hQ x r hr
    have hb_pos : (0 : ℝ) < (bNat n : ℝ) := Nat.cast_pos.mpr (bNat_pos n)
    have hrad_le1 {y : ℝ} (hy : 0 ≤ y) : rad (bNat n : ℝ) y ≤ 1 := by
      rw [rad, Real.exp_le_one_iff]; exact neg_nonpos.mpr (div_nonneg hy hb_pos.le)
    have hM_le1 (j : Fin (F.casc c).n) (i k : Fin (F.casc c).m) : p.av (Mmat p_t z_c d_c j i k) ≤ 1 := by
      by_cases hik : i = k
      · subst hik; rw [hMd]; exact hrad_le1 (hG.trans ((hsep c).1 j.succ i).le)
      · exact (hMo j i k hik).trans (hrad_le1 (sub_nonneg.mpr
          (((hsep c).1 j.succ i).le.trans (le_max_left _ _))))
    have hP_le1 (j : Fin (F.casc c).n) (i k : Fin (F.casc c).m) : p.av (Pmat p_t z_c d_c j i k) ≤ 1 :=
      (hP j i k).trans (hrad_le1 (mul_nonneg (F.casc c).r₀_pos.le hS_pos.le))
    have hQ_le1 (j : Fin (F.casc c).n) (i k : Fin (F.casc c).m) : p.av (Qmat p_t z_c d_c j i k) ≤ 1 :=
      (hQ j i k).trans (hrad_le1 (mul_nonneg (F.casc c).r₀_pos.le hS_pos.le))
    have ha_le1 (j i) : p.av (change S.arena.emb (cascAssign F e n c x) j i) ≤ 1 :=
      hp_int _ (cascAssign_integral F e n c x j i)
    have hc_le1 (j i) : p.av (change S.arena.emb (cascAssignConj F e n conjK c x) j i) ≤ 1 :=
      hp_int _ (cascAssignConj_integral F e n conjK c x j i)
    induction r with
    | zero => intro i; exact ha_le1 _ i
    | succ r ih =>
      intro i
      simp only [pass, Pi.add_apply, Matrix.mulVec, dotProduct]
      refine (p.ultra _ _).trans (max_le ((p.ultra _ _).trans (max_le ((p.ultra _ _).trans (max_le (ha_le1 _ i) ?_)) ?_)) ?_)
      · refine Finset.sum_induction _ (fun y => p.av y ≤ 1)
          (fun _ _ h1 h2 => (p.ultra _ _).trans (max_le h1 h2)) (by simp) fun t _ => ?_
        rw [map_mul]; exact mul_le_one_of_le (hM_le1 _ i t) (p.av.nonneg _) (ih (Nat.le_of_succ_le hr) t)
      · refine Finset.sum_induction _ (fun y => p.av y ≤ 1)
          (fun _ _ h1 h2 => (p.ultra _ _).trans (max_le h1 h2)) (by simp) fun t _ => ?_
        rw [map_mul]; exact mul_le_one_of_le (hP_le1 _ i t) (p.av.nonneg _) (ha_le1 _ t)
      · refine Finset.sum_induction _ (fun y => p.av y ≤ 1)
          (fun _ _ h1 h2 => (p.ultra _ _).trans (max_le h1 h2)) (by simp) fun t _ => ?_
        rw [map_mul]; exact mul_le_one_of_le (hQ_le1 _ i t) (p.av.nonneg _) (hc_le1 _ t)
  constructor
  · intro n
    unfold combPhi
    rw [map_prod, map_prod]
    refine finset_prod_le_one_of_nonneg Finset.univ (fun _ _ => S.cold.av.nonneg _) fun c _ => ?_
    rw [Gauss.Arena.eval, eval₂Hom_embedCasc]
    exact (hgeo n c).1
  · let T_cl (n : ℕ) := combPertCleared F e v₀ S_sp n conjK W r_c hclear
    have hcl_eval (n : ℕ) (wpert : CombVar F n ⊕ Unit → ℝ)
        (c : ιC) (i : Fin (F.casc c).m) (k : Fin (Nat.card (F.Assign (bNat n : ℝ))))
        (x : F.Assign (bNat n : ℝ)) :
        S.arena.eval wpert ((T_cl n).coeff (.inr ⟨c, i⟩) k x) =
          (S.arena.emb (e (r_c c : K)) ^ (6 * (F.casc c).n) *
            F.pertSignal ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K)) (bNat n : ℝ)
              (fun s => S.arena.emb (Seed.value F_alg s))
              (fun s => S.arena.emb (Seed.value F_alg s)⁻¹)
              conjK c (fun t => S.arena.x wpert (.inl (.inr (.inl ⟨c, (0, t)⟩))))
              (Mmat (Transmission.read (S.arena.emb.comp (e.comp (Integers v₀).subtype)) (W c)
                  (fun r t => S.arena.x wpert (.inl (.inr (.inl ⟨c, (r, t)⟩)))))
                (fun r t => S.arena.x wpert (.inl (.inr (.inl ⟨c, (r, t)⟩))))
                (S.arena.x wpert (.inr ())))
              (Pmat (Transmission.read (S.arena.emb.comp (e.comp (Integers v₀).subtype)) (W c)
                  (fun r t => S.arena.x wpert (.inl (.inr (.inl ⟨c, (r, t)⟩)))))
                (fun r t => S.arena.x wpert (.inl (.inr (.inl ⟨c, (r, t)⟩))))
                (S.arena.x wpert (.inr ())))
              (Qmat (Transmission.read (S.arena.emb.comp (e.comp (Integers v₀).subtype)) (W c)
                  (fun r t => S.arena.x wpert (.inl (.inr (.inl ⟨c, (r, t)⟩)))))
                (fun r t => S.arena.x wpert (.inl (.inr (.inl ⟨c, (r, t)⟩))))
                (S.arena.x wpert (.inr ())))
              i x) ^ k.val := by
      dsimp only [T_cl, combPertCleared]
      rw [map_pow, map_mul, map_mul, map_pow, Gauss.Arena.eval_X, Gauss.Arena.eval_C]
      congr 1
      rw [mul_left_comm]
      congr 1
      unfold CascadeFamily.pertSignal
      congr 1
      let φ := S.arena.eval wpert
      have hmp := congrFun (map_pass φ
        (Transmission.read (MvPolynomial.C.comp (e.comp (Integers v₀).subtype)) (W c)
          (fun r t => MvPolynomial.X (.inl (.inr (.inl ⟨c, (r, t)⟩)))))
        (fun r t => MvPolynomial.X (.inl (.inr (.inl ⟨c, (r, t)⟩))))
        (MvPolynomial.X (.inr ()))
        (change MvPolynomial.C (cascAssign F e n c x))
        (change MvPolynomial.C (cascAssignConj F e n conjK c x))
        (F.casc c).n le_rfl) i
      simp only [Function.comp_apply] at hmp
      have hmr := map_read φ (MvPolynomial.C.comp (e.comp (Integers v₀).subtype)) (W c)
        (fun r t => MvPolynomial.X (.inl (.inr (.inl ⟨c, (r, t)⟩))))
      have hcomp_g : φ.comp (MvPolynomial.C.comp (e.comp (Integers v₀).subtype)) =
          S.arena.emb.comp (e.comp (Integers v₀).subtype) := by
        ext u; simp [φ]
      have hchg_z : change φ (fun r t => MvPolynomial.X (.inl (.inr (.inl ⟨c, (r, t)⟩)))) =
          fun r t => S.arena.x wpert (.inl (.inr (.inl ⟨c, (r, t)⟩))) := by
        funext r t; simp [change, φ]
      have hchg_a : change φ (change MvPolynomial.C (cascAssign F e n c x)) =
          change S.arena.emb (cascAssign F e n c x) := by
        funext r t; simp [change, φ]
      have hchg_c : change φ (change MvPolynomial.C (cascAssignConj F e n conjK c x)) =
          change S.arena.emb (cascAssignConj F e n conjK c x) := by
        funext r t; simp [change, φ]
      rw [hmr, hcomp_g, hchg_z, hchg_a, hchg_c, Gauss.Arena.eval_X] at hmp
      rw [hmp]
      have hpas := pass_eq_pertZRev F ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K))
        (bNat n : ℝ) (fun s => S.arena.emb (Seed.value F_alg s))
        (fun s => S.arena.emb (Seed.value F_alg s)⁻¹) conjK c
        (Transmission.read (S.arena.emb.comp (e.comp (Integers v₀).subtype)) (W c)
          (fun r t => S.arena.x wpert (.inl (.inr (.inl ⟨c, (r, t)⟩)))))
        (fun r t => S.arena.x wpert (.inl (.inr (.inl ⟨c, (r, t)⟩))))
        (S.arena.x wpert (.inr ())) x (F.casc c).n le_rfl i
      convert hpas using 2
      · funext r t; simp only [change, cascAssign, map_add]
        congr 1; cases r using Fin.lastCases <;> simp
      · funext r t; simp only [change, cascAssignConj, map_add, map_inv₀]
        congr 1; cases r using Fin.lastCases <;> simp
    have hcold_le (n : ℕ) :
        (combDeform F e v₀ S_sp n conjK σ_any W).price S.arena S.cold (Sum.elim (w1 n) (wD n)) ≤
          S.coldPrice (T_cl n) (Sum.elim (w1 n) (wD n)) := by
      let wpert := Sum.elim (w1 n) (wD n)
      refine Costs.cost_mono _ ((combDeform F e v₀ S_sp n conjK σ_any W).body_sep S.arena S.cold wpert)
        ((Body.sep_view (combTap_separates F S_sp _)).add_right _) ?_
      unfold DeformTrial.body Gauss.Trial.body
      change Body.view S.cold.lab _ + ∑ s : D ⊕ ιC, _ ≤
        Body.view S.cold.lab _ + ∑ s : D ⊕ (Σ c : ιC, Fin (F.casc c).m), _
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
      refine add_le_add le_rfl (add_le_add ?_ ?_)
      · refine Finset.sum_le_sum fun i _ => le_rfl
      · refine Finset.sum_le_sum fun c _ => ?_
        change ((combDeform F e v₀ S_sp n conjK σ_any W).leg S.arena S.cold wpert (.inr c)).atSite (up (S_sp ^ 2)) ≤
          ∑ i : Fin (F.casc c).m, ((T_cl n).leg S.arena S.cold wpert (.inr ⟨c, i⟩)).atSite (up (S_sp ^ 2))
        rw [← leg_atSite_sum]
        refine Leg.atSite_mono ?_ _
        obtain ⟨_, hMd, hMo, hP, hQ, M_mat, hM_int, hM_eq⟩ := hgeo n c
        let z_c : Input (F.casc c).n (F.casc c).m S.B :=
          fun r t => S.arena.x wpert (.inl (.inr (.inl ⟨c, (r, t)⟩)))
        let d_c : S.B := S.arena.x wpert (.inr ())
        let p_t := Transmission.read (S.arena.emb.comp (e.comp (Integers v₀).subtype)) (W c) z_c
        let sig_c (i : Fin (F.casc c).m) (x : F.Assign (bNat n : ℝ)) : S.B :=
          F.pertSignal ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K)) (bNat n : ℝ)
            (fun s => S.arena.emb (Seed.value F_alg s))
            (fun s => S.arena.emb (Seed.value F_alg s)⁻¹)
            conjK c (fun t => z_c 0 t) (Mmat p_t z_c d_c) (Pmat p_t z_c d_c) (Qmat p_t z_c d_c) i x
        have hsig_le1 (i : Fin (F.casc c).m) (x : F.Assign (bNat n : ℝ)) : S.cold.av (sig_c i x) ≤ 1 := by
          have hp1 := hpass_av (fun a _ => htriv_le a) c n z_c d_c p_t hMd hMo hP hQ x (F.casc c).n le_rfl i
          have hpas := pass_eq_pertZRev F ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K))
            (bNat n : ℝ) (fun s => S.arena.emb (Seed.value F_alg s))
            (fun s => S.arena.emb (Seed.value F_alg s)⁻¹) conjK c p_t z_c d_c x (F.casc c).n le_rfl i
          have hz0 : S.cold.av (z_c 0 i) ≤ 1 := by
            rw [S.generic_cold.av_x, Real.exp_le_one_iff]
            exact neg_nonpos.mpr (div_nonneg (hG.trans ((hsep c).1 0 i).le)
              (Nat.cast_pos.mpr (bNat_pos n)).le)
          have hsig_eq : sig_c i x = z_c 0 i * pass p_t z_c d_c
              (change S.arena.emb (cascAssign F e n c x))
              (change S.arena.emb (cascAssignConj F e n conjK c x)) (F.casc c).n le_rfl i := by
            unfold sig_c CascadeFamily.pertSignal; congr 1
            convert hpas.symm using 2
            · funext r t; simp only [change, cascAssign, map_add]; congr 1; cases r using Fin.lastCases <;> simp
            · funext r t; simp only [change, cascAssignConj, map_add, map_inv₀]; congr 1; cases r using Fin.lastCases <;> simp
          rw [hsig_eq, map_mul]
          exact mul_le_one_of_le hz0 (S.cold.av.nonneg _) hp1
        have hrc_av : S.cold.av (S.arena.emb (e (r_c c : K)) ^ (6 * (F.casc c).n)) = 1 := by
          have hne : e (r_c c : K) ≠ 0 := by
            intro h0
            have h1 : (r_c c : K) = 0 := e.injective (h0.trans (map_zero _).symm)
            have h2 := hr_abv c; rw [h1, map_zero] at h2; exact zero_ne_one h2
          rw [map_pow, S.cold_emb, trivAV]
          simp [hne]
        have hleg_eq (i : Fin (F.casc c).m) :
            (T_cl n).leg S.arena S.cold wpert (.inr ⟨c, i⟩) = Leg.power S.cold.lab (sig_c i) := by
          have hg : ((T_cl n).leg S.arena S.cold wpert (.inr ⟨c, i⟩)).Gen
              (fun (k : Fin (Nat.card (F.Assign (bNat n : ℝ)))) (x : F.Assign (bNat n : ℝ)) =>
                S.arena.eval wpert ((T_cl n).coeff (.inr ⟨c, i⟩) k x)) :=
            (T_cl n).gen_leg S.arena S.cold wpert (.inr ⟨c, i⟩)
          have heq : (fun (k : Fin (Nat.card (F.Assign (bNat n : ℝ)))) (x : F.Assign (bNat n : ℝ)) =>
              S.arena.eval wpert ((T_cl n).coeff (.inr ⟨c, i⟩) k x)) =
              (fun k : Fin (Nat.card (F.Assign (bNat n : ℝ))) =>
                (S.arena.emb (e (r_c c : K)) ^ (6 * (F.casc c).n) • sig_c i) ^ k.val) := by
            funext k x; exact hcl_eval n wpert c i k x
          rw [heq] at hg
          have hpow1 : Leg.power S.cold.lab (S.arena.emb (e (r_c c : K)) ^ (6 * (F.casc c).n) • sig_c i) =
              Leg.power S.cold.lab (sig_c i) := by
            simpa only [one_smul] using Leg.power_smul_eq (L := S.cold.lab)
              (a := S.arena.emb (e (r_c c : K)) ^ (6 * (F.casc c).n)) (b := 1)
              (hrc_av.trans (map_one S.cold.av).symm) (sig_c i)
          rw [← hpow1]
          refine hg.unique (Leg.gen_power_card (L := S.cold.lab) fun x => ?_)
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, hrc_av, one_mul]
          exact hsig_le1 i x
        simp_rw [hleg_eq]
        have hcl_sum : (∑ i : Fin (F.casc c).m, Leg.power S.cold.lab (sig_c i)).Closed :=
          Leg.Closed.sum fun i _ => Leg.closed_power _ _
        have hdef_gen : ((combDeform F e v₀ S_sp n conjK σ_any W).leg S.arena S.cold wpert (.inr c)).Gen
            (fun (k : HermiteMap.Rows (F.casc c).m (bNat n)) (x : F.Assign (bNat n : ℝ)) =>
              S.arena.eval wpert ((combDeform F e v₀ S_sp n conjK σ_any W).coeff (.inr c) k x)) := rfl
        refine hdef_gen.le fun k => ?_
        have hmark_eq : S.arena.eval wpert (MvPolynomial.rename Sum.inl (cascMarkPoly F n c k)) = 1 ∨
            S.cold.av (S.arena.eval wpert (MvPolynomial.rename Sum.inl (cascMarkPoly F n c k))) = 1 := by
          unfold cascMarkPoly; split_ifs
          · left; simp
          · right
            rw [MvPolynomial.rename_X, Gauss.Arena.eval_X, S.generic_cold.av_x]
            simp [wpert, w1, combWeight]
        have hmark_av : S.cold.av (S.arena.eval wpert (MvPolynomial.rename Sum.inl (cascMarkPoly F n c k))) ≤ 1 := by
          rcases hmark_eq with h1 | h1 <;> simp [h1]
        have hfun_eq : (fun x : F.Assign (bNat n : ℝ) =>
            S.arena.eval wpert ((combDeform F e v₀ S_sp n conjK σ_any W).coeff (.inr c) k x)) =
            (S.arena.eval wpert (MvPolynomial.rename Sum.inl (cascMarkPoly F n c k))) •
              ∑ l : HermiteMap.Cols (F.casc c).m (bNat n),
                (M_mat k l) • (∏ i : Fin (F.casc c).m, sig_c i ^ (l i).val) := by
          funext x
          dsimp only [combDeform]
          rw [map_mul, Gauss.Arena.eval, eval₂Hom_embedCasc]
          simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.prod_apply, Pi.pow_apply]
          congr 1
          have hm := congrFun (hM_eq (cascAssign F e n c x) (cascAssignConj F e n conjK c x)) k
          rw [← hm]
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1
          unfold HermiteMap.powers
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1
          rw [Matrix.mulVec_diagonal]
          have hpas := pass_eq_pertZRev F ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K))
            (bNat n : ℝ) (fun s => S.arena.emb (Seed.value F_alg s))
            (fun s => S.arena.emb (Seed.value F_alg s)⁻¹) conjK c p_t z_c d_c x (F.casc c).n le_rfl i
          unfold sig_c CascadeFamily.pertSignal; congr 1
          convert hpas using 2
          · funext r t; simp only [change, cascAssign, map_add]; congr 1; cases r using Fin.lastCases <;> simp
          · funext r t; simp only [change, cascAssignConj, map_add, map_inv₀]; congr 1; cases r using Fin.lastCases <;> simp
        rw [hfun_eq]
        refine S.cold.lab.smul_mem hmark_av (Submodule.sum_mem _ fun l _ => ?_)
        refine S.cold.lab.smul_mem (hM_int k l) ?_
        change (∏ i : Fin (F.casc c).m, sig_c i ^ (l i).val) ∈ hcl_sum.subring
        refine hcl_sum.subring.prod_mem fun i _ => ?_
        change sig_c i ^ (l i).val ∈ (∑ j : Fin (F.casc c).m, Leg.power S.cold.lab (sig_c j)).space
        have hmem := (Leg.gen_power (L := S.cold.lab) (hsig_le1 i)).mem (l i).val
        have hle : Leg.power S.cold.lab (sig_c i) ≤ ∑ j : Fin (F.casc c).m, Leg.power S.cold.lab (sig_c j) := by
          have hsub : ({i} : Finset (Fin (F.casc c).m)) ⊆ Finset.univ := Finset.subset_univ _
          simpa using Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun j => Leg.power S.cold.lab (sig_c j)) hsub fun j _ _ => (Leg.power _ _).nonneg
        exact hle hmem
    have hloss := Asymptotic.mk_eq.mpr (Z.loss_cold hs v₀ T_cl (fun n => Sum.elim (w1 n) (wD n)))
    refine (Asymptotic.monotone_mk fun j => hcold_le (Z.b j)).trans ?_
    rw [hloss]
    refine le_of_eq (congrArg (Asymptotic.mk Z.U) (funext fun j => ?_))
    have hb_eq : bNat (Z.b j) = Z.b j := bNat_eq_of_pos (Z.b_pos j)
    let wpert := Sum.elim (w1 (Z.b j)) (wD (Z.b j))
    let p_j := S.lab (Z.cold v₀ j)
    have hord_av (i : D) (t : F.ordMux.Term i) : p_j.av (z_ord_cold j i t) ≤ 1 := by
      rw [(S.generic_lab _).av_x, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (div_nonneg (hord_nn i t) (Nat.cast_pos.mpr (bNat_pos _)).le)
    have hrc_av (c : ιC) : p_j.av (S.arena.emb (e (r_c c : K)) ^ (6 * (F.casc c).n)) = 1 := by
      rw [map_pow, S.av_base (Z.t_pos j), hr_abv c, Real.one_rpow, one_pow]
    have hsc (c : ιC) :=
      scores p_j.av p_j.ultra hG (Nat.cast_pos.mpr (bNat_pos (Z.b j))) (hsep c) (F.casc c).l_inj
        (S.arena.emb.comp (e.comp (Integers v₀).subtype))
        (fun a => by
          change p_j.av (S.arena.emb (e (a : K))) ≤ 1
          rw [S.av_base (Z.t_pos j)]
          exact Real.rpow_le_one (v₀.abv.nonneg _) ((v₀.abv_le_one_iff (a : K)).mpr a.2) (Z.t_pos j).le)
        (htri c) (z_casc_cold j c)
        (fun r t => by rw [(S.generic_lab _).av_x]; rfl)
        (d_cold j) (by rw [(S.generic_lab _).av_x]; simp [wD])
    have hsig_le1 (c : ιC) (i : Fin (F.casc c).m) (x : F.Assign (bNat (Z.b j) : ℝ)) :
        p_j.av (F.pertSignal ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K)) (bNat (Z.b j) : ℝ)
          (fun s => S.arena.emb (Seed.value F_alg s))
          (fun s => S.arena.emb (Seed.value F_alg s)⁻¹) conjK c
          (fun t => z_casc_cold j c 0 t)
          (Mmat (p_cold j c) (z_casc_cold j c) (d_cold j))
          (Pmat (p_cold j c) (z_casc_cold j c) (d_cold j))
          (Qmat (p_cold j c) (z_casc_cold j c) (d_cold j)) i x) ≤ 1 := by
      obtain ⟨hMd, hMo, hP, hQ⟩ := hsc c
      have hp1 := hpass_av (fun a ha => abv_le_one_of_isIntegral p_j.ultra (ha.map S.arena.emb.toIntAlgHom))
        c (Z.b j) (z_casc_cold j c) (d_cold j) (p_cold j c) hMd hMo hP hQ x (F.casc c).n le_rfl i
      have hpas := pass_eq_pertZRev F ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K))
        (bNat (Z.b j) : ℝ) (fun s => S.arena.emb (Seed.value F_alg s))
        (fun s => S.arena.emb (Seed.value F_alg s)⁻¹) conjK c (p_cold j c)
        (z_casc_cold j c) (d_cold j) x (F.casc c).n le_rfl i
      have hz0 : p_j.av (z_casc_cold j c 0 i) ≤ 1 := by
        rw [(S.generic_lab _).av_x, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (div_nonneg (hG.trans ((hsep c).1 0 i).le)
          (Nat.cast_pos.mpr (bNat_pos _)).le)
      have hsig_eq : F.pertSignal ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K)) (bNat (Z.b j) : ℝ)
          (fun s => S.arena.emb (Seed.value F_alg s))
          (fun s => S.arena.emb (Seed.value F_alg s)⁻¹) conjK c
          (fun t => z_casc_cold j c 0 t)
          (Mmat (p_cold j c) (z_casc_cold j c) (d_cold j))
          (Pmat (p_cold j c) (z_casc_cold j c) (d_cold j))
          (Qmat (p_cold j c) (z_casc_cold j c) (d_cold j)) i x =
          z_casc_cold j c 0 i * pass (p_cold j c) (z_casc_cold j c) (d_cold j)
            (change S.arena.emb (cascAssign F e (Z.b j) c x))
            (change S.arena.emb (cascAssignConj F e (Z.b j) conjK c x)) (F.casc c).n le_rfl i := by
        unfold CascadeFamily.pertSignal; congr 1
        convert hpas.symm using 2
        · funext r t; simp only [change, cascAssign, map_add]; congr 1; cases r using Fin.lastCases <;> simp
        · funext r t; simp only [change, cascAssignConj, map_add, map_inv₀]; congr 1; cases r using Fin.lastCases <;> simp
      rw [hsig_eq, map_mul]
      exact mul_le_one_of_le hz0 (p_j.av.nonneg _) hp1
    have hbody_eq : Body.view p_j.lab (F.combTap S_sp (bNat (Z.b j) : ℝ)).view +
        (∑ s : D ⊕ (Σ c : ιC, Fin (F.casc c).m),
          ((T_cl (Z.b j)).leg S.arena p_j wpert s).atSite (up (S_sp ^ 2))) =
        Body.view p_j.lab (F.combTap S_sp (bNat (Z.b j) : ℝ)).view +
          (∑ i : D, (Leg.power p_j.lab (fun x : F.Assign (bNat (Z.b j) : ℝ) =>
            (F.ordMux.rig e 1 S_sp true (bNat (Z.b j) : ℝ)).signal S.arena.emb
              (z_ord_cold j) i (x.1, x.2.1))).atSite (up (S_sp ^ 2))) +
          (∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.power p_j.lab (fun x : F.Assign (bNat (Z.b j) : ℝ) =>
            F.pertSignal ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K)) (bNat (Z.b j) : ℝ)
              (fun s => S.arena.emb (Seed.value F_alg s))
              (fun s => S.arena.emb (Seed.value F_alg s)⁻¹) conjK c
              (fun t => z_casc_cold j c 0 t)
              (Mmat (p_cold j c) (z_casc_cold j c) (d_cold j))
              (Pmat (p_cold j c) (z_casc_cold j c) (d_cold j))
              (Qmat (p_cold j c) (z_casc_cold j c) (d_cold j)) i x)).atSite (up (S_sp ^ 2))) := by
      rw [add_assoc, Fintype.sum_sum_type, Fintype.sum_sigma]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ => congrArg (Leg.atSite · _) ?_
        have hg : ((T_cl (Z.b j)).leg S.arena p_j wpert (.inl i)).Gen
            (fun (k : Fin (Nat.card (F.Assign (bNat (Z.b j) : ℝ)))) (x : F.Assign (bNat (Z.b j) : ℝ)) =>
              S.arena.eval wpert ((T_cl (Z.b j)).coeff (.inl i) k x)) :=
          (T_cl (Z.b j)).gen_leg S.arena p_j wpert (.inl i)
        have heq : (fun (k : Fin (Nat.card (F.Assign (bNat (Z.b j) : ℝ)))) (x : F.Assign (bNat (Z.b j) : ℝ)) =>
            S.arena.eval wpert ((T_cl (Z.b j)).coeff (.inl i) k x)) =
            (fun k : Fin (Nat.card (F.Assign (bNat (Z.b j) : ℝ))) =>
              (fun x : F.Assign (bNat (Z.b j) : ℝ) =>
                (F.ordMux.rig e 1 S_sp true (bNat (Z.b j) : ℝ)).signal S.arena.emb
                  (z_ord_cold j) i (x.1, x.2.1)) ^ k.val) := by
          funext k x
          dsimp only [T_cl, combPertCleared, combTrial]
          rw [map_pow, map_pow]
          congr 1
          unfold PowerPrice.Rig.signal
          simp only [map_sum, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C,
            Gauss.Arena.eval_X, Gauss.Arena.eval_C]
          rfl
        rw [heq] at hg
        exact hg.unique (Leg.gen_power_card (L := p_j.lab)
          (av_ordSignal_le F e p_j S.arena.emb S_sp _ (z_ord_cold j) i (hord_av i)))
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => congrArg (Leg.atSite · _) ?_
        let sig_c (x : F.Assign (bNat (Z.b j) : ℝ)) : S.B :=
          F.pertSignal ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K)) (bNat (Z.b j) : ℝ)
            (fun s => S.arena.emb (Seed.value F_alg s))
            (fun s => S.arena.emb (Seed.value F_alg s)⁻¹) conjK c
            (fun t => z_casc_cold j c 0 t)
            (Mmat (p_cold j c) (z_casc_cold j c) (d_cold j))
            (Pmat (p_cold j c) (z_casc_cold j c) (d_cold j))
            (Qmat (p_cold j c) (z_casc_cold j c) (d_cold j)) i x
        have hg : ((T_cl (Z.b j)).leg S.arena p_j wpert (.inr ⟨c, i⟩)).Gen
            (fun (k : Fin (Nat.card (F.Assign (bNat (Z.b j) : ℝ)))) (x : F.Assign (bNat (Z.b j) : ℝ)) =>
              S.arena.eval wpert ((T_cl (Z.b j)).coeff (.inr ⟨c, i⟩) k x)) :=
          (T_cl (Z.b j)).gen_leg S.arena p_j wpert (.inr ⟨c, i⟩)
        have heq : (fun (k : Fin (Nat.card (F.Assign (bNat (Z.b j) : ℝ)))) (x : F.Assign (bNat (Z.b j) : ℝ)) =>
            S.arena.eval wpert ((T_cl (Z.b j)).coeff (.inr ⟨c, i⟩) k x)) =
            (fun k : Fin (Nat.card (F.Assign (bNat (Z.b j) : ℝ))) =>
              (S.arena.emb (e (r_c c : K)) ^ (6 * (F.casc c).n) • sig_c) ^ k.val) := by
          funext k x; exact hcl_eval (Z.b j) wpert c i k x
        rw [heq] at hg
        have hpow1 : Leg.power p_j.lab (S.arena.emb (e (r_c c : K)) ^ (6 * (F.casc c).n) • sig_c) =
            Leg.power p_j.lab sig_c := by
          simpa only [one_smul] using Leg.power_smul_eq (L := p_j.lab)
            (a := S.arena.emb (e (r_c c : K)) ^ (6 * (F.casc c).n)) (b := 1)
            ((hrc_av c).trans (map_one p_j.av).symm) sig_c
        rw [← hpow1]
        refine hg.unique (Leg.gen_power_card (L := p_j.lab) fun x => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, hrc_av c, one_mul]
        exact hsig_le1 c i x
    have hcost_eq : (T_cl (Z.b j)).price S.arena p_j wpert =
        (Body.view p_j.lab (F.combTap S_sp (bNat (Z.b j) : ℝ)).view +
          (∑ i : D, (Leg.power p_j.lab (fun x : F.Assign (bNat (Z.b j) : ℝ) =>
            (F.ordMux.rig e 1 S_sp true (bNat (Z.b j) : ℝ)).signal S.arena.emb
              (z_ord_cold j) i (x.1, x.2.1))).atSite (up (S_sp ^ 2))) +
          (∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.power p_j.lab (fun x : F.Assign (bNat (Z.b j) : ℝ) =>
            F.pertSignal ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K)) (bNat (Z.b j) : ℝ)
              (fun s => S.arena.emb (Seed.value F_alg s))
              (fun s => S.arena.emb (Seed.value F_alg s)⁻¹) conjK c
              (fun t => z_casc_cold j c 0 t)
              (Mmat (p_cold j c) (z_casc_cold j c) (d_cold j))
              (Pmat (p_cold j c) (z_casc_cold j c) (d_cold j))
              (Qmat (p_cold j c) (z_casc_cold j c) (d_cold j)) i x)).atSite (up (S_sp ^ 2)))).cost
          (F.env (bNat (Z.b j) : ℝ)) := by
      unfold Gauss.Trial.price Gauss.Trial.body
      change (Body.view p_j.lab (F.combTap S_sp (bNat (Z.b j) : ℝ)).view +
          ∑ s : D ⊕ (Σ c : ιC, Fin (F.casc c).m),
            ((T_cl (Z.b j)).leg S.arena p_j wpert s).atSite (up (S_sp ^ 2))).cost
          (F.env (bNat (Z.b j) : ℝ)) = _
      rw [hbody_eq]
    rw [hcost_eq]
    have hcast_eq : ∀ (b1 b2 : ℝ), b1 = b2 →
        (Body.view p_j.lab (F.combTap S_sp b1).view +
          (∑ i : D, (Leg.power p_j.lab (fun x : F.Assign b1 =>
            (F.ordMux.rig e 1 S_sp true b1).signal S.arena.emb
              (z_ord_cold j) i (x.1, x.2.1))).atSite (up (S_sp ^ 2))) +
          (∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.power p_j.lab (fun x : F.Assign b1 =>
            F.pertSignal ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K)) b1
              (fun s => S.arena.emb (Seed.value F_alg s))
              (fun s => S.arena.emb (Seed.value F_alg s)⁻¹) conjK c
              (fun t => z_casc_cold j c 0 t)
              (Mmat (p_cold j c) (z_casc_cold j c) (d_cold j))
              (Pmat (p_cold j c) (z_casc_cold j c) (d_cold j))
              (Qmat (p_cold j c) (z_casc_cold j c) (d_cold j)) i x)).atSite (up (S_sp ^ 2)))).cost
          (F.env b1) =
        (Body.view p_j.lab (F.combTap S_sp b2).view +
          (∑ i : D, (Leg.power p_j.lab (fun x : F.Assign b2 =>
            (F.ordMux.rig e 1 S_sp true b2).signal S.arena.emb
              (z_ord_cold j) i (x.1, x.2.1))).atSite (up (S_sp ^ 2))) +
          (∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.power p_j.lab (fun x : F.Assign b2 =>
            F.pertSignal ((S.arena.emb.comp e).comp (algebraMap (𝓞 K) K)) b2
              (fun s => S.arena.emb (Seed.value F_alg s))
              (fun s => S.arena.emb (Seed.value F_alg s)⁻¹) conjK c
              (fun t => z_casc_cold j c 0 t)
              (Mmat (p_cold j c) (z_casc_cold j c) (d_cold j))
              (Pmat (p_cold j c) (z_casc_cold j c) (d_cold j))
              (Qmat (p_cold j c) (z_casc_cold j c) (d_cold j)) i x)).atSite (up (S_sp ^ 2)))).cost
          (F.env b2) := by
      rintro b1 _ rfl; rfl
    exact hcast_eq _ _ (congrArg (Nat.cast : ℕ → ℝ) hb_eq)

end BodyComparisons

section PropA1

variable {K X J_sh D ιC F_alg : Type} [Field K] [NumberField K]
variable [Fintype X] [Nonempty X] [Fintype J_sh] [Fintype D] [Fintype ιC]
variable [Field F_alg] [CharZero F_alg] [IsAlgClosed F_alg]

omit [IsAlgClosed F_alg] in
/-- Every complex embedding `σ : K →+* ℂ` extends to any algebraic extension `F_alg` of `ℚ`
containing `K` via `e : K →+* F_alg`. -/
lemma exists_extend_embedding [Algebra.IsAlgebraic ℚ F_alg]
    (e : K →+* F_alg) (σ : K →+* ℂ) :
    ∃ τ : F_alg →+* ℂ, τ.comp e = σ := by
  let : Algebra K F_alg := e.toAlgebra
  let : Algebra K ℂ := σ.toAlgebra
  have : IsScalarTower ℚ K F_alg := IsScalarTower.of_algebraMap_eq fun q => by
    have h : (algebraMap K F_alg).comp (algebraMap ℚ K) = algebraMap ℚ F_alg :=
      Subsingleton.elim _ _
    exact (RingHom.congr_fun h q).symm
  have : Algebra.IsAlgebraic K F_alg := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let φ : F_alg →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨φ.toRingHom, RingHom.ext fun x => φ.commutes x⟩

/-- Uniform expectation of a function depending only on the first coordinate of a product. -/
private lemma expect_prod_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℝ) :
    (𝔼 p : α × β, f p.1) = 𝔼 a : α, f a := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.card_univ, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hb : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_comm (Fintype.card α : ℝ), mul_div_mul_left _ _ hb]

/-- Uniform finite signal on `J_sh → X` induced by cascade `c` under `σ : K →+* ℂ`. -/
def cascSignal {A : Env X} (F : CascadeFamily K A J_sh D 1 ιC) (σ : K →+* ℂ) (c : ιC) :
    CascadeData.Signal (F.casc c).n (F.casc c).m (J_sh → X) where
  px _ := (Fintype.card (J_sh → X) : ℝ)⁻¹
  px_nonneg _ := by positivity
  px_sum := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (Fintype.card (J_sh → X) : ℝ) := by positivity
    exact mul_inv_cancel₀ hpos.ne'
  x a j i :=
    Fin.lastCases 0 (fun j' => σ (((F.casc c).x j' i (a ((F.casc c).page j')) : 𝓞 K) : K)) j
  x_tail _ := by
    funext i
    simp

/-- Projection from combined assignments `F.Assign (bNat n)` to the cascade-`c` signal + noise space. -/
def projCasc {A : Env X} (F : CascadeFamily K A J_sh D 1 ιC) (n : ℕ) (c : ιC)
    (x : F.Assign (bNat n : ℝ)) :
    (J_sh → X) × (CascadeData.Edges (F.casc c).n (F.casc c).m → Seed (bNat n : ℝ)) :=
  (x.1, fun e => x.2.2 ⟨c, e⟩)

/-- Uniform expectation over `F.Assign (bNat n)` of a function factoring through `projCasc`
equals the weighted sum over `cascSignal` and `Noise.prob`. -/
lemma expect_assign_projCasc {A : Env X} (F : CascadeFamily K A J_sh D 1 ιC)
    (σ : K →+* ℂ) (n : ℕ) [Fintype (Seed (bNat n : ℝ))] (c : ιC)
    (f : (J_sh → X) × (CascadeData.Edges (F.casc c).n (F.casc c).m → Seed (bNat n : ℝ)) → ℝ) :
    (𝔼 x : F.Assign (bNat n : ℝ), f (projCasc F n c x)) =
      ∑ u : (J_sh → X) × (CascadeData.Edges (F.casc c).n (F.casc c).m → Seed (bNat n : ℝ)),
        ((cascSignal F σ c).px u.1 * Noise.prob u.2) * f u := by
  let e1 : (F.CascNoise → Seed (bNat n : ℝ)) ≃
      (∀ c' : ιC, CascadeData.Edges (F.casc c').n (F.casc c').m → Seed (bNat n : ℝ)) :=
    { toFun g c' e := g ⟨c', e⟩
      invFun g p := g p.1 p.2
      left_inv _ := rfl
      right_inv _ := rfl }
  let e2 := e1.trans (Equiv.piSplitAt c (fun c' : ιC =>
    CascadeData.Edges (F.casc c').n (F.casc c').m → Seed (bNat n : ℝ)))
  let eFull : F.Assign (bNat n : ℝ) ≃
      ((J_sh → X) × (CascadeData.Edges (F.casc c).n (F.casc c).m → Seed (bNat n : ℝ))) ×
      ((F.ordMux.Noise → Seed (bNat n : ℝ)) ×
        (∀ c' : {c' : ιC // c' ≠ c},
          CascadeData.Edges (F.casc c'.1).n (F.casc c'.1).m → Seed (bNat n : ℝ))) :=
    { toFun x := ((x.1, (e2 x.2.2).1), (x.2.1, (e2 x.2.2).2))
      invFun y := (y.1.1, (y.2.1, e2.symm (y.1.2, y.2.2)))
      left_inv x := by ext <;> simp
      right_inv y := by rcases y with ⟨⟨a, b⟩, ⟨c1, d⟩⟩; simp }
  have hproj (x : F.Assign (bNat n : ℝ)) : projCasc F n c x = (eFull x).1 := rfl
  have hex : (𝔼 x : F.Assign (bNat n : ℝ), f (projCasc F n c x)) =
      𝔼 y : ((J_sh → X) × (CascadeData.Edges (F.casc c).n (F.casc c).m → Seed (bNat n : ℝ))) ×
        ((F.ordMux.Noise → Seed (bNat n : ℝ)) ×
          (∀ c' : {c' : ιC // c' ≠ c},
            CascadeData.Edges (F.casc c'.1).n (F.casc c'.1).m → Seed (bNat n : ℝ))), f y.1 := by
    simp_rw [hproj]
    exact Fintype.expect_equiv eFull _ _ fun _ => rfl
  rw [hex, expect_prod_fst]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    div_eq_inv_mul, mul_inv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [cascSignal, Noise.prob]

omit [Fintype D] [Fintype ιC] in
/-- `refCharge` of `cascSignal` reduces to single-sheet expectation over `X`. -/
lemma cascSignal_refCharge_eq {A : Env X} (F : CascadeFamily K A J_sh D 1 ιC)
    (σ : K →+* ℂ) (c : ιC) (D_c : CascadeData (F.casc c).n (F.casc c).m) :
    (cascSignal F σ c).refCharge D_c =
      (∑ i : Fin (F.casc c).m, D_c.pTail i) / 2 +
      ∑ j : Fin (F.casc c).n,
        ((𝔼 x : X, (D_c.nodes j).energy
            ((fun i => σ (((F.casc c).x j i x : 𝓞 K) : K)) - (D_c.nodes j).μ)) +
          (D_c.nodes j).G.trace.re) / 2 := by
  unfold CascadeData.Signal.refCharge CascadeData.Sample.charge
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold CascadeData.Sample.B CascadeData.Sample.c
  congr 2
  have h1 : (∑ t : J_sh → X, (cascSignal F σ c).ref.px t *
      (D_c.nodes j).energy ((cascSignal F σ c).ref.x t j.castSucc - (D_c.nodes j).μ)) =
      𝔼 a : J_sh → X, (D_c.nodes j).energy
        ((fun i => σ (((F.casc c).x j i (a ((F.casc c).page j)) : 𝓞 K) : K)) - (D_c.nodes j).μ) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [CascadeData.Signal.ref, CascadeData.Signal.sample, cascSignal]
  rw [h1]
  let eqv := Equiv.piSplitAt ((F.casc c).page j) (fun _ : J_sh => X)
  have h2 := Fintype.expect_equiv eqv
    (fun a : J_sh → X => (D_c.nodes j).energy
      ((fun i => σ (((F.casc c).x j i (a ((F.casc c).page j)) : 𝓞 K) : K)) - (D_c.nodes j).μ))
    (fun p : X × ({s : J_sh // s ≠ (F.casc c).page j} → X) => (D_c.nodes j).energy
      ((fun i => σ (((F.casc c).x j i p.1 : 𝓞 K) : K)) - (D_c.nodes j).μ))
    (fun _ => rfl)
  rw [h2]
  exact expect_prod_fst (fun x : X => (D_c.nodes j).energy
    ((fun i => σ (((F.casc c).x j i x : 𝓞 K) : K)) - (D_c.nodes j).μ))

/-- Archimedean polytorus bound (`DeformArch`) for `combDeform` + `combPhi` at an infinite place `w`,
combining `ordSignal_modeR_norm_le_one` with `PolynomialSensor.analytic_evaluation`. -/
lemma cascade_deform_arch_bound [IsGalois ℚ K] {A : Env X}
    (F : CascadeFamily K A J_sh D 1 ιC) (e : K →+* F_alg)
    (v₀ : FinPlace K) (S_sp : ℝ) (n : ℕ) [Fintype (Seed (bNat n : ℝ))]
    (w : InfinitePlace K) (σ_any : F_alg →+* ℂ)
    (W : ∀ c : ιC, Coeffs (F.casc c).n (F.casc c).m (Integers v₀))
    (D_c : ∀ c : ιC, CascadeData (F.casc c).n (F.casc c).m)
    (C₀ M_gate : ℝ) {κ q η : ℝ} (hk : 0 < κ) (hq : 0 ≤ q)
    (V_bd : D → ℝ)
    (hV_bd : ∀ i (a : X),
      ‖w.embedding (((F.ordMux.win i).x a : K) / ((F.ordMux.win i).d : K))‖ ≤ Real.exp (V_bd i))
    (hanal : ∀ (c : ιC) (τ : F_alg →+* ℂ),
      τ.comp e = w.embedding →
      ∀ (z : CascadeData.Transfer.Vars (F.casc c).n (F.casc c).m),
        (D_c c).onPolytorus (CascadeData.pack z) →
        ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M_gate) →
        evaluator τ (CascadeData.pack z) d
          (multiplier (e.comp (Integers v₀).subtype) (W c) (bNat n)) ≠ 0 ∧
        ∑ u : (J_sh → X) × (CascadeData.Edges (F.casc c).n (F.casc c).m → Seed (bNat n : ℝ)),
          ((cascSignal F w.embedding c).px u.1 * Noise.prob u.2) *
            polyCost C₀ τ z d (e.comp (Integers v₀).subtype) (W c) (Rat.castHom F_alg) (bNat n)
              (fun j i => Fin.lastCases 0 (fun j' => e ((F.casc c).x j' i (u.1 ((F.casc c).page j')))) j +
                Seed.value F_alg (u.2 (j, i)))
              (fun j i => Fin.lastCases 0
                  (fun j' => e (conjInt w.embedding ((F.casc c).x j' i (u.1 ((F.casc c).page j'))))) j +
                (Seed.value F_alg (u.2 (j, i)))⁻¹) ≤
          (bNat n : ℝ) * ((cascSignal F w.embedding c).refCharge (D_c c) + η)) :
    let t := κ / (bNat n : ℝ)
    let penMulti (c : ιC) (k : HermiteMap.Rows (F.casc c).m (bNat n)) : ℝ :=
      ∑ i : Fin (F.casc c).m, (κ / (1 + q)) * penalty C₀ (((k i).val : ℝ) / (bNat n : ℝ))
    let w₀ := combWeight F n S_sp 0 0 0 penMulti
    let w₂ := combWeight F n S_sp 0 0 0 0
    let w₁ := combWeight F n S_sp (κ • V_bd)
      (fun i _ => -κ * (Real.log ‖w.embedding (F.ordMux.win i).d‖ + Real.log 7))
      (fun c => κ • (D_c c).ρ) 0
    let wD : Unit → ℝ := fun _ => -((κ * M_gate) / (bNat n : ℝ))
    ∃ Bmax : ℝ,
      DeformArch e w (combDeform F e v₀ S_sp n (conjInt w.embedding) σ_any W)
        (combPhi F e v₀ n W)
        (Sum.elim (fun a => (w₁ a - w₀ a + q * (w₂ a - w₀ a)) / t) (fun d => wD d / t))
        ((bNat n : ℝ) * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_c c) + η))
        Bmax := by
  intro t penMulti w₀ w₂ w₁ wD
  have hb_pos : (0 : ℝ) < (bNat n : ℝ) := Nat.cast_pos.mpr (bNat_pos n)
  have ht_pos : 0 < t := div_pos hk hb_pos
  have h1q_pos : 0 < 1 + q := by linarith
  by_cases hτ_ex : ∃ τ : F_alg →+* ℂ, τ.comp e = w.embedding
  · obtain ⟨τ₀, hτ₀⟩ := hτ_ex
    -- Compact uniform positive lower bound for each cascade's `‖phaseVal‖^(bNat n)` on polytorus × disk.
    have hmult_lb : ∀ c : ιC, ∃ δ : ℝ, 0 < δ ∧
        ∀ (z : CascadeData.Transfer.Vars (F.casc c).n (F.casc c).m),
          (D_c c).onPolytorus (CascadeData.pack z) →
          ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M_gate) →
            δ ≤ ‖CascadeData.Arithmetic.phase
              (CascadeData.Arithmetic.localValues v₀ w.embedding (W c) z) d ^ bNat n‖ := by
      intro c
      let K_tor : Set (CascadeData.Transfer.Vars (F.casc c).n (F.casc c).m) :=
        Set.pi Set.univ fun edge => Metric.sphere (0 : ℂ) (Real.exp ((D_c c).ρ edge.1 edge.2))
      let K_set := K_tor ×ˢ Metric.closedBall (0 : ℂ) (Real.exp (-M_gate))
      have hK_cpt : IsCompact K_set :=
        (isCompact_univ_pi fun _ => isCompact_sphere _ _).prod (isCompact_closedBall _ _)
      have hK_ne : K_set.Nonempty := by
        refine ⟨(fun edge => (Real.exp ((D_c c).ρ edge.1 edge.2) : ℂ), 0), ?_, ?_⟩
        · intro edge _
          rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
        · simp [Metric.mem_closedBall, (Real.exp_pos _).le]
      let g_fn : CascadeData.Transfer.Vars (F.casc c).n (F.casc c).m × ℂ → ℝ :=
        fun p => ‖CascadeData.Arithmetic.phase
          (CascadeData.Arithmetic.localValues v₀ w.embedding (W c) p.1) p.2 ^ bNat n‖
      have hg_cont : Continuous g_fn := by
        have hp : Continuous (fun p : CascadeData.Transfer.Vars (F.casc c).n (F.casc c).m × ℂ =>
            CascadeData.Arithmetic.phase
              (CascadeData.Arithmetic.localValues v₀ w.embedding (W c) p.1) p.2) :=
          CascadeData.Arithmetic.phase_cont
            ((CascadeData.Arithmetic.values_continuous _).comp continuous_fst) continuous_snd
        exact (hp.pow _).norm
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_cpt.exists_isMinOn hK_ne hg_cont.continuousOn
      have htor₀ : (D_c c).onPolytorus (CascadeData.pack p₀.1) := fun j i => by
        have h := hp₀_mem.1 (j, i) (Set.mem_univ _)
        simpa [Metric.mem_sphere, CascadeData.pack] using h
      have hd₀ : ‖p₀.2‖ ≤ Real.exp (-M_gate) := by
        simpa [Metric.mem_closedBall] using hp₀_mem.2
      have hne₀ := (hanal c τ₀ hτ₀ p₀.1 htor₀ p₀.2 hd₀).1
      have hev₀ : evaluator τ₀ (CascadeData.pack p₀.1) p₀.2
            (multiplier (e.comp (Integers v₀).subtype) (W c) (bNat n)) =
          CascadeData.Arithmetic.phase
            (CascadeData.Arithmetic.localValues v₀ w.embedding (W c) p₀.1) p₀.2 ^ bNat n := by
        rw [eval_multiplier, read_complex]
        have hc_eq : τ₀.comp (e.comp (Integers v₀).subtype) = atInfinity v₀ w.embedding := by
          ext u; exact RingHom.congr_fun hτ₀ (u : K)
        rw [hc_eq]; rfl
      rw [hev₀] at hne₀
      refine ⟨g_fn p₀, norm_pos_iff.mpr hne₀, fun z hz d hd => ?_⟩
      have hmem : (z, d) ∈ K_set := by
        refine ⟨fun edge _ => ?_, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right]; exact hz edge.1 edge.2
        · rw [Metric.mem_closedBall, dist_zero_right]; exact hd
      change g_fn p₀ ≤ g_fn (z, d)
      exact hp₀_min hmem
    choose δ_c hδ_pos hδ_le using hmult_lb
    let M_val : ℝ := (bNat n : ℝ) * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_c c) + η)
    refine ⟨M_val - ∑ c : ιC, Real.log (δ_c c),
      deformArch_of_embedding e w _ _ _ M_val _ fun τ z hτ hz => ?_⟩
    -- Unpack variable projections from `z`.
    let z_ord (i : D) (term : F.ordMux.Term i) : ℂ := z (.inl (.inl ⟨i, term⟩))
    let z_casc (c : ιC) : CascadeData.Transfer.Vars (F.casc c).n (F.casc c).m :=
      fun edge => z (.inl (.inr (.inl ⟨c, edge⟩)))
    let d_val : ℂ := z (.inr ())
    have hcomp_g : τ.comp (e.comp (Integers v₀).subtype) = atInfinity v₀ w.embedding := by
      ext u; exact RingHom.congr_fun hτ (u : K)
    -- 1. Ordinary variable norms and Mode-R bound `≤ 1`.
    have hz_ord (i : D) (term : F.ordMux.Term i) :
        ‖z_ord i term‖ = Real.exp ((F.ordMux.score 1 S_sp (κ • V_bd)
          (fun i' _ => -κ * (Real.log ‖(τ.comp e) (F.ordMux.win i').d‖ + Real.log 7)) i term -
          F.ordMux.score 1 S_sp 0 0 i term) / κ) := by
      rw [hτ]
      have h1 := hz (.inl (.inl ⟨i, term⟩))
      dsimp only [z_ord, Sum.elim, w₁, w₀, w₂, combWeight, t] at h1 ⊢
      rw [h1]
      congr 1
      simp only [sub_self, mul_zero, add_zero]
      field_simp [hb_pos.ne', hk.ne']
    have hord_le1 (i : D) (x : F.Assign (bNat n : ℝ)) :
        ‖(F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).signal τ z_ord i (x.1, x.2.1)‖ ≤ 1 :=
      ordSignal_modeR_norm_le_one F.ordMux e τ S_sp (bNat n : ℝ) hk V_bd
        (fun i' a => by rw [hτ]; exact hV_bd i' a) z_ord hz_ord i (x.1, x.2.1)
    -- 2. Cascade edge polytorus condition and gate bound.
    have htor (c : ιC) : (D_c c).onPolytorus (CascadeData.pack (z_casc c)) := fun r i => by
      have h1 := hz (.inl (.inr (.inl ⟨c, (r, i)⟩)))
      dsimp only [z_casc, CascadeData.pack, Sum.elim, w₁, w₀, w₂, combWeight, t] at h1 ⊢
      rw [h1]
      congr 1
      simp only [sub_self, mul_zero, add_zero, CascadeSpec.pertD,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      field_simp [hb_pos.ne', hk.ne']
      ring
    have hd_le : ‖d_val‖ ≤ Real.exp (-M_gate) := by
      have h1 := hz (.inr ())
      dsimp only [d_val, Sum.elim, wD, t] at h1 ⊢
      rw [h1]
      refine le_of_eq (congrArg Real.exp ?_)
      field_simp [hb_pos.ne', hk.ne']
    -- 3. Cascade marker norms.
    have hmark_norm (c : ιC) (k : HermiteMap.Rows (F.casc c).m (bNat n)) :
        ‖MvPolynomial.eval₂Hom τ z (MvPolynomial.rename Sum.inl (cascMarkPoly F n c k))‖ =
          Real.exp (-(bNat n : ℝ) * ∑ i : Fin (F.casc c).m, penalty C₀ (((k i).val : ℝ) / (bNat n : ℝ))) := by
      unfold cascMarkPoly
      split_ifs with hk0
      · subst hk0
        simp only [map_one, norm_one]
        have hsum0 : (∑ i : Fin (F.casc c).m, penalty C₀ (((zeroRows (F.casc c).m n i).val : ℝ) / (bNat n : ℝ))) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [zeroRows, penalty_zero]
        rw [hsum0, mul_zero, Real.exp_zero]
      · simp only [MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
        rw [hz (.inl (.inr (.inr ⟨c, k⟩)))]
        congr 1
        dsimp only [Sum.elim, w₁, w₀, w₂, combWeight, penMulti, t]
        simp only [Pi.zero_apply, zero_sub, ← Finset.mul_sum]
        field_simp [hb_pos.ne', hk.ne', h1q_pos.ne']
        ring
    -- 4. Cascade multipliers and analytic evaluation bounds.
    let mult_c (c : ιC) : ℂ :=
      evaluator τ (CascadeData.pack (z_casc c)) d_val
        (multiplier (e.comp (Integers v₀).subtype) (W c) (bNat n))
    have hmult_eq (c : ιC) : mult_c c =
        CascadeData.Arithmetic.phase
          (CascadeData.Arithmetic.localValues v₀ w.embedding (W c) (z_casc c)) d_val ^ bNat n := by
      dsimp only [mult_c]
      rw [eval_multiplier, read_complex, hcomp_g]; rfl
    have hmult_ne (c : ιC) : mult_c c ≠ 0 := (hanal c τ hτ (z_casc c) (htor c) d_val hd_le).1
    have hmult_pos (c : ιC) : 0 < ‖mult_c c‖ := norm_pos_iff.mpr (hmult_ne c)
    have hmult_ge (c : ιC) : δ_c c ≤ ‖mult_c c‖ := by
      rw [hmult_eq]; exact hδ_le c (z_casc c) (htor c) d_val hd_le
    -- 5. Per-assignment bound `b_fn x`.
    let pc (c : ιC) (x : F.Assign (bNat n : ℝ)) : ℝ :=
      polyCost C₀ τ (z_casc c) d_val (e.comp (Integers v₀).subtype) (W c) (Rat.castHom F_alg) (bNat n)
        (cascAssign F e n c x) (cascAssignConj F e n (conjInt w.embedding) c x)
    let b_fn (x : F.Assign (bNat n : ℝ)) : ℝ := ∑ c : ιC, (pc c x - Real.log ‖mult_c c‖)
    have hmean_pc (c : ιC) : (𝔼 x : F.Assign (bNat n : ℝ), pc c x) ≤
        (bNat n : ℝ) * ((cascSignal F w.embedding c).refCharge (D_c c) + η) := by
      let f_u (u : (J_sh → X) × (CascadeData.Edges (F.casc c).n (F.casc c).m → Seed (bNat n : ℝ))) : ℝ :=
        polyCost C₀ τ (z_casc c) d_val (e.comp (Integers v₀).subtype) (W c) (Rat.castHom F_alg) (bNat n)
          (fun j i => Fin.lastCases 0 (fun j' => e ((F.casc c).x j' i (u.1 ((F.casc c).page j')))) j +
            Seed.value F_alg (u.2 (j, i)))
          (fun j i => Fin.lastCases 0
              (fun j' => e (conjInt w.embedding ((F.casc c).x j' i (u.1 ((F.casc c).page j'))))) j +
            (Seed.value F_alg (u.2 (j, i)))⁻¹)
      have hfac (x : F.Assign (bNat n : ℝ)) : pc c x = f_u (projCasc F n c x) := rfl
      simp_rw [hfac]
      rw [expect_assign_projCasc F w.embedding n c f_u]
      exact (hanal c τ hτ (z_casc c) (htor c) d_val hd_le).2
    have hmean_b : (𝔼 x : F.Assign (bNat n : ℝ), b_fn x) ≤
        M_val - ∑ c : ιC, Real.log ‖mult_c c‖ := by
      dsimp only [b_fn, M_val]
      rw [Finset.expect_sum_comm]
      have hterm_b (c : ιC) : (𝔼 x : F.Assign (bNat n : ℝ), (pc c x - Real.log ‖mult_c c‖)) =
          (𝔼 x : F.Assign (bNat n : ℝ), pc c x) - Real.log ‖mult_c c‖ := by
        rw [Finset.expect_sub_distrib, Fintype.expect_const]
      simp_rw [hterm_b]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      exact sub_le_sub (Finset.sum_le_sum fun c _ => hmean_pc c) le_rfl
    refine ⟨b_fn, ?_, ?_, ?_⟩
    · intro x k
      let f_s : D ⊕ ιC → ℝ := fun s =>
        ‖MvPolynomial.eval₂Hom τ z
          ((combDeform F e v₀ S_sp n (conjInt w.embedding) σ_any W).coeff s (k s) x)‖
      change (∏ s : D ⊕ ιC, f_s s) ≤ Real.exp (b_fn x)
      rw [Fintype.prod_sum_type]
      dsimp only [f_s]
      have hord_prod : (∏ i : D, ‖MvPolynomial.eval₂Hom τ z
          ((combDeform F e v₀ S_sp n (conjInt w.embedding) σ_any W).coeff (.inl i) (k (.inl i)) x)‖) ≤ 1 := by
        refine finset_prod_le_one_of_nonneg Finset.univ (fun _ _ => norm_nonneg _) fun i _ => ?_
        dsimp only [combDeform, combTrial]
        rw [map_pow, map_pow, norm_pow]
        refine pow_le_one₀ (norm_nonneg _) ?_
        have heq_sig : MvPolynomial.eval₂Hom τ z
            (MvPolynomial.rename Sum.inl
              ((F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).signal
                MvPolynomial.C (fun i' t => MvPolynomial.X (.inl ⟨i', t⟩)) i (x.1, x.2.1))) =
            (F.ordMux.rig e 1 S_sp true (bNat n : ℝ)).signal τ z_ord i (x.1, x.2.1) := by
          unfold PowerPrice.Rig.signal
          simp only [map_sum, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C,
            MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
          rfl
        rw [heq_sig]
        exact hord_le1 i x
      have hcasc_prod : (∏ c : ιC, ‖MvPolynomial.eval₂Hom τ z
          ((combDeform F e v₀ S_sp n (conjInt w.embedding) σ_any W).coeff (.inr c) (k (.inr c)) x)‖) ≤
          Real.exp (b_fn x) := by
        dsimp only [b_fn]
        rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c _ => ?_
        dsimp only [combDeform]
        let kc : HermiteMap.Rows (F.casc c).m (bNat n) := k (.inr c)
        rw [map_mul, norm_mul, hmark_norm c kc, eval₂Hom_embedCasc]
        have hz_pack : (fun j i => z (.inl (.inr (.inl ⟨c, (j, i)⟩)))) = CascadeData.pack (z_casc c) := rfl
        rw [hz_pack]
        let term (k' : HermiteMap.Rows (F.casc c).m (bNat n)) : ℝ :=
          ‖mult_c c * ((Real.exp (-(bNat n : ℝ) * ∑ i : Fin (F.casc c).m,
              penalty C₀ (((k' i).val : ℝ) / (bNat n : ℝ))) : ℂ) *
            evaluator τ (CascadeData.pack (z_casc c)) d_val
              (coefficient (e.comp (Integers v₀).subtype) (W c) (Rat.castHom F_alg) (bNat n)
                (cascAssign F e n c x) (cascAssignConj F e n (conjInt w.embedding) c x)
                (fun i => (k' i).val)))‖
        have hsum_pos : 0 < ∑ k' : HermiteMap.Rows (F.casc c).m (bNat n), term k' ^ 2 := by
          have h0_pos : 0 < term (zeroRows (F.casc c).m n) ^ 2 := by
            have hpen0 : (∑ i : Fin (F.casc c).m,
                penalty C₀ (((zeroRows (F.casc c).m n i).val : ℝ) / (bNat n : ℝ))) = 0 :=
              Finset.sum_eq_zero fun i _ => by simp [zeroRows, penalty_zero]
            have hc0 : (fun i : Fin (F.casc c).m => (zeroRows (F.casc c).m n i).val) = 0 :=
              funext fun _ => rfl
            have ht0 : term (zeroRows (F.casc c).m n) = ‖mult_c c‖ := by
              dsimp only [term]
              rw [hpen0, mul_zero, Real.exp_zero, Complex.ofReal_one, hc0, coefficient_zero,
                map_one, mul_one, mul_one]
            rw [ht0]
            exact sq_pos_of_pos (hmult_pos c)
          exact lt_of_lt_of_le h0_pos
            (Finset.single_le_sum (f := fun k' => term k' ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ (zeroRows (F.casc c).m n)))
        have hle_sqrt : term kc ≤ Real.sqrt (∑ k', term k' ^ 2) := by
          rw [← Real.sqrt_sq (show 0 ≤ term kc from norm_nonneg _)]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k' => term k' ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ kc))
        have hexp_pc : Real.exp (pc c x) = Real.sqrt (∑ k', term k' ^ 2) :=
          Real.exp_log (Real.sqrt_pos.mpr hsum_pos)
        rw [Real.exp_sub, hexp_pc, Real.exp_log (hmult_pos c), le_div_iff₀' (hmult_pos c)]
        refine Eq.trans_le ?_ hle_sqrt
        dsimp only [term]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right hord_prod (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans
        ((one_mul _).le.trans hcasc_prod)
    · refine hmean_b.trans (sub_le_sub_left (Finset.sum_le_sum fun c _ => ?_) _)
      exact Real.log_le_log (hδ_pos c) (hmult_ge c)
    · unfold combPhi
      rw [map_prod, norm_prod]
      have hprod_eq : (∏ c : ιC, ‖MvPolynomial.eval₂Hom τ z
            (embedCasc F n c (multiplier (e.comp (Integers v₀).subtype) (W c) (bNat n)))‖) =
          Real.exp (∑ c : ιC, Real.log ‖mult_c c‖) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun c _ => ?_
        rw [eval₂Hom_embedCasc]
        exact (Real.exp_log (hmult_pos c)).symm
      rw [hprod_eq]
      exact Real.exp_le_exp.mpr (by linarith only [hmean_b])
  · refine ⟨0, deformArch_of_embedding e w _ _ _ _ _ fun τ _ hτ _ => ?_⟩
    exact (hτ_ex ⟨τ, hτ⟩).elim

/-- Penalized `combTrial` price is at most unpenalized `combTrial` price at every generic lab `p`,
enabling exact debit transfer without losing any factor. -/
lemma combTrial_price_pen_le_unpen [Costs] {A : Env X} (F : CascadeFamily K A J_sh D 1 ιC)
    (e : K →+* F_alg) {B : Type} [Field B] (a : Gauss.Arena F_alg B) (p : PriceAt B)
    (ha : a.Generic p) (S_sp : ℝ) (n : ℕ)
    (pen : ∀ c : ιC, HermiteMap.Rows (F.casc c).m (bNat n) → ℝ)
    (hpen_nn : ∀ c k, 0 ≤ pen c k) :
    (combTrial F e S_sp n).price a p (combWeight F n S_sp 0 0 0 pen) ≤
      (combTrial F e S_sp n).price a p (combWeight F n S_sp 0 0 0 0) := by
  let wP := combWeight F n S_sp 0 0 0 pen
  let w0 := combWeight F n S_sp 0 0 0 0
  refine Costs.cost_mono _ ((Body.sep_view (combTap_separates F S_sp _)).add_right _)
    ((Body.sep_view (combTap_separates F S_sp _)).add_right _)
    (add_le_add le_rfl (Finset.sum_le_sum fun s _ => Leg.atSite_mono ?_ _))
  cases s with
  | inl i =>
    refine le_of_eq ((combTrial F e S_sp n).gen_leg a p wP (.inl i) |>.unique ?_)
    have hg0 := (combTrial F e S_sp n).gen_leg a p w0 (.inl i)
    convert hg0 using 1
    funext k x
    dsimp only [combTrial]
    rw [map_pow, map_pow]
    congr 1
    unfold PowerPrice.Rig.signal
    simp only [map_sum, map_mul, Gauss.Arena.eval_X, Gauss.Arena.eval_C]
    rfl
  | inr c =>
    have hgP := (combTrial F e S_sp n).gen_leg a p wP (.inr c)
    have hg0 := (combTrial F e S_sp n).gen_leg a p w0 (.inr c)
    rw [Leg.le_iff, ← hgP]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change HermiteMap.Rows (F.casc c).m (bNat n) at k
    have hmem0 : (fun x => a.eval w0 ((combTrial F e S_sp n).coeff (.inr c) k x)) ∈
        ((combTrial F e S_sp n).leg a p w0 (.inr c)).space := by
      rw [← hg0]; exact Submodule.subset_span ⟨k, rfl⟩
    have horig_eq (k : HermiteMap.Rows (F.casc c).m (bNat n)) (x : F.Assign (bNat n : ℝ)) :
        a.eval wP (MvPolynomial.rename (fun p => .inr (.inl ⟨c, p⟩))
            (original (cascAssign F e n c x) (fun i => (k i).val))) =
        a.eval w0 (MvPolynomial.rename (fun p => .inr (.inl ⟨c, p⟩))
            (original (cascAssign F e n c x) (fun i => (k i).val))) := by
      simp only [Gauss.Arena.eval, MvPolynomial.eval₂Hom_rename]
      rfl
    by_cases hk0 : k = zeroRows (F.casc c).m n
    · have heq : (fun x => a.eval wP ((combTrial F e S_sp n).coeff (.inr c) k x)) =
          (fun x => a.eval w0 ((combTrial F e S_sp n).coeff (.inr c) k x)) := by
        funext x
        dsimp only [combTrial]
        rw [map_mul, map_mul, horig_eq k x]
        congr 1
        simp [cascMarkPoly, hk0]
      dsimp only
      rw [heq]; exact hmem0
    · let mP : B := a.x wP (.inr (.inr ⟨c, k⟩))
      let m0 : B := a.x w0 (.inr (.inr ⟨c, k⟩))
      have hm0_av : p.av m0 = 1 := by
        rw [ha.av_x]; simp [w0, combWeight]
      have hm0_ne : m0 ≠ 0 := by
        intro h; rw [h, map_zero] at hm0_av; norm_num at hm0_av
      have hrat_av : p.av (mP * m0⁻¹) ≤ 1 := by
        rw [map_mul, map_inv₀, hm0_av, inv_one, mul_one, ha.av_x, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (by simpa [wP, combWeight] using hpen_nn c k)
      have hfac : (fun x => a.eval wP ((combTrial F e S_sp n).coeff (.inr c) k x)) =
          (⟨mP * m0⁻¹, hrat_av⟩ : p.lab.int) •
            (fun x => a.eval w0 ((combTrial F e S_sp n).coeff (.inr c) k x)) := by
        funext x
        change a.eval wP _ = (mP * m0⁻¹) * a.eval w0 _
        dsimp only [combTrial]
        rw [map_mul, map_mul, horig_eq k x]
        have hmarkP : a.eval wP (cascMarkPoly F n c k) = mP := by
          unfold cascMarkPoly; rw [ite_eq_right hk0, Gauss.Arena.eval_X]
        have hmark0 : a.eval w0 (cascMarkPoly F n c k) = m0 := by
          unfold cascMarkPoly; rw [ite_eq_right hk0, Gauss.Arena.eval_X]
        rw [hmarkP, hmark0, ← mul_assoc, mul_assoc mP, inv_mul_cancel₀ hm0_ne, mul_one]
      dsimp only
      rw [hfac]
      exact Submodule.smul_mem _ _ hmem0

set_option maxHeartbeats 600000 in
/-- Exact identification of the unpenalized `combTrial` cold price with `F.unpertRaw` at `Z.coldLab v₀`. -/
lemma combTrial_coldPrice_eq_unpertRaw [Costs] {A : Env X} (F : CascadeFamily K A J_sh D 1 ιC)
    (e : K →+* F_alg) {S : Gauss.System e} (Z : Gauss.Zoom S) (hs : S.Valid) (v₀ : FinPlace K)
    {S_sp : ℝ} (hS_ord : ∀ i t, 0 ≤ F.ordMux.score 1 S_sp 0 0 i t)
    (hS_casc : ∀ c, (F.casc c).start < S_sp) :
    let w0 (n : ℕ) := combWeight F n S_sp 0 0 0 0
    Asymptotic.mk Z.U (fun j => S.coldPrice (combTrial F e S_sp (Z.b j)) (w0 (Z.b j))) =
      F.unpertRaw S_sp (Z.coldLab v₀) (fun j => (Z.b j : ℝ)) e S.arena.emb
        (fun j i t => S.arena.x (w0 (Z.b j)) (.inl ⟨i, t⟩))
        (fun j c r i => S.arena.x (w0 (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩))) := by
  intro w0
  have hcold : Asymptotic.mk Z.U (fun j => S.coldPrice (combTrial F e S_sp (Z.b j)) (w0 (Z.b j))) =
      Asymptotic.mk Z.U (fun j => (combTrial F e S_sp (Z.b j)).price S.arena
        (S.lab (Z.cold v₀ j)) (w0 (Z.b j))) :=
    Asymptotic.mk_eq.mpr (Z.loss_cold hs v₀ (fun n => combTrial F e S_sp n) w0)
  rw [hcold]
  have hcast_eq : ∀ (j : Z.I) (b1 b2 : ℝ), b1 = b2 →
      (Body.view (S.lab (Z.cold v₀ j)).lab (F.combTap S_sp b1).view +
        ∑ i : D, (Leg.power (S.lab (Z.cold v₀ j)).lab (fun x : F.Assign b1 =>
          (F.ordMux.rig e 1 S_sp true b1).signal S.arena.emb
            (fun i' t => S.arena.x (w0 (Z.b j)) (.inl ⟨i', t⟩)) i (x.1, x.2.1))).atSite (up (S_sp ^ 2)) +
        ∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.power (S.lab (Z.cold v₀ j)).lab (fun x : F.Assign b1 =>
          F.unpertSignal (S.arena.emb.comp e) (fun _ s => S.arena.emb (Seed.value F_alg s)) b1 c i
            (fun r => S.arena.x (w0 (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩))) x)).atSite (up (S_sp ^ 2))).cost
        (F.env b1) =
      (Body.view (S.lab (Z.cold v₀ j)).lab (F.combTap S_sp b2).view +
        ∑ i : D, (Leg.power (S.lab (Z.cold v₀ j)).lab (fun x : F.Assign b2 =>
          (F.ordMux.rig e 1 S_sp true b2).signal S.arena.emb
            (fun i' t => S.arena.x (w0 (Z.b j)) (.inl ⟨i', t⟩)) i (x.1, x.2.1))).atSite (up (S_sp ^ 2)) +
        ∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.power (S.lab (Z.cold v₀ j)).lab (fun x : F.Assign b2 =>
          F.unpertSignal (S.arena.emb.comp e) (fun _ s => S.arena.emb (Seed.value F_alg s)) b2 c i
            (fun r => S.arena.x (w0 (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩))) x)).atSite (up (S_sp ^ 2))).cost
        (F.env b2) := by
    rintro j b1 _ rfl; rfl
  refine le_antisymm ?_ ?_
  · refine Asymptotic.monotone_mk fun j => ?_
    refine (combTrial_unpen_price_le F e S.arena (S.lab (Z.cold v₀ j)) (S.generic_lab _)
      hS_ord hS_casc (Z.b j)).trans_eq ?_
    exact hcast_eq j _ _ (congrArg (Nat.cast : ℕ → ℝ) (bNat_eq_of_pos (Z.b_pos j)))
  · have htail_zero : Asymptotic.mk Z.U (fun j =>
        ∑ c : ιC, ∑ i : Fin (F.casc c).m,
          boseCost (dist 0 (up (S_sp ^ 2))) ((bNat (Z.b j) : ℝ) * (F.casc c).dEdge S_sp 0 i)) = 0 := by
      rw [Asymptotic.mk_eq_zero]
      have ht : Tendsto (fun j : Z.I => ∑ c : ιC, ∑ i : Fin (F.casc c).m,
          boseCost (dist 0 (up (S_sp ^ 2))) ((bNat (Z.b j) : ℝ) * (F.casc c).dEdge S_sp 0 i))
          Z.U (𝓝 (∑ c : ιC, ∑ _i : Fin (F.casc c).m, (0 : ℝ))) := by
        refine tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun i _ => ?_
        have hmul : Tendsto (fun j : Z.I => (bNat (Z.b j) : ℝ) * (F.casc c).dEdge S_sp 0 i) Z.U atTop := by
          have hb : Tendsto (fun j : Z.I => (Z.b j : ℝ)) Z.U atTop :=
            tendsto_natCast_atTop_atTop.comp Z.tendsto_b
          refine (hb.atTop_mul_const ((F.casc c).dEdge_pos (hS_casc c) 0 i)).congr fun j => ?_
          rw [bNat_eq_of_pos (Z.b_pos j)]
        exact (boseCost_tendsto_atTop (dist 0 (up (S_sp ^ 2)))).comp hmul
      simpa using ht
    rw [← add_zero (Asymptotic.mk Z.U _), ← htail_zero, ← Asymptotic.mk_add]
    unfold CascadeFamily.unpertRaw
    refine Asymptotic.monotone_mk fun j => ?_
    have h := sum_series_cost_le_combTrial_add_tail F e S.arena (S.lab (Z.cold v₀ j))
      (S.generic_lab _) hS_ord hS_casc (Z.b j) (fun _ _ _ => 0) (fun _ _ => rfl) (fun _ _ _ _ _ => le_rfl)
    dsimp only at h
    have hw_eq : combWeight F (Z.b j) S_sp 0 0 0
        (fun c (_ : HermiteMap.Rows (F.casc c).m (bNat (Z.b j))) => ∑ _i : Fin (F.casc c).m, (0 : ℝ)) =
        w0 (Z.b j) := by
      dsimp only [w0]
      congr 1; funext c k; simp
    rw [hw_eq] at h
    refine Eq.trans_le ?_ h
    change (Body.view (S.lab (Z.cold v₀ j)).lab (F.combTap S_sp (Z.b j : ℝ)).view +
        ∑ i : D, (Leg.power (S.lab (Z.cold v₀ j)).lab (fun x : F.Assign (Z.b j : ℝ) =>
          (F.ordMux.rig e 1 S_sp true (Z.b j : ℝ)).signal S.arena.emb
            (fun i' t => S.arena.x (w0 (Z.b j)) (.inl ⟨i', t⟩)) i (x.1, x.2.1))).atSite (up (S_sp ^ 2)) +
        ∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.power (S.lab (Z.cold v₀ j)).lab (fun x : F.Assign (Z.b j : ℝ) =>
          F.unpertSignal (S.arena.emb.comp e) (fun _ s => S.arena.emb (Seed.value F_alg s)) (Z.b j : ℝ) c i
            (fun r => S.arena.x (w0 (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩))) x)).atSite (up (S_sp ^ 2))).cost
        (F.env (Z.b j : ℝ)) = _
    rw [← hcast_eq j _ _ (congrArg (Nat.cast : ℕ → ℝ) (bNat_eq_of_pos (Z.b_pos j)))]
    refine congrArg (Body.cost · (F.env (bNat (Z.b j) : ℝ))) (congrArg (HAdd.hAdd _) ?_)
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    have hsig_le : ∀ x, (S.lab (Z.cold v₀ j)).av
        (F.unpertSignal (S.arena.emb.comp e) (fun _ s => S.arena.emb (Seed.value F_alg s))
          (bNat (Z.b j) : ℝ) c i (fun r => S.arena.x (w0 (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩))) x) ≤ 1 := fun x => by
      refine (av_unpertSignal_le F e (S.lab (Z.cold v₀ j)) S.arena.emb _ c i _ (fun r _ => ?_) x).trans ?_
      · rw [(S.generic_lab _).av_x, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (div_nonneg (by simpa [w0, combWeight, CascadeSpec.pertD] using
          ((F.casc c).dEdge_pos (hS_casc c) r i).le) (Nat.cast_pos.mpr (bNat_pos _)).le)
      · rw [(S.generic_lab _).av_x, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (div_nonneg (by simpa [w0, combWeight, CascadeSpec.pertD] using
          ((F.casc c).dEdge_pos (hS_casc c) 0 i).le) (Nat.cast_pos.mpr (bNat_pos _)).le)
    exact congrArg (Leg.atSite · _) (Leg.series_zero_pen (L := (S.lab (Z.cold v₀ j)).lab) hsig_le).symm

/-- Warm `combTrial` price is bounded above by `F.unpertRaw` at `Z.thermalLab hk z`. -/
lemma combTrial_warm_price_le_unpertRaw [Costs] {A : Env X} (F : CascadeFamily K A J_sh D 1 ιC)
    (e : K →+* F_alg) {S : Gauss.System e} (Z : Gauss.Zoom S)
    {v : FinPlace K} {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ)
    {S_sp : ℝ} (hS_ord : ∀ i t, 0 ≤ F.ordMux.score 1 S_sp 0 0 i t)
    (hS_casc : ∀ c, (F.casc c).start < S_sp) :
    let w0 (n : ℕ) := combWeight F n S_sp 0 0 0 0
    Asymptotic.mk Z.U (fun j => (combTrial F e S_sp (Z.b j)).price S.arena
        (S.lab (Z.pr z j)) (w0 (Z.b j))) ≤
      F.unpertRaw S_sp (Z.thermalLab hk z) (fun j => (Z.b j : ℝ)) e S.arena.emb
        (fun j i t => S.arena.x (w0 (Z.b j)) (.inl ⟨i, t⟩))
        (fun j c r i => S.arena.x (w0 (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩))) := by
  intro w0
  refine Asymptotic.monotone_mk fun j => ?_
  refine (combTrial_unpen_price_le F e S.arena (S.lab (Z.pr z j)) (S.generic_lab _)
    hS_ord hS_casc (Z.b j)).trans_eq ?_
  have hcast_eq : ∀ (b1 b2 : ℝ), b1 = b2 →
      (Body.view (S.lab (Z.pr z j)).lab (F.combTap S_sp b1).view +
        ∑ i : D, (Leg.power (S.lab (Z.pr z j)).lab (fun x : F.Assign b1 =>
          (F.ordMux.rig e 1 S_sp true b1).signal S.arena.emb
            (fun i' t => S.arena.x (w0 (Z.b j)) (.inl ⟨i', t⟩)) i (x.1, x.2.1))).atSite (up (S_sp ^ 2)) +
        ∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.power (S.lab (Z.pr z j)).lab (fun x : F.Assign b1 =>
          F.unpertSignal (S.arena.emb.comp e) (fun _ s => S.arena.emb (Seed.value F_alg s)) b1 c i
            (fun r => S.arena.x (w0 (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩))) x)).atSite (up (S_sp ^ 2))).cost
        (F.env b1) =
      (Body.view (S.lab (Z.pr z j)).lab (F.combTap S_sp b2).view +
        ∑ i : D, (Leg.power (S.lab (Z.pr z j)).lab (fun x : F.Assign b2 =>
          (F.ordMux.rig e 1 S_sp true b2).signal S.arena.emb
            (fun i' t => S.arena.x (w0 (Z.b j)) (.inl ⟨i', t⟩)) i (x.1, x.2.1))).atSite (up (S_sp ^ 2)) +
        ∑ c : ιC, ∑ i : Fin (F.casc c).m, (Leg.power (S.lab (Z.pr z j)).lab (fun x : F.Assign b2 =>
          F.unpertSignal (S.arena.emb.comp e) (fun _ s => S.arena.emb (Seed.value F_alg s)) b2 c i
            (fun r => S.arena.x (w0 (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩))) x)).atSite (up (S_sp ^ 2))).cost
        (F.env b2) := by
    rintro b1 _ rfl; rfl
  exact hcast_eq _ _ (congrArg (Nat.cast : ℕ → ℝ) (bNat_eq_of_pos (Z.b_pos j)))

omit [Fintype X] [Nonempty X] in
/-- Universal Bose equivalence of `combBaseline` between cold and warm labs. -/
lemma combBaseline_warm_eq_cold [UnivBose] {A : Env X} (F : CascadeFamily K A J_sh D 1 ιC)
    {e : K →+* F_alg} {S : Gauss.System e} (Z : Gauss.Zoom S) (hs : S.Valid)
    (v₀ v : FinPlace K) {κ : ℝ} (hk : 0 < κ) (z : Z.Z v κ) (S_sp : ℝ) :
    F.combBaseline S_sp (Z.coldLab v₀) (fun k => (Z.b k : ℝ)) =
      F.combBaseline S_sp (Z.thermalLab hk z) (fun k => (Z.b k : ℝ)) := by
  change Asymptotic.mk Z.U (fun k =>
      F.combBaseCost S_sp (Z.b k) (fun I => ((Z.coldLab v₀).lab k).μ I (Z.b k))) =
    Asymptotic.mk Z.U (fun k =>
      F.combBaseCost S_sp (Z.b k) (fun I => ((Z.thermalLab hk z).lab k).μ I (Z.b k)))
  apply congrArg
  funext k
  have he := UnivBose.μ_eq hs (Z.t_pos k) (div_pos hk (Z.b_pos_real k))
    (Z.cold v₀ k) (Z.pr z k) ((Z.coldLab v₀).lab k) ((Z.thermalLab hk z).lab k) rfl rfl
  erw [he]
  rfl

omit [NumberField K] [Fintype X] [Nonempty X] [Fintype J_sh] in
/-- Ordinary sensor scores are eventually nonnegative as spacing `S_sp → ∞`. -/
lemma ordMux_score_eventually_nonneg {A : Env X} (P : WindowPrice.Mux K A J_sh D 1)
    (δ : D → ℝ) (β : D → Fin 2 → ℝ) :
    ∀ᶠ S_sp : ℝ in atTop, ∀ (i : D) (t : P.Term i), 0 ≤ P.score 1 S_sp δ β i t := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun t => ?_
  have hlo : 0 < (P.base i).lo := (P.base i).pos
  have hcoef_nn : 0 ≤ (Sensor.bandAt (P.base i) t.1.val).lo / (1 - Sensor.ratio (P.base i)) := by
    have h1 : 0 < (Sensor.bandAt (P.base i) t.1.val).lo := (Sensor.bandAt (P.base i) t.1.val).pos
    have h2 : 0 < 1 - Sensor.ratio (P.base i) := sub_pos.mpr (Sensor.ratio_lt (P.base i))
    exact div_nonneg h1.le h2.le
  let c₀ : ℝ := |β i t.1| + |δ i|
  filter_upwards [eventually_gt_atTop (max 1 (c₀ / (P.base i).lo))] with S_sp hS
  have hS1 : 1 < S_sp := (le_max_left _ _).trans_lt hS
  have hS2 : c₀ / (P.base i).lo < S_sp := (le_max_right _ _).trans_lt hS
  have hS_pos : 0 < S_sp := zero_lt_one.trans hS1
  have hsq : c₀ < S_sp ^ 2 * (P.base i).lo := by
    have h1 : c₀ < S_sp * (P.base i).lo := (div_lt_iff₀ hlo).mp hS2
    nlinarith [mul_pos hS_pos hlo]
  unfold Mux.score Mux.floorScore Mux.coeffScore Mux.height
  have hterm : 0 ≤ (Sensor.bandAt (P.base i) t.1.val).lo / (1 - Sensor.ratio (P.base i)) * (1 * S_sp) :=
    mul_nonneg hcoef_nn (by linarith)
  have hshift : -c₀ ≤ β i t.1 - if t.2.isSome then 0 else δ i := by
    dsimp only [c₀]
    split_ifs <;> linarith [neg_abs_le (β i t.1), le_abs_self (δ i), neg_abs_le (δ i)]
  linarith

private lemma asymp_sub_ge_of_bounds {α : Type*} [AddCommGroup α] [PartialOrder α]
    [IsOrderedAddMonoid α] {u1 u2 b c1 c2 e : α}
    (h1 : -e ≤ u1 - b - c1) (h2 : u2 - b - c2 ≤ e) :
    c1 - c2 - e - e ≤ u1 - u2 := by
  have h3 := add_le_add h1 (neg_le_neg h2)
  have h4 := add_le_add_right h3 (c1 - c2)
  have heqL : c1 - c2 + (-e + -e) = c1 - c2 - e - e := by abel
  have heqR : c1 - c2 + (u1 - b - c1 + -(u2 - b - c2)) = u1 - u2 := by abel
  rwa [heqL, heqR] at h4

private lemma asymp_sub_le_of_bounds {α : Type*} [AddCommGroup α] [PartialOrder α]
    [IsOrderedAddMonoid α] {u1 u2 b c1 c2 e : α}
    (h1 : -e ≤ u2 - b - c2) (h2 : u1 - b - c1 ≤ e) :
    u1 - u2 ≤ c1 - c2 + e + e := by
  have h3 := add_le_add h2 (neg_le_neg h1)
  have h4 := add_le_add_right h3 (c1 - c2)
  have heqL : c1 - c2 + (u1 - b - c1 + -(u2 - b - c2)) = u1 - u2 := by abel
  have heqR : c1 - c2 + (e + - -e) = c1 - c2 + e + e := by abel
  rwa [heqL, heqR] at h4

set_option maxHeartbeats 1200000 in
/-- **Proposition `prop:A1`** (`spectral-main.tex` §§5.2–5.5): Finite-family cascade + Mode-R
product formula on `JointSystem K`, after telescoping `EdgePrices` and letting `q → ∞`,
`S_sp → ∞`, `η → 0⁺`, and `C₀ → ∞`. -/
theorem prop_A1_cascade_pf [IsTotallyComplex K] [IsGalois ℚ K]
    (J_sys : JointSystem K) {A : Env X} (F : CascadeFamily K A J_sh D 1 ιC)
    (V : Finset (FinPlace K))
    (hcov : ∀ (i : D) (v : FinPlace K), v ∉ V → v.abv (F.ordMux.win i).d = 1)
    {κ : ℝ} (hk : 0 < κ)
    (V_bd : D → ℝ)
    (hV_bd : ∀ (σ : K →+* ℂ) (i : D) (a : X),
      ‖σ (((F.ordMux.win i).x a : K) / ((F.ordMux.win i).d : K))‖ ≤ Real.exp (V_bd i))
    (nodes : InfinitePlace K → ∀ (c : ιC), Fin (F.casc c).n → NodeData (F.casc c).m)
    (hU_tri : ∀ w c j i k, (nodes w c j).U i k ≠ 0 → (F.casc c).l j.succ i ≤ (F.casc c).l j.succ k)
    (hL_tri : ∀ w c j i k, (nodes w c j).L i k ≠ 0 → (F.casc c).l j.castSucc k ≤ (F.casc c).l j.castSucc i)
    (hU_diag : ∀ w c j i, ∃ u : ℝ, 0 < u ∧ (nodes w c j).U i i = (u : ℂ))
    (hL_diag : ∀ w c j i, ∃ l : ℝ, 0 < l ∧ (nodes w c j).L i i = (l : ℂ)) :
    let p_c (c : ιC) (j : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) : ℝ :=
      (F.casc c).sec.mass / (F.casc c).l j i
    let B_node (w : InfinitePlace K) (c : ιC) (j : Fin (F.casc c).n) : ℝ :=
      ((𝔼 x : X, (nodes w c j).energy
          ((fun i => w.embedding (((F.casc c).x j i x : 𝓞 K) : K)) - (nodes w c j).μ)) +
        (nodes w c j).G.trace.re) / 2
    let l_log (w : InfinitePlace K) (c : ιC) (j : Fin (F.casc c).n) (i : Fin (F.casc c).m) : ℝ :=
      Real.log ((nodes w c j).L i i).re
    let u_log (w : InfinitePlace K) (c : ιC) (j : Fin (F.casc c).n) (i : Fin (F.casc c).m) : ℝ :=
      Real.log ((nodes w c j).U i i).re
    ∑ v ∈ V, v.place.weight *
        (F.combCost (J_sys.zoom.coldLab J_sys.v₀) 0 -
          J_sys.zoom.mean v κ (fun z => F.combCost (J_sys.zoom.thermalLab hk z) 0)) ≤
      (F.combCost (J_sys.zoom.coldLab J_sys.v₀) (κ • V_bd) -
        F.combCost (J_sys.zoom.coldLab J_sys.v₀) 0) +
      κ * (Real.log 7 * ∑ i : D, F.ordMux.weight i) +
      κ * ∑ w : InfinitePlace K, (Place.inf w).weight *
        ∑ c : ιC,
          ((∑ j : Fin (F.casc c).n,
              EdgePrices.node Real.eulerMascheroniConstant (B_node w c j)
                (p_c c j.castSucc) (p_c c j.succ) (l_log w c j) (u_log w c j)) +
            (1 - Real.eulerMascheroniConstant) * (∑ i : Fin (F.casc c).m, p_c c (Fin.last _) i) / 2) := by
  have : Cone.Costs := Cone.costs
  have : Bose := bose
  have : UnivBose := univBose
  have : Profiles := canonicalProfiles
  have : Degree.PenaltyTheory := Degree.penaltyTheory
  intro p_c B_node l_log u_log
  let e := J_sys.emb
  let S := J_sys.gaussSys
  let Z := J_sys.zoom
  let v₀ := J_sys.v₀
  have hs : S.Valid := J_sys.valid
  have hinf_sum : (∑ w : InfinitePlace K, (Place.inf w).weight) = 1 := by
    have h := sum_infPlace_eq_expect (K := K) (f := fun _ => (1 : ℝ)) (fun _ => rfl)
    simpa [Fintype.expect_const] using h
  -- Positive real diagonal values of `U` and `L`.
  have hU_re (w c j i) : 0 < ((nodes w c j).U i i).re ∧
      (((nodes w c j).U i i).re : ℂ) = (nodes w c j).U i i := by
    obtain ⟨u, hu, heq⟩ := hU_diag w c j i
    rw [heq]; exact ⟨by simpa using hu, by simp⟩
  have hL_re (w c j i) : 0 < ((nodes w c j).L i i).re ∧
      (((nodes w c j).L i i).re : ℂ) = (nodes w c j).L i i := by
    obtain ⟨l, hl, heq⟩ := hL_diag w c j i
    rw [heq]; exact ⟨by simpa using hl, by simp⟩
  have hp_pos (c : ιC) (j : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) : 0 < p_c c j i :=
    div_pos (F.casc c).sec.mass_pos ((F.casc c).l_pos_all j i)
  -- Pick one ambient embedding `σ_any : F_alg →+* ℂ` (needed only by `combDeform`).
  obtain ⟨w_any⟩ := (inferInstance : Nonempty (InfinitePlace K))
  obtain ⟨σ_any, _⟩ := exists_extend_embedding e w_any.embedding
  -- Uniform lower error rate `c_err > 0` across cascades `c : ιC`.
  obtain ⟨c_err, hc_err_pos, hc_err_le⟩ : ∃ c_err : ℝ, 0 < c_err ∧ ∀ c : ιC, c_err ≤ (F.casc c).r₀ := by
    rcases isEmpty_or_nonempty ιC with h | h
    · exact ⟨1, one_pos, fun c => isEmptyElim c⟩
    · obtain ⟨c₀, _, hc₀⟩ := Finset.exists_min_image Finset.univ (fun c : ιC => (F.casc c).r₀) Finset.univ_nonempty
      exact ⟨(F.casc c₀).r₀, (F.casc c₀).r₀_pos, fun c => hc₀ c (Finset.mem_univ c)⟩
  -- Reduce to proving the bound for arbitrary `C₀ : ℝ` and `η > 0` (then let `η → 0⁺`, `C₀ → +∞`).
  let LHS : ℝ := ∑ v ∈ V, v.place.weight *
    (F.combCost (Z.coldLab v₀) 0 - Z.mean v κ (fun z => F.combCost (Z.thermalLab hk z) 0))
  let RHS : ℝ :=
    (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.combCost (Z.coldLab v₀) 0) +
    κ * (Real.log 7 * ∑ i : D, F.ordMux.weight i) +
    κ * ∑ w : InfinitePlace K, (Place.inf w).weight *
      ∑ c : ιC,
        ((∑ j : Fin (F.casc c).n,
            EdgePrices.node Real.eulerMascheroniConstant (B_node w c j)
              (p_c c j.castSucc) (p_c c j.succ) (l_log w c j) (u_log w c j)) +
          (1 - Real.eulerMascheroniConstant) * (∑ i : Fin (F.casc c).m, p_c c (Fin.last _) i) / 2)
  change LHS ≤ RHS
  suffices hCη : ∀ (C₀ : ℝ) {η : ℝ}, 0 < η →
      LHS ≤ RHS + κ * ((Fintype.card ιC : ℝ) * η +
        (∑ c : ιC, ((F.casc c).m : ℝ)) * Real.exp (-2 * C₀) / 2) by
    have hC : ∀ C₀ : ℝ, LHS ≤ RHS + κ * ((∑ c : ιC, ((F.casc c).m : ℝ)) * Real.exp (-2 * C₀) / 2) := by
      intro C₀
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      let η : ℝ := δ / (κ * ((Fintype.card ιC : ℝ) + 1))
      have hη : 0 < η := by positivity
      refine (hCη C₀ hη).trans ?_
      have h1 : κ * ((Fintype.card ιC : ℝ) * η) ≤ δ := by
        dsimp only [η]
        rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [hk, Nat.cast_nonneg (α := ℝ) (Fintype.card ιC)]
      linarith
    have ht : Tendsto (fun C₀ : ℝ => RHS + κ * ((∑ c : ιC, ((F.casc c).m : ℝ)) * Real.exp (-2 * C₀) / 2))
        atTop (𝓝 RHS) := by
      have hexp : Tendsto (fun C₀ : ℝ => Real.exp (-2 * C₀)) atTop (𝓝 0) := by
        have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
        simpa [Function.comp_def] using h
      simpa using (((hexp.const_mul (∑ c : ιC, ((F.casc c).m : ℝ))).div_const 2).const_mul κ).const_add RHS
    exact ge_of_tendsto ht (Eventually.of_forall hC)
  intro C₀ η hη
  -- Build calibrated, ordered `CascadeData` `D_data w c` for each `(w, c)` at penalty cutoff `C₀`.
  let l_ext (w : InfinitePlace K) (c : ιC) (j : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) : ℝ :=
    if hj : j.val < (F.casc c).n then l_log w c ⟨j.val, hj⟩ i
    else Real.log (p_c c (Fin.last _) i) / 2
  let ρ_data (w : InfinitePlace K) (c : ιC) (j : Fin ((F.casc c).n + 1)) (i : Fin (F.casc c).m) : ℝ :=
    Fin.cases (C₀ + l_ext w c 0 i) (fun j' => u_log w c j' i + l_ext w c j'.succ i) j
  let D_data (w : InfinitePlace K) (c : ιC) : CascadeData (F.casc c).n (F.casc c).m :=
    { nodes := nodes w c
      pTail := fun i => p_c c (Fin.last _) i
      hpTail := fun i => hp_pos c (Fin.last _) i
      ρ := ρ_data w c }
  have hD_cal (w : InfinitePlace K) (c : ιC) : CascadeData.Arithmetic.calibrated (D_data w c) := by
    intro j i
    change (Real.exp (u_log w c j i + l_ext w c j.succ i) : ℂ) =
      (nodes w c j).U i i * (D_data w c).edgeL j.succ i i
    rw [Real.exp_add, Complex.ofReal_mul]
    congr 1
    · rw [Real.exp_log (hU_re w c j i).1, (hU_re w c j i).2]
    · unfold CascadeData.edgeL l_ext
      split_ifs with hj
      · rw [Real.exp_log (hL_re w c ⟨j.succ.val, hj⟩ i).1, (hL_re w c ⟨j.succ.val, hj⟩ i).2]
      · have hsq : Real.exp (Real.log (p_c c (Fin.last _) i) / 2) = Real.sqrt (p_c c (Fin.last _) i) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hp_pos c (Fin.last _) i)]; ring_nf
        rw [hsq]; simp [CascadeData.tailL, D_data]
  have hD_ord (w : InfinitePlace K) (c : ιC) : CascadeData.Arithmetic.Ordered (D_data w c) C₀ (F.casc c).l := by
    refine ⟨fun j i k h => hU_tri w c j i k h, fun j i k h => ?_, (F.casc c).l_inj 0, fun i => ?_⟩
    · unfold CascadeData.edgeL at h
      split_ifs at h with hj
      · have hcast : (⟨j.val, hj⟩ : Fin (F.casc c).n).castSucc = j := Fin.ext rfl
        rw [← hcast]
        exact hL_tri w c ⟨j.val, hj⟩ i k h
      · have hik : i = k := by
          by_contra hne
          exact h (by simp [CascadeData.tailL, hne])
        subst hik; exact le_rfl
    · have h0lt : (0 : Fin ((F.casc c).n + 1)).val < (F.casc c).n := (F.casc c).n_pos
      change (Real.exp (C₀ + l_ext w c 0 i) : ℂ) = (Real.exp C₀ : ℂ) * (D_data w c).edgeL 0 i i
      rw [Real.exp_add, Complex.ofReal_mul]
      congr 1
      unfold CascadeData.edgeL l_ext
      rw [dite_eq_left h0lt, dite_eq_left h0lt]
      simp only [Fin.val_zero]
      rw [Real.exp_log (hL_re w c ⟨0, h0lt⟩ i).1, (hL_re w c ⟨0, h0lt⟩ i).2]
  -- Obtain arithmetic coefficient tables `W w c` and gate cutoffs `M₀ w c` via `analytic_evaluation`.
  have hanal_all (w : InfinitePlace K) (c : ιC) :=
    analytic_evaluation (D_data w c) v₀ w.embedding (cascSignal F w.embedding c) C₀
      (hD_cal w c) (hD_ord w c) hη
  choose W M₀ htri hanal_ev using hanal_all
  let M_gate : ℝ := max 0 (∑ w : InfinitePlace K, ∑ c : ιC, max (M₀ w c) 0)
  have hM_gate_nn : 0 ≤ M_gate := le_max_left _ _
  have hM₀_le (w : InfinitePlace K) (c : ιC) : M₀ w c ≤ M_gate := by
    refine (le_max_left _ 0).trans ?_
    refine (Finset.single_le_sum (f := fun c' => max (M₀ w c') 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ c)).trans ?_
    refine (Finset.single_le_sum (f := fun w' => ∑ c', max (M₀ w' c') 0)
      (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ w)).trans ?_
    exact le_max_right _ _
  let G_gate : ℝ := κ * M_gate
  have hG_nn : 0 ≤ G_gate := mul_nonneg hk.le hM_gate_nn
  let β_ord (w : InfinitePlace K) (i : D) (_ : Fin 2) : ℝ :=
    -κ * (Real.log ‖w.embedding (F.ordMux.win i).d‖ + Real.log 7)
  -- Check the telescope identity for each `(w, c)`.
  have htele_wc (w : InfinitePlace K) (c : ιC) :
      ((cascSignal F w.embedding c).refCharge (D_data w c) + η) -
        (∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m, p_c c j i * (D_data w c).ρ j i) +
        (∑ i : Fin (F.casc c).m, PowerPrice.G (Real.exp (-2 * C₀)) (0, p_c c 0 i)) =
      (∑ j : Fin (F.casc c).n,
          EdgePrices.node Real.eulerMascheroniConstant (B_node w c j)
            (p_c c j.castSucc) (p_c c j.succ) (l_log w c j) (u_log w c j)) +
        (1 - Real.eulerMascheroniConstant) * (∑ i : Fin (F.casc c).m, p_c c (Fin.last _) i) / 2 +
        η + ((F.casc c).m : ℝ) * Real.exp (-2 * C₀) / 2 := by
    rw [cascSignal_refCharge_eq F w.embedding c (D_data w c)]
    have hG_exp : (∑ i : Fin (F.casc c).m, PowerPrice.G (Real.exp (-2 * C₀)) (0, p_c c 0 i)) =
        (∑ i : Fin (F.casc c).m, p_c c 0 i * (C₀ + (Real.log (p_c c 0 i) - Real.eulerMascheroniConstant) / 2)) +
        ((F.casc c).m : ℝ) * Real.exp (-2 * C₀) / 2 := by
      have hterm (i : Fin (F.casc c).m) : PowerPrice.G (Real.exp (-2 * C₀)) (0, p_c c 0 i) =
          p_c c 0 i * (C₀ + (Real.log (p_c c 0 i) - Real.eulerMascheroniConstant) / 2) +
          Real.exp (-2 * C₀) / 2 := by
        unfold PowerPrice.G; rw [add_zero, Real.log_exp]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_assoc]
    rw [hG_exp]
    have ht := EdgePrices.telescope Real.eulerMascheroniConstant C₀
      (B_node w c) (p_c c) (D_data w c).ρ (l_ext w c) (u_log w c)
      (fun i => rfl) (fun j i => rfl)
      (fun i => by simp [l_ext])
    have hl_cast (j : Fin (F.casc c).n) : l_ext w c j.castSucc = l_log w c j := by
      funext i; simp [l_ext, j.isLt]
    simp_rw [hl_cast] at ht
    change ((∑ i, p_c c (Fin.last _) i) / 2 + ∑ j, B_node w c j + η) - _ + _ = _
    linarith only [ht]
  -- Main `q`-dependent estimate before taking `q → ∞`.
  let W_V : ℝ := ∑ v ∈ V, v.place.weight
  let sumG : ℝ := ∑ c : ιC, ∑ i : Fin (F.casc c).m, PowerPrice.G (Real.exp (-2 * C₀)) (0, p_c c 0 i)
  let sumR : ℝ := ∑ w : InfinitePlace K, (Place.inf w).weight *
    ∑ c : ιC, (((cascSignal F w.embedding c).refCharge (D_data w c) + η) -
      ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m, p_c c j i * (D_data w c).ρ j i)
  have htele_tot :
      (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.combCost (Z.coldLab v₀) 0) +
        κ * (Real.log 7 * ∑ i : D, F.ordMux.weight i) +
        κ * (sumR + sumG) =
      RHS + κ * ((Fintype.card ιC : ℝ) * η +
        (∑ c : ιC, ((F.casc c).m : ℝ)) * Real.exp (-2 * C₀) / 2) := by
    have hsum_eq : sumR + sumG =
        (∑ w : InfinitePlace K, (Place.inf w).weight *
          ∑ c : ιC, ((∑ j : Fin (F.casc c).n,
              EdgePrices.node Real.eulerMascheroniConstant (B_node w c j)
                (p_c c j.castSucc) (p_c c j.succ) (l_log w c j) (u_log w c j)) +
            (1 - Real.eulerMascheroniConstant) * (∑ i : Fin (F.casc c).m, p_c c (Fin.last _) i) / 2)) +
        ((Fintype.card ιC : ℝ) * η + (∑ c : ιC, ((F.casc c).m : ℝ)) * Real.exp (-2 * C₀) / 2) := by
      have hG_wt : sumG = ∑ w : InfinitePlace K, (Place.inf w).weight * sumG := by
        rw [← Finset.sum_mul, hinf_sum, one_mul]
      dsimp only [sumR]
      rw [hG_wt, ← Finset.sum_add_distrib]
      have h1 (w : InfinitePlace K) :
          (Place.inf w).weight *
            (∑ c : ιC, (((cascSignal F w.embedding c).refCharge (D_data w c) + η) -
              ∑ j, ∑ i, p_c c j i * (D_data w c).ρ j i)) +
          (Place.inf w).weight * sumG =
          (Place.inf w).weight *
            ((∑ c : ιC, ((∑ j : Fin (F.casc c).n,
                EdgePrices.node Real.eulerMascheroniConstant (B_node w c j)
                  (p_c c j.castSucc) (p_c c j.succ) (l_log w c j) (u_log w c j)) +
              (1 - Real.eulerMascheroniConstant) * (∑ i : Fin (F.casc c).m, p_c c (Fin.last _) i) / 2)) +
              ((Fintype.card ιC : ℝ) * η + (∑ c : ιC, ((F.casc c).m : ℝ)) * Real.exp (-2 * C₀) / 2)) := by
        rw [← mul_add]; congr 1
        dsimp only [sumG]
        rw [← Finset.sum_add_distrib]
        simp_rw [htele_wc w, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.sum_div, ← Finset.sum_mul]
        ring
      simp_rw [h1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hinf_sum, one_mul]
    rw [hsum_eq]; dsimp only [RHS]; ring
  rw [← htele_tot]
  -- Reduce to `∀ q ≥ 0, LHS ≤ ... + (1 + q + W_V) * (κ / (1 + q) * sumG)` and send `q → ∞`.
  suffices hq_bound : ∀ q : ℝ, 0 ≤ q →
      LHS ≤ (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.combCost (Z.coldLab v₀) 0) +
        κ * (Real.log 7 * ∑ i : D, F.ordMux.weight i) +
        κ * sumR + (1 + q + W_V) * (κ / (1 + q) * sumG) by
    have ht : Tendsto (fun q : ℝ => κ / (1 + q)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop _ tendsto_id)
    let target : ℝ := (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.combCost (Z.coldLab v₀) 0) +
      κ * (Real.log 7 * ∑ i : D, F.ordMux.weight i) + κ * (sumR + sumG)
    have ht' : Tendsto (fun q : ℝ => target + W_V * (κ / (1 + q) * sumG)) atTop (𝓝 target) := by
      simpa using ((ht.mul_const sumG).const_mul W_V).const_add target
    refine ge_of_tendsto ht' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
    have h1q : (1 + q) ≠ 0 := by linarith
    refine (hq_bound q hq).trans_eq ?_
    dsimp only [target]
    field_simp [h1q]
    ring
  intro q hq
  have h1q_pos : 0 < 1 + q := by linarith
  have hεq_pos : 0 < κ / (1 + q) := div_pos hk h1q_pos
  -- Fix `q ≥ 0`; prove up to arbitrary `ε > 0` by picking one sufficiently large spacing `S_sp`.
  let C_err_tot : ℝ := 2 * W_V + 2 + (1 + q + W_V) * (κ / (1 + q)) * (∑ c : ιC, ((F.casc c).m : ℝ))
  have hC_err_nn : 0 ≤ C_err_tot := by
    have hW_nn : 0 ≤ W_V := Finset.sum_nonneg fun v _ => v.place.weight_pos.le
    have hm_nn : 0 ≤ ∑ c : ιC, ((F.casc c).m : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    dsimp only [C_err_tot]; positivity
  suffices hε_bound : ∀ ε : ℝ, 0 < ε →
      LHS ≤ (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.combCost (Z.coldLab v₀) 0) +
        κ * (Real.log 7 * ∑ i : D, F.ordMux.weight i) +
        κ * sumR + (1 + q + W_V) * (κ / (1 + q) * sumG) + C_err_tot * ε by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h := hε_bound (δ / (C_err_tot + 1)) (div_pos hδ (by linarith))
    have hle : C_err_tot * (δ / (C_err_tot + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  intro ε hε
  -- Collect all `∀ᶠ S_sp in atTop` requirements and choose a single valid spacing `S_sp`.
  have hS_casc_ev : ∀ᶠ S_sp : ℝ in atTop, ∀ c : ιC, (F.casc c).start + 1 < S_sp :=
    eventually_all.mpr fun c => eventually_gt_atTop ((F.casc c).start + 1)
  have hS_ord0_ev := ordMux_score_eventually_nonneg F.ordMux 0 0
  have hS_ord1_ev : ∀ᶠ S_sp : ℝ in atTop, ∀ (w : InfinitePlace K) (i : D) (t : F.ordMux.Term i),
      0 ≤ F.ordMux.score 1 S_sp (κ • V_bd) (β_ord w) i t :=
    eventually_all.mpr fun w => ordMux_score_eventually_nonneg F.ordMux (κ • V_bd) (β_ord w)
  have hS_sep_ev : ∀ᶠ S_sp : ℝ in atTop, ∀ (w : InfinitePlace K) (c : ιC),
      Separated (F.casc c).l ((F.casc c).pertD (κ • (D_data w c).ρ) S_sp) G_gate ((F.casc c).r₀ * S_sp) :=
    eventually_all.mpr fun w => eventually_all.mpr fun c =>
      separated_eventually (F.casc c) (κ • (D_data w c).ρ) G_gate
  have hS_A2_cold := F.lem_A2 v₀ 0 0 0 hε
  have hS_A2_warm : ∀ᶠ S_sp : ℝ in atTop, ∀ v ∈ V,
      ∀ (L : ScaledModel v κ) (b : L.I → ℝ), (∃ g > 0, ∀ k, L.b k = g * b k) →
        ∀ {F' : Type} [Field F'] [CharZero F'] [IsAlgClosed F']
          (e' : K →+* F') (σ' : F' →+* L.B), σ'.comp e' = L.emb →
          ∀ (z_ord : L.I → ∀ i : D, F.ordMux.Term i → L.B)
            (V_casc : L.I → ∀ c : ιC, Fin ((F.casc c).n + 1) → Fin (F.casc c).m → L.B),
            (∀ k i t, (L.lab k).av (z_ord k i t) =
              Real.exp (-(F.ordMux.score 1 S_sp 0 0 i t / L.b k))) →
            (∀ k c j i, (L.lab k).av (V_casc k c j i) =
              Real.exp (-((F.casc c).dEdge S_sp j i / L.b k))) →
            |F.unpertRaw S_sp L b e' σ' z_ord V_casc - F.combBaseline S_sp L b -
              Asymptotic.const L.u (F.combCost L 0 - F.ordMux.correction v κ 0)| ≤
              Asymptotic.const L.u ε :=
    eventually_all_finset V |>.mpr fun v _ => F.lem_A2 v κ 0 0 hε
  have hS_A3_ev : ∀ᶠ S_sp : ℝ in atTop, ∀ (w : InfinitePlace K),
      ∀ (L : ScaledModel v₀ 0) (b : L.I → ℝ), (∃ g > 0, ∀ k, L.b k = g * b k) →
        ∀ {F' : Type} [Field F'] [CharZero F'] [IsAlgClosed F']
          (e' : K →+* F') (σ' : F' →+* L.B), σ'.comp e' = L.emb →
          ∀ (conjK : 𝓞 K →+* 𝓞 K)
            (z_ord : L.I → ∀ i : D, F.ordMux.Term i → L.B)
            (V0 : L.I → ∀ c : ιC, Fin (F.casc c).m → L.B)
            (Mmat Pmat Qmat : L.I → ∀ c : ιC, Fin (F.casc c).n →
              Matrix (Fin (F.casc c).m) (Fin (F.casc c).m) L.B),
            (∀ k i t, (L.lab k).av (z_ord k i t) =
              Real.exp (-(F.ordMux.score 1 S_sp (κ • V_bd) (β_ord w) i t / L.b k))) →
            (∀ k c i, (L.lab k).av (V0 k c i) =
              Real.exp (-((F.casc c).pertD (κ • (D_data w c).ρ) S_sp 0 i / L.b k))) →
            (∀ k c j i, (L.lab k).av (Mmat k c j i i) =
              Real.exp (-((F.casc c).pertD (κ • (D_data w c).ρ) S_sp j.succ i / L.b k))) →
            (∀ k c j i i', i ≠ i' → (L.lab k).av (Mmat k c j i i') ≤
              Real.exp (-((max ((F.casc c).pertD (κ • (D_data w c).ρ) S_sp j.succ i)
                ((F.casc c).pertD (κ • (D_data w c).ρ) S_sp j.succ i') - G_gate) / L.b k))) →
            (∀ k c j i i', (L.lab k).av (Pmat k c j i i') ≤
              Real.exp (-((c_err * S_sp - 0) / L.b k))) →
            (∀ k c j i i', (L.lab k).av (Qmat k c j i i') ≤
              Real.exp (-((c_err * S_sp - 0) / L.b k))) →
            F.pertRaw S_sp L b e' σ' conjK z_ord V0 Mmat Pmat Qmat - F.combBaseline S_sp L b -
              Asymptotic.const L.u (F.combCost L (κ • V_bd) - F.ordMux.correction v₀ 0 (β_ord w) -
                ∑ c : ιC, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
                  (F.casc c).sec.mass * (κ * (D_data w c).ρ j i) / (F.casc c).l j i) ≤
              Asymptotic.const L.u ε :=
    eventually_all.mpr fun w =>
      F.lem_A3 v₀ 0 (κ • V_bd) (β_ord w) (fun c => κ • (D_data w c).ρ) hG_nn hc_err_pos le_rfl hε
  have hS_G_ev : ∀ᶠ S_sp : ℝ in atTop, ∀ (c : ιC) (i : Fin (F.casc c).m),
      PowerPrice.G (Real.exp (-2 * C₀))
        (0, S_sp ^ 2 * (F.casc c).sec.mass /
          ((S_sp ^ 2 - ((F.casc c).start + 1) * S_sp) * (F.casc c).l 0 i)) ≤
      PowerPrice.G (Real.exp (-2 * C₀)) (0, p_c c 0 i) + ε := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun i => ?_
    have hm_tends : Tendsto (fun S_sp : ℝ =>
        ((0 : ℝ), S_sp ^ 2 * (F.casc c).sec.mass /
          ((S_sp ^ 2 - ((F.casc c).start + 1) * S_sp) * (F.casc c).l 0 i)))
        atTop (𝓝 (0, p_c c 0 i)) := by
      refine tendsto_const_nhds.prodMk_nhds ?_
      have hrat : Tendsto (fun S_sp : ℝ => (1 - ((F.casc c).start + 1) / S_sp)⁻¹ * p_c c 0 i)
          atTop (𝓝 (p_c c 0 i)) := by
        have h1 : Tendsto (fun S_sp : ℝ => 1 - ((F.casc c).start + 1) / S_sp) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id)
        simpa using (h1.inv₀ one_ne_zero).mul_const (p_c c 0 i)
      refine hrat.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 ((F.casc c).start + 1))] with S_sp hS
      have hS_pos : 0 < S_sp := (le_max_left _ _).trans_lt hS
      have hsub_pos : 0 < S_sp - ((F.casc c).start + 1) := sub_pos.mpr ((le_max_right _ _).trans_lt hS)
      have hl_ne : (F.casc c).l 0 i ≠ 0 := ((F.casc c).l_pos i).ne'
      dsimp only [p_c]
      field_simp [hS_pos.ne', hsub_pos.ne', hl_ne]
    have hGt := ((PowerPrice.G_continuousAt (Real.exp (-2 * C₀)) (hp_pos c 0 i)).tendsto.comp hm_tends)
    exact (hGt.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).mono fun _ h => h.le
  obtain ⟨S_sp, hS_pos, hS_casc, hS_ord0, hS_ord1, hS_sep, hA2_cold, hA2_warm, hA3, hG_S⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hS_casc_ev.and (hS_ord0_ev.and (hS_ord1_ev.and
      (hS_sep_ev.and (hS_A2_cold.and (hS_A2_warm.and (hS_A3_ev.and hS_G_ev)))))))).exists
  have hS_casc0 (c : ιC) : (F.casc c).start < S_sp := by linarith [hS_casc c]
  -- Define weights at scale `n : ℕ`.
  let penMulti (n : ℕ) (c : ιC) (k : HermiteMap.Rows (F.casc c).m (bNat n)) : ℝ :=
    ∑ i : Fin (F.casc c).m, (κ / (1 + q)) * penalty C₀ (((k i).val : ℝ) / (bNat n : ℝ))
  let w_pen (n : ℕ) := combWeight F n S_sp 0 0 0 (penMulti n)
  let w_unpen (n : ℕ) := combWeight F n S_sp 0 0 0 0
  let w1 (w : InfinitePlace K) (n : ℕ) :=
    combWeight F n S_sp (κ • V_bd) (β_ord w) (fun c => κ • (D_data w c).ρ) 0
  let wD (n : ℕ) : Unit → ℝ := fun _ => -(G_gate / (bNat n : ℝ))
  let T_n (n : ℕ) := combTrial F e S_sp n
  let D_n (w : InfinitePlace K) (n : ℕ) := combDeform F e v₀ S_sp n (conjInt w.embedding) σ_any (W w)
  let Φ_n (w : InfinitePlace K) (n : ℕ) := combPhi F e v₀ n (W w)
  -- Check `hanal_ev` holds eventually along `Z.U` for all `(w, c)`.
  have hanal_U : ∀ᶠ j in Z.U, ∀ [Fintype (Seed (bNat (Z.b j) : ℝ))]
      (w : InfinitePlace K) (c : ιC),
      ∀ (τ : J_sys.F_alg →+* ℂ), τ.comp e = w.embedding →
      ∀ (z : CascadeData.Transfer.Vars (F.casc c).n (F.casc c).m),
        (D_data w c).onPolytorus (CascadeData.pack z) →
        ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M_gate) →
        evaluator τ (CascadeData.pack z) d
          (multiplier (e.comp (Integers v₀).subtype) (W w c) (bNat (Z.b j))) ≠ 0 ∧
        ∑ u : (J_sh → X) × (CascadeData.Edges (F.casc c).n (F.casc c).m → Seed (bNat (Z.b j) : ℝ)),
          ((cascSignal F w.embedding c).px u.1 * Noise.prob u.2) *
            polyCost C₀ τ z d (e.comp (Integers v₀).subtype) (W w c) (Rat.castHom J_sys.F_alg)
              (bNat (Z.b j))
              (fun r i => Fin.lastCases 0 (fun j' => e ((F.casc c).x j' i (u.1 ((F.casc c).page j')))) r +
                Seed.value J_sys.F_alg (u.2 (r, i)))
              (fun r i => Fin.lastCases 0
                  (fun j' => e (conjInt w.embedding ((F.casc c).x j' i (u.1 ((F.casc c).page j'))))) r +
                (Seed.value J_sys.F_alg (u.2 (r, i)))⁻¹) ≤
          (bNat (Z.b j) : ℝ) * ((cascSignal F w.embedding c).refCharge (D_data w c) + η) := by
    have hall : ∀ᶠ b : ℕ in atTop, ∀ (w : InfinitePlace K) (c : ιC),
        ∀ [Fintype (Seed (b : ℝ))] (E : Type) [Field E] [CharZero E] [IsAlgClosed E]
          (φ : E →+* ℂ) (g : Integers v₀ →+* E), φ.comp g = atInfinity v₀ w.embedding →
          ∀ (a c_in : (J_sh → X) × (CascadeData.Edges (F.casc c).n (F.casc c).m → Seed (b : ℝ)) →
            Input (F.casc c).n (F.casc c).m E),
          (∀ u, change φ (a u) = CascadeData.Transfer.assignment (cascSignal F w.embedding c) φ u) →
          (∀ u, change φ (c_in u) = star (change φ (a u))) →
          ∀ z, (D_data w c).onPolytorus (CascadeData.pack z) →
          ∀ M : ℝ, M₀ w c ≤ M → ∀ d : ℂ, ‖d‖ ≤ Real.exp (-M) →
          evaluator φ (CascadeData.pack z) d (multiplier g (W w c) b) ≠ 0 ∧
            ∑ u, ((cascSignal F w.embedding c).px u.1 * Noise.prob u.2) *
              polyCost C₀ φ z d g (W w c) (Rat.castHom E) b (a u) (c_in u) ≤
              (b : ℝ) * ((cascSignal F w.embedding c).refCharge (D_data w c) + η) :=
      eventually_all.mpr fun w => eventually_all.mpr fun c => hanal_ev w c
    filter_upwards [Z.tendsto_b hall] with j hj
    intro instSeed w c τ hτ z htor d hd
    have hb_eq : bNat (Z.b j) = Z.b j := bNat_eq_of_pos (Z.b_pos j)
    let : Fintype (Seed (Z.b j : ℝ)) := Fintype.ofFinite _
    have hg_eq : τ.comp (e.comp (Integers v₀).subtype) = atInfinity v₀ w.embedding := by
      ext u; exact RingHom.congr_fun hτ (u : K)
    have hstep := hj w c J_sys.F_alg τ (e.comp (Integers v₀).subtype) hg_eq
      (fun u r i => Fin.lastCases 0 (fun j' => e ((F.casc c).x j' i (u.1 ((F.casc c).page j')))) r +
        Seed.value J_sys.F_alg (u.2 (r, i)))
      (fun u r i => Fin.lastCases 0
          (fun j' => e (conjInt w.embedding ((F.casc c).x j' i (u.1 ((F.casc c).page j'))))) r +
        (Seed.value J_sys.F_alg (u.2 (r, i)))⁻¹)
      (fun u => by
        funext r i
        simp only [change, CascadeData.Transfer.assignment, Pi.add_apply, CascadeData.pack,
          map_add, cascSignal]
        congr 1
        cases r using Fin.lastCases
        · simp
        · simp only [Fin.lastCases_castSucc]
          exact RingHom.congr_fun hτ _)
      (fun u => by
        funext r i
        simp only [change, Pi.star_apply, map_add, map_inv₀, star_add]
        congr 1
        · cases r using Fin.lastCases with
          | last => simp
          | cast j' =>
            simp only [Fin.lastCases_castSucc]
            have h1 := RingHom.congr_fun hτ ((conjInt w.embedding ((F.casc c).x j' i (u.1 ((F.casc c).page j')))) : K)
            have h2 := RingHom.congr_fun hτ (((F.casc c).x j' i (u.1 ((F.casc c).page j'))) : K)
            change (τ.comp e) _ = star ((τ.comp e) _)
            rw [h1, h2]
            exact conjInt_spec w.embedding _
        · rw [← map_inv₀]; exact seed_value_inv_conj τ (u.2 (r, i)))
      z htor M_gate (hM₀_le w c) d hd
    have hcast : ∀ (b1 b2 : ℕ) [Fintype (Seed (b1 : ℝ))] [Fintype (Seed (b2 : ℝ))], b1 = b2 →
        (evaluator τ (CascadeData.pack z) d (multiplier (e.comp (Integers v₀).subtype) (W w c) b1) ≠ 0 ∧
        ∑ u : (J_sh → X) × (CascadeData.Edges (F.casc c).n (F.casc c).m → Seed (b1 : ℝ)),
          ((cascSignal F w.embedding c).px u.1 * Noise.prob u.2) *
            polyCost C₀ τ z d (e.comp (Integers v₀).subtype) (W w c) (Rat.castHom J_sys.F_alg) b1
              (fun r i => Fin.lastCases 0 (fun j' => e ((F.casc c).x j' i (u.1 ((F.casc c).page j')))) r +
                Seed.value J_sys.F_alg (u.2 (r, i)))
              (fun r i => Fin.lastCases 0
                  (fun j' => e (conjInt w.embedding ((F.casc c).x j' i (u.1 ((F.casc c).page j'))))) r +
                (Seed.value J_sys.F_alg (u.2 (r, i)))⁻¹) ≤
          (b1 : ℝ) * ((cascSignal F w.embedding c).refCharge (D_data w c) + η)) →
        (evaluator τ (CascadeData.pack z) d (multiplier (e.comp (Integers v₀).subtype) (W w c) b2) ≠ 0 ∧
        ∑ u : (J_sh → X) × (CascadeData.Edges (F.casc c).n (F.casc c).m → Seed (b2 : ℝ)),
          ((cascSignal F w.embedding c).px u.1 * Noise.prob u.2) *
            polyCost C₀ τ z d (e.comp (Integers v₀).subtype) (W w c) (Rat.castHom J_sys.F_alg) b2
              (fun r i => Fin.lastCases 0 (fun j' => e ((F.casc c).x j' i (u.1 ((F.casc c).page j')))) r +
                Seed.value J_sys.F_alg (u.2 (r, i)))
              (fun r i => Fin.lastCases 0
                  (fun j' => e (conjInt w.embedding ((F.casc c).x j' i (u.1 ((F.casc c).page j'))))) r +
                (Seed.value J_sys.F_alg (u.2 (r, i)))⁻¹) ≤
          (b2 : ℝ) * ((cascSignal F w.embedding c).refCharge (D_data w c) + η)) := by
      rintro b1 _ i1 i2 rfl h
      convert h
    exact hcast (Z.b j) (bNat (Z.b j)) hb_eq.symm hstep
  -- Apply `cascade_deform_cold_bound` for each `w : InfinitePlace K`.
  have hdef_cold (w : InfinitePlace K) :=
    cascade_deform_cold_bound F e Z hs v₀ S_sp (conjInt w.embedding) σ_any (W w) (htri w)
      (κ • V_bd) (β_ord w) (fun c => κ • (D_data w c).ρ) hG_nn (hS_ord1 w) (hS_sep w) hS_pos
  -- Step A: Empirical inequality `∀ᶠ j in Z.U` combining debit transfer + `lem_A5emp`.
  have hemp_U : ∀ᶠ j in Z.U,
      (∑ v ∈ V, v.place.weight * S.mean v (κ / (Z.b j : ℝ)) (S.loss (T_n (Z.b j)) (w_unpen (Z.b j)))) ≤
      ∑ w : InfinitePlace K, (Place.inf w).weight *
        (κ * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η) +
          (κ / (Z.b j : ℝ)) * (T_n (Z.b j)).dim +
          ((D_n w (Z.b j)).price S.arena S.cold (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) -
            S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j)))) +
      (1 + q + W_V) * (S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j)) -
        S.coldPrice (T_n (Z.b j)) (w_pen (Z.b j))) := by
    filter_upwards [hanal_U] with j hj
    have hb_eq : bNat (Z.b j) = Z.b j := bNat_eq_of_pos (Z.b_pos j)
    have hb_pos : (0 : ℝ) < (Z.b j : ℝ) := Nat.cast_pos.mpr (Z.b_pos j)
    have ht_pos : 0 < κ / (Z.b j : ℝ) := div_pos hk hb_pos
    let : Fintype (Seed (bNat (Z.b j) : ℝ)) := Fintype.ofFinite _
    -- Debit transfer: `debit(w_unpen) ≤ debit(w_pen) + W_V * (coldPrice w_unpen - coldPrice w_pen)`.
    have hpen_nn (c : ιC) (k : HermiteMap.Rows (F.casc c).m (bNat (Z.b j))) :
        0 ≤ penMulti (Z.b j) c k :=
      Finset.sum_nonneg fun i _ => mul_nonneg hεq_pos.le (penalty_nonneg _ _)
    have htrans :
        (∑ v ∈ V, v.place.weight * S.mean v (κ / (Z.b j : ℝ)) (S.loss (T_n (Z.b j)) (w_unpen (Z.b j)))) ≤
        (∑ v ∈ V, v.place.weight * S.mean v (κ / (Z.b j : ℝ)) (S.loss (T_n (Z.b j)) (w_pen (Z.b j)))) +
        W_V * (S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j)) - S.coldPrice (T_n (Z.b j)) (w_pen (Z.b j))) := by
      dsimp only [W_V]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
      have hsub : S.mean v (κ / (Z.b j : ℝ)) (S.loss (T_n (Z.b j)) (w_unpen (Z.b j))) -
            S.mean v (κ / (Z.b j : ℝ)) (S.loss (T_n (Z.b j)) (w_pen (Z.b j))) ≤
          S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j)) - S.coldPrice (T_n (Z.b j)) (w_pen (Z.b j)) := by
        rw [← (S.mean v (κ / (Z.b j : ℝ))).sub]
        refine (S.mean v (κ / (Z.b j : ℝ))).le_const
          ((hs.bdd _ _ _ ht_pos).sub (hs.bdd _ _ _ ht_pos)) fun st => ?_
        rw [Gauss.System.loss, Gauss.System.loss, sub_sub_sub_comm]
        exact sub_le_self _ (sub_nonneg.mpr
          (combTrial_price_pen_le_unpen F e S.arena (S.lab st) (S.generic_lab st) S_sp (Z.b j)
            (penMulti (Z.b j)) hpen_nn))
      linarith only [hsub]
    -- Archimedean bound `DeformArch` at every `w : InfinitePlace K`.
    have harch_all (w : InfinitePlace K) :=
      cascade_deform_arch_bound F e v₀ S_sp (Z.b j) w σ_any (W w) (D_data w) C₀ M_gate hk hq
        V_bd (fun i a => hV_bd w.embedding i a) (hj w)
    choose Bmax hBmax using harch_all
    -- Apply `lem_A5emp`!
    have hA5 := lem_A5emp J_sys.corePlus (T_n (Z.b j)) (fun w => D_n w (Z.b j))
      (fun w => Φ_n w (Z.b j)) (fun w => evalD1_combPhi F e v₀ (Z.b j) (W w))
      V ht_pos (w_pen (Z.b j)) (fun w => w1 w (Z.b j)) (fun _ => wD (Z.b j))
      (fun _ => w_unpen (Z.b j)) hq
      (fun w => (hdef_cold w).1 (Z.b j))
      (fun w => (bNat (Z.b j) : ℝ) * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η))
      Bmax
      (fun w => by
        have hr_eq : (Sum.elim
            (fun a => (w1 w (Z.b j) a - w_pen (Z.b j) a + q * (w_unpen (Z.b j) a - w_pen (Z.b j) a)) / (κ / (bNat (Z.b j) : ℝ)))
            (fun d => wD (Z.b j) d / (κ / (bNat (Z.b j) : ℝ)))) =
          (Sum.elim
            (fun a => (w1 w (Z.b j) a - w_pen (Z.b j) a + q * (w_unpen (Z.b j) a - w_pen (Z.b j) a)) / (κ / (Z.b j : ℝ)))
            (fun d => wD (Z.b j) d / (κ / (Z.b j : ℝ)))) := by
          rw [hb_eq]
        rw [← hr_eq]
        exact hBmax w)
    refine htrans.trans ?_
    refine (add_le_add hA5 le_rfl).trans_eq ?_
    have hrew : (∑ w : InfinitePlace K, (Place.inf w).weight *
          ((κ / (Z.b j : ℝ)) *
              ((bNat (Z.b j) : ℝ) * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η) +
                (T_n (Z.b j)).dim) +
            ((D_n w (Z.b j)).price S.arena S.cold (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) -
              S.coldPrice (T_n (Z.b j)) (w_pen (Z.b j))) +
            q * (S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j)) -
              S.coldPrice (T_n (Z.b j)) (w_pen (Z.b j))))) =
        (∑ w : InfinitePlace K, (Place.inf w).weight *
          (κ * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η) +
            (κ / (Z.b j : ℝ)) * (T_n (Z.b j)).dim +
            ((D_n w (Z.b j)).price S.arena S.cold (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) -
              S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j))))) +
        (1 + q) * (S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j)) -
          S.coldPrice (T_n (Z.b j)) (w_pen (Z.b j))) := by
      have hterm (w : InfinitePlace K) :
          (Place.inf w).weight *
            ((κ / (Z.b j : ℝ)) *
                ((bNat (Z.b j) : ℝ) * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η) +
                  (T_n (Z.b j)).dim) +
              ((D_n w (Z.b j)).price S.arena S.cold (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) -
                S.coldPrice (T_n (Z.b j)) (w_pen (Z.b j))) +
              q * (S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j)) -
                S.coldPrice (T_n (Z.b j)) (w_pen (Z.b j)))) =
          (Place.inf w).weight *
            (κ * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η) +
              (κ / (Z.b j : ℝ)) * (T_n (Z.b j)).dim +
              ((D_n w (Z.b j)).price S.arena S.cold (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) -
                S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j)))) +
          (Place.inf w).weight * ((1 + q) * (S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j)) -
            S.coldPrice (T_n (Z.b j)) (w_pen (Z.b j)))) := by
        have hmul : (κ / (Z.b j : ℝ)) * ((bNat (Z.b j) : ℝ) *
            ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η)) =
            κ * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η) := by
          rw [hb_eq]; field_simp [hb_pos.ne']
        rw [mul_add (κ / (Z.b j : ℝ)), hmul]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hinf_sum, one_mul]
    rw [hrew]; ring
  -- Step B: Cold `unpertRaw` comparison (`lem_A2` at `Z.coldLab v₀`).
  let ur_cold : Asymptotic Z.U := F.unpertRaw S_sp (Z.coldLab v₀) (fun j => (Z.b j : ℝ)) e S.arena.emb
    (fun j i t => S.arena.x (w_unpen (Z.b j)) (.inl ⟨i, t⟩))
    (fun j c r i => S.arena.x (w_unpen (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩)))
  let bl_cold : Asymptotic Z.U := F.combBaseline S_sp (Z.coldLab v₀) (fun j => (Z.b j : ℝ))
  have hcold_raw_eq : Asymptotic.mk Z.U (fun j => S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j))) = ur_cold :=
    combTrial_coldPrice_eq_unpertRaw F e Z hs v₀ hS_ord0 hS_casc0
  have hA2_c : |ur_cold - bl_cold - Asymptotic.const Z.U (F.combCost (Z.coldLab v₀) 0)| ≤
      Asymptotic.const Z.U ε := by
    have h := hA2_cold (Z.coldLab v₀) (fun j => (Z.b j : ℝ)) ⟨1, one_pos, fun _ => (one_mul _).symm⟩
      e S.arena.emb rfl
      (fun j i t => S.arena.x (w_unpen (Z.b j)) (.inl ⟨i, t⟩))
      (fun j c r i => S.arena.x (w_unpen (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩)))
      (fun j i t => by
        change (S.lab (Z.cold v₀ j)).av (S.arena.x (w_unpen (Z.b j)) (.inl ⟨i, t⟩)) = _
        rw [(S.generic_lab _).av_x]; dsimp only [w_unpen, combWeight, Sum.elim]
        rw [bNat_eq_of_pos (Z.b_pos j)]; rfl)
      (fun j c r i => by
        change (S.lab (Z.cold v₀ j)).av (S.arena.x (w_unpen (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩))) = _
        rw [(S.generic_lab _).av_x]; dsimp only [w_unpen, combWeight, Sum.elim, CascadeSpec.pertD]
        rw [bNat_eq_of_pos (Z.b_pos j)]; simp; rfl)
    have hcorr0 : F.ordMux.correction v₀ 0 0 = 0 := by
      simp [WindowPrice.Mux.correction]
    rw [hcorr0, sub_zero] at h
    exact h
  -- Step C: Lower bound on LHS via `Z.fatou` + `lem_A2` at warm `Z.thermalLab hk z`.
  have hlhs_asymp :
      Asymptotic.const Z.U (LHS +
        κ * (∑ i : D, F.ordMux.weight i * (𝔼 σ : K →+* ℂ, Real.log ‖σ (F.ordMux.win i).d‖)) -
        2 * W_V * ε) ≤
      Asymptotic.mk Z.U (fun j => ∑ v ∈ V, v.place.weight *
        S.mean v (κ / (Z.b j : ℝ)) (S.loss (T_n (Z.b j)) (w_unpen (Z.b j)))) := by
    have hdues_eq : κ * (∑ i : D, F.ordMux.weight i * (𝔼 σ : K →+* ℂ, Real.log ‖σ (F.ordMux.win i).d‖)) =
        ∑ v ∈ V, v.place.weight * F.ordMux.correction v κ 0 := by
      have hcorr_v (v : FinPlace K) :
          F.ordMux.correction v κ 0 =
            κ * ∑ i : D, F.ordMux.weight i * (-Real.log (v.abv (F.ordMux.win i).d)) := by
        unfold WindowPrice.Mux.correction
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, WindowPrice.Win.slope]
        ring
      simp_rw [hcorr_v, mul_left_comm _ κ, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [mul_left_comm _ (F.ordMux.weight i), ← Finset.mul_sum]
      congr 1
      exact (sum_log_abv_eq_expect (hcov i)).symm
    have hrew_lhs : LHS +
          κ * (∑ i : D, F.ordMux.weight i * (𝔼 σ : K →+* ℂ, Real.log ‖σ (F.ordMux.win i).d‖)) -
          2 * W_V * ε =
        ∑ v ∈ V, v.place.weight *
          Z.mean v κ (fun z =>
            (F.combCost (Z.coldLab v₀) 0 - F.combCost (Z.thermalLab hk z) 0) +
            F.ordMux.correction v κ 0 - 2 * ε) := by
      rw [hdues_eq]
      dsimp only [LHS, W_V]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : Z.mean v κ (fun z => (F.combCost (Z.coldLab v₀) 0 - F.combCost (Z.thermalLab hk z) 0) +
            F.ordMux.correction v κ 0 - 2 * ε) =
          F.combCost (Z.coldLab v₀) 0 - Z.mean v κ (fun z => F.combCost (Z.thermalLab hk z) 0) +
            F.ordMux.correction v κ 0 - 2 * ε := by
        rw [(Z.mean v κ).sub, (Z.mean v κ).add, (Z.mean v κ).sub, Mean.const, Mean.const, Mean.const]
      rw [h1]; ring
    rw [hrew_lhs, map_sum, Asymptotic.mk_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [Asymptotic.const_mul, Asymptotic.mk_const_mul]
    refine smul_le_smul_of_nonneg_left ?_ v.place.weight_pos.le
    rw [← Asymptotic.mk_const, Asymptotic.mk_le]
    obtain ⟨Mb, hMb⟩ := F.combCost_bounded v κ 0
    have hbdd_g : Mean.Bdd (fun z : Z.Z v κ =>
        (F.combCost (Z.coldLab v₀) 0 - F.combCost (Z.thermalLab hk z) 0) +
        F.ordMux.correction v κ 0 - 2 * ε) :=
      ((((Mean.Bdd.const _).sub ⟨Mb, fun z => hMb _⟩).add (.const _)).sub (.const _))
    refine Z.fatou (fun j => S.loss (T_n (Z.b j)) (w_unpen (Z.b j)))
      (fun j => hs.bdd _ _ _ (div_pos hk (Nat.cast_pos.mpr (Z.b_pos j))))
      (fun j => hs.nonneg _ _ (div_pos hk (Nat.cast_pos.mpr (Z.b_pos j)))) hbdd_g fun z => ?_
    rw [← Asymptotic.mk_le, Asymptotic.mk_const]
    let ur_warm : Asymptotic Z.U := F.unpertRaw S_sp (Z.thermalLab hk z) (fun j => (Z.b j : ℝ)) e S.arena.emb
      (fun j i t => S.arena.x (w_unpen (Z.b j)) (.inl ⟨i, t⟩))
      (fun j c r i => S.arena.x (w_unpen (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩)))
    have hwarm_le : Asymptotic.mk Z.U (fun j => (T_n (Z.b j)).price S.arena (S.lab (Z.pr z j)) (w_unpen (Z.b j))) ≤
        ur_warm :=
      combTrial_warm_price_le_unpertRaw F e Z hk z hS_ord0 hS_casc0
    have hA2_w : |ur_warm - bl_cold -
        Asymptotic.const Z.U (F.combCost (Z.thermalLab hk z) 0 - F.ordMux.correction v κ 0)| ≤
        Asymptotic.const Z.U ε := by
      have h := hA2_warm v hv (Z.thermalLab hk z) (fun j => (Z.b j : ℝ)) ⟨1, one_pos, fun _ => (one_mul _).symm⟩
        e S.arena.emb rfl
        (fun j i t => S.arena.x (w_unpen (Z.b j)) (.inl ⟨i, t⟩))
        (fun j c r i => S.arena.x (w_unpen (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩)))
        (fun j i t => by
          change (S.lab (Z.pr z j)).av (S.arena.x (w_unpen (Z.b j)) (.inl ⟨i, t⟩)) = _
          rw [(S.generic_lab _).av_x]; dsimp only [w_unpen, combWeight, Sum.elim]
          rw [bNat_eq_of_pos (Z.b_pos j)]; rfl)
        (fun j c r i => by
          change (S.lab (Z.pr z j)).av (S.arena.x (w_unpen (Z.b j)) (.inr (.inl ⟨c, (r, i)⟩))) = _
          rw [(S.generic_lab _).av_x]; dsimp only [w_unpen, combWeight, Sum.elim, CascadeSpec.pertD]
          rw [bNat_eq_of_pos (Z.b_pos j)]; simp; rfl)
      rw [← combBaseline_warm_eq_cold F Z hs v₀ v hk z S_sp] at h
      exact h
    have h1 := (abs_le.mp hA2_c).1
    have h2 := (abs_le.mp hA2_w).2
    have hloss_eq : Asymptotic.mk Z.U (fun j => S.loss (T_n (Z.b j)) (w_unpen (Z.b j)) (Z.pr z j)) =
        Asymptotic.mk Z.U (fun j => S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j))) -
        Asymptotic.mk Z.U (fun j => (T_n (Z.b j)).price S.arena (S.lab (Z.pr z j)) (w_unpen (Z.b j))) := by
      rw [← Asymptotic.mk_sub]; rfl
    rw [hloss_eq, hcold_raw_eq]
    have hsub : Asymptotic.const Z.U
          ((F.combCost (Z.coldLab v₀) 0 - F.combCost (Z.thermalLab hk z) 0) +
            F.ordMux.correction v κ 0 - 2 * ε) ≤ ur_cold - ur_warm := by
      have hcomb : Asymptotic.const Z.U (F.combCost (Z.coldLab v₀) 0) -
            Asymptotic.const Z.U (F.combCost (Z.thermalLab hk z) 0 - F.ordMux.correction v κ 0) -
            Asymptotic.const Z.U ε - Asymptotic.const Z.U ε =
          Asymptotic.const Z.U ((F.combCost (Z.coldLab v₀) 0 - F.combCost (Z.thermalLab hk z) 0) +
            F.ordMux.correction v κ 0 - 2 * ε) := by
        rw [← map_sub, ← map_sub, ← map_sub]
        exact congrArg (Asymptotic.const Z.U) (by ring)
      rw [← hcomb]
      exact asymp_sub_ge_of_bounds h1 h2
    exact hsub.trans (sub_le_sub_left hwarm_le _)
  -- Step D: Upper bound on RHS via `combTrial_dim_vanish`, `cascade_deform_cold_bound`, `lem_A3`,
  -- and `cascade_penalty_drop_bound`.
  have hrhs_def (w : InfinitePlace K) :
      Asymptotic.mk Z.U (fun j =>
          (D_n w (Z.b j)).price S.arena S.cold (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) -
          S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j))) ≤
        Asymptotic.const Z.U (
          (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.combCost (Z.coldLab v₀) 0) +
          κ * (∑ i : D, F.ordMux.weight i * (Real.log ‖w.embedding (F.ordMux.win i).d‖ + Real.log 7)) -
          κ * (∑ c : ιC, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
            p_c c j i * (D_data w c).ρ j i) + 2 * ε) := by
    rw [Asymptotic.mk_sub, hcold_raw_eq]
    let pr_w : Asymptotic Z.U := F.pertRaw S_sp (Z.coldLab v₀) (fun j => (Z.b j : ℝ)) e S.arena.emb
      (conjInt w.embedding)
      (fun j i t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inl ⟨i, t⟩)))
      (fun j c i => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (0, i)⟩))))
      (fun j c => Mmat (Transmission.read (S.arena.emb.comp (e.comp (Integers v₀).subtype)) (W w c)
        (fun r t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, t)⟩)))))
        (fun r t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, t)⟩))))
        (S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inr ())))
      (fun j c => Pmat (Transmission.read (S.arena.emb.comp (e.comp (Integers v₀).subtype)) (W w c)
        (fun r t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, t)⟩)))))
        (fun r t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, t)⟩))))
        (S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inr ())))
      (fun j c => Qmat (Transmission.read (S.arena.emb.comp (e.comp (Integers v₀).subtype)) (W w c)
        (fun r t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, t)⟩)))))
        (fun r t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, t)⟩))))
        (S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inr ())))
    have hcold_def : Asymptotic.mk Z.U (fun j =>
          (D_n w (Z.b j)).price S.arena S.cold (Sum.elim (w1 w (Z.b j)) (wD (Z.b j)))) ≤ pr_w :=
      (hdef_cold w).2
    have hsc_all (j : Z.I) (c : ιC) :=
      scores (S.lab (Z.cold v₀ j)).av (S.lab (Z.cold v₀ j)).ultra hG_nn
        (Nat.cast_pos.mpr (Z.b_pos j)) (hS_sep w c) (F.casc c).l_inj
        (S.arena.emb.comp (e.comp (Integers v₀).subtype))
        (fun a => by
          change (S.lab (Z.cold v₀ j)).av (S.arena.emb (e (a : K))) ≤ 1
          rw [S.av_base (Z.t_pos j)]
          exact Real.rpow_le_one (v₀.abv.nonneg _) ((v₀.abv_le_one_iff (a : K)).mpr a.2) (Z.t_pos j).le)
        (htri w c)
        (fun r' t' => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r', t')⟩))))
        (fun r' t' => by
          rw [(S.generic_lab _).av_x]; dsimp only [w1, combWeight, Sum.elim, rad]
          rw [bNat_eq_of_pos (Z.b_pos j)])
        (S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inr ()))
        (by
          rw [(S.generic_lab _).av_x]
          simp only [Sum.elim_inr, wD, neg_neg, bNat_eq_of_pos (Z.b_pos j)]
          exact le_rfl)
    have hA3_w : pr_w - bl_cold -
        Asymptotic.const Z.U (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.ordMux.correction v₀ 0 (β_ord w) -
          ∑ c : ιC, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
            (F.casc c).sec.mass * (κ * (D_data w c).ρ j i) / (F.casc c).l j i) ≤
        Asymptotic.const Z.U ε :=
      hA3 w (Z.coldLab v₀) (fun j => (Z.b j : ℝ)) ⟨1, one_pos, fun _ => (one_mul _).symm⟩
        e S.arena.emb rfl (conjInt w.embedding)
        (fun j i t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inl ⟨i, t⟩)))
        (fun j c i => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (0, i)⟩))))
        (fun j c => Mmat (Transmission.read (S.arena.emb.comp (e.comp (Integers v₀).subtype)) (W w c)
          (fun r t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, t)⟩)))))
          (fun r t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, t)⟩))))
          (S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inr ())))
        (fun j c => Pmat (Transmission.read (S.arena.emb.comp (e.comp (Integers v₀).subtype)) (W w c)
          (fun r t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, t)⟩)))))
          (fun r t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, t)⟩))))
          (S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inr ())))
        (fun j c => Qmat (Transmission.read (S.arena.emb.comp (e.comp (Integers v₀).subtype)) (W w c)
          (fun r t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, t)⟩)))))
          (fun r t => S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (r, t)⟩))))
          (S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inr ())))
        (fun j i t => by
          change (S.lab (Z.cold v₀ j)).av (S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inl ⟨i, t⟩))) = _
          rw [(S.generic_lab _).av_x]; dsimp only [w1, combWeight, Sum.elim]
          rw [bNat_eq_of_pos (Z.b_pos j)]; rfl)
        (fun j c i => by
          change (S.lab (Z.cold v₀ j)).av (S.arena.x (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) (.inl (.inr (.inl ⟨c, (0, i)⟩)))) = _
          rw [(S.generic_lab _).av_x]; dsimp only [w1, combWeight, Sum.elim]
          rw [bNat_eq_of_pos (Z.b_pos j)]; rfl)
        (fun j c r i => (hsc_all j c).1 r i)
        (fun j c r i i' hne => (hsc_all j c).2.1 r i i' hne)
        (fun j c r i i' => by
          refine ((hsc_all j c).2.2.1 r i i').trans (Real.exp_le_exp.mpr ?_)
          rw [neg_le_neg_iff, sub_zero]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc_err_le c) hS_pos.le)
            (Nat.cast_pos.mpr (Z.b_pos j)).le)
        (fun j c r i i' => by
          refine ((hsc_all j c).2.2.2 r i i').trans (Real.exp_le_exp.mpr ?_)
          rw [neg_le_neg_iff, sub_zero]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc_err_le c) hS_pos.le)
            (Nat.cast_pos.mpr (Z.b_pos j)).le)
    have hcorr_w : F.ordMux.correction v₀ 0 (β_ord w) =
        -κ * ∑ i : D, F.ordMux.weight i * (Real.log ‖w.embedding (F.ordMux.win i).d‖ + Real.log 7) :=
      ordMux_correction_modeR F.ordMux v₀ κ w.embedding
    have hsum_p : (∑ c : ιC, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
          (F.casc c).sec.mass * (κ * (D_data w c).ρ j i) / (F.casc c).l j i) =
        κ * ∑ c : ιC, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
          p_c c j i * (D_data w c).ρ j i := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => ?_
      dsimp only [p_c]; ring
    rw [hcorr_w, hsum_p] at hA3_w
    have h1 := (abs_le.mp hA2_c).1
    refine (sub_le_sub_right hcold_def _).trans ?_
    have hcomb : Asymptotic.const Z.U (F.combCost (Z.coldLab v₀) (κ • V_bd) -
          -κ * ∑ i : D, F.ordMux.weight i * (Real.log ‖w.embedding (F.ordMux.win i).d‖ + Real.log 7) -
          κ * ∑ c : ιC, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
            p_c c j i * (D_data w c).ρ j i) -
        Asymptotic.const Z.U (F.combCost (Z.coldLab v₀) 0) +
        Asymptotic.const Z.U ε + Asymptotic.const Z.U ε =
        Asymptotic.const Z.U (
          (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.combCost (Z.coldLab v₀) 0) +
          κ * (∑ i : D, F.ordMux.weight i * (Real.log ‖w.embedding (F.ordMux.win i).d‖ + Real.log 7)) -
          κ * (∑ c : ιC, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
            p_c c j i * (D_data w c).ρ j i) + 2 * ε) := by
      rw [← map_sub, ← map_add, ← map_add]
      exact congrArg (Asymptotic.const Z.U) (by ring)
    rw [← hcomb]
    exact asymp_sub_le_of_bounds h1 hA3_w
  -- Penalty drop asymptotic bound.
  have hdrop := cascade_penalty_drop_bound F e Z hs v₀ hS_pos hS_ord0 hS_casc C₀ hεq_pos
  have hdrop_S :
      Asymptotic.mk Z.U (fun j =>
        S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j)) - S.coldPrice (T_n (Z.b j)) (w_pen (Z.b j))) ≤
      Asymptotic.const Z.U ((κ / (1 + q)) * (sumG + (∑ c : ιC, ((F.casc c).m : ℝ)) * ε)) := by
    refine hdrop.trans (Asymptotic.const_le.mpr ?_)
    refine mul_le_mul_of_nonneg_left ?_ hεq_pos.le
    dsimp only [sumG]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have hsum_c : (∑ i : Fin (F.casc c).m, (PowerPrice.G (Real.exp (-2 * C₀)) (0, p_c c 0 i) + ε)) =
        (∑ i : Fin (F.casc c).m, PowerPrice.G (Real.exp (-2 * C₀)) (0, p_c c 0 i)) + ((F.casc c).m : ℝ) * ε := by
      simp [Finset.sum_add_distrib]
    rw [← hsum_c]
    exact Finset.sum_le_sum fun i _ => hG_S c i
  -- Assemble all asymptotic inequalities and drop `Asymptotic.const Z.U`!
  have hall_asymp :
      Asymptotic.const Z.U (LHS +
        κ * (∑ i : D, F.ordMux.weight i * (𝔼 σ : K →+* ℂ, Real.log ‖σ (F.ordMux.win i).d‖)) -
        2 * W_V * ε) ≤
      Asymptotic.const Z.U (
        (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.combCost (Z.coldLab v₀) 0) +
        κ * (∑ i : D, F.ordMux.weight i * (𝔼 σ : K →+* ℂ, Real.log ‖σ (F.ordMux.win i).d‖)) +
        κ * (Real.log 7 * ∑ i : D, F.ordMux.weight i) +
        κ * sumR + 2 * ε +
        (1 + q + W_V) * ((κ / (1 + q)) * (sumG + (∑ c : ιC, ((F.casc c).m : ℝ)) * ε))) := by
    refine hlhs_asymp.trans ((Asymptotic.mk_le.mpr fun δ hδ =>
      hemp_U.mono fun j hj => hj.trans (le_add_of_nonneg_right hδ.le)).trans ?_)
    rw [Asymptotic.mk_add, Asymptotic.mk_sum, Asymptotic.mk_const_mul]
    have hW_nn : 0 ≤ W_V := Finset.sum_nonneg fun v _ => v.place.weight_pos.le
    have hpart2 : (1 + q + W_V) • Asymptotic.mk Z.U (fun j =>
          S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j)) - S.coldPrice (T_n (Z.b j)) (w_pen (Z.b j))) ≤
        Asymptotic.const Z.U ((1 + q + W_V) * ((κ / (1 + q)) * (sumG + (∑ c : ιC, ((F.casc c).m : ℝ)) * ε))) := by
      rw [Asymptotic.const_mul]
      exact smul_le_smul_of_nonneg_left hdrop_S (by linarith)
    have hpart1 : (∑ w : InfinitePlace K, Asymptotic.mk Z.U (fun j => (Place.inf w).weight *
          (κ * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η) +
            (κ / (Z.b j : ℝ)) * (T_n (Z.b j)).dim +
            ((D_n w (Z.b j)).price S.arena S.cold (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) -
              S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j)))))) ≤
        Asymptotic.const Z.U (
          (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.combCost (Z.coldLab v₀) 0) +
          κ * (∑ i : D, F.ordMux.weight i * (𝔼 σ : K →+* ℂ, Real.log ‖σ (F.ordMux.win i).d‖)) +
          κ * (Real.log 7 * ∑ i : D, F.ordMux.weight i) +
          κ * sumR + 2 * ε) := by
      have hdim0 : Asymptotic.mk Z.U (fun j => κ / (Z.b j : ℝ) * (T_n (Z.b j)).dim) = 0 :=
        combTrial_dim_vanish F e Z S_sp κ
      have hw_le (w : InfinitePlace K) :
          Asymptotic.mk Z.U (fun j => (Place.inf w).weight *
            (κ * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η) +
              (κ / (Z.b j : ℝ)) * (T_n (Z.b j)).dim +
              ((D_n w (Z.b j)).price S.arena S.cold (Sum.elim (w1 w (Z.b j)) (wD (Z.b j))) -
                S.coldPrice (T_n (Z.b j)) (w_unpen (Z.b j))))) ≤
          Asymptotic.const Z.U ((Place.inf w).weight * (
            κ * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η) +
            (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.combCost (Z.coldLab v₀) 0) +
            κ * (∑ i : D, F.ordMux.weight i * (Real.log ‖w.embedding (F.ordMux.win i).d‖ + Real.log 7)) -
            κ * (∑ c : ιC, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
              p_c c j i * (D_data w c).ρ j i) + 2 * ε)) := by
        rw [Asymptotic.mk_const_mul, Asymptotic.const_mul]
        refine smul_le_smul_of_nonneg_left ?_ (Place.inf w).weight_pos.le
        rw [Asymptotic.mk_add, Asymptotic.mk_add, Asymptotic.mk_const, hdim0, add_zero]
        refine (add_le_add le_rfl (hrhs_def w)).trans_eq ?_
        rw [← map_add]; congr 1; ring
      refine (Finset.sum_le_sum fun w _ => hw_le w).trans_eq ?_
      rw [← map_sum]
      congr 1
      have hexp_d (i : D) :
          (∑ w : InfinitePlace K, (Place.inf w).weight * Real.log ‖w.embedding ((F.ordMux.win i).d : K)‖) =
            𝔼 σ : K →+* ℂ, Real.log ‖σ ((F.ordMux.win i).d : K)‖ :=
        sum_infPlace_eq_expect (K := K) (f := fun σ : K →+* ℂ => Real.log ‖σ ((F.ordMux.win i).d : K)‖) fun σ => by
          change Real.log ‖star (σ ((F.ordMux.win i).d : K))‖ = _; rw [norm_star]
      have hterm_w (w : InfinitePlace K) :
          (Place.inf w).weight * (
            κ * ∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η) +
            (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.combCost (Z.coldLab v₀) 0) +
            κ * (∑ i : D, F.ordMux.weight i * (Real.log ‖w.embedding (F.ordMux.win i).d‖ + Real.log 7)) -
            κ * (∑ c : ιC, ∑ j : Fin ((F.casc c).n + 1), ∑ i : Fin (F.casc c).m,
              p_c c j i * (D_data w c).ρ j i) + 2 * ε) =
          (Place.inf w).weight * (F.combCost (Z.coldLab v₀) (κ • V_bd) - F.combCost (Z.coldLab v₀) 0 + 2 * ε) +
          κ * (Place.inf w).weight * (∑ c : ιC, (((cascSignal F w.embedding c).refCharge (D_data w c) + η) -
            ∑ j, ∑ i, p_c c j i * (D_data w c).ρ j i)) +
          κ * (∑ i : D, F.ordMux.weight i * ((Place.inf w).weight * Real.log ‖w.embedding (F.ordMux.win i).d‖)) +
          κ * (Place.inf w).weight * (Real.log 7 * ∑ i : D, F.ordMux.weight i) := by
        have h1 : (∑ i : D, F.ordMux.weight i * (Real.log ‖w.embedding (F.ordMux.win i).d‖ + Real.log 7)) =
            (∑ i : D, F.ordMux.weight i * Real.log ‖w.embedding (F.ordMux.win i).d‖) +
            Real.log 7 * ∑ i : D, F.ordMux.weight i := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        have h2 : (∑ c : ιC, (((cascSignal F w.embedding c).refCharge (D_data w c) + η) -
              ∑ j, ∑ i, p_c c j i * (D_data w c).ρ j i)) =
            (∑ c : ιC, ((cascSignal F w.embedding c).refCharge (D_data w c) + η)) -
            (∑ c : ιC, ∑ j, ∑ i, p_c c j i * (D_data w c).ρ j i) :=
          Finset.sum_sub_distrib _ _
        have h3 : (Place.inf w).weight * (∑ i : D, F.ordMux.weight i * Real.log ‖w.embedding (F.ordMux.win i).d‖) =
            ∑ i : D, F.ordMux.weight i * ((Place.inf w).weight * Real.log ‖w.embedding (F.ordMux.win i).d‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, h2]
        linear_combination κ * h3
      simp_rw [hterm_w, Finset.sum_add_distrib, ← Finset.sum_mul, hinf_sum, one_mul,
        mul_assoc κ, ← Finset.mul_sum]
      have hswap : (∑ w : InfinitePlace K, ∑ i : D,
            F.ordMux.weight i * ((Place.inf w).weight * Real.log ‖w.embedding (F.ordMux.win i).d‖)) =
          ∑ i : D, F.ordMux.weight i * (𝔼 σ : K →+* ℂ, Real.log ‖σ (F.ordMux.win i).d‖) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, hexp_d i]
      rw [hswap, hinf_sum]
      dsimp only [sumR]
      ring
    exact (add_le_add hpart1 hpart2).trans_eq (map_add _ _ _).symm
  have hreal := Asymptotic.const_le.mp hall_asymp
  dsimp only [C_err_tot]
  linarith only [hreal]

end PropA1

end CombinedTrials

end CascadePF

/-! ## Section 3 · Simplex Dilation and Tail Removal (`cor:A5`, `spectral-main.tex` §5.6) -/

section MatrixRule

open scoped ComplexOrder

/-! ### Part 3.1 · `NodeData` Scaling, 1-D Zero Padding, and Block Direct Sums -/

section NodeDataOps

/-- Scale a `NodeData m` by a positive scalar `a > 0`:
`G ↦ a G`, `K ↦ a K`, `U ↦ a^{-1/2} U`, `L ↦ a^{1/2} L`, keeping `μ` fixed. -/
def NodeData.scale {m : ℕ} (N : NodeData m) (a : ℝ) (ha : 0 < a) : NodeData m where
  G := (a : ℂ) • N.G
  K := (a : ℂ) • N.K
  U := ((Real.sqrt a)⁻¹ : ℂ) • N.U
  L := (Real.sqrt a : ℂ) • N.L
  μ := N.μ
  hG := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        N.hG.isHermitian.eq]
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (Complex.zero_lt_real.mpr ha) (N.hG.dotProduct_mulVec_pos hx)
  hKsym := by rw [Matrix.transpose_smul, N.hKsym]
  hSchur := by
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hmc : matConj ((a : ℂ) • N.G) = (a : ℂ) • matConj N.G := by
      ext i j; simp [matConj_apply]
    have hinv : ((a : ℂ) • matConj N.G)⁻¹ = (a : ℂ)⁻¹ • (matConj N.G)⁻¹ := by
      have hu : IsUnit (matConj N.G).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_matConj_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
            (isUnit_iff_ne_zero.mpr N.hG.det_pos.ne')))
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha_c, one_smul,
        Matrix.mul_nonsing_inv _ hu]
    have hsch : (a : ℂ) • N.G - ((a : ℂ) • N.K)ᴴ * (matConj ((a : ℂ) • N.G))⁻¹ * ((a : ℂ) • N.K) =
        (a : ℂ) • (N.G - N.Kᴴ * (matConj N.G)⁻¹ * N.K) := by
      rw [hmc, hinv, Matrix.conjTranspose_smul]
      simp only [Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_sub]
      congr 2
      have : (a : ℂ) * (a : ℂ)⁻¹ * (a : ℂ) = (a : ℂ) := by field_simp [ha_c]
      rw [← mul_assoc, this]
    rw [hsch, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        N.hSchur.isHermitian.eq]
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (Complex.zero_lt_real.mpr ha) (N.hSchur.dotProduct_mulVec_pos hx)
  hU := by
    have hsq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsc : ((Real.sqrt a)⁻¹ : ℂ) * ((a : ℂ) * ((Real.sqrt a)⁻¹ : ℂ)) = 1 := by
      have : ((Real.sqrt a : ℝ) : ℂ) ^ 2 = (a : ℂ) := by exact_mod_cast Real.sq_sqrt ha.le
      have hsq_c : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq
      rw [← this]; field_simp [hsq_c]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [hsc, one_smul, N.hU]
  hL := by
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hmc : matConj ((a : ℂ) • N.G) = (a : ℂ) • matConj N.G := by
      ext i j; simp [matConj_apply]
    have hinv : ((a : ℂ) • matConj N.G)⁻¹ = (a : ℂ)⁻¹ • (matConj N.G)⁻¹ := by
      have hu : IsUnit (matConj N.G).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_matConj_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
            (isUnit_iff_ne_zero.mpr N.hG.det_pos.ne')))
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha_c, one_smul,
        Matrix.mul_nonsing_inv _ hu]
    have hsch : (a : ℂ) • N.G - ((a : ℂ) • N.K)ᴴ * (matConj ((a : ℂ) • N.G))⁻¹ * ((a : ℂ) • N.K) =
        (a : ℂ) • (N.G - N.Kᴴ * (matConj N.G)⁻¹ * N.K) := by
      rw [hmc, hinv, Matrix.conjTranspose_smul]
      simp only [Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_sub]
      congr 2
      have : (a : ℂ) * (a : ℂ)⁻¹ * (a : ℂ) = (a : ℂ) := by field_simp [ha_c]
      rw [← mul_assoc, this]
    rw [hsch, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, N.hL]
    simp only [Complex.star_def, Complex.conj_ofReal]
    congr 1
    exact_mod_cast Real.mul_self_sqrt ha.le

lemma NodeData.scale_energy {m : ℕ} (N : NodeData m) {a : ℝ} (ha : 0 < a) (z : Fin m → ℂ) :
    (N.scale a ha).energy z = a * N.energy z := by
  simp only [NodeData.energy, NodeData.scale, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

lemma NodeData.scale_trace_re {m : ℕ} (N : NodeData m) {a : ℝ} (ha : 0 < a) :
    (N.scale a ha).G.trace.re = a * N.G.trace.re := by
  simp [NodeData.scale, Matrix.trace_smul]

/-- One-dimensional `NodeData 1` for a zero-signal padding window with `G = d > 0`, `K = 0`,
`U = d^{-1/2}`, `L = d^{1/2}`, `μ = 0`. -/
def NodeData.oneDim (d : ℝ) (hd : 0 < d) : NodeData 1 where
  G := Matrix.of fun _ _ => (d : ℂ)
  K := 0
  U := Matrix.of fun _ _ => ((Real.sqrt d)⁻¹ : ℂ)
  L := Matrix.of fun _ _ => (Real.sqrt d : ℂ)
  μ := 0
  hG := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; simp [Matrix.conjTranspose_apply]
    · have h0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
      have hre : star x ⬝ᵥ (Matrix.of fun _ _ => (d : ℂ)) *ᵥ x =
          ((d * Complex.normSq (x 0) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Pi.star_apply, Matrix.of_apply, Complex.ofReal_mul]
        rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj]
      rw [hre]
      exact Complex.zero_lt_real.mpr (mul_pos hd (Complex.normSq_pos.mpr h0))
  hKsym := by simp
  hSchur := by
    simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, sub_zero]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; simp [Matrix.conjTranspose_apply]
    · have h0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
      have hre : star x ⬝ᵥ (Matrix.of fun _ _ => (d : ℂ)) *ᵥ x =
          ((d * Complex.normSq (x 0) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Pi.star_apply, Matrix.of_apply, Complex.ofReal_mul]
        rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj]
      rw [hre]
      exact Complex.zero_lt_real.mpr (mul_pos hd (Complex.normSq_pos.mpr h0))
  hU := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.star_def,
      map_inv₀, Complex.conj_ofReal]
    have hsq : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    have hsq_c : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq
    have h2 : ((Real.sqrt d : ℝ) : ℂ) ^ 2 = (d : ℂ) := by exact_mod_cast Real.sq_sqrt hd.le
    rw [← h2]; field_simp [hsq_c]
  hL := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.conjTranspose_zero,
      Matrix.zero_mul, sub_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast Real.mul_self_sqrt hd.le

lemma NodeData.oneDim_energy_zero (d : ℝ) (hd : 0 < d) :
    (NodeData.oneDim d hd).energy 0 = 0 := by
  simp [NodeData.energy]

lemma NodeData.oneDim_trace_re (d : ℝ) (hd : 0 < d) :
    (NodeData.oneDim d hd).G.trace.re = d := by
  simp [NodeData.oneDim, Matrix.trace]

/-- Block-diagonal matrix on `Fin m'` assembled from square complex blocks `M α` along a partition
equivalence `e : (Σ α : ι, Fin (d α)) ≃ Fin m'`. -/
def directSumMat {ι : Type*} {d : ι → ℕ} {m' : ℕ}
    (e : (Σ α : ι, Fin (d α)) ≃ Fin m')
    (M : ∀ α : ι, Matrix (Fin (d α)) (Fin (d α)) ℂ) : Matrix (Fin m') (Fin m') ℂ :=
  Matrix.of fun r s =>
    let a := e.symm r
    let b := e.symm s
    if h : a.1 = b.1 then M a.1 a.2 (h ▸ b.2) else 0

section DirectSumMatLemmas
variable {ι : Type*} {d : ι → ℕ} {m' : ℕ}
variable (e : (Σ α : ι, Fin (d α)) ≃ Fin m')

private lemma directSumMat_apply_aux (M : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ)
    {a b : Σ α : ι, Fin (d α)} {α : ι} {i j : Fin (d α)} (ha : a = ⟨α, i⟩) (hb : b = ⟨α, j⟩) :
    (if h : a.1 = b.1 then M a.1 a.2 (h ▸ b.2) else 0) = M α i j := by
  subst ha; subst hb; simp

lemma directSumMat_apply_eq (M : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ)
    (α : ι) (i j : Fin (d α)) :
    directSumMat e M (e ⟨α, i⟩) (e ⟨α, j⟩) = M α i j :=
  directSumMat_apply_aux M (e.symm_apply_apply ⟨α, i⟩) (e.symm_apply_apply ⟨α, j⟩)

lemma directSumMat_apply_ne (M : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ)
    {α β : ι} (h : α ≠ β) (i : Fin (d α)) (j : Fin (d β)) :
    directSumMat e M (e ⟨α, i⟩) (e ⟨β, j⟩) = 0 := by
  dsimp only [directSumMat, Matrix.of_apply]
  simp only [Equiv.symm_apply_apply, h, ↓reduceDIte]

lemma directSumMat_transpose (M : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ) :
    (directSumMat e M)ᵀ = directSumMat e (fun α => (M α)ᵀ) := by
  ext r s
  obtain ⟨⟨α, i⟩, rfl⟩ := e.surjective r
  obtain ⟨⟨β, j⟩, rfl⟩ := e.surjective s
  rw [Matrix.transpose_apply]
  by_cases h : α = β
  · subst h; rw [directSumMat_apply_eq, directSumMat_apply_eq, Matrix.transpose_apply]
  · rw [directSumMat_apply_ne e _ (Ne.symm h), directSumMat_apply_ne e _ h]

lemma directSumMat_conjTranspose (M : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ) :
    (directSumMat e M)ᴴ = directSumMat e (fun α => (M α)ᴴ) := by
  ext r s
  obtain ⟨⟨α, i⟩, rfl⟩ := e.surjective r
  obtain ⟨⟨β, j⟩, rfl⟩ := e.surjective s
  rw [Matrix.conjTranspose_apply]
  by_cases h : α = β
  · subst h; rw [directSumMat_apply_eq, directSumMat_apply_eq, Matrix.conjTranspose_apply]
  · rw [directSumMat_apply_ne e _ (Ne.symm h), directSumMat_apply_ne e _ h, star_zero]

lemma directSumMat_matConj (M : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ) :
    matConj (directSumMat e M) = directSumMat e (fun α => matConj (M α)) := by
  ext r s
  obtain ⟨⟨α, i⟩, rfl⟩ := e.surjective r
  obtain ⟨⟨β, j⟩, rfl⟩ := e.surjective s
  rw [matConj_apply]
  by_cases h : α = β
  · subst h; rw [directSumMat_apply_eq, directSumMat_apply_eq, matConj_apply]
  · rw [directSumMat_apply_ne e _ h, directSumMat_apply_ne e _ h, star_zero]

lemma directSumMat_sub (M N : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ) :
    directSumMat e M - directSumMat e N = directSumMat e (fun α => M α - N α) := by
  ext r s
  obtain ⟨⟨α, i⟩, rfl⟩ := e.surjective r
  obtain ⟨⟨β, j⟩, rfl⟩ := e.surjective s
  rw [Matrix.sub_apply]
  by_cases h : α = β
  · subst h; rw [directSumMat_apply_eq, directSumMat_apply_eq, directSumMat_apply_eq, Matrix.sub_apply]
  · rw [directSumMat_apply_ne e _ h, directSumMat_apply_ne e _ h, directSumMat_apply_ne e _ h, sub_zero]

lemma directSumMat_one :
    directSumMat e (fun α => (1 : Matrix (Fin (d α)) (Fin (d α)) ℂ)) = 1 := by
  ext r s
  obtain ⟨⟨α, i⟩, rfl⟩ := e.surjective r
  obtain ⟨⟨β, j⟩, rfl⟩ := e.surjective s
  by_cases h : α = β
  · subst h
    rw [directSumMat_apply_eq]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e ⟨α, i⟩ ≠ e ⟨α, j⟩ := fun heq => hij (by simpa using e.injective heq)
      simp [hij, hne]
  · have hne : e ⟨α, i⟩ ≠ e ⟨β, j⟩ := fun heq => h (congrArg Sigma.fst (e.injective heq))
    rw [directSumMat_apply_ne e _ h]
    simp [hne]

variable [Fintype ι]

lemma directSumMat_mul (M N : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ) :
    directSumMat e M * directSumMat e N = directSumMat e (fun α => M α * N α) := by
  ext r s
  obtain ⟨⟨α, i⟩, rfl⟩ := e.surjective r
  obtain ⟨⟨β, j⟩, rfl⟩ := e.surjective s
  rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sigma]
  by_cases h : α = β
  · subst h
    rw [directSumMat_apply_eq, Finset.sum_eq_single α]
    · simp only [directSumMat_apply_eq, Matrix.mul_apply]
    · intro γ _ hne
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [directSumMat_apply_ne e M (Ne.symm hne), zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ α)).elim
  · rw [directSumMat_apply_ne e _ h]
    refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hαγ : α = γ
    · subst hαγ; rw [directSumMat_apply_ne e N h, mul_zero]
    · rw [directSumMat_apply_ne e M hαγ, zero_mul]

lemma directSumMat_inv (M : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ)
    (hdet : ∀ α, IsUnit (M α).det) :
    (directSumMat e M)⁻¹ = directSumMat e (fun α => (M α)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [directSumMat_mul]
  have h1 : (fun α => M α * (M α)⁻¹) = fun α => (1 : Matrix (Fin (d α)) (Fin (d α)) ℂ) :=
    funext fun α => Matrix.mul_nonsing_inv (M α) (hdet α)
  rw [h1, directSumMat_one]

lemma directSumMat_mulVec (M : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ)
    (v : Fin m' → ℂ) (α : ι) (i : Fin (d α)) :
    (directSumMat e M *ᵥ v) (e ⟨α, i⟩) = (M α *ᵥ fun k => v (e ⟨α, k⟩)) i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_sigma, Finset.sum_eq_single α]
  · simp only [directSumMat_apply_eq]
  · intro β _ hne
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [directSumMat_apply_ne e M (Ne.symm hne), zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ α)).elim

lemma directSumMat_dotProduct_mulVec (M : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ)
    (u v : Fin m' → ℂ) :
    u ⬝ᵥ (directSumMat e M *ᵥ v) =
      ∑ α : ι, (fun i => u (e ⟨α, i⟩)) ⬝ᵥ (M α *ᵥ fun i => v (e ⟨α, i⟩)) := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
  rw [directSumMat_mulVec]

lemma directSumMat_posDef (M : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ)
    (hM : ∀ α, (M α).PosDef) :
    (directSumMat e M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, directSumMat_conjTranspose]
    congr 1; funext α; exact (hM α).isHermitian.eq
  · rw [directSumMat_dotProduct_mulVec]
    have hnn (α : ι) :
        0 ≤ (fun i => star x (e ⟨α, i⟩)) ⬝ᵥ (M α *ᵥ fun i => x (e ⟨α, i⟩)) := by
      let vα : Fin (d α) → ℂ := fun i => x (e ⟨α, i⟩)
      by_cases hv : vα = 0
      · have hs : (fun i => star x (e ⟨α, i⟩)) = star vα := rfl
        rw [hs, hv]; simp
      · exact ((hM α).dotProduct_mulVec_pos hv).le
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin m', x r₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    let α₀ := (e.symm r₀).1
    let i₀ := (e.symm r₀).2
    have hv₀ : (fun i => x (e ⟨α₀, i⟩)) ≠ 0 := fun h0 => by
      have h := congrFun h0 i₀
      have heq : e ⟨α₀, i₀⟩ = r₀ := e.apply_symm_apply r₀
      rw [heq] at h; exact hr₀ h
    have hpos₀ : 0 < (fun i => star x (e ⟨α₀, i⟩)) ⬝ᵥ (M α₀ *ᵥ fun i => x (e ⟨α₀, i⟩)) :=
      (hM α₀).dotProduct_mulVec_pos hv₀
    exact lt_of_lt_of_le hpos₀ (Finset.single_le_sum (fun α _ => hnn α) (Finset.mem_univ α₀))

lemma directSumMat_trace (M : ∀ α, Matrix (Fin (d α)) (Fin (d α)) ℂ) :
    (directSumMat e M).trace = ∑ α : ι, (M α).trace := by
  simp only [Matrix.trace, Matrix.diag]
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
  exact directSumMat_apply_eq e M α i i

/-- Block direct sum of `NodeData` along a partition equivalence `e : (Σ α : ι, Fin (d α)) ≃ Fin m'`. -/
def NodeData.blockSum (nd : ∀ α : ι, NodeData (d α)) : NodeData m' where
  G := directSumMat e (fun α => (nd α).G)
  K := directSumMat e (fun α => (nd α).K)
  U := directSumMat e (fun α => (nd α).U)
  L := directSumMat e (fun α => (nd α).L)
  μ r := (nd (e.symm r).1).μ (e.symm r).2
  hG := directSumMat_posDef e _ (fun α => (nd α).hG)
  hKsym := by
    rw [directSumMat_transpose]; congr 1; funext α; exact (nd α).hKsym
  hSchur := by
    have hdet : ∀ α, IsUnit (matConj (nd α).G).det := fun α =>
      (Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_matConj_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
          (isUnit_iff_ne_zero.mpr (nd α).hG.det_pos.ne')))
    rw [directSumMat_conjTranspose, directSumMat_matConj, directSumMat_inv e _ hdet,
      directSumMat_mul, directSumMat_mul, directSumMat_sub]
    exact directSumMat_posDef e _ (fun α => (nd α).hSchur)
  hU := by
    rw [directSumMat_conjTranspose, directSumMat_mul, directSumMat_mul]
    have h1 : (fun α => (nd α).Uᴴ * (nd α).G * (nd α).U) =
        fun α => (1 : Matrix (Fin (d α)) (Fin (d α)) ℂ) := funext fun α => (nd α).hU
    rw [h1, directSumMat_one]
  hL := by
    have hdet : ∀ α, IsUnit (matConj (nd α).G).det := fun α =>
      (Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_matConj_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
          (isUnit_iff_ne_zero.mpr (nd α).hG.det_pos.ne')))
    rw [directSumMat_conjTranspose, directSumMat_mul, directSumMat_conjTranspose,
      directSumMat_matConj, directSumMat_inv e _ hdet, directSumMat_mul, directSumMat_mul,
      directSumMat_sub]
    congr 1; funext α; exact (nd α).hL

lemma NodeData.blockSum_energy (nd : ∀ α : ι, NodeData (d α)) (z : Fin m' → ℂ) :
    (NodeData.blockSum e nd).energy z =
      ∑ α : ι, (nd α).energy (fun i => z (e ⟨α, i⟩)) := by
  simp only [NodeData.energy, NodeData.blockSum, directSumMat_dotProduct_mulVec,
    Complex.re_sum, Finset.sum_sub_distrib]
  rfl

lemma NodeData.blockSum_trace_re (nd : ∀ α : ι, NodeData (d α)) :
    (NodeData.blockSum e nd).G.trace.re = ∑ α : ι, (nd α).G.trace.re := by
  simp [NodeData.blockSum, directSumMat_trace, Complex.re_sum]

lemma NodeData.blockSum_mu (nd : ∀ α : ι, NodeData (d α)) (α : ι) (i : Fin (d α)) :
    (NodeData.blockSum e nd).μ (e ⟨α, i⟩) = (nd α).μ i := by
  have aux : ∀ (p : Σ α : ι, Fin (d α)), p = ⟨α, i⟩ → (nd p.1).μ p.2 = (nd α).μ i := by
    rintro _ rfl; rfl
  exact aux _ (e.symm_apply_apply ⟨α, i⟩)

end DirectSumMatLemmas

end NodeDataOps

/-! ### Part 3.2 · Product Expectation and Band-Endpoint Continuity -/

section BandContinuityAndExpect

/-- Uniform expectation on a product `ι' → X` of a function depending only on coordinate `c₀`
equals the uniform expectation on `X`. -/
lemma expect_pi_coord {ι' X : Type*} [Fintype ι'] [Fintype X] [Nonempty X]
    {instPi : Fintype (ι' → X)} (c₀ : ι') (f : X → ℝ) :
    (@Finset.expect (ι' → X) ℝ _ _ (@Finset.univ (ι' → X) instPi) (fun z => f (z c₀))) =
      𝔼 a : X, f a := by
  classical
  have hsub : instPi = Pi.instFintype := Subsingleton.elim _ _
  subst hsub
  let e : (ι' → X) ≃ X × ({j : ι' // j ≠ c₀} → X) := Equiv.piSplitAt c₀ (fun _ => X)
  have h1 : (𝔼 z : ι' → X, f (z c₀)) = 𝔼 p : X × ({j : ι' // j ≠ c₀} → X), f p.1 := by
    refine Fintype.expect_equiv e _ _ fun z => ?_
    simp [e, Equiv.piSplitAt]
  rw [h1, ← Finset.univ_product_univ, Finset.expect_product]
  simp

/-- Capacity-defect bound between two bands `D, E` for a zero-slope (`d = 1`) window:
moving endpoints changes the reading by at most `cut.J.mass * max h 0 * (|log D.lo - log E.lo| + |log D.hi - log E.hi|)`. -/
lemma win_read_ub_band [Profiles] {K X : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] {A : Env X} {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) [L.WindowLaws] (w : Win K A) (D E : Band) (h : ℝ) :
    (w.read L D h 0).UB (w.read L E h 0)
      (Asymptotic.const L.U
        (w.cut.J.mass * max h 0 * (|Real.log D.lo - Real.log E.lo| + |Real.log D.hi - Real.log E.hi|))) := by
  refine (Probe.read_ub w.glob_typed _ _).weaken ?_
  let f := D.lid 0 h 0
  let g := E.lid 0 h 0
  have hf : Window 0 f := D.window_lid ..
  have hg : Window 0 g := E.window_lid ..
  have hi : MeasureTheory.Integrable (fun r => max (f r - g r) 0) logHaar := by
    have hf' : MeasureTheory.Integrable f logHaar := by simpa using hf.logIntegrable
    have hg' : MeasureTheory.Integrable g logHaar := by simpa using hg.logIntegrable
    exact (hf'.sub hg').sup (MeasureTheory.integrable_zero ..)
  rw [L.view_defect hf.toRadial hg.toRadial hi, Shape.card_id, Nat.cast_one, one_mul,
    Asymptotic.const_le]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
  let M : ℝ := max h 0
  have hM_nn : 0 ≤ M := le_max_right h 0
  let I_lo : Set ℝ := Set.Ico D.lo (max D.lo E.lo)
  let I_hi : Set ℝ := Set.Ico (min D.hi E.hi) D.hi
  have hI_lo_meas : MeasurableSet I_lo := measurableSet_Ico
  have hI_hi_meas : MeasurableSet I_hi := measurableSet_Ico
  have hI_lo_fin : logHaar I_lo ≠ ⊤ := by
    rw [logHaar_Ico D.pos (D.pos.trans_le (le_max_left _ _))]; exact ENNReal.ofReal_ne_top
  have hI_hi_fin : logHaar I_hi ≠ ⊤ := by
    rw [logHaar_Ico (lt_min D.hi_pos E.hi_pos) D.hi_pos]; exact ENNReal.ofReal_ne_top
  have hdom_int : MeasureTheory.Integrable
      (fun r => I_lo.indicator (fun _ => M) r + I_hi.indicator (fun _ => M) r) logHaar :=
    (MeasureTheory.integrable_indicator_iff hI_lo_meas |>.mpr
      (MeasureTheory.integrableOn_const hI_lo_fin)).add
    (MeasureTheory.integrable_indicator_iff hI_hi_meas |>.mpr
      (MeasureTheory.integrableOn_const hI_hi_fin))
  have hpt : ∀ r : ℝ, max (f r - g r) 0 ≤
      I_lo.indicator (fun _ => M) r + I_hi.indicator (fun _ => M) r := fun r => by
    have hnn_rhs : 0 ≤ I_lo.indicator (fun _ => M) r + I_hi.indicator (fun _ => M) r :=
      add_nonneg (Set.indicator_nonneg (fun _ _ => hM_nn) _)
        (Set.indicator_nonneg (fun _ _ => hM_nn) _)
    by_cases hrD : r ∈ D
    · by_cases hrE : r ∈ E
      · have hfe : f r = g r := by
          simp [f, g, Band.lid_of_mem _ _ _ _ hrD, Band.lid_of_mem _ _ _ _ hrE]
        rw [hfe, sub_self, max_self]; exact hnn_rhs
      · have hval : max (f r - g r) 0 = M := by
          simp only [f, g, Band.lid_of_mem _ _ _ _ hrD, Band.lid_of_notMem _ _ _ _ hrE,
            zero_div, add_zero, sub_zero, M]
          rw [max_comm 0 h, max_eq_left (le_max_right h 0)]
        rw [hval]
        simp only [Band.mem_iff] at hrD hrE
        push Not at hrE
        by_cases hlt : r < E.lo
        · have hmem : r ∈ I_lo := ⟨hrD.1, hlt.trans_le (le_max_right _ _)⟩
          rw [Set.indicator_of_mem hmem]
          exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => hM_nn) _)
        · have hge : E.hi ≤ r := hrE (not_lt.mp hlt)
          have hmem : r ∈ I_hi := ⟨(min_le_right _ _).trans hge, hrD.2⟩
          rw [Set.indicator_of_mem hmem]
          exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => hM_nn) _)
    · have hval : f r - g r ≤ 0 := by
        simp only [f, g, Band.lid_of_notMem _ _ _ _ hrD, zero_sub, neg_nonpos]
        by_cases hrE : r ∈ E
        · rw [Band.lid_of_mem _ _ _ _ hrE]; exact le_max_left _ _
        · rw [Band.lid_of_notMem _ _ _ _ hrE]
      rw [max_eq_right hval]; exact hnn_rhs
  have hint_le := MeasureTheory.integral_mono hi hdom_int hpt
  rw [MeasureTheory.integral_add
      (MeasureTheory.integrable_indicator_iff hI_lo_meas |>.mpr (MeasureTheory.integrableOn_const hI_lo_fin))
      (MeasureTheory.integrable_indicator_iff hI_hi_meas |>.mpr (MeasureTheory.integrableOn_const hI_hi_fin)),
    MeasureTheory.integral_indicator_const _ hI_lo_meas,
    MeasureTheory.integral_indicator_const _ hI_hi_meas,
    smul_eq_mul, smul_eq_mul] at hint_le
  have hlo_eq : logHaar.real I_lo ≤ |Real.log D.lo - Real.log E.lo| := by
    rw [logHaar_real_Ico D.pos (le_max_left _ _)]
    rcases le_total D.lo E.lo with hle | hle
    · rw [max_eq_right hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log D.pos hle))]
    · rw [max_eq_left hle, sub_self]; exact abs_nonneg _
  have hhi_eq : logHaar.real I_hi ≤ |Real.log D.hi - Real.log E.hi| := by
    rw [logHaar_real_Ico (lt_min D.hi_pos E.hi_pos) (min_le_left _ _)]
    rcases le_total D.hi E.hi with hle | hle
    · rw [min_eq_left hle, sub_self]; exact abs_nonneg _
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log E.hi_pos hle))]
  refine hint_le.trans ?_
  rw [← add_mul, mul_comm _ M]
  exact mul_le_mul_of_nonneg_left (add_le_add hlo_eq hhi_eq) hM_nn

/-- Lipschitz bound in log-band endpoints for any `TestPrice` at `(v, κ)`. -/
lemma testPrice_abs_sub_band_sum_le [Profiles] {K X ι : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] [Fintype ι] {A : Env X} {v : FinPlace K} {κ : ℝ}
    {b : TestPrice K} (hb : b.At v κ) (T₀ : Test K A)
    (w : ι → Win K A) (hw : ∀ i, (w i).d = 1) (D E : ι → Band) (h : ι → ℝ) :
    |b.cost (T₀ + ∑ i : ι, Test.win (w i) (D i) (h i)) -
        b.cost (T₀ + ∑ i : ι, Test.win (w i) (E i) (h i))| ≤
      ∑ i : ι, (w i).cut.J.mass * max (h i) 0 *
        (|Real.log (D i).lo - Real.log (E i).lo| + |Real.log (D i).hi - Real.log (E i).hi|) := by
  have hone : ∀ (B₁ B₂ : ι → Band),
      b.cost (T₀ + ∑ i : ι, Test.win (w i) (B₁ i) (h i)) ≤
        b.cost (T₀ + ∑ i : ι, Test.win (w i) (B₂ i) (h i)) +
          ∑ i : ι, (w i).cut.J.mass * max (h i) 0 *
            (|Real.log (B₁ i).lo - Real.log (B₂ i).lo| + |Real.log (B₁ i).hi - Real.log (B₂ i).hi|) := by
    intro B₁ B₂
    refine hb.cost_le_of_ub fun L => ?_
    simp only [Test.read_add, Test.read_sum, Test.read_win]
    rw [map_sum]
    refine (Read.ub_finset_sup (d := Finset.univ) fun i _ => ?_).sup_left (T₀.read L)
    rw [Win.slope_one (hw i)]
    exact win_read_ub_band L (w i) (B₁ i) (B₂ i) (h i)
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (hone D E), sub_le_iff_le_add'.mpr ((hone E D).trans_eq ?_)⟩
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_sub_comm (Real.log (E i).lo), abs_sub_comm (Real.log (E i).hi)]

end BandContinuityAndExpect

/-! ### Part 3.3 · Matrix Rule (`cor:A5`, `spectral-main.tex` §5.6) -/

section CorA5

variable {K : Type} [Field K] [NumberField K]

/-- A single block of constant-top windows sharing one full type sector for Corollary A.5. -/
structure MatrixBlock (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X) where
  m : ℕ
  hm : 0 < m
  sec : Sector
  sig : Fin m → X → 𝓞 K
  typed : ∀ i, A.Typed sec (sig i)
  l : Fin m → ℝ
  u : Fin m → ℝ
  hl_pos : ∀ i, 0 < l i
  hlu : ∀ i, l i < u i
  top : Fin m → ℝ

namespace MatrixBlock

variable {X : Type} {A : Env X} (B : MatrixBlock K A)

/-- Relative frequency band `[l_i, u_i]`. -/
def relBand (i : Fin B.m) : Band := ⟨B.l i, B.u i, B.hl_pos i, B.hlu i⟩

/-- Actual test contributed by block `B` at frequency scale `κ > 0`. -/
def test (κ : ℝ) (hk : 0 < κ) : Test K A :=
  ∑ i : Fin B.m, Test.win (Win.marker B.sec (B.sig i) (B.typed i)) ((B.relBand i).scale κ hk) (B.top i)

/-- Relative reciprocal left weight `p_i = 1 / l_i`. -/
def pVal (i : Fin B.m) : ℝ := (B.l i)⁻¹

/-- Relative reciprocal right weight `q_i = 1 / u_i`. -/
def qVal (i : Fin B.m) : ℝ := (B.u i)⁻¹

lemma pVal_pos (i : Fin B.m) : 0 < B.pVal i := inv_pos.mpr (B.hl_pos i)
lemma qVal_pos (i : Fin B.m) : 0 < B.qVal i := inv_pos.mpr ((B.hl_pos i).trans (B.hlu i))

/-- Local archimedean node cost (`eq:A-N`) at embedding `σ` for `NodeData B.m`. -/
def nodeCost [Fintype X] [Nonempty X] (σ : K →+* ℂ) (N : NodeData B.m) : ℝ :=
  let B_val : ℝ :=
    ((𝔼 x : X, N.energy ((fun i => σ ((B.sig i x : 𝓞 K) : K)) - N.μ)) + N.G.trace.re) / 2
  EdgePrices.node Real.eulerMascheroniConstant B_val B.pVal B.qVal
    (fun i => Real.log (N.L i i).re) (fun i => Real.log (N.U i i).re)

/-- Pull back a `MatrixBlock` along a local map `f : Y → X`. -/
def pull {Y : Type} {E : Env Y} {f : Y → X} (hf : E.Local A f) : MatrixBlock K E where
  m := B.m
  hm := B.hm
  sec := B.sec
  sig i y := B.sig i (f y)
  typed i := (B.typed i).comp hf
  l := B.l
  u := B.u
  hl_pos := B.hl_pos
  hlu := B.hlu
  top := B.top

lemma test_pull {Y : Type} {E : Env Y} {f : Y → X} (hf : E.Local A f) (κ : ℝ) (hk : 0 < κ) :
    (B.pull hf).test κ hk = (B.test κ hk).pull hf := by
  simp only [MatrixBlock.test, MatrixBlock.pull, Test.win, map_sum, Test.pull_run, Cmd.pull,
    Win.marker]
  refine Finset.sum_congr rfl fun i _ => rfl

end MatrixBlock

private lemma mean_bdd_const_mul {α : Type*} (c : ℝ) {f : α → ℝ} (hf : Mean.Bdd f) :
    Mean.Bdd (fun x => c * f x) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨|c| * M, fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg c)⟩

private lemma tapList_read_pull {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {E : Env Y} {f : Y → X} (hf : E.Local A f)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (t : TapList X) :
    (t.pull f).read L.series E = (t.read L.series A).comap (fun _ => f) := by
  induction t using TapList.induct with
  | zero => simp [Read.comap_bot (.of_forall fun _ => hf)]
  | ask g h =>
    simp only [TapList.pull_ask, TapList.read_ask, Read.comap_tap (.of_forall fun _ => hf)]
    rfl
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, TapList.read_add, h₁, h₂, Read.comap_sup (.of_forall fun _ => hf)]

private lemma read_comap_finset_sup {X Y ι' : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {E : Env Y} {f : Y → X} (hf : E.Local A f)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (s : Finset ι')
    (R : ι' → Read L.series (fun _ => A)) :
    (s.sup R).comap (B := fun _ => E) (fun _ => f) =
      s.sup (fun i => (R i).comap (B := fun _ => E) (fun _ => f)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact Read.comap_bot (.of_forall fun _ => hf)
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Read.comap_sup (.of_forall fun _ => hf), ih]

private lemma read_cost_cube [Cone.Costs] {X ι : Type} [Finite X] [Nonempty X] [Fintype ι] {A : Env X}
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (n : ℕ)
    (R : Simplex.Copies ι n → Read L.series (fun _ => A)) :
    (Finset.univ.sup fun cp : Simplex.Copies ι n =>
      (R cp).comap (B := fun _ => Simplex.cube A ι n) (fun _ z => z cp)).cost =
      ∑ cp : Simplex.Copies ι n, (R cp).cost :=
  ProbeCalculus.Internal.Read.cost_pi R

/-- A literal tap-only test `T_taps` admits a `TapList` matching `T_taps` and all its dilations. -/
private lemma exists_tapList_match_dilate {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (T_taps : Test K A) (hT : T_taps.Taps) (hlit : T_taps.Literal) :
    ∃ tap : TapList X,
      (∀ (v : FinPlace K) (κ : ℝ) (L : ScaledModel v κ) (s : ℝ) (hs : 0 < s),
        (testDilate s hs T_taps).read L = (tap.scale s⁻¹).read L.series A) := by
  obtain ⟨D, _, P, hm, hmd⟩ := exists_match_dilate T_taps hlit
  have hD : IsEmpty D := ⟨fun i => hm.win _ hT i⟩
  have hdisc0 : ∀ t : Test K A, t.discount 0 = t := fun t => by
    induction t using Test.induct <;> simp_all
  refine ⟨P.tap (), fun v κ L s hs => ?_⟩
  have hread := (hmd hs).read L 1 0
  have hwin : ((P.scale s⁻¹ s hs).windows 1 0) = 0 := by
    unfold Mux.windows
    exact Finset.sum_eq_zero fun i _ => hD.elim i
  simp only [hdisc0, Test.scale_one, hwin, Test.read_zero, sup_bot_eq,
    Mux.tap_scale] at hread
  rw [hread]
  have h1 : ((P.tap ()).scale s⁻¹).scale 1 = (P.tap ()).scale s⁻¹ := by
    induction (P.tap ()) using TapList.induct with
    | zero => simp
    | ask f h => simp
    | add a b ha hb => simp [ha, hb]
  rw [h1]

omit [NumberField K] in
/-- Helper: adding any finite sum of `Test.win` commands preserves `Test.Literal`. -/
private lemma literal_add_wins {X ι : Type} [Fintype ι] {A : Env X}
    {t : Test K A} (ht : t.Literal) (w : ι → Win K A) (D : ι → Band) (h : ι → ℝ) :
    (t + ∑ i : ι, Test.win (w i) (D i) (h i)).Literal := by
  intro a d hm
  rw [Multiset.mem_add] at hm
  rcases hm with hm | hm
  · exact ht a d hm
  · exfalso
    have hsum : ∑ i : ι, Test.win (w i) (D i) (h i) =
        (Finset.univ.val).map (fun i => (Cmd.win (w i) (D i), h i)) := by
      classical
      clear ht hm
      change (∑ i ∈ (Finset.univ : Finset ι), ({(Cmd.win (w i) (D i), h i)} : Test K A)) = _
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, ih]
        simp [hj]
    rw [hsum, Multiset.mem_map] at hm
    obtain ⟨i, _, hi⟩ := hm
    cases hi

/-- Mode R slope bound on a scaled band: `(h / d) + (κ * V) / r ≤ (h + max (κ * V / B.lo) (κ * V / B.hi)) / d`
for every `r ∈ B.scale d`. -/
private lemma modeR_top_shift_le {B : Band} {d κ V h r : ℝ} (hd : 0 < d) (hr : r ∈ B.scale d hd) :
    h / d + (κ * V) / r ≤ (h + max (κ * V / B.lo) (κ * V / B.hi)) / d := by
  rw [add_div]
  refine add_le_add le_rfl ?_
  have hlo : d * B.lo ≤ r := hr.1
  have hhi : r ≤ d * B.hi := hr.2.le
  have hr_pos : 0 < r := (mul_pos hd B.pos).trans_le hlo
  rcases le_total 0 (κ * V) with hnn | hnp
  · refine (div_le_div_of_nonneg_left hnn (mul_pos hd B.pos) hlo).trans ?_
    rw [mul_comm d B.lo, ← div_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hd.le
  · have h1 : (κ * V) / r ≤ (κ * V) / (d * B.hi) := by
      have hneg := div_le_div_of_nonneg_left (neg_nonneg.mpr hnp) hr_pos hhi
      simp only [neg_div] at hneg; linarith
    refine h1.trans ?_
    rw [mul_comm d B.hi, ← div_div]
    exact div_le_div_of_nonneg_right (le_max_right _ _) hd.le

set_option maxHeartbeats 600000 in
/-- **Corollary A.5 (`cor:A5`), empty-block case** (literal `T_taps` + Mode R windows only). -/
private lemma cor_A5_empty_blocks [IsTotallyComplex K] [IsGalois ℚ K]
    (J_sys : JointSystem K) {X ιR : Type} [Fintype X] [Nonempty X] [Fintype ιR] {A : Env X}
    (T_taps : Test K A) (hT_taps : T_taps.Taps) (hT_lit : T_taps.Literal)
    (wR : ιR → Win K A) (DR : ιR → Band) (hR V_bd : ιR → ℝ)
    (hV_bd : ∀ (σ : K →+* ℂ) (i : ιR) (a : X),
      ‖σ (((wR i).x a : K) / ((wR i).d : K))‖ ≤ Real.exp (V_bd i))
    (V : Finset (FinPlace K))
    (hcov : ∀ (i : ιR) (v : FinPlace K), v ∉ V → v.abv (wR i).d = 1)
    {κ : ℝ} (hk : 0 < κ) :
    let T_R := ∑ i : ιR, Test.win (wR i) (DR i) (hR i)
    let T_R_mod := ∑ i : ιR, Test.win (wR i) (DR i)
      (hR i + max (κ * V_bd i / (DR i).lo) (κ * V_bd i / (DR i).hi))
    let T := T_taps + T_R
    let T_mod := T_taps + T_R_mod
    ∑ v ∈ V, v.place.weight * (J_sys.sys.C.cost T - (J_sys.sys.W v κ).cost T) ≤
      (J_sys.sys.C.cost T_mod - J_sys.sys.C.cost T) +
      κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo) := by
  have : Cone.Costs := Cone.costs
  have : Bose := bose
  have : Profiles := canonicalProfiles
  intro T_R T_R_mod T T_mod
  obtain ⟨tap, htap⟩ := exists_tapList_match_dilate T_taps hT_taps hT_lit
  have hlit_T : T.Literal := literal_add_wins hT_lit wR DR hR
  have hlit_Tmod : T_mod.Literal := literal_add_wins hT_lit wR DR _
  let Z := J_sys.zoom
  let v₀ := J_sys.v₀
  have hwp : Z.WindowProtocol := J_sys.windowProtocol
  -- Express both sides as `invFactorMean` over `g : Factor`.
  have hC_T : J_sys.sys.C.cost T =
      invFactorMean (fun g => (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T) :=
    J_sys.C_cost_eq T
  have hC_Tmod : J_sys.sys.C.cost T_mod =
      invFactorMean (fun g => (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T_mod) :=
    J_sys.C_cost_eq T_mod
  have hW_T (v : FinPlace K) : (J_sys.sys.W v κ).cost T =
      invFactorMean (fun g => (Pool.thermal Z v hk (factorInv' g)).cost T) :=
    J_sys.W_cost_eq v hk T
  have hbdd_C (t : Test K A) : Mean.Bdd (fun g : Factor => (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost t) := by
    obtain ⟨M, hM⟩ := TestPrice.cost_bdd (fun g : Factor => (Pool.frozen Z v₀ g).testPrice_at) t
    exact ⟨M, fun g => hM (factorInv' g)⟩
  have hbdd_W (v : FinPlace K) (t : Test K A) :
      Mean.Bdd (fun g : Factor => (Pool.thermal Z v hk (factorInv' g)).cost t) := by
    obtain ⟨M, hM⟩ := TestPrice.cost_bdd (Pool.thermal_at Z v hk) t
    exact ⟨M, fun g => hM (factorInv' g)⟩
  rw [hC_T, hC_Tmod]
  simp_rw [hW_T]
  -- Pointwise bound for every `g : Factor` via `prop_A1_cascade_pf` with `ιC = Empty`.
  have hpt (g : Factor) :
      ∑ v ∈ V, v.place.weight *
        ((Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T -
          (Pool.thermal Z v hk (factorInv' g)).cost T) ≤
      ((Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T_mod -
        (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T) +
      κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo) := by
    let P_g : Mux K A Unit ιR 1 :=
      Mux.solo (tap.scale g.val⁻¹) wR (fun i => (DR i).scale g.val g.property) (fun i => hR i / g.val)
    let F_g : CascadeFamily K A Unit ιR 1 Empty :=
      { ordMux := P_g, casc := Empty.elim, page_off := fun c => Empty.elim c }
    have hpf := prop_A1_cascade_pf J_sys F_g V hcov hk V_bd hV_bd
      (fun _ c => Empty.elim c) (fun _ c => Empty.elim c) (fun _ c => Empty.elim c)
      (fun _ c => Empty.elim c) (fun _ c => Empty.elim c)
    dsimp only at hpf
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero] at hpf
    have hread0 {v : FinPlace K} {κ₀ : ℝ} (L : ScaledModel v κ₀) :
        F_g.sheetRead L 0 () = (testDilate g.val g.property T).read L := by
      simp only [CascadeFamily.sheetRead, F_g, P_g, Mux.solo, Mux.band, Fin.val_zero,
        Sensor.bandAt_zero, Finset.univ_eq_empty, Finset.sup_empty,
        sup_bot_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, ite_true,
        Pi.zero_apply, zero_add]
      change (tap.scale g.val⁻¹).read L.series A ⊔ _ = _
      rw [← htap v κ₀ L g.val g.property]
      simp only [T, T_R, map_add, map_sum, testDilate_win, Test.read_add, Test.read_sum, Test.read_win]
    have hcost0 {v : FinPlace K} {κ₀ : ℝ} (L : ScaledModel v κ₀) :
        F_g.combCost L 0 = L.testPrice.cost (testDilate g.val g.property T) := by
      simp only [CascadeFamily.combCost, Finset.univ_unique, Finset.sum_singleton, hread0 L]
      rfl
    have hcost_mod :
        F_g.combCost (Z.coldLab v₀) (κ • V_bd) ≤
          (Z.coldLab v₀).testPrice.cost (testDilate g.val g.property T_mod) := by
      have hle : F_g.sheetRead (Z.coldLab v₀) (κ • V_bd) () ≤
          (testDilate g.val g.property T_mod).read (Z.coldLab v₀) := by
        simp only [CascadeFamily.sheetRead, F_g, P_g, Mux.solo, Mux.band, Fin.val_zero,
          Sensor.bandAt_zero, Finset.univ_eq_empty, Finset.sup_empty,
          sup_bot_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, ite_true,
          Pi.smul_apply, smul_eq_mul, Win.slope_zero, add_zero]
        change (tap.scale g.val⁻¹).read (Z.coldLab v₀).series A ⊔ _ ≤ _
        rw [← htap v₀ 0 (Z.coldLab v₀) g.val g.property]
        simp only [T_mod, T_R_mod, map_add, map_sum, testDilate_win, Test.read_add, Test.read_sum,
          Test.read_win, Win.slope_zero]
        refine sup_le le_sup_left (le_sup_of_le_right (Finset.sup_le fun i _ => ?_))
        refine Finset.le_sup_of_le (Finset.mem_univ i) ?_
        exact (wR i).read_mono_top (Z.coldLab v₀) fun r hr => by
          simpa only [zero_div, add_zero] using modeR_top_shift_le g.property hr
      have hcost_le := Read.cost_mono hle
      rw [← Asymptotic.const_le (u := (Z.coldLab v₀).U), (Z.coldLab v₀).const_testPrice]
      obtain ⟨M, hM⟩ := F_g.sheetRead_bounded v₀ 0 (κ • V_bd) ()
      have h1 : Asymptotic.const (Z.coldLab v₀).U (F_g.combCost (Z.coldLab v₀) (κ • V_bd)) =
          (F_g.sheetRead (Z.coldLab v₀) (κ • V_bd) ()).cost := by
        simp only [CascadeFamily.combCost, Finset.univ_unique, Finset.sum_singleton]
        exact Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) (hM (Z.coldLab v₀))
      rw [h1]
      exact hcost_le
    have hwt : (∑ i : ιR, F_g.ordMux.weight i) =
        g.val⁻¹ * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (wR i).cut.I.mass / (g.val * (DR i).lo) = g.val⁻¹ * ((wR i).cut.I.mass / (DR i).lo)
      field_simp [g.property.ne', (DR i).pos.ne']
    have hpf2 := hpf.trans (add_le_add (sub_le_sub_right hcost_mod _) le_rfl)
    simp_rw [hcost0, hwt] at hpf2
    have hmul := mul_le_mul_of_nonneg_left hpf2 g.property.le
    rw [Finset.mul_sum] at hmul
    have hlhs : (∑ v ∈ V, g.val * (v.place.weight *
          ((Z.coldLab v₀).testPrice.cost (testDilate g.val g.property T) -
            Z.mean v κ (fun z => (Z.thermalLab hk z).testPrice.cost (testDilate g.val g.property T))))) =
        ∑ v ∈ V, v.place.weight *
          ((Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T -
            (Pool.thermal Z v hk (factorInv' g)).cost T) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_left_comm, mul_sub, ← frozen_inv_cost_eq_dilate Z v₀ hwp hlit_T g]
      congr 2
      have hwarm : g.val * Z.mean v κ (fun z => (Z.thermalLab hk z).testPrice.cost (testDilate g.val g.property T)) =
          (Pool.thermal Z v hk (factorInv' g)).cost T := by
        rw [← Mean.mul]
        change Z.mean v κ _ = Z.mean v κ _
        congr 1; funext z
        exact (warm_inv_cost_eq_dilate Z hk hwp hlit_T g z).symm
      exact hwarm
    have hrhs : g.val * (((Z.coldLab v₀).testPrice.cost (testDilate g.val g.property T_mod) -
          (Z.coldLab v₀).testPrice.cost (testDilate g.val g.property T)) +
          κ * (Real.log 7 * (g.val⁻¹ * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo))) =
        ((Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T_mod -
          (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T) +
        κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo) := by
      rw [mul_add, mul_sub, ← frozen_inv_cost_eq_dilate Z v₀ hwp hlit_Tmod g,
        ← frozen_inv_cost_eq_dilate Z v₀ hwp hlit_T g]
      congr 1
      have hgne : g.val ≠ 0 := g.property.ne'
      field_simp [hgne]
    rw [hlhs, hrhs] at hmul
    exact hmul
  -- Average `hpt` with `invFactorMean`.
  have hlhs_mean : ∑ v ∈ V, v.place.weight *
        (invFactorMean (fun g => (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T) -
          invFactorMean (fun g => (Pool.thermal Z v hk (factorInv' g)).cost T)) =
      invFactorMean (fun g => ∑ v ∈ V, v.place.weight *
        ((Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T -
          (Pool.thermal Z v hk (factorInv' g)).cost T)) := by
    simp only [← Mean.sub, ← Mean.mul, ← Mean.sum]
  have hrhs_mean : (invFactorMean (fun g => (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T_mod) -
        invFactorMean (fun g => (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T)) +
      κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo) =
      invFactorMean (fun g =>
        ((Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T_mod -
          (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost T) +
        κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo)) := by
    symm
    rw [invFactorMean.add, invFactorMean.sub, Mean.const]
  rw [hlhs_mean, hrhs_mean]
  refine invFactorMean.mono ?_ ?_ hpt
  · exact Mean.Bdd.sum V _ fun v _ => mean_bdd_const_mul _ ((hbdd_C T).sub (hbdd_W v T))
  · exact ((hbdd_C T_mod).sub (hbdd_C T)).add (.const _)

set_option maxHeartbeats 1200000 in
/-- **Corollary A.5 (`cor:A5`), literal-tap version**: full simplex dilation & tail removal
via `Simplex.matrix_rule_of_finite` and `prop_A1_cascade_pf`. -/
private lemma cor_A5_matrix_rule_literal [IsTotallyComplex K] [IsGalois ℚ K]
    (J_sys : JointSystem K) {X ιR C : Type} [Fintype X] [Nonempty X] [Fintype ιR] [Fintype C]
    {A : Env X}
    (T_taps : Test K A) (hT_taps : T_taps.Taps) (hT_lit : T_taps.Literal)
    (wR : ιR → Win K A) (DR : ιR → Band) (hR V_bd : ιR → ℝ)
    (hV_bd : ∀ (σ : K →+* ℂ) (i : ιR) (a : X),
      ‖σ (((wR i).x a : K) / ((wR i).d : K))‖ ≤ Real.exp (V_bd i))
    (B : C → MatrixBlock K A)
    (rkL rkU : ∀ c : C, Fin (B c).m → ℕ)
    (hrkL_inj : ∀ c, Function.Injective (rkL c))
    (hrkU_inj : ∀ c, Function.Injective (rkU c))
    (hrkL_mono : ∀ c i k, rkL c i < rkL c k → (B c).l i ≤ (B c).l k)
    (hrkU_mono : ∀ c i k, rkU c i < rkU c k → (B c).u i ≤ (B c).u k)
    (nodes : InfinitePlace K → ∀ c : C, NodeData (B c).m)
    (hL_tri : ∀ w c i k, (nodes w c).L i k ≠ 0 → rkL c k ≤ rkL c i)
    (hU_tri : ∀ w c i k, (nodes w c).U i k ≠ 0 → rkU c i ≤ rkU c k)
    (hL_diag : ∀ w c i, ∃ l : ℝ, 0 < l ∧ (nodes w c).L i i = (l : ℂ))
    (hU_diag : ∀ w c i, ∃ u : ℝ, 0 < u ∧ (nodes w c).U i i = (u : ℂ))
    (V : Finset (FinPlace K))
    (hcov : ∀ (i : ιR) (v : FinPlace K), v ∉ V → v.abv (wR i).d = 1)
    {κ : ℝ} (hk : 0 < κ) :
    let T_R := ∑ i : ιR, Test.win (wR i) (DR i) (hR i)
    let T_R_mod := ∑ i : ιR, Test.win (wR i) (DR i)
      (hR i + max (κ * V_bd i / (DR i).lo) (κ * V_bd i / (DR i).hi))
    let T_blk := ∑ c : C, (B c).test κ hk
    let T := T_taps + T_R + T_blk
    let T_mod := T_taps + T_R_mod + T_blk
    ∑ v ∈ V, v.place.weight * (J_sys.sys.C.cost T - (J_sys.sys.W v κ).cost T) ≤
      (J_sys.sys.C.cost T_mod - J_sys.sys.C.cost T) +
      κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo) +
      ∑ c : C, (B c).sec.mass * ∑ w : InfinitePlace K, (Place.inf w).weight *
        (B c).nodeCost w.embedding (nodes w c) := by
  have : Cone.Costs := Cone.costs
  have : Bose := bose
  have : Profiles := canonicalProfiles
  intro T_R T_R_mod T_blk T T_mod
  rcases isEmpty_or_nonempty C with hC_emp | hC_ne
  · simp only [T_blk, T, T_mod, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact cor_A5_empty_blocks J_sys T_taps hT_taps hT_lit wR DR hR V_bd hV_bd V hcov hk
  -- Nonempty `C`: build global index `ι := Σ c : C, Fin (B c).m`.
  let ι := Σ c : C, Fin (B c).m
  let : Fintype ι := Sigma.instFintype
  have : Nonempty ι := let ⟨c₀⟩ := hC_ne; ⟨⟨c₀, ⟨0, (B c₀).hm⟩⟩⟩
  obtain ⟨tap, htap⟩ := exists_tapList_match_dilate T_taps hT_taps hT_lit
  let Z := J_sys.zoom
  let v₀ := J_sys.v₀
  have hwp : Z.WindowProtocol := J_sys.windowProtocol
  let P₀ : Mux K A Unit ιR 1 := Mux.solo tap wR DR hR
  let blk (c : C) : Simplex.Block ι K A :=
    { m := (B c).m
      hm := (B c).hm
      idx := ⟨fun i => ⟨c, i⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
      sec := (B c).sec
      sig := (B c).sig
      typed := (B c).typed
      top := (B c).top }
  -- Target log endpoints `p₀ : Simplex.Logs ι`.
  let p₀ : Simplex.Logs ι :=
    (fun a => Real.log ((B a.1).l a.2),
     fun a => Real.log ((B a.1).u a.2) - Real.log ((B a.1).l a.2))
  have hp₀_pos (a : ι) : 0 < p₀.2 a :=
    sub_pos.mpr (Real.log_lt_log ((B a.1).hl_pos a.2) ((B a.1).hlu a.2))
  -- Open set `U` enforcing positive log ratios and strict `rkL` / `rkU` endpoint orders.
  let U : Set (Simplex.Logs ι) :=
    { q | (∀ a : ι, 0 < q.2 a) ∧
          (∀ (c : C) (i k : Fin (B c).m), rkL c i < rkL c k → q.1 ⟨c, i⟩ < q.1 ⟨c, k⟩) ∧
          (∀ (c : C) (i k : Fin (B c).m), rkU c i < rkU c k →
            q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩ < q.1 ⟨c, k⟩ + q.2 ⟨c, k⟩) }
  have hU_open : IsOpen U := by
    have h1 : IsOpen { q : Simplex.Logs ι | ∀ a : ι, 0 < q.2 a } := by
      rw [show { q : Simplex.Logs ι | ∀ a : ι, 0 < q.2 a } =
          ⋂ a : ι, { q : Simplex.Logs ι | 0 < q.2 a } by ext; simp]
      exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (by fun_prop)
    have h2 : IsOpen { q : Simplex.Logs ι | ∀ (c : C) (i k : Fin (B c).m),
        rkL c i < rkL c k → q.1 ⟨c, i⟩ < q.1 ⟨c, k⟩ } := by
      have heq : { q : Simplex.Logs ι | ∀ (c : C) (i k : Fin (B c).m),
          rkL c i < rkL c k → q.1 ⟨c, i⟩ < q.1 ⟨c, k⟩ } =
          ⋂ c : C, ⋂ i : Fin (B c).m, ⋂ k : Fin (B c).m, ⋂ _ : rkL c i < rkL c k,
            { q : Simplex.Logs ι | q.1 ⟨c, i⟩ < q.1 ⟨c, k⟩ } := by ext; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun i =>
        isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
          isOpen_lt (by fun_prop) (by fun_prop)
    have h3 : IsOpen { q : Simplex.Logs ι | ∀ (c : C) (i k : Fin (B c).m),
        rkU c i < rkU c k → q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩ < q.1 ⟨c, k⟩ + q.2 ⟨c, k⟩ } := by
      have heq : { q : Simplex.Logs ι | ∀ (c : C) (i k : Fin (B c).m),
          rkU c i < rkU c k → q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩ < q.1 ⟨c, k⟩ + q.2 ⟨c, k⟩ } =
          ⋂ c : C, ⋂ i : Fin (B c).m, ⋂ k : Fin (B c).m, ⋂ _ : rkU c i < rkU c k,
            { q : Simplex.Logs ι | q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩ < q.1 ⟨c, k⟩ + q.2 ⟨c, k⟩ } := by ext; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun i =>
        isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
          isOpen_lt (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter h3)
  have hp₀_cl : p₀ ∈ closure U := by
    let dir : Simplex.Logs ι :=
      (fun a => (rkL a.1 a.2 : ℝ),
       fun a => (rkU a.1 a.2 : ℝ) - (rkL a.1 a.2 : ℝ))
    have ht : Tendsto (fun t : ℝ => p₀ + t • dir) (𝓝[>] 0) (𝓝 p₀) := by
      have hc : Continuous (fun t : ℝ => p₀ + t • dir) := by fun_prop
      simpa using (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
    refine mem_closure_of_tendsto ht ?_
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a : ι, 0 < (p₀ + t • dir).2 a := by
      refine eventually_all.mpr fun a => ?_
      have hc : Continuous (fun t : ℝ => (p₀ + t • dir).2 a) := by fun_prop
      exact hc.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa using hp₀_pos a))
    filter_upwards [self_mem_nhdsWithin, hpos_ev] with t ht_pos hpos
    have ht0 : 0 < t := ht_pos
    refine ⟨hpos, fun c i k hik => ?_, fun c i k hik => ?_⟩
    · have hle : p₀.1 ⟨c, i⟩ ≤ p₀.1 ⟨c, k⟩ :=
        Real.log_le_log ((B c).hl_pos i) (hrkL_mono c i k hik)
      have hlt : (rkL c i : ℝ) < (rkL c k : ℝ) := Nat.cast_lt.mpr hik
      change p₀.1 ⟨c, i⟩ + t * (rkL c i : ℝ) < p₀.1 ⟨c, k⟩ + t * (rkL c k : ℝ)
      nlinarith
    · have hle : p₀.1 ⟨c, i⟩ + p₀.2 ⟨c, i⟩ ≤ p₀.1 ⟨c, k⟩ + p₀.2 ⟨c, k⟩ := by
        simp only [p₀, add_sub_cancel]
        exact Real.log_le_log ((B c).hl_pos i |>.trans ((B c).hlu i)) (hrkU_mono c i k hik)
      have hlt : (rkU c i : ℝ) < (rkU c k : ℝ) := Nat.cast_lt.mpr hik
      have hl : (p₀ + t • dir).1 ⟨c, i⟩ + (p₀ + t • dir).2 ⟨c, i⟩ =
          (p₀.1 ⟨c, i⟩ + p₀.2 ⟨c, i⟩) + t * (rkU c i : ℝ) := by
        change p₀.1 ⟨c, i⟩ + t * (rkL c i : ℝ) + (p₀.2 ⟨c, i⟩ + t * ((rkU c i : ℝ) - (rkL c i : ℝ))) = _
        ring
      have hr : (p₀ + t • dir).1 ⟨c, k⟩ + (p₀ + t • dir).2 ⟨c, k⟩ =
          (p₀.1 ⟨c, k⟩ + p₀.2 ⟨c, k⟩) + t * (rkU c k : ℝ) := by
        change p₀.1 ⟨c, k⟩ + t * (rkL c k : ℝ) + (p₀.2 ⟨c, k⟩ + t * ((rkU c k : ℝ) - (rkL c k : ℝ))) = _
        ring
      rw [hl, hr]; nlinarith
  -- Helper: band and block test parameterized by arbitrary `q : Simplex.Logs ι`.
  let bandOf (q : Simplex.Logs ι) (a : ι) : Band :=
    if h : 0 < q.2 a then
      ⟨κ * Real.exp (q.1 a), κ * Real.exp (q.1 a + q.2 a),
        mul_pos hk (Real.exp_pos _),
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (lt_add_of_pos_right _ h)) hk⟩
    else ⟨κ * Real.exp (q.1 a), κ * Real.exp (q.1 a + 1),
      mul_pos hk (Real.exp_pos _),
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hk⟩
  let TblkOf (q : Simplex.Logs ι) : Test K A :=
    ∑ a : ι, Test.win (Win.marker (B a.1).sec ((B a.1).sig a.2) ((B a.1).typed a.2))
      (bandOf q a) ((B a.1).top a.2)
  let TOf (q : Simplex.Logs ι) : Test K A := T_taps + T_R + TblkOf q
  let TmodOf (q : Simplex.Logs ι) : Test K A := T_taps + T_R_mod + TblkOf q
  have hTOf_lit (q : Simplex.Logs ι) : (TOf q).Literal :=
    literal_add_wins (literal_add_wins hT_lit wR DR hR) _ _ _
  have hTmodOf_lit (q : Simplex.Logs ι) : (TmodOf q).Literal :=
    literal_add_wins (literal_add_wins hT_lit wR DR _) _ _ _
  have hTblk_p₀ : TblkOf p₀ = T_blk := by
    dsimp only [TblkOf, T_blk, MatrixBlock.test]
    change (∑ a : Σ c : C, Fin (B c).m, _) = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1
    dsimp only [bandOf]
    rw [dite_eq_left (hp₀_pos ⟨c, i⟩)]
    ext
    · simp [p₀, MatrixBlock.relBand, Real.exp_log ((B c).hl_pos i)]
    · simp [p₀, MatrixBlock.relBand, add_sub_cancel, Real.exp_log ((B c).hl_pos i |>.trans ((B c).hlu i))]
  -- Archimedean block fee parameterized by `q : Simplex.Logs ι`.
  let blockFee (q : Simplex.Logs ι) : ℝ :=
    ∑ c : C, (B c).sec.mass * ∑ w : InfinitePlace K, (Place.inf w).weight *
      EdgePrices.node Real.eulerMascheroniConstant
        (((𝔼 x : X, (nodes w c).energy ((fun i => w.embedding (((B c).sig i x : 𝓞 K) : K)) - (nodes w c).μ)) +
          (nodes w c).G.trace.re) / 2)
        (fun i => Real.exp (-q.1 ⟨c, i⟩))
        (fun i => Real.exp (-(q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩)))
        (fun i => Real.log ((nodes w c).L i i).re)
        (fun i => Real.log ((nodes w c).U i i).re)
  have hblockFee_p₀ : blockFee p₀ =
      ∑ c : C, (B c).sec.mass * ∑ w : InfinitePlace K, (Place.inf w).weight *
        (B c).nodeCost w.embedding (nodes w c) := by
    refine Finset.sum_congr rfl fun c _ => congrArg _ (Finset.sum_congr rfl fun w _ => congrArg _ ?_)
    dsimp only [MatrixBlock.nodeCost]
    congr 1 <;> funext i
    · simp only [p₀, MatrixBlock.pVal, Real.exp_neg, Real.exp_log ((B c).hl_pos i)]
    · simp only [p₀, MatrixBlock.qVal, add_sub_cancel, Real.exp_neg,
        Real.exp_log ((B c).hl_pos i |>.trans ((B c).hlu i))]
  let ordFee : ℝ := κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo)
  -- Deficit function `f q g` before `invFactorMean`.
  let f (q : Simplex.Logs ι) (g : Factor) : ℝ :=
    (∑ v ∈ V, v.place.weight *
        ((Pool.frozen Z v₀ (factorInv' g)).testPrice.cost (TOf q) -
          (Pool.thermal Z v hk (factorInv' g)).cost (TOf q))) -
      ((Pool.frozen Z v₀ (factorInv' g)).testPrice.cost (TmodOf q) -
        (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost (TOf q) +
        ordFee + blockFee q)
  -- Terminal fee coefficient `T_tail q`.
  let T_tail (q : Simplex.Logs ι) : ℝ :=
    (1 - Real.eulerMascheroniConstant) / 2 *
      ∑ a : ι, (B a.1).sec.mass / Real.exp (q.1 a + q.2 a)
  -- Check `invFactorMean (f q)` equals the averaged deficit on `J_sys.sys`.
  have hmean_f (q : Simplex.Logs ι) :
      invFactorMean (f q) =
        (∑ v ∈ V, v.place.weight * (J_sys.sys.C.cost (TOf q) - (J_sys.sys.W v κ).cost (TOf q))) -
        (J_sys.sys.C.cost (TmodOf q) - J_sys.sys.C.cost (TOf q) + ordFee + blockFee q) := by
    dsimp only [f]
    rw [invFactorMean.sub, invFactorMean.sum, invFactorMean.add, invFactorMean.add,
      invFactorMean.sub, Mean.const, Mean.const]
    simp_rw [Mean.mul, Mean.sub]
    rw [J_sys.C_cost_eq (TOf q), J_sys.C_cost_eq (TmodOf q)]
    simp_rw [J_sys.W_cost_eq _ hk (TOf q)]
    rfl
  -- Boundedness of `f q`.
  have hf_bdd (q : Simplex.Logs ι) : Mean.Bdd (f q) := by
    have hC (t : Test K A) : Mean.Bdd (fun g : Factor => (Pool.frozen Z v₀ (factorInv' g)).testPrice.cost t) := by
      obtain ⟨M, hM⟩ := TestPrice.cost_bdd (fun g : Factor => (Pool.frozen Z v₀ g).testPrice_at) t
      exact ⟨M, fun g => hM (factorInv' g)⟩
    have hW (v : FinPlace K) (t : Test K A) :
        Mean.Bdd (fun g : Factor => (Pool.thermal Z v hk (factorInv' g)).cost t) := by
      obtain ⟨M, hM⟩ := TestPrice.cost_bdd (Pool.thermal_at Z v hk) t
      exact ⟨M, fun g => hM (factorInv' g)⟩
    exact (Mean.Bdd.sum V _ fun v _ => mean_bdd_const_mul _ ((hC _).sub (hW v _))).sub
      ((((hC _).sub (hC _)).add (.const _)).add (.const _))
  -- Continuity of `T_tail` at `p₀`.
  have hT_cont : ContinuousAt T_tail p₀ := by
    have hc : Continuous T_tail :=
      continuous_const.mul <| continuous_finsetSum _ fun a _ =>
        continuous_const.div (by fun_prop) (fun _ => (Real.exp_pos _).ne')
    exact hc.continuousAt
  -- Continuity of `q ↦ invFactorMean (f q)` at `p₀` via `testPrice_abs_sub_band_sum_le`!
  have hcost_cont {v : FinPlace K} {κ₀ : ℝ} {b : TestPrice K} (hb : b.At v κ₀) (T₀ : Test K A) :
      ContinuousAt (fun q : Simplex.Logs ι => b.cost (T₀ + TblkOf q)) p₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M_lip : ℝ := ∑ a : ι, (B a.1).sec.mass * max ((B a.1).top a.2) 0
    have hM_nn : 0 ≤ M_lip := Finset.sum_nonneg fun a _ =>
      mul_nonneg (B a.1).sec.mass_pos.le (le_max_right _ _)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_pos2⟩ : ∃ δ₀ > (0 : ℝ), ∀ q : Simplex.Logs ι,
        dist q p₀ < δ₀ → ∀ a : ι, 0 < q.2 a := by
      have hopen : IsOpen { q : Simplex.Logs ι | ∀ a : ι, 0 < q.2 a } := by
        rw [show { q : Simplex.Logs ι | ∀ a : ι, 0 < q.2 a } =
            ⋂ a : ι, { q : Simplex.Logs ι | 0 < q.2 a } by ext; simp]
        exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (by fun_prop)
      exact Metric.isOpen_iff.mp hopen p₀ hp₀_pos
    let δ : ℝ := min δ₀ (ε / (3 * (M_lip + 1)))
    refine ⟨δ, lt_min hδ₀_pos (by positivity), fun q hq => ?_⟩
    have hq_pos : ∀ a : ι, 0 < q.2 a := hδ₀_pos2 q (hq.trans_le (min_le_left _ _))
    have hq_eps : dist q p₀ < ε / (3 * (M_lip + 1)) := hq.trans_le (min_le_right _ _)
    rw [Real.dist_eq]
    have hlip := testPrice_abs_sub_band_sum_le hb T₀
      (fun a : ι => Win.marker (B a.1).sec ((B a.1).sig a.2) ((B a.1).typed a.2))
      (fun _ => rfl) (bandOf q) (bandOf p₀) (fun a => (B a.1).top a.2)
    refine hlip.trans_lt ?_
    have hterm (a : ι) :
        (Win.marker (B a.1).sec ((B a.1).sig a.2) ((B a.1).typed a.2)).cut.J.mass *
          max ((B a.1).top a.2) 0 *
          (|Real.log (bandOf q a).lo - Real.log (bandOf p₀ a).lo| +
           |Real.log (bandOf q a).hi - Real.log (bandOf p₀ a).hi|) ≤
        (B a.1).sec.mass * max ((B a.1).top a.2) 0 * (3 * dist q p₀) := by
      have hlo : |Real.log (bandOf q a).lo - Real.log (bandOf p₀ a).lo| = |q.1 a - p₀.1 a| := by
        dsimp only [bandOf]
        rw [dite_eq_left (hq_pos a), dite_eq_left (hp₀_pos a)]
        simp only [Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring_nf
      have hhi : |Real.log (bandOf q a).hi - Real.log (bandOf p₀ a).hi| =
          |(q.1 a + q.2 a) - (p₀.1 a + p₀.2 a)| := by
        dsimp only [bandOf]
        rw [dite_eq_left (hq_pos a), dite_eq_left (hp₀_pos a)]
        simp only [Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring_nf
      have hd1 : |q.1 a - p₀.1 a| ≤ dist q p₀ :=
        (dist_le_pi_dist q.1 p₀.1 a).trans (le_max_left _ _)
      have hd2 : |q.2 a - p₀.2 a| ≤ dist q p₀ :=
        (dist_le_pi_dist q.2 p₀.2 a).trans (le_max_right _ _)
      have hd12 : |(q.1 a + q.2 a) - (p₀.1 a + p₀.2 a)| ≤ 2 * dist q p₀ := by
        have : (q.1 a + q.2 a) - (p₀.1 a + p₀.2 a) = (q.1 a - p₀.1 a) + (q.2 a - p₀.2 a) := by ring
        rw [this]; exact (abs_add_le _ _).trans (by linarith)
      rw [hlo, hhi]
      exact mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (B a.1).sec.mass_pos.le (le_max_right _ _))
    have hsum : (∑ a : ι,
          (Win.marker (B a.1).sec ((B a.1).sig a.2) ((B a.1).typed a.2)).cut.J.mass *
            max ((B a.1).top a.2) 0 *
            (|Real.log (bandOf q a).lo - Real.log (bandOf p₀ a).lo| +
             |Real.log (bandOf q a).hi - Real.log (bandOf p₀ a).hi|)) ≤
        M_lip * (3 * dist q p₀) := by
      dsimp only [M_lip]
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => hterm a
    have h3 : M_lip * (3 * dist q p₀) < ε := by
      have h1 : 3 * dist q p₀ < ε / (M_lip + 1) := by
        have := mul_lt_mul_of_pos_left hq_eps (by norm_num : (0 : ℝ) < 3)
        refine this.trans_eq ?_; field_simp [show M_lip + 1 ≠ 0 by linarith]
      have h2 : M_lip * (3 * dist q p₀) ≤ M_lip * (ε / (M_lip + 1)) :=
        mul_le_mul_of_nonneg_left h1.le hM_nn
      have h3' : M_lip * (ε / (M_lip + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      exact h2.trans_lt h3'
    exact hsum.trans_lt h3
  have hc_mean : ContinuousAt (fun q : Simplex.Logs ι => invFactorMean (f q)) p₀ := by
    simp_rw [hmean_f]
    have hbf : Continuous blockFee := by
      unfold blockFee EdgePrices.node
      refine continuous_finsetSum _ fun c _ => continuous_const.mul <|
        continuous_finsetSum _ fun w _ => continuous_const.mul <|
          continuous_const.add <| continuous_finsetSum _ fun i _ => ?_
      have hc1 : Continuous (fun q : Simplex.Logs ι => Real.exp (-q.1 ⟨c, i⟩)) := by fun_prop
      have hc2 : Continuous (fun q : Simplex.Logs ι => Real.exp (-(q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩))) := by
        fun_prop
      have hl1 : Continuous (fun q : Simplex.Logs ι => Real.log (Real.exp (-q.1 ⟨c, i⟩))) := by
        simp only [Real.log_exp]; fun_prop
      have hl2 : Continuous (fun q : Simplex.Logs ι => Real.log (Real.exp (-(q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩)))) := by
        simp only [Real.log_exp]; fun_prop
      exact (((hc1.mul (hl1.sub continuous_const)).sub
        (hc2.mul (hl2.sub continuous_const))).div_const 2).sub
        ((hc1.mul continuous_const).add (hc2.mul continuous_const))
    have hC1 := hcost_cont J_sys.sys.C_transfer (T_taps + T_R)
    have hC2 := hcost_cont J_sys.sys.C_transfer (T_taps + T_R_mod)
    have hW1 (v : FinPlace K) := hcost_cont (J_sys.sys.W_transfer v hk) (T_taps + T_R)
    have hsum_c : ContinuousAt (fun q : Simplex.Logs ι =>
        ∑ v ∈ V, v.place.weight * (J_sys.sys.C.cost (TOf q) - (J_sys.sys.W v κ).cost (TOf q))) p₀ :=
      tendsto_finsetSum V fun v _ => (hC1.sub (hW1 v)).tendsto.const_mul _
    exact hsum_c.sub (((hC2.sub hC1).add continuousAt_const).add hbf.continuousAt)
  -- Main finite-simplex bound for `Simplex.matrix_rule_of_finite`!
  have hfin : ∀ (n : ℕ) (q : Simplex.Logs ι), q ∈ U → ∀ g : Factor,
      ∃ t_pad : ι → ℝ, ∀ δ : ℝ, 0 < δ → Simplex.Regular n q δ →
        Simplex.bundle n q.2 g (f q) ≤
          T_tail q * Simplex.boundary q.2 n + Simplex.totalPadding Real.eulerMascheroniConstant q n t_pad δ := by
    intro n q hq g
    refine ⟨fun a => (B a.1).sec.mass, fun δ hδ hreg => ?_⟩
    let F_sim := Simplex.family (n := n) q hq.1 hδ hreg ⟨κ, hk⟩ g P₀ blk
    -- Build direct-sum `NodeData` at every `(w, c, j)`.
    have hU_re (w c i) : 0 < ((nodes w c).U i i).re ∧ (((nodes w c).U i i).re : ℂ) = (nodes w c).U i i := by
      obtain ⟨u, hu, heq⟩ := hU_diag w c i; rw [heq]; exact ⟨by simpa using hu, by simp⟩
    have hL_re (w c i) : 0 < ((nodes w c).L i i).re ∧ (((nodes w c).L i i).re : ℂ) = (nodes w c).L i i := by
      obtain ⟨l, hl, heq⟩ := hL_diag w c i; rw [heq]; exact ⟨by simpa using hl, by simp⟩
    -- Partition `Fin (F_sim.casc c).m` at level `j` into active copies (`Level ι j.val`, size `(B c).m`)
    -- and individual padding columns (`{y : (blk c).Paths n // ¬ (n - j.val ≤ y.2.coord ⟨c, y.1⟩)}`, size 1).
    let PadType (c : C) (j : Fin (n + 1)) :=
      { y : (blk c).Paths n // ¬ (n - j.val ≤ y.2.coord ((blk c).idx y.1)) }
    let BlkIdx (c : C) (j : Fin (n + 1)) := Simplex.Level ι j.val ⊕ PadType c j
    let blkDim (c : C) (j : Fin (n + 1)) : BlkIdx c j → ℕ
      | .inl _ => (B c).m
      | .inr _ => 1
    let partEquiv (c : C) (j : Fin (n + 1)) :
        (Σ α : BlkIdx c j, Fin (blkDim c j α)) ≃ Fin (F_sim.casc c).m :=
      { toFun := fun s => match s with
          | ⟨.inl x, i⟩ => ((blk c).path n).symm ((blk c).dest j i x)
          | ⟨.inr y, _⟩ => ((blk c).path n).symm y.1
        invFun := fun r =>
          let y := (blk c).path n r
          if h : n - j.val ≤ y.2.coord ((blk c).idx y.1) then
            ⟨.inl ((blk c).src j y h).2, y.1⟩
          else ⟨.inr ⟨y, h⟩, 0⟩
        left_inv := fun s => by
          rcases s with ⟨x | y, i⟩
          · dsimp only
            rw [Equiv.apply_symm_apply]
            have ha := (blk c).active_dest j i x
            rw [dite_eq_left ha]
            have h2 : ((blk c).src j ((blk c).dest j i x) ha).2 = x :=
              (Simplex.Level.activeEquiv (Nat.le_of_lt_succ j.isLt) ((blk c).idx i)).left_inv x
            exact Sigma.ext (congrArg Sum.inl h2) HEq.rfl
          · dsimp only
            rw [Equiv.apply_symm_apply, dite_eq_right y.2]
            fin_cases i; rfl
        right_inv := fun r => by
          dsimp only
          split_ifs with h
          · dsimp only
            rw [(blk c).dest_src j ((blk c).path n r) h]
            exact Equiv.symm_apply_apply ((blk c).path n) r
          · dsimp only
            exact Equiv.symm_apply_apply ((blk c).path n) r }
    let p_act (c : C) (j : Fin (n + 2)) (r : Fin (F_sim.casc c).m) : ℝ :=
      (F_sim.casc c).sec.mass / (F_sim.casc c).l j r
    let ndBlock (w : InfinitePlace K) (c : C) (j : Fin (n + 1)) :
        ∀ α : BlkIdx c j, NodeData (blkDim c j α)
      | .inl x =>
        (nodes w c).scale
          ((B c).sec.mass / (κ * (Simplex.dilation q.2 g ⟨j, x⟩).val))
          (div_pos (B c).sec.mass_pos (mul_pos hk (Simplex.dilation q.2 g ⟨j, x⟩).property))
      | .inr y =>
        let r := ((blk c).path n).symm y.1
        NodeData.oneDim (p_act c j.castSucc r - p_act c j.succ r)
          (sub_pos.mpr (div_lt_div_of_pos_left (F_sim.casc c).sec.mass_pos
            ((F_sim.casc c).l_pos_all j.castSucc r) ((F_sim.casc c).l_strictMono r j)))
    let simNodes (w : InfinitePlace K) (c : C) (j : Fin (n + 1)) : NodeData (F_sim.casc c).m :=
      NodeData.blockSum (partEquiv c j) (ndBlock w c j)
    -- Verify triangularity and diagonal positivity of `simNodes`.
    have hU_tri_sim (w c j r₁ r₂) (hne : (simNodes w c j).U r₁ r₂ ≠ 0) :
        (F_sim.casc c).l j.succ r₁ ≤ (F_sim.casc c).l j.succ r₂ := by
      obtain ⟨⟨α₁, i₁⟩, rfl⟩ := (partEquiv c j).surjective r₁
      obtain ⟨⟨α₂, i₂⟩, rfl⟩ := (partEquiv c j).surjective r₂
      by_cases hα : α₁ = α₂
      · subst hα
        simp only [simNodes, NodeData.blockSum, directSumMat_apply_eq] at hne
        cases α₁ with
        | inl x =>
          dsimp only [ndBlock, NodeData.scale, Matrix.smul_apply, smul_eq_mul] at hne
          have hne' : (nodes w c).U i₁ i₂ ≠ 0 := right_ne_zero_of_mul hne
          have hrk : rkU c i₁ ≤ rkU c i₂ := hU_tri w c i₁ i₂ hne'
          have h1 := ((blk c).window_at_dest q hq.1 hδ hreg ⟨κ, hk⟩ g j i₁ x).2.1
          have h2 := ((blk c).window_at_dest q hq.1 hδ hreg ⟨κ, hk⟩ g j i₂ x).2.1
          change (F_sim.casc c).l j.succ (partEquiv c j ⟨.inl x, i₁⟩) = _ at h1
          change (F_sim.casc c).l j.succ (partEquiv c j ⟨.inl x, i₂⟩) = _ at h2
          rw [h1, h2]
          rcases hrk.eq_or_lt with heq | hlt
          · rw [hrkU_inj c heq]
          · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hq.2.2 c i₁ i₂ hlt).le)
              (mul_pos hk (Simplex.dilation q.2 g ⟨j, x⟩).property).le
        | inr y =>
          fin_cases i₁; fin_cases i₂; exact le_rfl
      · exact (hne (directSumMat_apply_ne (partEquiv c j) (fun α => (ndBlock w c j α).U) hα i₁ i₂)).elim
    have hL_tri_sim (w c j r₁ r₂) (hne : (simNodes w c j).L r₁ r₂ ≠ 0) :
        (F_sim.casc c).l j.castSucc r₂ ≤ (F_sim.casc c).l j.castSucc r₁ := by
      obtain ⟨⟨α₁, i₁⟩, rfl⟩ := (partEquiv c j).surjective r₁
      obtain ⟨⟨α₂, i₂⟩, rfl⟩ := (partEquiv c j).surjective r₂
      by_cases hα : α₁ = α₂
      · subst hα
        simp only [simNodes, NodeData.blockSum, directSumMat_apply_eq] at hne
        cases α₁ with
        | inl x =>
          dsimp only [ndBlock, NodeData.scale, Matrix.smul_apply, smul_eq_mul] at hne
          have hne' : (nodes w c).L i₁ i₂ ≠ 0 := right_ne_zero_of_mul hne
          have hrk : rkL c i₂ ≤ rkL c i₁ := hL_tri w c i₁ i₂ hne'
          have h1 := ((blk c).window_at_dest q hq.1 hδ hreg ⟨κ, hk⟩ g j i₁ x).1
          have h2 := ((blk c).window_at_dest q hq.1 hδ hreg ⟨κ, hk⟩ g j i₂ x).1
          change (F_sim.casc c).l j.castSucc (partEquiv c j ⟨.inl x, i₁⟩) = _ at h1
          change (F_sim.casc c).l j.castSucc (partEquiv c j ⟨.inl x, i₂⟩) = _ at h2
          rw [h1, h2]
          rcases hrk.eq_or_lt with heq | hlt
          · rw [hrkL_inj c heq]
          · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hq.2.1 c i₂ i₁ hlt).le)
              (mul_pos hk (Simplex.dilation q.2 g ⟨j, x⟩).property).le
        | inr y =>
          fin_cases i₁; fin_cases i₂; exact le_rfl
      · exact (hne (directSumMat_apply_ne (partEquiv c j) (fun α => (ndBlock w c j α).L) hα i₁ i₂)).elim
    have hU_diag_sim (w c j r) : ∃ u : ℝ, 0 < u ∧ (simNodes w c j).U r r = (u : ℂ) := by
      obtain ⟨⟨α, i⟩, rfl⟩ := (partEquiv c j).surjective r
      simp only [simNodes, NodeData.blockSum, directSumMat_apply_eq]
      cases α with
      | inl x =>
        obtain ⟨u, hu, heq⟩ := hU_diag w c i
        refine ⟨(Real.sqrt ((B c).sec.mass / (κ * (Simplex.dilation q.2 g ⟨j, x⟩).val)))⁻¹ * u,
          mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (div_pos (B c).sec.mass_pos
            (mul_pos hk (Simplex.dilation q.2 g ⟨j, x⟩).property)))) hu, ?_⟩
        simp [ndBlock, NodeData.scale, heq]
      | inr y =>
        refine ⟨(Real.sqrt (p_act c j.castSucc (((blk c).path n).symm y.1) -
            p_act c j.succ (((blk c).path n).symm y.1)))⁻¹,
          inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr (div_lt_div_of_pos_left (F_sim.casc c).sec.mass_pos
            ((F_sim.casc c).l_pos_all j.castSucc _) ((F_sim.casc c).l_strictMono _ j)))), ?_⟩
        simp [ndBlock, NodeData.oneDim]
    have hL_diag_sim (w c j r) : ∃ l : ℝ, 0 < l ∧ (simNodes w c j).L r r = (l : ℂ) := by
      obtain ⟨⟨α, i⟩, rfl⟩ := (partEquiv c j).surjective r
      simp only [simNodes, NodeData.blockSum, directSumMat_apply_eq]
      cases α with
      | inl x =>
        obtain ⟨l, hl, heq⟩ := hL_diag w c i
        refine ⟨Real.sqrt ((B c).sec.mass / (κ * (Simplex.dilation q.2 g ⟨j, x⟩).val)) * l,
          mul_pos (Real.sqrt_pos.mpr (div_pos (B c).sec.mass_pos
            (mul_pos hk (Simplex.dilation q.2 g ⟨j, x⟩).property))) hl, ?_⟩
        simp [ndBlock, NodeData.scale, heq]
      | inr y =>
        refine ⟨Real.sqrt (p_act c j.castSucc (((blk c).path n).symm y.1) -
            p_act c j.succ (((blk c).path n).symm y.1)),
          Real.sqrt_pos.mpr (sub_pos.mpr (div_lt_div_of_pos_left (F_sim.casc c).sec.mass_pos
            ((F_sim.casc c).l_pos_all j.castSucc _) ((F_sim.casc c).l_strictMono _ j))), ?_⟩
        simp [ndBlock, NodeData.oneDim]
    -- Apply `prop_A1_cascade_pf` to `F_sim`!
    have hpf := prop_A1_cascade_pf J_sys F_sim V
      (fun y v hv => hcov y.2 v hv) hk (fun y => V_bd y.2)
      (fun σ y a => hV_bd σ y.2 (a y.1))
      simNodes hU_tri_sim hL_tri_sim hU_diag_sim hL_diag_sim
    -- Evaluate `F_sim.combCost L 0` via `Read.cost_pi`.
    have hsheet0 {v : FinPlace K} {κ₀ : ℝ} (L : ScaledModel v κ₀) (j : Fin (n + 1)) :
        F_sim.sheetRead L 0 j =
          Finset.univ.sup (fun cp : Simplex.Copies ι n =>
            (if hcp : cp.1 = j then
              (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property
                (TOf q)).read L
            else ⊥).comap (B := fun _ => Simplex.cube A ι n) (fun _ z => z cp)) := by
      unfold CascadeFamily.sheetRead
      refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) (Finset.sup_le fun cp _ => ?_)
      · -- Tap branch (≤):
        change (Simplex.ordinary n q.2 g P₀ |>.tap j).read L.series (Simplex.cube A ι n) ≤ _
        dsimp only [Simplex.ordinary, P₀, Mux.solo]
        rw [TapList.read_sum]
        refine Finset.sup_le fun x _ => ?_
        rw [tapList_read_pull (Simplex.cube_proj A ⟨j, x⟩) L,
          ← htap v κ₀ L (Simplex.dilation q.2 g ⟨j, x⟩).val (Simplex.dilation q.2 g ⟨j, x⟩).property]
        refine Finset.le_sup_of_le (Finset.mem_univ ⟨j, x⟩) ?_
        rw [dite_eq_left rfl]
        refine Read.comap_mono (.of_forall fun _ => Simplex.cube_proj A ⟨j, x⟩) ?_
        dsimp only [TOf]
        rw [map_add, map_add, Test.read_add, Test.read_add]
        exact le_sup_of_le_left le_sup_left
      · -- Ordinary Mode R branch (≤):
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, Pi.zero_apply,
          zero_add, Mux.band, Fin.val_zero, Sensor.bandAt_zero]
        refine Finset.sup_le fun y _ => ?_
        dsimp only [F_sim, Simplex.family, Simplex.ordinary, P₀, Mux.solo]
        by_cases hy : y.1.1 = j
        · simp only [hy, ↓reduceIte]
          rcases y with ⟨⟨j', x⟩, i⟩
          dsimp only at hy; subst hy
          refine Finset.le_sup_of_le (Finset.mem_univ ⟨j', x⟩) ?_
          rw [dite_eq_left rfl]
          simp only [TOf, T_R, map_add, map_sum, testDilate_win, Test.read_add, Test.read_sum,
            Test.read_win, Read.comap_sup (.of_forall fun _ => Simplex.cube_proj A ⟨j', x⟩),
            read_comap_finset_sup (Simplex.cube_proj A ⟨j', x⟩) L]
          refine le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) ?_))
          rw [← Win.read_pull L (Simplex.cube_proj A ⟨j', x⟩)]
          rfl
        · simp only [hy, ↓reduceIte]; exact bot_le
      · -- Cascade branch (≤):
        refine Finset.sup_le fun c _ => ?_
        have hstep_c (j' : Fin (n + 1)) :
            (if (F_sim.casc c).page j' = j then
              Finset.univ.sup fun r : Fin (F_sim.casc c).m =>
                ((F_sim.casc c).win j' r).read L ((F_sim.casc c).band j' r) ((F_sim.casc c).top j' r) 0
            else ⊥) ≤
            Finset.univ.sup (fun cp : Simplex.Copies ι n =>
              (if hcp : cp.1 = j then
                (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property
                  (TOf q)).read L
              else ⊥).comap (B := fun _ => Simplex.cube A ι n) (fun _ z => z cp)) := by
          by_cases hj' : (F_sim.casc c).page j' = j
          · simp only [hj', ↓reduceIte]
            have hj'' : j' = j := hj'
            subst hj''
            refine Finset.sup_le fun r _ => ?_
            obtain ⟨⟨α, i⟩, rfl⟩ := (partEquiv c j').surjective r
            cases α with
            | inl x =>
              refine Finset.le_sup_of_le (Finset.mem_univ ⟨j', x⟩) ?_
              rw [dite_eq_left rfl]
              simp only [TOf, TblkOf, map_add, map_sum, testDilate_win, Test.read_add, Test.read_sum,
                Test.read_win, Read.comap_sup (.of_forall fun _ => Simplex.cube_proj A ⟨j', x⟩),
                read_comap_finset_sup (Simplex.cube_proj A ⟨j', x⟩) L]
              refine le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ (⟨c, i⟩ : ι)) ?_)
              rw [Win.slope_one (by rfl : (Win.marker _ _ _).d = 1),
                ← Win.read_pull L (Simplex.cube_proj A ⟨j', x⟩)]
              have hw := (blk c).window_at_dest q hq.1 hδ hreg ⟨κ, hk⟩ g j' i x
              have hband : (F_sim.casc c).band j' (partEquiv c j' ⟨.inl x, i⟩) =
                  (bandOf q ⟨c, i⟩).scale (Simplex.dilation q.2 g ⟨j', x⟩).val
                    (Simplex.dilation q.2 g ⟨j', x⟩).property := by
                ext
                · trans (κ * (Simplex.dilation q.2 g ⟨j', x⟩).val * Real.exp (q.1 ⟨c, i⟩))
                  · exact hw.1
                  · dsimp only [bandOf]; rw [dite_eq_left (hq.1 ⟨c, i⟩)]; dsimp only [Band.lo_scale]; ring
                · trans (κ * (Simplex.dilation q.2 g ⟨j', x⟩).val * Real.exp (q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩))
                  · exact hw.2.1
                  · dsimp only [bandOf]; rw [dite_eq_left (hq.1 ⟨c, i⟩)]; dsimp only [Band.hi_scale]; ring
              have hwin_eq : (F_sim.casc c).win j' (partEquiv c j' ⟨.inl x, i⟩) =
                  (Win.marker (B c).sec ((B c).sig i) ((B c).typed i)).pull (Simplex.cube_proj A ⟨j', x⟩) :=
                Win.ext rfl hw.2.2.1 rfl rfl
              have htop_eq : (F_sim.casc c).top j' (partEquiv c j' ⟨.inl x, i⟩) =
                  (B c).top i / (Simplex.dilation q.2 g ⟨j', x⟩).val := hw.2.2.2
              rw [hband, hwin_eq, htop_eq]
            | inr y =>
              have htop0 : (F_sim.casc c).top j' (partEquiv c j' ⟨.inr y, i⟩) = 0 := by
                change ((blk c).cascade q hq.1 hδ hreg ⟨κ, hk⟩ g).top j' (((blk c).path n).symm y.1) = 0
                dsimp only [Simplex.Block.cascade]
                rw [Equiv.apply_symm_apply, Simplex.Block.height, dite_eq_right y.2]
              rw [htop0, Win.read_zero]; exact bot_le
          · simp only [hj', ↓reduceIte]; exact bot_le
        exact Finset.sup_le fun j' _ => by convert hstep_c j'
      · -- Reverse direction (≥):
        by_cases hcp : cp.1 = j
        · rw [dite_eq_left hcp]
          rcases cp with ⟨j', x⟩; dsimp only at hcp; subst hcp
          simp only [TOf, T_R, TblkOf, map_add, map_sum, testDilate_win, Test.read_add,
            Test.read_sum, Test.read_win,
            Read.comap_sup (.of_forall fun _ => Simplex.cube_proj A ⟨j', x⟩),
            read_comap_finset_sup (Simplex.cube_proj A ⟨j', x⟩) L]
          refine sup_le (sup_le ?_ (Finset.sup_le fun i _ => ?_)) (Finset.sup_le fun a _ => ?_)
          · -- Tap:
            refine le_sup_of_le_left (le_sup_of_le_left ?_)
            change _ ≤ (Simplex.ordinary n q.2 g P₀ |>.tap j').read L.series (Simplex.cube A ι n)
            dsimp only [Simplex.ordinary, P₀, Mux.solo]
            rw [TapList.read_sum]
            refine Finset.le_sup_of_le (Finset.mem_univ x) ?_
            rw [tapList_read_pull (Simplex.cube_proj A ⟨j', x⟩) L,
              ← htap v κ₀ L (Simplex.dilation q.2 g ⟨j', x⟩).val (Simplex.dilation q.2 g ⟨j', x⟩).property]
          · -- Mode R:
            refine le_sup_of_le_left (le_sup_of_le_right ?_)
            refine Finset.le_sup_of_le (Finset.mem_univ (⟨j', x⟩, i)) ?_
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, Pi.zero_apply,
              zero_add, Mux.band, Fin.val_zero, Sensor.bandAt_zero]
            dsimp only [F_sim, Simplex.family, Simplex.ordinary, P₀, Mux.solo]
            simp only [↓reduceIte]
            rw [← Win.read_pull L (Simplex.cube_proj A ⟨j', x⟩)]
            rfl
          · -- Cascade block:
            rcases a with ⟨c, i⟩
            refine le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ c) ?_)
            refine Finset.le_sup_of_le (Finset.mem_univ (j' : Fin (F_sim.casc c).n)) ?_
            have hp_eq : (F_sim.casc c).page j' = j' := rfl
            simp only [hp_eq, ↓reduceIte]
            refine Finset.le_sup_of_le (Finset.mem_univ (partEquiv c j' ⟨.inl x, i⟩)) ?_
            rw [Win.slope_one (by rfl : (Win.marker _ _ _).d = 1),
              ← Win.read_pull L (Simplex.cube_proj A ⟨j', x⟩)]
            have hw := (blk c).window_at_dest q hq.1 hδ hreg ⟨κ, hk⟩ g j' i x
            have hband : (F_sim.casc c).band j' (partEquiv c j' ⟨.inl x, i⟩) =
                (bandOf q ⟨c, i⟩).scale (Simplex.dilation q.2 g ⟨j', x⟩).val
                  (Simplex.dilation q.2 g ⟨j', x⟩).property := by
              ext
              · trans (κ * (Simplex.dilation q.2 g ⟨j', x⟩).val * Real.exp (q.1 ⟨c, i⟩))
                · exact hw.1
                · dsimp only [bandOf]; rw [dite_eq_left (hq.1 ⟨c, i⟩)]; dsimp only [Band.lo_scale]; ring
              · trans (κ * (Simplex.dilation q.2 g ⟨j', x⟩).val * Real.exp (q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩))
                · exact hw.2.1
                · dsimp only [bandOf]; rw [dite_eq_left (hq.1 ⟨c, i⟩)]; dsimp only [Band.hi_scale]; ring
            have hwin_eq : (F_sim.casc c).win j' (partEquiv c j' ⟨.inl x, i⟩) =
                (Win.marker (B c).sec ((B c).sig i) ((B c).typed i)).pull (Simplex.cube_proj A ⟨j', x⟩) :=
              Win.ext rfl hw.2.2.1 rfl rfl
            have htop_eq : (F_sim.casc c).top j' (partEquiv c j' ⟨.inl x, i⟩) =
                (B c).top i / (Simplex.dilation q.2 g ⟨j', x⟩).val := hw.2.2.2
            rw [hband, hwin_eq, htop_eq]
        · rw [dite_eq_right hcp, Read.comap_bot (.of_forall fun _ => Simplex.cube_proj A cp)]; exact bot_le
    have hcost0 {v : FinPlace K} {κ₀ : ℝ} (L : ScaledModel v κ₀) :
        F_sim.combCost L 0 =
          ∑ cp : Simplex.Copies ι n,
            L.testPrice.cost (testDilate (Simplex.dilation q.2 g cp).val
              (Simplex.dilation q.2 g cp).property (TOf q)) := by
      unfold CascadeFamily.combCost
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsheet0 L j, read_cost_cube L n]
      have hsum_eq : (∑ cp : Simplex.Copies ι n,
            (if hcp : cp.1 = j then
              (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property
                (TOf q)).read L
            else ⊥).cost) =
          Asymptotic.const L.U (∑ x : Simplex.Level ι j.val,
            L.testPrice.cost (testDilate (Simplex.dilation q.2 g ⟨j, x⟩).val
              (Simplex.dilation q.2 g ⟨j, x⟩).property (TOf q))) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single j]
        · rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [dite_eq_left rfl, L.const_testPrice]
        · intro j' _ hne
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [dite_eq_right hne, Read.cost_bot]
        · intro hmem; exact (hmem (Finset.mem_univ j)).elim
      rw [hsum_eq, Asymptotic.st_const]
    -- Upper bound on `F_sim.combCost (Z.coldLab v₀) (κ • fun y => V_bd y.2)`.
    have hcost_mod :
        F_sim.combCost (Z.coldLab v₀) (κ • fun y => V_bd y.2) ≤
          ∑ cp : Simplex.Copies ι n,
            (Z.coldLab v₀).testPrice.cost (testDilate (Simplex.dilation q.2 g cp).val
              (Simplex.dilation q.2 g cp).property (TmodOf q)) := by
      unfold CascadeFamily.combCost
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun j _ => ?_
      have hle : F_sim.sheetRead (Z.coldLab v₀) (κ • fun y => V_bd y.2) j ≤
          Finset.univ.sup (fun cp : Simplex.Copies ι n =>
            (if hcp : cp.1 = j then
              (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property
                (TmodOf q)).read (Z.coldLab v₀)
            else ⊥).comap (B := fun _ => Simplex.cube A ι n) (fun _ z => z cp)) := by
        unfold CascadeFamily.sheetRead
        refine sup_le (sup_le ?_ ?_) ?_
        · -- Tap branch: match each `x : Level ι j.val` directly via `htap`.
          change (Simplex.ordinary n q.2 g P₀ |>.tap j).read (Z.coldLab v₀).series (Simplex.cube A ι n) ≤ _
          dsimp only [Simplex.ordinary, P₀, Mux.solo]
          rw [TapList.read_sum]
          refine Finset.sup_le fun x _ => ?_
          rw [tapList_read_pull (Simplex.cube_proj A ⟨j, x⟩) (Z.coldLab v₀),
            ← htap v₀ 0 (Z.coldLab v₀) (Simplex.dilation q.2 g ⟨j, x⟩).val (Simplex.dilation q.2 g ⟨j, x⟩).property]
          refine Finset.le_sup_of_le (Finset.mem_univ ⟨j, x⟩) ?_
          rw [dite_eq_left rfl]
          refine Read.comap_mono (.of_forall fun _ => Simplex.cube_proj A ⟨j, x⟩) ?_
          dsimp only [TmodOf]
          rw [map_add, map_add, Test.read_add, Test.read_add]
          exact le_sup_of_le_left le_sup_left
        · -- Ordinary Mode R branch with `κ * V_bd i` slope:
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton,
            Pi.smul_apply, smul_eq_mul, Win.slope_zero, add_zero, Mux.band, Fin.val_zero,
            Sensor.bandAt_zero]
          refine Finset.sup_le fun y _ => ?_
          dsimp only [F_sim, Simplex.family, Simplex.ordinary, P₀, Mux.solo]
          by_cases hy : y.1.1 = j
          · simp only [hy, ↓reduceIte]
            rcases y with ⟨⟨j', x⟩, i⟩
            dsimp only at hy; subst hy
            refine Finset.le_sup_of_le (Finset.mem_univ ⟨j', x⟩) ?_
            rw [dite_eq_left rfl]
            simp only [TmodOf, T_R_mod, map_add, map_sum, testDilate_win, Test.read_add,
              Test.read_sum, Test.read_win, Win.slope_zero,
              Read.comap_sup (.of_forall fun _ => Simplex.cube_proj A ⟨j', x⟩),
              read_comap_finset_sup (Simplex.cube_proj A ⟨j', x⟩) (Z.coldLab v₀)]
            refine le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) ?_))
            rw [← Win.read_pull (Z.coldLab v₀) (Simplex.cube_proj A ⟨j', x⟩)]
            exact ((wR i).pull (Simplex.cube_proj A ⟨j', x⟩)).read_mono_top (Z.coldLab v₀) fun r hr => by
              simpa only [zero_div, add_zero] using
                modeR_top_shift_le (Simplex.dilation q.2 g ⟨j', x⟩).property hr
          · simp only [hy, ↓reduceIte]; exact bot_le
        · -- Cascade branch: unchanged by `δ_ord`.
          refine Finset.sup_le fun c _ => ?_
          have hstep_c (j' : Fin (n + 1)) :
              (if (F_sim.casc c).page j' = j then
                Finset.univ.sup fun r : Fin (F_sim.casc c).m =>
                  ((F_sim.casc c).win j' r).read (Z.coldLab v₀) ((F_sim.casc c).band j' r)
                    ((F_sim.casc c).top j' r) 0
              else ⊥) ≤
              Finset.univ.sup (fun cp : Simplex.Copies ι n =>
                (if hcp : cp.1 = j then
                  (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property
                    (TmodOf q)).read (Z.coldLab v₀)
                else ⊥).comap (B := fun _ => Simplex.cube A ι n) (fun _ z => z cp)) := by
            by_cases hj' : (F_sim.casc c).page j' = j
            · simp only [hj', ↓reduceIte]
              have hj'' : j' = j := hj'
              subst hj''
              refine Finset.sup_le fun r _ => ?_
              obtain ⟨⟨α, i⟩, rfl⟩ := (partEquiv c j').surjective r
              cases α with
              | inl x =>
                refine Finset.le_sup_of_le (Finset.mem_univ ⟨j', x⟩) ?_
                rw [dite_eq_left rfl]
                simp only [TmodOf, TblkOf, map_add, map_sum, testDilate_win, Test.read_add,
                  Test.read_sum, Test.read_win, Win.slope_zero,
                  Read.comap_sup (.of_forall fun _ => Simplex.cube_proj A ⟨j', x⟩),
                  read_comap_finset_sup (Simplex.cube_proj A ⟨j', x⟩) (Z.coldLab v₀)]
                refine le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ (⟨c, i⟩ : ι)) ?_)
                rw [← Win.read_pull (Z.coldLab v₀) (Simplex.cube_proj A ⟨j', x⟩)]
                have hw := (blk c).window_at_dest q hq.1 hδ hreg ⟨κ, hk⟩ g j' i x
                have hband : (F_sim.casc c).band j' (partEquiv c j' ⟨.inl x, i⟩) =
                    (bandOf q ⟨c, i⟩).scale (Simplex.dilation q.2 g ⟨j', x⟩).val
                      (Simplex.dilation q.2 g ⟨j', x⟩).property := by
                  ext
                  · trans (κ * (Simplex.dilation q.2 g ⟨j', x⟩).val * Real.exp (q.1 ⟨c, i⟩))
                    · exact hw.1
                    · dsimp only [bandOf]; rw [dite_eq_left (hq.1 ⟨c, i⟩)]; dsimp only [Band.lo_scale]; ring
                  · trans (κ * (Simplex.dilation q.2 g ⟨j', x⟩).val * Real.exp (q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩))
                    · exact hw.2.1
                    · dsimp only [bandOf]; rw [dite_eq_left (hq.1 ⟨c, i⟩)]; dsimp only [Band.hi_scale]; ring
                have hwin_eq : (F_sim.casc c).win j' (partEquiv c j' ⟨.inl x, i⟩) =
                    (Win.marker (B c).sec ((B c).sig i) ((B c).typed i)).pull (Simplex.cube_proj A ⟨j', x⟩) :=
                  Win.ext rfl hw.2.2.1 rfl rfl
                have htop_eq : (F_sim.casc c).top j' (partEquiv c j' ⟨.inl x, i⟩) =
                    (B c).top i / (Simplex.dilation q.2 g ⟨j', x⟩).val := hw.2.2.2
                rw [hband, hwin_eq, htop_eq]
              | inr y =>
                have htop0 : (F_sim.casc c).top j' (partEquiv c j' ⟨.inr y, i⟩) = 0 := by
                  change ((blk c).cascade q hq.1 hδ hreg ⟨κ, hk⟩ g).top j' (((blk c).path n).symm y.1) = 0
                  dsimp only [Simplex.Block.cascade]
                  rw [Equiv.apply_symm_apply, Simplex.Block.height, dite_eq_right y.2]
                rw [htop0, Win.read_zero]; exact bot_le
            · simp only [hj', ↓reduceIte]; exact bot_le
          exact Finset.sup_le fun j' _ => by convert hstep_c j'
      have hcost_le := Read.cost_mono hle
      rw [read_cost_cube (Z.coldLab v₀) n] at hcost_le
      have hsum_eq : (∑ cp : Simplex.Copies ι n,
            (if hcp : cp.1 = j then
              (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property
                (TmodOf q)).read (Z.coldLab v₀)
            else ⊥).cost) =
          Asymptotic.const (Z.coldLab v₀).U (∑ x : Simplex.Level ι j.val,
            (Z.coldLab v₀).testPrice.cost (testDilate (Simplex.dilation q.2 g ⟨j, x⟩).val
              (Simplex.dilation q.2 g ⟨j, x⟩).property (TmodOf q))) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single j]
        · rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [dite_eq_left rfl, (Z.coldLab v₀).const_testPrice]
        · intro j' _ hne
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [dite_eq_right hne, Read.cost_bot]
        · intro hmem; exact (hmem (Finset.mem_univ j)).elim
      rw [hsum_eq] at hcost_le
      obtain ⟨M, hM⟩ := F_sim.sheetRead_bounded v₀ 0 (κ • fun y => V_bd y.2) j
      have hst : Asymptotic.const (Z.coldLab v₀).U (Asymptotic.st (F_sim.sheetRead (Z.coldLab v₀) (κ • fun y => V_bd y.2) j).cost) =
          (F_sim.sheetRead (Z.coldLab v₀) (κ • fun y => V_bd y.2) j).cost :=
        Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) (hM (Z.coldLab v₀))
      rw [← Asymptotic.const_le (u := (Z.coldLab v₀).U), hst]
      exact hcost_le
    -- Evaluate the cascade archimedean sum in `hpf`: active copies + padding + tail!
    have hcasc_node_eq (w : InfinitePlace K) (c : C) (j : Fin (n + 1)) :
        κ * EdgePrices.node Real.eulerMascheroniConstant
            (((𝔼 z : Simplex.Copies ι n → X, (simNodes w c j).energy
                ((fun r => w.embedding (((F_sim.casc c).x j r z : 𝓞 K) : K)) - (simNodes w c j).μ)) +
              (simNodes w c j).G.trace.re) / 2)
            (p_act c j.castSucc) (p_act c j.succ)
            (fun r => Real.log ((simNodes w c j).L r r).re)
            (fun r => Real.log ((simNodes w c j).U r r).re) =
          (∑ x : Simplex.Level ι j.val,
            (Simplex.dilation q.2 g ⟨j, x⟩).val⁻¹ * (B c).sec.mass *
              EdgePrices.node Real.eulerMascheroniConstant
                (((𝔼 a : X, (nodes w c).energy ((fun i => w.embedding (((B c).sig i a : 𝓞 K) : K)) - (nodes w c).μ)) +
                  (nodes w c).G.trace.re) / 2)
                (fun i => Real.exp (-q.1 ⟨c, i⟩))
                (fun i => Real.exp (-(q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩)))
                (fun i => Real.log ((nodes w c).L i i).re)
                (fun i => Real.log ((nodes w c).U i i).re)) +
          g.val⁻¹ * ∑ y : (blk c).Paths n,
            if n - j.val ≤ y.2.coord ((blk c).idx y.1) then 0 else
              Simplex.zeroFee Real.eulerMascheroniConstant
                ((B c).sec.mass / Real.exp (Simplex.edge q δ j.val ((blk c).col y)))
                ((B c).sec.mass / Real.exp (Simplex.edge q δ (j.val + 1) ((blk c).col y))) := by
      -- Split `EdgePrices.node` along `partEquiv c j`.
      conv_lhs => unfold EdgePrices.node
      have hener : (𝔼 z : Simplex.Copies ι n → X, (simNodes w c j).energy
            ((fun r => w.embedding (((F_sim.casc c).x j r z : 𝓞 K) : K)) - (simNodes w c j).μ)) =
          ∑ α : BlkIdx c j,
            𝔼 z : Simplex.Copies ι n → X, (ndBlock w c j α).energy
              ((fun i => w.embedding (((F_sim.casc c).x j (partEquiv c j ⟨α, i⟩) z : 𝓞 K) : K)) -
                (ndBlock w c j α).μ) := by
        have hpt_e (z : Simplex.Copies ι n → X) :
            (simNodes w c j).energy ((fun r => w.embedding (((F_sim.casc c).x j r z : 𝓞 K) : K)) - (simNodes w c j).μ) =
            ∑ α : BlkIdx c j, (ndBlock w c j α).energy
              ((fun i => w.embedding (((F_sim.casc c).x j (partEquiv c j ⟨α, i⟩) z : 𝓞 K) : K)) -
                (ndBlock w c j α).μ) := by
          rw [NodeData.blockSum_energy]
          refine Finset.sum_congr rfl fun α _ => congrArg _ (funext fun i => ?_)
          rw [Pi.sub_apply, Pi.sub_apply, NodeData.blockSum_mu]
        simp_rw [hpt_e, Finset.expect_sum_comm]
      have htr : (simNodes w c j).G.trace.re = ∑ α : BlkIdx c j, (ndBlock w c j α).G.trace.re :=
        NodeData.blockSum_trace_re _ _
      rw [hener, htr, ← Finset.sum_add_distrib, Finset.sum_div, ← Equiv.sum_comp (partEquiv c j),
        Fintype.sum_sigma, ← Finset.sum_add_distrib, Finset.mul_sum]
      rw [Fintype.sum_sum_type]
      congr 1
      · -- Active copies `x : Level ι j.val`: apply `EdgePrices.node_scale`!
        refine Finset.sum_congr rfl fun x _ => ?_
        let d_x := Simplex.dilation q.2 g ⟨j, x⟩
        let a_x : ℝ := (B c).sec.mass / (κ * d_x.val)
        have ha_x : 0 < a_x := div_pos (B c).sec.mass_pos (mul_pos hk d_x.property)
        let f_en : X → ℝ := fun a =>
          (nodes w c).energy ((fun i => w.embedding (((B c).sig i a : 𝓞 K) : K)) - (nodes w c).μ)
        have hexp_x : (𝔼 z : Simplex.Copies ι n → X, (ndBlock w c j (.inl x)).energy
              ((fun i => w.embedding (((F_sim.casc c).x j (partEquiv c j ⟨.inl x, i⟩) z : 𝓞 K) : K)) -
                (ndBlock w c j (.inl x)).μ)) =
            a_x * 𝔼 a : X, f_en a := by
          have hpt_x (z : Simplex.Copies ι n → X) :
              (ndBlock w c j (.inl x)).energy
                ((fun i => w.embedding (((F_sim.casc c).x j (partEquiv c j ⟨.inl x, i⟩) z : 𝓞 K) : K)) -
                  (ndBlock w c j (.inl x)).μ) =
              a_x * f_en (z ⟨j, x⟩) := by
            dsimp only [ndBlock, f_en]
            rw [NodeData.scale_energy]
            congr 2; funext i
            have hw := ((blk c).window_at_dest q hq.1 hδ hreg ⟨κ, hk⟩ g j i x).2.2.1
            exact congrArg (fun a : 𝓞 K => w.embedding (a : K) - (nodes w c).μ i) (congrFun hw z)
          simp_rw [hpt_x, ← Finset.mul_expect]
          congr 1
          exact expect_pi_coord (⟨j, x⟩ : Simplex.Copies ι n) f_en
        have htr_x : (ndBlock w c j (.inl x)).G.trace.re = a_x * (nodes w c).G.trace.re :=
          NodeData.scale_trace_re (nodes w c) ha_x
        have hblk_idx (i : Fin (B c).m) : (blk c).idx i = ⟨c, i⟩ := rfl
        have hp_x (i : Fin (B c).m) :
            p_act c j.castSucc (partEquiv c j ⟨.inl x, i⟩) = a_x * Real.exp (-q.1 ⟨c, i⟩) := by
          have hw := ((blk c).window_at_dest q hq.1 hδ hreg ⟨κ, hk⟩ g j i x).1
          change (B c).sec.mass / ((blk c).cascade q hq.1 hδ hreg ⟨κ, hk⟩ g).l j.castSucc
            (((blk c).path n).symm ((blk c).dest j i x)) = _
          rw [hw, hblk_idx, Real.exp_neg]
          dsimp only [a_x, d_x]
          field_simp [hk.ne', (Simplex.dilation q.2 g ⟨j, x⟩).property.ne', (Real.exp_pos _).ne']
        have hq_x (i : Fin (B c).m) :
            p_act c j.succ (partEquiv c j ⟨.inl x, i⟩) = a_x * Real.exp (-(q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩)) := by
          have hw := ((blk c).window_at_dest q hq.1 hδ hreg ⟨κ, hk⟩ g j i x).2.1
          change (B c).sec.mass / ((blk c).cascade q hq.1 hδ hreg ⟨κ, hk⟩ g).l j.succ
            (((blk c).path n).symm ((blk c).dest j i x)) = _
          rw [hw, hblk_idx, Real.exp_neg]
          dsimp only [a_x, d_x]
          field_simp [hk.ne', (Simplex.dilation q.2 g ⟨j, x⟩).property.ne', (Real.exp_pos _).ne']
        have hl_x (i : Fin (B c).m) :
            Real.log ((simNodes w c j).L (partEquiv c j ⟨.inl x, i⟩) (partEquiv c j ⟨.inl x, i⟩)).re =
              Real.log ((nodes w c).L i i).re + Real.log a_x / 2 := by
          simp only [simNodes, NodeData.blockSum, directSumMat_apply_eq, ndBlock, NodeData.scale,
            Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          rw [Real.log_mul (Real.sqrt_pos.mpr ha_x).ne' (hL_re w c i).1.ne', Real.log_sqrt ha_x.le,
            add_comm]
        have hu_x (i : Fin (B c).m) :
            Real.log ((simNodes w c j).U (partEquiv c j ⟨.inl x, i⟩) (partEquiv c j ⟨.inl x, i⟩)).re =
              Real.log ((nodes w c).U i i).re - Real.log a_x / 2 := by
          simp only [simNodes, NodeData.blockSum, directSumMat_apply_eq, ndBlock, NodeData.scale,
            Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          rw [Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr ha_x)).ne' (hU_re w c i).1.ne',
            Real.log_inv, Real.log_sqrt ha_x.le]
          ring
        have hsc := EdgePrices.node_scale Real.eulerMascheroniConstant
          (((𝔼 a : X, (nodes w c).energy ((fun i => w.embedding (((B c).sig i a : 𝓞 K) : K)) - (nodes w c).μ)) +
            (nodes w c).G.trace.re) / 2)
          (fun i => Real.exp (-q.1 ⟨c, i⟩))
          (fun i => Real.exp (-(q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩)))
          (fun i => Real.log ((nodes w c).L i i).re)
          (fun i => Real.log ((nodes w c).U i i).re)
          (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) ha_x
        rw [hexp_x, htr_x, ← mul_add, mul_div_assoc]
        simp_rw [hp_x, hq_x, hl_x, hu_x]
        change κ * EdgePrices.node Real.eulerMascheroniConstant _ _ _ _ _ = _
        rw [hsc]
        dsimp only [a_x, d_x]
        field_simp [hk.ne', (Simplex.dilation q.2 g ⟨j, x⟩).property.ne']
      · -- Padding columns: each contributes `g.val⁻¹ * zeroFee`!
        rw [Finset.mul_sum]
        have hsub_sum :
            (∑ y : PadType c j, κ *
              ((((𝔼 z : Simplex.Copies ι n → X, (ndBlock w c j (.inr y)).energy
                    ((fun i => w.embedding (((F_sim.casc c).x j (partEquiv c j ⟨.inr y, i⟩) z : 𝓞 K) : K)) -
                      (ndBlock w c j (.inr y)).μ)) +
                  (ndBlock w c j (.inr y)).G.trace.re) / 2) +
                ∑ i : Fin (blkDim c j (.inr y)),
                  ((p_act c j.castSucc (partEquiv c j ⟨.inr y, i⟩) *
                        (Real.log (p_act c j.castSucc (partEquiv c j ⟨.inr y, i⟩)) - Real.eulerMascheroniConstant) -
                      p_act c j.succ (partEquiv c j ⟨.inr y, i⟩) *
                        (Real.log (p_act c j.succ (partEquiv c j ⟨.inr y, i⟩)) - Real.eulerMascheroniConstant)) / 2 -
                    (p_act c j.castSucc (partEquiv c j ⟨.inr y, i⟩) *
                        Real.log ((simNodes w c j).L (partEquiv c j ⟨.inr y, i⟩) (partEquiv c j ⟨.inr y, i⟩)).re +
                      p_act c j.succ (partEquiv c j ⟨.inr y, i⟩) *
                        Real.log ((simNodes w c j).U (partEquiv c j ⟨.inr y, i⟩) (partEquiv c j ⟨.inr y, i⟩)).re)))) =
            ∑ y : PadType c j,
              g.val⁻¹ * Simplex.zeroFee Real.eulerMascheroniConstant
                ((B c).sec.mass / Real.exp (Simplex.edge q δ j.val ((blk c).col y.1)))
                ((B c).sec.mass / Real.exp (Simplex.edge q δ (j.val + 1) ((blk c).col y.1))) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          let r := ((blk c).path n).symm y.1
          let p_r := p_act c j.castSucc r
          let q_r := p_act c j.succ r
          have hd_pos : 0 < p_r - q_r :=
            sub_pos.mpr (div_lt_div_of_pos_left (F_sim.casc c).sec.mass_pos
              ((F_sim.casc c).l_pos_all j.castSucc r) ((F_sim.casc c).l_strictMono r j))
          have hx0 (z : Simplex.Copies ι n → X) :
              (fun i : Fin 1 => w.embedding (((F_sim.casc c).x j (partEquiv c j ⟨.inr y, i⟩) z : 𝓞 K) : K)) -
                (ndBlock w c j (.inr y)).μ = 0 := by
            funext i; fin_cases i
            have h0 : (F_sim.casc c).x j (partEquiv c j ⟨.inr y, 0⟩) z = 0 := by
              change ((blk c).cascade q hq.1 hδ hreg ⟨κ, hk⟩ g).x j (((blk c).path n).symm y.1) z = 0
              dsimp only [Simplex.Block.cascade]
              rw [Equiv.apply_symm_apply, Simplex.Block.argument, dite_eq_right y.2]
            simp [h0, ndBlock, NodeData.oneDim]
          have he_y : (𝔼 z : Simplex.Copies ι n → X, (ndBlock w c j (.inr y)).energy
                ((fun i => w.embedding (((F_sim.casc c).x j (partEquiv c j ⟨.inr y, i⟩) z : 𝓞 K) : K)) -
                  (ndBlock w c j (.inr y)).μ)) = 0 := by
            have hpt (z : Simplex.Copies ι n → X) :
                (ndBlock w c j (.inr y)).energy
                  ((fun i => w.embedding (((F_sim.casc c).x j (partEquiv c j ⟨.inr y, i⟩) z : 𝓞 K) : K)) -
                    (ndBlock w c j (.inr y)).μ) = 0 := by
              rw [hx0 z]
              exact NodeData.oneDim_energy_zero _ hd_pos
            simp_rw [hpt]
            exact Fintype.expect_const _
          rw [he_y, zero_add]
          dsimp only [blkDim]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          have hL_r : Real.log ((simNodes w c j).L (partEquiv c j ⟨.inr y, 0⟩) (partEquiv c j ⟨.inr y, 0⟩)).re =
              Real.log (p_r - q_r) / 2 := by
            simp only [simNodes, NodeData.blockSum, directSumMat_apply_eq, ndBlock, NodeData.oneDim,
              Matrix.of_apply, Complex.ofReal_re]
            exact Real.log_sqrt hd_pos.le
          have hU_r : Real.log ((simNodes w c j).U (partEquiv c j ⟨.inr y, 0⟩) (partEquiv c j ⟨.inr y, 0⟩)).re =
              -(Real.log (p_r - q_r) / 2) := by
            simp only [simNodes, NodeData.blockSum, directSumMat_apply_eq, ndBlock, NodeData.oneDim,
              Matrix.of_apply, ← Complex.ofReal_inv, Complex.ofReal_re, Real.log_inv]
            rw [Real.log_sqrt hd_pos.le]
          have htr_r : (ndBlock w c j (.inr y)).G.trace.re = p_r - q_r :=
            NodeData.oneDim_trace_re _ hd_pos
          rw [htr_r, hL_r, hU_r]
          change κ * ((p_r - q_r) / 2 + ((p_r * (Real.log p_r - Real.eulerMascheroniConstant) -
              q_r * (Real.log q_r - Real.eulerMascheroniConstant)) / 2 -
            (p_r * (Real.log (p_r - q_r) / 2) + q_r * -(Real.log (p_r - q_r) / 2)))) = _
          have hp_sc : p_r = (κ * g.val)⁻¹ * ((B c).sec.mass / Real.exp (Simplex.edge q δ j.val ((blk c).col y.1))) := by
            dsimp only [p_r, p_act, r, F_sim, Simplex.family, Simplex.Block.cascade, blk]
            rw [Equiv.apply_symm_apply, Fin.val_castSucc]
            field_simp [hk.ne', g.property.ne', (Real.exp_pos _).ne']
          have hq_sc : q_r = (κ * g.val)⁻¹ * ((B c).sec.mass / Real.exp (Simplex.edge q δ (j.val + 1) ((blk c).col y.1))) := by
            dsimp only [q_r, p_act, r, F_sim, Simplex.family, Simplex.Block.cascade, blk]
            rw [Equiv.apply_symm_apply, Fin.val_succ]
            field_simp [hk.ne', g.property.ne', (Real.exp_pos _).ne']
          let p₀' := (B c).sec.mass / Real.exp (Simplex.edge q δ j.val ((blk c).col y.1))
          let q₀' := (B c).sec.mass / Real.exp (Simplex.edge q δ (j.val + 1) ((blk c).col y.1))
          have hp₀'_pos : 0 < p₀' := div_pos (B c).sec.mass_pos (Real.exp_pos _)
          have hq₀'_pos : 0 < q₀' := div_pos (B c).sec.mass_pos (Real.exp_pos _)
          have hsub'_pos : 0 < p₀' - q₀' := by
            have hinv_pos : 0 < (κ * g.val)⁻¹ := inv_pos.mpr (mul_pos hk g.property)
            have hmul : (κ * g.val)⁻¹ * (p₀' - q₀') = p_r - q_r := by
              rw [hp_sc, hq_sc, mul_sub]
            nlinarith
          have hkg_pos : 0 < (κ * g.val)⁻¹ := inv_pos.mpr (mul_pos hk g.property)
          rw [hp_sc, hq_sc, ← mul_sub]
          change κ * (((κ * g.val)⁻¹ * (p₀' - q₀')) / 2 +
            ((((κ * g.val)⁻¹ * p₀') * (Real.log ((κ * g.val)⁻¹ * p₀') - Real.eulerMascheroniConstant) -
              ((κ * g.val)⁻¹ * q₀') * (Real.log ((κ * g.val)⁻¹ * q₀') - Real.eulerMascheroniConstant)) / 2 -
            (((κ * g.val)⁻¹ * p₀') * (Real.log ((κ * g.val)⁻¹ * (p₀' - q₀')) / 2) +
              ((κ * g.val)⁻¹ * q₀') * -(Real.log ((κ * g.val)⁻¹ * (p₀' - q₀')) / 2)))) =
            g.val⁻¹ * Simplex.zeroFee Real.eulerMascheroniConstant p₀' q₀'
          rw [Real.log_mul hkg_pos.ne' hp₀'_pos.ne', Real.log_mul hkg_pos.ne' hq₀'_pos.ne',
            Real.log_mul hkg_pos.ne' hsub'_pos.ne']
          unfold Simplex.zeroFee
          field_simp [hk.ne', g.property.ne']
          ring
        rw [hsub_sum]
        have hfilt :
            (∑ y : PadType c j, g.val⁻¹ * Simplex.zeroFee Real.eulerMascheroniConstant
              ((B c).sec.mass / Real.exp (Simplex.edge q δ j.val ((blk c).col y.1)))
              ((B c).sec.mass / Real.exp (Simplex.edge q δ (j.val + 1) ((blk c).col y.1)))) =
            ∑ y ∈ Finset.univ.filter (fun y : (blk c).Paths n => ¬n - j.val ≤ y.2.coord ((blk c).idx y.1)),
              g.val⁻¹ * Simplex.zeroFee Real.eulerMascheroniConstant
                ((B c).sec.mass / Real.exp (Simplex.edge q δ j.val ((blk c).col y)))
                ((B c).sec.mass / Real.exp (Simplex.edge q δ (j.val + 1) ((blk c).col y))) :=
          (Finset.sum_subtype (p := fun y : (blk c).Paths n => ¬n - j.val ≤ y.2.coord ((blk c).idx y.1))
            (Finset.univ.filter (fun y : (blk c).Paths n => ¬n - j.val ≤ y.2.coord ((blk c).idx y.1)))
            (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
            (fun y => g.val⁻¹ * Simplex.zeroFee Real.eulerMascheroniConstant
              ((B c).sec.mass / Real.exp (Simplex.edge q δ j.val ((blk c).col y)))
              ((B c).sec.mass / Real.exp (Simplex.edge q δ (j.val + 1) ((blk c).col y))))).symm
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : n - j.val ≤ y.2.coord ((blk c).idx y.1) <;> simp [h1]
    have hinf_sum : (∑ w : InfinitePlace K, (Place.inf w).weight) = 1 := by
      have h := sum_infPlace_eq_expect (K := K) (f := fun _ => (1 : ℝ)) (fun _ => rfl)
      simpa [Fintype.expect_const] using h
    -- Assemble `g.val * hpf`:
    dsimp only at hpf
    have hpf2 := hpf.trans (add_le_add (add_le_add (sub_le_sub_right hcost_mod _) le_rfl) le_rfl)
    simp_rw [hcost0] at hpf2
    -- Rewrite the cascade sum on the RHS of `hpf2`:
    have hcasc_rhs :
        κ * ∑ w : InfinitePlace K, (Place.inf w).weight *
          ∑ c : C,
            ((∑ j : Fin (n + 1),
                EdgePrices.node Real.eulerMascheroniConstant
                  (((𝔼 z : Simplex.Copies ι n → X, (simNodes w c j).energy
                      ((fun r => w.embedding (((F_sim.casc c).x j r z : 𝓞 K) : K)) - (simNodes w c j).μ)) +
                    (simNodes w c j).G.trace.re) / 2)
                  (p_act c j.castSucc) (p_act c j.succ)
                  (fun r => Real.log ((simNodes w c j).L r r).re)
                  (fun r => Real.log ((simNodes w c j).U r r).re)) +
              (1 - Real.eulerMascheroniConstant) * (∑ r : Fin (F_sim.casc c).m, p_act c (Fin.last (n + 1)) r) / 2) =
        g.val⁻¹ * ((∑ cp : Simplex.Copies ι n, cp.2.weight q.2 * blockFee q) +
          T_tail q * Simplex.boundary q.2 n +
          Simplex.totalPadding Real.eulerMascheroniConstant q n (fun a => (B a.1).sec.mass) δ) := by
      -- Distribute `κ` inside the sums over `w, c, j`.
      rw [Finset.mul_sum]
      have hw_rew (w : InfinitePlace K) :
          κ * ((Place.inf w).weight * ∑ c : C,
            ((∑ j : Fin (n + 1),
                EdgePrices.node Real.eulerMascheroniConstant
                  (((𝔼 z : Simplex.Copies ι n → X, (simNodes w c j).energy
                      ((fun r => w.embedding (((F_sim.casc c).x j r z : 𝓞 K) : K)) - (simNodes w c j).μ)) +
                    (simNodes w c j).G.trace.re) / 2)
                  (p_act c j.castSucc) (p_act c j.succ)
                  (fun r => Real.log ((simNodes w c j).L r r).re)
                  (fun r => Real.log ((simNodes w c j).U r r).re)) +
              (1 - Real.eulerMascheroniConstant) * (∑ r : Fin (F_sim.casc c).m, p_act c (Fin.last (n + 1)) r) / 2)) =
          (Place.inf w).weight * (∑ c : C, ∑ j : Fin (n + 1), ∑ x : Simplex.Level ι j.val,
              (Simplex.dilation q.2 g ⟨j, x⟩).val⁻¹ * (B c).sec.mass *
                EdgePrices.node Real.eulerMascheroniConstant
                  (((𝔼 a : X, (nodes w c).energy ((fun i => w.embedding (((B c).sig i a : 𝓞 K) : K)) - (nodes w c).μ)) +
                    (nodes w c).G.trace.re) / 2)
                  (fun i => Real.exp (-q.1 ⟨c, i⟩))
                  (fun i => Real.exp (-(q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩)))
                  (fun i => Real.log ((nodes w c).L i i).re)
                  (fun i => Real.log ((nodes w c).U i i).re)) +
          (Place.inf w).weight * (g.val⁻¹ * Simplex.totalPadding Real.eulerMascheroniConstant q n
            (fun a => (B a.1).sec.mass) δ) +
          (Place.inf w).weight * (g.val⁻¹ * (T_tail q * Simplex.boundary q.2 n)) := by
        rw [mul_left_comm, Finset.mul_sum]
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, hcasc_node_eq w,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        -- Identify the padding sum with `Simplex.totalPadding`.
        have hpad_eq : (∑ c : C, ∑ j : Fin (n + 1), ∑ y : (blk c).Paths n,
              if n - j.val ≤ y.2.coord ((blk c).idx y.1) then 0 else
                Simplex.zeroFee Real.eulerMascheroniConstant
                  ((B c).sec.mass / Real.exp (Simplex.edge q δ j.val ((blk c).col y)))
                  ((B c).sec.mass / Real.exp (Simplex.edge q δ (j.val + 1) ((blk c).col y)))) =
            Simplex.totalPadding Real.eulerMascheroniConstant q n (fun a => (B a.1).sec.mass) δ := by
          unfold Simplex.totalPadding
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          let eCol : (Σ c : C, (blk c).Paths n) ≃ Simplex.Column ι n :=
            { toFun := fun ⟨c, (i, x)⟩ => (⟨c, i⟩, x)
              invFun := fun (⟨c, i⟩, x) => ⟨c, (i, x)⟩
              left_inv := fun ⟨_, (_, _)⟩ => rfl
              right_inv := fun (⟨_, _⟩, _) => rfl }
          have h1 := Equiv.sum_comp eCol (fun y : Simplex.Column ι n =>
            if n - j.val ≤ y.2.coord y.1 then 0 else
              Simplex.zeroFee Real.eulerMascheroniConstant
                ((B y.1.1).sec.mass / Real.exp (Simplex.edge q δ j.val y))
                ((B y.1.1).sec.mass / Real.exp (Simplex.edge q δ (j.val + 1) y)))
          rw [← h1, Fintype.sum_sigma]
          rfl
        -- Identify the tail sum with `g.val⁻¹ * (T_tail q * Simplex.boundary q.2 n)`.
        have htail_eq : κ * (∑ c : C, ((1 - Real.eulerMascheroniConstant) *
              (∑ r : Fin (F_sim.casc c).m, p_act c (Fin.last (n + 1)) r) / 2)) =
            g.val⁻¹ * (T_tail q * Simplex.boundary q.2 n) := by
          rw [Finset.mul_sum]
          have hc_tail (c : C) : κ * ((1 - Real.eulerMascheroniConstant) *
                (∑ r : Fin (F_sim.casc c).m, p_act c (Fin.last (n + 1)) r) / 2) =
              g.val⁻¹ * ((1 - Real.eulerMascheroniConstant) / 2 *
                ((∑ i : Fin (B c).m, (B c).sec.mass / Real.exp (q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩)) *
                  Simplex.boundary q.2 n)) := by
            have hsum_r : (∑ r : Fin (F_sim.casc c).m, p_act c (Fin.last (n + 1)) r) =
                (κ * g.val)⁻¹ * ∑ y : (blk c).Paths n,
                  (B c).sec.mass / Real.exp (Simplex.edge q δ (n + 1) ((blk c).col y)) := by
              have hcomp : (∑ y : (blk c).Paths n, p_act c (Fin.last (n + 1)) (((blk c).path n).symm y)) =
                  ∑ r : Fin (F_sim.casc c).m, p_act c (Fin.last (n + 1)) r :=
                Equiv.sum_comp ((blk c).path n).symm (fun r => p_act c (Fin.last (n + 1)) r)
              rw [← hcomp, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              dsimp only [p_act, F_sim, Simplex.family, Simplex.Block.cascade, blk]
              rw [Equiv.apply_symm_apply, Fin.val_last]
              field_simp [hk.ne', g.property.ne', (Real.exp_pos _).ne']
            have hblk_idx (i : Fin (B c).m) : (blk c).idx i = ⟨c, i⟩ := rfl
            rw [hsum_r, Simplex.sum_tail (blk c) q δ (B c).sec.mass n]
            have hidx_sum : (∑ i : Fin (blk c).m, (B c).sec.mass / Real.exp (q.1 ((blk c).idx i) + q.2 ((blk c).idx i))) =
                ∑ i : Fin (B c).m, (B c).sec.mass / Real.exp (q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩) :=
              Finset.sum_congr rfl fun i _ => by rw [hblk_idx]
            rw [hidx_sum]
            field_simp [hk.ne', g.property.ne']
          simp_rw [hc_tail, ← Finset.mul_sum]
          congr 1
          dsimp only [T_tail]
          rw [← Finset.sum_mul, Fintype.sum_sigma]
          ring
        rw [hpad_eq, htail_eq]; ring
      have hrew_sum :
          (∑ w : InfinitePlace K, κ * ((Place.inf w).weight * ∑ c : C,
            ((∑ j : Fin (n + 1),
                EdgePrices.node Real.eulerMascheroniConstant
                  (((𝔼 z : Simplex.Copies ι n → X, (simNodes w c j).energy
                      ((fun r => w.embedding (((F_sim.casc c).x j r z : 𝓞 K) : K)) - (simNodes w c j).μ)) +
                    (simNodes w c j).G.trace.re) / 2)
                  (p_act c j.castSucc) (p_act c j.succ)
                  (fun r => Real.log ((simNodes w c j).L r r).re)
                  (fun r => Real.log ((simNodes w c j).U r r).re)) +
              (1 - Real.eulerMascheroniConstant) * (∑ r : Fin (F_sim.casc c).m, p_act c (Fin.last (n + 1)) r) / 2))) =
          (∑ w : InfinitePlace K, (Place.inf w).weight * (∑ c : C, ∑ j : Fin (n + 1), ∑ x : Simplex.Level ι j.val,
              (Simplex.dilation q.2 g ⟨j, x⟩).val⁻¹ * (B c).sec.mass *
                EdgePrices.node Real.eulerMascheroniConstant
                  (((𝔼 a : X, (nodes w c).energy ((fun i => w.embedding (((B c).sig i a : 𝓞 K) : K)) - (nodes w c).μ)) +
                    (nodes w c).G.trace.re) / 2)
                  (fun i => Real.exp (-q.1 ⟨c, i⟩))
                  (fun i => Real.exp (-(q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩)))
                  (fun i => Real.log ((nodes w c).L i i).re)
                  (fun i => Real.log ((nodes w c).U i i).re))) +
            g.val⁻¹ * Simplex.totalPadding Real.eulerMascheroniConstant q n (fun a => (B a.1).sec.mass) δ +
            g.val⁻¹ * (T_tail q * Simplex.boundary q.2 n) := by
        simp_rw [hw_rew, Finset.sum_add_distrib, ← Finset.sum_mul, hinf_sum, one_mul]
      rw [hrew_sum]
      have hact_eq : (∑ w : InfinitePlace K, (Place.inf w).weight *
            ∑ c : C, ∑ j : Fin (n + 1), ∑ x : Simplex.Level ι j.val,
              (Simplex.dilation q.2 g ⟨j, x⟩).val⁻¹ * (B c).sec.mass *
                EdgePrices.node Real.eulerMascheroniConstant
                  (((𝔼 a : X, (nodes w c).energy ((fun i => w.embedding (((B c).sig i a : 𝓞 K) : K)) - (nodes w c).μ)) +
                    (nodes w c).G.trace.re) / 2)
                  (fun i => Real.exp (-q.1 ⟨c, i⟩))
                  (fun i => Real.exp (-(q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩)))
                  (fun i => Real.log ((nodes w c).L i i).re)
                  (fun i => Real.log ((nodes w c).U i i).re)) =
          g.val⁻¹ * ∑ cp : Simplex.Copies ι n, cp.2.weight q.2 * blockFee q := by
        let Wtot : ℝ := ∑ cp : Simplex.Copies ι n, cp.2.weight q.2
        have hd_sum : (∑ j : Fin (n + 1), ∑ x : Simplex.Level ι j.val,
            (Simplex.dilation q.2 g ⟨j, x⟩).val⁻¹) = g.val⁻¹ * Wtot := by
          dsimp only [Wtot]
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          change (g.val * (x.scale q.2).val)⁻¹ = g.val⁻¹ * (x.scale q.2).val⁻¹
          rw [mul_inv_rev, mul_comm]
        let E_wc (w : InfinitePlace K) (c : C) : ℝ :=
          (B c).sec.mass * EdgePrices.node Real.eulerMascheroniConstant
            (((𝔼 a : X, (nodes w c).energy ((fun i => w.embedding (((B c).sig i a : 𝓞 K) : K)) - (nodes w c).μ)) +
              (nodes w c).G.trace.re) / 2)
            (fun i => Real.exp (-q.1 ⟨c, i⟩))
            (fun i => Real.exp (-(q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩)))
            (fun i => Real.log ((nodes w c).L i i).re)
            (fun i => Real.log ((nodes w c).U i i).re)
        have hbf : (∑ w : InfinitePlace K, (Place.inf w).weight * ∑ c : C, E_wc w c) = blockFee q := by
          dsimp only [blockFee, E_wc]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun w _ => by ring
        have hlhs :
            (∑ w : InfinitePlace K, (Place.inf w).weight *
              ∑ c : C, ∑ j : Fin (n + 1), ∑ x : Simplex.Level ι j.val,
                (Simplex.dilation q.2 g ⟨j, x⟩).val⁻¹ * E_wc w c) =
            (g.val⁻¹ * Wtot) * blockFee q := by
          simp_rw [← Finset.sum_mul, hd_sum, ← Finset.mul_sum, mul_left_comm (Place.inf _).weight,
            ← Finset.mul_sum, hbf]
        have hlhs' :
            (∑ w : InfinitePlace K, (Place.inf w).weight *
              ∑ c : C, ∑ j : Fin (n + 1), ∑ x : Simplex.Level ι j.val,
                (Simplex.dilation q.2 g ⟨j, x⟩).val⁻¹ * (B c).sec.mass *
                  EdgePrices.node Real.eulerMascheroniConstant
                    (((𝔼 a : X, (nodes w c).energy ((fun i => w.embedding (((B c).sig i a : 𝓞 K) : K)) - (nodes w c).μ)) +
                      (nodes w c).G.trace.re) / 2)
                    (fun i => Real.exp (-q.1 ⟨c, i⟩))
                    (fun i => Real.exp (-(q.1 ⟨c, i⟩ + q.2 ⟨c, i⟩)))
                    (fun i => Real.log ((nodes w c).L i i).re)
                    (fun i => Real.log ((nodes w c).U i i).re)) =
            (g.val⁻¹ * Wtot) * blockFee q := by
          rw [← hlhs]
          refine Finset.sum_congr rfl fun w _ => congrArg _ (Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => mul_assoc _ _ _)
        rw [hlhs', ← Finset.sum_mul, mul_assoc]
      rw [hact_eq]; ring
    -- Ordinary Mode R weight sum in `F_sim`:
    have hord_wt : κ * (Real.log 7 * ∑ y : Simplex.Copies ι n × ιR, F_sim.ordMux.weight y) =
        g.val⁻¹ * ∑ cp : Simplex.Copies ι n, cp.2.weight q.2 * ordFee := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cp _ => ?_
      dsimp only [ordFee]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change κ * (Real.log 7 * ((wR i).cut.I.mass / ((g.val * (cp.2.scale q.2).val) * (DR i).lo))) =
        g.val⁻¹ * ((cp.2.scale q.2).val⁻¹ * (κ * (Real.log 7 * ((wR i).cut.I.mass / (DR i).lo))))
      field_simp [g.property.ne', (cp.2.scale q.2).property.ne', (DR i).pos.ne']
    have hpf2' :
        ∑ v ∈ V, v.place.weight *
          ((∑ cp : Simplex.Copies ι n, (Z.coldLab v₀).testPrice.cost (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property (TOf q))) -
            Z.mean v κ (fun z => ∑ cp : Simplex.Copies ι n, (Z.thermalLab hk z).testPrice.cost (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property (TOf q)))) ≤
        (∑ cp : Simplex.Copies ι n, (Z.coldLab v₀).testPrice.cost (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property (TmodOf q))) -
          (∑ cp : Simplex.Copies ι n, (Z.coldLab v₀).testPrice.cost (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property (TOf q))) +
          κ * (Real.log 7 * ∑ y : Simplex.Copies ι n × ιR, F_sim.ordMux.weight y) +
          κ * ∑ w : InfinitePlace K, (Place.inf w).weight *
            ∑ c : C,
              ((∑ j : Fin (n + 1),
                  EdgePrices.node Real.eulerMascheroniConstant
                    (((𝔼 z : Simplex.Copies ι n → X, (simNodes w c j).energy
                        ((fun r => w.embedding (((F_sim.casc c).x j r z : 𝓞 K) : K)) - (simNodes w c j).μ)) +
                      (simNodes w c j).G.trace.re) / 2)
                    (p_act c j.castSucc) (p_act c j.succ)
                    (fun r => Real.log ((simNodes w c j).L r r).re)
                    (fun r => Real.log ((simNodes w c j).U r r).re)) +
                (1 - Real.eulerMascheroniConstant) * (∑ r : Fin (F_sim.casc c).m, p_act c (Fin.last (n + 1)) r) / 2) :=
      hpf2
    rw [hcasc_rhs, hord_wt] at hpf2'
    -- Multiply `hpf2'` by `g.val > 0` and rewrite every copy via `frozen_inv_cost_eq_dilate` / `warm_inv_cost_eq_dilate`.
    have hmul := mul_le_mul_of_nonneg_left hpf2' g.property.le
    have hcp_cold (t : Test K A) (ht : t.Literal) :
        g.val * (∑ cp : Simplex.Copies ι n,
            (Z.coldLab v₀).testPrice.cost (testDilate (Simplex.dilation q.2 g cp).val
              (Simplex.dilation q.2 g cp).property t)) =
          ∑ cp : Simplex.Copies ι n,
            cp.2.weight q.2 * (Pool.frozen Z v₀ (factorInv' (g * cp.2.scale q.2))).testPrice.cost t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cp _ => ?_
      have hfr := frozen_inv_cost_eq_dilate Z v₀ hwp ht (g * cp.2.scale q.2)
      change _ = (cp.2.scale q.2).val⁻¹ * _
      rw [hfr]
      change g.val * _ = (cp.2.scale q.2).val⁻¹ * ((g.val * (cp.2.scale q.2).val) * _)
      have hne : (cp.2.scale q.2).val ≠ 0 := (cp.2.scale q.2).property.ne'
      field_simp [hne]; rfl
    have hcp_warm (v : FinPlace K) :
        g.val * Z.mean v κ (fun z => ∑ cp : Simplex.Copies ι n,
            (Z.thermalLab hk z).testPrice.cost (testDilate (Simplex.dilation q.2 g cp).val
              (Simplex.dilation q.2 g cp).property (TOf q))) =
          ∑ cp : Simplex.Copies ι n,
            cp.2.weight q.2 * (Pool.thermal Z v hk (factorInv' (g * cp.2.scale q.2))).cost (TOf q) := by
      rw [Mean.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun cp _ => ?_
      rw [← Mean.mul]
      change Z.mean v κ _ = (cp.2.scale q.2).val⁻¹ * Z.mean v κ _
      rw [← Mean.mul]
      congr 1; funext z
      rw [warm_inv_cost_eq_dilate Z hk hwp (hTOf_lit q) (g * cp.2.scale q.2) z]
      change g.val * _ = (cp.2.scale q.2).val⁻¹ * ((g.val * (cp.2.scale q.2).val) * _)
      have hne : (cp.2.scale q.2).val ≠ 0 := (cp.2.scale q.2).property.ne'
      field_simp [hne]; rfl
    have hlhs_sim :
        g.val * (∑ v ∈ V, v.place.weight *
          ((∑ cp : Simplex.Copies ι n, (Z.coldLab v₀).testPrice.cost
              (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property (TOf q))) -
            Z.mean v κ (fun z => ∑ cp : Simplex.Copies ι n, (Z.thermalLab hk z).testPrice.cost
              (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property (TOf q))))) =
        ∑ cp : Simplex.Copies ι n, cp.2.weight q.2 *
          ∑ v ∈ V, v.place.weight *
            ((Pool.frozen Z v₀ (factorInv' (g * cp.2.scale q.2))).testPrice.cost (TOf q) -
              (Pool.thermal Z v hk (factorInv' (g * cp.2.scale q.2))).cost (TOf q)) := by
      rw [Finset.mul_sum]
      have h1 : ∀ v ∈ V, g.val * (v.place.weight *
          ((∑ cp : Simplex.Copies ι n, (Z.coldLab v₀).testPrice.cost
              (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property (TOf q))) -
            Z.mean v κ (fun z => ∑ cp : Simplex.Copies ι n, (Z.thermalLab hk z).testPrice.cost
              (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property (TOf q))))) =
          ∑ cp : Simplex.Copies ι n, cp.2.weight q.2 * (v.place.weight *
            ((Pool.frozen Z v₀ (factorInv' (g * cp.2.scale q.2))).testPrice.cost (TOf q) -
              (Pool.thermal Z v hk (factorInv' (g * cp.2.scale q.2))).cost (TOf q))) := fun v _ => by
        rw [mul_left_comm, mul_sub, hcp_cold (TOf q) (hTOf_lit q), hcp_warm v, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun cp _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun cp _ => (Finset.mul_sum ..).symm
    have hrhs_sim :
        g.val * (((∑ cp : Simplex.Copies ι n, (Z.coldLab v₀).testPrice.cost
              (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property (TmodOf q))) -
            ∑ cp : Simplex.Copies ι n, (Z.coldLab v₀).testPrice.cost
              (testDilate (Simplex.dilation q.2 g cp).val (Simplex.dilation q.2 g cp).property (TOf q))) +
          g.val⁻¹ * (∑ cp : Simplex.Copies ι n, cp.2.weight q.2 * ordFee) +
          g.val⁻¹ * ((∑ cp : Simplex.Copies ι n, cp.2.weight q.2 * blockFee q) +
            T_tail q * Simplex.boundary q.2 n +
            Simplex.totalPadding Real.eulerMascheroniConstant q n (fun a => (B a.1).sec.mass) δ)) =
        (∑ cp : Simplex.Copies ι n, cp.2.weight q.2 *
          ((Pool.frozen Z v₀ (factorInv' (g * cp.2.scale q.2))).testPrice.cost (TmodOf q) -
            (Pool.frozen Z v₀ (factorInv' (g * cp.2.scale q.2))).testPrice.cost (TOf q) +
            ordFee + blockFee q)) +
        T_tail q * Simplex.boundary q.2 n +
        Simplex.totalPadding Real.eulerMascheroniConstant q n (fun a => (B a.1).sec.mass) δ := by
      rw [mul_add, mul_add, mul_sub, hcp_cold (TmodOf q) (hTmodOf_lit q), hcp_cold (TOf q) (hTOf_lit q),
        ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ g.property.ne', one_mul, one_mul]
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hlhs_sim, hrhs_sim] at hmul
    unfold Simplex.bundle
    dsimp only [f]
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hmul ⊢
    linarith only [hmul]
  -- Apply `Simplex.matrix_rule_of_finite`!
  have hres := Simplex.matrix_rule_of_finite hU_open hp₀_cl hp₀_pos Real.eulerMascheroniConstant
    T_tail f (fun q _ => hf_bdd q) hT_cont hc_mean hfin
  rw [hmean_f p₀] at hres
  have hT_eq : TOf p₀ = T := by simp [TOf, T, hTblk_p₀]
  have hTm_eq : TmodOf p₀ = T_mod := by simp [TmodOf, T_mod, hTblk_p₀]
  rw [hT_eq, hTm_eq, hblockFee_p₀] at hres
  dsimp only [ordFee] at hres
  linarith only [hres]

/-! ### Part 3.4 · Lifting Corollary A.5 to Arbitrary Exact and Masked Taps -/

private def tapGrowA5 {X : Type} {A : Env X} {J' T : Sector} (a : Tap K A)
    (sp : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I) :
    Tap K (A.prod (Env.atom T (ModO K a.m))) :=
  ⟨⟨a.cut.I, J', hi⟩, fun z => (modO_surjective (modO a.m (a.x z.1) + z.2)).choose,
    by
      intro x y e
      dsimp only
      rw [a.typed e.1, e.2 (sp.right_le.trans hi)],
    a.m⟩

private lemma tapGrowA5_cost [Profiles] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J' T : Sector} (a : Tap K A) (sp : J'.Bisect a.cut.J T) (hi : J' ≤ a.cut.I)
    [NeZero a.m] {v : FinPlace K} {κ : ℝ} {b : TestPrice K} (hb : b.At v κ)
    (t : Test K A) (h : ℝ) :
    b.cost (t.pull Env.local_fst + Test.tap (tapGrowA5 a sp hi) h) =
      b.cost (t + Test.tap a h) +
        T.mass * max h 0 * Real.log (Nat.card (ModO K a.m)) := by
  refine hb.eq (.cost _) (.add (.cost _) (.const _)) fun L => ?_
  rw [← Asymptotic.const_inj (u := L.U), map_add, L.const_testPrice, L.const_testPrice]
  simp only [Test.read_add, Test.read_tap, Test.read_pull]
  rcases le_total h 0 with hh | hh
  · rw [Tap.read_bot _ _ hh, Tap.read_bot _ _ hh, sup_bot_eq, sup_bot_eq]
    simpa [hh] using ProbeCalculus.Read.cost_left (fun _ => Env.atom T (ModO K a.m)) (t.read L)
  rw [max_eq_left hh]
  simp only [Tap.read, tapGrowA5]
  rw [ProbeCalculus.Read.tapMod_ne_zero, ProbeCalculus.Read.tapMod_ne_zero]
  simp only [(modO_surjective _).choose_spec]
  exact grow_mask _ (a.typed.post (modO a.m)) sp hi hh

private lemma tapExactA5_limit [Profiles] {X : Type} [Finite X] [Nonempty X] {A : Env X}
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

private def tapGapsA5 (I J : Sector) : ℕ :=
  (if J.lo = I.lo then 0 else 1) + if J.hi = I.hi then 0 else 1

private lemma tapGrowA5_sector {I J : Sector} (h : J ≤ I) (hne : J ≠ I) :
    ∃ J' T : Sector, J'.Bisect J T ∧ J' ≤ I ∧ tapGapsA5 I J' < tapGapsA5 I J := by
  obtain ⟨hl, hu⟩ := Sector.le_iff.mp h
  rcases hl.eq_or_lt with he | hlt
  · have hlt : J.hi < I.hi := hu.lt_of_ne (fun e => hne (Sector.ext he.symm e))
    obtain ⟨T, ht⟩ := Sector.split_of_left he hlt
    exact ⟨I, T, .inl ht, le_rfl, by simp [tapGapsA5, he, hlt.ne]⟩
  · let J' : Sector := ⟨I.lo, J.hi, hlt.trans J.lt⟩
    obtain ⟨T, ht⟩ := Sector.split_of_right (I := J') hlt rfl
    exact ⟨J', T, .inr ht, Sector.le_iff.mpr ⟨le_rfl, hu⟩, by simp [J', tapGapsA5, hlt.ne']⟩

private def cmdFuelA5 {X : Type} {A : Env X} : Cmd K A → ℕ
  | .win _ _ => 0
  | .tap a => tapGapsA5 a.cut.I a.cut.J + (if a.m = 0 then 1 else 0)

private def testFuelA5 {X : Type} {A : Env X} : Test K A →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => cmdFuelA5 ch.1)

omit [NumberField K] in
private lemma testFuelA5_run {X : Type} {A : Env X} (c : Cmd K A) (h : ℝ) :
    testFuelA5 (Test.run c h) = cmdFuelA5 c := by
  simp [testFuelA5, Test.run]

omit [NumberField K] in
private lemma testFuelA5_pull {X Y : Type} {A : Env X} {E : Env Y} (t : Test K A)
    {f : Y → X} (hf : E.Local A f) :
    testFuelA5 (t.pull hf) = testFuelA5 t := by
  induction t using Test.induct2 <;> simp_all [testFuelA5_run, cmdFuelA5]

/-- **Corollary A.5 (`cor:A5`, `spectral-main.tex` §5.6)**: Matrix rule for arbitrary
constant-top tests with exact angular taps, masked taps, Mode R windows, and finitely many
full-sector integral window blocks with arbitrary tie-breaking triangular factorizations. -/
theorem cor_A5_matrix_rule [IsTotallyComplex K] [IsGalois ℚ K]
    (J_sys : JointSystem K) {X ιR C : Type} [Fintype X] [Nonempty X] [Fintype ιR] [Fintype C]
    {A : Env X}
    (T_taps : Test K A) (hT_taps : T_taps.Taps)
    (wR : ιR → Win K A) (DR : ιR → Band) (hR V_bd : ιR → ℝ)
    (hV_bd : ∀ (σ : K →+* ℂ) (i : ιR) (a : X),
      ‖σ (((wR i).x a : K) / ((wR i).d : K))‖ ≤ Real.exp (V_bd i))
    (B : C → MatrixBlock K A)
    (rkL rkU : ∀ c : C, Fin (B c).m → ℕ)
    (hrkL_inj : ∀ c, Function.Injective (rkL c))
    (hrkU_inj : ∀ c, Function.Injective (rkU c))
    (hrkL_mono : ∀ c i k, rkL c i < rkL c k → (B c).l i ≤ (B c).l k)
    (hrkU_mono : ∀ c i k, rkU c i < rkU c k → (B c).u i ≤ (B c).u k)
    (nodes : InfinitePlace K → ∀ c : C, NodeData (B c).m)
    (hL_tri : ∀ w c i k, (nodes w c).L i k ≠ 0 → rkL c k ≤ rkL c i)
    (hU_tri : ∀ w c i k, (nodes w c).U i k ≠ 0 → rkU c i ≤ rkU c k)
    (hL_diag : ∀ w c i, ∃ l : ℝ, 0 < l ∧ (nodes w c).L i i = (l : ℂ))
    (hU_diag : ∀ w c i, ∃ u : ℝ, 0 < u ∧ (nodes w c).U i i = (u : ℂ))
    (V : Finset (FinPlace K))
    (hcov : ∀ (i : ιR) (v : FinPlace K), v ∉ V → v.abv (wR i).d = 1)
    {κ : ℝ} (hk : 0 < κ) :
    let T_R := ∑ i : ιR, Test.win (wR i) (DR i) (hR i)
    let T_R_mod := ∑ i : ιR, Test.win (wR i) (DR i)
      (hR i + max (κ * V_bd i / (DR i).lo) (κ * V_bd i / (DR i).hi))
    let T_blk := ∑ c : C, (B c).test κ hk
    let T := T_taps + T_R + T_blk
    let T_mod := T_taps + T_R_mod + T_blk
    ∑ v ∈ V, v.place.weight * (J_sys.sys.C.cost T - (J_sys.sys.W v κ).cost T) ≤
      (J_sys.sys.C.cost T_mod - J_sys.sys.C.cost T) +
      κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo) +
      ∑ c : C, (B c).sec.mass * ∑ w : InfinitePlace K, (Place.inf w).weight *
        (B c).nodeCost w.embedding (nodes w c) := by
  have : Cone.Costs := Cone.costs
  have : Bose := bose
  have : Profiles := canonicalProfiles
  induction he : testFuelA5 T_taps using Nat.strong_induction_on generalizing X with
  | _ fuel ih =>
    by_cases hlit : T_taps.Literal
    · exact cor_A5_matrix_rule_literal J_sys T_taps hT_taps hlit wR DR hR V_bd hV_bd
        B rkL rkU hrkL_inj hrkU_inj hrkL_mono hrkU_mono nodes hL_tri hU_tri hL_diag hU_diag V hcov hk
    unfold Test.Literal at hlit
    push Not at hlit
    obtain ⟨a, d, hm, hbad⟩ := hlit
    obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem hm
    rw [← Multiset.singleton_add, add_comm] at ht'
    let t0 : Test K A := t'
    change T_taps = t0 + Test.tap a d at ht'
    have ht0_taps : t0.Taps := fun w' D' h' hm' => hT_taps w' D' h' (by rw [ht']; simp [hm'])
    intro T_R T_R_mod T_blk T T_mod
    by_cases ha : a.m = 0
    · -- Exact angular tap: approximate `a` by `{ a with m := k + 1 }` and pass `k → ∞`.
      let t_k (k : ℕ) : Test K A := t0 + Test.tap { a with m := k + 1 } d
      have htk_taps (k : ℕ) : (t_k k).Taps := by
        dsimp only [t_k, Test.Taps]
        rw [Test.all_add]; exact ⟨ht0_taps, Test.all_tap _ _ _⟩
      have hfuel_lt (k : ℕ) : testFuelA5 (t_k k) < fuel := by
        rw [← he, ht']; simp [t_k, testFuelA5_run, cmdFuelA5, ha]
      have hstep (k : ℕ) := ih _ (hfuel_lt k) (t_k k) (htk_taps k) wR hV_bd
        B rkL rkU hrkL_inj hrkU_inj hrkL_mono hrkU_mono nodes hL_tri hU_tri hL_diag hU_diag hcov rfl
      have hC_lim (T_rest : Test K A) :
          Tendsto (fun k => J_sys.sys.C.cost (t_k k + T_rest)) atTop
            (𝓝 (J_sys.sys.C.cost (T_taps + T_rest))) := by
        have h := tapExactA5_limit J_sys.sys.C_transfer (t0 + T_rest) a d ha
        have h1 : (fun k => J_sys.sys.C.cost (t0 + T_rest + Test.tap { a with m := k + 1 } d)) =
            (fun k => J_sys.sys.C.cost (t_k k + T_rest)) :=
          funext fun k => congrArg J_sys.sys.C.cost (by dsimp [t_k]; abel)
        have h2 : t0 + T_rest + Test.tap a d = T_taps + T_rest := by rw [ht']; abel
        rwa [h1, h2] at h
      have hW_lim (v : FinPlace K) (T_rest : Test K A) :
          Tendsto (fun k => (J_sys.sys.W v κ).cost (t_k k + T_rest)) atTop
            (𝓝 ((J_sys.sys.W v κ).cost (T_taps + T_rest))) := by
        have h := tapExactA5_limit (J_sys.sys.W_transfer v hk) (t0 + T_rest) a d ha
        have h1 : (fun k => (J_sys.sys.W v κ).cost (t0 + T_rest + Test.tap { a with m := k + 1 } d)) =
            (fun k => (J_sys.sys.W v κ).cost (t_k k + T_rest)) :=
          funext fun k => congrArg (J_sys.sys.W v κ).cost (by dsimp [t_k]; abel)
        have h2 : t0 + T_rest + Test.tap a d = T_taps + T_rest := by rw [ht']; abel
        rwa [h1, h2] at h
      have hLHS_lim : Tendsto (fun k => ∑ v ∈ V, v.place.weight *
            (J_sys.sys.C.cost (t_k k + T_R + T_blk) - (J_sys.sys.W v κ).cost (t_k k + T_R + T_blk)))
          atTop (𝓝 (∑ v ∈ V, v.place.weight * (J_sys.sys.C.cost T - (J_sys.sys.W v κ).cost T))) := by
        have heq1 (k : ℕ) : t_k k + T_R + T_blk = t_k k + (T_R + T_blk) := add_assoc _ _ _
        have heq2 : T = T_taps + (T_R + T_blk) := add_assoc _ _ _
        simp_rw [heq1, heq2]
        exact tendsto_finsetSum V fun v _ => ((hC_lim (T_R + T_blk)).sub (hW_lim v (T_R + T_blk))).const_mul _
      have hRHS_lim : Tendsto (fun k =>
            (J_sys.sys.C.cost (t_k k + T_R_mod + T_blk) - J_sys.sys.C.cost (t_k k + T_R + T_blk)) +
            κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo) +
            ∑ c : C, (B c).sec.mass * ∑ w : InfinitePlace K, (Place.inf w).weight *
              (B c).nodeCost w.embedding (nodes w c))
          atTop (𝓝 ((J_sys.sys.C.cost T_mod - J_sys.sys.C.cost T) +
            κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo) +
            ∑ c : C, (B c).sec.mass * ∑ w : InfinitePlace K, (Place.inf w).weight *
              (B c).nodeCost w.embedding (nodes w c))) := by
        have heq1 (k : ℕ) : t_k k + T_R + T_blk = t_k k + (T_R + T_blk) := add_assoc _ _ _
        have heq1m (k : ℕ) : t_k k + T_R_mod + T_blk = t_k k + (T_R_mod + T_blk) := add_assoc _ _ _
        have heq2 : T = T_taps + (T_R + T_blk) := add_assoc _ _ _
        have heq2m : T_mod = T_taps + (T_R_mod + T_blk) := add_assoc _ _ _
        simp_rw [heq1, heq1m, heq2, heq2m]
        exact (((hC_lim (T_R_mod + T_blk)).sub (hC_lim (T_R + T_blk))).add tendsto_const_nhds).add
          tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hstep)
    · -- Masked modular tap: grow the mask sector on `X × ModO K a.m`!
      have : NeZero a.m := ⟨ha⟩
      have : Fintype (ModO K a.m) := Fintype.ofFinite _
      obtain ⟨J', S_sec, sp, hi, hg⟩ := tapGrowA5_sector a.cut.le (fun e => hbad ⟨ha, e⟩)
      let X' := X × ModO K a.m
      let A' : Env X' := A.prod (Env.atom S_sec (ModO K a.m))
      let hf : A'.Local A Prod.fst := Env.local_fst
      let t_grow : Test K A' := t0.pull hf + Test.tap (tapGrowA5 a sp hi) d
      have ht_grow_taps : t_grow.Taps := by
        dsimp only [t_grow, Test.Taps]
        rw [Test.all_add]
        refine ⟨?_, Test.all_tap _ _ _⟩
        intro w' D' h' hm'
        simp only [Test.pull, Multiset.mapAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Multiset.mem_map] at hm'
        obtain ⟨⟨c0, h0⟩, hc0, heq0⟩ := hm'
        cases c0 with
        | tap _ => simp [Cmd.pull] at heq0
        | win w0 D0 =>
          simp only [Cmd.pull, Prod.mk.injEq, Cmd.win.injEq] at heq0
          exact ht0_taps w0 D0 h0 hc0
      have hfuel_lt : testFuelA5 t_grow < fuel := by
        rw [← he, ht']
        simpa [t_grow, testFuelA5_run, cmdFuelA5, testFuelA5_pull, tapGrowA5] using hg
      have hstep := ih _ hfuel_lt (A := A') t_grow ht_grow_taps
        (fun i => (wR i).pull hf)
        (fun σ i z => hV_bd σ i z.1)
        (fun c => (B c).pull hf) rkL rkU hrkL_inj hrkU_inj hrkL_mono hrkU_mono
        nodes hL_tri hU_tri hL_diag hU_diag hcov rfl
      -- Relate costs on `X'` back to costs on `X` via `tapGrowA5_cost` (additive constant cancels!).
      let Δ_mask : ℝ := S_sec.mass * max d 0 * Real.log (Nat.card (ModO K a.m))
      have hgrow_eq {v : FinPlace K} {κ₀ : ℝ} {b : TestPrice K} (hb : b.At v κ₀)
          (T_rest : Test K A) :
          b.cost (t_grow + T_rest.pull hf) = b.cost (T_taps + T_rest) + Δ_mask := by
        have h1 : t_grow + T_rest.pull hf = (t0 + T_rest).pull hf + Test.tap (tapGrowA5 a sp hi) d := by
          simp only [t_grow, map_add]; abel
        have h2 : T_taps + T_rest = (t0 + T_rest) + Test.tap a d := by rw [ht']; abel
        rw [h1, h2]
        exact tapGrowA5_cost a sp hi hb (t0 + T_rest) d
      have hTR_pull : (∑ i : ιR, Test.win ((wR i).pull hf) (DR i) (hR i)) = T_R.pull hf := by
        simp [T_R, Test.win, map_sum]
      have hTRm_pull : (∑ i : ιR, Test.win ((wR i).pull hf) (DR i)
            (hR i + max (κ * V_bd i / (DR i).lo) (κ * V_bd i / (DR i).hi))) = T_R_mod.pull hf := by
        simp [T_R_mod, Test.win, map_sum]
      have hTblk_pull : (∑ c : C, ((B c).pull hf).test κ hk) = T_blk.pull hf := by
        simp [T_blk, MatrixBlock.test_pull, map_sum]
      have hnode_pull (w : InfinitePlace K) (c : C) :
          ((B c).pull hf).nodeCost w.embedding (nodes w c) =
            (B c).nodeCost w.embedding (nodes w c) := by
        dsimp only [MatrixBlock.nodeCost, MatrixBlock.pull, MatrixBlock.pVal, MatrixBlock.qVal]
        have hexp : (𝔼 x : X', (nodes w c).energy
              ((fun i => w.embedding (((B c).sig i (Prod.fst x) : 𝓞 K) : K)) - (nodes w c).μ)) =
            𝔼 a : X, (nodes w c).energy
              ((fun i => w.embedding (((B c).sig i a : 𝓞 K) : K)) - (nodes w c).μ) := by
          dsimp only [X']
          rw [← Finset.univ_product_univ, Finset.expect_product]
          simp
        rw [hexp]
        rfl
      dsimp only at hstep
      rw [hTR_pull, hTRm_pull, hTblk_pull, add_assoc t_grow, ← map_add, add_assoc t_grow, ← map_add,
        hgrow_eq J_sys.sys.C_transfer (T_R + T_blk),
        hgrow_eq J_sys.sys.C_transfer (T_R_mod + T_blk)] at hstep
      simp_rw [hgrow_eq (J_sys.sys.W_transfer _ hk) (T_R + T_blk), hnode_pull,
        add_sub_add_right_eq_sub, ← add_assoc] at hstep
      exact hstep

end CorA5

end MatrixRule

/-! ## Section 4 · Theorem A (`thm:A`, `spectral-main.tex` §5.1 & §5.6) -/

section TheoremA
open scoped ComplexOrder

/-! ### Part 4.1 · Symmetric Positive-Diagonal Variants of `lem_A7_spacing` and `lem_A7_divided` -/

private lemma lem_A7_spacing_symm {k : ℕ} (W : WeakBands k) (hk : 0 < k) (s : ℕ)
    {Z : ℝ} (hZ : 0 < Z) :
    ∃ (G K U Uinv L : Matrix (Fin k) (Fin k) ℝ),
      G.PosDef ∧
      Kᵀ = K ∧
      (G - K * G⁻¹ * K).PosDef ∧
      G = Uinvᵀ * Uinv ∧
      U * Uinv = 1 ∧
      G - K * G⁻¹ * K = Lᵀ * L ∧
      (∀ i j, U i j ≠ 0 → i = j ∨ SeparatedBands.blockOrderU s i j) ∧
      (∀ i j, L i j ≠ 0 → i = j ∨ SeparatedBands.blockOrderL s i j) ∧
      (∀ i, 0 < U i i) ∧
      (∀ i, 0 < L i i) ∧
      (∀ z : ℂ,
        (∑ i : Fin k, ∑ j : Fin k,
            (starRingEnd ℂ (SeparatedBands.signedVec s z i) * (G i j : ℂ) *
                SeparatedBands.signedVec s z j
             - SeparatedBands.signedVec s z i * (K i j : ℂ) *
                SeparatedBands.signedVec s z j)).re =
          W.totalWidth * Complex.normSq z) ∧
      SeparatedBands.targetP0 W.a W.b -
          SeparatedBands.factorLogSum s W.a W.b L U + G.trace / (2 * Z ^ 2) ≤
        (W.totalWidth / (2 * Z ^ 2)) *
          (1 + ((k - 1 : ℕ) : ℝ) *
            (Real.sqrt (2 * Z ^ 2 + ((k - 1 : ℕ) : ℝ) ^ 2) + ((k - 1 : ℕ) : ℝ))) := by
  let h : ℕ := k - 1
  rcases Nat.eq_zero_or_pos h with hh0 | hh_pos
  · let hW_sep : SeparatedBands k :=
      { a := W.a
        b := W.b
        hab := W.hab
        hsep := fun i j hij => by
          have := i.isLt; have := j.isLt; have : i.val < j.val := hij; omega }
    have hA6 := hW_sep.lem_A6 hk s
    have hUpos : ∀ i : Fin k, 0 < hW_sep.matU s i i := fun i => by
      rw [(hW_sep.matUinv_props s).2.2 i]
      split_ifs
      · exact inv_pos.mpr (Real.sqrt_pos.mpr (hW_sep.fwdPivot_pos i))
      · exact inv_pos.mpr (Real.sqrt_pos.mpr (hW_sep.bwdPivot_pos i))
    have hLpos : ∀ i : Fin k, 0 < hW_sep.matL s i i := fun i => by
      rw [hW_sep.matL_diag s i]
      split_ifs
      · exact Real.sqrt_pos.mpr (hW_sep.bwdPivot_pos i)
      · exact Real.sqrt_pos.mpr (hW_sep.fwdPivot_pos i)
    refine ⟨hW_sep.matG s, hW_sep.matK s, hW_sep.matU s, hW_sep.matUinv s, hW_sep.matL s,
      hA6.1, hW_sep.matK_symm s, hA6.2.1, hA6.2.2.1, hA6.2.2.2.1, hA6.2.2.2.2.1,
      (hW_sep.matUinv_props s).2.1, hW_sep.matL_supp s, hUpos, hLpos,
      by simpa [WeakBands.totalWidth] using hA6.2.2.2.2.2.1, ?_⟩
    rw [hA6.2.2.2.2.2.2.1, sub_self, zero_add]
    have htr_le := hA6.2.2.2.2.2.2.2
    have hno_lt : (∑ i : Fin k, if i.val + 1 < k then hW_sep.fwdPivot i else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _; split_ifs with hlt; omega; rfl
    have hlast_eq : hW_sep.fwdPivot ⟨k - 1, Nat.sub_lt hk one_pos⟩ = W.totalWidth := by
      have hflt1 : Finset.univ.filter (· < (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k)) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        change ¬ j.val < k - 1; omega
      have hflt2 : Finset.univ.filter ((⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k) < ·) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        change ¬ k - 1 < j.val; have := j.isLt; omega
      simp only [SeparatedBands.fwdPivot, hflt1, hflt2, Finset.prod_empty, mul_one,
        WeakBands.totalWidth]
      symm
      rw [Finset.sum_eq_single (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k)]
      · intro j _ hne; exfalso; apply hne; ext; have := j.isLt; omega
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hno_lt, mul_zero, zero_add, hlast_eq] at htr_le
    simp only [show k - 1 = 0 from hh0, Nat.cast_zero, zero_mul, add_zero, mul_one]
    exact div_le_div_of_nonneg_right htr_le (by positivity)
  · set r : ℝ := W.totalWidth
    have hr_pos : 0 < r := W.totalWidth_pos hk
    set S_rad : ℝ := Real.sqrt (2 * Z ^ 2 + (h : ℝ) ^ 2)
    have hS_pos : 0 < S_rad := Real.sqrt_pos.mpr (by positivity)
    set δ : ℝ := r / S_rad
    have hδ_pos : 0 < δ := div_pos hr_pos hS_pos
    obtain ⟨d, hd_pos, hd_bal, hd_box⟩ :=
      exists_balanced_spacings hh_pos W.boundaryPts W.boundaryPts_mono hδ_pos
    set Sp := W.spaced d hd_pos
    have hA6 := Sp.lem_A6 hk s
    have hUpos : ∀ i : Fin k, 0 < Sp.matU s i i := fun i => by
      rw [(Sp.matUinv_props s).2.2 i]
      split_ifs
      · exact inv_pos.mpr (Real.sqrt_pos.mpr (Sp.fwdPivot_pos i))
      · exact inv_pos.mpr (Real.sqrt_pos.mpr (Sp.bwdPivot_pos i))
    have hLpos : ∀ i : Fin k, 0 < Sp.matL s i i := fun i => by
      rw [Sp.matL_diag s i]
      split_ifs
      · exact Real.sqrt_pos.mpr (Sp.bwdPivot_pos i)
      · exact Real.sqrt_pos.mpr (Sp.fwdPivot_pos i)
    have hquad : ∀ z : ℂ,
        (∑ i : Fin k, ∑ j : Fin k,
            (starRingEnd ℂ (SeparatedBands.signedVec s z i) * (Sp.matG s i j : ℂ) *
                SeparatedBands.signedVec s z j
             - SeparatedBands.signedVec s z i * (Sp.matK s i j : ℂ) *
                SeparatedBands.signedVec s z j)).re =
          r * Complex.normSq z := by
      intro z
      have hq := hA6.2.2.2.2.2.1 z
      have hw : ∑ i : Fin k, intervalWidth Sp.a Sp.b i = r := by
        simp only [r, WeakBands.totalWidth, Sp, WeakBands.spaced, intervalWidth]
        apply Finset.sum_congr rfl; intro i _; ring
      rwa [hw] at hq
    refine ⟨Sp.matG s, Sp.matK s, Sp.matU s, Sp.matUinv s, Sp.matL s,
      hA6.1, Sp.matK_symm s, hA6.2.1, hA6.2.2.1, hA6.2.2.2.1, hA6.2.2.2.2.1,
      (Sp.matUinv_props s).2.1, Sp.matL_supp s, hUpos, hLpos, hquad, ?_⟩
    have hloss : SeparatedBands.targetP0 W.a W.b -
        SeparatedBands.factorLogSum s W.a W.b (Sp.matL s) (Sp.matU s) ≤
        (h : ℝ) * δ / 2 := by
      have h1 := total_log_loss_le W s d hd_pos
      have hsum : ∑ p : Fin (k - 1), d p * balFactor W.boundaryPts d p = (h : ℝ) * δ := by
        simp_rw [hd_bal]; simp [h]
      linarith
    set C_sp := W.contSpaced d hd_pos
    let last : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
    have hzLast_le : C_sp.b last ≤ r + (h : ℝ) * δ := by
      dsimp only [C_sp, WeakBands.contSpaced, last]
      rw [W.contRight_last hk]
      have hsh : WeakBands.shiftSum d ⟨k - 1, Nat.sub_lt hk one_pos⟩ ≤ (h : ℝ) * δ := by
        dsimp only [WeakBands.shiftSum]
        calc ∑ p : Fin (k - 1), (if p.val < k - 1 then d p else 0)
            ≤ ∑ _p : Fin (k - 1), δ := by
              apply Finset.sum_le_sum; intro p _; split_ifs
              · exact (hd_box p).2
              · exact hδ_pos.le
          _ = (h : ℝ) * δ := by simp [h]
      linarith
    have hzLast_nn : 0 ≤ C_sp.b last := by
      dsimp only [C_sp, WeakBands.contSpaced, last]
      rw [W.contRight_last hk]
      have hsh : 0 ≤ WeakBands.shiftSum d ⟨k - 1, Nat.sub_lt hk one_pos⟩ :=
        Finset.sum_nonneg fun p _ => by split_ifs; exact (hd_pos p).le; exact le_rfl
      linarith
    have hpivot_i : ∀ i : Fin k, i.val + 1 < k →
        Sp.fwdPivot i ≤ (r + (h : ℝ) * δ) ^ 2 / (4 * δ) := by
      intro i hi
      let i' : Fin (k - 1) := ⟨i.val, by omega⟩
      have h1 := spaced_fwdPivot_le_cont W d hd_pos i
      have h2 := contSpaced_fwdPivot_le W d hd_pos i hi
      have hBe : balFactor W.boundaryPts d i' * Real.exp (1 - balFactor W.boundaryPts d i') ≤ 1 := by
        have hle := Real.add_one_le_exp (balFactor W.boundaryPts d i' - 1)
        have hrew : Real.exp (1 - balFactor W.boundaryPts d i') =
            (Real.exp (balFactor W.boundaryPts d i' - 1))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hrew]
        exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
      have hinv_exp : Real.exp (1 - balFactor W.boundaryPts d i') / d i' ≤ 1 / δ := by
        have hBpos : 0 < balFactor W.boundaryPts d i' :=
          lt_of_lt_of_le zero_lt_one (balFactor_ge_one W.boundaryPts hd_pos i')
        have hrewrite : Real.exp (1 - balFactor W.boundaryPts d i') / d i' =
            (balFactor W.boundaryPts d i' * Real.exp (1 - balFactor W.boundaryPts d i')) /
              (d i' * balFactor W.boundaryPts d i') := by
          field_simp [(hd_pos i').ne', hBpos.ne']
        rw [hrewrite, hd_bal i']
        exact div_le_div_of_nonneg_right hBe hδ_pos.le
      have hsq : (C_sp.b last) ^ 2 ≤ (r + (h : ℝ) * δ) ^ 2 :=
        sq_le_sq' (by linarith) hzLast_le
      calc Sp.fwdPivot i
          ≤ (C_sp.b last ^ 2 / (4 * d i')) * Real.exp (1 - balFactor W.boundaryPts d i') :=
            h1.trans h2
        _ = (C_sp.b last ^ 2 / 4) * (Real.exp (1 - balFactor W.boundaryPts d i') / d i') := by ring
        _ ≤ ((r + (h : ℝ) * δ) ^ 2 / 4) * (1 / δ) :=
            mul_le_mul (div_le_div_of_nonneg_right hsq (by norm_num)) hinv_exp
              (div_nonneg (Real.exp_pos _).le (hd_pos i').le) (by positivity)
        _ = (r + (h : ℝ) * δ) ^ 2 / (4 * δ) := by ring
    have htr : (Sp.matG s).trace ≤ r + (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (2 * δ) := by
      have hA6_tr := hA6.2.2.2.2.2.2.2
      have hlast_bd : Sp.fwdPivot last ≤ r :=
        (spaced_fwdPivot_le_cont W d hd_pos last).trans (contSpaced_last_fwdPivot_le W hk d hd_pos)
      have hsum_bd : ∑ i : Fin k, (if i.val + 1 < k then Sp.fwdPivot i else 0) ≤
          (h : ℝ) * ((r + (h : ℝ) * δ) ^ 2 / (4 * δ)) := by
        rw [← Finset.sum_filter]
        have hcard : (Finset.univ.filter (fun i : Fin k => i.val + 1 < k)).card = h := by
          have heq : Finset.univ.filter (fun i : Fin k => i.val + 1 < k) = Finset.univ.erase last := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              and_true, ne_eq, Fin.ext_iff, last]; have := i.isLt; omega
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val + 1 < k), Sp.fwdPivot i
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin k => i.val + 1 < k),
                ((r + (h : ℝ) * δ) ^ 2 / (4 * δ)) :=
              Finset.sum_le_sum fun i hi => hpivot_i i (Finset.mem_filter.mp hi).2
          _ = (h : ℝ) * ((r + (h : ℝ) * δ) ^ 2 / (4 * δ)) := by
              rw [Finset.sum_const, hcard]; simp
      have h2 : 2 * ((h : ℝ) * ((r + (h : ℝ) * δ) ^ 2 / (4 * δ))) =
          (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (2 * δ) := by ring
      dsimp only [last] at hlast_bd
      linarith
    have hcomb : SeparatedBands.targetP0 W.a W.b -
        SeparatedBands.factorLogSum s W.a W.b (Sp.matL s) (Sp.matU s) +
        (Sp.matG s).trace / (2 * Z ^ 2) ≤
        (h : ℝ) * δ / 2 + r / (2 * Z ^ 2) + (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (4 * δ * Z ^ 2) := by
      have htr_div : (Sp.matG s).trace / (2 * Z ^ 2) ≤
          r / (2 * Z ^ 2) + (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (4 * δ * Z ^ 2) := by
        have h1 := div_le_div_of_nonneg_right htr (show 0 ≤ 2 * Z ^ 2 by positivity)
        have h2 : (r + (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (2 * δ)) / (2 * Z ^ 2) =
            r / (2 * Z ^ 2) + (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (4 * δ * Z ^ 2) := by
          field_simp [hδ_pos.ne', hZ.ne']; ring
        linarith
      linarith
    have hS_sq : S_rad ^ 2 = 2 * Z ^ 2 + (h : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
    have hopt_eq : (h : ℝ) * δ / 2 + r / (2 * Z ^ 2) +
        (h : ℝ) * (r + (h : ℝ) * δ) ^ 2 / (4 * δ * Z ^ 2) =
        (r / (2 * Z ^ 2)) * (1 + (h : ℝ) * (S_rad + (h : ℝ))) := by
      dsimp only [δ]
      field_simp [hS_pos.ne', hr_pos.ne', hZ.ne']
      nlinarith [hS_sq]
    linarith

private lemma lem_A7_divided_symm {k : ℕ} (W : WeakBands k) (hk : 0 < k) (s : ℕ)
    {M N : ℕ} (hM : 1 ≤ M) (hkN : k ≤ N) {Z : ℝ} (hZ : 0 < Z) :
    let hM_val : ℕ := hSublists N M
    ∃ (G K U Uinv L : Matrix (Fin k) (Fin k) ℝ),
      G.PosDef ∧
      Kᵀ = K ∧
      (G - K * G⁻¹ * K).PosDef ∧
      G = Uinvᵀ * Uinv ∧
      U * Uinv = 1 ∧
      G - K * G⁻¹ * K = Lᵀ * L ∧
      (∀ i j, U i j ≠ 0 → i = j ∨ SeparatedBands.blockOrderU s i j) ∧
      (∀ i j, L i j ≠ 0 → i = j ∨ SeparatedBands.blockOrderL s i j) ∧
      (∀ i, 0 < U i i) ∧
      (∀ i, 0 < L i i) ∧
      (∀ z : ℂ,
        (∑ i : Fin k, ∑ j : Fin k,
            (starRingEnd ℂ (SeparatedBands.signedVec s z i) * (G i j : ℂ) *
                SeparatedBands.signedVec s z j
             - SeparatedBands.signedVec s z i * (K i j : ℂ) *
                SeparatedBands.signedVec s z j)).re =
          W.totalWidth * Complex.normSq z) ∧
      SeparatedBands.targetP0 W.a W.b -
          SeparatedBands.factorLogSum s W.a W.b L U + G.trace / (2 * Z ^ 2) ≤
        (W.totalWidth / 2) *
          (Real.log (M : ℝ) +
            (1 + (hM_val : ℝ) *
              (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) / Z ^ 2) := by
  intro hM_val
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM
  let m : ℕ := min M k
  have hm : 0 < m := lt_min hM_pos hk
  have hmk : m ≤ k := min_le_right M k
  have hmM : m ≤ M := min_le_left M k
  have hsub := fun j : Fin m =>
    lem_A7_spacing_symm (W.subBlock hm hmk j) (blockLen_pos hm hmk j.val)
      (s - blockStart k m j.val) hZ
  choose Gblk Kblk Ublk Uinvblk Lblk hGpos hKsym hSchurpos hGU hUinv hSchurL
    hUsupp hLsupp hUpos hLpos hquad_blk hbd_blk using hsub
  let G := blockDiagMat hk hm Gblk
  let K := blockDiagMat hk hm Kblk
  let U := blockDiagMat hk hm Ublk
  let Uinv := blockDiagMat hk hm Uinvblk
  let L := blockDiagMat hk hm Lblk
  have hGdet : ∀ j : Fin m, IsUnit (Gblk j).det := fun j =>
    isUnit_iff_ne_zero.mpr (hGpos j).det_pos.ne'
  have hGinv : G⁻¹ = blockDiagMat hk hm (fun j => (Gblk j)⁻¹) :=
    blockDiagMat_inv hk hm hmk Gblk hGdet
  have hSchur_eq : G - K * G⁻¹ * K =
      blockDiagMat hk hm (fun j => Gblk j - Kblk j * (Gblk j)⁻¹ * Kblk j) := by
    dsimp only [G, K]
    rw [hGinv, blockDiagMat_mul hk hm hmk, blockDiagMat_mul hk hm hmk, blockDiagMat_sub hk hm hmk]
  have hsplit_iff : ∀ (j : Fin m) (t : Fin (blockLen k m j.val)),
      t.val < s - blockStart k m j.val ↔ (globalIdx hm hmk j t).val < s := fun j t => by
    simp only [globalIdx]; omega
  refine ⟨G, K, U, Uinv, L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact blockDiagMat_posDef hk hm hmk Gblk hGpos
  · dsimp only [K]; rw [blockDiagMat_transpose hk hm hmk]
    congr 1; funext j; exact hKsym j
  · rw [hSchur_eq]; exact blockDiagMat_posDef hk hm hmk _ hSchurpos
  · dsimp only [G, Uinv]; rw [blockDiagMat_transpose hk hm hmk, blockDiagMat_mul hk hm hmk]
    congr 1; funext j; exact hGU j
  · dsimp only [U, Uinv]; rw [blockDiagMat_mul hk hm hmk]
    have h1 : (fun j : Fin m => Ublk j * Uinvblk j) = fun _ => (1 : Matrix _ _ ℝ) := funext hUinv
    rw [h1, blockDiagMat_one hk hm hmk]
  · rw [hSchur_eq]; dsimp only [L]
    rw [blockDiagMat_transpose hk hm hmk, blockDiagMat_mul hk hm hmk]
    congr 1; funext j; exact hSchurL j
  · intro i₁ i₂ hne
    have hU : ∀ (j₁ j₂ : Fin m) (t₁ : Fin (blockLen k m j₁.val)) (t₂ : Fin (blockLen k m j₂.val)),
        U (globalIdx hm hmk j₁ t₁) (globalIdx hm hmk j₂ t₂) ≠ 0 →
        globalIdx hm hmk j₁ t₁ = globalIdx hm hmk j₂ t₂ ∨
        SeparatedBands.blockOrderU s (globalIdx hm hmk j₁ t₁) (globalIdx hm hmk j₂ t₂) := by
      intro j₁ j₂ t₁ t₂ hne'
      dsimp only [U] at hne'
      rw [blockDiagMat_apply_globalIdx hk hm hmk Ublk j₁ j₂ t₁ t₂] at hne'
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceDIte, Fin.cast_refl] at hne'
        rcases hUsupp j₁ t₁ t₂ hne' with rfl | hord
        · exact Or.inl rfl
        · right
          rcases hord with ⟨h1, h2, hlt⟩ | ⟨h1, h2, hlt⟩
          · exact Or.inl ⟨(hsplit_iff j₁ t₁).mp h1, (hsplit_iff j₁ t₂).mp h2,
              (globalIdx_lt_iff hm hmk j₁ j₁ t₁ t₂).mpr (Or.inr ⟨rfl, hlt⟩)⟩
          · exact Or.inr ⟨not_lt.mp (mt (hsplit_iff j₁ t₁).mpr (not_lt.mpr h1)),
              not_lt.mp (mt (hsplit_iff j₁ t₂).mpr (not_lt.mpr h2)),
              (globalIdx_lt_iff hm hmk j₁ j₁ t₂ t₁).mpr (Or.inr ⟨rfl, hlt⟩)⟩
      · simp [hj] at hne'
    rw [← globalIdx_blockIdx_localIdx hk hm hmk i₁, ← globalIdx_blockIdx_localIdx hk hm hmk i₂] at hne ⊢
    exact hU _ _ _ _ hne
  · intro i₁ i₂ hne
    have hL : ∀ (j₁ j₂ : Fin m) (t₁ : Fin (blockLen k m j₁.val)) (t₂ : Fin (blockLen k m j₂.val)),
        L (globalIdx hm hmk j₁ t₁) (globalIdx hm hmk j₂ t₂) ≠ 0 →
        globalIdx hm hmk j₁ t₁ = globalIdx hm hmk j₂ t₂ ∨
        SeparatedBands.blockOrderL s (globalIdx hm hmk j₁ t₁) (globalIdx hm hmk j₂ t₂) := by
      intro j₁ j₂ t₁ t₂ hne'
      dsimp only [L] at hne'
      rw [blockDiagMat_apply_globalIdx hk hm hmk Lblk j₁ j₂ t₁ t₂] at hne'
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [↓reduceDIte, Fin.cast_refl] at hne'
        rcases hLsupp j₁ t₁ t₂ hne' with rfl | hord
        · exact Or.inl rfl
        · right
          rcases hord with ⟨h1, h2, hlt⟩ | ⟨h1, h2, hlt⟩
          · exact Or.inl ⟨(hsplit_iff j₁ t₁).mp h1, (hsplit_iff j₁ t₂).mp h2,
              (globalIdx_lt_iff hm hmk j₁ j₁ t₂ t₁).mpr (Or.inr ⟨rfl, hlt⟩)⟩
          · exact Or.inr ⟨not_lt.mp (mt (hsplit_iff j₁ t₁).mpr (not_lt.mpr h1)),
              not_lt.mp (mt (hsplit_iff j₁ t₂).mpr (not_lt.mpr h2)),
              (globalIdx_lt_iff hm hmk j₁ j₁ t₁ t₂).mpr (Or.inr ⟨rfl, hlt⟩)⟩
      · simp [hj] at hne'
    rw [← globalIdx_blockIdx_localIdx hk hm hmk i₁, ← globalIdx_blockIdx_localIdx hk hm hmk i₂] at hne ⊢
    exact hL _ _ _ _ hne
  · intro i
    rw [← globalIdx_blockIdx_localIdx hk hm hmk i]
    dsimp only [U]; rw [blockDiagMat_apply_globalIdx_same]
    exact hUpos _ _
  · intro i
    rw [← globalIdx_blockIdx_localIdx hk hm hmk i]
    dsimp only [L]; rw [blockDiagMat_apply_globalIdx_same]
    exact hLpos _ _
  · intro z
    rw [sum_fin_eq_sum_blocks hk hm hmk]
    simp_rw [sum_fin_eq_sum_blocks hk hm hmk]
    rw [Complex.re_sum]
    have hblk_quad : ∀ j : Fin m,
        (∑ t₁ : Fin (blockLen k m j.val), ∑ j₂ : Fin m, ∑ t₂ : Fin (blockLen k m j₂.val),
            (starRingEnd ℂ (SeparatedBands.signedVec s z (globalIdx hm hmk j t₁)) *
                (G (globalIdx hm hmk j t₁) (globalIdx hm hmk j₂ t₂) : ℂ) *
                SeparatedBands.signedVec s z (globalIdx hm hmk j₂ t₂)
             - SeparatedBands.signedVec s z (globalIdx hm hmk j t₁) *
                (K (globalIdx hm hmk j t₁) (globalIdx hm hmk j₂ t₂) : ℂ) *
                SeparatedBands.signedVec s z (globalIdx hm hmk j₂ t₂))).re =
        (W.subBlock hm hmk j).totalWidth * Complex.normSq z := by
      intro j
      have heq_in : ∀ t₁ : Fin (blockLen k m j.val),
          (∑ j₂ : Fin m, ∑ t₂ : Fin (blockLen k m j₂.val),
              (starRingEnd ℂ (SeparatedBands.signedVec s z (globalIdx hm hmk j t₁)) *
                  (G (globalIdx hm hmk j t₁) (globalIdx hm hmk j₂ t₂) : ℂ) *
                  SeparatedBands.signedVec s z (globalIdx hm hmk j₂ t₂)
               - SeparatedBands.signedVec s z (globalIdx hm hmk j t₁) *
                  (K (globalIdx hm hmk j t₁) (globalIdx hm hmk j₂ t₂) : ℂ) *
                  SeparatedBands.signedVec s z (globalIdx hm hmk j₂ t₂))) =
          ∑ t₂ : Fin (blockLen k m j.val),
              (starRingEnd ℂ (SeparatedBands.signedVec (s - blockStart k m j.val) z t₁) *
                  (Gblk j t₁ t₂ : ℂ) *
                  SeparatedBands.signedVec (s - blockStart k m j.val) z t₂
               - SeparatedBands.signedVec (s - blockStart k m j.val) z t₁ *
                  (Kblk j t₁ t₂ : ℂ) *
                  SeparatedBands.signedVec (s - blockStart k m j.val) z t₂) := by
        intro t₁
        rw [Finset.sum_eq_single j]
        · apply Finset.sum_congr rfl; intro t₂ _
          have hs1 : SeparatedBands.signedVec s z (globalIdx hm hmk j t₁) =
              SeparatedBands.signedVec (s - blockStart k m j.val) z t₁ := by
            simp only [SeparatedBands.signedVec, hsplit_iff]
          have hs2 : SeparatedBands.signedVec s z (globalIdx hm hmk j t₂) =
              SeparatedBands.signedVec (s - blockStart k m j.val) z t₂ := by
            simp only [SeparatedBands.signedVec, hsplit_iff]
          dsimp only [G, K]
          rw [hs1, hs2, blockDiagMat_apply_globalIdx_same, blockDiagMat_apply_globalIdx_same]
        · intro j₂ _ hne
          apply Finset.sum_eq_zero; intro t₂ _
          dsimp only [G, K]
          rw [blockDiagMat_apply_globalIdx hk hm hmk Gblk j j₂ t₁ t₂,
              blockDiagMat_apply_globalIdx hk hm hmk Kblk j j₂ t₁ t₂]
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [heq_in]
      exact hquad_blk j z
    simp_rw [hblk_quad, ← Finset.sum_mul]
    congr 1
    dsimp only [WeakBands.totalWidth, WeakBands.subBlock]
    exact (sum_fin_eq_sum_blocks hk hm hmk (intervalWidth W.a W.b)).symm
  · have hP0_split : SeparatedBands.targetP0 W.a W.b =
        (∑ j : Fin m, SeparatedBands.targetP0 (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b) +
        (1 / 2) * ∑ i₁ : Fin k, ∑ i₂ : Fin k,
          if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
            endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0 := by
      simp only [SeparatedBands.targetP0, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hg_sum : ∑ i : Fin k, g (intervalWidth W.a W.b i) =
          ∑ j : Fin m, ∑ t : Fin (blockLen k m j.val),
            g (intervalWidth (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b t) :=
        sum_fin_eq_sum_blocks hk hm hmk (fun i => g (intervalWidth W.a W.b i))
      have hpair_split : (∑ i₁ : Fin k, ∑ i₂ : Fin k,
            if i₁ < i₂ then endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) =
          (∑ j : Fin m, ∑ t₁ : Fin (blockLen k m j.val), ∑ t₂ : Fin (blockLen k m j.val),
            if t₁ < t₂ then
              endpointDiff ((W.subBlock hm hmk j).a t₁) ((W.subBlock hm hmk j).b t₁)
                ((W.subBlock hm hmk j).a t₂) ((W.subBlock hm hmk j).b t₂)
            else 0) +
          (∑ i₁ : Fin k, ∑ i₂ : Fin k,
            if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
              endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) := by
        have hpart : (∑ i₁ : Fin k, ∑ i₂ : Fin k,
              if i₁ < i₂ then endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) =
            (∑ i₁ : Fin k, ∑ i₂ : Fin k,
              if blockIdx hk hm i₁ = blockIdx hk hm i₂ ∧ i₁ < i₂ then
                endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) +
            (∑ i₁ : Fin k, ∑ i₂ : Fin k,
              if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
                endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i₁ _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i₂ _
          rcases lt_trichotomy (blockIdx hk hm i₁) (blockIdx hk hm i₂) with hlt | heq | hgt
          · have hlt' : i₁ < i₂ := blockIdx_lt_imp_lt hk hm hmk hlt
            simp [hlt, hlt', hlt.ne]
          · simp [heq]
          · have hnot : ¬ i₁ < i₂ := fun h => not_lt_of_ge (blockIdx_mono hk hm hmk h.le) hgt
            simp [hnot, hgt.ne', not_lt_of_ge hgt.le]
        rw [hpart]
        congr 1
        rw [sum_fin_eq_sum_blocks hk hm hmk]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro t₁ _
        rw [sum_fin_eq_sum_blocks hk hm hmk, Finset.sum_eq_single j]
        · apply Finset.sum_congr rfl; intro t₂ _
          rw [blockIdx_globalIdx, blockIdx_globalIdx]
          have hlt_iff : globalIdx hm hmk j t₁ < globalIdx hm hmk j t₂ ↔ t₁ < t₂ := by
            rw [globalIdx_lt_iff hm hmk j j t₁ t₂]; simp
          simp only [true_and, hlt_iff, WeakBands.subBlock]
        · intro j₂ _ hne
          apply Finset.sum_eq_zero; intro t₂ _
          rw [blockIdx_globalIdx, blockIdx_globalIdx]
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hg_sum, hpair_split]; ring
    have hP_split : SeparatedBands.factorLogSum s W.a W.b L U =
        ∑ j : Fin m, SeparatedBands.factorLogSum (s - blockStart k m j.val)
          (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b (Lblk j) (Ublk j) := by
      dsimp only [SeparatedBands.factorLogSum]
      rw [sum_fin_eq_sum_blocks hk hm hmk]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro t _
      dsimp only [L, U, WeakBands.subBlock]
      rw [blockDiagMat_apply_globalIdx_same, blockDiagMat_apply_globalIdx_same]
      simp only [hsplit_iff]
    have htr_split : G.trace = ∑ j : Fin m, (Gblk j).trace :=
      blockDiagMat_trace hk hm hmk Gblk
    have hsum_blk : ∑ j : Fin m,
          (SeparatedBands.targetP0 (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b -
           SeparatedBands.factorLogSum (s - blockStart k m j.val)
             (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b (Lblk j) (Ublk j) +
           (Gblk j).trace / (2 * Z ^ 2)) ≤
        (W.totalWidth / (2 * Z ^ 2)) *
          (1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) := by
      have hr_sum : ∑ j : Fin m, (W.subBlock hm hmk j).totalWidth = W.totalWidth := by
        dsimp only [WeakBands.totalWidth, WeakBands.subBlock]
        exact (sum_fin_eq_sum_blocks hk hm hmk (intervalWidth W.a W.b)).symm
      calc ∑ j : Fin m,
            (SeparatedBands.targetP0 (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b -
             SeparatedBands.factorLogSum (s - blockStart k m j.val)
               (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b (Lblk j) (Ublk j) +
             (Gblk j).trace / (2 * Z ^ 2))
          ≤ ∑ j : Fin m, ((W.subBlock hm hmk j).totalWidth / (2 * Z ^ 2)) *
              (1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) := by
            apply Finset.sum_le_sum; intro j _
            have hj_le : blockLen k m j.val - 1 ≤ hM_val :=
              (blockLen_sub_one_le hk hM_pos j.val).trans (Nat.div_le_div_right (by omega))
            have hj_leR : ((blockLen k m j.val - 1 : ℕ) : ℝ) ≤ (hM_val : ℝ) :=
              Nat.cast_le.mpr hj_le
            have hsqrt_le : Real.sqrt (2 * Z ^ 2 + ((blockLen k m j.val - 1 : ℕ) : ℝ) ^ 2) ≤
                Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) := by
              apply Real.sqrt_le_sqrt
              have : ((blockLen k m j.val - 1 : ℕ) : ℝ) ^ 2 ≤ (hM_val : ℝ) ^ 2 := by nlinarith
              linarith
            have hfac_le : 1 + ((blockLen k m j.val - 1 : ℕ) : ℝ) *
                  (Real.sqrt (2 * Z ^ 2 + ((blockLen k m j.val - 1 : ℕ) : ℝ) ^ 2) +
                   ((blockLen k m j.val - 1 : ℕ) : ℝ)) ≤
                1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ)) := by
              have hprod : ((blockLen k m j.val - 1 : ℕ) : ℝ) *
                    (Real.sqrt (2 * Z ^ 2 + ((blockLen k m j.val - 1 : ℕ) : ℝ) ^ 2) +
                     ((blockLen k m j.val - 1 : ℕ) : ℝ)) ≤
                  (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ)) :=
                mul_le_mul hj_leR (add_le_add hsqrt_le hj_leR) (by positivity) (Nat.cast_nonneg _)
              linarith
            have hrj_nn : 0 ≤ (W.subBlock hm hmk j).totalWidth / (2 * Z ^ 2) :=
              div_nonneg ((W.subBlock hm hmk j).totalWidth_pos (blockLen_pos hm hmk j.val)).le
                (by positivity)
            exact (hbd_blk j).trans (mul_le_mul_of_nonneg_left hfac_le hrj_nn)
        _ = (W.totalWidth / (2 * Z ^ 2)) *
              (1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) := by
            rw [← Finset.sum_mul, ← Finset.sum_div, hr_sum]
    have hcross := cross_sublist_loss_le W hk hm hmk
    have hlog_m : Real.log (m : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmM)
    have hcross_M : (1 / 2) * (∑ i₁ : Fin k, ∑ i₂ : Fin k,
          if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
            endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) ≤
        (W.totalWidth / 2) * Real.log (M : ℝ) := by
      have hr_nn : 0 ≤ W.totalWidth := (W.totalWidth_pos hk).le
      have h1 : W.totalWidth * Real.log (m : ℝ) ≤ W.totalWidth * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_m hr_nn
      linarith
    rw [hP0_split, hP_split, htr_split, Finset.sum_div]
    have hlhs_rearr : ((∑ j : Fin m, SeparatedBands.targetP0 (W.subBlock hm hmk j).a
            (W.subBlock hm hmk j).b) +
          (1 / 2) * ∑ i₁ : Fin k, ∑ i₂ : Fin k,
            if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
              endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0) -
          (∑ j : Fin m, SeparatedBands.factorLogSum (s - blockStart k m j.val)
            (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b (Lblk j) (Ublk j)) +
          (∑ j : Fin m, (Gblk j).trace / (2 * Z ^ 2)) =
        (∑ j : Fin m, (SeparatedBands.targetP0 (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b -
          SeparatedBands.factorLogSum (s - blockStart k m j.val)
            (W.subBlock hm hmk j).a (W.subBlock hm hmk j).b (Lblk j) (Ublk j) +
          (Gblk j).trace / (2 * Z ^ 2))) +
        (1 / 2) * ∑ i₁ : Fin k, ∑ i₂ : Fin k,
          if blockIdx hk hm i₁ < blockIdx hk hm i₂ then
            endpointDiff (W.a i₁) (W.b i₁) (W.a i₂) (W.b i₂) else 0 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    have hrhs_rearr : (W.totalWidth / (2 * Z ^ 2)) *
          (1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) +
        (W.totalWidth / 2) * Real.log (M : ℝ) =
        (W.totalWidth / 2) * (Real.log (M : ℝ) +
          (1 + (hM_val : ℝ) * (Real.sqrt (2 * Z ^ 2 + (hM_val : ℝ) ^ 2) + (hM_val : ℝ))) / Z ^ 2) := by
      ring
    linarith

/-! ### Part 4.2 · Lifting Real Positive-Definite Factorizations to `NodeData` -/

private def realMat {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  M.map Complex.ofReal

private lemma realMat_conjTranspose {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    (realMat M)ᴴ = realMat Mᵀ := by
  ext i j; simp [realMat]

private lemma realMat_transpose {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    (realMat M)ᵀ = realMat Mᵀ := by
  ext i j; simp [realMat]

private lemma realMat_matConj {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    matConj (realMat M) = realMat M := by
  ext i j; simp [realMat, matConj]

private lemma realMat_mul {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    realMat (A * B) = realMat A * realMat B := by
  ext i j
  simp [realMat, Matrix.mul_apply]

private lemma realMat_sub {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    realMat (A - B) = realMat A - realMat B := by
  ext i j; simp [realMat]

private lemma realMat_one {k : ℕ} :
    realMat (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [realMat, Matrix.one_apply, h]

private lemma realMat_inv {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hdet : IsUnit A.det) :
    (realMat A)⁻¹ = realMat A⁻¹ := by
  have hmul : realMat A * realMat A⁻¹ = 1 := by
    rw [← realMat_mul, Matrix.mul_nonsing_inv A hdet, realMat_one]
  have hunit : IsUnit (realMat A).det := by
    have hdet_eq : (realMat A).det = Complex.ofRealHom A.det :=
      (RingHom.map_det Complex.ofRealHom A).symm
    rw [hdet_eq]
    exact hdet.map Complex.ofRealHom
  calc (realMat A)⁻¹ = (realMat A)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (realMat A)⁻¹ * (realMat A * realMat A⁻¹) := by rw [hmul]
    _ = ((realMat A)⁻¹ * realMat A) * realMat A⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * realMat A⁻¹ := by rw [Matrix.nonsing_inv_mul _ hunit]
    _ = realMat A⁻¹ := Matrix.one_mul _

private lemma realMat_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    (realMat A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsym : Aᵀ = A := hA.isHermitian.eq
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, realMat_conjTranspose, hsym]
  · let xr : Fin k → ℝ := fun i => (x i).re
    let xi : Fin k → ℝ := fun i => (x i).im
    have hquad : star x ⬝ᵥ (realMat A *ᵥ x) =
        ((xr ⬝ᵥ (A *ᵥ xr) + xi ⬝ᵥ (A *ᵥ xi) : ℝ) : ℂ) := by
      have him : ∑ i : Fin k, ∑ j : Fin k, (xr i * A i j * xi j - xi i * A i j * xr j) = 0 := by
        simp_rw [Finset.sum_sub_distrib]
        have hswap : (∑ i : Fin k, ∑ j : Fin k, xi i * A i j * xr j) =
            ∑ i : Fin k, ∑ j : Fin k, xr i * A i j * xi j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hij : A j i = A i j := congrFun (congrFun hsym i) j
          rw [hij]; ring
        rw [hswap, sub_self]
      apply Complex.ext
      · simp only [Complex.ofReal_re, dotProduct, Matrix.mulVec, realMat, Matrix.map_apply,
          Pi.star_apply, Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [xr, xi]; ring
      · simp only [Complex.ofReal_im, dotProduct, Matrix.mulVec, realMat, Matrix.map_apply,
          Pi.star_apply, Finset.mul_sum, Complex.im_sum, Complex.mul_im, Complex.mul_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
        trans (∑ i : Fin k, ∑ j : Fin k, (xr i * A i j * xi j - xi i * A i j * xr j))
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            dsimp only [xr, xi]; ring
        · exact him
    rw [hquad]
    have hpos_of (v : Fin k → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ (A *ᵥ v) := by
      simpa using hA.dotProduct_mulVec_pos hv
    have hnn (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (hpos_of v hv).le
    have hpos : 0 < xr ⬝ᵥ (A *ᵥ xr) + xi ⬝ᵥ (A *ᵥ xi) := by
      by_cases hxr : xr = 0
      · have hxi : xi ≠ 0 := by
          intro h0; apply hx; funext i
          apply Complex.ext
          · exact congrFun hxr i
          · exact congrFun h0 i
        linarith [hnn xr, hpos_of xi hxi]
      · linarith [hpos_of xr hxr, hnn xi]
    rw [Complex.lt_def]
    simp [hpos]

private def nodeDataOfReal {k : ℕ} (G K U Uinv L : Matrix (Fin k) (Fin k) ℝ)
    (μ : Fin k → ℂ)
    (hG : G.PosDef) (hKsym : Kᵀ = K) (hSchur : (G - K * G⁻¹ * K).PosDef)
    (hGU : G = Uinvᵀ * Uinv) (hUinv : U * Uinv = 1)
    (hSchurL : G - K * G⁻¹ * K = Lᵀ * L) : NodeData k where
  G := realMat G
  K := realMat K
  U := realMat U
  L := realMat L
  μ := μ
  hG := realMat_posDef hG
  hKsym := by rw [realMat_transpose, hKsym]
  hSchur := by
    have hGdet : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
    rw [realMat_conjTranspose, hKsym, realMat_matConj, realMat_inv hGdet,
      ← realMat_mul, ← realMat_mul, ← realMat_sub]
    exact realMat_posDef hSchur
  hU := by
    have hUdet : IsUnit U.det :=
      isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
        (by rw [← Matrix.det_mul, hUinv, Matrix.det_one]))
    have hUinv_eq : Uinv = U⁻¹ := by
      calc Uinv = 1 * Uinv := (Matrix.one_mul _).symm
        _ = (U⁻¹ * U) * Uinv := by rw [Matrix.nonsing_inv_mul U hUdet]
        _ = U⁻¹ * (U * Uinv) := Matrix.mul_assoc _ _ _
        _ = U⁻¹ * 1 := by rw [hUinv]
        _ = U⁻¹ := Matrix.mul_one _
    have hUinvU : Uinv * U = 1 := by rw [hUinv_eq]; exact Matrix.nonsing_inv_mul U hUdet
    rw [realMat_conjTranspose, ← realMat_mul, ← realMat_mul]
    have hmat : Uᵀ * G * U = 1 := by
      calc Uᵀ * G * U = Uᵀ * (Uinvᵀ * Uinv) * U := by rw [hGU]
        _ = (Uᵀ * Uinvᵀ) * (Uinv * U) := by simp only [Matrix.mul_assoc]
        _ = (Uinv * U)ᵀ * (Uinv * U) := by rw [Matrix.transpose_mul]
        _ = 1 := by rw [hUinvU, Matrix.transpose_one, Matrix.one_mul]
    rw [hmat, realMat_one]
  hL := by
    have hGdet : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
    rw [realMat_conjTranspose, realMat_conjTranspose, hKsym, realMat_matConj, realMat_inv hGdet,
      ← realMat_mul, ← realMat_mul, ← realMat_mul, ← realMat_sub, hSchurL]

private lemma nodeDataOfReal_energy {k : ℕ} (G K U Uinv L : Matrix (Fin k) (Fin k) ℝ)
    (μ : Fin k → ℂ)
    (hG : G.PosDef) (hKsym : Kᵀ = K) (hSchur : (G - K * G⁻¹ * K).PosDef)
    (hGU : G = Uinvᵀ * Uinv) (hUinv : U * Uinv = 1)
    (hSchurL : G - K * G⁻¹ * K = Lᵀ * L) (v : Fin k → ℂ) :
    (nodeDataOfReal G K U Uinv L μ hG hKsym hSchur hGU hUinv hSchurL).energy v =
      (∑ i : Fin k, ∑ j : Fin k,
        (starRingEnd ℂ (v i) * (G i j : ℂ) * v j - v i * (K i j : ℂ) * v j)).re := by
  simp only [NodeData.energy, nodeDataOfReal, dotProduct, Matrix.mulVec, realMat,
    Matrix.map_apply, Pi.star_apply, Finset.mul_sum, Complex.re_sum, Complex.sub_re,
    Finset.sum_sub_distrib, Complex.star_def, mul_assoc]

private lemma nodeDataOfReal_trace_re {k : ℕ} (G K U Uinv L : Matrix (Fin k) (Fin k) ℝ)
    (μ : Fin k → ℂ)
    (hG : G.PosDef) (hKsym : Kᵀ = K) (hSchur : (G - K * G⁻¹ * K).PosDef)
    (hGU : G = Uinvᵀ * Uinv) (hUinv : U * Uinv = 1)
    (hSchurL : G - K * G⁻¹ * K = Lᵀ * L) :
    (nodeDataOfReal G K U Uinv L μ hG hKsym hSchur hGU hUinv hSchurL).G.trace.re = G.trace := by
  simp [nodeDataOfReal, realMat, Matrix.trace, Matrix.diag, Complex.re_sum]

/-! ### Part 4.3 · Single-Block Orbit Decomposition and Local `nodeCost` Bound -/

/-- Global embedding-independent tie-breaking ranks `rkL, rkU : Fin J.length → ℕ` for a band list `J`:
`rkL` orders by `(p_i)⁻¹` (strictly respecting `(p_i)⁻¹ < (p_j)⁻¹`), and
`rkU` orders by `(q_i)⁻¹` (strictly respecting `(q_i)⁻¹ < (q_j)⁻¹`). -/
private lemma exists_global_ranks {G : Type*} (J : List (BandPiece G)) :
    ∃ (rkL rkU : Fin J.length → ℕ),
      Function.Injective rkL ∧
      Function.Injective rkU ∧
      (∀ i k, rkL i < rkL k → ((J.get i).p)⁻¹ ≤ ((J.get k).p)⁻¹) ∧
      (∀ i k, rkU i < rkU k → ((J.get i).q)⁻¹ ≤ ((J.get k).q)⁻¹) ∧
      (∀ i k, ((J.get i).p)⁻¹ < ((J.get k).p)⁻¹ → rkL i < rkL k) ∧
      (∀ i k, ((J.get i).q)⁻¹ < ((J.get k).q)⁻¹ → rkU i < rkU k) := by
  have build (val : Fin J.length → ℝ) :
      ∃ rk : Fin J.length → ℕ,
        Function.Injective rk ∧
        (∀ i k, rk i < rk k → val i ≤ val k) ∧
        (∀ i k, val i < val k → rk i < rk k) := by
    let key : Fin J.length → ℝ ×ₗ Fin J.length := fun i => toLex (val i, i)
    have hkey_inj : Function.Injective key := fun i j h => by
      have h' : (val i, i) = (val j, j) := toLex.injective h
      exact (Prod.mk.inj h').2
    let S : Finset (ℝ ×ₗ Fin J.length) := Finset.univ.image key
    have hcard : S.card = J.length := by
      rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_fin]
    let e := S.orderIsoOfFin hcard
    let rk : Fin J.length → ℕ := fun i =>
      (e.symm ⟨key i, Finset.mem_image_of_mem key (Finset.mem_univ i)⟩).val
    refine ⟨rk, ?_, ?_, ?_⟩
    · intro i j hij
      have h1 : e.symm ⟨key i, Finset.mem_image_of_mem key (Finset.mem_univ i)⟩ =
          e.symm ⟨key j, Finset.mem_image_of_mem key (Finset.mem_univ j)⟩ := Fin.ext hij
      have h2 := congrArg Subtype.val (e.symm.injective h1)
      exact hkey_inj h2
    · intro i k hik
      have hlt : e.symm ⟨key i, Finset.mem_image_of_mem key (Finset.mem_univ i)⟩ <
          e.symm ⟨key k, Finset.mem_image_of_mem key (Finset.mem_univ k)⟩ := hik
      have hkey_lt : key i < key k := by
        simpa using (e.symm.lt_iff_lt).mp hlt
      rcases Prod.Lex.lt_iff.mp hkey_lt with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le
    · intro i k hik
      have hkey_lt : key i < key k := Prod.Lex.lt_iff.mpr (Or.inl hik)
      have hsub : (⟨key i, Finset.mem_image_of_mem key (Finset.mem_univ i)⟩ : S) <
          ⟨key k, Finset.mem_image_of_mem key (Finset.mem_univ k)⟩ := hkey_lt
      exact (e.symm.lt_iff_lt).mpr hsub
  obtain ⟨rkL, hLi, hLm, hLs⟩ := build (fun i => ((J.get i).p)⁻¹)
  obtain ⟨rkU, hUi, hUm, hUs⟩ := build (fun i => ((J.get i).q)⁻¹)
  exact ⟨rkL, rkU, hLi, hUi, hLm, hUm, hLs, hUs⟩

/-- Helper: a downward-closed subset of `Fin k` of cardinality `s` is `{ t : Fin k | t.val < s }`. -/
private lemma fin_downward_closed_eq_lt {k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (hdown : ∀ {a b : Fin k}, a < b → P b → P a) :
    ∀ t : Fin k, P t ↔ t.val < (Finset.univ.filter P).card := by
  let S := Finset.univ.filter P
  have hS_eq : S = Finset.univ.filter (fun t : Fin k => t.val < S.card) := by
    by_contra hne
    have hnot : ¬ (∀ t : Fin k, t ∈ S ↔ t.val < S.card) := by
      intro hall; apply hne; ext t; simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hall t
    have hcard_lt : (Finset.univ.filter (fun t : Fin k => t.val < S.card)).card = S.card := by
      have hS_le : S.card ≤ k := (Finset.card_le_univ S).trans (Fintype.card_fin k).le
      let e : Fin S.card ≃ { t : Fin k // t.val < S.card } :=
        { toFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hS_le⟩, i.isLt⟩
          invFun := fun t => ⟨t.1.val, t.2⟩
          left_inv := fun i => by ext; rfl
          right_inv := fun t => by ext; rfl }
      rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
    have hex : ∃ a ∈ S, ¬ a.val < S.card := by
      by_contra hsub
      push Not at hsub
      have hss : S ⊆ Finset.univ.filter (fun t : Fin k => t.val < S.card) := fun t ht =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, hsub t ht⟩
      exact hne (Finset.eq_of_subset_of_card_le hss hcard_lt.le)
    obtain ⟨a, haS, ha_ge⟩ := hex
    have hge : S.card ≤ a.val := not_lt.mp ha_ge
    have hPa : P a := (Finset.mem_filter.mp haS).2
    have hsub2 : Finset.univ.filter (fun t : Fin k => t.val ≤ a.val) ⊆ S := fun t ht => by
      have htle : t.val ≤ a.val := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
      rcases lt_or_eq_of_le htle with hlt | heq
      · exact hdown hlt hPa
      · rwa [Fin.ext heq]
    have hcard2 : a.val + 1 ≤ (Finset.univ.filter (fun t : Fin k => t.val ≤ a.val)).card := by
      let e : Fin (a.val + 1) ≃ { t : Fin k // t.val ≤ a.val } :=
        { toFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt a.isLt⟩, Nat.lt_succ_iff.mp i.isLt⟩
          invFun := fun t => ⟨t.1.val, Nat.lt_succ_of_le t.2⟩
          left_inv := fun i => by ext; rfl
          right_inv := fun t => by ext; rfl }
      rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
    have hcard_le := Finset.card_le_card hsub2
    omega
  intro t
  have hmem : t ∈ S ↔ t ∈ Finset.univ.filter (fun t : Fin k => t.val < S.card) := by
    conv_lhs => rw [hS_eq]
  simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hmem

/-- Single-signal orbit construction: for any fixed embedding `σ : K →+* ℂ`, signal `sig : X → 𝓞 K`,
band list `J` with `0 < J.length`, `DisjointInteriors J`, `∀ i, q_i < p_i`, parameters `M ≥ 1`, `Z > 0`,
and global rank functions `rkL, rkU` respecting strict inequalities in `p⁻¹` and `q⁻¹`,
constructs `N : NodeData J.length` satisfying the triangular support, positive real diagonal, and
the local divided-list `nodeCost` upper bound of `spectral-main.tex` lines 5814–5816. -/
private lemma exists_orbit_nodeData {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
    {X : Type} [Fintype X] [Nonempty X] {A : Env X}
    (sec : Sector) (sig : X → 𝓞 K) (hsig : A.Typed sec sig)
    (J : List (BandPiece (K ≃ₐ[ℚ] K))) (hJ_ne : 0 < J.length)
    (hdisj : DisjointInteriors J) (hpos : ∀ i : Fin J.length, (J.get i).q < (J.get i).p)
    (top : Fin J.length → ℝ)
    (rkL rkU : Fin J.length → ℕ)
    (hLs : ∀ i k, ((J.get i).p)⁻¹ < ((J.get k).p)⁻¹ → rkL i < rkL k)
    (hUs : ∀ i k, ((J.get i).q)⁻¹ < ((J.get k).q)⁻¹ → rkU i < rkU k)
    (σ : K →+* ℂ) {M : ℕ} (hM : 1 ≤ M) {Z : ℝ} (hZ : 0 < Z) :
    let B : MatrixBlock K A :=
      { m := J.length
        hm := hJ_ne
        sec := sec
        sig := fun i x => (J.get i).label • sig x
        typed := fun i _ _ h => congrArg ((J.get i).label • ·) (hsig h)
        l := fun i => ((J.get i).p)⁻¹
        u := fun i => ((J.get i).q)⁻¹
        hl_pos := fun i => inv_pos.mpr (J.get i).hp_pos
        hlu := fun i => inv_strictAnti₀ (J.get i).hq_pos (hpos i)
        top := top }
    ∃ N : NodeData J.length,
      (∀ i k, N.L i k ≠ 0 → rkL k ≤ rkL i) ∧
      (∀ i k, N.U i k ≠ 0 → rkU i ≤ rkU k) ∧
      (∀ i, ∃ l : ℝ, 0 < l ∧ N.L i i = (l : ℂ)) ∧
      (∀ i, ∃ u : ℝ, 0 < u ∧ N.U i i = (u : ℂ)) ∧
      B.nodeCost σ N ≤
        A_c (conjAction σ) J +
        (R J / 2) * (Real.log ((M : ℝ) * Z ^ 2) +
          (1 + (hSublists J.length M : ℝ) *
            (Real.sqrt (2 * Z ^ 2 + (hSublists J.length M : ℝ) ^ 2) +
              (hSublists J.length M : ℝ))) / Z ^ 2 - 1) +
        (1 / (2 * Z ^ 2)) * ∑ i : Fin J.length, (J.get i).width *
          𝔼 x : X, Complex.normSq
            (σ (((J.get i).label • sig x : 𝓞 K) : K) -
              𝔼 a : X, σ (((J.get i).label • sig a : 𝓞 K) : K)) := by
  intro B
  let c : (K ≃ₐ[ℚ] K) → (K ≃ₐ[ℚ] K) := conjAction σ
  have hc_invol : ∀ g, c (c g) = g := conjAction_invol σ
  have hc_free : ∀ g, c g ≠ g := conjAction_free σ
  let pairOf : (K ≃ₐ[ℚ] K) → Finset (K ≃ₐ[ℚ] K) := fun g => {g, c g}
  have hpair_eq : ∀ g₁ g₂, pairOf g₁ = pairOf g₂ ↔ g₁ = g₂ ∨ g₁ = c g₂ := fun g₁ g₂ => by
    constructor
    · intro h
      have hmem : g₁ ∈ pairOf g₂ := by
        rw [← h]; exact Finset.mem_insert_self g₁ _
      simpa only [pairOf, Finset.mem_insert, Finset.mem_singleton] using hmem
    · rintro (rfl | rfl)
      · rfl
      · ext x; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton, hc_invol]; tauto
  let orbSet : Finset (Finset (K ≃ₐ[ℚ] K)) :=
    Finset.univ.image (fun i : Fin J.length => pairOf (J.get i).label)
  let OrbIdx := { P // P ∈ orbSet }
  let orbitOf : Fin J.length → OrbIdx := fun i =>
    ⟨pairOf (J.get i).label, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let rep : OrbIdx → (K ≃ₐ[ℚ] K) := fun P =>
    (J.get (Finset.mem_image.mp P.2).choose).label
  have hrep_pair : ∀ P : OrbIdx, pairOf (rep P) = P.1 := fun P =>
    (Finset.mem_image.mp P.2).choose_spec.2
  have horb_iff : ∀ (i : Fin J.length) (P : OrbIdx),
      orbitOf i = P ↔ (J.get i).label = rep P ∨ (J.get i).label = c (rep P) := fun i P => by
    rw [Subtype.ext_iff]
    change pairOf (J.get i).label = P.1 ↔ _
    rw [← hrep_pair P, hpair_eq]
  let orbElems : OrbIdx → Finset (Fin J.length) := fun P =>
    Finset.univ.filter (fun i => orbitOf i = P)
  have horb_ne : ∀ P : OrbIdx, 0 < (orbElems P).card := fun P => by
    refine Finset.card_pos.mpr ⟨(Finset.mem_image.mp P.2).choose, ?_⟩
    simp only [orbElems, Finset.mem_filter, Finset.mem_univ, true_and, horb_iff, rep, true_or]
  let orbDim : OrbIdx → ℕ := fun P => (orbElems P).card
  let signedLeft (P : OrbIdx) (i : Fin J.length) : ℝ :=
    if (J.get i).label = c (rep P) then -(J.get i).p else (J.get i).q
  have hsigned_inj (P : OrbIdx) : Set.InjOn (signedLeft P) (orbElems P : Set (Fin J.length)) := by
    intro i hi j hj heq
    by_contra hne
    have hi' : (J.get i).label = rep P ∨ (J.get i).label = c (rep P) :=
      (horb_iff i P).mp (Finset.mem_filter.mp hi).2
    have hj' : (J.get j).label = rep P ∨ (J.get j).label = c (rep P) :=
      (horb_iff j P).mp (Finset.mem_filter.mp hj).2
    dsimp only [signedLeft] at heq
    split_ifs at heq with h1 h2 h2
    · have hlbl : (J.get i).label = (J.get j).label := h1.trans h2.symm
      have hp : (J.get i).p = (J.get j).p := by linarith
      rcases hdisj i j hne hlbl with hle | hle
      · linarith [hpos j]
      · linarith [hpos i]
    · linarith [(J.get i).hp_pos, (J.get j).hq_pos]
    · linarith [(J.get i).hq_pos, (J.get j).hp_pos]
    · have hi_rep : (J.get i).label = rep P := hi'.resolve_right h1
      have hj_rep : (J.get j).label = rep P := hj'.resolve_right h2
      have hlbl : (J.get i).label = (J.get j).label := hi_rep.trans hj_rep.symm
      rcases hdisj i j hne hlbl with hle | hle
      · linarith [hpos i]
      · linarith [hpos j]
  -- Sort each orbit's elements by `signedLeft P`.
  let orbImg (P : OrbIdx) : Finset ℝ := (orbElems P).image (signedLeft P)
  have horbImg_card (P : OrbIdx) : (orbImg P).card = orbDim P :=
    Finset.card_image_of_injOn (hsigned_inj P)
  let eImg (P : OrbIdx) : Fin (orbDim P) ≃o orbImg P :=
    (orbImg P).orderIsoOfFin (horbImg_card P)
  let eVal (P : OrbIdx) : { i : Fin J.length // i ∈ orbElems P } ≃ orbImg P :=
    Equiv.ofBijective
      (fun x => ⟨signedLeft P x.1, Finset.mem_image_of_mem _ x.2⟩)
      ⟨fun x y h => Subtype.ext (hsigned_inj P x.2 y.2 (congrArg Subtype.val h)),
       fun y => by
         obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp y.2
         exact ⟨⟨i, hi⟩, Subtype.ext heq⟩⟩
  let eOrb (P : OrbIdx) : Fin (orbDim P) ≃ { i : Fin J.length // i ∈ orbElems P } :=
    (eImg P).toEquiv.trans (eVal P).symm
  have heOrb_signed (P : OrbIdx) (t : Fin (orbDim P)) :
      signedLeft P (eOrb P t).1 = (eImg P t).1 := by
    have h := congrArg Subtype.val ((eVal P).apply_symm_apply (eImg P t))
    exact h
  have heOrb_strictMono (P : OrbIdx) :
      StrictMono (fun t : Fin (orbDim P) => signedLeft P (eOrb P t).1) := fun t₁ t₂ hlt => by
    dsimp only
    rw [heOrb_signed, heOrb_signed]
    exact (eImg P).strictMono hlt
  let sOrb (P : OrbIdx) : ℕ :=
    (Finset.univ.filter (fun t : Fin (orbDim P) => (J.get (eOrb P t).1).label = c (rep P))).card
  have hsOrb_iff (P : OrbIdx) (t : Fin (orbDim P)) :
      t.val < sOrb P ↔ (J.get (eOrb P t).1).label = c (rep P) := by
    refine (fin_downward_closed_eq_lt
      (fun t : Fin (orbDim P) => (J.get (eOrb P t).1).label = c (rep P)) ?_ t).symm
    intro a b hab hb
    have hlt := heOrb_strictMono P hab
    dsimp only [signedLeft] at hlt
    simp only [hb, ↓reduceIte] at hlt
    by_contra ha
    simp only [ha, ↓reduceIte] at hlt
    linarith [(J.get (eOrb P a).1).hq_pos, (J.get (eOrb P b).1).hp_pos]
  have hsOrb_rep (P : OrbIdx) (t : Fin (orbDim P)) (hge : ¬ t.val < sOrb P) :
      (J.get (eOrb P t).1).label = rep P := by
    have hne : (J.get (eOrb P t).1).label ≠ c (rep P) := mt (hsOrb_iff P t).mpr hge
    exact ((horb_iff (eOrb P t).1 P).mp (Finset.mem_filter.mp (eOrb P t).2).2).resolve_right hne
  -- Build `WeakBands (orbDim P)` for each orbit `P`.
  let WOrb (P : OrbIdx) : WeakBands (orbDim P) :=
    { a := fun t => if t.val < sOrb P then -(J.get (eOrb P t).1).p else (J.get (eOrb P t).1).q
      b := fun t => if t.val < sOrb P then -(J.get (eOrb P t).1).q else (J.get (eOrb P t).1).p
      hab := fun t => by split_ifs <;> linarith [hpos (eOrb P t).1]
      hweak := fun t₁ t₂ hlt => by
        have hne : (eOrb P t₁).1 ≠ (eOrb P t₂).1 := fun h => hlt.ne ((eOrb P).injective (Subtype.ext h))
        have hs_lt := heOrb_strictMono P hlt
        dsimp only [signedLeft] at hs_lt
        by_cases h1 : t₁.val < sOrb P <;> by_cases h2 : t₂.val < sOrb P
        · have hl1 := (hsOrb_iff P t₁).mp h1
          have hl2 := (hsOrb_iff P t₂).mp h2
          simp only [h1, h2, ↓reduceIte]
          simp only [hl1, hl2, ↓reduceIte] at hs_lt
          rcases hdisj _ _ hne (hl1.trans hl2.symm) with hle | hle
          · linarith [hpos (eOrb P t₂).1]
          · linarith
        · simp only [h1, h2, ↓reduceIte]
          linarith [(J.get (eOrb P t₁).1).hq_pos, (J.get (eOrb P t₂).1).hq_pos]
        · omega
        · have hl1 := hsOrb_rep P t₁ h1
          have hl2 := hsOrb_rep P t₂ h2
          have hn1 : (J.get (eOrb P t₁).1).label ≠ c (rep P) := mt (hsOrb_iff P t₁).mpr h1
          have hn2 : (J.get (eOrb P t₂).1).label ≠ c (rep P) := mt (hsOrb_iff P t₂).mpr h2
          simp only [h1, h2, ↓reduceIte]
          simp only [hn1, hn2, ↓reduceIte] at hs_lt
          rcases hdisj _ _ hne (hl1.trans hl2.symm) with hle | hle
          · exact hle
          · linarith [hpos (eOrb P t₂).1] }
  -- Apply `lem_A7_divided_symm` on each orbit `P`.
  have horb_le (P : OrbIdx) : orbDim P ≤ J.length :=
    (Finset.card_le_univ (orbElems P)).trans (Fintype.card_fin J.length).le
  have hA7 := fun P : OrbIdx =>
    lem_A7_divided_symm (WOrb P) (horb_ne P) (sOrb P) hM (horb_le P) hZ
  choose G_o K_o U_o Uinv_o L_o hG_o hKsym_o hSchur_o hGU_o hUinv_o hSchurL_o
    hUsupp_o hLsupp_o hUpos_o hLpos_o hquad_o hbd_o using hA7
  -- Mean vector `μ_o P` on orbit `P` and scaled `NodeData` `nd_o P`.
  let μ0 (P : OrbIdx) : ℂ := 𝔼 x : X, σ ((rep P) ((sig x : 𝓞 K) : K))
  let μ_o (P : OrbIdx) : Fin (orbDim P) → ℂ := fun t =>
    if t.val < sOrb P then starRingEnd ℂ (μ0 P) else μ0 P
  let ndRaw (P : OrbIdx) : NodeData (orbDim P) :=
    nodeDataOfReal (G_o P) (K_o P) (U_o P) (Uinv_o P) (L_o P) (μ_o P)
      (hG_o P) (hKsym_o P) (hSchur_o P) (hGU_o P) (hUinv_o P) (hSchurL_o P)
  have hZinv_pos : 0 < (Z ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hZ)
  let nd_o (P : OrbIdx) : NodeData (orbDim P) := (ndRaw P).scale (Z ^ 2)⁻¹ hZinv_pos
  -- Partition equivalence `(Σ P : OrbIdx, Fin (orbDim P)) ≃ Fin J.length`.
  have hleft_aux : ∀ (P₁ P₂ : OrbIdx) (t : Fin (orbDim P₂))
      (h : P₁ = P₂) (hm : (eOrb P₂ t).1 ∈ orbElems P₁),
      (⟨P₁, (eOrb P₁).symm ⟨(eOrb P₂ t).1, hm⟩⟩ : Σ P : OrbIdx, Fin (orbDim P)) = ⟨P₂, t⟩ := by
    rintro P₁ P₂ t rfl hm
    exact congrArg (Sigma.mk P₁) ((eOrb P₁).symm_apply_apply t)
  let partEquiv : (Σ P : OrbIdx, Fin (orbDim P)) ≃ Fin J.length :=
    { toFun := fun ⟨P, t⟩ => (eOrb P t).1
      invFun := fun i =>
        ⟨orbitOf i, (eOrb (orbitOf i)).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩⟩
      left_inv := fun ⟨P, t⟩ =>
        hleft_aux (orbitOf (eOrb P t).1) P t (Finset.mem_filter.mp (eOrb P t).2).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      right_inv := fun i =>
        congrArg Subtype.val ((eOrb (orbitOf i)).apply_symm_apply _) }
  let N : NodeData J.length := NodeData.blockSum partEquiv nd_o
  refine ⟨N, ?_, ?_, ?_, ?_, ?_⟩
  · -- Lower-triangular support of `N.L` with respect to `rkL`.
    intro i₁ i₂ hne
    let s₁ := partEquiv.symm i₁
    let s₂ := partEquiv.symm i₂
    have hi₁ : partEquiv s₁ = i₁ := partEquiv.apply_symm_apply i₁
    have hi₂ : partEquiv s₂ = i₂ := partEquiv.apply_symm_apply i₂
    rw [← hi₁, ← hi₂] at hne ⊢
    dsimp only [N, NodeData.blockSum] at hne
    by_cases hP : s₁.1 = s₂.1
    · rcases s₁ with ⟨P₁, t₁⟩; rcases s₂ with ⟨P₂, t₂⟩
      dsimp only at hP; subst hP
      rw [directSumMat_apply_eq] at hne
      dsimp only [nd_o, NodeData.scale, ndRaw, nodeDataOfReal, realMat,
        Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hne
      have hLne : L_o P₁ t₁ t₂ ≠ 0 := fun h0 => hne (by simp [h0])
      rcases hLsupp_o P₁ t₁ t₂ hLne with rfl | hord
      · exact le_rfl
      · rcases hord with ⟨h1, h2, hlt⟩ | ⟨h1, h2, hlt⟩
        · have hw := (WOrb P₁).hweak t₂ t₁ hlt
          dsimp only [WOrb] at hw
          simp only [h1, h2, ↓reduceIte] at hw
          have hp_lt : (J.get (eOrb P₁ t₁).1).p < (J.get (eOrb P₁ t₂).1).p :=
            lt_of_le_of_lt (by linarith) (hpos (eOrb P₁ t₂).1)
          exact (hLs _ _ (inv_strictAnti₀ (J.get _).hp_pos hp_lt)).le
        · have hw := (WOrb P₁).hweak t₁ t₂ hlt
          dsimp only [WOrb] at hw
          simp only [not_lt.mpr h1, not_lt.mpr h2, ↓reduceIte] at hw
          have hp_lt : (J.get (eOrb P₁ t₁).1).p < (J.get (eOrb P₁ t₂).1).p :=
            lt_of_le_of_lt hw (hpos (eOrb P₁ t₂).1)
          exact (hLs _ _ (inv_strictAnti₀ (J.get _).hp_pos hp_lt)).le
    · rw [directSumMat_apply_ne partEquiv _ hP] at hne
      exact absurd rfl hne
  · -- Upper-triangular support of `N.U` with respect to `rkU`.
    intro i₁ i₂ hne
    let s₁ := partEquiv.symm i₁
    let s₂ := partEquiv.symm i₂
    have hi₁ : partEquiv s₁ = i₁ := partEquiv.apply_symm_apply i₁
    have hi₂ : partEquiv s₂ = i₂ := partEquiv.apply_symm_apply i₂
    rw [← hi₁, ← hi₂] at hne ⊢
    dsimp only [N, NodeData.blockSum] at hne
    by_cases hP : s₁.1 = s₂.1
    · rcases s₁ with ⟨P₁, t₁⟩; rcases s₂ with ⟨P₂, t₂⟩
      dsimp only at hP; subst hP
      rw [directSumMat_apply_eq] at hne
      dsimp only [nd_o, NodeData.scale, ndRaw, nodeDataOfReal, realMat,
        Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hne
      have hUne : U_o P₁ t₁ t₂ ≠ 0 := fun h0 => hne (by simp [h0])
      rcases hUsupp_o P₁ t₁ t₂ hUne with rfl | hord
      · exact le_rfl
      · rcases hord with ⟨h1, h2, hlt⟩ | ⟨h1, h2, hlt⟩
        · have hw := (WOrb P₁).hweak t₁ t₂ hlt
          dsimp only [WOrb] at hw
          simp only [h1, h2, ↓reduceIte] at hw
          have hq_lt : (J.get (eOrb P₁ t₂).1).q < (J.get (eOrb P₁ t₁).1).q :=
            lt_of_lt_of_le (hpos (eOrb P₁ t₂).1) (by linarith)
          exact (hUs _ _ (inv_strictAnti₀ (J.get _).hq_pos hq_lt)).le
        · have hw := (WOrb P₁).hweak t₂ t₁ hlt
          dsimp only [WOrb] at hw
          simp only [not_lt.mpr h2, not_lt.mpr h1, ↓reduceIte] at hw
          have hq_lt : (J.get (eOrb P₁ t₂).1).q < (J.get (eOrb P₁ t₁).1).q :=
            lt_of_lt_of_le (hpos (eOrb P₁ t₂).1) hw
          exact (hUs _ _ (inv_strictAnti₀ (J.get _).hq_pos hq_lt)).le
    · rw [directSumMat_apply_ne partEquiv _ hP] at hne
      exact absurd rfl hne
  · -- Positive real diagonal of `N.L`.
    intro i
    let s := partEquiv.symm i
    have hi : partEquiv s = i := partEquiv.apply_symm_apply i
    rw [← hi]
    refine ⟨Real.sqrt (Z ^ 2)⁻¹ * L_o s.1 s.2 s.2,
      mul_pos (Real.sqrt_pos.mpr hZinv_pos) (hLpos_o s.1 s.2), ?_⟩
    rcases s with ⟨P, t⟩
    simp only [N, NodeData.blockSum, directSumMat_apply_eq, nd_o, NodeData.scale, ndRaw,
      nodeDataOfReal, realMat, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      Complex.ofReal_mul]
  · -- Positive real diagonal of `N.U`.
    intro i
    let s := partEquiv.symm i
    have hi : partEquiv s = i := partEquiv.apply_symm_apply i
    rw [← hi]
    refine ⟨(Real.sqrt (Z ^ 2)⁻¹)⁻¹ * U_o s.1 s.2 s.2,
      mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hZinv_pos)) (hUpos_o s.1 s.2), ?_⟩
    rcases s with ⟨P, t⟩
    simp only [N, NodeData.blockSum, directSumMat_apply_eq, nd_o, NodeData.scale, ndRaw,
      nodeDataOfReal, realMat, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      Complex.ofReal_mul, Complex.ofReal_inv]
  · -- Local `nodeCost` upper bound via orbit decomposition + `lem_A7_divided_local_algebra`!
    -- Step 1: Identify `B.pVal`, `B.qVal`, `Real.sqrt (Z^2)⁻¹ = Z⁻¹`.
    have hpVal (i : Fin J.length) : B.pVal i = (J.get i).p := inv_inv _
    have hqVal (i : Fin J.length) : B.qVal i = (J.get i).q := inv_inv _
    have hsqrt_Z : Real.sqrt (Z ^ 2)⁻¹ = Z⁻¹ := by
      rw [Real.sqrt_inv, Real.sqrt_sq hZ.le]
    -- Step 2: Variance of each orbit `P`, and equality with per-piece variances.
    let varP (P : OrbIdx) : ℝ :=
      𝔼 x : X, Complex.normSq (σ ((rep P) ((sig x : 𝓞 K) : K)) - μ0 P)
    have hvar_piece (P : OrbIdx) (t : Fin (orbDim P)) :
        𝔼 x : X, Complex.normSq
            (σ (((J.get (eOrb P t).1).label • sig x : 𝓞 K) : K) -
              𝔼 a : X, σ (((J.get (eOrb P t).1).label • sig a : 𝓞 K) : K)) =
          varP P := by
      by_cases ht : t.val < sOrb P
      · have hlbl : (J.get (eOrb P t).1).label = c (rep P) := (hsOrb_iff P t).mp ht
        have hconj (x : X) :
            σ (((J.get (eOrb P t).1).label • sig x : 𝓞 K) : K) =
              starRingEnd ℂ (σ ((rep P) ((sig x : 𝓞 K) : K))) := by
          change σ ((J.get (eOrb P t).1).label ((sig x : 𝓞 K) : K)) = _
          rw [hlbl]
          exact conjAut_spec σ ((rep P) ((sig x : 𝓞 K) : K))
        have hmean : (𝔼 a : X, σ (((J.get (eOrb P t).1).label • sig a : 𝓞 K) : K)) =
            starRingEnd ℂ (μ0 P) := by
          simp_rw [hconj, μ0, Finset.expect_eq_sum_div_card]
          rw [map_div₀, map_sum, map_natCast]
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [hconj x, hmean, ← map_sub, Complex.normSq_conj]
      · have hlbl : (J.get (eOrb P t).1).label = rep P := hsOrb_rep P t ht
        refine Finset.expect_congr rfl fun x _ => ?_
        have hpt (a : X) :
            σ (((J.get (eOrb P t).1).label • sig a : 𝓞 K) : K) =
              σ ((rep P) ((sig a : 𝓞 K) : K)) := by
          change σ ((J.get (eOrb P t).1).label ((sig a : 𝓞 K) : K)) = _
          rw [hlbl]
        simp_rw [hpt]; rfl
    -- Step 3: Compute the energy and trace contribution of each orbit `P`.
    have hener_orb (P : OrbIdx) :
        (𝔼 x : X, (nd_o P).energy
          ((fun t => σ ((B.sig (partEquiv ⟨P, t⟩) x : 𝓞 K) : K)) - (nd_o P).μ)) =
        (Z ^ 2)⁻¹ * ((WOrb P).totalWidth * varP P) := by
      have hpt (x : X) :
          (nd_o P).energy
            ((fun t => σ ((B.sig (partEquiv ⟨P, t⟩) x : 𝓞 K) : K)) - (nd_o P).μ) =
          (Z ^ 2)⁻¹ * ((WOrb P).totalWidth *
            Complex.normSq (σ ((rep P) ((sig x : 𝓞 K) : K)) - μ0 P)) := by
        dsimp only [nd_o]
        rw [NodeData.scale_energy]
        congr 1
        dsimp only [ndRaw]
        rw [nodeDataOfReal_energy]
        have hvec : (fun t => σ ((B.sig (partEquiv ⟨P, t⟩) x : 𝓞 K) : K)) - μ_o P =
            SeparatedBands.signedVec (sOrb P) (σ ((rep P) ((sig x : 𝓞 K) : K)) - μ0 P) := by
          funext t
          dsimp only [Pi.sub_apply, B, partEquiv, Equiv.coe_fn_mk, μ_o, SeparatedBands.signedVec]
          by_cases ht : t.val < sOrb P
          · simp only [ht, ↓reduceIte]
            have hlbl : (J.get (eOrb P t).1).label = c (rep P) := (hsOrb_iff P t).mp ht
            change σ ((J.get (eOrb P t).1).label ((sig x : 𝓞 K) : K)) - starRingEnd ℂ (μ0 P) = _
            rw [hlbl]
            dsimp only [c, conjAction]
            rw [AlgEquiv.mul_apply, conjAut_spec σ ((rep P) ((sig x : 𝓞 K) : K)), map_sub]
            rfl
          · simp only [ht, ↓reduceIte]
            have hlbl : (J.get (eOrb P t).1).label = rep P := hsOrb_rep P t ht
            change σ ((J.get (eOrb P t).1).label ((sig x : 𝓞 K) : K)) - μ0 P = _
            rw [hlbl]
        change (∑ i, ∑ j, (starRingEnd ℂ (((fun t => σ ((B.sig (partEquiv ⟨P, t⟩) x : 𝓞 K) : K)) - μ_o P) i) *
            (G_o P i j : ℂ) * ((fun t => σ ((B.sig (partEquiv ⟨P, t⟩) x : 𝓞 K) : K)) - μ_o P) j -
          ((fun t => σ ((B.sig (partEquiv ⟨P, t⟩) x : 𝓞 K) : K)) - μ_o P) i *
            (K_o P i j : ℂ) * ((fun t => σ ((B.sig (partEquiv ⟨P, t⟩) x : 𝓞 K) : K)) - μ_o P) j)).re = _
        rw [hvec]
        exact hquad_o P _
      simp_rw [hpt, ← Finset.mul_expect]; rfl
    have htr_orb (P : OrbIdx) : (nd_o P).G.trace.re = (Z ^ 2)⁻¹ * (G_o P).trace := by
      dsimp only [nd_o]
      rw [NodeData.scale_trace_re _ hZinv_pos]
      exact congrArg _ (nodeDataOfReal_trace_re ..)
    -- Step 4: Identify `A_c`-part of each orbit `P` with `(1/2) * ∑ singleTerm - (1/2) * ∑_{t₁ < t₂} endpointDiff`.
    let A0_orb (P : OrbIdx) : ℝ :=
      (1 / 2) * ∑ t : Fin (orbDim P), singleTerm (J.get (eOrb P t).1) -
      (1 / 2) * ∑ t₁ : Fin (orbDim P), ∑ t₂ : Fin (orbDim P),
        if t₁ < t₂ then
          endpointDiff ((WOrb P).a t₁) ((WOrb P).b t₁) ((WOrb P).a t₂) ((WOrb P).b t₂)
        else 0
    have hA0_sum : ∑ P : OrbIdx, A0_orb P = A_c c J := by
      have hend_eq (P : OrbIdx) (t₁ t₂ : Fin (orbDim P)) (hlt : t₁ < t₂) :
          endpointDiff ((WOrb P).a t₁) ((WOrb P).b t₁) ((WOrb P).a t₂) ((WOrb P).b t₂) =
          if (J.get (eOrb P t₁).1).label = (J.get (eOrb P t₂).1).label then
            sameKernel (J.get (eOrb P t₁).1) (J.get (eOrb P t₂).1)
          else
            conjKernel (J.get (eOrb P t₁).1) (J.get (eOrb P t₂).1) := by
        by_cases h1 : t₁.val < sOrb P <;> by_cases h2 : t₂.val < sOrb P
        · have hl1 := (hsOrb_iff P t₁).mp h1
          have hl2 := (hsOrb_iff P t₂).mp h2
          simp only [hl1.trans hl2.symm, ↓reduceIte]
          have hw := (WOrb P).hweak t₁ t₂ hlt
          dsimp only [WOrb] at hw ⊢
          simp only [h1, h2, ↓reduceIte] at hw ⊢
          rw [sameKernel_comm, sameKernel_eq_endpointDiff_of_le (by linarith)]
          unfold endpointDiff
          have ha1 : -(J.get (eOrb P t₂).1).q - -(J.get (eOrb P t₁).1).p =
              (J.get (eOrb P t₁).1).p - (J.get (eOrb P t₂).1).q := by ring
          have ha2 : -(J.get (eOrb P t₂).1).q - -(J.get (eOrb P t₁).1).q =
              (J.get (eOrb P t₁).1).q - (J.get (eOrb P t₂).1).q := by ring
          have ha3 : -(J.get (eOrb P t₂).1).p - -(J.get (eOrb P t₁).1).p =
              (J.get (eOrb P t₁).1).p - (J.get (eOrb P t₂).1).p := by ring
          have ha4 : -(J.get (eOrb P t₂).1).p - -(J.get (eOrb P t₁).1).q =
              (J.get (eOrb P t₁).1).q - (J.get (eOrb P t₂).1).p := by ring
          rw [ha1, ha2, ha3, ha4]
          ring
        · have hl1 := (hsOrb_iff P t₁).mp h1
          have hl2 := hsOrb_rep P t₂ h2
          have hne_lbl : (J.get (eOrb P t₁).1).label ≠ (J.get (eOrb P t₂).1).label := by
            rw [hl1, hl2]; exact hc_free (rep P)
          simp only [hne_lbl, ↓reduceIte]
          dsimp only [WOrb]
          simp only [h1, h2, ↓reduceIte]
          simp only [endpointDiff, conjKernel, sub_neg_eq_add]
        · omega
        · have hl1 := hsOrb_rep P t₁ h1
          have hl2 := hsOrb_rep P t₂ h2
          simp only [hl1.trans hl2.symm, ↓reduceIte]
          have hw := (WOrb P).hweak t₁ t₂ hlt
          dsimp only [WOrb] at hw ⊢
          simp only [h1, h2, ↓reduceIte] at hw ⊢
          exact (sameKernel_eq_endpointDiff_of_le hw).symm
      -- Rewrite `A0_orb P` using symmetric off-diagonal sum on `Fin (orbDim P)`.
      have hpair_orb (P : OrbIdx) :
          (∑ t₁ : Fin (orbDim P), ∑ t₂ : Fin (orbDim P),
            if t₁ < t₂ then
              endpointDiff ((WOrb P).a t₁) ((WOrb P).b t₁) ((WOrb P).a t₂) ((WOrb P).b t₂)
            else 0) =
          (1 / 2) * ∑ t₁ : Fin (orbDim P), ∑ t₂ : Fin (orbDim P),
            if t₁ ≠ t₂ then
              (if (J.get (eOrb P t₁).1).label = (J.get (eOrb P t₂).1).label then
                sameKernel (J.get (eOrb P t₁).1) (J.get (eOrb P t₂).1)
              else
                conjKernel (J.get (eOrb P t₁).1) (J.get (eOrb P t₂).1))
            else 0 := by
        let fP (t₁ t₂ : Fin (orbDim P)) : ℝ :=
          if (J.get (eOrb P t₁).1).label = (J.get (eOrb P t₂).1).label then
            sameKernel (J.get (eOrb P t₁).1) (J.get (eOrb P t₂).1)
          else
            conjKernel (J.get (eOrb P t₁).1) (J.get (eOrb P t₂).1)
        have hsymP (t₁ t₂ : Fin (orbDim P)) : fP t₁ t₂ = fP t₂ t₁ := by
          dsimp only [fP]
          split_ifs with h1 h2 h2
          · exact sameKernel_comm _ _
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · exact conjKernel_comm _ _
        have hlt_eq : (∑ t₁ : Fin (orbDim P), ∑ t₂ : Fin (orbDim P),
            if t₁ < t₂ then
              endpointDiff ((WOrb P).a t₁) ((WOrb P).b t₁) ((WOrb P).a t₂) ((WOrb P).b t₂)
            else 0) = ∑ t₁ : Fin (orbDim P), ∑ t₂ : Fin (orbDim P),
              if t₁ < t₂ then fP t₁ t₂ else 0 :=
          Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => by
            split_ifs with hlt
            · exact hend_eq P t₁ t₂ hlt
            · rfl
        rw [hlt_eq]
        have hsplit : (∑ t₁ : Fin (orbDim P), ∑ t₂ : Fin (orbDim P), if t₁ ≠ t₂ then fP t₁ t₂ else 0) =
            (∑ t₁ : Fin (orbDim P), ∑ t₂ : Fin (orbDim P), if t₁ < t₂ then fP t₁ t₂ else 0) +
            (∑ t₁ : Fin (orbDim P), ∑ t₂ : Fin (orbDim P), if t₂ < t₁ then fP t₁ t₂ else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
          rcases lt_trichotomy t₁ t₂ with h | rfl | h
          · simp [h, h.ne, not_lt.mpr h.le]
          · simp
          · simp [h, h.ne', not_lt.mpr h.le]
        have hswap : (∑ t₁ : Fin (orbDim P), ∑ t₂ : Fin (orbDim P), if t₂ < t₁ then fP t₁ t₂ else 0) =
            ∑ t₁ : Fin (orbDim P), ∑ t₂ : Fin (orbDim P), if t₁ < t₂ then fP t₁ t₂ else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
          split_ifs
          · exact hsymP t₂ t₁
          · rfl
        linarith
      -- Compare `∑ P, A0_orb P` with `A_c c J = (1/2) * twoA_c c J` using `twoA_c_eq_half_symm`.
      rw [A_c, twoA_c_eq_half_symm hc_invol]
      simp only [A0_orb, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsingle_sum : (∑ P : OrbIdx, ∑ t : Fin (orbDim P), singleTerm (J.get (eOrb P t).1)) =
          ∑ i : Fin J.length, singleTerm (J.get i) := by
        rw [← Equiv.sum_comp partEquiv (fun i => singleTerm (J.get i)), Fintype.sum_sigma]
        rfl
      have hdouble_sum :
          (∑ P : OrbIdx, ∑ t₁ : Fin (orbDim P), ∑ t₂ : Fin (orbDim P),
            if t₁ < t₂ then
              endpointDiff ((WOrb P).a t₁) ((WOrb P).b t₁) ((WOrb P).a t₂) ((WOrb P).b t₂)
            else 0) =
          (1 / 2) * (∑ i : Fin J.length, ∑ j : Fin J.length,
            if i ≠ j ∧ (J.get i).label = (J.get j).label then sameKernel (J.get i) (J.get j) else 0) +
          (1 / 2) * (∑ i : Fin J.length, ∑ j : Fin J.length,
            if i ≠ j ∧ (J.get i).label = c (J.get j).label then conjKernel (J.get i) (J.get j) else 0) := by
        simp_rw [hpair_orb, ← Finset.mul_sum]
        rw [← mul_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        simp_rw [← Finset.sum_add_distrib]
        rw [← Equiv.sum_comp partEquiv]
        simp_rw [← Equiv.sum_comp partEquiv]
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun P₁ _ => Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Fintype.sum_sigma, Finset.sum_eq_single P₁]
        · refine Finset.sum_congr rfl fun t₂ _ => ?_
          dsimp only [partEquiv, Equiv.coe_fn_mk]
          have hne_iff : (eOrb P₁ t₁).1 ≠ (eOrb P₁ t₂).1 ↔ t₁ ≠ t₂ :=
            ⟨fun h heq => h (by rw [heq]), fun h heq => h ((eOrb P₁).injective (Subtype.ext heq))⟩
          have horb1 : (J.get (eOrb P₁ t₁).1).label = rep P₁ ∨ (J.get (eOrb P₁ t₁).1).label = c (rep P₁) :=
            (horb_iff _ P₁).mp (Finset.mem_filter.mp (eOrb P₁ t₁).2).2
          have horb2 : (J.get (eOrb P₁ t₂).1).label = rep P₁ ∨ (J.get (eOrb P₁ t₂).1).label = c (rep P₁) :=
            (horb_iff _ P₁).mp (Finset.mem_filter.mp (eOrb P₁ t₂).2).2
          by_cases ht : t₁ = t₂
          · subst ht; simp
          · have hi_ne : (eOrb P₁ t₁).1 ≠ (eOrb P₁ t₂).1 := hne_iff.mpr ht
            have hfree := hc_free (J.get (eOrb P₁ t₂).1).label
            by_cases hlbl : (J.get (eOrb P₁ t₁).1).label = (J.get (eOrb P₁ t₂).1).label
            · simp only [ht, hi_ne, hlbl, hfree.symm, ne_eq, not_false_eq_true, ↓reduceIte,
                and_self, and_false, add_zero]
            · have hc_eq : (J.get (eOrb P₁ t₁).1).label = c (J.get (eOrb P₁ t₂).1).label := by
                rcases horb1 with h1 | h1 <;> rcases horb2 with h2 | h2
                · exact absurd (h1.trans h2.symm) hlbl
                · rw [h1, h2, hc_invol]
                · rw [h1, h2]
                · exact absurd (h1.trans h2.symm) hlbl
              simp only [ht, hi_ne, hc_eq, hfree, ne_eq, not_false_eq_true, ↓reduceIte,
                and_false, and_self, zero_add]
        · intro P₂ _ hPne
          refine Finset.sum_eq_zero fun t₂ _ => ?_
          dsimp only [partEquiv, Equiv.coe_fn_mk]
          have hnot_eq : (J.get (eOrb P₁ t₁).1).label ≠ (J.get (eOrb P₂ t₂).1).label := by
            intro heq
            apply hPne
            have h1 := (Finset.mem_filter.mp (eOrb P₁ t₁).2).2
            have h2 := (Finset.mem_filter.mp (eOrb P₂ t₂).2).2
            rw [← h1, ← h2]
            exact Subtype.ext (by change pairOf _ = pairOf _; rw [heq])
          have hnot_c : (J.get (eOrb P₁ t₁).1).label ≠ c (J.get (eOrb P₂ t₂).1).label := by
            intro heq
            apply hPne
            have h1 := (Finset.mem_filter.mp (eOrb P₁ t₁).2).2
            have h2 := (Finset.mem_filter.mp (eOrb P₂ t₂).2).2
            rw [← h1, ← h2]
            exact Subtype.ext (by
              change pairOf _ = pairOf _
              exact (hpair_eq _ _).mpr (Or.inr (by rw [heq, hc_invol])))
          simp only [hnot_eq, hnot_c, and_false, ↓reduceIte, add_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle_sum, hdouble_sum]
      ring
    -- Step 5: Split `B.nodeCost σ N` along `partEquiv` across orbits and bound each orbit!
    have hsplit_cost : B.nodeCost σ N =
        ∑ P : OrbIdx,
          (A0_orb P + (WOrb P).totalWidth * (Real.log Z + varP P / (2 * Z ^ 2) - 1 / 2) +
            (SeparatedBands.targetP0 (WOrb P).a (WOrb P).b -
              SeparatedBands.factorLogSum (sOrb P) (WOrb P).a (WOrb P).b (L_o P) (U_o P) +
              (G_o P).trace / (2 * Z ^ 2))) := by
      dsimp only [MatrixBlock.nodeCost, EdgePrices.node]
      have hener_tot : (𝔼 x : X, N.energy ((fun i => σ ((B.sig i x : 𝓞 K) : K)) - N.μ)) =
          ∑ P : OrbIdx, (Z ^ 2)⁻¹ * ((WOrb P).totalWidth * varP P) := by
        have hpt (x : X) : N.energy ((fun i => σ ((B.sig i x : 𝓞 K) : K)) - N.μ) =
            ∑ P : OrbIdx, (nd_o P).energy
              ((fun t => σ ((B.sig (partEquiv ⟨P, t⟩) x : 𝓞 K) : K)) - (nd_o P).μ) := by
          rw [NodeData.blockSum_energy]
          refine Finset.sum_congr rfl fun P _ => congrArg _ (funext fun t => ?_)
          rw [Pi.sub_apply, Pi.sub_apply, NodeData.blockSum_mu]
        simp_rw [hpt, Finset.expect_sum_comm, hener_orb]
      have htr_tot : N.G.trace.re = ∑ P : OrbIdx, (Z ^ 2)⁻¹ * (G_o P).trace := by
        rw [NodeData.blockSum_trace_re]
        exact Finset.sum_congr rfl fun P _ => htr_orb P
      rw [hener_tot, htr_tot, ← Finset.sum_add_distrib, Finset.sum_div,
        ← Equiv.sum_comp partEquiv, Fintype.sum_sigma, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ => ?_
      have hW_width (t : Fin (orbDim P)) :
          intervalWidth (WOrb P).a (WOrb P).b t = (J.get (eOrb P t).1).width := by
        dsimp only [intervalWidth, WOrb, BandPiece.width]
        split_ifs <;> ring
      have htotW : (WOrb P).totalWidth = ∑ t : Fin (orbDim P), (J.get (eOrb P t).1).width := by
        dsimp only [WeakBands.totalWidth]
        exact Finset.sum_congr rfl fun t _ => hW_width t
      have hlogL (t : Fin (orbDim P)) :
          Real.log (N.L (partEquiv ⟨P, t⟩) (partEquiv ⟨P, t⟩)).re =
            Real.log (L_o P t t) - Real.log Z := by
        simp only [N, NodeData.blockSum, directSumMat_apply_eq, nd_o, NodeData.scale, ndRaw,
          nodeDataOfReal, realMat, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
          ← Complex.ofReal_mul, Complex.ofReal_re, hsqrt_Z]
        rw [Real.log_mul (inv_pos.mpr hZ).ne' (hLpos_o P t).ne', Real.log_inv]
        ring
      have hlogU (t : Fin (orbDim P)) :
          Real.log (N.U (partEquiv ⟨P, t⟩) (partEquiv ⟨P, t⟩)).re =
            Real.log (U_o P t t) + Real.log Z := by
        simp only [N, NodeData.blockSum, directSumMat_apply_eq, nd_o, NodeData.scale, ndRaw,
          nodeDataOfReal, realMat, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, hsqrt_Z, inv_inv]
        rw [Real.log_mul hZ.ne' (hUpos_o P t).ne']
        ring
      have hfac_eq :
          (∑ t : Fin (orbDim P),
            (B.pVal (partEquiv ⟨P, t⟩) * Real.log (N.L (partEquiv ⟨P, t⟩) (partEquiv ⟨P, t⟩)).re +
             B.qVal (partEquiv ⟨P, t⟩) * Real.log (N.U (partEquiv ⟨P, t⟩) (partEquiv ⟨P, t⟩)).re)) =
          SeparatedBands.factorLogSum (sOrb P) (WOrb P).a (WOrb P).b (L_o P) (U_o P) -
            (WOrb P).totalWidth * Real.log Z := by
        simp_rw [hpVal, hqVal, hlogL, hlogU]
        dsimp only [SeparatedBands.factorLogSum, WOrb]
        rw [htotW, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [partEquiv, Equiv.coe_fn_mk, BandPiece.width]
        split_ifs <;> ring
      have hbase_eq :
          (∑ t : Fin (orbDim P),
            (B.pVal (partEquiv ⟨P, t⟩) * (Real.log (B.pVal (partEquiv ⟨P, t⟩)) - Real.eulerMascheroniConstant) -
             B.qVal (partEquiv ⟨P, t⟩) * (Real.log (B.qVal (partEquiv ⟨P, t⟩)) - Real.eulerMascheroniConstant)) / 2) =
          A0_orb P - (WOrb P).totalWidth / 2 + SeparatedBands.targetP0 (WOrb P).a (WOrb P).b := by
        simp_rw [hpVal, hqVal]
        dsimp only [A0_orb, SeparatedBands.targetP0, singleTerm, g, partEquiv, Equiv.coe_fn_mk]
        simp_rw [hW_width, htotW]
        have hsum_single :
            (∑ t : Fin (orbDim P),
              ((J.get (eOrb P t).1).p * (Real.log (J.get (eOrb P t).1).p - Real.eulerMascheroniConstant) -
               (J.get (eOrb P t).1).q * (Real.log (J.get (eOrb P t).1).q - Real.eulerMascheroniConstant)) / 2) =
            (1 / 2) * ∑ t : Fin (orbDim P),
              ((1 - Real.eulerMascheroniConstant) * (J.get (eOrb P t).1).width +
                (J.get (eOrb P t).1).p * Real.log (J.get (eOrb P t).1).p -
                (J.get (eOrb P t).1).q * Real.log (J.get (eOrb P t).1).q -
                (J.get (eOrb P t).1).width * Real.log (J.get (eOrb P t).1).width) -
            (∑ t : Fin (orbDim P), (J.get (eOrb P t).1).width) / 2 +
            (1 / 2) * ∑ t : Fin (orbDim P), (J.get (eOrb P t).1).width * Real.log (J.get (eOrb P t).1).width := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only [BandPiece.width]; ring
        linarith
      rw [Finset.sum_sub_distrib, hbase_eq, hfac_eq]
      field_simp [hZ.ne']
      ring
    -- Step 6: Apply `lem_A7_divided_local_algebra` to each orbit `P`, then sum over `P`!
    have horb_le_bd (P : OrbIdx) :
        A0_orb P + (WOrb P).totalWidth * (Real.log Z + varP P / (2 * Z ^ 2) - 1 / 2) +
          (SeparatedBands.targetP0 (WOrb P).a (WOrb P).b -
            SeparatedBands.factorLogSum (sOrb P) (WOrb P).a (WOrb P).b (L_o P) (U_o P) +
            (G_o P).trace / (2 * Z ^ 2)) ≤
        A0_orb P + ((WOrb P).totalWidth / 2) *
          (Real.log ((M : ℝ) * Z ^ 2) +
            (1 + varP P + (hSublists J.length M : ℝ) *
              (Real.sqrt (2 * Z ^ 2 + (hSublists J.length M : ℝ) ^ 2) +
                (hSublists J.length M : ℝ))) / Z ^ 2 - 1) :=
      lem_A7_divided_local_algebra hM hZ (hbd_o P)
    have hR_sum : ∑ P : OrbIdx, (WOrb P).totalWidth = R J := by
      have h1 : ∀ P : OrbIdx, (WOrb P).totalWidth =
          ∑ t : Fin (orbDim P), (J.get (eOrb P t).1).width := fun P =>
        Finset.sum_congr rfl fun t _ => by
          dsimp only [intervalWidth, WOrb, BandPiece.width]; split_ifs <;> ring
      simp_rw [h1]
      dsimp only [R]
      rw [← Equiv.sum_comp partEquiv (fun i => (J.get i).width), Fintype.sum_sigma]
      rfl
    have hV_sum : (∑ P : OrbIdx, (WOrb P).totalWidth * varP P) =
        ∑ i : Fin J.length, (J.get i).width *
          𝔼 x : X, Complex.normSq
            (σ (((J.get i).label • sig x : 𝓞 K) : K) -
              𝔼 a : X, σ (((J.get i).label • sig a : 𝓞 K) : K)) := by
      have h1 : ∀ P : OrbIdx, (WOrb P).totalWidth * varP P =
          ∑ t : Fin (orbDim P), (J.get (eOrb P t).1).width *
            𝔼 x : X, Complex.normSq
              (σ (((J.get (eOrb P t).1).label • sig x : 𝓞 K) : K) -
                𝔼 a : X, σ (((J.get (eOrb P t).1).label • sig a : 𝓞 K) : K)) := fun P => by
        have hw : (WOrb P).totalWidth = ∑ t : Fin (orbDim P), (J.get (eOrb P t).1).width :=
          Finset.sum_congr rfl fun t _ => by
            dsimp only [intervalWidth, WOrb, BandPiece.width]; split_ifs <;> ring
        rw [hw, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by rw [hvar_piece P t]
      simp_rw [h1]
      rw [← Equiv.sum_comp partEquiv (fun i => (J.get i).width *
        𝔼 x : X, Complex.normSq
          (σ (((J.get i).label • sig x : 𝓞 K) : K) -
            𝔼 a : X, σ (((J.get i).label • sig a : 𝓞 K) : K))), Fintype.sum_sigma]
      rfl
    rw [hsplit_cost]
    calc ∑ P : OrbIdx,
          (A0_orb P + (WOrb P).totalWidth * (Real.log Z + varP P / (2 * Z ^ 2) - 1 / 2) +
            (SeparatedBands.targetP0 (WOrb P).a (WOrb P).b -
              SeparatedBands.factorLogSum (sOrb P) (WOrb P).a (WOrb P).b (L_o P) (U_o P) +
              (G_o P).trace / (2 * Z ^ 2)))
        ≤ ∑ P : OrbIdx,
            (A0_orb P + ((WOrb P).totalWidth / 2) *
              (Real.log ((M : ℝ) * Z ^ 2) +
                (1 + varP P + (hSublists J.length M : ℝ) *
                  (Real.sqrt (2 * Z ^ 2 + (hSublists J.length M : ℝ) ^ 2) +
                    (hSublists J.length M : ℝ))) / Z ^ 2 - 1)) :=
          Finset.sum_le_sum fun P _ => horb_le_bd P
      _ = (∑ P : OrbIdx, A0_orb P) +
          ((∑ P : OrbIdx, (WOrb P).totalWidth) / 2) *
            (Real.log ((M : ℝ) * Z ^ 2) +
              (1 + (hSublists J.length M : ℝ) *
                (Real.sqrt (2 * Z ^ 2 + (hSublists J.length M : ℝ) ^ 2) +
                  (hSublists J.length M : ℝ))) / Z ^ 2 - 1) +
          (1 / (2 * Z ^ 2)) * (∑ P : OrbIdx, (WOrb P).totalWidth * varP P) := by
            let Kconst : ℝ := Real.log ((M : ℝ) * Z ^ 2) +
              (1 + (hSublists J.length M : ℝ) *
                (Real.sqrt (2 * Z ^ 2 + (hSublists J.length M : ℝ) ^ 2) +
                  (hSublists J.length M : ℝ))) / Z ^ 2 - 1
            have hpt (P : OrbIdx) :
                A0_orb P + ((WOrb P).totalWidth / 2) *
                  (Real.log ((M : ℝ) * Z ^ 2) +
                    (1 + varP P + (hSublists J.length M : ℝ) *
                      (Real.sqrt (2 * Z ^ 2 + (hSublists J.length M : ℝ) ^ 2) +
                        (hSublists J.length M : ℝ))) / Z ^ 2 - 1) =
                A0_orb P + ((WOrb P).totalWidth / 2) * Kconst +
                  (1 / (2 * Z ^ 2)) * ((WOrb P).totalWidth * varP P) := by
              dsimp only [Kconst]; ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
              ← Finset.mul_sum]
            rfl
      _ = A_c c J +
          (R J / 2) * (Real.log ((M : ℝ) * Z ^ 2) +
            (1 + (hSublists J.length M : ℝ) *
              (Real.sqrt (2 * Z ^ 2 + (hSublists J.length M : ℝ) ^ 2) +
                (hSublists J.length M : ℝ))) / Z ^ 2 - 1) +
          (1 / (2 * Z ^ 2)) * ∑ i : Fin J.length, (J.get i).width *
            𝔼 x : X, Complex.normSq
              (σ (((J.get i).label • sig x : 𝓞 K) : K) -
                𝔼 a : X, σ (((J.get i).label • sig a : 𝓞 K) : K)) := by
            rw [hA0_sum, hR_sum, hV_sum]

/-! ### Part 4.4 · `JointGroup` and Theorem A (`thm_A_joint_adjustable`, `thm_A_joint`, `thm_A_joint_asymptotic`) -/

/-- A group of `d ≥ 1` integral signals on `X` sharing a common positive-length labelled band list
`J` (`N = J.length ≥ 1`, disjoint interiors) and equal sector mass `ω > 0`
(`spectral-main.tex` Theorem `thm:A`, lines 3306–3320). -/
structure JointGroup (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X) where
  d : ℕ
  hd : 0 < d
  ω : ℝ
  hω : 0 < ω
  sec : Fin d → Sector
  hmass : ∀ α : Fin d, (sec α).mass = ω
  sig : Fin d → X → 𝓞 K
  typed : ∀ α : Fin d, A.Typed (sec α) (sig α)
  J : List (BandPiece (K ≃ₐ[ℚ] K))
  hJ_ne : 0 < J.length
  hdisj : DisjointInteriors J
  hpos : ∀ i : Fin J.length, (J.get i).q < (J.get i).p
  top : Fin d → Fin J.length → ℝ

namespace JointGroup

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}

/-- The `MatrixBlock` associated with signal `α : Fin G.d` of a `JointGroup`. -/
def block (G : JointGroup K A) (α : Fin G.d) : MatrixBlock K A where
  m := G.J.length
  hm := G.hJ_ne
  sec := G.sec α
  sig i x := (G.J.get i).label • G.sig α x
  typed i := fun _ _ h => congrArg ((G.J.get i).label • ·) (G.typed α h)
  l i := ((G.J.get i).p)⁻¹
  u i := ((G.J.get i).q)⁻¹
  hl_pos i := inv_pos.mpr (G.J.get i).hp_pos
  hlu i := inv_strictAnti₀ (G.J.get i).hq_pos (G.hpos i)
  top i := G.top α i

/-- The `d * N` conjugate-window markers contributed by a `JointGroup` at parameter `κ > 0`. -/
def test (G : JointGroup K A) (κ : ℝ) (hk : 0 < κ) : Test K A :=
  ∑ α : Fin G.d, (G.block α).test κ hk

lemma test_pure (G : JointGroup K A) (κ : ℝ) (hk : 0 < κ) : (G.test κ hk).Pure := by
  unfold test MatrixBlock.test Test.Pure
  rw [Test.all_sum]; intro α _
  rw [Test.all_sum]; intro i _
  rw [Test.all_win]
  exact ⟨rfl, rfl⟩

/-- Average centered variance of the group's signals across `α : Fin d`, embeddings `σ : K →+* ℂ`,
and assignments `x : X` (`spectral-main.tex` lines 3314–3319). -/
def centeredVar [Finite X] (G : JointGroup K A) : ℝ :=
  let : Fintype X := Fintype.ofFinite X
  (1 / ((G.d : ℝ) * (Fintype.card (K →+* ℂ) : ℝ))) *
    ∑ α : Fin G.d, ∑ σ : K →+* ℂ,
      𝔼 x : X, Complex.normSq
        (σ ((G.sig α x : 𝓞 K) : K) - 𝔼 a : X, σ ((G.sig α a : 𝓞 K) : K))

lemma centeredVar_eq [Fintype X] (G : JointGroup K A) :
    G.centeredVar =
      (1 / ((G.d : ℝ) * (Fintype.card (K →+* ℂ) : ℝ))) *
        ∑ α : Fin G.d, ∑ σ : K →+* ℂ,
          𝔼 x : X, Complex.normSq
            (σ ((G.sig α x : 𝓞 K) : K) - 𝔼 a : X, σ ((G.sig α a : 𝓞 K) : K)) := by
  unfold centeredVar
  have hsub : Fintype.ofFinite X = ‹Fintype X› := Subsingleton.elim _ _
  rw [hsub]

lemma centeredVar_nonneg [Finite X] (G : JointGroup K A) : 0 ≤ G.centeredVar := by
  let : Fintype X := Fintype.ofFinite X
  rw [G.centeredVar_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun σ _ => ?_)
  exact Finset.expect_nonneg fun x _ => Complex.normSq_nonneg _

/-- Centered variance is bounded above by the uncentered mean-square norm. -/
lemma centeredVar_le_uncentered [Fintype X] [Nonempty X] (G : JointGroup K A) :
    G.centeredVar ≤
      (1 / ((G.d : ℝ) * (Fintype.card (K →+* ℂ) : ℝ))) *
        ∑ α : Fin G.d, ∑ σ : K →+* ℂ, 𝔼 x : X, ‖σ ((G.sig α x : 𝓞 K) : K)‖ ^ 2 := by
  rw [G.centeredVar_eq]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun σ _ => ?_) (by positivity)
  let f : X → ℂ := fun x => σ ((G.sig α x : 𝓞 K) : K)
  let μ : ℂ := 𝔼 a : X, f a
  have hident : (𝔼 x : X, Complex.normSq (f x - μ)) =
      (𝔼 x : X, Complex.normSq (f x)) - Complex.normSq μ := by
    have hpt (x : X) : Complex.normSq (f x - μ) =
        Complex.normSq (f x) - 2 * (f x * starRingEnd ℂ μ).re + Complex.normSq μ := by
      have h1 : Complex.normSq (f x - μ) =
          ((f x - μ) * starRingEnd ℂ (f x - μ)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re]
      have h2 : Complex.normSq (f x) = (f x * starRingEnd ℂ (f x)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re]
      have h3 : Complex.normSq μ = (μ * starRingEnd ℂ μ).re := by
        rw [Complex.mul_conj, Complex.ofReal_re]
      rw [h1, h2, h3, map_sub]
      have hconj : (μ * starRingEnd ℂ (f x)).re = (f x * starRingEnd ℂ μ).re := by
        have := Complex.conj_re (f x * starRingEnd ℂ μ)
        rw [map_mul, Complex.conj_conj, mul_comm] at this
        exact this
      have hexp : (f x - μ) * (starRingEnd ℂ (f x) - starRingEnd ℂ μ) =
          f x * starRingEnd ℂ (f x) - f x * starRingEnd ℂ μ - μ * starRingEnd ℂ (f x) +
            μ * starRingEnd ℂ μ := by ring
      rw [hexp]
      simp only [Complex.add_re, Complex.sub_re, hconj]
      ring
    have hexp_re : (𝔼 x : X, (f x * starRingEnd ℂ μ).re) = Complex.normSq μ := by
      have hlin : (𝔼 x : X, (f x * starRingEnd ℂ μ).re) = ((𝔼 x : X, f x) * starRingEnd ℂ μ).re := by
        rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
          div_mul_eq_mul_div, Finset.sum_mul, ← Complex.re_sum]
        have hdiv (z : ℂ) (n : ℕ) : (z / (n : ℂ)).re = z.re / (n : ℝ) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact (hdiv _ _).symm
      rw [hlin]
      change (μ * starRingEnd ℂ μ).re = _
      rw [Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
      Fintype.expect_const, hexp_re]
    ring
  rw [hident]
  have hnorm (x : X) : Complex.normSq (f x) = ‖f x‖ ^ 2 := Complex.normSq_eq_norm_sq (f x)
  simp_rw [hnorm]
  linarith [Complex.normSq_nonneg μ]

/-- Adjustable archimedean fee (`eq:A-adjustable`) of `G` at amplitude parameter `Y`. -/
def adjustableFee [IsGalois ℚ K] (G : JointGroup K A) (Y : ℝ) : ℝ :=
  let y := Real.sqrt (1 + Y ^ 2)
  G.ω * (G.d : ℝ) *
    (A_avg (conjAction (K := K)) G.J + (R G.J / 2) * adjustableInf G.J.length y)

/-- Explicit `C_*` archimedean fee (`eq:A-fee`) of `G` at amplitude parameter `Y`. -/
def fee [IsGalois ℚ K] (G : JointGroup K A) (Y : ℝ) : ℝ :=
  let y := Real.sqrt (1 + Y ^ 2)
  G.ω * (G.d : ℝ) *
    (A_avg (conjAction (K := K)) G.J +
      (R G.J / 2) * Real.log (y ^ 2 + C_star * ((G.J.length - 1 : ℕ) : ℝ) * y))

lemma R_pos (G : JointGroup K A) : 0 < R G.J := by
  unfold R
  refine Finset.sum_pos (fun i _ => sub_pos.mpr (G.hpos i)) ?_
  exact ⟨⟨0, G.hJ_ne⟩, Finset.mem_univ _⟩

lemma adjustableFee_le_fee [IsGalois ℚ K] (G : JointGroup K A) (Y : ℝ) :
    G.adjustableFee Y ≤ G.fee Y := by
  unfold adjustableFee fee
  have hy : 0 < Real.sqrt (1 + Y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hle := adjustableInf_le_fee (N := G.J.length) G.hJ_ne hy
  have hR_nn : 0 ≤ R G.J / 2 := by linarith [G.R_pos]
  have hωd_nn : 0 ≤ G.ω * (G.d : ℝ) := mul_nonneg G.hω.le (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hR_nn)) hωd_nn

lemma fee_le_asymptotic [IsGalois ℚ K] (G : JointGroup K A) {Y : ℝ} (hY : 1 ≤ Y) :
    G.fee Y ≤ G.ω * (G.d : ℝ) *
      (R G.J * Real.log Y + A_avg (conjAction (K := K)) G.J +
        R G.J * (1 / 2 + C_star * ((G.J.length - 1 : ℕ) : ℝ)) / Y) := by
  unfold fee
  have hasym := (archimedean_fee_bound (conjAction (K := K)) G.J G.hJ_ne hY).2.2
  have hωd_nn : 0 ≤ G.ω * (G.d : ℝ) := mul_nonneg G.hω.le (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hωd_nn
  linarith

end JointGroup

/-- **Theorem A (`thm:A`, adjustable form `eq:A-adjustable`, `spectral-main.tex` §5.1 & §5.6)**:
Joint archimedean + non-archimedean product formula for arbitrary taps `T_taps`, Mode-R windows
`(wR, DR, hR)` with uniform log-size bounds `V_bd`, and finitely many conjugate-window groups
`grp : ιG → JointGroup K A` with variance bounds `Y g`. -/
theorem thm_A_joint_adjustable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
    (J_sys : JointSystem K) {X ιR ιG : Type} [Finite X] [Nonempty X] [Fintype ιR] [Fintype ιG]
    {A : Env X}
    (T_taps : Test K A) (hT_taps : T_taps.Taps)
    (wR : ιR → Win K A) (DR : ιR → Band) (hR V_bd : ιR → ℝ)
    (hV_bd : ∀ (σ : K →+* ℂ) (i : ιR) (a : X),
      ‖σ (((wR i).x a : K) / ((wR i).d : K))‖ ≤ Real.exp (V_bd i))
    (grp : ιG → JointGroup K A)
    (Y : ιG → ℝ) (hY_var : ∀ g : ιG, (grp g).centeredVar ≤ (Y g) ^ 2)
    (V : Finset (FinPlace K))
    (hcov : ∀ (i : ιR) (v : FinPlace K), v ∉ V → v.abv (wR i).d = 1)
    {κ : ℝ} (hk : 0 < κ) :
    let T_R := ∑ i : ιR, Test.win (wR i) (DR i) (hR i)
    let T_R_mod := ∑ i : ιR, Test.win (wR i) (DR i)
      (hR i + max (κ * V_bd i / (DR i).lo) (κ * V_bd i / (DR i).hi))
    let T_grp := ∑ g : ιG, (grp g).test κ hk
    let T := T_taps + T_R + T_grp
    let T_mod := T_taps + T_R_mod + T_grp
    ∑ v ∈ V, v.place.weight * (J_sys.sys.C.cost T - (J_sys.sys.W v κ).cost T) ≤
      (J_sys.sys.C.cost T_mod - J_sys.sys.C.cost T) +
      κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo) +
      ∑ g : ιG, (grp g).adjustableFee (Y g) := by
  intro T_R T_R_mod T_grp T T_mod
  let : Fintype X := Fintype.ofFinite X
  -- Step 1: For any choice of parameters `(M g ≥ 1, Z g > 0)` per group, apply `cor_A5_matrix_rule`.
  have hparam : ∀ (M : ιG → ℕ) (Z : ιG → ℝ),
      (∀ g, 1 ≤ M g) → (∀ g, 0 < Z g) →
      ∑ v ∈ V, v.place.weight * (J_sys.sys.C.cost T - (J_sys.sys.W v κ).cost T) ≤
        (J_sys.sys.C.cost T_mod - J_sys.sys.C.cost T) +
        κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo) +
        ∑ g : ιG, (grp g).ω * ((grp g).d : ℝ) *
          (A_avg (conjAction (K := K)) (grp g).J +
            (R (grp g).J / 2) *
              adjustableBracket (grp g).J.length (M g) (Real.sqrt (1 + (Y g) ^ 2)) (Z g)) := by
    intro M Z hM hZ
    -- Build the global ranks per group once.
    have hrk_all := fun g : ιG => exists_global_ranks (grp g).J
    choose rkL_g rkU_g hLi_g hUi_g hLm_g hUm_g hLs_g hUs_g using hrk_all
    let C := Σ g : ιG, Fin (grp g).d
    let : Fintype C := Sigma.instFintype
    let B : C → MatrixBlock K A := fun ⟨g, α⟩ => (grp g).block α
    let rkL : ∀ c : C, Fin (B c).m → ℕ := fun ⟨g, _⟩ => rkL_g g
    let rkU : ∀ c : C, Fin (B c).m → ℕ := fun ⟨g, _⟩ => rkU_g g
    -- Build orbit-decomposed `NodeData` for every `(w, g, α)`.
    have hnd_all := fun (w : InfinitePlace K) (c : C) =>
      exists_orbit_nodeData (K := K) ((grp c.1).sec c.2) ((grp c.1).sig c.2)
        ((grp c.1).typed c.2) (grp c.1).J (grp c.1).hJ_ne (grp c.1).hdisj (grp c.1).hpos
        ((grp c.1).top c.2) (rkL_g c.1) (rkU_g c.1) (hLs_g c.1) (hUs_g c.1)
        w.embedding (hM c.1) (hZ c.1)
    choose nodes hL_tri hU_tri hL_diag hU_diag hcost_bd using hnd_all
    have hA5 := cor_A5_matrix_rule J_sys T_taps hT_taps wR DR hR V_bd hV_bd
      B rkL rkU (fun ⟨g, _⟩ => hLi_g g) (fun ⟨g, _⟩ => hUi_g g)
      (fun ⟨g, _⟩ => hLm_g g) (fun ⟨g, _⟩ => hUm_g g)
      nodes hL_tri hU_tri hL_diag hU_diag V hcov hk
    have hTblk_eq : (∑ c : C, (B c).test κ hk) = T_grp := by
      dsimp only [C, B, T_grp, JointGroup.test]
      exact Fintype.sum_sigma (fun c : C => (B c).test κ hk)
    dsimp only at hA5
    rw [hTblk_eq] at hA5
    -- Bound the archimedean block sum on the RHS of `hA5` group by group!
    have harch_le :
        (∑ c : C, (B c).sec.mass * ∑ w : InfinitePlace K,
            (Place.inf w).weight * (B c).nodeCost w.embedding (nodes w c)) ≤
        ∑ g : ιG, (grp g).ω * ((grp g).d : ℝ) *
          (A_avg (conjAction (K := K)) (grp g).J +
            (R (grp g).J / 2) *
              adjustableBracket (grp g).J.length (M g) (Real.sqrt (1 + (Y g) ^ 2)) (Z g)) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun g _ => ?_
      let Kconst : ℝ := Real.log ((M g : ℝ) * (Z g) ^ 2) +
        (1 + (hSublists (grp g).J.length (M g) : ℝ) *
          (Real.sqrt (2 * (Z g) ^ 2 + (hSublists (grp g).J.length (M g) : ℝ) ^ 2) +
            (hSublists (grp g).J.length (M g) : ℝ))) / (Z g) ^ 2 - 1
      let varG (α : Fin (grp g).d) (σ : K →+* ℂ) : ℝ :=
        𝔼 x : X, Complex.normSq
          (σ (((grp g).sig α x : 𝓞 K) : K) - 𝔼 a : X, σ (((grp g).sig α a : 𝓞 K) : K))
      let act : (K ≃ₐ[ℚ] K) → (K →+* ℂ) → (K →+* ℂ) := fun h σ => σ.comp h.toRingHom
      have hact_bij (h : K ≃ₐ[ℚ] K) : Function.Bijective (act h) :=
        Function.bijective_iff_has_inverse.mpr ⟨act h.symm,
          fun σ => by ext x; simp [act],
          fun σ => by ext x; simp [act]⟩
      -- For each `α`, average `hcost_bd w ⟨g, α⟩` over `w : InfinitePlace K` via `sum_infPlace_eq_expect`.
      have hα_bd (α : Fin (grp g).d) :
          (∑ w : InfinitePlace K, (Place.inf w).weight *
              (B ⟨g, α⟩).nodeCost w.embedding (nodes w ⟨g, α⟩)) ≤
          A_avg (conjAction (K := K)) (grp g).J +
            (R (grp g).J / 2) * Kconst +
            (1 / (2 * (Z g) ^ 2)) *
              𝔼 σ : K →+* ℂ, ∑ i : Fin (grp g).J.length,
                ((grp g).J.get i).width * varG α (act ((grp g).J.get i).label σ) := by
        let rhsFn (σ : K →+* ℂ) : ℝ :=
          A_c (conjAction σ) (grp g).J + (R (grp g).J / 2) * Kconst +
            (1 / (2 * (Z g) ^ 2)) * ∑ i : Fin (grp g).J.length,
              ((grp g).J.get i).width * varG α (act ((grp g).J.get i).label σ)
        have hconj_inv (σ : K →+* ℂ) : rhsFn ((starRingEnd ℂ).comp σ) = rhsFn σ := by
          dsimp only [rhsFn]
          rw [conjAction_conj]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
          dsimp only [varG, act]
          have hmean : (𝔼 a : X, starRingEnd ℂ (σ (((grp g).J.get i).label (((grp g).sig α a : 𝓞 K) : K)))) =
              starRingEnd ℂ (𝔼 a : X, σ (((grp g).J.get i).label (((grp g).sig α a : 𝓞 K) : K))) := by
            simp only [Finset.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
          refine Finset.expect_congr rfl fun x _ => ?_
          change Complex.normSq
            (starRingEnd ℂ (σ (((grp g).J.get i).label (((grp g).sig α x : 𝓞 K) : K))) -
              𝔼 a : X, starRingEnd ℂ (σ (((grp g).J.get i).label (((grp g).sig α a : 𝓞 K) : K)))) = _
          rw [hmean, ← map_sub, Complex.normSq_conj]
          rfl
        have hsum_le : (∑ w : InfinitePlace K, (Place.inf w).weight *
              (B ⟨g, α⟩).nodeCost w.embedding (nodes w ⟨g, α⟩)) ≤
            ∑ w : InfinitePlace K, (Place.inf w).weight * rhsFn w.embedding :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hcost_bd w ⟨g, α⟩) (Place.inf w).weight_pos.le
        rw [sum_infPlace_eq_expect hconj_inv] at hsum_le
        refine hsum_le.trans_eq ?_
        dsimp only [rhsFn]
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Fintype.expect_const,
          ← Finset.mul_expect]
        congr 2
        simp only [A_avg, Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.card_univ]
      -- Sum over `α : Fin (grp g).d` with common mass `(grp g).ω` and apply `variance_averaging_le`!
      have hd_pos : (0 : ℝ) < ((grp g).d : ℝ) := Nat.cast_pos.mpr (grp g).hd
      have hcard_pos : (0 : ℝ) < (Fintype.card (K →+* ℂ) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hvar_avg := variance_averaging_le act hact_bij (grp g).J varG
        (by simpa only [(grp g).centeredVar_eq, Fintype.card_fin] using hY_var g)
      rw [Fintype.card_fin] at hvar_avg
      have hsum_var :
          (∑ α : Fin (grp g).d, 𝔼 σ : K →+* ℂ, ∑ i : Fin (grp g).J.length,
              ((grp g).J.get i).width * varG α (act ((grp g).J.get i).label σ)) ≤
          ((grp g).d : ℝ) * (R (grp g).J * (Y g) ^ 2) := by
        have hrew : (∑ α : Fin (grp g).d, 𝔼 σ : K →+* ℂ, ∑ i : Fin (grp g).J.length,
              ((grp g).J.get i).width * varG α (act ((grp g).J.get i).label σ)) =
            ((grp g).d : ℝ) * ((1 / (((grp g).d : ℝ) * (Fintype.card (K →+* ℂ) : ℝ))) *
              ∑ α : Fin (grp g).d, ∑ σ : K →+* ℂ, ∑ i : Fin (grp g).J.length,
                ((grp g).J.get i).width * varG α (act ((grp g).J.get i).label σ)) := by
          simp_rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Finset.sum_div]
          field_simp [hd_pos.ne', hcard_pos.ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hvar_avg hd_pos.le
      calc ∑ α : Fin (grp g).d, (B ⟨g, α⟩).sec.mass *
            ∑ w : InfinitePlace K, (Place.inf w).weight *
              (B ⟨g, α⟩).nodeCost w.embedding (nodes w ⟨g, α⟩)
          = (grp g).ω * ∑ α : Fin (grp g).d,
              ∑ w : InfinitePlace K, (Place.inf w).weight *
                (B ⟨g, α⟩).nodeCost w.embedding (nodes w ⟨g, α⟩) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => by rw [show (B ⟨g, α⟩).sec.mass = (grp g).ω from (grp g).hmass α]
        _ ≤ (grp g).ω * ∑ α : Fin (grp g).d,
              (A_avg (conjAction (K := K)) (grp g).J + (R (grp g).J / 2) * Kconst +
                (1 / (2 * (Z g) ^ 2)) *
                  𝔼 σ : K →+* ℂ, ∑ i : Fin (grp g).J.length,
                    ((grp g).J.get i).width * varG α (act ((grp g).J.get i).label σ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hα_bd α) (grp g).hω.le
        _ ≤ (grp g).ω * (((grp g).d : ℝ) * (A_avg (conjAction (K := K)) (grp g).J +
              (R (grp g).J / 2) * Kconst) +
              (1 / (2 * (Z g) ^ 2)) * (((grp g).d : ℝ) * (R (grp g).J * (Y g) ^ 2))) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_var (by positivity)))
                (grp g).hω.le
        _ = (grp g).ω * ((grp g).d : ℝ) *
              (A_avg (conjAction (K := K)) (grp g).J +
                (R (grp g).J / 2) *
                  adjustableBracket (grp g).J.length (M g) (Real.sqrt (1 + (Y g) ^ 2)) (Z g)) := by
              dsimp only [adjustableBracket, Kconst]
              rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (Y g) ^ 2)]
              ring
    exact hA5.trans (add_le_add le_rfl harch_le)
  -- Step 2: Take the infimum independently over `(M g, Z g)` for each group `g : ιG`.
  by_cases hGne : Nonempty ιG
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcardG_pos : (0 : ℝ) < (Fintype.card ιG : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hex : ∀ g : ιG, ∃ (Mg : ℕ) (Zg : ℝ), 1 ≤ Mg ∧ 0 < Zg ∧
        adjustableBracket (grp g).J.length Mg (Real.sqrt (1 + (Y g) ^ 2)) Zg <
          adjustableInf (grp g).J.length (Real.sqrt (1 + (Y g) ^ 2)) +
            ε / ((Fintype.card ιG : ℝ) * ((grp g).ω * ((grp g).d : ℝ) * (R (grp g).J / 2))) := by
      intro g
      have hcg_pos : 0 < (grp g).ω * ((grp g).d : ℝ) * (R (grp g).J / 2) :=
        mul_pos (mul_pos (grp g).hω (Nat.cast_pos.mpr (grp g).hd))
          (half_pos (grp g).R_pos)
      have hδ_pos : 0 < ε / ((Fintype.card ιG : ℝ) * ((grp g).ω * ((grp g).d : ℝ) * (R (grp g).J / 2))) :=
        div_pos hε (mul_pos hcardG_pos hcg_pos)
      let S_g : Set ℝ := { t : ℝ | ∃ (M : ℕ) (Z : ℝ), 1 ≤ M ∧ 0 < Z ∧
        t = adjustableBracket (grp g).J.length M (Real.sqrt (1 + (Y g) ^ 2)) Z }
      have hSne : S_g.Nonempty := ⟨_, 1, 1, le_rfl, one_pos, rfl⟩
      have hlt : sInf S_g < sInf S_g +
          ε / ((Fintype.card ιG : ℝ) * ((grp g).ω * ((grp g).d : ℝ) * (R (grp g).J / 2))) :=
        lt_add_of_pos_right _ hδ_pos
      obtain ⟨t, ⟨Mg, Zg, hMg, hZg, rfl⟩, ht_lt⟩ := exists_lt_of_csInf_lt hSne hlt
      exact ⟨Mg, Zg, hMg, hZg, ht_lt⟩
    choose M Z hM hZ hMZ_lt using hex
    have hp := hparam M Z hM hZ
    have hsum_lt :
        (∑ g : ιG, (grp g).ω * ((grp g).d : ℝ) *
          (A_avg (conjAction (K := K)) (grp g).J +
            (R (grp g).J / 2) *
              adjustableBracket (grp g).J.length (M g) (Real.sqrt (1 + (Y g) ^ 2)) (Z g))) ≤
        (∑ g : ιG, (grp g).adjustableFee (Y g)) + ε := by
      have hpt (g : ιG) :
          (grp g).ω * ((grp g).d : ℝ) *
            (A_avg (conjAction (K := K)) (grp g).J +
              (R (grp g).J / 2) *
                adjustableBracket (grp g).J.length (M g) (Real.sqrt (1 + (Y g) ^ 2)) (Z g)) ≤
          (grp g).adjustableFee (Y g) + ε / (Fintype.card ιG : ℝ) := by
        have hcg_pos : 0 < (grp g).ω * ((grp g).d : ℝ) * (R (grp g).J / 2) :=
          mul_pos (mul_pos (grp g).hω (Nat.cast_pos.mpr (grp g).hd))
            (half_pos (grp g).R_pos)
        have h1 := mul_le_mul_of_nonneg_left (hMZ_lt g).le hcg_pos.le
        have h2 : (grp g).ω * ((grp g).d : ℝ) * (R (grp g).J / 2) *
            (ε / ((Fintype.card ιG : ℝ) * ((grp g).ω * ((grp g).d : ℝ) * (R (grp g).J / 2)))) =
            ε / (Fintype.card ιG : ℝ) := by
          field_simp [hcardG_pos.ne', (grp g).hω.ne', (Nat.cast_pos.mpr (grp g).hd).ne',
            (grp g).R_pos.ne']
        dsimp only [JointGroup.adjustableFee]
        linarith
      calc ∑ g : ιG, (grp g).ω * ((grp g).d : ℝ) *
              (A_avg (conjAction (K := K)) (grp g).J +
                (R (grp g).J / 2) *
                  adjustableBracket (grp g).J.length (M g) (Real.sqrt (1 + (Y g) ^ 2)) (Z g))
          ≤ ∑ g : ιG, ((grp g).adjustableFee (Y g) + ε / (Fintype.card ιG : ℝ)) :=
            Finset.sum_le_sum fun g _ => hpt g
        _ = (∑ g : ιG, (grp g).adjustableFee (Y g)) + ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_div_cancel₀ _ hcardG_pos.ne']
    linarith
  · have : IsEmpty ιG := not_nonempty_iff.mp hGne
    simpa [Fintype.sum_empty] using hparam (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (fun _ => one_pos)

/-- **Theorem A (`thm:A`, explicit `C_*` form `eq:A-fee`, `spectral-main.tex` §5.1)**:
Same as `thm_A_joint_adjustable`, replacing each group's adjustable infimum by the explicit fee
`ω d (A(J) + (R(J)/2) log(y² + C_* (N - 1) y))`. -/
theorem thm_A_joint {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
    (J_sys : JointSystem K) {X ιR ιG : Type} [Finite X] [Nonempty X] [Fintype ιR] [Fintype ιG]
    {A : Env X}
    (T_taps : Test K A) (hT_taps : T_taps.Taps)
    (wR : ιR → Win K A) (DR : ιR → Band) (hR V_bd : ιR → ℝ)
    (hV_bd : ∀ (σ : K →+* ℂ) (i : ιR) (a : X),
      ‖σ (((wR i).x a : K) / ((wR i).d : K))‖ ≤ Real.exp (V_bd i))
    (grp : ιG → JointGroup K A)
    (Y : ιG → ℝ) (hY_var : ∀ g : ιG, (grp g).centeredVar ≤ (Y g) ^ 2)
    (V : Finset (FinPlace K))
    (hcov : ∀ (i : ιR) (v : FinPlace K), v ∉ V → v.abv (wR i).d = 1)
    {κ : ℝ} (hk : 0 < κ) :
    let T_R := ∑ i : ιR, Test.win (wR i) (DR i) (hR i)
    let T_R_mod := ∑ i : ιR, Test.win (wR i) (DR i)
      (hR i + max (κ * V_bd i / (DR i).lo) (κ * V_bd i / (DR i).hi))
    let T_grp := ∑ g : ιG, (grp g).test κ hk
    let T := T_taps + T_R + T_grp
    let T_mod := T_taps + T_R_mod + T_grp
    ∑ v ∈ V, v.place.weight * (J_sys.sys.C.cost T - (J_sys.sys.W v κ).cost T) ≤
      (J_sys.sys.C.cost T_mod - J_sys.sys.C.cost T) +
      κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo) +
      ∑ g : ιG, (grp g).fee (Y g) := by
  have hadj := thm_A_joint_adjustable J_sys T_taps hT_taps wR DR hR V_bd hV_bd
    grp Y hY_var V hcov hk
  exact hadj.trans (add_le_add le_rfl (Finset.sum_le_sum fun g _ => (grp g).adjustableFee_le_fee (Y g)))

/-- **Theorem A (`thm:A`, asymptotic `O_N(1 / Y)` form, `spectral-main.tex` lines 3341–3349)**:
For `Y g ≥ 1`, bounds each group's archimedean fee explicitly by
`ω d (R(J) log Y + A(J) + R(J) (1/2 + C_* (N - 1)) / Y)`. -/
theorem thm_A_joint_asymptotic {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
    (J_sys : JointSystem K) {X ιR ιG : Type} [Finite X] [Nonempty X] [Fintype ιR] [Fintype ιG]
    {A : Env X}
    (T_taps : Test K A) (hT_taps : T_taps.Taps)
    (wR : ιR → Win K A) (DR : ιR → Band) (hR V_bd : ιR → ℝ)
    (hV_bd : ∀ (σ : K →+* ℂ) (i : ιR) (a : X),
      ‖σ (((wR i).x a : K) / ((wR i).d : K))‖ ≤ Real.exp (V_bd i))
    (grp : ιG → JointGroup K A)
    (Y : ιG → ℝ) (hY_ge : ∀ g : ιG, 1 ≤ Y g)
    (hY_var : ∀ g : ιG, (grp g).centeredVar ≤ (Y g) ^ 2)
    (V : Finset (FinPlace K))
    (hcov : ∀ (i : ιR) (v : FinPlace K), v ∉ V → v.abv (wR i).d = 1)
    {κ : ℝ} (hk : 0 < κ) :
    let T_R := ∑ i : ιR, Test.win (wR i) (DR i) (hR i)
    let T_R_mod := ∑ i : ιR, Test.win (wR i) (DR i)
      (hR i + max (κ * V_bd i / (DR i).lo) (κ * V_bd i / (DR i).hi))
    let T_grp := ∑ g : ιG, (grp g).test κ hk
    let T := T_taps + T_R + T_grp
    let T_mod := T_taps + T_R_mod + T_grp
    ∑ v ∈ V, v.place.weight * (J_sys.sys.C.cost T - (J_sys.sys.W v κ).cost T) ≤
      (J_sys.sys.C.cost T_mod - J_sys.sys.C.cost T) +
      κ * (Real.log 7 * ∑ i : ιR, (wR i).cut.I.mass / (DR i).lo) +
      ∑ g : ιG, (grp g).ω * ((grp g).d : ℝ) *
        (R (grp g).J * Real.log (Y g) + A_avg (conjAction (K := K)) (grp g).J +
          R (grp g).J * (1 / 2 + C_star * (((grp g).J.length - 1 : ℕ) : ℝ)) / Y g) := by
  have hfee := thm_A_joint J_sys T_taps hT_taps wR DR hR V_bd hV_bd
    grp Y hY_var V hcov hk
  exact hfee.trans (add_le_add le_rfl (Finset.sum_le_sum fun g _ => (grp g).fee_le_asymptotic (hY_ge g)))

end TheoremA

/-! ## Section 5 · Concrete `TwoBand.Volume.ModeRPFBound` Instantiations -/

section ModeRPFBridge

/-- Monotonicity of `TwoBand.Volume.ModeRPFBound` in the archimedean cost upper bound. -/
theorem modeRPFBound_mono {K : Type} [Field K] [NumberField K]
    (P : WindowPrice.System K) {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {κ : ℝ} (hk : 0 < κ) {T_base : Test K A} {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂)
    (h : TwoBand.Volume.ModeRPFBound P hk T_base c₁) :
    TwoBand.Volume.ModeRPFBound P hk T_base c₂ := by
  obtain ⟨C_R, hCR, hpf⟩ := h
  refine ⟨C_R, hCR, fun w D h_top V_bd S_cov hcov hV => ?_⟩
  have h1 := hpf w D h_top V_bd S_cov hcov hV
  dsimp only at h1 ⊢
  linarith

/-- Concrete `ModeRPFBound` instantiation from Theorem A (`eq:A-adjustable`), with `C_R = log 7`. -/
theorem modeRPFBound_of_thm_A_adjustable {K : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] [IsGalois ℚ K]
    (J_sys : JointSystem K) {X ιG : Type} [Finite X] [Nonempty X] [Fintype ιG]
    {A : Env X}
    (T_taps : Test K A) (hT_taps : T_taps.Taps)
    (grp : ιG → JointGroup K A)
    (Y : ιG → ℝ) (hY_var : ∀ g : ιG, (grp g).centeredVar ≤ (Y g) ^ 2)
    {κ : ℝ} (hk : 0 < κ) :
    TwoBand.Volume.ModeRPFBound J_sys.sys hk
      (T_taps + ∑ g : ιG, (grp g).test κ hk)
      (∑ g : ιG, (grp g).adjustableFee (Y g)) := by
  refine ⟨Real.log 7, Real.log_nonneg (by norm_num), ?_⟩
  intro ι_w _ w D h V_bd S_cov hcov_all hV_bd
  let T_grp : Test K A := ∑ g : ιG, (grp g).test κ hk
  let DR : ι_w → Band := fun i => (D i).scale κ hk
  have hcov_aux : (∑ i : ι_w, Test.win (w i) (DR i) (h i)).Covered S_cov := by
    rw [Test.Covered, Test.all_add] at hcov_all
    exact hcov_all.2
  have hcov (i : ι_w) (v : FinPlace K) (hv : v ∉ S_cov) : v.abv (w i).d = 1 := by
    rw [Test.Covered, Test.all_sum] at hcov_aux
    have hi := hcov_aux i (Finset.mem_univ i)
    rw [Test.all_win] at hi
    exact hi v hv
  have hthm := thm_A_joint_adjustable J_sys T_taps hT_taps w DR h V_bd
    (fun σ i a => hV_bd i σ a) grp Y hY_var S_cov hcov hk
  dsimp only at hthm ⊢
  have hT_eq : T_taps + (∑ i : ι_w, Test.win (w i) (DR i) (h i)) + T_grp =
      T_taps + T_grp + ∑ i : ι_w, Test.win (w i) (DR i) (h i) := by
    abel
  have hTmod_eq :
      T_taps +
          (∑ i : ι_w, Test.win (w i) (DR i)
            (h i + max (κ * V_bd i / (DR i).lo) (κ * V_bd i / (DR i).hi))) + T_grp =
      T_taps + T_grp +
        ∑ i : ι_w, Test.win (w i) (DR i)
          (h i + max (V_bd i / (D i).lo) (V_bd i / (D i).hi)) := by
    have hsum_eq :
        (∑ i : ι_w, Test.win (w i) (DR i)
          (h i + max (κ * V_bd i / (DR i).lo) (κ * V_bd i / (DR i).hi))) =
        ∑ i : ι_w, Test.win (w i) (DR i)
          (h i + max (V_bd i / (D i).lo) (V_bd i / (D i).hi)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [DR, Band.lo_scale, Band.hi_scale, mul_div_mul_left _ _ hk.ne']
    rw [hsum_eq]; abel
  have hord_eq : κ * (Real.log 7 * ∑ i : ι_w, (w i).cut.I.mass / (DR i).lo) =
      ∑ i : ι_w, Real.log 7 * (w i).cut.I.mass / (D i).lo := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [DR, Band.lo_scale]
    field_simp [hk.ne', (D i).pos.ne']
  rw [hT_eq, hTmod_eq, hord_eq] at hthm
  linarith

/-- Concrete `ModeRPFBound` instantiation from Theorem A (`eq:A-fee` with explicit `C_*`),
with `C_R = log 7`. -/
theorem modeRPFBound_of_thm_A {K : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] [IsGalois ℚ K]
    (J_sys : JointSystem K) {X ιG : Type} [Finite X] [Nonempty X] [Fintype ιG]
    {A : Env X}
    (T_taps : Test K A) (hT_taps : T_taps.Taps)
    (grp : ιG → JointGroup K A)
    (Y : ιG → ℝ) (hY_var : ∀ g : ιG, (grp g).centeredVar ≤ (Y g) ^ 2)
    {κ : ℝ} (hk : 0 < κ) :
    TwoBand.Volume.ModeRPFBound J_sys.sys hk
      (T_taps + ∑ g : ιG, (grp g).test κ hk)
      (∑ g : ιG, (grp g).fee (Y g)) :=
  modeRPFBound_mono J_sys.sys hk
    (Finset.sum_le_sum fun g _ => (grp g).adjustableFee_le_fee (Y g))
    (modeRPFBound_of_thm_A_adjustable J_sys T_taps hT_taps grp Y hY_var hk)

/-- Exact identity connecting the single-piece archimedean kernel `A_c c [b]` with
`WindowPrice.psi (b.q / b.p)` for any single positive-width band piece `b`. -/
lemma single_marker_A_c_eq_psi {G : Type*} [DecidableEq G] (c : G → G)
    (b : BandPiece G) (hpos : b.q < b.p) :
    A_c c [b] = b.width * WindowPrice.psi (b.q / b.p) := by
  have htwo : twoA_c c [b] = singleTerm b := by
    unfold twoA_c
    have h1 : (∑ i : Fin [b].length, singleTerm ([b].get i)) = singleTerm b := by
      simp [Finset.univ_unique]
    have h2 : (∑ i : Fin [b].length, ∑ j : Fin [b].length,
        if i < j ∧ ([b].get i).label = ([b].get j).label then
          sameKernel ([b].get i) ([b].get j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hlen : [b].length = 1 := rfl
      have hi : i.val = 0 := by have := i.isLt; omega
      have hj : j.val = 0 := by have := j.isLt; omega
      have hnot : ¬ i < j := by intro h; change i.val < j.val at h; omega
      simp [hnot]
    have h3 : (∑ i : Fin [b].length, ∑ j : Fin [b].length,
        if i < j ∧ ([b].get i).label = c ([b].get j).label then
          conjKernel ([b].get i) ([b].get j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hlen : [b].length = 1 := rfl
      have hi : i.val = 0 := by have := i.isLt; omega
      have hj : j.val = 0 := by have := j.isLt; omega
      have hnot : ¬ i < j := by intro h; change i.val < j.val at h; omega
      simp [hnot]
    rw [h1, h2, h3, sub_zero, sub_zero]
  rw [A_c, htwo]
  unfold singleTerm g WindowPrice.psi BandPiece.width
  let z : ℝ := b.q / b.p
  have hz_pos : 0 < z := div_pos b.hq_pos b.hp_pos
  have hz_lt : z < 1 := (div_lt_one b.hp_pos).mpr hpos
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz_lt
  have hbq : b.q = b.p * z := (mul_div_cancel₀ b.q b.hp_pos.ne').symm
  have hbw : b.p - b.q = b.p * (1 - z) := by
    dsimp only [z]; field_simp [b.hp_pos.ne']
  have hlogq : Real.log b.q = Real.log b.p + Real.log z := by
    rw [hbq, Real.log_mul b.hp_pos.ne' hz_pos.ne']
  have hlogw : Real.log (b.p - b.q) = Real.log b.p + Real.log (1 - z) := by
    rw [hbw, Real.log_mul b.hp_pos.ne' h1z_pos.ne']
  rw [hlogq, hlogw]
  change (1 / 2) * ((1 - Real.eulerMascheroniConstant) * (b.p - b.q) +
      b.p * Real.log b.p - b.q * (Real.log b.p + Real.log z) -
      (b.p - b.q) * (Real.log b.p + Real.log (1 - z))) =
    (b.p - b.q) * ((1 - Real.eulerMascheroniConstant - Real.log (1 - z) -
      z * Real.log z / (1 - z)) / 2)
  rw [hbq]
  field_simp [b.hp_pos.ne', h1z_pos.ne']
  ring

private def singleMarkerPiece {K : Type} [Field K] [NumberField K]
    (D : Band) (κ : ℝ) (hk : 0 < κ) : BandPiece (K ≃ₐ[ℚ] K) where
  q := κ / D.hi
  p := κ / D.lo
  label := 1
  hq_pos := div_pos hk D.hi_pos
  hle := (div_lt_div_of_pos_left hk D.pos D.lt).le

/-- Convert a single full-sector integral window with `τ = 0` into a 1-piece `JointGroup`
whose test is `Test.win w D h` and whose Theorem-A fee equals `κ * (Test.win w D h).fee`. -/
private def singleMarkerGroup {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
    (w : Win K A) (D : Band) (h : ℝ) (κ : ℝ) (hk : 0 < κ) : JointGroup K A where
  d := 1
  hd := one_pos
  ω := w.cut.I.mass
  hω := w.cut.I.mass_pos
  sec _ := w.cut.I
  hmass _ := rfl
  sig _ := w.x
  typed _ := w.typed
  J := [singleMarkerPiece D κ hk]
  hJ_ne := one_pos
  hdisj := fun i j hij _ => by
    exfalso; apply hij; ext
    have hlen : ([singleMarkerPiece (K := K) D κ hk]).length = 1 := rfl
    have := i.isLt; have := j.isLt; omega
  hpos := fun i => by
    have hlen : ([singleMarkerPiece (K := K) D κ hk]).length = 1 := rfl
    have hi : i = ⟨0, one_pos⟩ := by ext; have := i.isLt; omega
    subst hi
    exact div_lt_div_of_pos_left hk D.pos D.lt
  top _ _ := h

private lemma singleMarkerGroup_spec {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w : Win K A) (hw : w.d = 1 ∧ w.cut.J = w.cut.I ∧ w.tau = 0)
    (D : Band) (h : ℝ) {κ : ℝ} (hk : 0 < κ) :
    let G := singleMarkerGroup w D h κ hk
    ∃ Y : ℝ, G.test κ hk = Test.win w D h ∧
      G.centeredVar ≤ Y ^ 2 ∧
      G.fee Y = κ * (Test.win w D h).fee := by
  intro G
  let : Fintype X := Fintype.ofFinite X
  let V_unc : ℝ := 𝔼 σ : K →+* ℂ, 𝔼 x : X, ‖σ ((w.x x : 𝓞 K) : K)‖ ^ 2
  have hV_nn : 0 ≤ V_unc :=
    Finset.expect_nonneg fun σ _ => Finset.expect_nonneg fun x _ => sq_nonneg _
  let Y : ℝ := Real.sqrt V_unc
  have hY_sq : Y ^ 2 = V_unc := Real.sq_sqrt hV_nn
  refine ⟨Y, ?_, ?_, ?_⟩
  · -- `G.test κ hk = Test.win w D h`.
    rw [JointGroup.test, Finset.sum_eq_single (⟨0, G.hd⟩ : Fin G.d)]
    · rw [MatrixBlock.test, Finset.sum_eq_single (⟨0, G.hJ_ne⟩ : Fin (G.block ⟨0, G.hd⟩).m)]
      · have hwin : Win.marker w.cut.I (fun x => (1 : K ≃ₐ[ℚ] K) • w.x x)
            (fun _ _ h0 => congrArg ((1 : K ≃ₐ[ℚ] K) • ·) (w.typed h0)) = w := by
          ext1
          · exact Cut.ext rfl hw.2.1.symm
          · funext x; exact one_smul _ _
          · exact hw.1.symm
          · exact hw.2.2.symm
        have hband : (⟨κ * (κ / D.lo)⁻¹, κ * (κ / D.hi)⁻¹,
            mul_pos hk (inv_pos.mpr (div_pos hk D.pos)),
            mul_lt_mul_of_pos_left (inv_strictAnti₀ (div_pos hk D.hi_pos)
              (div_lt_div_of_pos_left hk D.pos D.lt)) hk⟩ : Band) = D := by
          ext
          · dsimp only; field_simp [hk.ne', D.pos.ne']
          · dsimp only; field_simp [hk.ne', D.hi_pos.ne']
        change Test.win (Win.marker w.cut.I (fun x => (1 : K ≃ₐ[ℚ] K) • w.x x) _)
          (⟨κ * (κ / D.lo)⁻¹, κ * (κ / D.hi)⁻¹, _, _⟩ : Band) h = Test.win w D h
        rw [hwin, hband]
      · intro i _ hne; exfalso; apply hne; ext
        exact Nat.lt_one_iff.mp i.isLt
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro α _ hne; exfalso; apply hne; ext
      exact Nat.lt_one_iff.mp α.isLt
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · -- `G.centeredVar ≤ Y ^ 2`.
    have hle := G.centeredVar_le_uncentered
    refine hle.trans_eq ?_
    rw [hY_sq, Finset.sum_eq_single (⟨0, G.hd⟩ : Fin G.d)]
    · change 1 / (((1 : ℕ) : ℝ) * (Fintype.card (K →+* ℂ) : ℝ)) *
          (∑ σ : K →+* ℂ, 𝔼 x : X, ‖σ ((w.x x : 𝓞 K) : K)‖ ^ 2) = V_unc
      dsimp only [V_unc]
      simp only [Nat.cast_one, one_mul, Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
      ring
    · intro α _ hne; exfalso; apply hne; ext
      exact Nat.lt_one_iff.mp α.isLt
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · -- `G.fee Y = κ * (Test.win w D h).fee`.
    let b : BandPiece (K ≃ₐ[ℚ] K) :=
      { q := κ / D.hi
        p := κ / D.lo
        label := (1 : K ≃ₐ[ℚ] K)
        hq_pos := div_pos hk D.hi_pos
        hle := (div_lt_div_of_pos_left hk D.pos D.lt).le }
    have hb_pos : b.q < b.p := div_lt_div_of_pos_left hk D.pos D.lt
    have hb_w : b.width = κ * D.width := by
      simp only [b, BandPiece.width, Band.width]; ring
    have hb_rat : b.q / b.p = D.lo / D.hi := by
      dsimp only [b]; field_simp [hk.ne', D.pos.ne', D.hi_pos.ne']
    have hA_avg : A_avg (conjAction (K := K)) [b] =
        κ * D.width * WindowPrice.psi (D.lo / D.hi) := by
      unfold A_avg
      have hconst (σ : K →+* ℂ) : A_c (conjAction σ) [b] =
          κ * D.width * WindowPrice.psi (D.lo / D.hi) := by
        rw [single_marker_A_c_eq_psi _ b hb_pos, hb_w, hb_rat]
      simp_rw [hconst]
      have hcard_pos : (0 : ℝ) < (Fintype.card (K →+* ℂ) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
    have hR : R [b] = κ * D.width := by
      unfold R
      simp only [List.length_singleton, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
      exact hb_w
    have hrms : w.rms = Real.log (1 + V_unc) / 2 := by
      unfold Win.rms
      simp only [hw.2.1, ↓reduceIte, hw.2.2, mul_zero, Real.exp_zero, one_mul, hw.1]
      have hdiv1 (x : X) : ((w.x x : 𝓞 K) : K) / ((1 : 𝓞 K) : K) = (w.x x : K) := by
        rw [show ((1 : 𝓞 K) : K) = 1 from rfl, div_one]
      simp_rw [hdiv1]
      rfl
    have hy_sq : (Real.sqrt (1 + Y ^ 2)) ^ 2 = 1 + V_unc := by
      rw [Real.sq_sqrt (by positivity), hY_sq]
    unfold JointGroup.fee
    change w.cut.I.mass * (1 : ℕ) *
        (A_avg (conjAction (K := K)) [b] +
          (R [b] / 2) * Real.log ((Real.sqrt (1 + Y ^ 2)) ^ 2 +
            C_star * ((1 - 1 : ℕ) : ℝ) * Real.sqrt (1 + Y ^ 2))) =
      κ * (Test.win w D h).fee
    rw [hA_avg, hR, hy_sq]
    simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      Test.win, Test.fee_run, Cmd.fee, hrms]
    ring

/-- Decomposition of any full-sector integral base test `T_old` (`w.d = 1`, `w.cut.J = w.cut.I`,
`w.tau = 0`) into taps plus finitely many 1-piece `JointGroup`s with exact fee `κ * T_old.fee`. -/
private lemma test_split_taps_and_markers {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (T_old : Test K A) (hT : T_old.All (fun w => w.d = 1 ∧ w.cut.J = w.cut.I ∧ w.tau = 0))
    {κ : ℝ} (hk : 0 < κ) :
    ∃ (T_taps : Test K A) (k : ℕ) (grpOld : Fin k → JointGroup K A) (YOld : Fin k → ℝ),
      T_taps.Taps ∧
      T_old = T_taps + ∑ j : Fin k, (grpOld j).test κ hk ∧
      (∀ j : Fin k, (grpOld j).centeredVar ≤ (YOld j) ^ 2) ∧
      (∑ j : Fin k, (grpOld j).fee (YOld j)) = κ * T_old.fee := by
  induction T_old using Test.induct2 with
  | zero =>
    refine ⟨0, 0, Fin.elim0, Fin.elim0, ?_, by simp, fun j => j.elim0, by simp⟩
    intro w D h hm; simp at hm
  | tap a h =>
    refine ⟨Test.tap a h, 0, Fin.elim0, Fin.elim0, ?_, by simp, fun j => j.elim0, ?_⟩
    · exact Test.all_tap (fun _ => False) a h
    · simp [Test.tap, Test.fee_run, Cmd.fee]
  | win w D h =>
    rw [Test.all_win] at hT
    obtain ⟨Y, htest, hvar, hfee⟩ := singleMarkerGroup_spec w hT D h hk
    refine ⟨0, 1, fun _ => singleMarkerGroup w D h κ hk, fun _ => Y, ?_, ?_, ?_, ?_⟩
    · intro w' D' h' hm; simp at hm
    · simp [htest]
    · intro j; exact hvar
    · simp [hfee]
  | add a b iha ihb =>
    rw [Test.all_add] at hT
    obtain ⟨Ta, ka, ga, Ya, hTa, hEqa, hVa, hFa⟩ := iha hT.1
    obtain ⟨Tb, kb, gb, Yb, hTb, hEqb, hVb, hFb⟩ := ihb hT.2
    let gAll : Fin (ka + kb) → JointGroup K A := Fin.addCases (motive := fun _ => JointGroup K A) ga gb
    let YAll : Fin (ka + kb) → ℝ := Fin.addCases (motive := fun _ => ℝ) Ya Yb
    refine ⟨Ta + Tb, ka + kb, gAll, YAll, ?_, ?_, ?_, ?_⟩
    · rw [Test.Taps, Test.all_add]; exact ⟨hTa, hTb⟩
    · rw [Fin.sum_univ_add]
      have h1 : (∑ i : Fin ka, (gAll (Fin.castAdd kb i)).test κ hk) =
          ∑ i : Fin ka, (ga i).test κ hk :=
        Finset.sum_congr rfl fun i _ => by
          dsimp only [gAll]; rw [Fin.addCases_left (motive := fun _ => JointGroup K A)]
      have h2 : (∑ i : Fin kb, (gAll (Fin.natAdd ka i)).test κ hk) =
          ∑ i : Fin kb, (gb i).test κ hk :=
        Finset.sum_congr rfl fun i _ => by
          dsimp only [gAll]; rw [Fin.addCases_right (motive := fun _ => JointGroup K A)]
      rw [h1, h2, hEqa, hEqb]; abel
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · dsimp only [gAll, YAll]
        rw [Fin.addCases_left (motive := fun _ => JointGroup K A),
          Fin.addCases_left (motive := fun _ => ℝ)]
        exact hVa i
      · dsimp only [gAll, YAll]
        rw [Fin.addCases_right (motive := fun _ => JointGroup K A),
          Fin.addCases_right (motive := fun _ => ℝ)]
        exact hVb i
    · rw [Fin.sum_univ_add, map_add, mul_add]
      have h1 : (∑ i : Fin ka, (gAll (Fin.castAdd kb i)).fee (YAll (Fin.castAdd kb i))) =
          ∑ i : Fin ka, (ga i).fee (Ya i) :=
        Finset.sum_congr rfl fun i _ => by
          dsimp only [gAll, YAll]
          rw [Fin.addCases_left (motive := fun _ => JointGroup K A),
            Fin.addCases_left (motive := fun _ => ℝ)]
      have h2 : (∑ i : Fin kb, (gAll (Fin.natAdd ka i)).fee (YAll (Fin.natAdd ka i))) =
          ∑ i : Fin kb, (gb i).fee (Yb i) :=
        Finset.sum_congr rfl fun i _ => by
          dsimp only [gAll, YAll]
          rw [Fin.addCases_right (motive := fun _ => JointGroup K A),
            Fin.addCases_right (motive := fun _ => ℝ)]
      rw [h1, h2, hFa, hFb]

/-- **General `ModeRPFBound` instantiation (`thm:A` + existing full-sector markers + taps)**:
For any full-sector integral base test `T_old` (possibly containing arbitrary exact and masked
taps plus full-sector integral windows with `τ = 0`) and any finite family of conjugate-window
groups `grp : ιG → JointGroup K A` with variance bounds `Y g`, produces
`TwoBand.Volume.ModeRPFBound J_sys.sys hk (T_old + ∑ g, (grp g).test κ hk) (κ * T_old.fee + ∑ g, (grp g).fee (Y g))`. -/
theorem modeRPFBound_of_thm_A_general {K : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] [IsGalois ℚ K]
    (J_sys : JointSystem K) {X ιG : Type} [Finite X] [Nonempty X] [Fintype ιG]
    {A : Env X}
    (T_old : Test K A) (hT_old : T_old.All (fun w => w.d = 1 ∧ w.cut.J = w.cut.I ∧ w.tau = 0))
    (grp : ιG → JointGroup K A)
    (Y : ιG → ℝ) (hY_var : ∀ g : ιG, (grp g).centeredVar ≤ (Y g) ^ 2)
    {κ : ℝ} (hk : 0 < κ) :
    TwoBand.Volume.ModeRPFBound J_sys.sys hk
      (T_old + ∑ g : ιG, (grp g).test κ hk)
      (κ * T_old.fee + ∑ g : ιG, (grp g).fee (Y g)) := by
  obtain ⟨T_taps, k, grpOld, YOld, hT_taps, hT_eq, hVarOld, hFeeOld⟩ :=
    test_split_taps_and_markers T_old hT_old hk
  let grpAll : Fin k ⊕ ιG → JointGroup K A := Sum.elim grpOld grp
  let YAll : Fin k ⊕ ιG → ℝ := Sum.elim YOld Y
  have hY_all : ∀ s : Fin k ⊕ ιG, (grpAll s).centeredVar ≤ (YAll s) ^ 2 := by
    rintro (j | g)
    · exact hVarOld j
    · exact hY_var g
  have hbound := modeRPFBound_of_thm_A J_sys T_taps hT_taps grpAll YAll hY_all hk
  have htest_all : T_taps + ∑ s : Fin k ⊕ ιG, (grpAll s).test κ hk =
      T_old + ∑ g : ιG, (grp g).test κ hk := by
    rw [Fintype.sum_sum_type, hT_eq]
    simp only [grpAll, Sum.elim_inl, Sum.elim_inr]
    abel
  have hfee_all : ∑ s : Fin k ⊕ ιG, (grpAll s).fee (YAll s) =
      κ * T_old.fee + ∑ g : ιG, (grp g).fee (Y g) := by
    rw [Fintype.sum_sum_type]
    simp only [grpAll, YAll, Sum.elim_inl, Sum.elim_inr, hFeeOld]
  rwa [htest_all, hfee_all] at hbound

/-- **Calibrated-graph `ModeRPFBound` instantiation (`thm:A` asymptotic `O_N(1 / Y)` form)**:
Directly delivers the asymptotic archimedean cost
`κ * T_old.fee + ∑ g, ω_g d_g (R(J_g) log Y_g + A(J_g) + R(J_g) (1/2 + C_* (N_g - 1)) / Y_g)`
for `Y g ≥ 1`, ready for `TwoBand.Volume.Trial.ofAdmissible` and calibrated-graph assembly. -/
theorem modeRPFBound_calibrated {K : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] [IsGalois ℚ K]
    (J_sys : JointSystem K) {X ιG : Type} [Finite X] [Nonempty X] [Fintype ιG]
    {A : Env X}
    (T_old : Test K A) (hT_old : T_old.All (fun w => w.d = 1 ∧ w.cut.J = w.cut.I ∧ w.tau = 0))
    (grp : ιG → JointGroup K A)
    (Y : ιG → ℝ) (hY_ge : ∀ g : ιG, 1 ≤ Y g)
    (hY_var : ∀ g : ιG, (grp g).centeredVar ≤ (Y g) ^ 2)
    {κ : ℝ} (hk : 0 < κ) :
    TwoBand.Volume.ModeRPFBound J_sys.sys hk
      (T_old + ∑ g : ιG, (grp g).test κ hk)
      (κ * T_old.fee + ∑ g : ιG, (grp g).ω * ((grp g).d : ℝ) *
        (R (grp g).J * Real.log (Y g) + A_avg (conjAction (K := K)) (grp g).J +
          R (grp g).J * (1 / 2 + C_star * (((grp g).J.length - 1 : ℕ) : ℝ)) / Y g)) :=
  modeRPFBound_mono J_sys.sys hk
    (add_le_add le_rfl (Finset.sum_le_sum fun g _ => (grp g).fee_le_asymptotic (hY_ge g)))
    (modeRPFBound_of_thm_A_general J_sys T_old hT_old grp Y hY_var hk)

end ModeRPFBridge

end TwoBand.Archimedean
