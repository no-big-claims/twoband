import OAI.NumberTheory.Beal.WindowPrice.Recession
import OAI.NumberTheory.Beal.SpectralBound.CostBounds
import OAI.NumberTheory.Beal.JetBounds.LocalJets
import OAI.NumberTheory.Beal.ProbeCalculus.ReadFresh
import TwoBand.Volume.Chebotarev
import TwoBand.Jets.PortalOverlap

/-!
# M3.4 · Reduced-Depth Recession, Old-Band Chebotarev Echoes, and Two-Factor Portal Exchange (§8.5)

Standalone building blocks for Bridge 3B (`TwoBand.Volume.CalibratedGraphs`), proving the four
abstract analytic / probe-calculus engines of `spectral-main.tex` Section 8.5 (`lem:D5reduced`,
`eq:D5old`, `eq:D5prior`, and `eq:D5exchange`):

1. **Section 1 · Multi-Part Reduced-Depth Recession (`lem:D5reduced`)**:
   generalizes `WindowPrice.System.recession_add` to four-part tests
   `T_bg + T_marks + T_pref + T_other` with independent reduced scales `0 ≤ s_M, s_P ≤ s ≤ 1`,
   and proves the rearranged incremental saving inequalities.
2. **Section 2 · Old-Band Frobenius Echoes & Chebotarev Prime-Class Sums (`eq:D5old`)**:
   exact unscaled Frobenius echo profiles `oldEchoProfile` / `oldEchoAmount`, lab-level
   Frobenius window saving via `JetAPI.realizesProfile_frob`, weighted prime-echo integration,
   and exact Chebotarev lower/upper bounds from `ChebotarevResult.mertens` (exact `1 / [E : ℚ]`
   density, no spurious factor of `2`).
3. **Section 3 · Modular `BProbe`-to-`Afford` Bounds (`eq:D5prior`)**:
   lifts `BProbe.cap` and `BProbe.cap_modular` to `Afford` bounds for base probes and
   incremental joins `Afford (Q₂.raw.read g) (Q₁.raw.read g) (I.mass * (Q₂.cap - (Q₁ ⊓ Q₂).cap))`.
4. **Section 4 · Two-Factor Product Exchange & Decoupling (`eq:D5exchange`)**:
   abstract lab-level exchange inequality via `Read.cost_decouple` and `Read.UB.cost`, yielding
   `R_total.cost - (B_X ⊔ R_X).cost - B_Z.cost ≥ ell_Q - shortfall` directly from a common
   probe `Q_Z` sandwiched between a base prefix and an extended prefix `F_Z`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real MeasureTheory Filter NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.SpectralBound
open scoped Classical BigOperators Topology

/-! ## Section 1 · Multi-Part Reduced-Depth Recession (`lem:D5reduced`) -/

section ReducedDepthRecession

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma test_mix_scale_three {X : Type} {A : Env X} (t : Test K A)
    {a b c : ℝ} (hc : a + b = c) :
    Test.Mix 1 1 (t.scale a) (t.scale b) (t.scale c) := by
  simpa [one_mul, hc] using (Test.Mix.scale (r := a) (s := b) (t := c) (a := 1) (b := 1) t (by linarith))

omit [NumberField K] in
private lemma test_mix_convex_scale {X : Type} {A : Env X} (t : Test K A)
    {s r : ℝ} (hs : 0 < s) :
    Test.Mix (1 - s) s t (t.scale (1 - r / s)) (t.scale (1 - r)) := by
  have h1 : 1 - r = (1 - s) * 1 + s * (1 - r / s) := by
    field_simp [hs.ne']
    ring
  have hmix := Test.Mix.scale (r := 1) (s := 1 - r / s) (t := 1 - r) (a := 1 - s) (b := s) t h1
  simpa only [Test.scale_one] using hmix

private lemma test_read_add_scale_zero {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    {t₁ t₂ : Test K A} (ht₁ : t₁.Pure) :
    (t₁.scale 0 + t₂).read L = t₂.read L := by
  rw [Test.read_add, ht₁.read_scale_zero (L := L), bot_sup_eq]

/-- **Four-part reduced-depth recession (`lem:D5reduced` core):**
for pure background `T_bg`, pure residual taps `T_other`, arbitrary marker/prefix tests
`T_marks`, `T_pref`, and reduction factors `0 ≤ s_M, s_P ≤ s ≤ 1` (`0 < s`),
`(P.W v κ).cost (T_bg + T_marks + T_pref + T_other)` is bounded by the warm cost of the reduced
prior `T_bg.scale s + T_marks.scale s_M + T_pref.scale s_P` plus `(1 - s) * C(Y)` plus
`s * C(T_marks.scale (1 - s_M / s) + T_pref.scale (1 - s_P / s) + T_other)`. -/
theorem recession_reduced_four [Profiles] (P : WindowPrice.System K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (v : FinPlace K) {κ : ℝ} (hκ : 0 < κ)
    (T_bg T_marks T_pref T_other : Test K A)
    (hbg : T_bg.Pure) (hoth : T_other.Pure)
    (s s_M s_P : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    let Y := T_bg + T_marks + T_pref + T_other
    let Y_red := T_bg.scale s + T_marks.scale s_M + T_pref.scale s_P
    let Y_rem := T_marks.scale (1 - s_M / s) + T_pref.scale (1 - s_P / s) + T_other
    (P.W v κ).cost Y ≤ (P.W v κ).cost Y_red + (1 - s) * P.C.cost Y + s * P.C.cost Y_rem := by
  intro Y Y_red Y_rem
  let Y_diff := T_bg.scale (1 - s) + T_marks.scale (1 - s_M) + T_pref.scale (1 - s_P) + T_other
  have hmix1 : Test.Mix 1 1 (Y_red + T_other.scale 0) Y_diff Y := by
    have hbg_m : Test.Mix 1 1 (T_bg.scale s) (T_bg.scale (1 - s)) T_bg := by
      simpa only [Test.scale_one] using test_mix_scale_three T_bg (by ring : s + (1 - s) = 1)
    have hm_m : Test.Mix 1 1 (T_marks.scale s_M) (T_marks.scale (1 - s_M)) T_marks := by
      simpa only [Test.scale_one] using test_mix_scale_three T_marks (by ring : s_M + (1 - s_M) = 1)
    have hp_m : Test.Mix 1 1 (T_pref.scale s_P) (T_pref.scale (1 - s_P)) T_pref := by
      simpa only [Test.scale_one] using test_mix_scale_three T_pref (by ring : s_P + (1 - s_P) = 1)
    have ho_m : Test.Mix 1 1 (T_other.scale 0) T_other T_other := by
      simpa only [Test.scale_one] using test_mix_scale_three T_other (by ring : (0 : ℝ) + 1 = 1)
    exact ((hbg_m.add hm_m).add hp_m).add ho_m
  have hrec := P.recession v hκ hmix1
  have hW_eq : (P.W v κ).cost (Y_red + T_other.scale 0) = (P.W v κ).cost Y_red :=
    (P.W_transfer v hκ).cost_congr fun L => by
      rw [Test.read_add, hoth.read_scale_zero, sup_bot_eq]
  rw [hW_eq] at hrec
  have hmix2 : Test.Mix (1 - s) s Y (T_bg.scale 0 + Y_rem) Y_diff := by
    have hbg_m : Test.Mix (1 - s) s T_bg (T_bg.scale 0) (T_bg.scale (1 - s)) := by
      have h := test_mix_convex_scale T_bg (r := s) hs
      simpa [div_self hs.ne'] using h
    have hm_m : Test.Mix (1 - s) s T_marks (T_marks.scale (1 - s_M / s)) (T_marks.scale (1 - s_M)) :=
      test_mix_convex_scale T_marks (r := s_M) hs
    have hp_m : Test.Mix (1 - s) s T_pref (T_pref.scale (1 - s_P / s)) (T_pref.scale (1 - s_P)) :=
      test_mix_convex_scale T_pref (r := s_P) hs
    have ho_m : Test.Mix (1 - s) s T_other T_other T_other := Test.Mix.refl T_other s
    have hcomb := ((hbg_m.add hm_m).add hp_m).add ho_m
    have hassoc : T_bg.scale 0 + T_marks.scale (1 - s_M / s) +
        T_pref.scale (1 - s_P / s) + T_other = T_bg.scale 0 + Y_rem := by
      dsimp only [Y_rem]; abel
    rwa [hassoc] at hcomb
  have hC_mix := P.C_transfer.mix ⟨hs.le, hs1⟩ hmix2
  have hC_eq : P.C.cost (T_bg.scale 0 + Y_rem) = P.C.cost Y_rem :=
    P.C_transfer.cost_congr fun L => test_read_add_scale_zero L hbg
  rw [hC_eq] at hC_mix
  linarith

/-- Rearranged saving form of `recession_reduced_four`:
`s * (P.C.cost Y - P.C.cost Y_rem) - (P.W v κ).cost Y_red ≤ P.C.cost Y - (P.W v κ).cost Y`. -/
theorem recession_reduced_saving [Profiles] (P : WindowPrice.System K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (v : FinPlace K) {κ : ℝ} (hκ : 0 < κ)
    (T_bg T_marks T_pref T_other : Test K A)
    (hbg : T_bg.Pure) (hoth : T_other.Pure)
    (s s_M s_P : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    let Y := T_bg + T_marks + T_pref + T_other
    let Y_red := T_bg.scale s + T_marks.scale s_M + T_pref.scale s_P
    let Y_rem := T_marks.scale (1 - s_M / s) + T_pref.scale (1 - s_P / s) + T_other
    s * (P.C.cost Y - P.C.cost Y_rem) - (P.W v κ).cost Y_red ≤
      P.C.cost Y - (P.W v κ).cost Y := by
  have h := recession_reduced_four P v hκ T_bg T_marks T_pref T_other hbg hoth s s_M s_P hs hs1
  linarith

/-- Background-subtracted incremental form (`lem:D5reduced`, `eq:D5reduced`). -/
theorem recession_reduced_incremental [Profiles] (P : WindowPrice.System K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (v : FinPlace K) {κ : ℝ} (hκ : 0 < κ)
    (T_bg T_marks T_pref T_other : Test K A)
    (hbg : T_bg.Pure) (hoth : T_other.Pure)
    (s s_M s_P : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    let Y := T_bg + T_marks + T_pref + T_other
    let Y_red := T_bg.scale s + T_marks.scale s_M + T_pref.scale s_P
    let Y_rem := T_marks.scale (1 - s_M / s) + T_pref.scale (1 - s_P / s) + T_other
    s * ((P.C.cost Y - P.C.cost T_bg) - P.C.cost Y_rem) -
      ((P.W v κ).cost Y_red - s * P.C.cost T_bg) ≤
      P.C.cost Y - (P.W v κ).cost Y := by
  have h := recession_reduced_saving P v hκ T_bg T_marks T_pref T_other hbg hoth s s_M s_P hs hs1
  linarith

/-- Two-part markers-only special case (`s_P = 0`, `T_pref = 0`, pure markers) for large-prime
old-band savings (`eq:D5old`). -/
theorem recession_reduced_markers_only [Profiles] (P : WindowPrice.System K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (v : FinPlace K) {κ : ℝ} (hκ : 0 < κ)
    (T_bg T_marks T_other : Test K A)
    (hbg : T_bg.Pure) (hmarks : T_marks.Pure) (hoth : T_other.Pure)
    (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    let Y := T_bg + T_marks + T_other
    let Y_red := T_bg.scale s + T_marks.scale s
    s * ((P.C.cost Y - P.C.cost T_bg) - P.C.cost T_other) -
      ((P.W v κ).cost Y_red - s * P.C.cost T_bg) ≤
      P.C.cost Y - (P.W v κ).cost Y := by
  have h := recession_reduced_incremental P v hκ T_bg T_marks 0 T_other hbg hoth s s 0 hs hs1
  dsimp only at h ⊢
  have hY : T_bg + T_marks + 0 + T_other = T_bg + T_marks + T_other := by abel
  have hYred : T_bg.scale s + T_marks.scale s + (0 : Test K A).scale 0 =
      T_bg.scale s + T_marks.scale s := by simp
  have hYrem_eq : P.C.cost (T_marks.scale (1 - s / s) + (0 : Test K A).scale (1 - 0 / s) + T_other) =
      P.C.cost T_other := by
    rw [div_self hs.ne', sub_self, map_zero, add_zero]
    exact P.C_transfer.cost_congr fun L => test_read_add_scale_zero L hmarks
  rw [hY, hYred, hYrem_eq] at h
  exact h

end ReducedDepthRecession

/-! ## Section 2 · Old-Band Frobenius Echoes & Chebotarev Prime-Class Sums (`eq:D5old`) -/

section OldBandEcho

/-- Uniform marker depth `(log p / p) / u_min` sufficient for Frobenius resonance from
current nominal bands with lower frequency `≥ u_min` (`spectral-main.tex` L13198). -/
def oldEchoDepth (u_min : ℝ) (p : Nat.Primes) : ℝ :=
  (Real.log p.val / p.val) / u_min

/-- Exact Frobenius echo profile saved on an old band `D_old` from a current marker on
nominal band `I_nom` at scale `κ` (`spectral-main.tex` L13207). -/
def oldEchoProfile (I_nom : Band) (κ : ℝ) (D_old : Band) (p : Nat.Primes) (r : ℝ) : ℝ :=
  if r ∈ D_old ∧ r / (κ * p.val) ∈ I_nom then κ * Real.log p.val / r else 0

/-- Exact Haar integral of `oldEchoProfile` (`spectral-main.tex` L13220):
`(log p / p) * ∫_{I_nom} 1_{D_old}(p κ t) dt / t^2`. -/
def oldEchoAmount (I_nom : Band) (κ : ℝ) (D_old : Band) (p : Nat.Primes) : ℝ :=
  ∫ r, oldEchoProfile I_nom κ D_old p r ∂logHaar

private lemma prime_pos_r (p : Nat.Primes) : (0 : ℝ) < (p.val : ℝ) := by
  exact_mod_cast p.property.pos

private lemma prime_log_pos_r (p : Nat.Primes) : 0 < Real.log (p.val : ℝ) :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

lemma oldEchoDepth_pos {u_min : ℝ} (hu : 0 < u_min) (p : Nat.Primes) :
    0 < oldEchoDepth u_min p :=
  div_pos (div_pos (prime_log_pos_r p) (prime_pos_r p)) hu

lemma oldEchoDepth_anti {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (h : u₁ ≤ u₂) (p : Nat.Primes) :
    oldEchoDepth u₂ p ≤ oldEchoDepth u₁ p :=
  div_le_div_of_nonneg_left (div_pos (prime_log_pos_r p) (prime_pos_r p)).le hu₁ h

lemma oldEchoProfile_nonneg (I_nom : Band) {κ : ℝ} (hκ : 0 < κ) (D_old : Band)
    (p : Nat.Primes) (r : ℝ) :
    0 ≤ oldEchoProfile I_nom κ D_old p r := by
  unfold oldEchoProfile
  split
  · rename_i h
    have hr : 0 < r := D_old.mem_pos h.1
    exact (div_pos (mul_pos hκ (prime_log_pos_r p)) hr).le
  · exact le_rfl

lemma oldEchoProfile_le_depth (I_nom : Band) {κ : ℝ} (hκ : 0 < κ) (D_old : Band)
    (p : Nat.Primes) (r : ℝ) :
    oldEchoProfile I_nom κ D_old p r ≤ oldEchoDepth I_nom.lo p := by
  unfold oldEchoProfile oldEchoDepth
  split
  · rename_i h
    have hp := prime_pos_r p
    have hr : 0 < r := D_old.mem_pos h.1
    have hlo : I_nom.lo * (κ * p.val) ≤ r := (le_div_iff₀ (mul_pos hκ hp)).mp h.2.1
    rw [div_div, div_le_div_iff₀ hr (mul_pos hp I_nom.pos)]
    have hlog := prime_log_pos_r p
    nlinarith
  · exact (oldEchoDepth_pos I_nom.pos p).le

lemma oldEchoProfile_low (I_nom : Band) {κ : ℝ} (hκ : 0 < κ) (D_old : Band)
    (p : Nat.Primes) {r : ℝ} (hr : 0 < r) :
    r * oldEchoProfile I_nom κ D_old p r ≤ κ * Real.log p.val := by
  unfold oldEchoProfile
  split
  · rw [mul_div_cancel₀ _ hr.ne']
  · rw [mul_zero]
    exact (mul_pos hκ (prime_log_pos_r p)).le

lemma oldEchoProfile_le_old (I_nom : Band) {κ : ℝ} (hκ : 0 < κ) (D_old D_old_en : Band)
    (hsub : ∀ r, r ∈ D_old → r ∈ D_old_en) (p : Nat.Primes) {h : ℝ}
    (hh : oldEchoDepth I_nom.lo p ≤ h) (r : ℝ) :
    oldEchoProfile I_nom κ D_old p r ≤ D_old_en.up 0 h r := by
  by_cases hm : r ∈ D_old_en
  · rw [D_old_en.up_of_mem _ _ hm]
    exact le_max_of_le_right ((oldEchoProfile_le_depth I_nom hκ D_old p r).trans hh)
  · rw [D_old_en.up_of_notMem _ _ hm, oldEchoProfile,
      ite_eq_right fun h' => hm (hsub r h'.1)]

lemma oldEchoProfile_le_new (I_nom I_curr : Band) {κ : ℝ} (hκ : 0 < κ) (D_old : Band)
    (hsub : ∀ r, r ∈ I_nom.scale κ hκ → r ∈ I_curr) (p : Nat.Primes) {h : ℝ}
    (hh : oldEchoDepth I_nom.lo p ≤ h) (r : ℝ) :
    oldEchoProfile I_nom κ D_old p (p.val * r) ≤ I_curr.up 0 h r := by
  by_cases hm : r ∈ I_curr
  · rw [I_curr.up_of_mem _ _ hm]
    exact le_max_of_le_right ((oldEchoProfile_le_depth I_nom hκ D_old p _).trans hh)
  · rw [I_curr.up_of_notMem _ _ hm, oldEchoProfile, ite_eq_right]
    intro h'
    apply hm
    apply hsub
    have hp := prime_pos_r p
    rw [Band.mem_scale]
    have heq : (p.val : ℝ) * r / (κ * p.val) = r / κ := by field_simp [hp.ne', hκ.ne']
    have h2 := h'.2
    rwa [heq] at h2

lemma oldEchoProfile_window (I_nom : Band) {κ : ℝ} (hκ : 0 < κ) (D_old : Band)
    (p : Nat.Primes) :
    Window 0 (oldEchoProfile I_nom κ D_old p) := by
  refine D_old.isBand.window ?_ ?_ (fun r _ => oldEchoProfile_nonneg I_nom hκ D_old p r)
    (oldEchoDepth I_nom.lo p) (fun r _ => oldEchoProfile_le_depth I_nom hκ D_old p r)
  · have hd : MeasurableSet {r : ℝ | r / (κ * p.val) ∈ I_nom} :=
      I_nom.measurableSet.preimage (show Measurable (fun r => r / (κ * p.val)) by fun_prop)
    exact Measurable.ite (D_old.measurableSet.inter hd)
      (measurable_const.div measurable_id') measurable_const
  · exact fun _ _ h => ite_eq_right fun h' => h h'.1

lemma oldEchoAmount_nonneg (I_nom : Band) {κ : ℝ} (hκ : 0 < κ) (D_old : Band)
    (p : Nat.Primes) :
    0 ≤ oldEchoAmount I_nom κ D_old p :=
  integral_nonneg fun r => oldEchoProfile_nonneg I_nom hκ D_old p r

private lemma oldEchoProfile_rescale (I_nom : Band) {κ : ℝ} (hκ : 0 < κ) (D_old : Band)
    (p : Nat.Primes) (u : ℝ) :
    oldEchoProfile I_nom κ D_old p (κ * p.val * u) =
      if (p.val : ℝ) * (κ * u) ∈ D_old ∧ u ∈ I_nom then
        (Real.log p.val / p.val) * u⁻¹
      else 0 := by
  have hp := prime_pos_r p
  rw [oldEchoProfile, mul_div_cancel_left₀ u (mul_pos hκ hp).ne',
    show κ * (p.val : ℝ) * u = (p.val : ℝ) * (κ * u) by ring]
  split
  · rename_i h
    have hu : 0 < u := I_nom.mem_pos h.2
    field_simp [hκ.ne', hp.ne', hu.ne']
  · rfl

/-- **Lab-level Frobenius one-step window saving (`spectral-main.tex` L13200–13221):**
at an unramified finite place `v | p`, given a current marker `w_curr` on `I_curr`
(`I_nom.scale κ hκ ⊆ I_curr`) at height `h ≥ oldEchoDepth I_nom.lo p` whose signal is `g_curr`,
and an old marker `w_old` on `D_old_en` (`D_old ⊆ D_old_en`) at the same height `h` with the same
cut `w_old.cut = w_curr.cut` and signal `frob v • g_curr`, reading `w_curr` first saves at least
`w_old.cut.J.mass * oldEchoAmount I_nom κ D_old p` from the cost of `w_old`! -/
theorem oldEcho_afford [Profiles] {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ) (hu : v.abv (NumberField.discr K) = 1)
    (L : ScaledModel v κ) [L.WindowLaws]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w_curr w_old : Win K A)
    (hcut : w_old.cut = w_curr.cut)
    (hfrob : ∀ x : X, w_old.x x = frob v • w_curr.x x)
    (I_nom I_curr D_old D_old_en : Band)
    (hsub_curr : ∀ r, r ∈ I_nom.scale κ hκ → r ∈ I_curr)
    (hsub_old : ∀ r, r ∈ D_old → r ∈ D_old_en)
    {h : ℝ} (hh_pos : 0 ≤ h) (hh : oldEchoDepth I_nom.lo v.resPrime ≤ h) :
    Afford (w_old.read L D_old_en h 0) (w_curr.read L I_curr h 0)
      (w_old.cut.J.mass * (D_old_en.len * h - oldEchoAmount I_nom κ D_old v.resPrime)) := by
  let japi : JetAPI K := OAI.NumberTheory.Beal.Jets.jets K
  have hw := oldEchoProfile_window I_nom hκ D_old v.resPrime
  refine Afford.win w_old D_old_en hh_pos hw
    (fun r _ => oldEchoProfile_le_old I_nom hκ D_old D_old_en hsub_old v.resPrime hh r) ?_
  intro W x hx
  rw [Win.sees_read, Band.lid_zero] at hx
  have hsig : (fun i ω => w_old.x (x i ω)) = frob v • (fun i ω => w_curr.x (x i ω)) := by
    funext i ω
    exact hfrob (x i ω)
  rw [hsig, hcut]
  refine japi.realizesProfile_frob hκ hu hw
    (fun r hr => oldEchoProfile_low I_nom hκ D_old v.resPrime hr) ?_
  exact hx.2.mono (Band.window_up ..).toRadial (hw.dilate (prime_pos_r v.resPrime)).toRadial
    (fun r _ => oldEchoProfile_le_new I_nom I_curr hκ D_old hsub_curr v.resPrime hh r)

/-- **Weighted prime-echo integration (`spectral-main.tex` L13227–13251):**
for any nonnegative weight `w : Nat.Primes → ℝ`, if for every `u ∈ I_nom` the weighted sum over
primes `p ∈ S` with `p * (κ * u) ∈ D_old` is at least `B`, then
`B * I_nom.width ≤ ∑ p ∈ S, w p * oldEchoAmount I_nom κ D_old p`. -/
theorem oldEcho_sum_amount_weighted (I_nom : Band) {κ : ℝ} (hκ : 0 < κ) (D_old : Band)
    (S : Finset Nat.Primes) (w : Nat.Primes → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) (B : ℝ)
    (hs : ∀ u ∈ I_nom,
      B ≤ ∑ p ∈ S.filter (fun p => (p.val : ℝ) * (κ * u) ∈ D_old),
        w p * (Real.log p.val / p.val)) :
    B * I_nom.width ≤ ∑ p ∈ S, w p * oldEchoAmount I_nom κ D_old p := by
  let f (p : Nat.Primes) (u : ℝ) := w p * oldEchoProfile I_nom κ D_old p (κ * p.val * u)
  have hc (p : Nat.Primes) : 0 < κ * (p.val : ℝ) := mul_pos hκ (prime_pos_r p)
  have hi (p : Nat.Primes) (_ : p ∈ S) : Integrable (f p) logHaar :=
    ((logHaar_integrable_mul (hc p) _).mpr
      (by simpa only [sub_zero] using (oldEchoProfile_window I_nom hκ D_old p).logIntegrable)).const_mul (w p)
  calc
    B * I_nom.width
        = ∫ u, (I_nom : Set ℝ).indicator (fun u => B * u⁻¹) u ∂logHaar := by
          rw [integral_indicator I_nom.measurableSet, integral_const_mul, I_nom.integral_inv]
    _ ≤ ∫ u, ∑ p ∈ S, f p u ∂logHaar := by
          refine integral_mono
            ((integrable_indicator_iff I_nom.measurableSet).mpr (I_nom.integrable_inv.const_mul B))
            (integrable_finsetSum S hi) fun u => ?_
          by_cases hu : u ∈ (I_nom : Set ℝ)
          · rw [Set.indicator_of_mem hu]
            have hu_pos : 0 < u := I_nom.mem_pos hu
            refine (mul_le_mul_of_nonneg_right (hs u hu) (inv_pos.mpr hu_pos).le).trans_eq ?_
            rw [Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            dsimp only [f]
            rw [oldEchoProfile_rescale I_nom hκ D_old p u]
            by_cases hm : (p.val : ℝ) * (κ * u) ∈ D_old
            · simp only [hm, show u ∈ I_nom from hu, and_self, ↓reduceIte]; ring
            · simp [hm]
          · rw [Set.indicator_of_notMem hu]
            exact Finset.sum_nonneg fun p hp =>
              mul_nonneg (hw p hp) (oldEchoProfile_nonneg I_nom hκ D_old p _)
    _ = ∑ p ∈ S, w p * oldEchoAmount I_nom κ D_old p := by
          rw [integral_finsetSum S hi]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [f, oldEchoAmount]
          rw [integral_const_mul, logHaar_integral_mul (hc p)]

/-- **Chebotarev exact old-band echo lower bound (`eq:D5old`, `spectral-main.tex` L13233–13250):**
for a fixed Frobenius element `φ : Gal(E/ℚ)`, given `ChebotarevResult E`, `κ > 0`, nominal current
band `I_nom`, old band `D_old` with `2 ≤ D_old.lo / (κ * I_nom.hi)`, and any finite prime set `S`
containing all primes in `(D_old.lo / (κ * I_nom.hi), D_old.hi / (κ * I_nom.lo))`,
`∑ p ∈ S, frobWeight E φ p * oldEchoAmount I_nom κ D_old p ≥ (D_old.len / [E : ℚ] - C_φ * exp(-c √(log A_0))) * I_nom.width`! -/
theorem chebotarev_sum_oldEchoAmount {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (hCheb : ChebotarevResult E) (φ : Gal(E/ℚ)) :
    ∃ C > (0 : ℝ), ∀ (I_nom D_old : Band) {κ : ℝ}, 0 < κ → ∀ (S : Finset Nat.Primes),
      2 ≤ D_old.lo / (κ * I_nom.hi) →
      (∀ p : Nat.Primes, D_old.lo / (κ * I_nom.hi) < (p.val : ℝ) →
        (p.val : ℝ) < D_old.hi / (κ * I_nom.lo) → p ∈ S) →
      (D_old.len / (Module.finrank ℚ E : ℝ) -
        C * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * I_nom.hi))))) * I_nom.width ≤
        ∑ p ∈ S, frobWeight E φ p * oldEchoAmount I_nom κ D_old p := by
  obtain ⟨C, hC_pos, hmert⟩ := hCheb.mertens φ
  refine ⟨C, hC_pos, fun I_nom D_old {κ} hκ S hA2 hS_cov => ?_⟩
  have hfw_nn : ∀ p ∈ S, 0 ≤ frobWeight E φ p := fun p _ =>
    Finset.sum_nonneg fun v _ => v.place.weight_pos.le
  refine oldEcho_sum_amount_weighted I_nom hκ D_old S (frobWeight E φ) hfw_nn _ fun u hu => ?_
  have hu_pos : 0 < u := I_nom.mem_pos hu
  let A_u : ℝ := D_old.lo / (κ * u)
  let B_u : ℝ := D_old.hi / (κ * u)
  have hA0_le : D_old.lo / (κ * I_nom.hi) ≤ A_u :=
    div_le_div_of_nonneg_left D_old.pos.le (mul_pos hκ hu_pos)
      (mul_le_mul_of_nonneg_left hu.2.le hκ.le)
  have hAu2 : 2 ≤ A_u := hA2.trans hA0_le
  have hAu_pos : 0 < A_u := by linarith
  have hAu_le_Bu : A_u ≤ B_u :=
    div_le_div_of_nonneg_right D_old.lt.le (mul_pos hκ hu_pos).le
  have hBu_le : B_u ≤ D_old.hi / (κ * I_nom.lo) :=
    div_le_div_of_nonneg_left D_old.hi_pos.le (mul_pos hκ I_nom.pos)
      (mul_le_mul_of_nonneg_left hu.1 hκ.le)
  let s_u : Finset Nat.Primes := S.filter (fun p => (p.val : ℝ) * (κ * u) ∈ D_old)
  have hs_lo : ∀ p : Nat.Primes, A_u < (p.val : ℝ) → (p.val : ℝ) < B_u → p ∈ s_u := by
    intro p h1 h2
    refine Finset.mem_filter.mpr ⟨hS_cov p (hA0_le.trans_lt h1) (h2.trans_le hBu_le), ?_⟩
    rw [Band.mem_iff]
    exact ⟨((div_lt_iff₀ (mul_pos hκ hu_pos)).mp h1).le, (lt_div_iff₀ (mul_pos hκ hu_pos)).mp h2⟩
  have hs_hi : ∀ p ∈ s_u, A_u ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ B_u := by
    intro p hp
    have hm := (Band.mem_iff ..).mp (Finset.mem_filter.mp hp).2
    exact ⟨(div_le_iff₀ (mul_pos hκ hu_pos)).mpr hm.1,
      (le_div_iff₀ (mul_pos hκ hu_pos)).mpr hm.2.le⟩
  have hm := hmert A_u B_u hAu2 hAu_le_Bu s_u hs_lo hs_hi
  have hBA : Real.log (B_u / A_u) = D_old.len := by
    have hdiv : B_u / A_u = D_old.hi / D_old.lo := by
      dsimp only [A_u, B_u]
      field_simp [(mul_pos hκ hu_pos).ne', D_old.pos.ne']
    rw [hdiv, Band.len]
  rw [hBA] at hm
  have herr_mono : C * Real.exp (-hCheb.c * Real.sqrt (Real.log A_u)) ≤
      C * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * I_nom.hi)))) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_pos.le
    refine mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt ?_) (neg_nonpos.mpr hCheb.c_pos.le)
    exact Real.log_le_log (by linarith) hA0_le
  have hsum_comm : ∑ p ∈ s_u, frobWeight E φ p * (Real.log p.val / p.val) =
      ∑ p ∈ s_u, (Real.log p.val / p.val) * frobWeight E φ p :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsum_comm]
  linarith [(abs_le.mp hm).1, herr_mono]

/-- **Chebotarev prime-interval upper bound for error sums (`spectral-main.tex` L13265–13272):**
summing `ChebotarevResult.mertens` over all `φ : Gal(E/ℚ)` bounds `∑ p ∈ S, log p / p` on any
unramified prime range `[A, B]` (`2 ≤ A ≤ B`) by `log (B / A) + C_E * exp(-c √(log A))`. -/
theorem chebotarev_sum_log_div_prime_le {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (hCheb : ChebotarevResult E) :
    ∃ C > (0 : ℝ), ∀ (A B : ℝ) (S : Finset Nat.Primes),
      2 ≤ A → A ≤ B →
      (∀ p ∈ S, A ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ B) →
      (∀ p ∈ S, ∀ v ∈ pPlaces E p.val, v.abv (NumberField.discr E) = 1) →
      ∑ p ∈ S, Real.log p.val / p.val ≤
        Real.log (B / A) + C * Real.exp (-hCheb.c * Real.sqrt (Real.log A)) := by
  have hex : ∀ φ : Gal(E/ℚ), ∃ C > (0 : ℝ), ∀ A B : ℝ, 2 ≤ A → A ≤ B →
      ∀ s : Finset Nat.Primes,
        (∀ p : Nat.Primes, A < (p.val : ℝ) → (p.val : ℝ) < B → p ∈ s) →
        (∀ p ∈ s, A ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ B) →
        |∑ p ∈ s, (Real.log p.val / p.val) * frobWeight E φ p -
          Real.log (B / A) / (Module.finrank ℚ E : ℝ)| ≤ C * Real.exp (-hCheb.c * Real.sqrt (Real.log A)) :=
    hCheb.mertens
  choose C_φ hC_pos hmert using hex
  let C_tot : ℝ := ∑ φ : Gal(E/ℚ), C_φ φ
  have hC_tot_pos : 0 < C_tot :=
    Finset.sum_pos (fun φ _ => hC_pos φ) ⟨1, Finset.mem_univ 1⟩
  refine ⟨C_tot, hC_tot_pos, fun A B S hA2 hAB hS_rng hS_unram => ?_⟩
  let S_full : Finset Nat.Primes :=
    S ∪ (PrimeEstimate.primes (Real.log B)).filter (fun p => A ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ B)
  have hS_sub : S ⊆ S_full := Finset.subset_union_left
  have hfull_cov : ∀ p : Nat.Primes, A < (p.val : ℝ) → (p.val : ℝ) < B → p ∈ S_full := fun p h1 h2 => by
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, h1.le, h2.le⟩)
    rw [PrimeEstimate.mem_primes]
    exact Real.log_le_log (prime_pos_r p) h2.le
  have hfull_rng : ∀ p ∈ S_full, A ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ B := fun p hp => by
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact hS_rng p h1
    · exact (Finset.mem_filter.mp h2).2
  have hfw_sum1 : ∀ p ∈ S, ∑ φ : Gal(E/ℚ), frobWeight E φ p = 1 := fun p hp => by
    unfold frobWeight
    have hfib : ∑ φ : Gal(E/ℚ),
        ∑ v ∈ (pPlaces E p.val).filter (fun v => v.abv (NumberField.discr E) = 1 ∧ frob v = φ),
          v.place.weight =
        ∑ v ∈ pPlaces E p.val, v.place.weight := by
      have hfilt : ∀ φ : Gal(E/ℚ),
          (pPlaces E p.val).filter (fun v => v.abv (NumberField.discr E) = 1 ∧ frob v = φ) =
          (pPlaces E p.val).filter (fun v => frob v = φ) := fun φ => by
        ext v; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hm, _, hf⟩ => ⟨hm, hf⟩, fun ⟨hm, hf⟩ => ⟨hm, hS_unram p hp v hm, hf⟩⟩
      simp_rw [hfilt]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hfib]
    have hbase := Place.sum_weight_base E (some p)
    rw [← hbase]
    have hfin : Function.HasFiniteSupport (fun w : Place E =>
        if w.base = some p then w.weight else 0) :=
      (Place.finite_base E (some p)).subset fun w hw =>
        of_not_not fun h0 => hw (ite_eq_right h0)
    rw [Place.finsum_split hfin]
    have hinf : (∑ w : InfinitePlace E,
        if (Place.inf w).base = some p then (Place.inf w).weight else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => by change (if none = some p then _ else 0) = 0; simp
    rw [hinf, zero_add]
    have hfin_f : Function.HasFiniteSupport (fun v : FinPlace E =>
        if (Place.fin v).base = some p then (Place.fin v).weight else 0) :=
      (FinPlace.finite_resPrime E p.val).subset fun v hv => by
        by_contra hne
        apply hv
        change (if some v.resPrime = some p then _ else 0) = 0
        have hne' : v.resPrime ≠ p := fun heq => hne (by simp [heq])
        simp [hne']
    rw [finsum_eq_sum_of_support_subset _ (s := pPlaces E p.val) fun v hv => by
      simp only [Function.mem_support, ne_eq] at hv
      have hbp : (Place.fin v).base = some p := by
        by_contra hne; exact hv (ite_eq_right hne)
      have hres : v.resPrime = p := Option.some.inj hbp
      exact Finset.mem_coe.mpr (mem_pPlaces.mpr (congrArg Subtype.val hres))]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hbp : (Place.fin v).base = some p := by
      change some v.resPrime = some p
      exact congrArg some (Subtype.ext (mem_pPlaces.mp hv))
    rw [ite_eq_left hbp]
  have hcard : (Fintype.card Gal(E/ℚ) : ℝ) = (Module.finrank ℚ E : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have he_ne : (Module.finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  calc
    ∑ p ∈ S, Real.log p.val / p.val
        = ∑ p ∈ S, (Real.log p.val / p.val) * ∑ φ : Gal(E/ℚ), frobWeight E φ p :=
          Finset.sum_congr rfl fun p hp => by rw [hfw_sum1 p hp, mul_one]
    _ = ∑ φ : Gal(E/ℚ), ∑ p ∈ S, (Real.log p.val / p.val) * frobWeight E φ p := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ φ : Gal(E/ℚ), ∑ p ∈ S_full, (Real.log p.val / p.val) * frobWeight E φ p := by
          refine Finset.sum_le_sum fun φ _ => Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun p _ _ => ?_
          exact mul_nonneg (div_pos (prime_log_pos_r p) (prime_pos_r p)).le
            (Finset.sum_nonneg fun v _ => v.place.weight_pos.le)
    _ ≤ ∑ φ : Gal(E/ℚ), (Real.log (B / A) / (Module.finrank ℚ E : ℝ) +
          C_φ φ * Real.exp (-hCheb.c * Real.sqrt (Real.log A))) := by
          refine Finset.sum_le_sum fun φ _ => ?_
          have hm := (abs_le.mp (hmert φ A B hA2 hAB S_full hfull_cov hfull_rng)).2
          linarith
    _ = Real.log (B / A) + C_tot * Real.exp (-hCheb.c * Real.sqrt (Real.log A)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            hcard, mul_div_cancel₀ _ he_ne, ← Finset.sum_mul]

end OldBandEcho

/-! ## Section 3 · Modular `BProbe`-to-`Afford` Bounds (`eq:D5prior`) -/

section BProbeAfford

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {I : Sector} {g : ∀ i, X i → Y i}

/-- Base capacity `Afford` bound for any `BProbe Q`: `Afford (Q.raw.read g) ⊥ (I.mass * Q.cap)`. -/
theorem bprobe_afford_base (hg : ∀ᶠ i in u, (A i).Typed I (g i)) (Q : BProbe L I Y) :
    Afford (A := A) (Q.raw.read g) ⊥ (I.mass * Q.cap) := by
  refine Afford.base hg Q.raw Q.floor ?_
  rw [Probe.cap_zero, Q.len_raw]

/-- Incremental modular `Afford` bound (`spectral-main.tex` L13350):
given `Q₁, Q₂ : BProbe L I Y`, reading `Q₁ ⊔ Q₂` over `Q₁` costs at most
`I.mass * (Q₂.cap - (Q₁ ⊓ Q₂).cap)`. -/
theorem bprobe_afford_sup_over (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (Q₁ Q₂ : BProbe L I Y) :
    Afford (A := A) ((Q₁ ⊔ Q₂).raw.read g) (Q₁.raw.read g)
      (I.mass * (Q₂.cap - (Q₁ ⊓ Q₂).cap)) := by
  refine Afford.read hg (Q₁ ⊔ Q₂).raw Q₁.raw ?_ (fun W x hx => ((World.sees_read hg).mp hx).2)
  rw [Probe.defect_of_ge (show Q₁.raw ≤ (Q₁ ⊔ Q₂).raw from le_sup_left),
    BProbe.len_raw (Q₁ ⊔ Q₂), BProbe.len_raw Q₁, ← map_sub]
  have hmod : (Q₁ ⊔ Q₂).cap - Q₁.cap = Q₂.cap - (Q₁ ⊓ Q₂).cap := by
    linarith [BProbe.cap_modular Q₁ Q₂]
  rw [← mul_sub, hmod]

/-- Direct incremental `Afford` bound for `Q₂` over `Q₁` (`Q₂ ≤ Q₁ ⊔ Q₂`):
`Afford (Q₂.raw.read g) (Q₁.raw.read g) (I.mass * (Q₂.cap - (Q₁ ⊓ Q₂).cap))`. -/
theorem bprobe_afford_over (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (Q₁ Q₂ : BProbe L I Y) :
    Afford (A := A) (Q₂.raw.read g) (Q₁.raw.read g)
      (I.mass * (Q₂.cap - (Q₁ ⊓ Q₂).cap)) :=
  (bprobe_afford_sup_over hg Q₁ Q₂).mono
    (Read.le_iff.mpr fun W x hx => by
      rw [World.sees_read hg] at hx ⊢
      exact ⟨hx.1, (Probe.le_iff.mp (show Q₂.raw ≤ (Q₁ ⊔ Q₂).raw from le_sup_right)) W _ hx.2⟩)
    le_rfl

/-- `BProbe` upgrade bound between `Q ≤ F`:
`Afford (F.raw.read g) (Q.raw.read g) (I.mass * (F.cap - Q.cap))`. -/
theorem bprobe_afford_upgrade (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    {Q F : BProbe L I Y} (hQF : Q ≤ F) :
    Afford (A := A) (F.raw.read g) (Q.raw.read g) (I.mass * (F.cap - Q.cap)) := by
  have h := bprobe_afford_over hg Q F
  rwa [inf_eq_left.mpr hQF] at h

end BProbeAfford

/-! ## Section 4 · Two-Factor Product Exchange & Decoupling (`eq:D5exchange`) -/

section ProductExchange

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Z : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Z i)}

/-- **Abstract two-factor exchange inequality (`spectral-main.tex` L13441–13470):**
over the independent product environment `A.prod B`, let:
- `B_X, R_X : Read L A` be the `X`-base and `X`-only tap readings,
- `B_Z, Q_Z, F_Z : Read L B` be the `Z`-base, common probe `Q_Z`, and extended prefix `F_Z`,
- `R_mix : Read L (A.prod B)` be the mixed tap reading, with `R_total := B_X.left B ⊔ B_Z.right A ⊔ R_mix`,
- `D_Z : Read L B` be a decoupling reading on `Z` (e.g. a full tap revealing `Z`) such that
  `(B_X ⊔ R_X).left B ≤ R_total ⊔ D_Z.right A`.

If `Q_Z.right A ≤ R_total` (mixed taps + bases supply `Q_Z` on `Z`) and
`Afford F_Z Q_Z (ell_F - ell_Q)`, then:
`ell_Q - (ell_F - ((B_Z ⊔ F_Z).cost - B_Z.cost)) ≤ R_total.cost - (B_X ⊔ R_X).cost - B_Z.cost`!
Equivalently, `R_total.cost + (B_Z ⊔ F_Z).cost - ...` (expressed in `Asymptotic u` so it works
directly inside any lab `ScaledModel v κ` before `transfer_price`)! -/
theorem prod_exchange_cost_lower
    (B_X R_X : Read L A) (B_Z Q_Z F_Z D_Z : Read L B)
    (R_mix : Read L (fun i => (A i).prod (B i)))
    {gap : ℝ}
    (hF_ub : Afford F_Z Q_Z gap)
    (hQ_supply : Q_Z.right A ≤ B_X.left B ⊔ B_Z.right A ⊔ R_mix)
    (hdecouple : (B_X ⊔ R_X).left B ≤ (B_X.left B ⊔ B_Z.right A ⊔ R_mix) ⊔ D_Z.right A) :
    let R_total := B_X.left B ⊔ B_Z.right A ⊔ R_mix
    (B_Z ⊔ F_Z).cost - Asymptotic.const u gap ≤ R_total.cost - (B_X ⊔ R_X).cost := by
  intro R_total
  have hT_le : (B_Z ⊔ Q_Z).right A ≤ R_total := by
    have hsup : (B_Z ⊔ Q_Z).right A = B_Z.right A ⊔ Q_Z.right A :=
      Read.comap_sup (Eventually.of_forall fun _ => Env.local_snd) B_Z Q_Z
    rw [hsup]
    exact sup_le (le_sup_of_le_left le_sup_right) hQ_supply
  have hdec := Read.cost_decouple (S := B_X ⊔ R_X) (T := B_Z ⊔ Q_Z) (R := R_total)
    hT_le D_Z hdecouple
  have hup : (B_Z ⊔ F_Z).cost ≤ (B_Z ⊔ Q_Z).cost + Asymptotic.const u gap := by
    have hub : (B_Z ⊔ F_Z).UB (B_Z ⊔ Q_Z) (Asymptotic.const u gap) := hF_ub.sup_left B_Z
    exact Read.UB.cost hub
  generalize (B_Z ⊔ F_Z).cost = cF at hup ⊢
  generalize (B_Z ⊔ Q_Z).cost = cQ at hdec hup
  generalize (B_X ⊔ R_X).cost = cX at hdec ⊢
  generalize R_total.cost = cR at hdec ⊢
  generalize Asymptotic.const u gap = cg at hup ⊢
  have h1 : cF + cX ≤ cR + cg := by
    calc cF + cX
        ≤ (cQ + cg) + cX := add_le_add hup le_rfl
      _ = (cX + cQ) + cg := by rw [add_right_comm, add_comm cQ cX]
      _ ≤ cR + cg := add_le_add hdec le_rfl
  exact sub_le_sub_iff.mpr h1

/-- Real-valued lab-price version of `prod_exchange_cost_lower` for a `ScaledModel v κ` and
tests `T_X, T_Z, T_v, T_mix, T_ext`, ready for `transfer_price (P.W_transfer v hk)`! -/
theorem prod_exchange_testPrice_lower {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z]
    {A : Env X} {B : Env Z}
    (T_X T_v : Test K A) (T_Z T_ext : Test K B) (T_mix : Test K (A.prod B))
    (Q_Z D_Z : Read L.series (fun _ => B))
    {ell_Q ell_F : ℝ}
    (hT_X_le_v : T_X.read L ≤ T_v.read L)
    (hT_Z_le_ext : T_Z.read L ≤ T_ext.read L)
    (hT_mix_bases : (T_X.read L).left (fun _ => B) ≤ T_mix.read L ∧
      (T_Z.read L).right (fun _ => A) ≤ T_mix.read L)
    (hF_ub : Afford (T_ext.read L) Q_Z (ell_F - ell_Q))
    (hQ_supply : Q_Z.right (fun _ => A) ≤ T_mix.read L)
    (hdecouple : (T_v.read L).left (fun _ => B) ≤ T_mix.read L ⊔ D_Z.right (fun _ => A)) :
    L.testPrice.cost T_v + L.testPrice.cost T_ext - (ell_F - ell_Q) ≤ L.testPrice.cost T_mix := by
  have hR_eq : (T_X.read L).left (fun _ => B) ⊔ (T_Z.read L).right (fun _ => A) ⊔ T_mix.read L =
      T_mix.read L :=
    sup_eq_right.mpr (sup_le hT_mix_bases.1 hT_mix_bases.2)
  have hdec := prod_exchange_cost_lower (T_X.read L) (T_v.read L) (T_Z.read L) Q_Z (T_ext.read L)
    D_Z (T_mix.read L) hF_ub (by rwa [hR_eq]) (by
      rwa [hR_eq, sup_eq_right.mpr hT_X_le_v])
  rw [hR_eq, sup_eq_right.mpr hT_X_le_v, sup_eq_right.mpr hT_Z_le_ext] at hdec
  rw [← Asymptotic.const_le (u := L.U)]
  rw [map_sub, map_add, L.const_testPrice, L.const_testPrice, L.const_testPrice]
  have h1 := sub_le_sub_iff.mp hdec
  have h2 : (T_v.read L).cost + (T_ext.read L).cost ≤
      (T_mix.read L).cost + Asymptotic.const L.U (ell_F - ell_Q) := by
    rwa [add_comm] at h1
  exact sub_le_iff_le_add.mpr h2

/-- Warm-price version of `prod_exchange_testPrice_lower`, transferred across all labs
`L : ScaledModel v κ` via `P.W_transfer v hk` (`eq:D5exchange` core). -/
theorem prod_exchange_warm_lower [Profiles] {K : Type} [Field K] [NumberField K]
    (P : WindowPrice.System K) {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ)
    {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z]
    {A : Env X} {B : Env Z}
    (T_X T_v : Test K A) (T_Z T_ext : Test K B) (T_mix : Test K (A.prod B))
    {ell_Q ell_F : ℝ}
    (hlab : ∀ (L : ScaledModel v κ),
      ∃ (Q_Z D_Z : Read L.series (fun _ => B)),
        T_X.read L ≤ T_v.read L ∧
        T_Z.read L ≤ T_ext.read L ∧
        (T_X.read L).left (fun _ => B) ≤ T_mix.read L ∧
        (T_Z.read L).right (fun _ => A) ≤ T_mix.read L ∧
        Afford (T_ext.read L) Q_Z (ell_F - ell_Q) ∧
        Q_Z.right (fun _ => A) ≤ T_mix.read L ∧
        (T_v.read L).left (fun _ => B) ≤ T_mix.read L ⊔ D_Z.right (fun _ => A)) :
    (P.W v κ).cost T_v + (P.W v κ).cost T_ext - (ell_F - ell_Q) ≤ (P.W v κ).cost T_mix := by
  transfer_price (P.W_transfer v hκ)
  intro L
  obtain ⟨Q_Z, D_Z, h1, h2, h3, h4, h5, h6, h7⟩ := hlab L
  exact prod_exchange_testPrice_lower L T_X T_v T_Z T_ext T_mix Q_Z D_Z h1 h2 ⟨h3, h4⟩ h5 h6 h7

end ProductExchange

end TwoBand.Volume
