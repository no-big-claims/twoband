import TwoBand.Archimedean.Main
import TwoBand.Calibration.TheoremCParams
import TwoBand.Volume.CalibratedGraphTests
import TwoBand.Volume.VolumeIneq

/-!
# M3.10a · Calibrated Graph Setup, `FilteredJetSupply`, `fee_le`, `price_le`, and `cold_le`

TheoremC-parametric core assembly for Bridge 3B (`TwoBand.Volume.CalibratedGraphs`):
depends only on `TwoBand.Calibration.TheoremCParams` (`CalibratedSystem`),
`TwoBand.Archimedean.Main` (`JointSystem`, `modeRPFBound_calibrated`), and
`TwoBand.Volume.CalibratedGraphTests`.

1. **Section 0 · `FrameGraphSetup`, Multi-Band `oldEcho`, and `T_other` Bounds**:
   - `oldEcho_disjoint_family_afford`: extends `oldEcho_afford` to a finite pairwise-disjoint family
     of current markers sharing the same Galois label, saving `∑ i ∈ s, oldEchoAmount`.
   - `FrameGraphSetup pf a A` bundling all `G`-independent frame/portal/depth/metric objects
     with strict unit separation `t_h blk + 1 ≤ U` and `t_h h₂ + 1 ≤ t_h h₁` (`h₁ < h₂`).
   - `exact_taps_cold_cost_le`: universal `O(G ^ 115)` bound on exact-tap `P.C.cost / denom`.
2. **Section 1 · `FilteredJetSupply` Bridge (`calibrated_filteredJetSupply`)**.
3. **Section 2 · `fee_le` Bridge (`calibrated_fee_le`)**.
4. **Section 3 · `price_le` & `cold_le` Bridges (`calibrated_price_le`, `calibrated_cold_le`)**.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real Filter Topology NumberField Matrix MeasureTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.Jets
open TwoBand.Archimedean TwoBand.Calibration TwoBand.Calibration.Period
open TwoBand.Calibration.Period.Schedule.CorrectedRoute TwoBand.Jets
open TwoBand.Height TwoBand.Height.MetricFlag TwoBand.Core
open TwoBand.Calibration.TheoremC
open scoped BigOperators Classical OAI.NumberTheory.Beal.Jets

local instance {p : Nat.Primes} : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => by
    have h1 : ‖((p.val : OC p) : ℂ_[p])‖ = 1 :=
      OAI.NumberTheory.Transcendence.Arith.Local.isUnit_iff_norm.mp hu
    have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
    rw [h2] at h1
    exact (OAI.NumberTheory.Transcendence.Arith.Local.norm_p_lt_one p.val ℂ_[p]).ne h1⟩

/-- Canonical `Profiles` instance matching `Archimedean.Main.canonicalProfiles`. -/
abbrev canonicalProfiles : Profiles := @profiles (@bose Cone.costs)

local instance : Profiles := canonicalProfiles

/-! ## Section 0 · `oldEcho_disjoint_family_afford`, `T_other` Bounds, and `FrameGraphSetup` -/

section SetupAndHelpers

/-- **Multi-band disjoint-family Frobenius echo `Afford` (`eq:D5old` multi-slot core):**
at an unramified place `v | p`, given a finite set `s` of pairwise-disjoint nominal bands
`I_nom i` sharing the SAME current marker `w_curr` (with `w_old.x = frob v • w_curr.x` and
`w_old.cut = w_curr.cut`), reading `s.sup (fun i => w_curr.read L (I_curr i) h 0)` first saves
the EXACT sum `w_old.cut.J.mass * ∑ i ∈ s, oldEchoAmount (I_nom i) κ D_old v.resPrime`! -/
theorem oldEcho_disjoint_family_afford [Profiles] {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ) (hu : v.abv (NumberField.discr K) = 1)
    (L : ScaledModel v κ) [L.WindowLaws]
    {X ι : Type} [Finite X] [Nonempty X] {A : Env X}
    (s : Finset ι) (w_curr w_old : Win K A)
    (hcut : w_old.cut = w_curr.cut)
    (hfrob : ∀ x : X, w_old.x x = frob v • w_curr.x x)
    (I_nom I_curr : ι → Band)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i => (I_nom i : Set ℝ)))
    (hsub_curr : ∀ i ∈ s, ∀ r, r ∈ (I_nom i).scale κ hκ → r ∈ I_curr i)
    (D_old D_old_en : Band)
    (hsub_old : ∀ r, r ∈ D_old → r ∈ D_old_en)
    {h : ℝ} (hh_pos : 0 ≤ h) (hh : ∀ i ∈ s, oldEchoDepth (I_nom i).lo v.resPrime ≤ h) :
    Afford (w_old.read L D_old_en h 0)
      (s.sup fun i => w_curr.read L (I_curr i) h 0)
      (w_old.cut.J.mass *
        (D_old_en.len * h - ∑ i ∈ s, oldEchoAmount (I_nom i) κ D_old v.resPrime)) := by
  by_cases hs : s.Nonempty
  · let japi : JetAPI K := OAI.NumberTheory.Beal.Jets.jets K
    let g_i (i : ι) (r : ℝ) : ℝ := oldEchoProfile (I_nom i) κ D_old v.resPrime r
    let g_tot (r : ℝ) : ℝ := ∑ i ∈ s, g_i i r
    have hdisj_pt : ∀ r : ℝ, ∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ ≠ i₂ → g_i i₁ r = 0 ∨ g_i i₂ r = 0 := by
      intro r i₁ hi₁ i₂ hi₂ hne
      by_contra hboth
      push Not at hboth
      have h1 : r ∈ D_old ∧ r / (κ * (v.resPrime.val : ℝ)) ∈ I_nom i₁ := by
        by_contra hc; exact hboth.1 (by simp [g_i, oldEchoProfile, hc])
      have h2 : r ∈ D_old ∧ r / (κ * (v.resPrime.val : ℝ)) ∈ I_nom i₂ := by
        by_contra hc; exact hboth.2 (by simp [g_i, oldEchoProfile, hc])
      exact Set.disjoint_left.mp (hdisj hi₁ hi₂ hne) h1.2 h2.2
    have hg_eq_single : ∀ r : ℝ, g_tot r = 0 ∨ ∃ i ∈ s, g_tot r = g_i i r := by
      intro r
      by_cases hex : ∃ i ∈ s, g_i i r ≠ 0
      · obtain ⟨i₀, hi₀, hne0⟩ := hex
        right
        refine ⟨i₀, hi₀, Finset.sum_eq_single i₀ (fun i hi hne => ?_) (fun hnot => absurd hi₀ hnot)⟩
        exact (hdisj_pt r i hi i₀ hi₀ hne).resolve_right hne0
      · push Not at hex
        left
        exact Finset.sum_eq_zero hex
    have hg_nn : ∀ r : ℝ, 0 ≤ g_tot r := fun r =>
      Finset.sum_nonneg fun i _ => oldEchoProfile_nonneg (I_nom i) hκ D_old v.resPrime r
    have hg_le_h : ∀ r : ℝ, g_tot r ≤ h := fun r => by
      rcases hg_eq_single r with h0 | ⟨i, hi, heq⟩
      · rw [h0]; exact hh_pos
      · rw [heq]; exact (oldEchoProfile_le_depth (I_nom i) hκ D_old v.resPrime r).trans (hh i hi)
    have hg_win : Window 0 g_tot := by
      refine D_old.isBand.window ?_ ?_ (fun r _ => hg_nn r) h (fun r _ => hg_le_h r)
      · refine Finset.measurable_sum s fun i _ => ?_
        exact (oldEchoProfile_window (I_nom i) hκ D_old v.resPrime).measurable
      · intro r _ hr
        refine Finset.sum_eq_zero fun i _ => ?_
        exact ite_eq_right fun h' => hr h'.1
    have hg_le_old : ∀ r : ℝ, 0 < r → g_tot r ≤ D_old_en.up 0 h r := fun r _ => by
      by_cases hm : r ∈ D_old_en
      · rw [D_old_en.up_of_mem _ _ hm]; exact le_max_of_le_right (hg_le_h r)
      · rw [D_old_en.up_of_notMem _ _ hm]
        have h0 : g_tot r = 0 := Finset.sum_eq_zero fun i _ =>
          ite_eq_right fun h' => hm (hsub_old r h'.1)
        rw [h0]
    have hg_int : ∫ r, g_tot r ∂logHaar = ∑ i ∈ s, oldEchoAmount (I_nom i) κ D_old v.resPrime :=
      MeasureTheory.integral_finsetSum s fun i _ => by
        simpa only [sub_zero] using (oldEchoProfile_window (I_nom i) hκ D_old v.resPrime).logIntegrable
    rw [← hg_int]
    refine Afford.win w_old D_old_en hh_pos hg_win hg_le_old ?_
    intro W x hx
    have hsig : (fun n ω => w_old.x (x n ω)) = frob v • (fun n ω => w_curr.x (x n ω)) := by
      funext n ω; exact hfrob (x n ω)
    rw [hsig, hcut]
    have hreal_i : ∀ i ∈ s, L.RealizesProfile W w_curr.cut (g_i i)
        (frob v • fun n ω => w_curr.x (x n ω)) := fun i hi => by
      have hxi : W.Sees (w_curr.read L (I_curr i) h 0) x :=
        (Read.le_iff.mp (Finset.le_sup (f := fun j => w_curr.read L (I_curr j) h 0) hi)) W x hx
      rw [Win.sees_read, Band.lid_zero] at hxi
      have hwi := oldEchoProfile_window (I_nom i) hκ D_old v.resPrime
      refine japi.realizesProfile_frob hκ hu hwi
        (fun r hr => oldEchoProfile_low (I_nom i) hκ D_old v.resPrime hr) ?_
      have hp_pos : (0 : ℝ) < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.pos
      exact hxi.2.mono (Band.window_up ..).toRadial (hwi.dilate hp_pos).toRadial
        (fun r _ => oldEchoProfile_le_new (I_nom i) (I_curr i) hκ D_old
          (hsub_curr i hi) v.resPrime (hh i hi) r)
    refine ScaledModel.RealizesProfile.of_cover (s := s) (f := g_i) hreal_i
      (fun i _ => (oldEchoProfile_window (I_nom i) hκ D_old v.resPrime).toRadial)
      hg_win.toRadial fun r _ => ?_
    rcases hg_eq_single r with h0 | ⟨i, hi, heq⟩
    · obtain ⟨i₀, hi₀⟩ := hs
      exact ⟨i₀, hi₀, by rw [h0]; exact oldEchoProfile_nonneg (I_nom i₀) hκ D_old v.resPrime r⟩
    · exact ⟨i, hi, heq.le⟩
  · have hemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst hemp
    simp only [Finset.sup_empty, Finset.sum_empty, sub_zero]
    unfold Afford
    simpa only [zero_mul, add_zero] using Win.read_ub_bot L w_old (D := D_old_en) hh_pos le_rfl

/-- Subadditivity of `P.C.cost` over finite sums. -/
lemma cold_cost_sum_le [Profiles] {K : Type} [Field K] [NumberField K]
    (P : WindowPrice.System K) {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {ι : Type*} (s : Finset ι) (f : ι → Test K A) :
    P.C.cost (∑ i ∈ s, f i) ≤ ∑ i ∈ s, P.C.cost (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.C_transfer.cost_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (P.C_add_le _ _).trans (add_le_add le_rfl ih)

/-- `Test.scale` distributes over finite sums. -/
lemma test_scale_sum {K : Type} [Field K] {X : Type} {A : Env X}
    {ι : Type*} (s : Finset ι) (f : ι → Test K A) (c : ℝ) :
    (∑ i ∈ s, f i).scale c = ∑ i ∈ s, (f i).scale c :=
  map_sum (Test.scale c) f s

/-- `Test.scale` distributes over addition. -/
lemma test_scale_add {K : Type} [Field K] {X : Type} {A : Env X}
    (T₁ T₂ : Test K A) (c : ℝ) :
    (T₁ + T₂).scale c = T₁.scale c + T₂.scale c :=
  map_add (Test.scale c) T₁ T₂

/-- `Test.fee` vanishes on tap-only tests (`t.Taps`). -/
lemma test_fee_of_taps {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] {A : Env X}
    {t : Test K A} (ht : t.Taps) : t.fee = 0 :=
  ht.fee

/-- `Test.scale` monotonicity for `Read` on pure marker windows when `0 ≤ h` and `s₁ ≤ s₂`. -/
lemma read_win_marker_scale_mono [Profiles] {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (sec : Sector) (x : X → 𝓞 K) (hx : A.Typed sec x) (D : Band)
    {h s₁ s₂ : ℝ} (hh : 0 ≤ h) (hs : s₁ ≤ s₂) :
    ((Test.win (Win.marker sec x hx) D h).scale s₁).read L ≤
      ((Test.win (Win.marker sec x hx) D h).scale s₂).read L := by
  rw [Test.scale_run, Test.scale_run, Test.read_win, Test.read_win]
  exact (Win.marker sec x hx).read_mono L (mul_le_mul_of_nonneg_right hs hh) le_rfl

/-- Direct scaling monotonicity for `CalibratedSystem.T_curr_marks_X` when `s₁ ≤ s₂`. -/
lemma read_T_curr_scale_mono [Profiles] {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    {X A_idx ι_s : Type} [Finite X] [Nonempty X] [Fintype A_idx] [Fintype ι_s]
    {A_X : Env X} {tree : GateTree} {k r b_batch : ℕ}
    (slots : ι_s → MarkingSlot K tree k)
    {I₀ : Sector} {η : ℝ} (ta : TreeAngle tree η I₀)
    (x_leaf : Fin (k + r) → A_idx → LeafPath tree → Fin b_batch → X → 𝓞 K)
    (hx_leaf : ∀ i α p d, A_X.Typed (ta.leafSec p) (x_leaf i α p d))
    {κ₀ ε T_M s₁ s₂ : ℝ} (hκ₀ : 0 < κ₀) (hε : 0 ≤ ε) (hT_M : 0 ≤ T_M) (hs : s₁ ≤ s₂) :
    let T_curr : Test K A_X :=
      ∑ i : Fin k, ∑ α : A_idx, ∑ p : LeafPath tree, ∑ d : Fin b_batch,
        ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked i p = true),
          Test.win (Win.marker (ta.leafSec p)
            (fun w => (runAut (slots u).g) (x_leaf (Fin.castAdd r i) α p d w))
            (fun _ _ h => congrArg (runAut (slots u).g) (hx_leaf (Fin.castAdd r i) α p d h)))
            (enlargeBand ε hε (((slots u).band.scale κ₀ hκ₀).scale p.share p.share_pos)) T_M
    (T_curr.scale s₁).read L ≤ (T_curr.scale s₂).read L := by
  intro T_curr
  dsimp only [T_curr]
  simp_rw [test_scale_sum, Test.read_sum]
  refine Finset.sup_mono_fun fun i _ => Finset.sup_mono_fun fun α _ =>
    Finset.sup_mono_fun fun p _ => Finset.sup_mono_fun fun d _ =>
      Finset.sup_mono_fun fun u _ => ?_
  exact read_win_marker_scale_mono L _ _ _ _ hT_M hs

/-- Exact `Test.read` equality between `(T_curr.scale s)` and `(T_grp.scale s)` for any `s ≥ 0`. -/
lemma read_sum_leafJointGroup_scale_eq [Profiles] {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    {X A_idx : Type} [Finite X] [Nonempty X] [Fintype A_idx]
    {A_X : Env X} {b_batch : ℕ} (hb_pos : 0 < b_batch)
    {I₀ : Sector} {η : ℝ} (ta : TreeAngle (dyadicGateTree pf.pres.D) η I₀)
    (hleaf_mass : ∀ p : LeafPath (dyadicGateTree pf.pres.D), (ta.leafSec p).mass = I₀.mass)
    (x_leaf : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf) →
      A_idx → LeafPath (dyadicGateTree pf.pres.D) → Fin b_batch → X → 𝓞 (EM spec.base pf.M))
    (hx_leaf : ∀ i α p d, A_X.Typed (ta.leafSec p) (x_leaf i α p d))
    {κ₀ ε T_M s : ℝ} (hκ₀ : 0 < κ₀) (hε : 0 < ε) (hT_M : 0 ≤ T_M) (hs : 0 ≤ s)
    (hdisj : ∀ j l, Archimedean.DisjointInteriors (enlargeList hε.le (leafScaledPieces fsp j l)))
    (hstrict : ∀ j l, ∀ b ∈ enlargeList hε.le (leafScaledPieces fsp j l), b.q < b.p)
    {v : FinPlace (EM spec.base pf.M)} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws] :
    let r := frameRank pf
    let k_p := Fintype.card pf.pres.ιP
    let slots := frameMarkingSlots fsp (r + r)
    let T_curr : Test (EM spec.base pf.M) A_X :=
      ∑ i : Fin (k_p + (r + r)), ∑ α : A_idx, ∑ p : LeafPath (dyadicGateTree pf.pres.D),
        ∑ d : Fin b_batch,
        ∑ u ∈ Finset.univ.filter (fun u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) => (slots u).marked i p = true),
          Test.win (Win.marker (ta.leafSec p)
            (fun w => (runAut (slots u).g) (x_leaf (Fin.castAdd r i) α p d w))
            (fun _ _ h => congrArg (runAut (slots u).g) (hx_leaf (Fin.castAdd r i) α p d h)))
            (enlargeBand ε hε.le (((slots u).band.scale κ₀ hκ₀).scale p.share p.share_pos)) T_M
    let ιG := { t : Fin k_p × A_idx × Fin pf.pres.D.numLeaves //
      0 < (leafScaledPieces fsp ((Fintype.equivFin pf.pres.ιP).symm t.1) t.2.2).length }
    let T_grp : Test (EM spec.base pf.M) A_X :=
      ∑ t : ιG, (leafJointGroup fsp hb_pos ta hleaf_mass x_leaf hx_leaf hε.le T_M
        t.1.1 t.1.2.1 t.1.2.2 t.2 (hdisj _ _) (hstrict _ _)).test κ₀ hκ₀
    (T_curr.scale s).read L = (T_grp.scale s).read L := by
  intro r k_p slots T_curr ιG T_grp
  have h1 := read_sum_leafJointGroup_eq_T_curr_marks fsp hb_pos ta hleaf_mass x_leaf hx_leaf
    hκ₀ hε (mul_nonneg hs hT_M) hdisj hstrict L
  have hL : T_curr.scale s =
      ∑ i : Fin (k_p + (r + r)), ∑ α : A_idx, ∑ p : LeafPath (dyadicGateTree pf.pres.D),
        ∑ d : Fin b_batch,
        ∑ u ∈ Finset.univ.filter (fun u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) => (slots u).marked i p = true),
          Test.win (Win.marker (ta.leafSec p)
            (fun w => (runAut (slots u).g) (x_leaf (Fin.castAdd r i) α p d w))
            (fun _ _ h => congrArg (runAut (slots u).g) (hx_leaf (Fin.castAdd r i) α p d h)))
            (enlargeBand ε hε.le (((slots u).band.scale κ₀ hκ₀).scale p.share p.share_pos)) (s * T_M) := by
    dsimp only [T_curr]; simp_rw [test_scale_sum, Test.scale_run]
  have hR : T_grp.scale s =
      ∑ t : ιG, (leafJointGroup fsp hb_pos ta hleaf_mass x_leaf hx_leaf hε.le (s * T_M)
        t.1.1 t.1.2.1 t.1.2.2 t.2 (hdisj _ _) (hstrict _ _)).test κ₀ hκ₀ := by
    dsimp only [T_grp, JointGroup.test, MatrixBlock.test, JointGroup.block, leafJointGroup]
    simp_rw [test_scale_sum, Test.scale_run]
    rfl
  rw [hL, hR]
  exact h1

/-- **Complete `G`-independent frame-and-graph setup bundle (`FrameGraphSetup pf a A`):**
holds all fixed objects for a single integral graph `(a, A)` on `PresentedFrame spec`,
including strict unit separation `t_h blk + 1 ≤ U` and `t_h h₂ + 1 ≤ t_h h₁` (`h₁ < h₂`). -/
structure FrameGraphSetup {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))) where
  fsp : FrameSlotPartition pf
  J_sys : JointSystem (EM spec.base pf.M)
  hCheb : ChebotarevResult (EM spec.base pf.M)
  L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M))
  hL_pkt : ∀ i j, (L_pkt i j : EM spec.base pf.M) =
    (a ((Fintype.equivFin pf.pres.ιP).symm i) : EM spec.base pf.M) *
      pf.frame.rows ((Fintype.equivFin pf.pres.ιP).symm i) (coldColEquiv pf j)
  ha_ne : ∀ j, a j ≠ 0
  ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col
  C_clear : ℕ
  hC_pos : 0 < C_clear
  hclearSym : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
    ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
      (C_clear : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁
  hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
    ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
      (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹)
  S_0 : Finset Nat.Primes
  hSP_sub : pf.S_P ⊆ S_0
  hS0_ratio : ∀ p : Nat.Primes, (p.val : ℝ) ≤ fsp.u_max / fsp.u_min → p ∈ S_0
  hcov_a : ∀ (p_idx : pf.pres.ιP) (g : Gal(EM spec.base pf.M / ℚ)) (v : FinPlace (EM spec.base pf.M)),
    v ∉ S_0.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val) →
      v.abv (g (a p_idx : EM spec.base pf.M)) = 1
  hcov_D : ∀ (g : Gal(EM spec.base pf.M / ℚ)) (c₀ : Fin pf.q.N) (v : FinPlace (EM spec.base pf.M)),
    v ∉ S_0.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val) →
      v.abv (g (pf.mfr.D_piece (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) c₀)) = 1
  -- Period refinements at every finite place `v`
  D₀ : FinPlace (EM spec.base pf.M) → Band
  hD₀ : ∀ v, Period v.resPrime (D₀ v)
  hD₀_le : ∀ v, (D₀ v).hi ≤ fsp.u_min
  K_p : FinPlace (EM spec.base pf.M) → ℕ
  hKp_pos : ∀ v, 0 < K_p v
  S_max : FinPlace (EM spec.base pf.M) → ℕ
  D_k : ∀ v, Fin (K_p v) → Band
  pieceAt : ∀ v, Fin (K_p v) → Fin (S_max v + 1) → Option (Fin fsp.N_part)
  hD_disj : ∀ v, Pairwise fun k₁ k₂ => Disjoint (D_k v k₁ : Set ℝ) (D_k v k₂ : Set ℝ)
  hD_union : ∀ v, (⋃ m : Fin (K_p v), (D_k v m : Set ℝ)) = (D₀ v : Set ℝ)
  hgt_Smax : ∀ v (m : Fin (K_p v)) (s : ℕ), S_max v < s →
    ∀ u ∈ (D_k v m : Set ℝ), ∀ i : Fin fsp.N_part, (v.resPrime.val : ℝ) ^ s * u ∉ (fsp.part.piece i : Set ℝ)
  hpieceAt : ∀ v (m : Fin (K_p v)) (s : Fin (S_max v + 1)),
    match pieceAt v m s with
    | some i => ∀ u ∈ (D_k v m : Set ℝ), (v.resPrime.val : ℝ) ^ s.val * u ∈ (fsp.part.piece i : Set ℝ)
    | none => ∀ u ∈ (D_k v m : Set ℝ), ∀ i : Fin fsp.N_part, (v.resPrime.val : ℝ) ^ s.val * u ∉ (fsp.part.piece i : Set ℝ)
  hfold_len : ∀ v (f : Fin fsp.N_part → ℝ),
    ∑ m : Fin (K_p v), (D_k v m).len * ∑ s : Fin (S_max v + 1), (pieceAt v m s).elim 0 f =
      ∑ i : Fin fsp.N_part, (fsp.part.piece i).len * f i
  hfold_width : ∀ v (f : Fin fsp.N_part → ℝ),
    ∑ m : Fin (K_p v), (D_k v m).width *
        ∑ s : Fin (S_max v + 1), ((v.resPrime.val : ℝ) ^ s.val)⁻¹ * (pieceAt v m s).elim 0 f =
      ∑ i : Fin fsp.N_part, (fsp.part.piece i).width * f i
  instLO : ∀ v, LinearOrder (Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ))
  -- Concrete triportal depths `(t_h, U)` with strict unit gaps
  t_h : Fin (frameNumBlocks pf) → ℝ
  U : ℝ
  hU_pos : 0 < U
  ht_bounds : ∀ blk : Fin (frameNumBlocks pf),
    pf.X.delta (pf.mfr.blockEquiv blk) ≤ t_h blk ∧ 0 ≤ t_h blk ∧ t_h blk ≤ U
  ht_strict_U : ∀ blk : Fin (frameNumBlocks pf), t_h blk + 1 ≤ U
  ht_strict_blk : ∀ h₁ h₂ : Fin (frameNumBlocks pf), h₁ < h₂ → t_h h₂ + 1 ≤ t_h h₁
  ht_base_anti : Antitone (fun j : Fin (frameRank pf) => t_h (frameBlockOfCol pf j))
  ht_shift_anti : Antitone (fun j : Fin (frameRank pf) =>
    t_h (frameBlockOfCol pf j) - pf.X.delta (pf.mfr.blockEquiv (frameBlockOfCol pf j)))
  ht_flag_anti : ∀ v ∈ S_0.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val),
    Antitone (fun j : Fin (frameRank pf) => t_h (frameBlockOfCol pf j) + coldFlagWeight pf v j)
  ht_flag_bounds : ∀ v ∈ S_0.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val),
    ∀ j : Fin (frameTotalRank pf),
      0 ≤ t_h (frameYBlock pf j) + frameFlagWeightsFlat fsp v j ∧
      t_h (frameYBlock pf j) + frameFlagWeightsFlat fsp v j ≤ U
  hgap_U : ∀ v ∈ S_0.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val),
    ∀ (m : Fin (K_p v)) (blk : Fin (frameNumBlocks pf)),
      let reqL := framePortalReqLead fsp a ha_int hclearR v (pieceAt v) m blk
      let hIndL := (framePortal_triportal_hyps fsp a ha_ne ha_int hC_pos hclearSym hclearR v (pieceAt v) m).2.2.2.2.2.2.2.2.2.2.2.2 blk
      localColengthVal reqL hIndL (fun _ => 1) (fun _ => one_ne_zero) ≤ (D_k v m).lo * U ∧
      ∀ jh : Fin (frameBlocks fsp blk).rank,
        localColengthVal reqL hIndL (fun _ => 1) (fun _ => one_ne_zero) +
          (D_k v m).lo * (t_h blk + frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp blk jh).1) ≤
          (D_k v m).lo * U
  hgap_blocks : ∀ v ∈ S_0.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val),
    ∀ (m : Fin (K_p v)) (h₁ h₂ : Fin (frameNumBlocks pf)), h₁ < h₂ →
      let reqL2 := framePortalReqLead fsp a ha_int hclearR v (pieceAt v) m h₂
      let hIndL2 := (framePortal_triportal_hyps fsp a ha_ne ha_int hC_pos hclearSym hclearR v (pieceAt v) m).2.2.2.2.2.2.2.2.2.2.2.2 h₂
      ∀ j₁ : Fin (frameBlocks fsp h₁).rank,
        localColengthVal reqL2 hIndL2 (fun _ => 1) (fun _ => one_ne_zero) ≤
          (D_k v m).lo * (t_h h₁ + frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp h₁ j₁).1) ∧
        ∀ j₂ : Fin (frameBlocks fsp h₂).rank,
          localColengthVal reqL2 hIndL2 (fun _ => 1) (fun _ => one_ne_zero) +
            (D_k v m).lo * (t_h h₂ + frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp h₂ j₂).1) ≤
            (D_k v m).lo * (t_h h₁ + frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp h₁ j₁).1)
  -- Uniform norm, lattice counting, and Chebotarev constants
  M_max : ℝ
  hM_max_ge : 1 ≤ M_max
  hM_max_bound : ∀ (v : FinPlace (EM spec.base pf.M)) (ρ : EM spec.base pf.M →+* ℂ)
    (i j : Fin (Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf) + frameRank pf)),
    ‖ρ (frameMFlag pf L_pkt A v i j : EM spec.base pf.M)‖ ≤ M_max
  C_K : ℝ
  hCK_pos : 0 < C_K
  hCK_bound : ∀ (B : ℝ), 1 ≤ B →
    ∀ {X : Type} [Finite X] [Nonempty X] (f : X → 𝓞 (EM spec.base pf.M)),
      (∀ (x : X) (σ : EM spec.base pf.M →+* ℂ), ‖σ (f x : EM spec.base pf.M)‖ ≤ B) →
      Real.log ((Set.range f).ncard : ℝ) ≤ C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * Real.log B
  C_echo : ℝ
  hC_echo_pos : 0 < C_echo
  hC_echo_spec : ∀ (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (g_old : Gal(EM spec.base pf.M / ℚ))
    (D_old : Band) {κ : ℝ}, 0 < κ → ∀ (S_1 : Finset Nat.Primes),
    let c_l := pf.pres.D.leafShare l
    let hc_l := pf.pres.D.leafShare_pos l
    2 ≤ D_old.lo / (κ * (c_l * fsp.u_max)) →
    (∀ p : Nat.Primes, D_old.lo / (κ * (c_l * fsp.u_max)) < (p.val : ℝ) →
      (p.val : ℝ) < D_old.hi / (κ * (c_l * fsp.u_min)) → p ∈ S_1) →
    R_slot pf.F_data (pf.pres.d_leaf j l) * D_old.len / (c_l * (Fintype.card pf.F_data.G : ℝ)) -
        (C_echo * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * (c_l * fsp.u_max)))))) *
          (R_slot pf.F_data (pf.pres.d_leaf j l) / c_l) ≤
      ∑ p ∈ S_1, ∑ i : Fin fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
        if fsp.dLeafNat i g j l = 1 then
          frobWeight (EM spec.base pf.M) (g_old * g⁻¹) p *
            oldEchoAmount ((fsp.part.piece i).scale c_l hc_l) κ D_old p
        else 0
  C_mert : ℝ
  hC_mert_pos : 0 < C_mert
  hC_mert_spec : ∀ (A_lo B_hi : ℝ) (S : Finset Nat.Primes),
    2 ≤ A_lo → A_lo ≤ B_hi →
    (∀ p ∈ S, A_lo ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ B_hi) →
    (∀ p ∈ S, ∀ v ∈ pPlaces (EM spec.base pf.M) p.val, v.abv (NumberField.discr (EM spec.base pf.M)) = 1) →
    ∑ p ∈ S, Real.log p.val / p.val ≤
      Real.log (B_hi / A_lo) + C_mert * Real.exp (-hCheb.c * Real.sqrt (Real.log A_lo))
  -- Fixed triportal extra-digit parameters per `v ∈ V_0`
  l_extra : FinPlace (EM spec.base pf.M) → ℕ
  hl_extra_pos : ∀ v, 1 ≤ l_extra v
  a_max : ℕ
  ha_max_pos : 1 ≤ a_max
  ha_max_ge : ∀ v ∈ S_0.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val), l_extra v ≤ a_max
  τSet : ∀ v : FinPlace (EM spec.base pf.M), Finset (AlignedSlot v.resPrime (EM spec.base pf.M))
  J_max : ∀ v : FinPlace (EM spec.base pf.M), AlignedSlot v.resPrime (EM spec.base pf.M) → ℕ
  n_U : ∀ v : FinPlace (EM spec.base pf.M), AlignedSlot v.resPrime (EM spec.base pf.M) → ℕ
  hJ_pos : ∀ v, ∀ τ ∈ τSet v, 1 ≤ J_max v τ
  hJ_cover : ∀ v (m : Fin (K_p v)) (i : Fin (Fintype.card pf.pres.ιP))
    (a_idx : Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ)),
    0 < (framePortalReqI fsp v (pieceAt v) m i).order a_idx →
    (framePortalReqI fsp v (pieceAt v) m i).slot a_idx ∈ τSet v ∧
      (framePortalReqI fsp v (pieceAt v) m i).order a_idx ≤
        J_max v ((framePortalReqI fsp v (pieceAt v) m i).slot a_idx)
  hn_U : ∀ v, ∀ τ ∈ τSet v,
    (v.resPrime.val : ℝ) ^ τ.1 * ((D₀ v).hi * U) < (n_U v τ : ℝ) * Real.log v.resPrime.val
  hl_digits : ∀ v, ∑ τ ∈ τSet v, (J_max v τ + n_U v τ - 1) ≤ l_extra v

namespace FrameGraphSetup

variable {spec : TwoBandSpec} {pf : PresentedFrame spec}
  {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
  {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}

/-- Convenience alias for the fixed small-place finset `V_0 = S_0.biUnion pPlaces`. -/
def V_0 (S : FrameGraphSetup pf a A) : Finset (FinPlace (EM spec.base pf.M)) :=
  S.S_0.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val)

lemma V_set_subset_V_0 (S : FrameGraphSetup pf a A) : pf.V_set ⊆ S.V_0 := by
  intro v hv
  rw [pf.hV_set] at hv
  exact Finset.biUnion_subset_biUnion_of_subset_left _ S.hSP_sub hv

lemma flagSupport_subset_V_0 (S : FrameGraphSetup pf a A)
    (blk : Fin (frameNumBlocks pf)) :
    (frameBlocks S.fsp blk).flagSupport ⊆ S.V_0 := by
  unfold frameBlocks
  cases pf.mfr.blockEquiv blk with
  | none => exact S.V_set_subset_V_0
  | some _ => exact Finset.empty_subset _

lemma part_lo_ge (S : FrameGraphSetup pf a A) (i : Fin S.fsp.N_part) :
    S.fsp.u_min ≤ (S.fsp.part.piece i).lo :=
  (S.fsp.hbounds i).1

lemma numLeaves_pos_aux {spec : TwoBandSpec} (pf : PresentedFrame spec) : 0 < pf.pres.D.numLeaves :=
  Nat.add_pos_right _ (by positivity)

def c_min (_S : FrameGraphSetup pf a A) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, numLeaves_pos_aux pf⟩⟩)
    (fun l : Fin pf.pres.D.numLeaves => pf.pres.D.leafShare l)

lemma c_min_pos (S : FrameGraphSetup pf a A) : 0 < S.c_min := by
  unfold c_min; rw [Finset.lt_inf'_iff]; intro l _; exact pf.pres.D.leafShare_pos l

lemma c_min_le (S : FrameGraphSetup pf a A) (l : Fin pf.pres.D.numLeaves) :
    S.c_min ≤ pf.pres.D.leafShare l :=
  Finset.inf'_le _ (Finset.mem_univ l)

def c_max (_S : FrameGraphSetup pf a A) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, numLeaves_pos_aux pf⟩⟩)
    (fun l : Fin pf.pres.D.numLeaves => pf.pres.D.leafShare l)

lemma c_max_pos (S : FrameGraphSetup pf a A) : 0 < S.c_max :=
  lt_of_lt_of_le (pf.pres.D.leafShare_pos ⟨0, numLeaves_pos_aux pf⟩)
    (Finset.le_sup' (f := fun l : Fin pf.pres.D.numLeaves => pf.pres.D.leafShare l)
      (Finset.mem_univ ⟨0, numLeaves_pos_aux pf⟩))

lemma le_c_max (S : FrameGraphSetup pf a A) (l : Fin pf.pres.D.numLeaves) :
    pf.pres.D.leafShare l ≤ S.c_max :=
  Finset.le_sup' (f := fun l : Fin pf.pres.D.numLeaves => pf.pres.D.leafShare l) (Finset.mem_univ l)

abbrev r (_S : FrameGraphSetup pf a A) : ℕ := frameRank pf
abbrev k_tot (_S : FrameGraphSetup pf a A) : ℕ := Fintype.card pf.pres.ιP + (frameRank pf + frameRank pf)
abbrev slots (S : FrameGraphSetup pf a A) := frameMarkingSlots S.fsp (frameRank pf + frameRank pf)
abbrev L_row (S : FrameGraphSetup pf a A) := frameAugRowMat pf S.L_pkt A

def h_base (S : FrameGraphSetup pf a A) : Fin (S.k_tot + S.r) → ℝ :=
  Fin.addCases (motive := fun _ => ℝ) (fun _ => S.U) (fun j => S.t_h (frameBlockOfCol pf j))

def h_shift (S : FrameGraphSetup pf a A) : Fin (S.k_tot + S.r) → ℝ :=
  Fin.addCases (motive := fun _ => ℝ) (fun _ => S.U)
    (fun j => S.t_h (frameBlockOfCol pf j) - pf.X.delta (pf.mfr.blockEquiv (frameBlockOfCol pf j)))

def h_flag (S : FrameGraphSetup pf a A) (v : FinPlace (EM spec.base pf.M)) : Fin (S.k_tot + S.r) → ℝ :=
  Fin.addCases (motive := fun _ => ℝ) (fun _ => S.U)
    (fun j => S.t_h (frameBlockOfCol pf j) + coldFlagWeight pf v j)

private lemma antitone_addCases_U {m n : ℕ} {U : ℝ} {f : Fin n → ℝ}
    (hf_le : ∀ j, f j ≤ U) (hf_anti : Antitone f) :
    Antitone (Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin m => U) f) := by
  intro x y hxy
  refine Fin.addCases (motive := fun x =>
      x ≤ y → Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin m => U) f y ≤
        Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin m => U) f x)
    (fun x₁ _ => by
      rw [Fin.addCases_left]
      refine Fin.addCases (motive := fun y =>
          Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin m => U) f y ≤ U)
        (fun _ => by rw [Fin.addCases_left])
        (fun y₂ => by rw [Fin.addCases_right]; exact hf_le y₂) y)
    (fun x₂ hx => by
      rw [Fin.addCases_right]
      refine Fin.addCases (motive := fun y =>
          Fin.natAdd m x₂ ≤ y → Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin m => U) f y ≤ f x₂)
        (fun y₁ hlt => by
          have h1 : m + x₂.val ≤ y₁.val := hlt
          have h2 : y₁.val < m := y₁.isLt; omega)
        (fun y₂ hle => by
          rw [Fin.addCases_right]
          have h1 : m + x₂.val ≤ m + y₂.val := hle
          exact hf_anti (Fin.mk_le_mk.mpr (by omega))) y hx) x hxy

lemma h_base_spec (S : FrameGraphSetup pf a A) :
    (∀ i, S.h_base i ≤ S.U) ∧ Antitone S.h_base ∧ ∀ i, 0 ≤ S.h_base i := by
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · refine Fin.addCases (motive := fun i => S.h_base i ≤ S.U)
      (fun _ => by simp [h_base])
      (fun j => by simp [h_base, (S.ht_bounds _).2.2]) i
  · exact antitone_addCases_U (fun j => (S.ht_bounds _).2.2) S.ht_base_anti
  · refine Fin.addCases (motive := fun i => 0 ≤ S.h_base i)
      (fun _ => by simp [h_base, S.hU_pos.le])
      (fun j => by simp [h_base, (S.ht_bounds _).2.1]) i

lemma h_shift_spec (S : FrameGraphSetup pf a A) :
    (∀ i, S.h_shift i ≤ S.U) ∧ Antitone S.h_shift ∧ ∀ i, 0 ≤ S.h_shift i := by
  have hδ_nn : ∀ blk, 0 ≤ pf.X.delta (pf.mfr.blockEquiv blk) := fun blk => by
    rw [← frameBlocks_delta S.fsp blk]
    exact (frameBlocks S.fsp blk).delta_nonneg
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · refine Fin.addCases (motive := fun i => S.h_shift i ≤ S.U)
      (fun _ => by simp [h_shift])
      (fun j => by
        simp only [h_shift, Fin.addCases_right]
        linarith [(S.ht_bounds (frameBlockOfCol pf j)).2.2, hδ_nn (frameBlockOfCol pf j)]) i
  · exact antitone_addCases_U
      (fun j => by linarith [(S.ht_bounds (frameBlockOfCol pf j)).2.2, hδ_nn (frameBlockOfCol pf j)])
      S.ht_shift_anti
  · refine Fin.addCases (motive := fun i => 0 ≤ S.h_shift i)
      (fun _ => by simp [h_shift, S.hU_pos.le])
      (fun j => by
        simp only [h_shift, Fin.addCases_right]
        linarith [(S.ht_bounds (frameBlockOfCol pf j)).1]) i

lemma h_flag_spec (S : FrameGraphSetup pf a A) {v : FinPlace (EM spec.base pf.M)} (hv : v ∈ S.V_0) :
    (∀ i, S.h_flag v i ≤ S.U) ∧ Antitone (S.h_flag v) ∧ ∀ i, 0 ≤ S.h_flag v i := by
  have hbd : ∀ j : Fin (frameRank pf),
      0 ≤ S.t_h (frameBlockOfCol pf j) + coldFlagWeight pf v j ∧
      S.t_h (frameBlockOfCol pf j) + coldFlagWeight pf v j ≤ S.U := fun j => by
    rw [← frameYBlock_coldToFlatEquiv pf j, coldFlagWeight_eq_flat S.fsp v j]
    exact S.ht_flag_bounds v hv (coldToFlatEquiv pf j)
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · refine Fin.addCases (motive := fun i => S.h_flag v i ≤ S.U)
      (fun _ => by simp [h_flag])
      (fun j => by simp only [h_flag, Fin.addCases_right]; exact (hbd j).2) i
  · exact antitone_addCases_U (fun j => (hbd j).2) (S.ht_flag_anti v hv)
  · refine Fin.addCases (motive := fun i => 0 ≤ S.h_flag v i)
      (fun _ => by simp [h_flag, S.hU_pos.le])
      (fun j => by simp only [h_flag, Fin.addCases_right]; exact (hbd j).1) i

private lemma frameBlockRank_pos {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (blk : Fin (coldNumBlocks pf)) : 0 < frameBlockRank pf blk := by
  unfold frameBlockRank
  cases pf.mfr.blockEquiv blk with
  | none => exact Nat.succ_pos _
  | some _ => exact Nat.one_pos

private lemma frameBlockOfCol_mono_aux {spec : TwoBandSpec} (pf : PresentedFrame spec) :
    Monotone (frameBlockOfCol pf) := by
  intro j₁ j₂ hle
  by_contra hlt
  have hgt : frameBlockOfCol pf j₂ < frameBlockOfCol pf j₁ := lt_of_not_ge hlt
  have hlt_col : j₂.val < frameBlockStart pf (frameBlockOfCol pf j₁) :=
    (blockOfCoord_coldColEquiv_lt_iff pf (frameBlockOfCol pf j₁) j₂).mp hgt
  have hge_col : frameBlockStart pf (frameBlockOfCol pf j₁) ≤ j₁.val := by
    by_contra hlt1
    exact lt_irrefl _ ((blockOfCoord_coldColEquiv_lt_iff pf (frameBlockOfCol pf j₁) j₁).mpr (not_le.mp hlt1))
  have hval : j₁.val ≤ j₂.val := hle
  omega

/-- **Existence of `FrameGraphSetup pf a A` for any integral graph `(a, A)` on `pf`.** -/
theorem exists_frameGraphSetup {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col) :
    Nonempty (FrameGraphSetup pf a A) := by
  let fsp : FrameSlotPartition pf := Classical.choice (exists_frameSlotPartition pf)
  let J_sys : JointSystem (EM spec.base pf.M) := Classical.choice (Archimedean.exists_jointSystem (EM spec.base pf.M))
  let hCheb : ChebotarevResult (EM spec.base pf.M) :=
    chebotarev_EM spec.base pf.hM_prime ((not_mem_ramifiedPrimes_iff spec.base pf.M pf.hM_prime).mp pf.hM_unram)
  let L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)) :=
    Matrix.of fun i j => (ha_int ((Fintype.equivFin pf.pres.ιP).symm i) (coldColEquiv pf j)).choose
  have hL_pkt : ∀ i j, (L_pkt i j : EM spec.base pf.M) =
      (a ((Fintype.equivFin pf.pres.ιP).symm i) : EM spec.base pf.M) *
        pf.frame.rows ((Fintype.equivFin pf.pres.ιP).symm i) (coldColEquiv pf j) := fun i j =>
    (ha_int ((Fintype.equivFin pf.pres.ιP).symm i) (coldColEquiv pf j)).choose_spec
  obtain ⟨C_clear, hC_pos, hclearSym, hclearR⟩ := exists_global_clear_portal fsp a
  obtain ⟨S_0, hSP_sub, hS0_ratio, hS0_cov⟩ := exists_framePortal_S0 fsp a ha_ne
  obtain ⟨hcov_a, hcov_D⟩ := hS0_cov S_0 Finset.Subset.rfl
  let V_0 : Finset (FinPlace (EM spec.base pf.M)) :=
    S_0.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val)
  let D₀ : FinPlace (EM spec.base pf.M) → Band := frameBaseBand fsp
  have hD₀ : ∀ v, Period v.resPrime (D₀ v) := frameBaseBand_period fsp
  have hD₀_le : ∀ v, (D₀ v).hi ≤ fsp.u_min := frameBaseBand_hi_le fsp
  choose K_p hKp_pos D_k S_max pieceAt hD_disj hD_union hgt_Smax hpieceAt hfold_len hfold_width using
    (fun v : FinPlace (EM spec.base pf.M) =>
      exists_period_refinement v.resPrime fsp.part fsp.hu_min fsp.hu_lt fsp.hbounds (D₀ v) (hD₀ v) (hD₀_le v))
  let instLO : ∀ v, LinearOrder (Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ)) := fun v =>
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨t_h0, U0, hU0_pos, ht0_bounds, ht0_base_anti, ht0_shift_anti, ht0_flag_anti,
    ht0_flag_bounds, hgap0_U, hgap0_blocks⟩ :=
    exists_framePortal_depths fsp a ha_ne ha_int hC_pos hclearSym hclearR V_0 K_p S_max D_k pieceAt
  -- Add a strict unit staircase `(B - blk.val)` to `t_h0` and `(B + 1)` to `U0` so every gap is ≥ 1!
  let δ_stair (blk : Fin (frameNumBlocks pf)) : ℝ := ((frameNumBlocks pf - blk.val : ℕ) : ℝ)
  let t_h (blk : Fin (frameNumBlocks pf)) : ℝ := t_h0 blk + δ_stair blk
  let U : ℝ := U0 + ((frameNumBlocks pf + 1 : ℕ) : ℝ)
  have hδ_stair_nn : ∀ blk, 0 ≤ δ_stair blk := fun _ => Nat.cast_nonneg _
  have hδ_stair_U : ∀ blk, δ_stair blk + 1 ≤ ((frameNumBlocks pf + 1 : ℕ) : ℝ) := fun blk => by
    dsimp only [δ_stair]
    have := blk.isLt
    exact_mod_cast (by omega : frameNumBlocks pf - blk.val + 1 ≤ frameNumBlocks pf + 1)
  have hδ_stair_step : ∀ {h₁ h₂ : Fin (frameNumBlocks pf)}, h₁ < h₂ → δ_stair h₂ + 1 ≤ δ_stair h₁ := by
    intro h₁ h₂ hlt
    dsimp only [δ_stair]
    have hlt_v : h₁.val < h₂.val := hlt
    have h1 := h₁.isLt; have h2 := h₂.isLt
    exact_mod_cast (by omega : frameNumBlocks pf - h₂.val + 1 ≤ frameNumBlocks pf - h₁.val)
  have ht0_blk_anti : Antitone t_h0 := by
    intro b₁ b₂ hb
    let j₁ := frameColBlockEquiv pf ⟨b₁, ⟨0, frameBlockRank_pos pf b₁⟩⟩
    let j₂ := frameColBlockEquiv pf ⟨b₂, ⟨0, frameBlockRank_pos pf b₂⟩⟩
    have hjb1 : frameBlockOfCol pf j₁ = b₁ := frameBlockOfCol_start_add pf b₁ ⟨0, frameBlockRank_pos pf b₁⟩
    have hjb2 : frameBlockOfCol pf j₂ = b₂ := frameBlockOfCol_start_add pf b₂ ⟨0, frameBlockRank_pos pf b₂⟩
    have hj_le : j₁ ≤ j₂ := by
      rcases eq_or_lt_of_le hb with rfl | hlt
      · exact le_rfl
      · have hlt_j1 : j₁.val < frameBlockStart pf b₂ :=
          (blockOfCoord_coldColEquiv_lt_iff pf b₂ j₁).mp (show frameBlockOfCol pf j₁ < b₂ by rwa [hjb1])
        have hj2_val : j₂.val = frameBlockStart pf b₂ := by
          change frameBlockStart pf b₂ + 0 = _; exact Nat.add_zero _
        exact Fin.mk_le_mk.mpr (lt_of_lt_of_eq hlt_j1 hj2_val.symm).le
    have hanti := ht0_base_anti hj_le
    dsimp only at hanti
    rwa [hjb1, hjb2] at hanti
  have hδ_stair_col_anti : Antitone (fun j : Fin (frameRank pf) => δ_stair (frameBlockOfCol pf j)) := by
    intro j₁ j₂ hj
    dsimp only
    rcases eq_or_lt_of_le (frameBlockOfCol_mono_aux pf hj) with heq | hlt
    · rw [heq]
    · linarith [hδ_stair_step hlt]
  obtain ⟨M_max, hM_max_ge, hM_max_bound⟩ := exists_frameMFlag_norm_bound pf L_pkt A
  obtain ⟨C_K, hCK_pos, hCK_bound⟩ := exists_log_ncard_ringOfIntegers_bound (EM spec.base pf.M)
  obtain ⟨C_echo, hC_echo_pos, hC_echo_spec⟩ := sum_oldEcho_frame_ge fsp hCheb
  obtain ⟨C_mert, hC_mert_pos, hC_mert_spec⟩ := chebotarev_sum_log_div_prime_le hCheb
  let τSet (v : FinPlace (EM spec.base pf.M)) : Finset (AlignedSlot v.resPrime (EM spec.base pf.M)) :=
    Finset.univ.biUnion fun m : Fin (K_p v) =>
      Finset.univ.biUnion fun i : Fin (Fintype.card pf.pres.ιP) =>
        Finset.univ.image fun a_idx : Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ) =>
          (framePortalReqI fsp v (pieceAt v) m i).slot a_idx
  let J_max (v : FinPlace (EM spec.base pf.M)) (_τ : AlignedSlot v.resPrime (EM spec.base pf.M)) : ℕ :=
    1 + ∑ m : Fin (K_p v), ∑ i : Fin (Fintype.card pf.pres.ιP),
      ∑ a_idx : Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
        (framePortalReqI fsp v (pieceAt v) m i).order a_idx
  let n_U (v : FinPlace (EM spec.base pf.M)) (τ : AlignedSlot v.resPrime (EM spec.base pf.M)) : ℕ :=
    1 + Nat.floor ((v.resPrime.val : ℝ) ^ τ.1 * ((D₀ v).hi * U) / Real.log v.resPrime.val)
  let l_extra (v : FinPlace (EM spec.base pf.M)) : ℕ :=
    1 + ∑ τ ∈ τSet v, (J_max v τ + n_U v τ - 1)
  let a_max : ℕ := 1 + ∑ v ∈ V_0, l_extra v
  refine ⟨{
    fsp := fsp
    J_sys := J_sys
    hCheb := hCheb
    L_pkt := L_pkt
    hL_pkt := hL_pkt
    ha_ne := ha_ne
    ha_int := ha_int
    C_clear := C_clear
    hC_pos := hC_pos
    hclearSym := hclearSym
    hclearR := hclearR
    S_0 := S_0
    hSP_sub := hSP_sub
    hS0_ratio := hS0_ratio
    hcov_a := hcov_a
    hcov_D := hcov_D
    D₀ := D₀
    hD₀ := hD₀
    hD₀_le := hD₀_le
    K_p := K_p
    hKp_pos := hKp_pos
    S_max := S_max
    D_k := D_k
    pieceAt := pieceAt
    hD_disj := hD_disj
    hD_union := hD_union
    hgt_Smax := hgt_Smax
    hpieceAt := fun v m s => by
      have h := hpieceAt v m s
      cases hopt : pieceAt v m s <;> simpa [hopt] using h
    hfold_len := hfold_len
    hfold_width := hfold_width
    instLO := instLO
    t_h := t_h
    U := U
    hU_pos := by dsimp only [U]; positivity
    ht_bounds := fun blk => by
      dsimp only [t_h, U]
      refine ⟨?_, ?_, ?_⟩ <;> linarith [ht0_bounds blk, hδ_stair_nn blk, hδ_stair_U blk]
    ht_strict_U := fun blk => by
      dsimp only [t_h, U]; linarith [(ht0_bounds blk).2.2, hδ_stair_U blk]
    ht_strict_blk := fun h₁ h₂ hlt => by
      dsimp only [t_h]; linarith [ht0_blk_anti hlt.le, hδ_stair_step hlt]
    ht_base_anti := fun j₁ j₂ hj => by
      dsimp only [t_h]; linarith [ht0_base_anti hj, hδ_stair_col_anti hj]
    ht_shift_anti := fun j₁ j₂ hj => by
      dsimp only [t_h]; linarith [ht0_shift_anti hj, hδ_stair_col_anti hj]
    ht_flag_anti := fun v hv j₁ j₂ hj => by
      dsimp only [t_h]; linarith [ht0_flag_anti v hv hj, hδ_stair_col_anti hj]
    ht_flag_bounds := fun v hv j => by
      dsimp only [t_h, U]
      refine ⟨?_, ?_⟩ <;>
        linarith [ht0_flag_bounds v hv j, hδ_stair_nn (frameYBlock pf j), hδ_stair_U (frameYBlock pf j)]
    hgap_U := fun v hv m blk => by
      have h0 := hgap0_U v hv m blk
      have hlo : 0 < (D_k v m).lo := (D_k v m).pos
      refine ⟨?_, fun jh => ?_⟩
      · dsimp only [U]
        have hpos_b : (0 : ℝ) ≤ ((frameNumBlocks pf + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [h0.1]
      · dsimp only [t_h, U]
        nlinarith [h0.2 jh, hδ_stair_U blk]
    hgap_blocks := fun v hv m h₁ h₂ hlt j₁ => by
      have h0 := hgap0_blocks v hv m h₁ h₂ hlt j₁
      have hlo : 0 < (D_k v m).lo := (D_k v m).pos
      refine ⟨?_, fun j₂ => ?_⟩
      · dsimp only [t_h]; nlinarith [h0.1, hδ_stair_nn h₁]
      · dsimp only [t_h]; nlinarith [h0.2 j₂, hδ_stair_step hlt]
    M_max := M_max
    hM_max_ge := hM_max_ge
    hM_max_bound := hM_max_bound
    C_K := C_K
    hCK_pos := hCK_pos
    hCK_bound := hCK_bound
    C_echo := C_echo
    hC_echo_pos := hC_echo_pos
    hC_echo_spec := hC_echo_spec
    C_mert := C_mert
    hC_mert_pos := hC_mert_pos
    hC_mert_spec := hC_mert_spec
    l_extra := l_extra
    hl_extra_pos := fun _ => Nat.le_add_right 1 _
    a_max := a_max
    ha_max_pos := Nat.le_add_right 1 _
    ha_max_ge := fun v hv => by
      dsimp only [a_max, V_0] at *
      have hle := Finset.single_le_sum (f := l_extra) (fun _ _ => Nat.zero_le _) hv
      omega
    τSet := τSet
    J_max := J_max
    n_U := n_U
    hJ_pos := fun _ _ _ => Nat.le_add_right 1 _
    hJ_cover := fun v m i a_idx _ => by
      refine ⟨?_, ?_⟩
      · dsimp only [τSet]
        exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_image.mpr ⟨a_idx, Finset.mem_univ a_idx, rfl⟩⟩⟩
      · dsimp only [J_max]
        have h1 : (framePortalReqI fsp v (pieceAt v) m i).order a_idx ≤
            ∑ a' : Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ), (framePortalReqI fsp v (pieceAt v) m i).order a' :=
          Finset.single_le_sum (f := fun a' => (framePortalReqI fsp v (pieceAt v) m i).order a')
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a_idx)
        have h2 : (∑ a' : Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ), (framePortalReqI fsp v (pieceAt v) m i).order a') ≤
            ∑ i' : Fin (Fintype.card pf.pres.ιP), ∑ a', (framePortalReqI fsp v (pieceAt v) m i').order a' :=
          Finset.single_le_sum (f := fun i' => ∑ a', (framePortalReqI fsp v (pieceAt v) m i').order a')
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h3 : (∑ i' : Fin (Fintype.card pf.pres.ιP), ∑ a', (framePortalReqI fsp v (pieceAt v) m i').order a') ≤
            ∑ m' : Fin (K_p v), ∑ i', ∑ a', (framePortalReqI fsp v (pieceAt v) m' i').order a' :=
          Finset.single_le_sum (f := fun m' => ∑ i', ∑ a', (framePortalReqI fsp v (pieceAt v) m' i').order a')
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
        omega
    hn_U := fun v τ _ => by
      have hlogp : 0 < Real.log (v.resPrime.val : ℝ) :=
        Real.log_pos (by exact_mod_cast v.resPrime.property.one_lt)
      dsimp only [n_U]
      push_cast
      have hlt : (v.resPrime.val : ℝ) ^ τ.1 * ((D₀ v).hi * U) / Real.log v.resPrime.val <
          1 + (Nat.floor ((v.resPrime.val : ℝ) ^ τ.1 * ((D₀ v).hi * U) / Real.log v.resPrime.val) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((v.resPrime.val : ℝ) ^ τ.1 * ((D₀ v).hi * U) / Real.log v.resPrime.val)]
      exact (div_lt_iff₀ hlogp).mp hlt
    hl_digits := fun _ => Nat.le_add_left _ 1
  }⟩

/-- Universal `O(G ^ 115)` upper bound on `P.C.cost T_other / denom` for any finite sum of
exact zero-modulus taps on `I₀` with heights `≤ H_tap` and entry norms `≤ exp H_ent`. -/
theorem exact_taps_cold_cost_le [Profiles] (S : FrameGraphSetup pf a A)
    {X A_idx : Type} [Finite X] [Nonempty X] [Fintype A_idx]
    {A_X : Env X} {b_batch m_rows : ℕ} (I₀ : Sector)
    (y : Fin m_rows → A_idx → Fin b_batch → X → 𝓞 (EM spec.base pf.M))
    (hy : ∀ i α d, A_X.Typed I₀ (y i α d))
    (h_tap : Fin m_rows → A_idx → ℝ)
    {H_tap H_ent denom : ℝ} (hH_tap : 0 ≤ H_tap) (hH_ent : 0 ≤ H_ent)
    (hh_nn : ∀ i α, 0 ≤ h_tap i α) (hh_le : ∀ i α, h_tap i α ≤ H_tap)
    (hy_norm : ∀ i α d w (ρ : EM spec.base pf.M →+* ℂ), ‖ρ (y i α d w : EM spec.base pf.M)‖ ≤ Real.exp H_ent)
    (hdenom_eq : denom = (Fintype.card A_idx : ℝ) * (b_batch : ℝ) * I₀.mass)
    (hdenom_pos : 0 < denom) :
    S.J_sys.sys.C.cost
      (∑ i : Fin m_rows, ∑ α : A_idx, ∑ d : Fin b_batch,
        Test.tap ⟨Cut.full I₀, y i α d, hy i α d, 0⟩ (h_tap i α)) / denom ≤
      (m_rows : ℝ) * H_tap * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent) := by
  have hB_ge : 1 ≤ Real.exp H_ent := Real.one_le_exp hH_ent
  have hterm : ∀ i α d,
      S.J_sys.sys.C.cost (Test.tap ⟨Cut.full I₀, y i α d, hy i α d, 0⟩ (h_tap i α)) ≤
        I₀.mass * H_tap * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent) := fun i α d => by
    have hc := cost_tap_exact_le S.J_sys.sys ⟨Cut.full I₀, y i α d, hy i α d, 0⟩ rfl (hh_nn i α)
    have hlog := S.hCK_bound (Real.exp H_ent) hB_ge (y i α d) (hy_norm i α d)
    rw [Real.log_exp] at hlog
    have hlog_nn : 0 ≤ Real.log ((Set.range (y i α d)).ncard : ℝ) := by
      apply Real.log_nonneg
      have hne : (Set.range (y i α d)).Nonempty := Set.range_nonempty _
      have h1 : 1 ≤ (Set.range (y i α d)).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
      exact_mod_cast h1
    calc S.J_sys.sys.C.cost (Test.tap ⟨Cut.full I₀, y i α d, hy i α d, 0⟩ (h_tap i α))
        ≤ I₀.mass * h_tap i α * Real.log ((Set.range (y i α d)).ncard : ℝ) := hc
      _ ≤ I₀.mass * H_tap * Real.log ((Set.range (y i α d)).ncard : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hh_le i α) I₀.mass_pos.le) hlog_nn
      _ ≤ I₀.mass * H_tap * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg I₀.mass_pos.le hH_tap)
  have hsum :
      S.J_sys.sys.C.cost
        (∑ i : Fin m_rows, ∑ α : A_idx, ∑ d : Fin b_batch,
          Test.tap ⟨Cut.full I₀, y i α d, hy i α d, 0⟩ (h_tap i α)) ≤
      (m_rows : ℝ) * denom * (H_tap * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent)) := by
    calc S.J_sys.sys.C.cost _
        ≤ ∑ i : Fin m_rows, S.J_sys.sys.C.cost (∑ α : A_idx, ∑ d : Fin b_batch,
            Test.tap ⟨Cut.full I₀, y i α d, hy i α d, 0⟩ (h_tap i α)) :=
          cold_cost_sum_le S.J_sys.sys Finset.univ _
      _ ≤ ∑ i : Fin m_rows, ∑ α : A_idx, S.J_sys.sys.C.cost (∑ d : Fin b_batch,
            Test.tap ⟨Cut.full I₀, y i α d, hy i α d, 0⟩ (h_tap i α)) :=
          Finset.sum_le_sum fun i _ => cold_cost_sum_le S.J_sys.sys Finset.univ _
      _ ≤ ∑ i : Fin m_rows, ∑ α : A_idx, ∑ d : Fin b_batch,
            S.J_sys.sys.C.cost (Test.tap ⟨Cut.full I₀, y i α d, hy i α d, 0⟩ (h_tap i α)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ =>
            cold_cost_sum_le S.J_sys.sys Finset.univ _
      _ ≤ ∑ _i : Fin m_rows, ∑ _α : A_idx, ∑ _d : Fin b_batch,
            I₀.mass * H_tap * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ =>
            Finset.sum_le_sum fun d _ => hterm i α d
      _ = (m_rows : ℝ) * denom * (H_tap * (S.C_K + (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * H_ent)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdenom_eq]
          ring
  rw [div_le_iff₀ hdenom_pos]
  linarith

end FrameGraphSetup

end SetupAndHelpers

/-! ## Section 1 · `FilteredJetSupply` Bridge (`calibrated_filteredJetSupply`) -/

section FilteredJetSupplyBridge

variable {spec : TwoBandSpec} {pf : PresentedFrame spec}
  {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
  {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}

private lemma L_pkt_sigmaEquiv_eq_L_pkt_fin (S : FrameGraphSetup pf a A)
    (i₀ : Fin (Fintype.card pf.pres.ιP)) (blk : Fin (frameNumBlocks pf))
    (c : Fin (frameBlocks S.fsp blk).rank) :
    S.L_pkt i₀ (frameBlockSigmaEquiv S.fsp ⟨blk, c⟩) = L_pkt_fin S.fsp a S.ha_int i₀ blk c := by
  apply Subtype.ext
  change (S.L_pkt i₀ (frameBlockSigmaEquiv S.fsp ⟨blk, c⟩) : EM spec.base pf.M) =
    (L_pkt_fin S.fsp a S.ha_int i₀ blk c : EM spec.base pf.M)
  rw [S.hL_pkt i₀ (frameBlockSigmaEquiv S.fsp ⟨blk, c⟩), L_pkt_fin, L_pkt_coe, pf.hframe_rows]
  congr 1; congr 1
  unfold frameBlockSigmaEquiv
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  have h1 : coldColEquiv pf ((coldToFlatEquiv pf).symm (frameFlatBlockEquiv S.fsp blk c).1) =
      frameFlatEquiv pf (frameFlatBlockEquiv S.fsp blk c).1 := by
    rw [← frameFlatEquiv_coldToFlatEquiv, Equiv.apply_symm_apply]
  rw [h1]
  dsimp only [frameFlatBlockEquiv, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply]

/-- **Master `FilteredJetSupply` theorem (`calibrated_filteredJetSupply`):**
for any `CalibratedSystem` on `S`, the trial base test
`T_base_trial l = a_X + T_old_marks_X + T_grp + T_pref_X l + T_basal_X + frameDiffTest`
supplies all leading filtered jets cofinitely in `v : FinPlace (EM spec.base pf.M)` with `δ_gap = 1`! -/
theorem calibrated_filteredJetSupply (S : FrameGraphSetup pf a A)
    {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (a_X : Test (EM spec.base pf.M) cs.A_X)
    (ha_X_unif : ∀ s : ℝ, 0 ≤ s → (cs.bg_X s).Upper (a_X.scale s))
    (hdisj : ∀ j l, Archimedean.DisjointInteriors (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)))
    (hstrict : ∀ j l, ∀ b ∈ enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l), b.q < b.p)
    (l_idx : ℕ) :
    let Y := frameFilteredSignals S.fsp cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.t_h
    let ιG := { t : Fin (Fintype.card pf.pres.ιP) × cs.A_idx × Fin pf.pres.D.numLeaves //
      0 < (leafScaledPieces S.fsp ((Fintype.equivFin pf.pres.ιP).symm t.1) t.2.2).length }
    let T_grp : Test (EM spec.base pf.M) cs.A_X :=
      ∑ t : ιG, (leafJointGroup S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq cs.x_leaf cs.hx_leaf_typed
        cs.hε_pos.le cs.T_M t.1.1 t.1.2.1 t.1.2.2 t.2 (hdisj _ _) (hstrict _ _)).test cs.κ₀ cs.hκ₀_pos
    let T_diff := frameDiffTest S.L_pkt A cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.U
    let T_base_trial : Test (EM spec.base pf.M) cs.A_X :=
      a_X + cs.T_old_marks_X + T_grp + cs.T_pref_X l_idx + cs.T_basal_X + T_diff
    ∀ᶠ v : FinPlace (EM spec.base pf.M) in cofinite,
      FilteredJetSupply Y T_base_trial S.fsp.part
        (fun blk => (frameBlocks S.fsp blk).leadCount)
        (fun blk => (frameBlocks S.fsp blk).leadRows)
        (fun blk => (frameBlocks S.fsp blk).leadOrders) cs.hκ₀_pos 1 v := by
  intro Y ιG T_grp T_diff T_base_trial
  refine filteredJetSupply_of_triangularization Y T_base_trial S.fsp.part
    (L_pkt_fin S.fsp a S.ha_int)
    (fun i g p_idx => S.fsp.qPktNat i g ((Fintype.equivFin pf.pres.ιP).symm p_idx))
    (fun blk => (frameBlocks S.fsp blk).leadCount)
    (fun blk => (frameBlocks S.fsp blk).leadRows)
    (fun blk => (frameBlocks S.fsp blk).leadOrders)
    cs.hκ₀_pos S.U 1 S.ht_strict_U S.ht_strict_blk
    (frame_htri S.fsp a S.ha_ne S.ha_int) ?_
  refine Filter.Eventually.of_forall fun v => ?_
  intro a_sc ha_pos _ha_le1 L W z hsees ⟨α, d⟩ i g p_idx _hq_pos
  -- Scale `s_M` so that `s_M * cs.T_M / 3^height = a_sc * (cs.d_α α + S.U)`!
  let C_tree : ℝ := (3 : ℝ) ^ (dyadicGateTree pf.pres.D).height
  have hC_pos : 0 < C_tree := by dsimp only [C_tree]; positivity
  let t_dep : ℝ := a_sc * (cs.d_α α + S.U)
  have ht_nn : 0 ≤ t_dep := mul_nonneg ha_pos.le (add_nonneg (cs.hd_α_nn α) S.hU_pos.le)
  let s_M : ℝ := C_tree * t_dep / cs.T_M
  have hsM_nn : 0 ≤ s_M := div_nonneg (mul_nonneg hC_pos.le ht_nn) cs.hT_M_pos.le
  have hsM_le_a : s_M ≤ a_sc := by
    rw [div_le_iff₀ cs.hT_M_pos]
    have h1 : C_tree * (cs.d_α α + S.U) ≤ cs.T_M :=
      (mul_le_mul_of_nonneg_left (cs.hd_α_le α) hC_pos.le).trans cs.hT_P_top
    calc C_tree * (a_sc * (cs.d_α α + S.U)) = a_sc * (C_tree * (cs.d_α α + S.U)) := by ring
      _ ≤ a_sc * cs.T_M := mul_le_mul_of_nonneg_left h1 ha_pos.le
  have hsM_height : s_M * cs.T_M / C_tree = t_dep := by
    dsimp only [s_M]; field_simp [cs.hT_M_pos.ne', hC_pos.ne']
  have hsM_H : s_M * cs.T_M / C_tree ≤ a_sc * cs.H_orig := by
    rw [hsM_height]
    exact mul_le_mul_of_nonneg_left ((cs.hd_α_le α).trans cs.hT_P_le_H) ha_pos.le
  -- Extract `bg_X`, `T_curr_marks_X.scale s_M`, and `T_diff` from `hsees`!
  have hsees_aX : W.Sees ((a_X.scale a_sc).read L) z := by
    have hle : (a_X.scale a_sc).read L ≤ ((T_base_trial + Y.taps0).scale a_sc).read L := by
      dsimp only [T_base_trial]
      simp only [test_scale_add, Test.read_add]
      exact le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))))
    exact (Read.le_iff.mp hle) W z hsees
  have hsees_bg : W.Sees ((cs.bg_X a_sc).read L.series) z :=
    (Read.le_iff.mp ((ha_X_unif a_sc ha_pos.le).2 L)) W z hsees_aX
  have hsees_grp : W.Sees ((T_grp.scale a_sc).read L) z := by
    have hle : (T_grp.scale a_sc).read L ≤ ((T_base_trial + Y.taps0).scale a_sc).read L := by
      dsimp only [T_base_trial]
      simp only [test_scale_add, Test.read_add]
      exact le_sup_right.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
    exact (Read.le_iff.mp hle) W z hsees
  have hsees_curr : W.Sees ((cs.T_curr_marks_X.scale s_M).read L) z := by
    have hle_sM : (cs.T_curr_marks_X.scale s_M).read L ≤ (cs.T_curr_marks_X.scale a_sc).read L := by
      rw [cs.hT_curr_marks_X_eq]
      exact read_T_curr_scale_mono L S.slots cs.ta cs.x_leaf cs.hx_leaf_typed
        cs.hκ₀_pos cs.hε_pos.le cs.hT_M_pos.le hsM_le_a
    have heq_grp : (cs.T_curr_marks_X.scale a_sc).read L = (T_grp.scale a_sc).read L := by
      rw [cs.hT_curr_marks_X_eq]
      exact read_sum_leafJointGroup_scale_eq S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq
        cs.x_leaf cs.hx_leaf_typed cs.hκ₀_pos cs.hε_pos cs.hT_M_pos.le ha_pos.le hdisj hstrict L
    exact (Read.le_iff.mp (hle_sM.trans heq_grp.le)) W z hsees_grp
  have hsees_diff : W.Sees ((T_diff.scale a_sc).read L) z := by
    have hle : (T_diff.scale a_sc).read L ≤ ((T_base_trial + Y.taps0).scale a_sc).read L := by
      dsimp only [T_base_trial]
      simp only [test_scale_add, Test.read_add]
      exact le_sup_right.trans le_sup_left
    exact (Read.le_iff.mp hle) W z hsees
  -- Identify the difference-form tap on row `Fin.castAdd (S.r + S.r) p_idx`!
  let i_row : Fin S.k_tot := Fin.castAdd (S.r + S.r) p_idx
  let x_val : W.Val (fun _ => 𝓞 (EM spec.base pf.M)) := fun n ω =>
    cs.x_prime (Fin.castAdd S.r i_row) α d (z n ω)
  let y_val : W.Val (fun _ => 𝓞 (EM spec.base pf.M)) := fun n ω =>
    ∑ h' : Fin (frameNumBlocks pf), ∑ l : Fin (frameBlocks S.fsp h').rank,
      L_pkt_fin S.fsp a S.ha_int p_idx h' l * Y.signal z (α, d) h' l n ω
  have hdiff_tap : W.HasTapMod (Cut.full cs.I₀) t_dep 0 (x_val - y_val) := by
    have hsingle_le :
        (Test.tap ⟨Cut.full cs.I₀,
          fun w => cs.x_prime (Fin.castAdd S.r i_row) α d w -
            ∑ col : Fin S.r, S.L_row i_row col * cs.x_prime (Fin.natAdd S.k_tot col) α d w,
          fun _ _ h0 => congrArg₂ (· - ·) (cs.hx_prime_typed (Fin.castAdd S.r i_row) α d h0)
            (Finset.sum_congr rfl fun col _ =>
              congrArg (S.L_row i_row col * ·) (cs.hx_prime_typed (Fin.natAdd S.k_tot col) α d h0)),
          0⟩ t_dep).read L ≤ (T_diff.scale a_sc).read L := by
      dsimp only [T_diff, frameDiffTest]
      simp_rw [test_scale_sum, Test.scale_run, Test.read_sum]
      refine Finset.le_sup_of_le (Finset.mem_univ i_row) ?_
      refine Finset.le_sup_of_le (Finset.mem_univ α) ?_
      refine Finset.le_sup_of_le (Finset.mem_univ d) ?_
      exact le_rfl
    have htap := (Read.le_iff.mp hsingle_le) W z hsees_diff
    rw [Test.read_tap, Tap.read, World.sees_tapMod (hf := Tap.typed _)] at htap
    have hfun_eq : (fun n ω =>
        cs.x_prime (Fin.castAdd S.r i_row) α d (z n ω) -
          ∑ col : Fin S.r, S.L_row i_row col * cs.x_prime (Fin.natAdd S.k_tot col) α d (z n ω)) =
        x_val - y_val := by
      funext n ω
      change cs.x_prime (Fin.castAdd S.r i_row) α d (z n ω) - _ =
        cs.x_prime (Fin.castAdd S.r i_row) α d (z n ω) -
          ∑ h' : Fin (frameNumBlocks pf), ∑ l : Fin (frameBlocks S.fsp h').rank,
            L_pkt_fin S.fsp a S.ha_int p_idx h' l *
              cs.x_prime (Fin.natAdd S.k_tot (frameBlockSigmaEquiv S.fsp ⟨h', l⟩)) α d (z n ω)
      congr 1
      rw [← Equiv.sum_comp (frameBlockSigmaEquiv S.fsp), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun blk _ => Finset.sum_congr rfl fun c _ => ?_
      congr 1
      have hL_eq : S.L_row i_row (frameBlockSigmaEquiv S.fsp ⟨blk, c⟩) =
          S.L_pkt p_idx (frameBlockSigmaEquiv S.fsp ⟨blk, c⟩) := by
        dsimp only [FrameGraphSetup.L_row, frameAugRowMat, i_row]
        have hcast : finCongr (Nat.add_assoc (Fintype.card pf.pres.ιP) (frameRank pf) (frameRank pf)).symm
            (Fin.castAdd (frameRank pf + frameRank pf) p_idx) =
            Fin.castAdd (frameRank pf) (Fin.castAdd (frameRank pf) p_idx) := Fin.ext rfl
        rw [hcast, augmentedPacketMatrix, Matrix.of_apply, Fin.addCases_left, Fin.addCases_left]
      rw [hL_eq, L_pkt_sigmaEquiv_eq_L_pkt_fin]
    rw [hfun_eq] at htap
    exact htap.2
  -- Apply `hasOrderJet_of_jet_supply_diff` + `cs.jet_supply_X_primed`!
  refine hasOrderJet_of_jet_supply_diff L W g ((S.fsp.part.piece i).scale cs.κ₀ cs.hκ₀_pos)
    (S.fsp.qPktNat i g ((Fintype.equivFin pf.pres.ιP).symm p_idx)) ht_nn hdiff_tap ?_
  intro Pr b T hReady h2q D hD_scale
  have hord : (S.slots (i, g)).order i_row =
      S.fsp.qPktNat i g ((Fintype.equivFin pf.pres.ιP).symm p_idx) :=
    frameMarkingSlots_order_pkt S.fsp (S.r + S.r) i g p_idx
  have h2q' : 2 * (S.slots (i, g)).order i_row ≤ b.n := by rwa [hord]
  have hjet := cs.jet_supply_X_primed hReady (m := 0) (Nat.zero_le _) g⁻¹ ha_pos.le W z
    hsees_bg hsM_nn hsees_curr (i, g) (by simp [FrameGraphSetup.slots, frameMarkingSlots])
    i_row D hD_scale h2q' hsM_H α d
  rwa [hord, hsM_height] at hjet

end FilteredJetSupplyBridge

/-! ## Section 2 · `fee_le` Bridge (`calibrated_fee_le`) -/

section FeeLeBridge

variable {spec : TwoBandSpec} {pf : PresentedFrame spec}
  {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
  {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}

private lemma test_all_sum {K : Type} [Field K] {X : Type} {A_X : Env X}
    {P : Win K A_X → Prop} {ι : Type*} (s : Finset ι) (f : ι → Test K A_X)
    (h : ∀ i ∈ s, (f i).All P) : (∑ i ∈ s, f i).All P := by
  rw [Test.all_sum]; exact h

/-- **Master `fee_le` & `ModeRPFBound` theorem (`calibrated_fee_le`):**
delivers `ModeRPFBound` on `T_base_trial l_idx` with archimedean cost `archCost` bounded by
`cs.W_bar * mass + energy + leaf + old + err_fee`! -/
theorem calibrated_fee_le (S : FrameGraphSetup pf a A)
    {slack G : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (a_X : Test (EM spec.base pf.M) cs.A_X) (ha_X_taps : a_X.Taps)
    (hdisj : ∀ j l, Archimedean.DisjointInteriors (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)))
    (hstrict : ∀ j l, ∀ b ∈ enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l), b.q < b.p)
    (hY_nonneg : ∀ (α : cs.A_idx) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves),
      0 ≤ pf.pres.D.leafShare l * cs.W_α α +
        (cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) + B_slot pf.F_data (pf.pres.d_leaf j l)) /
          (Fintype.card pf.F_data.G : ℝ) +
        OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M) + slack + cs.err)
    (l_idx : ℕ) :
    let ιG := { t : Fin (Fintype.card pf.pres.ιP) × cs.A_idx × Fin pf.pres.D.numLeaves //
      0 < (leafScaledPieces S.fsp ((Fintype.equivFin pf.pres.ιP).symm t.1) t.2.2).length }
    let T_grp : Test (EM spec.base pf.M) cs.A_X :=
      ∑ t : ιG, (leafJointGroup S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq cs.x_leaf cs.hx_leaf_typed
        cs.hε_pos.le cs.T_M t.1.1 t.1.2.1 t.1.2.2 t.2 (hdisj _ _) (hstrict _ _)).test cs.κ₀ cs.hκ₀_pos
    let T_diff := frameDiffTest S.L_pkt A cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.U
    let T_base_trial : Test (EM spec.base pf.M) cs.A_X :=
      a_X + cs.T_old_marks_X + T_grp + cs.T_pref_X l_idx + cs.T_basal_X + T_diff
    let e : ℝ := (Fintype.card pf.F_data.G : ℝ)
    let log2pie : ℝ := (1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi))
    let ℓ_bar (l : Fin pf.pres.D.numLeaves) : ℝ :=
      𝔼 α : cs.A_idx, cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l)
    let Y_val (α : cs.A_idx) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) : ℝ :=
      Real.exp (pf.pres.D.leafShare l * cs.W_α α +
        (cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) + B_slot pf.F_data (pf.pres.d_leaf j l)) / e +
        D_E pf.F_data / 2 - log2pie + (slack + cs.err))
    let errFee_at (α : cs.A_idx) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) : ℝ :=
      let J0 := leafScaledPieces S.fsp j l
      let Jeps := enlargeList cs.hε_pos.le J0
      let R0 := Archimedean.R J0
      let Rj := Archimedean.R Jeps
      let A0 := Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) J0
      let Aeps := Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) Jeps
      let lnom := Real.log (Y_val α j l)
      let tail_c := 1 / 2 + Archimedean.C_star * ((Jeps.length - 1 : ℕ) : ℝ)
      (|Rj - R0| * |lnom| + |Aeps - A0| + Rj * tail_c / Y_val α j l) + R0 * (slack + cs.err)
    ∃ archCost : ℝ,
      T_base_trial.Pure ∧
      TwoBand.Volume.ModeRPFBound S.J_sys.sys cs.hκ₀_pos T_base_trial archCost ∧
      archCost / cs.denom ≤
        cs.W_bar * (∑ j : pf.pres.ιP, pf.X.R_pkt j) +
          (∑ j : pf.pres.ιP, pf.X.leafEnergySum j) +
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            C_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l) +
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            R_slot pf.F_data (pf.pres.d_leaf j l) * ℓ_bar l / (pf.pres.D.leafShare l * e)) +
          (cs.err + 𝔼 α : cs.A_idx, ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, errFee_at α j l) := by
  intro ιG T_grp T_diff T_base_trial e log2pie ℓ_bar Y_val errFee_at
  let T_old_all : Test (EM spec.base pf.M) cs.A_X :=
    a_X + cs.T_old_marks_X + cs.T_pref_X l_idx + cs.T_basal_X + T_diff
  have hT_pref_taps : (cs.T_pref_X l_idx).Taps := by
    rw [cs.hT_pref_X_eq l_idx]
    exact test_all_sum _ _ fun _ _ => test_all_sum _ _ fun _ _ =>
      test_all_sum _ _ fun _ _ => Test.all_tap _ _ _
  have hT_basal_taps : cs.T_basal_X.Taps := by
    rw [cs.hT_basal_X_eq]
    exact test_all_sum _ _ fun _ _ => test_all_sum _ _ fun _ _ =>
      test_all_sum _ _ fun _ _ => Test.all_tap _ _ _
  have hT_diff_taps : T_diff.Taps := frameDiffTest_taps S.L_pkt A cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.U
  have hT_old_marks_all : cs.T_old_marks_X.All (fun w => w.d = 1 ∧ w.cut.J = w.cut.I ∧ w.tau = 0) := by
    rw [cs.hT_old_marks_X_eq]
    exact test_all_sum _ _ fun _ _ => test_all_sum _ _ fun _ _ =>
      test_all_sum _ _ fun _ _ => test_all_sum _ _ fun _ _ =>
        test_all_sum _ _ fun _ _ => win_marker_all_spec _ _ _ _ _
  have hT_old_all_spec : T_old_all.All (fun w => w.d = 1 ∧ w.cut.J = w.cut.I ∧ w.tau = 0) := by
    dsimp only [T_old_all]
    have htap_all : ∀ {t : Test (EM spec.base pf.M) cs.A_X}, t.Taps →
        t.All (fun w => w.d = 1 ∧ w.cut.J = w.cut.I ∧ w.tau = 0) := fun ht _ _ _ hm =>
      False.elim (ht _ _ _ hm)
    rw [Test.all_add, Test.all_add, Test.all_add, Test.all_add]
    exact ⟨⟨⟨⟨htap_all ha_X_taps, hT_old_marks_all⟩, htap_all hT_pref_taps⟩,
      htap_all hT_basal_taps⟩, htap_all hT_diff_taps⟩
  have hT_grp_all : T_grp.All (fun w => w.d = 1 ∧ w.cut.J = w.cut.I ∧ w.tau = 0) := by
    dsimp only [T_grp, JointGroup.test, MatrixBlock.test]
    exact test_all_sum _ _ fun _ _ => test_all_sum _ _ fun _ _ =>
      test_all_sum _ _ fun _ _ => win_marker_all_spec _ _ _ _ _
  have hT_base_eq : T_base_trial = T_old_all + T_grp := by
    dsimp only [T_base_trial, T_old_all]; abel
  have hT_base_pure : T_base_trial.Pure := by
    rw [hT_base_eq, Test.Pure, Test.all_add]
    exact ⟨fun w D h hm => ⟨(hT_old_all_spec w D h hm).1, (hT_old_all_spec w D h hm).2.2⟩,
      fun w D h hm => ⟨(hT_grp_all w D h hm).1, (hT_grp_all w D h hm).2.2⟩⟩
  have hT_old_fee : T_old_all.fee = cs.T_old_marks_X.fee := by
    dsimp only [T_old_all]
    simp only [map_add, test_fee_of_taps ha_X_taps, test_fee_of_taps hT_pref_taps,
      test_fee_of_taps hT_basal_taps, test_fee_of_taps hT_diff_taps, zero_add, add_zero]
  -- Define `grp` and `Y_g` for `modeRPFBound_calibrated`
  let grp (t : ιG) : JointGroup (EM spec.base pf.M) cs.A_X :=
    leafJointGroup S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq cs.x_leaf cs.hx_leaf_typed
      cs.hε_pos.le cs.T_M t.1.1 t.1.2.1 t.1.2.2 t.2 (hdisj _ _) (hstrict _ _)
  let Y_g (t : ιG) : ℝ := Y_val t.1.2.1 ((Fintype.equivFin pf.pres.ιP).symm t.1.1) t.1.2.2
  have hdeg_e : (Module.finrank ℚ (EM spec.base pf.M) : ℝ) = e := by
    dsimp only [e]; exact_mod_cast finrank_EM_eq_card_G pf
  have hY_eq_cs : ∀ (α : cs.A_idx) (i₀ : Fin (Fintype.card pf.pres.ιP)) (l : Fin pf.pres.D.numLeaves),
      Y_val α ((Fintype.equivFin pf.pres.ιP).symm i₀) l =
        Real.exp ((dyadicGateTreeEquiv pf.pres.D l).share * cs.W_α α +
          (cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) +
            leafWeight S.slots (Fin.castAdd (S.r + S.r) i₀) (dyadicGateTreeEquiv pf.pres.D l)) /
            (Module.finrank ℚ (EM spec.base pf.M) : ℝ) +
          OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M) + slack + cs.err) := fun α i₀ l => by
    dsimp only [Y_val, log2pie]
    rw [dyadicGateTreeEquiv_share pf.pres.D l, leafWeight_frameMarkingSlots_pkt S.fsp (S.r + S.r) i₀ l,
      hdeg_e, sphereTerm_EM_eq pf]
    congr 1; ring
  have hY_ge_all : ∀ α j l, 1 ≤ Y_val α j l := fun α j l => by
    dsimp only [Y_val, log2pie]
    rw [Real.one_le_exp_iff]
    have hsp := sphereTerm_EM_eq pf
    linarith [hY_nonneg α j l]
  have hY_var : ∀ t : ιG, (grp t).centeredVar ≤ (Y_g t) ^ 2 := fun t => by
    refine leafJointGroup_centeredVar_le S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq
      cs.x_leaf cs.hx_leaf_typed cs.hε_pos.le cs.T_M t.1.1 t.1.2.1 t.1.2.2 t.2
      (hdisj _ _) (hstrict _ _) ?_
    dsimp only [Y_g]
    rw [hY_eq_cs]
    exact cs.hx_rms (Fin.castAdd (S.r + S.r) t.1.1) t.1.2.1 (dyadicGateTreeEquiv pf.pres.D t.1.2.2)
  have hRPF := modeRPFBound_calibrated S.J_sys T_old_all hT_old_all_spec grp Y_g
    (fun t => hY_ge_all _ _ _) hY_var cs.hκ₀_pos
  rw [← hT_base_eq] at hRPF
  refine ⟨_, hT_base_pure, hRPF, ?_⟩
  -- Normalize by `cs.denom` and apply `presentedFrame_fee_master_le` per `α : cs.A_idx`!
  rw [add_div, hT_old_fee]
  have hcardA_pos : (0 : ℝ) < (Fintype.card cs.A_idx : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_grp_eq :
      (∑ t : ιG, (grp t).ω * ((grp t).d : ℝ) *
        (Archimedean.R (grp t).J * Real.log (Y_g t) +
          Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (grp t).J +
          Archimedean.R (grp t).J *
            (1 / 2 + Archimedean.C_star * (((grp t).J.length - 1 : ℕ) : ℝ)) / Y_g t)) / cs.denom =
      𝔼 α : cs.A_idx, ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
        (1 : ℝ) *
          (Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) *
              Real.log (Y_val α j l) +
            Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M))
              (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) +
            Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) *
              (1 / 2 + Archimedean.C_star *
                (((enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)).length - 1 : ℕ) : ℝ)) /
              Y_val α j l) := by
    let term (i₀ : Fin (Fintype.card pf.pres.ιP)) (α : cs.A_idx) (l : Fin pf.pres.D.numLeaves) : ℝ :=
      let j := (Fintype.equivFin pf.pres.ιP).symm i₀
      let Jeps := enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)
      Archimedean.R Jeps * Real.log (Y_val α j l) +
        Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) Jeps +
        Archimedean.R Jeps * (1 / 2 + Archimedean.C_star * ((Jeps.length - 1 : ℕ) : ℝ)) / Y_val α j l
    have hzero_empty : ∀ i₀ α l,
        (leafScaledPieces S.fsp ((Fintype.equivFin pf.pres.ιP).symm i₀) l).length = 0 →
        term i₀ α l = 0 := fun i₀ α l hlen0 => by
      have hnil : leafScaledPieces S.fsp ((Fintype.equivFin pf.pres.ιP).symm i₀) l = [] :=
        List.eq_nil_of_length_eq_zero hlen0
      have hnil_en : enlargeList cs.hε_pos.le (leafScaledPieces S.fsp ((Fintype.equivFin pf.pres.ιP).symm i₀) l) = [] := by
        rw [hnil]; rfl
      dsimp only [term]
      rw [hnil_en]
      have hR0 : Archimedean.R ([] : List (BandPiece Gal(EM spec.base pf.M / ℚ))) = 0 := rfl
      have hA0 : Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M))
          ([] : List (BandPiece Gal(EM spec.base pf.M / ℚ))) = 0 := by
        unfold Archimedean.A_avg Archimedean.A_c Archimedean.twoA_c; simp
      rw [hR0, hA0]; ring
    have hfactor : ∀ t : ιG,
        (grp t).ω * ((grp t).d : ℝ) *
          (Archimedean.R (grp t).J * Real.log (Y_g t) +
            Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (grp t).J +
            Archimedean.R (grp t).J *
              (1 / 2 + Archimedean.C_star * (((grp t).J.length - 1 : ℕ) : ℝ)) / Y_g t) =
        (cs.I₀.mass * (cs.b_batch : ℝ)) * term t.1.1 t.1.2.1 t.1.2.2 := fun _ => rfl
    simp_rw [hfactor, ← Finset.mul_sum]
    have hsub_sum : ∑ t : ιG, term t.1.1 t.1.2.1 t.1.2.2 =
        ∑ p : Fin (Fintype.card pf.pres.ιP) × cs.A_idx × Fin pf.pres.D.numLeaves,
          term p.1 p.2.1 p.2.2 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin (Fintype.card pf.pres.ιP) × cs.A_idx × Fin pf.pres.D.numLeaves =>
        0 < (leafScaledPieces S.fsp ((Fintype.equivFin pf.pres.ιP).symm p.1) p.2.2).length)
        (fun x => by simp) (fun p => term p.1 p.2.1 p.2.2)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hp
      exact hzero_empty p.1 p.2.1 p.2.2 hp
    rw [hsub_sum]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)]
    rw [Finset.sum_comm]
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, cs.hdenom_eq]
    have hswap : (∑ α : cs.A_idx, ∑ i₀ : Fin (Fintype.card pf.pres.ιP), ∑ l : Fin pf.pres.D.numLeaves,
        term i₀ α l) =
      ∑ α : cs.A_idx, ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
        (1 : ℝ) *
          (Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) *
              Real.log (Y_val α j l) +
            Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M))
              (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) +
            Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) *
              (1 / 2 + Archimedean.C_star *
                (((enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)).length - 1 : ℕ) : ℝ)) /
              Y_val α j l) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Equiv.sum_comp (Fintype.equivFin pf.pres.ιP).symm]
      refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun l _ => ?_
      simp [term]
    rw [hswap]
    have hm_ne : cs.I₀.mass ≠ 0 := cs.I₀.mass_pos.ne'
    have hb_ne : (cs.b_batch : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr cs.hb_pos.ne'
    have hfac : ∀ x : ℝ, (cs.I₀.mass * (cs.b_batch : ℝ)) * x /
        ((Fintype.card cs.A_idx : ℝ) * (cs.b_batch : ℝ) * cs.I₀.mass) =
        x / (Fintype.card cs.A_idx : ℝ) := fun x => by
      field_simp [hcardA_pos.ne', hm_ne, hb_ne]
    simp only [one_mul]
    exact hfac _
  rw [hsum_grp_eq]
  have hper_α : ∀ α : cs.A_idx,
      (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
        (1 : ℝ) *
          (Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) *
              Real.log (Y_val α j l) +
            Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M))
              (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) +
            Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) *
              (1 / 2 + Archimedean.C_star *
                (((enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)).length - 1 : ℕ) : ℝ)) /
              Y_val α j l)) ≤
        cs.W_α α * (∑ j : pf.pres.ιP, pf.X.R_pkt j) +
          (∑ j : pf.pres.ιP, pf.X.leafEnergySum j) +
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            C_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l) +
          (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
            R_slot pf.F_data (pf.pres.d_leaf j l) * cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) /
              (pf.pres.D.leafShare l * e)) +
          ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, errFee_at α j l := fun α => by
    have hmast := presentedFrame_fee_master_le S.fsp cs.hε_pos.le
      (fun _ _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      (Y_val α) (hY_ge_all α) (cs.W_α α)
      (fun l => cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l))
      (fun _ _ => slack + cs.err) (fun j l => by
        dsimp only [Y_val, log2pie]; rw [Real.log_exp])
    refine hmast.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    dsimp only [errFee_at]
    rw [sub_self, abs_zero, zero_mul, zero_add]
    have hlogY : Real.log (Y_val α j l) =
        pf.pres.D.leafShare l * cs.W_α α +
          (cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) + B_slot pf.F_data (pf.pres.d_leaf j l)) / e +
          D_E pf.F_data / 2 - log2pie + (slack + cs.err) := by
      dsimp only [Y_val]; exact Real.log_exp _
    rw [hlogY]
  have havg : (𝔼 α : cs.A_idx, ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
        (1 : ℝ) *
          (Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) *
              Real.log (Y_val α j l) +
            Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M))
              (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) +
            Archimedean.R (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)) *
              (1 / 2 + Archimedean.C_star *
                (((enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)).length - 1 : ℕ) : ℝ)) /
              Y_val α j l)) ≤
      cs.W_bar * (∑ j : pf.pres.ιP, pf.X.R_pkt j) +
        (∑ j : pf.pres.ιP, pf.X.leafEnergySum j) +
        (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
          C_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l) +
        (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
          R_slot pf.F_data (pf.pres.d_leaf j l) * ℓ_bar l / (pf.pres.D.leafShare l * e)) +
        𝔼 α : cs.A_idx, ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, errFee_at α j l := by
    have hle := Finset.expect_le_expect (s := Finset.univ) (fun α _ => hper_α α)
    refine hle.trans (le_of_eq ?_)
    simp_rw [Finset.expect_add_distrib, Finset.expect_const (Finset.univ_nonempty)]
    rw [← Finset.expect_mul, ← cs.hW_bar_eq]
    congr 1; congr 1
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hlin : (fun α : cs.A_idx =>
        R_slot pf.F_data (pf.pres.d_leaf j l) * cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) /
          (pf.pres.D.leafShare l * e)) =
        fun α => (R_slot pf.F_data (pf.pres.d_leaf j l) / (pf.pres.D.leafShare l * e)) *
          cs.ℓ_old α (dyadicGateTreeEquiv pf.pres.D l) := funext fun _ => by ring
    rw [hlin, ← Finset.mul_expect]
    dsimp only [ℓ_bar]; ring
  linarith [cs.hT_old_marks_X_fee, havg]

end FeeLeBridge

/-! ## Section 3 · `price_le` & `cold_le` Bridges (`calibrated_price_le`, `calibrated_cold_le`) -/

section PriceAndColdBridges

variable {spec : TwoBandSpec} {pf : PresentedFrame spec}
  {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)}
  {A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))}

private lemma sum_pivotWidth_weighted_eq_price (S : FrameGraphSetup pf a A)
    (w : Fin (frameNumBlocks pf) → ℝ) :
    ∑ j : Fin S.r, w (frameBlockOfCol pf j) * pivotWidth S.L_row S.slots j =
      ∑ blk : Fin (frameNumBlocks pf), w blk * pf.X.price (pf.mfr.blockEquiv blk) := by
  rw [← Equiv.sum_comp (frameColBlockEquiv pf), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun blk _ => ?_
  have hblk : ∀ idx : Fin (frameBlockRank pf blk),
      frameBlockOfCol pf (frameColBlockEquiv pf ⟨blk, idx⟩) = blk :=
    fun idx => frameBlockOfCol_start_add pf blk idx
  simp_rw [hblk, ← Finset.mul_sum]
  congr 1
  exact sum_pivotWidth_frameBlock_eq_price S.fsp a S.ha_ne A S.L_pkt S.hL_pkt blk

/-- **Master `price_le` theorem (`calibrated_price_le`):**
computes the `L_star`-averaged price of `T_base_trial l + Y.tapsShift` minus
`T_base_trial l + Y.taps0` directly from `cs.pure_test_cost`, `frame_predictor_price_cast`,
and `sum_pivotWidth_frameBlock_eq_price`! -/
theorem calibrated_price_le (S : FrameGraphSetup pf a A)
    {slack G δ_bg : ℝ}
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G)
    (a_X : Test (EM spec.base pf.M) cs.A_X)
    (ha_X_close : (cs.bg_X 1).Close a_X δ_bg)
    (hdisj : ∀ j l, Archimedean.DisjointInteriors (enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l)))
    (hstrict : ∀ j l, ∀ b ∈ enlargeList cs.hε_pos.le (leafScaledPieces S.fsp j l), b.q < b.p) :
    let Y := frameFilteredSignals S.fsp cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.t_h
    let ιG := { t : Fin (Fintype.card pf.pres.ιP) × cs.A_idx × Fin pf.pres.D.numLeaves //
      0 < (leafScaledPieces S.fsp ((Fintype.equivFin pf.pres.ιP).symm t.1) t.2.2).length }
    let T_grp : Test (EM spec.base pf.M) cs.A_X :=
      ∑ t : ιG, (leafJointGroup S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq cs.x_leaf cs.hx_leaf_typed
        cs.hε_pos.le cs.T_M t.1.1 t.1.2.1 t.1.2.2 t.2 (hdisj _ _) (hstrict _ _)).test cs.κ₀ cs.hκ₀_pos
    let T_diff := frameDiffTest S.L_pkt A cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.U
    let T_base_trial (l : Fin cs.L_star) : Test (EM spec.base pf.M) cs.A_X :=
      a_X + cs.T_old_marks_X + T_grp + cs.T_pref_X l.val + cs.T_basal_X + T_diff
    let logP : ℝ := 𝔼 l : Fin cs.L_star, Real.log (cs.P_mod l.val : ℝ)
    (𝔼 l : Fin cs.L_star,
      (S.J_sys.sys.C.cost (T_base_trial l + Y.tapsShift (fun blk => (frameBlocks S.fsp blk).delta)) -
       S.J_sys.sys.C.cost (T_base_trial l + Y.taps0)) / cs.denom) ≤
      -(cs.W_bar - logP) * (∑ j : pf.pres.ιP, pf.X.R_pkt j) +
        (∑ h : Option pf.pres.ιH, pf.X.delta h *
          (pf.X.price h - (Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A h)) +
        (2 * cs.err + 2 * δ_bg / cs.denom) := by
  intro Y ιG T_grp T_diff T_base_trial logP
  let M_diff := frameMDiff pf S.L_pkt A
  let y_row (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch) (w : cs.EnvX_ty) : 𝓞 (EM spec.base pf.M) :=
    ∑ j : Fin (S.k_tot + S.r), M_diff i j * cs.x_prime j α d w
  let hy : ∀ i α d, cs.A_X.Typed cs.I₀ (y_row i α d) := fun i α d _ _ h0 =>
    Finset.sum_congr rfl fun j _ => congrArg (M_diff i j * ·) (cs.hx_prime_typed j α d h0)
  let T_row_base : Test (EM spec.base pf.M) cs.A_X :=
    ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
      Test.tap ⟨Cut.full cs.I₀, y_row i α d, hy i α d, 0⟩ (cs.d_α α + S.h_base i)
  let T_row_shift : Test (EM spec.base pf.M) cs.A_X :=
    ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
      Test.tap ⟨Cut.full cs.I₀, y_row i α d, hy i α d, 0⟩ (cs.d_α α + S.h_shift i)
  have hbase_eq : T_row_base = T_diff + Y.taps0 :=
    frame_rowPure_eq_diff_add_taps0 S.fsp S.L_pkt A cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.t_h S.U
  have hshift_eq : T_row_shift = T_diff + Y.tapsShift (fun blk => (frameBlocks S.fsp blk).delta) :=
    frame_rowPure_eq_diff_add_tapsShift S.fsp S.L_pkt A cs.I₀ cs.x_prime cs.hx_prime_typed cs.d_α S.t_h S.U
  have hcost_base : ∀ l : Fin cs.L_star,
      S.J_sys.sys.C.cost (T_base_trial l + Y.taps0) =
        S.J_sys.sys.C.cost ((cs.T_base_X l.val + T_row_base) + a_X) := fun l => by
    refine cold_cost_eq_of_read_eq S.J_sys.sys _ _ fun L => ?_
    have hgrp : cs.T_curr_marks_X.read L = T_grp.read L := by
      have h := read_sum_leafJointGroup_eq_T_curr_marks S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq
        cs.x_leaf cs.hx_leaf_typed cs.hκ₀_pos cs.hε_pos cs.hT_M_pos.le hdisj hstrict L
      dsimp only at h
      rwa [← cs.hT_curr_marks_X_eq] at h
    dsimp only [T_base_trial]
    rw [hbase_eq, cs.hT_base_X_eq l.val, cs.hT_marks_X_eq]
    simp only [Test.read_add, hgrp]
    ac_rfl
  have hcost_shift : ∀ l : Fin cs.L_star,
      S.J_sys.sys.C.cost (T_base_trial l + Y.tapsShift (fun blk => (frameBlocks S.fsp blk).delta)) =
        S.J_sys.sys.C.cost ((cs.T_base_X l.val + T_row_shift) + a_X) := fun l => by
    refine cold_cost_eq_of_read_eq S.J_sys.sys _ _ fun L => ?_
    have hgrp : cs.T_curr_marks_X.read L = T_grp.read L := by
      have h := read_sum_leafJointGroup_eq_T_curr_marks S.fsp cs.hb_pos cs.ta cs.hleaf_mass_eq
        cs.x_leaf cs.hx_leaf_typed cs.hκ₀_pos cs.hε_pos cs.hT_M_pos.le hdisj hstrict L
      dsimp only at h
      rwa [← cs.hT_curr_marks_X_eq] at h
    dsimp only [T_base_trial]
    rw [hshift_eq, cs.hT_base_X_eq l.val, cs.hT_marks_X_eq]
    simp only [Test.read_add, hgrp]
    ac_rfl
  -- Compare each `l`-term with `(cs.bg_X 1).net P.C (T_base_X l + T_row_shift) - (cs.bg_X 1).net P.C (T_base_X l + T_row_base)`!
  have hper_l : ∀ l : Fin cs.L_star,
      (S.J_sys.sys.C.cost (T_base_trial l + Y.tapsShift (fun blk => (frameBlocks S.fsp blk).delta)) -
       S.J_sys.sys.C.cost (T_base_trial l + Y.taps0)) / cs.denom ≤
      (((cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_shift) -
          (cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val)) / cs.denom -
       ((cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_base) -
          (cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val)) / cs.denom) +
      2 * δ_bg / cs.denom := fun l => by
    rw [hcost_base l, hcost_shift l]
    have h1 := abs_le.mp (Background.net_close S.J_sys.sys.C_transfer ha_X_close (cs.T_base_X l.val + T_row_shift))
    have h2 := abs_le.mp (Background.net_close S.J_sys.sys.C_transfer ha_X_close (cs.T_base_X l.val + T_row_base))
    have hnum : S.J_sys.sys.C.cost (cs.T_base_X l.val + T_row_shift + a_X) -
        S.J_sys.sys.C.cost (cs.T_base_X l.val + T_row_base + a_X) ≤
        ((cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_shift) -
          (cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_base)) + 2 * δ_bg := by
      linarith [h1.1, h2.2]
    have hdiv := div_le_div_of_nonneg_right hnum cs.hdenom_pos.le
    calc (S.J_sys.sys.C.cost (cs.T_base_X l.val + T_row_shift + a_X) -
            S.J_sys.sys.C.cost (cs.T_base_X l.val + T_row_base + a_X)) / cs.denom
        ≤ (((cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_shift) -
              (cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_base)) + 2 * δ_bg) / cs.denom := hdiv
      _ = (((cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_shift) -
              (cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val)) / cs.denom -
            ((cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_base) -
              (cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val)) / cs.denom) +
          2 * δ_bg / cs.denom := by ring
  have havg_l := Finset.expect_le_expect (s := Finset.univ) (fun l _ => hper_l l)
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Finset.expect_const (Finset.univ_nonempty)] at havg_l
  have hpure_shift := abs_le.mp (cs.pure_test_cost S.h_shift S.h_shift_spec)
  have hpure_base := abs_le.mp (cs.pure_test_cost S.h_base S.h_base_spec)
  rw [Finset.expect_sub_distrib] at hpure_shift hpure_base
  -- Evaluate the exact difference of predictors + pivot terms!
  have hpred_diff : ∀ l : Fin cs.L_star,
      (predictor M_diff (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_shift -
        ∑ j : Fin S.r, S.h_shift (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j) -
      (predictor M_diff (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_base -
        ∑ j : Fin S.r, S.h_base (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j) =
      -(cs.W_bar - Real.log (cs.P_mod l.val : ℝ)) * (∑ j : pf.pres.ιP, pf.X.R_pkt j) +
        ∑ h : Option pf.pres.ιH, pf.X.delta h *
          (pf.X.price h - (Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A h) := fun l => by
    have hpr : predictor M_diff (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_shift -
        predictor M_diff (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_base =
        -(cs.b_L l.val / (Fintype.card pf.F_data.G : ℝ)) * (∑ j : pf.pres.ιP, pf.X.R_pkt j) -
          ∑ h : Option pf.pres.ιH, pf.X.delta h *
            ((Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A h) :=
      frame_predictor_price_cast S.fsp a A S.L_pkt S.hL_pkt (cs.b_L l.val) S.U
        (fun j => S.t_h (frameBlockOfCol pf j))
    have hdeg_e : (Module.finrank ℚ (EM spec.base pf.M) : ℝ) = (Fintype.card pf.F_data.G : ℝ) := by
      exact_mod_cast finrank_EM_eq_card_G pf
    have he_ne : (Fintype.card pf.F_data.G : ℝ) ≠ 0 := by
      rw [← hdeg_e]; exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hbL_div : cs.b_L l.val / (Fintype.card pf.F_data.G : ℝ) =
        cs.W_bar - Real.log (cs.P_mod l.val : ℝ) := by
      rw [cs.hb_L_eq l.val, hdeg_e]; field_simp [he_ne]
    rw [hbL_div] at hpr
    have hpiv :
        (∑ j : Fin S.r, S.h_base (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j) -
        (∑ j : Fin S.r, S.h_shift (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j) =
        ∑ h : Option pf.pres.ιH, pf.X.delta h * pf.X.price h := by
      rw [← Finset.sum_sub_distrib]
      have hterm_eq : ∀ j : Fin S.r,
          S.h_base (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j -
          S.h_shift (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j =
          pf.X.delta (pf.mfr.blockEquiv (frameBlockOfCol pf j)) * pivotWidth S.L_row S.slots j := fun j => by
        simp only [FrameGraphSetup.h_base, FrameGraphSetup.h_shift, Fin.addCases_right]; ring
      simp_rw [hterm_eq]
      rw [sum_pivotWidth_weighted_eq_price S (fun blk => pf.X.delta (pf.mfr.blockEquiv blk))]
      exact Equiv.sum_comp pf.mfr.blockEquiv (fun h => pf.X.delta h * pf.X.price h)
    have hsplit : ∑ h : Option pf.pres.ιH, pf.X.delta h *
        (pf.X.price h - (Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A h) =
        (∑ h : Option pf.pres.ιH, pf.X.delta h * pf.X.price h) -
        ∑ h : Option pf.pres.ιH, pf.X.delta h *
          ((Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A h) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => by ring
    linarith [hpr, hpiv, hsplit]
  have havg_pred :
      (𝔼 l : Fin cs.L_star,
        (predictor M_diff (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_shift -
          ∑ j : Fin S.r, S.h_shift (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j)) -
      (𝔼 l : Fin cs.L_star,
        (predictor M_diff (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_base -
          ∑ j : Fin S.r, S.h_base (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j)) =
      -(cs.W_bar - logP) * (∑ j : pf.pres.ιP, pf.X.R_pkt j) +
        ∑ h : Option pf.pres.ιH, pf.X.delta h *
          (pf.X.price h - (Fintype.card pf.F_data.G : ℝ) * pf.frame.blockVolume a A h) := by
    rw [← Finset.expect_sub_distrib]
    simp_rw [hpred_diff]
    rw [Finset.expect_add_distrib, Finset.expect_const (Finset.univ_nonempty)]
    congr 1
    simp_rw [← Finset.expect_mul, Finset.expect_neg_distrib, Finset.expect_sub_distrib,
      Finset.expect_const (Finset.univ_nonempty)]
    rfl
  have hps2 : (𝔼 l : Fin cs.L_star,
        ((cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_shift) -
          (cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val)) / cs.denom) -
      (𝔼 l : Fin cs.L_star,
        (predictor M_diff (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_shift -
          ∑ j : Fin S.r, S.h_shift (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j)) ≤ cs.err :=
    hpure_shift.2
  have hpb1 : -cs.err ≤
      (𝔼 l : Fin cs.L_star,
        ((cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_base) -
          (cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val)) / cs.denom) -
      (𝔼 l : Fin cs.L_star,
        (predictor M_diff (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_base -
          ∑ j : Fin S.r, S.h_base (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j)) :=
    hpure_base.1
  linarith [havg_l, hps2, hpb1, havg_pred]

/-- **Master `cold_le` theorem (`calibrated_cold_le`):**
for `S.M_max ≤ G`, proves the weighted sum over `v ∈ S.V_0` of the `L_star`-averaged cold-cost
bracket `cy v l - ct l - tz_C l` is bounded by `flags + pivot + (∑ v ∈ S.V_0, v.place.weight) * (2 * cs.err)`! -/
theorem calibrated_cold_le (S : FrameGraphSetup pf a A)
    {slack G : ℝ} (hMG : S.M_max ≤ G)
    (cs : CalibratedSystem (EM spec.base pf.M)
      S.J_sys.sys (dyadicGateTree pf.pres.D) S.k_tot S.r S.slots S.L_row S.S_0 S.U slack S.a_max G) :
    let M_diff := frameMDiff pf S.L_pkt A
    let y_row (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch) (w : cs.EnvX_ty) : 𝓞 (EM spec.base pf.M) :=
      ∑ j : Fin (S.k_tot + S.r), M_diff i j * cs.x_prime j α d w
    let hy : ∀ i α d, cs.A_X.Typed cs.I₀ (y_row i α d) := fun i α d _ _ h0 =>
      Finset.sum_congr rfl fun j _ => congrArg (M_diff i j * ·) (cs.hx_prime_typed j α d h0)
    let T_row_base : Test (EM spec.base pf.M) cs.A_X :=
      ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
        Test.tap ⟨Cut.full cs.I₀, y_row i α d, hy i α d, 0⟩ (cs.d_α α + S.h_base i)
    let xz_row (v : FinPlace (EM spec.base pf.M)) (i : Fin (S.k_tot + S.r)) (α : cs.A_idx) (d : Fin cs.b_batch)
        (w : cs.EnvX_ty × cs.EnvZ_ty) : 𝓞 (EM spec.base pf.M) :=
      ∑ j : Fin (S.k_tot + S.r), frameMFlag pf S.L_pkt A v i j * (cs.x_prime j α d w.1 + cs.z_prime j α d w.2)
    let hxz (v : FinPlace (EM spec.base pf.M)) : ∀ i α d, (cs.A_X.prod cs.A_Z).Typed cs.I₀ (xz_row v i α d) :=
      fun i α d _ _ h0 =>
        Finset.sum_congr rfl fun j _ => congrArg (frameMFlag pf S.L_pkt A v i j * ·)
          (congrArg₂ (· + ·) (cs.hx_prime_typed j α d h0.1) (cs.hz_prime_typed j α d h0.2))
    let T_row_mixed (v : FinPlace (EM spec.base pf.M)) : Test (EM spec.base pf.M) (cs.A_X.prod cs.A_Z) :=
      ∑ i : Fin (S.k_tot + S.r), ∑ α : cs.A_idx, ∑ d : Fin cs.b_batch,
        Test.tap ⟨Cut.full cs.I₀, xz_row v i α d, hxz v i α d, 0⟩ (cs.d_α α + S.h_flag v i)
    let cy (v : FinPlace (EM spec.base pf.M)) (l : Fin cs.L_star) : ℝ :=
      (bgProd (cs.bg_X 1) (cs.bg_Z 1)).net S.J_sys.sys.C
        ((cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed v) / cs.denom
    let ct (l : Fin cs.L_star) : ℝ :=
      (cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_base) / cs.denom
    let tz_C (l : Fin cs.L_star) : ℝ :=
      (cs.bg_Z 1).net S.J_sys.sys.C (cs.T_base_Z l.val) / cs.denom
    let pivot : ℝ := (∑ v ∈ S.V_0, v.place.weight) *
      (∑ blk : Fin (frameNumBlocks pf), S.t_h blk * pf.X.price (pf.mfr.blockEquiv blk))
    (∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star, (cy v l - ct l - tz_C l)) ≤
      (Fintype.card pf.F_data.G : ℝ) * pf.frame.flagCharge a A + pivot +
        (∑ v ∈ S.V_0, v.place.weight) * (2 * cs.err) := by
  intro M_diff y_row hy T_row_base xz_row hxz T_row_mixed cy ct tz_C pivot
  have hpure_base := abs_le.mp (cs.pure_test_cost S.h_base S.h_base_spec)
  rw [Finset.expect_sub_distrib] at hpure_base
  have hpb1 : -cs.err ≤
      (𝔼 l : Fin cs.L_star,
        ((cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_base) -
          (cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val)) / cs.denom) -
      (𝔼 l : Fin cs.L_star,
        (predictor M_diff (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_base -
          ∑ j : Fin S.r, S.h_base (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j)) :=
    hpure_base.1
  have hconst : (𝔼 l : Fin cs.L_star,
      (predictor M_diff (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_base -
        ∑ j : Fin S.r, S.h_base (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j)) =
      (𝔼 l : Fin cs.L_star,
        predictor M_diff (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_base) -
      ∑ j : Fin S.r, S.h_base (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j := by
    rw [Finset.expect_sub_distrib, Finset.expect_const (Finset.univ_nonempty)]
  rw [hconst] at hpb1
  have hper_v : ∀ v ∈ S.V_0,
      (𝔼 l : Fin cs.L_star, (cy v l - ct l - tz_C l)) ≤
        (𝔼 l : Fin cs.L_star,
          (predictor (frameMFlag pf S.L_pkt A v)
              (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) (S.h_flag v) -
           predictor M_diff
              (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_base)) +
        (∑ j : Fin S.r, S.h_base (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j) +
        2 * cs.err := fun v hv => by
    have hmix := abs_le.mp (cs.mixed_test_cost (frameMFlag pf S.L_pkt A v)
      (frameMFlag_isUnit_det pf S.L_pkt A v)
      (fun ρ i j => (S.hM_max_bound v ρ i j).trans hMG)
      (S.h_flag v) (S.h_flag_spec hv))
    rw [Finset.expect_sub_distrib] at hmix
    have hrew : (𝔼 l : Fin cs.L_star, (cy v l - ct l - tz_C l)) =
        (𝔼 l : Fin cs.L_star,
          (((bgProd (cs.bg_X 1) (cs.bg_Z 1)).net S.J_sys.sys.C
              ((cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed v) -
            ((cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val) +
              (cs.bg_Z 1).net S.J_sys.sys.C (cs.T_base_Z l.val))) / cs.denom)) -
        (𝔼 l : Fin cs.L_star,
          (((cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val + T_row_base) -
              (cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val)) / cs.denom)) := by
      rw [← Finset.expect_sub_distrib]
      refine Finset.expect_congr rfl fun l _ => ?_
      dsimp only [cy, ct, tz_C]; ring
    rw [hrew, Finset.expect_sub_distrib]
    have hmix2 : (𝔼 l : Fin cs.L_star,
          (((bgProd (cs.bg_X 1) (cs.bg_Z 1)).net S.J_sys.sys.C
              ((cs.T_base_X l.val).pull Env.local_fst + (cs.T_base_Z l.val).pull Env.local_snd + T_row_mixed v) -
            ((cs.bg_X 1).net S.J_sys.sys.C (cs.T_base_X l.val) +
              (cs.bg_Z 1).net S.J_sys.sys.C (cs.T_base_Z l.val))) / cs.denom)) -
        (𝔼 l : Fin cs.L_star,
          predictor (frameMFlag pf S.L_pkt A v)
            (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) (S.h_flag v)) ≤ cs.err :=
      hmix.2
    linarith [hmix2, hpb1]
  have hsum_v :
      (∑ v ∈ S.V_0, v.place.weight * 𝔼 l : Fin cs.L_star, (cy v l - ct l - tz_C l)) ≤
      (𝔼 l : Fin cs.L_star,
        ∑ v ∈ S.V_0, v.place.weight *
          (predictor (frameMFlag pf S.L_pkt A v)
              (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) (S.h_flag v) -
           predictor M_diff
              (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_base)) +
      (∑ v ∈ S.V_0, v.place.weight) *
        (∑ j : Fin S.r, S.h_base (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j) +
      (∑ v ∈ S.V_0, v.place.weight) * (2 * cs.err) := by
    have hle := Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (hper_v v hv) v.place.weight_pos.le
    refine hle.trans (le_of_eq ?_)
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_expect,
      Finset.expect_sum_comm]
  have hflag_eq : ∀ l : Fin cs.L_star,
      ∑ v ∈ S.V_0, v.place.weight *
        (predictor (frameMFlag pf S.L_pkt A v)
            (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) (S.h_flag v) -
         predictor M_diff
            (scaleX (EM spec.base pf.M) (rowWeight S.slots)) (cs.b_L l.val) S.h_base) =
      (Fintype.card pf.F_data.G : ℝ) * pf.frame.flagCharge a A := fun l =>
    frame_predictor_flag_cast S.fsp a A S.L_pkt S.hL_pkt (cs.b_L l.val) S.U S.t_h S.V_0 S.V_set_subset_V_0
  have hpiv_eq :
      (∑ j : Fin S.r, S.h_base (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j) =
      ∑ blk : Fin (frameNumBlocks pf), S.t_h blk * pf.X.price (pf.mfr.blockEquiv blk) := by
    have hterm : ∀ j : Fin S.r,
        S.h_base (Fin.natAdd S.k_tot j) * pivotWidth S.L_row S.slots j =
        S.t_h (frameBlockOfCol pf j) * pivotWidth S.L_row S.slots j := fun j => by
      simp [FrameGraphSetup.h_base]
    simp_rw [hterm]
    exact sum_pivotWidth_weighted_eq_price S S.t_h
  simp_rw [hflag_eq] at hsum_v
  rw [Finset.expect_const (Finset.univ_nonempty), hpiv_eq] at hsum_v
  exact hsum_v

end PriceAndColdBridges

end TwoBand.Volume
